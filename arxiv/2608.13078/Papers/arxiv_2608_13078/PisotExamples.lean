module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Dey, I. Cherkaoui, "Deterministic
   Johnson--Lindenstrauss Projections from Pisot $β$-Transformations for Zero-Knowledge Private
   Routing", arXiv:2608.13078 (v1), https://arxiv.org/abs/2608.13078v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13078.Defs
public import PaperLib.Dynamics.IntervalMap.BetaSpectralGap
public import PaperLib.Dynamics.IntervalMap.PisotBetaOrbit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Concrete Pisot $\beta$-Transformation Instantiations ($\beta > 1$ and $\beta = 2$)

This module proves unconditional correlation-decay and moment bounds for the centered,
normalized coordinate observable `coordObservable (Dynamics.parryMeasure β)` under the Rényi
$\beta$-transformation `Dynamics.betaMap β`:

* **General $\beta > 1$**: `exists_hasSpectralGapDecay_betaMap_coordObservable` and
  `exists_hasFourPointDecay_betaMap_coordObservable` establish `HasSpectralGapDecay` and
  `HasFourPointDecay` for `coordObservable (Dynamics.parryMeasure β)` for every $\beta > 1$,
  together with `exists_finite_markov_and_corrDecay_of_isPisot` for every Pisot number $\beta$.
* **Exact $\beta = 2$ computation**: for `Dynamics.parryMeasure 2 = volume.restrict [0, 1)`, we
  compute `coordMean = 1 / 2`, `variance = 1 / 12`, `coordStdDev = 1 / √12`, and the exact
  Bernoulli-polynomial eigenfunctions $B_1, B_2, B_3$ of `Dynamics.perronFrobeniusBeta 2` with
  eigenvalues $1/2, 1/4, 1/8$. From these we derive:
  - exact lag-$k$ autocorrelation $r_k = 2^{-k}$ (`hasSpectralGapDecay_betaMap_two_coordObservable`
    with $C = 1, \theta = 1/2$),
  - exact fourth-order cumulant $\kappa_4(t_1, t_2, t_3, t_4) = -(6/5) 2^{-(t_2-t_1)}
    4^{-(t_3-t_2)} 8^{-(t_4-t_3)}$ for $t_1 \le t_2 \le t_3 \le t_4$,
  - uniform $\ell^1$ fourth-cumulant summability (`HasSummableFourthCumulants` with $K_4 =
    3072/35$), and
  - concrete four-point correlation decay (`HasFourPointDecay` with $C_4 = 16/5, \theta = 1/2$).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2608_13078`.
-/

public section

namespace Papers.arxiv_2608_13078

open MeasureTheory ProbabilityTheory Set Finset PaperLib
open scoped ENNReal NNReal

/-! ### General $\beta > 1$ Spectral-Gap and Four-Point Decay for `coordObservable` -/

/-- For every $\beta > 1$, the centered, normalized coordinate observable
`coordObservable (Dynamics.parryMeasure β)` satisfies `HasSpectralGapDecay` under
`Dynamics.betaMap β` and `Dynamics.parryMeasure β`. -/
theorem exists_hasSpectralGapDecay_betaMap_coordObservable {β : ℝ} (hβ : 1 < β) :
    ∃ C θ : ℝ, 0 < C ∧ 0 ≤ θ ∧ θ < 1 ∧
      HasSpectralGapDecay (Dynamics.betaMap β) (Dynamics.parryMeasure β)
        (coordObservable (Dynamics.parryMeasure β)) C θ := by
  obtain ⟨C₀, θ, hC₀, hθ0, hθ1, hdecay⟩ := Dynamics.exists_betaMap_twoPoint_corrDecay hβ
  let μ := Dynamics.parryMeasure β
  let ψ := coordObservable μ
  let B : ℝ := 1 / coordStdDev μ
  have hB : 0 ≤ B := div_nonneg zero_le_one (coordStdDev_nonneg μ)
  have hbv : BoundedVariationOn ψ (Ico (0 : ℝ) 1) :=
    boundedVariationOn_coordObservable_parryMeasure hβ
  have hmeas : Measurable ψ := measurable_coordObservable μ
  have hmean : ∫ x, ψ x ∂μ = 0 := integral_coordObservable_parryMeasure hβ
  let C : ℝ := C₀ * Dynamics.bvNormIco ψ * B + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ C₀ * Dynamics.bvNormIco ψ * B :=
      mul_nonneg (mul_nonneg hC₀.le (Dynamics.bvNormIco_nonneg ψ)) hB
    linarith
  refine ⟨C, θ, hC_pos, hθ0, hθ1, ⟨hC_pos.le, hθ0, hθ1, ?_, ?_⟩⟩
  · rw [autocorrelation_zero]
    exact integral_coordObservable_sq_parryMeasure hβ
  · intro k
    have hbd := hdecay ψ ψ B hbv hmeas (fun _ hx ↦ abs_coordObservable_parryMeasure_le hβ hx) k
    rw [hmean, mul_zero, sub_zero] at hbd
    rw [autocorrelation_def]
    refine hbd.trans ?_
    have hle : C₀ * Dynamics.bvNormIco ψ * B ≤ C := by dsimp [C]; linarith
    calc C₀ * θ ^ k * Dynamics.bvNormIco ψ * B
        = (C₀ * Dynamics.bvNormIco ψ * B) * θ ^ k := by ring
      _ ≤ C * θ ^ k := mul_le_mul_of_nonneg_right hle (pow_nonneg hθ0 k)

/-- For every $\beta > 1$, the centered, normalized coordinate observable
`coordObservable (Dynamics.parryMeasure β)` satisfies `HasFourPointDecay` under
`Dynamics.betaMap β` and `Dynamics.parryMeasure β`. -/
theorem exists_hasFourPointDecay_betaMap_coordObservable {β : ℝ} (hβ : 1 < β) :
    ∃ C₄ θ : ℝ, 0 < C₄ ∧ 0 ≤ θ ∧ θ < 1 ∧
      HasFourPointDecay (Dynamics.betaMap β) (Dynamics.parryMeasure β)
        (coordObservable (Dynamics.parryMeasure β)) C₄ θ := by
  obtain ⟨C₀, θ, hC₀, hθ0, hθ1, hdecay⟩ := Dynamics.exists_betaMap_fourPoint_corrDecay hβ
  let T := Dynamics.betaMap β
  let μ := Dynamics.parryMeasure β
  let ψ := coordObservable μ
  let B : ℝ := 1 / coordStdDev μ
  have : IsProbabilityMeasure μ := Dynamics.isProbabilityMeasure_parryMeasure hβ
  have hT : MeasurePreserving T μ μ := Dynamics.measurePreserving_betaMap_parryMeasure hβ
  have hB : 0 ≤ B := div_nonneg zero_le_one (coordStdDev_nonneg μ)
  have hbv : BoundedVariationOn ψ (Ico (0 : ℝ) 1) :=
    boundedVariationOn_coordObservable_parryMeasure hβ
  have hmeas : Measurable ψ := measurable_coordObservable μ
  have haeB : ∀ᵐ x ∂μ, |ψ x| ≤ B := ae_abs_coordObservable_parryMeasure_le hβ
  let C₄ : ℝ := C₀ * (Dynamics.bvNormIco ψ) ^ 2 * B ^ 2 + 1
  have hC₄_pos : 0 < C₄ := by
    have hnn : 0 ≤ C₀ * (Dynamics.bvNormIco ψ) ^ 2 * B ^ 2 :=
      mul_nonneg (mul_nonneg hC₀.le (sq_nonneg _)) (sq_nonneg _)
    linarith
  refine ⟨C₄, θ, hC₄_pos, hθ0, hθ1, ⟨hC₄_pos.le, hθ0, hθ1, ?_⟩⟩
  intro a b c hab hbc
  have hmem (u v : ℕ) : MemLp (fun x ↦ ψ ((T^[u]) x) * ψ ((T^[v]) x)) 2 μ := by
    have hm : Measurable fun x ↦ ψ ((T^[u]) x) * ψ ((T^[v]) x) :=
      (hmeas.comp (hT.iterate u).measurable).mul (hmeas.comp (hT.iterate v).measurable)
    refine MemLp.of_bound hm.aestronglyMeasurable (B * B) ?_
    filter_upwards [(hT.iterate u).quasiMeasurePreserving.ae haeB,
      (hT.iterate v).quasiMeasurePreserving.ae haeB] with x hu hv
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  have hX : MemLp (fun x ↦ ψ x * ψ ((T^[a]) x)) 2 μ := by
    simpa only [Function.iterate_zero, id_eq] using hmem 0 a
  have hY : MemLp (fun x ↦ ψ ((T^[b]) x) * ψ ((T^[c]) x)) 2 μ := hmem b c
  rw [covariance_eq_sub hX hY]
  have hprod :
      (∫ x, ((fun y ↦ ψ y * ψ ((T^[a]) y)) * fun y ↦ ψ ((T^[b]) y) * ψ ((T^[c]) y)) x ∂μ) =
        ∫ x, (ψ x * ψ ((T^[a]) x)) * (ψ ((T^[b]) x) * ψ ((T^[c]) x)) ∂μ := rfl
  rw [hprod]
  have hbd := hdecay ψ B hbv hmeas (fun _ hx ↦ abs_coordObservable_parryMeasure_le hβ hx)
    a b c hab hbc
  refine hbd.trans ?_
  have hle : C₀ * (Dynamics.bvNormIco ψ) ^ 2 * B ^ 2 ≤ C₄ := by dsimp [C₄]; linarith
  calc C₀ * θ ^ (b - a) * (Dynamics.bvNormIco ψ) ^ 2 * B ^ 2
      = (C₀ * (Dynamics.bvNormIco ψ) ^ 2 * B ^ 2) * θ ^ (b - a) := by ring
    _ ≤ C₄ * θ ^ (b - a) := mul_le_mul_of_nonneg_right hle (pow_nonneg hθ0 (b - a))

/-- For every Pisot number $\beta$, `betaMap β` admits a finite Markov refinement on $[0, 1)$,
`IsBetaNumber β`, and both `HasSpectralGapDecay` and `HasFourPointDecay` for
`coordObservable (Dynamics.parryMeasure β)`. -/
theorem exists_finite_markov_and_corrDecay_of_isPisot {β : ℝ} (hβ : TauCeti.IsPisot β) :
    Dynamics.IsBetaNumber β ∧
      (∃ (M : ℕ) (J : Fin M → Set ℝ),
        1 ≤ M ∧ (∀ i : Fin M, ∃ a b : ℝ, a < b ∧ J i = Set.Ico a b) ∧
          Pairwise (Function.onFun Disjoint J) ∧
          (⋃ i : Fin M, J i) = Set.Ico (0 : ℝ) 1 ∧
          (∀ i : Fin M, ∃ k < ⌈β⌉₊, J i ⊆ Dynamics.betaBranch β k) ∧
          (∀ i : Fin M, ∃ s : Finset (Fin M), Dynamics.betaMap β '' J i = ⋃ j ∈ s, J j)) ∧
      (∃ C θ : ℝ, 0 < C ∧ 0 ≤ θ ∧ θ < 1 ∧
        HasSpectralGapDecay (Dynamics.betaMap β) (Dynamics.parryMeasure β)
          (coordObservable (Dynamics.parryMeasure β)) C θ) ∧
      (∃ C₄ θ : ℝ, 0 < C₄ ∧ 0 ≤ θ ∧ θ < 1 ∧
        HasFourPointDecay (Dynamics.betaMap β) (Dynamics.parryMeasure β)
          (coordObservable (Dynamics.parryMeasure β)) C₄ θ) :=
  ⟨Dynamics.isBetaNumber_of_isPisot hβ,
    Dynamics.exists_finite_markov_refinement_of_isPisot hβ,
    exists_hasSpectralGapDecay_betaMap_coordObservable hβ.one_lt,
    exists_hasFourPointDecay_betaMap_coordObservable hβ.one_lt⟩

/-! ### Exact $\beta = 2$ Computation on `coordObservable (Dynamics.parryMeasure 2)` -/

/-- The base $\beta = 2$ is a Pisot number (`TauCeti.IsPisot 2`). -/
theorem isPisot_two : TauCeti.IsPisot (2 : ℝ) :=
  TauCeti.isPisot_ofNat 2

/-- The base $\beta = 2$ is a $\beta$-number (`Dynamics.IsBetaNumber 2`). -/
theorem isBetaNumber_two : Dynamics.IsBetaNumber (2 : ℝ) :=
  Dynamics.isBetaNumber_of_isPisot isPisot_two

/-- For the Pisot number $\beta = 2$, `Dynamics.parryMeasure 2` equals Lebesgue measure restricted
to $[0, 1)$. -/
theorem parryMeasure_two_eq :
    Dynamics.parryMeasure (2 : ℝ) = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  simpa using Dynamics.parryMeasure_natCast (m := 2) (by decide)

/-- The Pisot $\beta$-transformation `Dynamics.betaMap 2` preserves `Dynamics.parryMeasure 2`. -/
theorem measurePreserving_betaMap_two :
    MeasurePreserving (Dynamics.betaMap (2 : ℝ))
      (Dynamics.parryMeasure (2 : ℝ)) (Dynamics.parryMeasure (2 : ℝ)) :=
  Dynamics.measurePreserving_betaMap_parryMeasure (by norm_num : (1 : ℝ) < 2)

private lemma setIntegral_sub_half_pow (k : ℕ) :
    (∫ x in Set.Ico (0 : ℝ) 1, (x - 1 / 2) ^ k) =
      ((1 / 2 : ℝ) ^ (k + 1) - (-1 / 2 : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) := by
  rw [integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ k) (1 / 2 : ℝ)]
  norm_num [integral_pow]

/-- Exact coordinate mean $\bar\mu = 1/2$ for `Dynamics.parryMeasure 2`. -/
theorem coordMean_parryMeasure_two :
    coordMean (Dynamics.parryMeasure (2 : ℝ)) = 1 / 2 := by
  rw [coordMean_def, parryMeasure_two_eq, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]
  norm_num

/-- Exact coordinate variance $\mathrm{Var}_{\mu_2}(\mathrm{id}) = 1/12$ for
`Dynamics.parryMeasure 2`. -/
theorem variance_id_parryMeasure_two :
    variance id (Dynamics.parryMeasure (2 : ℝ)) = 1 / 12 := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  have hmean : (∫ y : ℝ, id y ∂Dynamics.parryMeasure (2 : ℝ)) = 1 / 2 := by
    simpa [coordMean_def] using coordMean_parryMeasure_two
  rw [hmean, parryMeasure_two_eq]
  have hcongr :
      (∫ x in Set.Ico (0 : ℝ) 1, (id x - 1 / 2) ^ 2) =
        ∫ x in Set.Ico (0 : ℝ) 1, (x - 1 / 2) ^ 2 := rfl
  rw [hcongr, setIntegral_sub_half_pow 2]
  norm_num

/-- Exact coordinate standard deviation $s_{\mu_2} = 1/\sqrt{12}$ for
`Dynamics.parryMeasure 2`. -/
theorem coordStdDev_parryMeasure_two :
    coordStdDev (Dynamics.parryMeasure (2 : ℝ)) = 1 / Real.sqrt 12 := by
  rw [coordStdDev_def, variance_id_parryMeasure_two, Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- Pointwise formula for the centered, normalized coordinate observable of
`Dynamics.parryMeasure 2`: $\psi(x) = \sqrt{12}\,(x - 1/2)$. -/
theorem coordObservable_parryMeasure_two_apply (x : ℝ) :
    coordObservable (Dynamics.parryMeasure (2 : ℝ)) x = Real.sqrt 12 * (x - 1 / 2) := by
  rw [coordObservable_apply, coordMean_parryMeasure_two, coordStdDev_parryMeasure_two,
    div_div_eq_mul_div, div_one, mul_comm]

/-! ### Exact Bernoulli-Polynomial Eigenfunctions of `perronFrobeniusBeta 2` -/

private lemma perronFrobeniusBeta_two_apply (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Dynamics.perronFrobeniusBeta 2 f x = (1 / 2 : ℝ) * (f (x / 2) + f ((x + 1) / 2)) := by
  rw [Dynamics.perronFrobeniusBeta_apply,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      if (x + (k : ℝ)) / 2 < 1 then (1 / 2 : ℝ) * f ((x + (k : ℝ)) / 2) else 0),
    show Nat.ceil (2 : ℝ) = 2 by exact_mod_cast Nat.ceil_natCast 2,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : x / 2 < 1 := by linarith [hx.2]
  have h1 : (x + (1 : ℝ)) / 2 < 1 := by linarith [hx.2]
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, h0, h1, ↓reduceIte]
  ring

private lemma perronFrobeniusBeta_iterate_eigen {β : ℝ} (hβ : 1 < β) {f : ℝ → ℝ} {lam : ℝ}
    (hf : ∀ x ∈ Set.Ico (0 : ℝ) 1, Dynamics.perronFrobeniusBeta β f x = lam * f x)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (Dynamics.perronFrobeniusBeta β)^[n] f x = lam ^ n * f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      Dynamics.perronFrobeniusBeta_congr_Ico hβ (fun y hy ↦ ih hy) hx,
      Dynamics.perronFrobeniusBeta_smul, hf x hx]
    ring

private lemma perronFrobeniusBeta_iterate_add {β : ℝ} (hβ : 1 < β) (f g : ℝ → ℝ) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (Dynamics.perronFrobeniusBeta β)^[n] (fun y ↦ f y + g y) x =
      (Dynamics.perronFrobeniusBeta β)^[n] f x + (Dynamics.perronFrobeniusBeta β)^[n] g x := by
  induction n generalizing f g x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      Dynamics.perronFrobeniusBeta_congr_Ico hβ (fun y hy ↦ ih f g hy) hx,
      Dynamics.perronFrobeniusBeta_add]

private lemma perronFrobeniusBeta_iterate_smul {β : ℝ} (hβ : 1 < β) (c : ℝ) (f : ℝ → ℝ)
    (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (Dynamics.perronFrobeniusBeta β)^[n] (fun y ↦ c * f y) x =
      c * (Dynamics.perronFrobeniusBeta β)^[n] f x := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Dynamics.perronFrobeniusBeta_congr_Ico hβ (fun y hy ↦ ih f hy) hx,
      Dynamics.perronFrobeniusBeta_smul]

/-- The constant function $B_0(t) = 1$ is an eigenfunction of `Dynamics.perronFrobeniusBeta 2`
with eigenvalue $1$ on $[0, 1)$. -/
theorem perronFrobeniusBeta_two_const_one {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Dynamics.perronFrobeniusBeta 2 (fun _ ↦ 1) x = 1 := by
  rw [perronFrobeniusBeta_two_apply _ hx]
  ring

/-- Iterated eigenvalue equation $(\mathcal{L}_2^n 1)(x) = 1$ on $[0, 1)$. -/
theorem perronFrobeniusBeta_two_iterate_const_one (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (Dynamics.perronFrobeniusBeta 2)^[n] (fun _ ↦ 1) x = 1 := by
  simpa using perronFrobeniusBeta_iterate_eigen (by norm_num : (1 : ℝ) < 2)
    (lam := 1) (fun y hy ↦ by simpa using perronFrobeniusBeta_two_const_one hy) n hx

/-- First Bernoulli polynomial $B_1(t) = t - 1/2$ is an eigenfunction of
`Dynamics.perronFrobeniusBeta 2` with eigenvalue $1/2$ on $[0, 1)$. -/
theorem perronFrobeniusBeta_two_bernoulli1 {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Dynamics.perronFrobeniusBeta 2 (fun t ↦ t - 1 / 2) x = (1 / 2 : ℝ) * (x - 1 / 2) := by
  rw [perronFrobeniusBeta_two_apply _ hx]
  ring

/-- Iterated eigenvalue equation $(\mathcal{L}_2^n B_1)(x) = 2^{-n} B_1(x)$ on $[0, 1)$. -/
theorem perronFrobeniusBeta_two_iterate_bernoulli1 (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (Dynamics.perronFrobeniusBeta 2)^[n] (fun t ↦ t - 1 / 2) x =
      (1 / 2 : ℝ) ^ n * (x - 1 / 2) :=
  perronFrobeniusBeta_iterate_eigen (by norm_num : (1 : ℝ) < 2)
    (fun _ hy ↦ perronFrobeniusBeta_two_bernoulli1 hy) n hx

/-- Second Bernoulli polynomial $B_2(t) = (t - 1/2)^2 - 1/12$ is an eigenfunction of
`Dynamics.perronFrobeniusBeta 2` with eigenvalue $1/4$ on $[0, 1)$. -/
theorem perronFrobeniusBeta_two_bernoulli2 {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Dynamics.perronFrobeniusBeta 2 (fun t ↦ (t - 1 / 2) ^ 2 - 1 / 12) x =
      (1 / 4 : ℝ) * ((x - 1 / 2) ^ 2 - 1 / 12) := by
  rw [perronFrobeniusBeta_two_apply _ hx]
  ring

/-- Iterated eigenvalue equation $(\mathcal{L}_2^n B_2)(x) = 4^{-n} B_2(x)$ on $[0, 1)$. -/
theorem perronFrobeniusBeta_two_iterate_bernoulli2 (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (Dynamics.perronFrobeniusBeta 2)^[n] (fun t ↦ (t - 1 / 2) ^ 2 - 1 / 12) x =
      (1 / 4 : ℝ) ^ n * ((x - 1 / 2) ^ 2 - 1 / 12) :=
  perronFrobeniusBeta_iterate_eigen (by norm_num : (1 : ℝ) < 2)
    (fun _ hy ↦ perronFrobeniusBeta_two_bernoulli2 hy) n hx

/-- Third Bernoulli polynomial $B_3(t) = (t - 1/2)^3 - \frac{1}{4}(t - 1/2)$ is an eigenfunction
of `Dynamics.perronFrobeniusBeta 2` with eigenvalue $1/8$ on $[0, 1)$. -/
theorem perronFrobeniusBeta_two_bernoulli3 {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Dynamics.perronFrobeniusBeta 2 (fun t ↦ (t - 1 / 2) ^ 3 - (1 / 4 : ℝ) * (t - 1 / 2)) x =
      (1 / 8 : ℝ) * ((x - 1 / 2) ^ 3 - (1 / 4 : ℝ) * (x - 1 / 2)) := by
  rw [perronFrobeniusBeta_two_apply _ hx]
  ring

/-- Iterated eigenvalue equation $(\mathcal{L}_2^n B_3)(x) = 8^{-n} B_3(x)$ on $[0, 1)$. -/
theorem perronFrobeniusBeta_two_iterate_bernoulli3 (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    (Dynamics.perronFrobeniusBeta 2)^[n]
        (fun t ↦ (t - 1 / 2) ^ 3 - (1 / 4 : ℝ) * (t - 1 / 2)) x =
      (1 / 8 : ℝ) ^ n * ((x - 1 / 2) ^ 3 - (1 / 4 : ℝ) * (x - 1 / 2)) :=
  perronFrobeniusBeta_iterate_eigen (by norm_num : (1 : ℝ) < 2)
    (fun _ hy ↦ perronFrobeniusBeta_two_bernoulli3 hy) n hx

/-! ### Exact Autocorrelation and Spectral-Gap Decay at $\beta = 2$ -/

private lemma integrableOn_of_abs_le_Ico {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x ∈ Set.Ico (0 : ℝ) 1, |f x| ≤ M) :
    IntegrableOn f (Set.Ico (0 : ℝ) 1) volume := by
  change Integrable f (volume.restrict (Set.Ico (0 : ℝ) 1))
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  refine Integrable.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [Real.norm_eq_abs]
  exact hM x hx

private lemma integral_parryMeasure_two (g : ℝ → ℝ) :
    (∫ x, g x ∂(Dynamics.parryMeasure (2 : ℝ))) = ∫ x in Set.Ico (0 : ℝ) 1, g x := by
  rw [parryMeasure_two_eq]

private lemma abs_coordObservable_two_le {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |coordObservable (Dynamics.parryMeasure (2 : ℝ)) x| ≤ Real.sqrt 12 := by
  rw [coordObservable_parryMeasure_two_apply, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hx_abs : |x - 1 / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  exact (mul_le_mul_of_nonneg_left hx_abs (Real.sqrt_nonneg _)).trans_eq (mul_one _)

/-- Exact lag-$k$ autocorrelation $r_k = (1/2)^k$ for `coordObservable (Dynamics.parryMeasure 2)`
under `Dynamics.betaMap 2`. -/
theorem autocorrelation_betaMap_two_coordObservable (k : ℕ) :
    autocorrelation (Dynamics.betaMap (2 : ℝ)) (Dynamics.parryMeasure (2 : ℝ))
      (coordObservable (Dynamics.parryMeasure (2 : ℝ))) k = (1 / 2 : ℝ) ^ k := by
  let ψ := coordObservable (Dynamics.parryMeasure (2 : ℝ))
  have hψ_meas : Measurable ψ := measurable_coordObservable _
  have hψ_int : IntegrableOn ψ (Ico (0 : ℝ) 1) volume :=
    integrableOn_of_abs_le_Ico hψ_meas fun _ hx ↦ abs_coordObservable_two_le hx
  have hψ_eq : ψ = fun t ↦ Real.sqrt 12 * (t - 1 / 2) :=
    funext coordObservable_parryMeasure_two_apply
  rw [autocorrelation_def, integral_parryMeasure_two,
    Dynamics.setIntegral_mul_comp_betaMap_iterate (by norm_num : (1 : ℝ) < 2) hψ_int hψ_meas
      (fun _ hx ↦ abs_coordObservable_two_le hx) k]
  have hcongr :
      (∫ x in Ico (0 : ℝ) 1, (Dynamics.perronFrobeniusBeta 2)^[k] ψ x * ψ x) =
        ∫ x in Ico (0 : ℝ) 1, (1 / 2 : ℝ) ^ k * (ψ x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    rw [hψ_eq, perronFrobeniusBeta_iterate_smul (by norm_num : (1 : ℝ) < 2) _ _ k hx,
      perronFrobeniusBeta_two_iterate_bernoulli1 k hx]
    ring
  rw [hcongr, integral_const_mul, ← integral_parryMeasure_two (fun x ↦ ψ x ^ 2),
    integral_coordObservable_sq_parryMeasure (by norm_num : (1 : ℝ) < 2), mul_one]

/-- Concrete verification of `HasSpectralGapDecay` with exact parameters $C = 1$ and
$\theta = 1/2$ for `coordObservable (Dynamics.parryMeasure 2)` under `Dynamics.betaMap 2`. -/
theorem hasSpectralGapDecay_betaMap_two_coordObservable :
    HasSpectralGapDecay (Dynamics.betaMap (2 : ℝ)) (Dynamics.parryMeasure (2 : ℝ))
      (coordObservable (Dynamics.parryMeasure (2 : ℝ))) 1 (1 / 2) where
  nonneg_C := by norm_num
  nonneg_θ := by norm_num
  θ_lt_one := by norm_num
  autocorrelation_zero_eq_one := by
    simp [autocorrelation_betaMap_two_coordObservable 0]
  abs_autocorrelation_le k := by
    rw [autocorrelation_betaMap_two_coordObservable k, abs_of_nonneg (by positivity), one_mul]

/-! ### Fourth-Order Cumulant, $\ell^1$ Summability, and Four-Point Decay ($\beta = 2$) -/

private lemma abs_sub_half_le_one {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |x - 1 / 2| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma integrableOn_Ico_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Set.Ico (0 : ℝ) 1) volume :=
  hf.integrableOn_Icc.mono_set Ico_subset_Icc_self

private lemma setIntegral_bernoulli3_mul_bernoulli1 :
    (∫ x in Set.Ico (0 : ℝ) 1,
        ((x - 1 / 2) ^ 3 - (1 / 4 : ℝ) * (x - 1 / 2)) * (x - 1 / 2)) =
      -(1 / 120 : ℝ) := by
  have hcongr :
      (∫ x in Set.Ico (0 : ℝ) 1,
          ((x - 1 / 2) ^ 3 - (1 / 4 : ℝ) * (x - 1 / 2)) * (x - 1 / 2)) =
        ∫ x in Set.Ico (0 : ℝ) 1, ((x - 1 / 2) ^ 4 - (1 / 4 : ℝ) * (x - 1 / 2) ^ 2) :=
    setIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by ring
  have hint4 : IntegrableOn (fun x : ℝ ↦ (x - 1 / 2) ^ 4) (Set.Ico (0 : ℝ) 1) volume :=
    integrableOn_Ico_of_continuous (by fun_prop)
  have hint2 :
      IntegrableOn (fun x : ℝ ↦ (1 / 4 : ℝ) * (x - 1 / 2) ^ 2) (Set.Ico (0 : ℝ) 1) volume :=
    integrableOn_Ico_of_continuous (by fun_prop)
  rw [hcongr, integral_sub hint4 hint2, integral_const_mul, setIntegral_sub_half_pow 4,
    setIntegral_sub_half_pow 2]
  norm_num

private lemma integral_coordObservable_two_four_ordered (a b c : ℕ) :
    (∫ x, coordObservable (Dynamics.parryMeasure (2 : ℝ)) x *
        coordObservable (Dynamics.parryMeasure (2 : ℝ)) ((Dynamics.betaMap 2)^[a] x) *
        coordObservable (Dynamics.parryMeasure (2 : ℝ)) ((Dynamics.betaMap 2)^[a + b] x) *
        coordObservable (Dynamics.parryMeasure (2 : ℝ))
          ((Dynamics.betaMap 2)^[a + b + c] x) ∂(Dynamics.parryMeasure (2 : ℝ))) =
      (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ c +
        2 * (1 / 2 : ℝ) ^ a * (1 / 4 : ℝ) ^ b * (1 / 2 : ℝ) ^ c -
        (6 / 5 : ℝ) * (1 / 2 : ℝ) ^ a * (1 / 4 : ℝ) ^ b * (1 / 8 : ℝ) ^ c := by
  let T := Dynamics.betaMap (2 : ℝ)
  let ψ := coordObservable (Dynamics.parryMeasure (2 : ℝ))
  have hβ2 : (1 : ℝ) < 2 := by norm_num
  have hT_meas : Measurable T := Dynamics.measurable_betaMap 2
  have hψ_meas : Measurable ψ := measurable_coordObservable _
  have hψ_eq : ψ = fun t ↦ Real.sqrt 12 * (t - 1 / 2) :=
    funext coordObservable_parryMeasure_two_apply
  let B₂ : ℝ → ℝ := fun t ↦ (t - 1 / 2) ^ 2 - 1 / 12
  let B₃ : ℝ → ℝ := fun t ↦ (t - 1 / 2) ^ 3 - (1 / 4 : ℝ) * (t - 1 / 2)
  let M : ℝ := Real.sqrt 12
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hψ_bd : ∀ x ∈ Ico (0 : ℝ) 1, |ψ x| ≤ M := fun _ hx ↦ abs_coordObservable_two_le hx
  have hψ_int : IntegrableOn ψ (Ico (0 : ℝ) 1) volume :=
    integrableOn_of_abs_le_Ico hψ_meas hψ_bd
  let G₁ : ℝ → ℝ := fun y ↦ ψ y * ψ ((T^[b]) y) * ψ ((T^[b + c]) y)
  have hG₁_meas : Measurable G₁ :=
    (hψ_meas.mul (hψ_meas.comp (hT_meas.iterate b))).mul
      (hψ_meas.comp (hT_meas.iterate (b + c)))
  have hG₁_bd : ∀ y ∈ Ico (0 : ℝ) 1, |G₁ y| ≤ M ^ 3 := fun y hy ↦ by
    dsimp [G₁]
    rw [abs_mul, abs_mul, show M ^ 3 = M * M * M by ring]
    have h1 : |ψ y| ≤ M := hψ_bd y hy
    have h2 : |ψ ((T^[b]) y)| ≤ M := hψ_bd _ ((Dynamics.mapsTo_betaMap_Ico 2).iterate b hy)
    have h3 : |ψ ((T^[b + c]) y)| ≤ M :=
      hψ_bd _ ((Dynamics.mapsTo_betaMap_Ico 2).iterate (b + c) hy)
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hM0) h3 (abs_nonneg _)
      (mul_nonneg hM0 hM0)
  have hstep1 :
      (∫ x, ψ x * ψ ((T^[a]) x) * ψ ((T^[a + b]) x) * ψ ((T^[a + b + c]) x)
          ∂(Dynamics.parryMeasure 2)) =
        (1 / 2 : ℝ) ^ a *
          ∫ y in Ico (0 : ℝ) 1, (ψ y ^ 2) * (ψ ((T^[b]) y) * ψ ((T^[b + c]) y)) := by
    have hrewrite :
        (fun x ↦ ψ x * ψ ((T^[a]) x) * ψ ((T^[a + b]) x) * ψ ((T^[a + b + c]) x)) =
          fun x ↦ ψ x * G₁ ((T^[a]) x) := by
      ext x
      dsimp [G₁]
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        add_comm b a, add_comm (b + c) a, add_assoc a b c]
      ring
    rw [hrewrite, integral_parryMeasure_two,
      Dynamics.setIntegral_mul_comp_betaMap_iterate hβ2 hψ_int hG₁_meas hG₁_bd a]
    have hcongr :
        (∫ y in Ico (0 : ℝ) 1, (Dynamics.perronFrobeniusBeta 2)^[a] ψ y * G₁ y) =
          ∫ y in Ico (0 : ℝ) 1,
            (1 / 2 : ℝ) ^ a * (ψ y ^ 2 * (ψ ((T^[b]) y) * ψ ((T^[b + c]) y))) := by
      refine setIntegral_congr_fun measurableSet_Ico fun y hy ↦ ?_
      have hpf_ψ : (Dynamics.perronFrobeniusBeta 2)^[a] ψ y = (1 / 2 : ℝ) ^ a * ψ y := by
        rw [hψ_eq, perronFrobeniusBeta_iterate_smul hβ2 _ _ a hy,
          perronFrobeniusBeta_two_iterate_bernoulli1 a hy]
        dsimp only
        ring
      rw [hpf_ψ]
      dsimp [G₁]
      ring
    rw [hcongr, integral_const_mul]
  let G₂ : ℝ → ℝ := fun z ↦ ψ z * ψ ((T^[c]) z)
  have hG₂_meas : Measurable G₂ := hψ_meas.mul (hψ_meas.comp (hT_meas.iterate c))
  have hG₂_bd : ∀ z ∈ Ico (0 : ℝ) 1, |G₂ z| ≤ M ^ 2 := fun z hz ↦ by
    dsimp [G₂]
    rw [abs_mul, sq]
    have h1 : |ψ z| ≤ M := hψ_bd z hz
    have h2 : |ψ ((T^[c]) z)| ≤ M := hψ_bd _ ((Dynamics.mapsTo_betaMap_Ico 2).iterate c hz)
    exact mul_le_mul h1 h2 (abs_nonneg _) hM0
  have hψ2_int : IntegrableOn (fun y ↦ ψ y ^ 2) (Ico (0 : ℝ) 1) volume :=
    integrableOn_Ico_of_continuous (by rw [hψ_eq]; fun_prop)
  have hψ2_eq : (fun y ↦ ψ y ^ 2) = fun y ↦ (1 : ℝ) + 12 * B₂ y := by
    ext y
    dsimp [B₂]
    rw [hψ_eq, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hstep2 :
      (∫ y in Ico (0 : ℝ) 1, (ψ y ^ 2) * (ψ ((T^[b]) y) * ψ ((T^[b + c]) y))) =
        (∫ z in Ico (0 : ℝ) 1, G₂ z) +
          12 * (1 / 4 : ℝ) ^ b * ∫ z in Ico (0 : ℝ) 1, (B₂ z * ψ z) * ψ ((T^[c]) z) := by
    have hrewrite :
        (fun y ↦ (ψ y ^ 2) * (ψ ((T^[b]) y) * ψ ((T^[b + c]) y))) =
          fun y ↦ ψ y ^ 2 * G₂ ((T^[b]) y) := by
      ext y
      dsimp [G₂]
      rw [← Function.iterate_add_apply, add_comm c b]
    rw [hrewrite, Dynamics.setIntegral_mul_comp_betaMap_iterate hβ2 hψ2_int hG₂_meas hG₂_bd b]
    have hpf : ∀ z ∈ Ico (0 : ℝ) 1,
        (Dynamics.perronFrobeniusBeta 2)^[b] (fun y ↦ ψ y ^ 2) z =
          1 + 12 * (1 / 4 : ℝ) ^ b * B₂ z := fun z hz ↦ by
      rw [Dynamics.perronFrobeniusBeta_iterate_congr_Ico hβ2 (fun y _ ↦ congrFun hψ2_eq y) b hz,
        perronFrobeniusBeta_iterate_add hβ2 _ _ b hz,
        perronFrobeniusBeta_two_iterate_const_one b hz,
        perronFrobeniusBeta_iterate_smul hβ2 _ _ b hz,
        perronFrobeniusBeta_two_iterate_bernoulli2 b hz]
      dsimp [B₂]
      ring
    have hcongr :
        (∫ z in Ico (0 : ℝ) 1,
            (Dynamics.perronFrobeniusBeta 2)^[b] (fun y ↦ ψ y ^ 2) z * G₂ z) =
          ∫ z in Ico (0 : ℝ) 1,
            (G₂ z + 12 * (1 / 4 : ℝ) ^ b * ((B₂ z * ψ z) * ψ ((T^[c]) z))) := by
      refine setIntegral_congr_fun measurableSet_Ico fun z hz ↦ ?_
      rw [hpf z hz]
      dsimp [G₂]
      ring
    have hG₂_int : IntegrableOn G₂ (Ico (0 : ℝ) 1) volume :=
      integrableOn_of_abs_le_Ico hG₂_meas hG₂_bd
    have hB₂_bd : ∀ z ∈ Ico (0 : ℝ) 1, |B₂ z| ≤ 2 := fun z hz ↦ by
      have h1 : |z - 1 / 2| ≤ 1 := abs_sub_half_le_one hz
      have hsq : (z - 1 / 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h1]
      dsimp [B₂]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12)]
      linarith
    have hB₂_meas : Measurable B₂ :=
      ((measurable_id.sub measurable_const).pow_const 2).sub measurable_const
    have hterm_int :
        IntegrableOn (fun z ↦ 12 * (1 / 4 : ℝ) ^ b * ((B₂ z * ψ z) * ψ ((T^[c]) z)))
          (Ico (0 : ℝ) 1) volume :=
      integrableOn_of_abs_le_Ico
        (measurable_const.mul ((hB₂_meas.mul hψ_meas).mul (hψ_meas.comp (hT_meas.iterate c))))
        (M := 12 * (1 / 4 : ℝ) ^ b * (2 * M * M)) fun z hz ↦ by
          rw [abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hc : |ψ ((T^[c]) z)| ≤ M := hψ_bd _ ((Dynamics.mapsTo_betaMap_Ico 2).iterate c hz)
          exact mul_le_mul (mul_le_mul (hB₂_bd z hz) (hψ_bd z hz) (abs_nonneg _) (by norm_num))
            hc (abs_nonneg _) (mul_nonneg (by norm_num) hM0)
    rw [hcongr, integral_add hG₂_int hterm_int, integral_const_mul]
  have hr_c : (∫ z in Ico (0 : ℝ) 1, G₂ z) = (1 / 2 : ℝ) ^ c := by
    rw [← integral_parryMeasure_two G₂]
    have hauto := autocorrelation_betaMap_two_coordObservable c
    rw [autocorrelation_def] at hauto
    exact hauto
  have hB₂ψ_int : IntegrableOn (fun z ↦ B₂ z * ψ z) (Ico (0 : ℝ) 1) volume :=
    integrableOn_Ico_of_continuous (by rw [hψ_eq]; dsimp [B₂]; fun_prop)
  have hB₂ψ_eq : (fun z ↦ B₂ z * ψ z) = fun z ↦ Real.sqrt 12 * B₃ z + (1 / 6 : ℝ) * ψ z := by
    ext z
    dsimp [B₂, B₃]
    rw [hψ_eq]
    ring
  have hstep3 :
      (∫ z in Ico (0 : ℝ) 1, (B₂ z * ψ z) * ψ ((T^[c]) z)) =
        -(1 / 10 : ℝ) * (1 / 8 : ℝ) ^ c + (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ c := by
    rw [Dynamics.setIntegral_mul_comp_betaMap_iterate hβ2 hB₂ψ_int hψ_meas hψ_bd c]
    have hpf : ∀ w ∈ Ico (0 : ℝ) 1,
        (Dynamics.perronFrobeniusBeta 2)^[c] (fun z ↦ B₂ z * ψ z) w =
          Real.sqrt 12 * (1 / 8 : ℝ) ^ c * B₃ w + (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ c * ψ w :=
      fun w hw ↦ by
        rw [Dynamics.perronFrobeniusBeta_iterate_congr_Ico hβ2 (fun z _ ↦ congrFun hB₂ψ_eq z) c hw,
          perronFrobeniusBeta_iterate_add hβ2 _ _ c hw,
          perronFrobeniusBeta_iterate_smul hβ2 _ _ c hw,
          perronFrobeniusBeta_two_iterate_bernoulli3 c hw,
          perronFrobeniusBeta_iterate_smul hβ2 _ _ c hw, hψ_eq,
          perronFrobeniusBeta_iterate_smul hβ2 _ _ c hw,
          perronFrobeniusBeta_two_iterate_bernoulli1 c hw]
        ring
    have hcongr :
        (∫ w in Ico (0 : ℝ) 1, (Dynamics.perronFrobeniusBeta 2)^[c] (fun z ↦ B₂ z * ψ z) w * ψ w) =
          ∫ w in Ico (0 : ℝ) 1,
            (12 * (1 / 8 : ℝ) ^ c * (B₃ w * (w - 1 / 2)) +
              (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ c * ψ w ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ico fun w hw ↦ ?_
      rw [hpf w hw]
      have hψw : ψ w = Real.sqrt 12 * (w - 1 / 2) := coordObservable_parryMeasure_two_apply w
      calc (Real.sqrt 12 * (1 / 8 : ℝ) ^ c * B₃ w + (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ c * ψ w) * ψ w
          = Real.sqrt 12 * (1 / 8 : ℝ) ^ c * (B₃ w * ψ w) +
              (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ c * ψ w ^ 2 := by ring
        _ = 12 * (1 / 8 : ℝ) ^ c * (B₃ w * (w - 1 / 2)) +
              (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ c * ψ w ^ 2 := by
            rw [show Real.sqrt 12 * (1 / 8 : ℝ) ^ c * (B₃ w * ψ w) =
                (Real.sqrt 12 * Real.sqrt 12) * (1 / 8 : ℝ) ^ c * (B₃ w * (w - 1 / 2)) by
              rw [hψw]; ring, Real.mul_self_sqrt (by norm_num)]
    have hint_left :
        IntegrableOn (fun w ↦ 12 * (1 / 8 : ℝ) ^ c * (B₃ w * (w - 1 / 2)))
          (Ico (0 : ℝ) 1) volume :=
      integrableOn_Ico_of_continuous (by dsimp [B₃]; fun_prop)
    have hint_right :
        IntegrableOn (fun w ↦ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ c * ψ w ^ 2)
          (Ico (0 : ℝ) 1) volume :=
      integrableOn_Ico_of_continuous (by rw [hψ_eq]; fun_prop)
    have hψsq_int : (∫ w in Ico (0 : ℝ) 1, ψ w ^ 2) = 1 := by
      rw [← integral_parryMeasure_two (fun w ↦ ψ w ^ 2)]
      exact integral_coordObservable_sq_parryMeasure hβ2
    rw [hcongr, integral_add hint_left hint_right, integral_const_mul, integral_const_mul,
      setIntegral_bernoulli3_mul_bernoulli1, hψsq_int]
    ring
  rw [hstep1, hstep2, hr_c, hstep3]
  ring

/-- Exact fourth-order joint cumulant for `coordObservable (Dynamics.parryMeasure 2)` under
`Dynamics.betaMap 2` for ordered time indices $t_1 \le t_2 \le t_3 \le t_4$:
$\kappa_4(t_1, t_2, t_3, t_4) = -\frac{6}{5} 2^{-(t_2 - t_1)} 4^{-(t_3 - t_2)} 8^{-(t_4 - t_3)}$. -/
theorem fourthCumulant_betaMap_two_coordObservable_of_le
    {t₁ t₂ t₃ t₄ : ℕ} (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) (h34 : t₃ ≤ t₄) :
    fourthCumulant (Dynamics.betaMap (2 : ℝ)) (Dynamics.parryMeasure (2 : ℝ))
        (coordObservable (Dynamics.parryMeasure (2 : ℝ))) t₁ t₂ t₃ t₄ =
      -(6 / 5 : ℝ) * (1 / 2 : ℝ) ^ (t₂ - t₁) * (1 / 4 : ℝ) ^ (t₃ - t₂) *
        (1 / 8 : ℝ) ^ (t₄ - t₃) := by
  let T := Dynamics.betaMap (2 : ℝ)
  let μ := Dynamics.parryMeasure (2 : ℝ)
  let ψ := coordObservable μ
  have hT : MeasurePreserving T μ μ := measurePreserving_betaMap_two
  have hψ : Measurable ψ := measurable_coordObservable _
  let a : ℕ := t₂ - t₁
  let b : ℕ := t₃ - t₂
  let c : ℕ := t₄ - t₃
  have ht1 : t₁ = 0 + t₁ := by omega
  have ht2 : t₂ = a + t₁ := by omega
  have ht3 : t₃ = a + b + t₁ := by omega
  have ht4 : t₄ = a + b + c + t₁ := by omega
  conv_lhs => rw [ht1, ht2, ht3, ht4]
  rw [fourthCumulant_add_shift hT hψ 0 a (a + b) (a + b + c) t₁, fourthCumulant_def]
  simp only [Function.iterate_zero, id_eq]
  rw [integral_coordObservable_two_four_ordered a b c]
  have hpair (u v : ℕ) (huv : u ≤ v) :
      (∫ x, ψ ((T^[u]) x) * ψ ((T^[v]) x) ∂μ) = (1 / 2 : ℝ) ^ (v - u) := by
    rw [integral_iterate_mul_eq_autocorrelation hT hψ u v,
      show Int.natAbs ((u : ℤ) - (v : ℤ)) = v - u by omega,
      autocorrelation_betaMap_two_coordObservable]
  have h0a : (∫ x, ψ x * ψ ((T^[a]) x) ∂μ) = (1 / 2 : ℝ) ^ a := by
    simpa using hpair 0 a (Nat.zero_le _)
  have h0ab : (∫ x, ψ x * ψ ((T^[a + b]) x) ∂μ) = (1 / 2 : ℝ) ^ (a + b) := by
    simpa using hpair 0 (a + b) (Nat.zero_le _)
  have h0abc : (∫ x, ψ x * ψ ((T^[a + b + c]) x) ∂μ) = (1 / 2 : ℝ) ^ (a + b + c) := by
    simpa using hpair 0 (a + b + c) (Nat.zero_le _)
  rw [h0a, hpair (a + b) (a + b + c) (by omega), h0ab, hpair a (a + b + c) (by omega),
    h0abc, hpair a (a + b) (by omega)]
  simp only [show a + b + c - (a + b) = c by omega,
    show a + b + c - a = b + c by omega, show a + b - a = b by omega, pow_add]
  have hquarter : (1 / 4 : ℝ) ^ b = (1 / 2 : ℝ) ^ b * (1 / 2 : ℝ) ^ b := by
    rw [← mul_pow]
    norm_num
  rw [hquarter]
  ring

private lemma fourthCumulant_swap_24 (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ)
    (t₁ t₂ t₃ t₄ : ℕ) :
    fourthCumulant T μ ψ t₁ t₄ t₃ t₂ = fourthCumulant T μ ψ t₁ t₂ t₃ t₄ := by
  rw [← fourthCumulant_swap_23, ← fourthCumulant_swap_34, fourthCumulant_swap_23]

private lemma fourthCumulant_swap_fin4 (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ)
    (i j : Fin 4) (v : Fin 4 → ℕ) :
    fourthCumulant T μ ψ (v (Equiv.swap i j 0)) (v (Equiv.swap i j 1))
        (v (Equiv.swap i j 2)) (v (Equiv.swap i j 3)) =
      fourthCumulant T μ ψ (v 0) (v 1) (v 2) (v 3) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Equiv.swap_apply_def, Fin.isValue] <;>
    (repeat' split_ifs <;> try contradiction) <;>
    first
      | rfl
      | exact fourthCumulant_swap_12 T μ ψ _ _ _ _
      | exact fourthCumulant_swap_13 T μ ψ _ _ _ _
      | exact fourthCumulant_swap_14 T μ ψ _ _ _ _
      | exact fourthCumulant_swap_23 T μ ψ _ _ _ _
      | exact fourthCumulant_swap_24 T μ ψ _ _ _ _
      | exact fourthCumulant_swap_34 T μ ψ _ _ _ _

private lemma fourthCumulant_perm_fin4 (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ)
    (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℕ) :
    fourthCumulant T μ ψ (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) =
      fourthCumulant T μ ψ (v 0) (v 1) (v 2) (v 3) := by
  induction σ using Equiv.Perm.swap_induction_on generalizing v with
  | one => rfl
  | swap_mul σ i j _ ih =>
    simpa [Equiv.Perm.mul_apply] using
      (ih (v ∘ Equiv.swap i j)).trans (fourthCumulant_swap_fin4 T μ ψ i j v)

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {g : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion g, f x) ≤ ∑ a ∈ s, ∑ x ∈ g a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion :
        (∑ x ∈ g a ∪ s.biUnion g, f x) ≤ (∑ x ∈ g a, f x) + ∑ x ∈ s.biUnion g, f x := by
      rw [← Finset.sum_union_inter (f := f)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ hf x)
    exact hunion.trans (add_le_add le_rfl ih)

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    (∑ k ∈ Finset.range M, r ^ k) ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  rw [show (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) by
    have hrne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
    have h1ne : 1 - r ≠ 0 := h1.ne'
    field_simp
    ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr0 M)) h1.le

/-- Uniform $\ell^1$ summability of the fourth-order joint cumulants for
`coordObservable (Dynamics.parryMeasure 2)` under `Dynamics.betaMap 2`, with bound
$K_4 = 3072 / 35$. -/
theorem hasSummableFourthCumulants_betaMap_two_coordObservable :
    HasSummableFourthCumulants (Dynamics.betaMap (2 : ℝ))
      (Dynamics.parryMeasure (2 : ℝ))
      (coordObservable (Dynamics.parryMeasure (2 : ℝ))) (3072 / 35) where
  nonneg_K₄ := by norm_num
  sum_abs_fourthCumulant_le t₁ S := by
    let T := Dynamics.betaMap (2 : ℝ)
    let μ := Dynamics.parryMeasure (2 : ℝ)
    let ψ := coordObservable μ
    let vec : ℕ × ℕ × ℕ → Fin 4 → ℕ := fun x ↦ ![t₁, x.1, x.2.1, x.2.2]
    let f : ℕ × ℕ × ℕ → ℝ := fun x ↦ |fourthCumulant T μ ψ t₁ x.1 x.2.1 x.2.2|
    let S3 : Finset (ℕ × ℕ × ℕ) := S ×ˢ (S ×ˢ S)
    let P : Equiv.Perm (Fin 4) → Finset (ℕ × ℕ × ℕ) := fun σ ↦
      S3.filter fun x ↦
        vec x (σ 0) ≤ vec x (σ 1) ∧ vec x (σ 1) ≤ vec x (σ 2) ∧ vec x (σ 2) ≤ vec x (σ 3)
    have hsub : S3 ⊆ Finset.univ.biUnion P := by
      intro x hx
      refine Finset.mem_biUnion.mpr ⟨Tuple.sort (vec x), Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hmono := Tuple.monotone_sort (vec x)
      exact ⟨hmono (by decide), hmono (by decide), hmono (by decide)⟩
    have hcover : (∑ x ∈ S3, f x) ≤ ∑ σ : Equiv.Perm (Fin 4), ∑ x ∈ P σ, f x :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans
        (sum_biUnion_le_of_nonneg fun _ ↦ abs_nonneg _)
    let M : ℕ := S.sup id + t₁ + 1
    let box : Finset (ℕ × ℕ × ℕ) := Finset.range M ×ˢ (Finset.range M ×ˢ Finset.range M)
    let g : ℕ × ℕ × ℕ → ℝ := fun d ↦
      (6 / 5 : ℝ) * (1 / 2 : ℝ) ^ d.1 * (1 / 4 : ℝ) ^ d.2.1 * (1 / 8 : ℝ) ^ d.2.2
    have hbox_sum : (∑ d ∈ box, g d) ≤ 128 / 35 := by
      have hfactor :
          (∑ d ∈ box, g d) =
            (6 / 5 : ℝ) *
              ((∑ a ∈ Finset.range M, (1 / 2 : ℝ) ^ a) *
                ((∑ b ∈ Finset.range M, (1 / 4 : ℝ) ^ b) *
                  (∑ c ∈ Finset.range M, (1 / 8 : ℝ) ^ c))) := by
        calc (∑ d ∈ box, g d)
            = ∑ a ∈ Finset.range M, ∑ bc ∈ Finset.range M ×ˢ Finset.range M, g (a, bc) := by
              dsimp [box]; rw [Finset.sum_product]
          _ = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, ∑ c ∈ Finset.range M,
                (6 / 5 : ℝ) * (1 / 2 : ℝ) ^ a * (1 / 4 : ℝ) ^ b * (1 / 8 : ℝ) ^ c := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_product]
          _ = ∑ a ∈ Finset.range M, (6 / 5 : ℝ) * (1 / 2 : ℝ) ^ a *
                ((∑ b ∈ Finset.range M, (1 / 4 : ℝ) ^ b) *
                  (∑ c ∈ Finset.range M, (1 / 8 : ℝ) ^ c)) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = (6 / 5 : ℝ) *
                ((∑ a ∈ Finset.range M, (1 / 2 : ℝ) ^ a) *
                  ((∑ b ∈ Finset.range M, (1 / 4 : ℝ) ^ b) *
                    (∑ c ∈ Finset.range M, (1 / 8 : ℝ) ^ c))) := by
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hfactor]
      have ha := geom_sum_le_inv_one_sub (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) M
      have hb := geom_sum_le_inv_one_sub (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num) M
      have hc := geom_sum_le_inv_one_sub (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num) M
      have hsum_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ ∑ k ∈ Finset.range M, r ^ k :=
        fun r hr ↦ Finset.sum_nonneg fun k _ ↦ pow_nonneg hr k
      have hbc :
          (∑ b ∈ Finset.range M, (1 / 4 : ℝ) ^ b) * (∑ c ∈ Finset.range M, (1 / 8 : ℝ) ^ c) ≤
            (1 / (1 - 1 / 4 : ℝ)) * (1 / (1 - 1 / 8 : ℝ)) :=
        mul_le_mul hb hc (hsum_nn _ (by norm_num)) (by norm_num)
      have habc :
          (∑ a ∈ Finset.range M, (1 / 2 : ℝ) ^ a) *
              ((∑ b ∈ Finset.range M, (1 / 4 : ℝ) ^ b) *
                (∑ c ∈ Finset.range M, (1 / 8 : ℝ) ^ c)) ≤
            (1 / (1 - 1 / 2 : ℝ)) * ((1 / (1 - 1 / 4 : ℝ)) * (1 / (1 - 1 / 8 : ℝ))) :=
        mul_le_mul ha hbc (mul_nonneg (hsum_nn _ (by norm_num)) (hsum_nn _ (by norm_num)))
          (by norm_num)
      linarith
    have hperm_bound : ∀ σ : Equiv.Perm (Fin 4), (∑ x ∈ P σ, f x) ≤ 128 / 35 := by
      intro σ
      let φ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x ↦
        (vec x (σ 1) - vec x (σ 0), vec x (σ 2) - vec x (σ 1), vec x (σ 3) - vec x (σ 2))
      have hmaps : (P σ).image φ ⊆ box := by
        intro d hd
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hxS3, _⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hxS3
        obtain ⟨hx21, hx22⟩ := Finset.mem_product.mp hx2
        have h1 : x.1 ≤ S.sup id := Finset.le_sup (f := id) hx1
        have h2 : x.2.1 ≤ S.sup id := Finset.le_sup (f := id) hx21
        have h3 : x.2.2 ≤ S.sup id := Finset.le_sup (f := id) hx22
        have hlt (i : Fin 4) : vec x i < M := by
          fin_cases i <;> dsimp [vec, M] <;> omega
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩⟩
        · dsimp [φ]; exact lt_of_le_of_lt (Nat.sub_le _ _) (hlt (σ 1))
        · dsimp [φ]; exact lt_of_le_of_lt (Nat.sub_le _ _) (hlt (σ 2))
        · dsimp [φ]; exact lt_of_le_of_lt (Nat.sub_le _ _) (hlt (σ 3))
      have hinj : Set.InjOn φ ↑(P σ) := by
        intro x hx y hy hxy
        obtain ⟨_, hx01, hx12, hx23⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        obtain ⟨_, hy01, hy12, hy23⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        have hd1 : vec x (σ 1) - vec x (σ 0) = vec y (σ 1) - vec y (σ 0) :=
          congrArg Prod.fst hxy
        have hd2 : vec x (σ 2) - vec x (σ 1) = vec y (σ 2) - vec y (σ 1) :=
          congrArg (fun p ↦ p.2.1) hxy
        have hd3 : vec x (σ 3) - vec x (σ 2) = vec y (σ 3) - vec y (σ 2) :=
          congrArg (fun p ↦ p.2.2) hxy
        obtain ⟨k₀, hk₀_eq⟩ : ∃ k : Fin 4, σ k = 0 := ⟨σ.symm 0, by simp⟩
        have hk₀ : vec x (σ k₀) = vec y (σ k₀) := by
          rw [hk₀_eq]
          rfl
        have h0_eq : vec x (σ 0) = vec y (σ 0) := by
          fin_cases k₀
          · exact hk₀
          · simp only [Fin.mk_one] at hk₀; omega
          · change vec x (σ 2) = vec y (σ 2) at hk₀; omega
          · change vec x (σ 3) = vec y (σ 3) at hk₀; omega
        have hcomp : ∀ k : Fin 4, vec x (σ k) = vec y (σ k) := fun k ↦ by
          fin_cases k
          · exact h0_eq
          · change vec x (σ 1) = vec y (σ 1); omega
          · change vec x (σ 2) = vec y (σ 2); omega
          · change vec x (σ 3) = vec y (σ 3); omega
        have hvec : ∀ i : Fin 4, vec x i = vec y i := fun i ↦ by
          simpa using hcomp (σ.symm i)
        ext
        · exact hvec 1
        · exact hvec 2
        · exact hvec 3
      have hcongr : (∑ x ∈ P σ, f x) = ∑ x ∈ P σ, g (φ x) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        obtain ⟨_, h01, h12, h23⟩ := Finset.mem_filter.mp hx
        have hperm :
            fourthCumulant T μ ψ (vec x (σ 0)) (vec x (σ 1)) (vec x (σ 2)) (vec x (σ 3)) =
              fourthCumulant T μ ψ t₁ x.1 x.2.1 x.2.2 :=
          fourthCumulant_perm_fin4 T μ ψ σ (vec x)
        dsimp [f, g, φ]
        rw [← hperm, fourthCumulant_betaMap_two_coordObservable_of_le h01 h12 h23,
          show -(6 / 5 : ℝ) * (1 / 2 : ℝ) ^ (vec x (σ 1) - vec x (σ 0)) *
              (1 / 4 : ℝ) ^ (vec x (σ 2) - vec x (σ 1)) *
              (1 / 8 : ℝ) ^ (vec x (σ 3) - vec x (σ 2)) =
            -g (φ x) by dsimp [g, φ]; ring,
          abs_neg, abs_of_nonneg (by dsimp [g]; positivity)]
      calc (∑ x ∈ P σ, f x)
          = ∑ x ∈ P σ, g (φ x) := hcongr
        _ = ∑ d ∈ (P σ).image φ, g d := (Finset.sum_image hinj).symm
        _ ≤ ∑ d ∈ box, g d :=
            Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ ↦ by dsimp [g]; positivity)
        _ ≤ 128 / 35 := hbox_sum
    have hS_eq :
        (∑ t₂ ∈ S, ∑ t₃ ∈ S, ∑ t₄ ∈ S, |fourthCumulant T μ ψ t₁ t₂ t₃ t₄|) =
          ∑ x ∈ S3, f x := by
      dsimp [S3, f]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
      rw [Finset.sum_product]
    rw [hS_eq]
    calc ∑ x ∈ S3, f x
        ≤ ∑ σ : Equiv.Perm (Fin 4), ∑ x ∈ P σ, f x := hcover
      _ ≤ ∑ _σ : Equiv.Perm (Fin 4), (128 / 35 : ℝ) :=
          Finset.sum_le_sum fun σ _ ↦ hperm_bound σ
      _ = 3072 / 35 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          norm_num

/-- Concrete verification of `HasFourPointDecay` with exact parameters $C_4 = 16 / 5$ and
$\theta = 1 / 2$ for `coordObservable (Dynamics.parryMeasure 2)` under `Dynamics.betaMap 2`. -/
theorem hasFourPointDecay_betaMap_two_coordObservable :
    HasFourPointDecay (Dynamics.betaMap (2 : ℝ)) (Dynamics.parryMeasure (2 : ℝ))
      (coordObservable (Dynamics.parryMeasure (2 : ℝ))) (16 / 5) (1 / 2) where
  nonneg_C₄ := by norm_num
  nonneg_θ := by norm_num
  θ_lt_one := by norm_num
  abs_cov_pair_le a b c hab hbc := by
    let T := Dynamics.betaMap (2 : ℝ)
    let μ := Dynamics.parryMeasure (2 : ℝ)
    let ψ := coordObservable μ
    have : IsProbabilityMeasure μ :=
      Dynamics.isProbabilityMeasure_parryMeasure (by norm_num : (1 : ℝ) < 2)
    have hT : MeasurePreserving T μ μ := measurePreserving_betaMap_two
    have hψ : Measurable ψ := measurable_coordObservable _
    have haeB : ∀ᵐ x ∂μ, |ψ x| ≤ 1 / coordStdDev μ :=
      ae_abs_coordObservable_parryMeasure_le (by norm_num : (1 : ℝ) < 2)
    have hwick := covariance_mul_eq_wick_add_fourthCumulant hT hψ haeB 0 a b c
    have hcov_eq :
        covariance (fun x ↦ ψ x * ψ ((T^[a]) x)) (fun x ↦ ψ ((T^[b]) x) * ψ ((T^[c]) x)) μ =
          (1 / 2 : ℝ) ^ b * (1 / 2 : ℝ) ^ (c - a) +
            (1 / 2 : ℝ) ^ c * (1 / 2 : ℝ) ^ (b - a) -
            (6 / 5 : ℝ) * (1 / 2 : ℝ) ^ a * (1 / 4 : ℝ) ^ (b - a) * (1 / 8 : ℝ) ^ (c - b) := by
      have h0 : (fun x ↦ ψ x * ψ ((T^[a]) x)) = fun x ↦ ψ ((T^[0]) x) * ψ ((T^[a]) x) := by
        simp
      rw [h0, hwick]
      simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
      rw [show Int.natAbs ((a : ℤ) - (c : ℤ)) = c - a by omega,
        show Int.natAbs ((a : ℤ) - (b : ℤ)) = b - a by omega,
        autocorrelation_betaMap_two_coordObservable,
        autocorrelation_betaMap_two_coordObservable,
        autocorrelation_betaMap_two_coordObservable,
        autocorrelation_betaMap_two_coordObservable,
        fourthCumulant_betaMap_two_coordObservable_of_le (Nat.zero_le a) hab hbc]
      simp only [Nat.sub_zero]
      ring
    rw [hcov_eq]
    have hhalf_le : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (b - a) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hca_le : (1 / 2 : ℝ) ^ (c - a) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hc_le : (1 / 2 : ℝ) ^ c ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have ha_le : (1 / 2 : ℝ) ^ a ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hcb_le : (1 / 8 : ℝ) ^ (c - b) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hq_le : (1 / 4 : ℝ) ^ (b - a) ≤ (1 / 2 : ℝ) ^ (b - a) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (b - a)
    have h1 : (1 / 2 : ℝ) ^ b * (1 / 2 : ℝ) ^ (c - a) ≤ (1 / 2 : ℝ) ^ (b - a) :=
      (mul_le_mul_of_nonneg_left hca_le (by positivity)).trans (by simpa using hhalf_le)
    have h2 : (1 / 2 : ℝ) ^ c * (1 / 2 : ℝ) ^ (b - a) ≤ (1 / 2 : ℝ) ^ (b - a) :=
      (mul_le_mul_of_nonneg_right hc_le (by positivity)).trans (by simp)
    have h3 :
        (6 / 5 : ℝ) * (1 / 2 : ℝ) ^ a * (1 / 4 : ℝ) ^ (b - a) * (1 / 8 : ℝ) ^ (c - b) ≤
          (6 / 5 : ℝ) * (1 / 2 : ℝ) ^ (b - a) := by
      calc (6 / 5 : ℝ) * (1 / 2 : ℝ) ^ a * (1 / 4 : ℝ) ^ (b - a) * (1 / 8 : ℝ) ^ (c - b)
          ≤ (6 / 5 : ℝ) * 1 * (1 / 4 : ℝ) ^ (b - a) * 1 := by
            gcongr
        _ = (6 / 5 : ℝ) * (1 / 4 : ℝ) ^ (b - a) := by ring
        _ ≤ (6 / 5 : ℝ) * (1 / 2 : ℝ) ^ (b - a) := by gcongr
    have htri :
        |(1 / 2 : ℝ) ^ b * (1 / 2 : ℝ) ^ (c - a) + (1 / 2 : ℝ) ^ c * (1 / 2 : ℝ) ^ (b - a) -
            (6 / 5 : ℝ) * (1 / 2 : ℝ) ^ a * (1 / 4 : ℝ) ^ (b - a) * (1 / 8 : ℝ) ^ (c - b)| ≤
          |(1 / 2 : ℝ) ^ b * (1 / 2 : ℝ) ^ (c - a) + (1 / 2 : ℝ) ^ c * (1 / 2 : ℝ) ^ (b - a)| +
            |(6 / 5 : ℝ) * (1 / 2 : ℝ) ^ a * (1 / 4 : ℝ) ^ (b - a) * (1 / 8 : ℝ) ^ (c - b)| :=
      abs_sub _ _
    refine htri.trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    linarith

end Papers.arxiv_2608_13078
