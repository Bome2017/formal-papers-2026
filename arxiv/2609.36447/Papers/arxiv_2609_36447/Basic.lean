module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ByoungSeon Choi, M. Y. Choi, "Derivation of
   the General Solution of the Black-Scholes Boundary-Value Problem", arXiv:2609.36447 (v1),
   https://arxiv.org/abs/2609.36447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Finance.BlackScholes.Basic
public import TauCeti.Probability.Finance.BlackScholes.Extension
public import TauCeti.Probability.Finance.BlackScholes.Greeks
public import TauCeti.Probability.Finance.BlackScholes.Limits
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Black–Scholes PDE, classical prices, and reduction to the heat equation

This module formalizes the foundational PDE framework, classical Black–Scholes option prices,
and the change of variables to the Kolmogorov–Fokker–Planck (heat) equation from
ByoungSeon Choi and M. Y. Choi, *Derivation of the General Solution of the Black–Scholes
Boundary-Value Problem* (`arXiv:2609.36447v1`).

## Main declarations

* `Papers.«arxiv-2609.36447».bsPdeResidual`, `IsBlackScholesSolutionAt`,
  `IsBlackScholesSolutionOn`, `IsBlackScholesSolution`: the Black–Scholes PDE and its
  linearity properties.
* `Papers.«arxiv-2609.36447».HasCallTerminalCondition`,
  `HasAllSpotCallTerminalCondition`, `HasPutTerminalCondition`: European call and put terminal
  conditions at maturity `T`, together with remaining-maturity bridges `τ = T - t`.
* `Papers.«arxiv-2609.36447».stdNormalPDF`, `stdNormalCDF`, `normalPDF`, `d1`, `d2`, `wBS`, `pBS`,
  `digitalCallPrice`: canonical Gaussian and Black–Scholes quantities built on `TauCeti` and
  `Mathlib`, together with PDE and terminal-condition theorems.
* `Papers.«arxiv-2609.36447».kfpPdeResidual`, `IsHeatSolutionAt`, `IsHeatSolutionOn`,
  `IsHeatSolution`: the Kolmogorov–Fokker–Planck (heat) equation and its linearity properties.
* `Papers.«arxiv-2609.36447».kParam`, `yOfW`, `wOfY`, `wOfY_yOfW`, `yOfW_wOfY`,
  `wOfY_isBlackScholesSolution_of_isHeatSolution`, `yOfW_isHeatSolution_of_isBlackScholesSolution`:
  the exact change of variables relating classical Black–Scholes solutions on `(0, ∞) × (-∞, T)`
  and heat solutions on `ℝ × (0, ∞)`.
* `Papers.«arxiv-2609.36447».yInit`, `yFund`: the transformed initial payoff and fundamental heat
  solution integral.

## Source correspondence

From `CC_SolutionDerivationMM.tex` (`arXiv:2609.36447v1`):
* Equation `\label{Eq:BS PDE101}`: `bsPdeResidual`, `IsBlackScholesSolutionAt`,
  `IsBlackScholesSolutionOn`, `IsBlackScholesSolution`.
* Equation `\label{Eq:Terminal Condition101}`: `HasCallTerminalCondition`,
  `HasAllSpotCallTerminalCondition`.
* Equations `\label{Eq:BS Formula}`, `\label{Eq:BS Equation101}`, `\label{Eq:BS Equation102}`:
  `d1`, `d2`, `wBS`, `wBS_isBlackScholesSolution`, `wBS_hasCallTerminalCondition`.
* Equations `\label{Eq:NewGS101}`, `\label{Eq:NewGS102}`, `\label{Eq:Heat PDE102}`:
  `kParam`, `yOfW`, `wOfY`, `kfpPdeResidual`, `IsHeatSolution`,
  `wOfY_isBlackScholesSolution_of_isHeatSolution`, `yOfW_isHeatSolution_of_isBlackScholesSolution`.
* Equations `\label{Eq:Terminal Condition102}`, `\label{Eq:NewGS103}`: `yInit`, `yFund`.

All results in this module are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_36447

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.BlackScholes TauCeti.Probability
open scoped NNReal Topology

/-! ### Helper lemmas for derivatives of linear combinations -/

private lemma deriv_const_mul_eq {f : ℝ → ℝ} (c x : ℝ) :
    deriv (fun z ↦ c * f z) x = c * deriv f x := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hf : DifferentiableAt ℝ f x
    · exact (hf.hasDerivAt.const_mul c).deriv
    · have hcf : ¬ DifferentiableAt ℝ (fun z ↦ c * f z) x := by
        intro h
        apply hf
        have h' := h.const_mul c⁻¹
        simpa [hc] using h'
      rw [deriv_zero_of_not_differentiableAt hcf, deriv_zero_of_not_differentiableAt hf, mul_zero]

private lemma deriv_add_eventuallyEq {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y) :
    deriv (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ deriv f y + deriv g y := by
  filter_upwards [hf, hg] with y hyf hyg
  exact deriv_add hyf hyg

private lemma deriv_sub_eventuallyEq {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y) :
    deriv (fun y ↦ f y - g y) =ᶠ[𝓝 x] fun y ↦ deriv f y - deriv g y := by
  filter_upwards [hf, hg] with y hyf hyg
  exact deriv_sub hyf hyg

/-! ### Black–Scholes PDE -/

/-- Residual of the Black–Scholes partial differential equation for `w` at spot `x` and
calendar time `t`, with interest rate `r` and volatility `v`. -/
def bsPdeResidual (r v : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun u ↦ w x u) t -
    (r * w x t - r * x * deriv (fun y ↦ w y t) x -
      1 / 2 * v ^ 2 * x ^ 2 * deriv (deriv (fun y ↦ w y t)) x)

/-- Unfolding lemma for `bsPdeResidual`. -/
theorem bsPdeResidual_def (r v : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    bsPdeResidual r v w x t =
      deriv (fun u ↦ w x u) t -
        (r * w x t - r * x * deriv (fun y ↦ w y t) x -
          1 / 2 * v ^ 2 * x ^ 2 * deriv (deriv (fun y ↦ w y t)) x) :=
  rfl

/-- Algebraic rearrangement of `bsPdeResidual` into the form used in `TauCeti.BlackScholes`. -/
theorem bsPdeResidual_eq (r v : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    bsPdeResidual r v w x t =
      deriv (fun u ↦ w x u) t + v ^ 2 * x ^ 2 / 2 * deriv (deriv (fun y ↦ w y t)) x +
        r * (x * deriv (fun y ↦ w y t) x - w x t) := by
  rw [bsPdeResidual_def]
  ring

/-- Vanishing of `bsPdeResidual` is equivalent to the standard Black–Scholes PDE identity. -/
theorem bsPdeResidual_eq_zero_iff (r v : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    bsPdeResidual r v w x t = 0 ↔
      deriv (fun u ↦ w x u) t + v ^ 2 * x ^ 2 / 2 * deriv (deriv (fun y ↦ w y t)) x +
        r * (x * deriv (fun y ↦ w y t) x - w x t) = 0 := by
  rw [bsPdeResidual_eq]

/-- Pointwise classical solution predicate for the Black–Scholes PDE at `(x, t)`. -/
def IsBlackScholesSolutionAt (r v : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun u ↦ w x u) t ∧
    DifferentiableAt ℝ (fun y ↦ w y t) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x ∧
    bsPdeResidual r v w x t = 0

/-- Unfolding lemma for `IsBlackScholesSolutionAt`. -/
theorem isBlackScholesSolutionAt_def (r v : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsBlackScholesSolutionAt r v w x t =
      (DifferentiableAt ℝ (fun u ↦ w x u) t ∧
        DifferentiableAt ℝ (fun y ↦ w y t) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x ∧
        bsPdeResidual r v w x t = 0) :=
  rfl

/-- Characterization of `IsBlackScholesSolutionAt`. -/
theorem isBlackScholesSolutionAt_iff (r v : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsBlackScholesSolutionAt r v w x t ↔
      DifferentiableAt ℝ (fun u ↦ w x u) t ∧
        DifferentiableAt ℝ (fun y ↦ w y t) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x ∧
        bsPdeResidual r v w x t = 0 :=
  Iff.rfl

/-- Classical Black–Scholes solution on an arbitrary subset `S ⊆ ℝ × ℝ`. -/
def IsBlackScholesSolutionOn (r v : ℝ) (w : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ x t, (x, t) ∈ S → IsBlackScholesSolutionAt r v w x t

/-- Unfolding lemma for `IsBlackScholesSolutionOn`. -/
theorem isBlackScholesSolutionOn_def (r v : ℝ) (w : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsBlackScholesSolutionOn r v w S =
      (∀ x t, (x, t) ∈ S → IsBlackScholesSolutionAt r v w x t) :=
  rfl

/-- Characterization of `IsBlackScholesSolutionOn`. -/
theorem isBlackScholesSolutionOn_iff (r v : ℝ) (w : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsBlackScholesSolutionOn r v w S ↔
      ∀ x t, (x, t) ∈ S → IsBlackScholesSolutionAt r v w x t :=
  Iff.rfl

/-- Classical Black–Scholes solution on the pricing domain `(0, ∞) × (-∞, T)`. -/
def IsBlackScholesSolution (r v T : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  IsBlackScholesSolutionOn r v w (Set.Ioi 0 ×ˢ Set.Iio T)

/-- Unfolding lemma for `IsBlackScholesSolution`. -/
theorem isBlackScholesSolution_def (r v T : ℝ) (w : ℝ → ℝ → ℝ) :
    IsBlackScholesSolution r v T w =
      IsBlackScholesSolutionOn r v w (Set.Ioi 0 ×ˢ Set.Iio T) :=
  rfl

/-- Characterization of `IsBlackScholesSolution`. -/
theorem isBlackScholesSolution_iff (r v T : ℝ) (w : ℝ → ℝ → ℝ) :
    IsBlackScholesSolution r v T w ↔
      ∀ x t, 0 < x → t < T → IsBlackScholesSolutionAt r v w x t :=
  ⟨fun h x t hx ht ↦ h x t ⟨hx, ht⟩, fun h x t hmem ↦ h x t hmem.1 hmem.2⟩

/-- The zero function satisfies the Black–Scholes PDE at every point. -/
theorem IsBlackScholesSolutionAt.zero (r v x t : ℝ) :
    IsBlackScholesSolutionAt r v (fun _ _ ↦ 0) x t := by
  refine ⟨differentiableAt_const 0, differentiableAt_const 0, ?_, ?_⟩
  · simp [differentiableAt_const]
  · simp [bsPdeResidual_def]

/-- The zero function satisfies the Black–Scholes PDE on any set. -/
theorem IsBlackScholesSolutionOn.zero (r v : ℝ) (S : Set (ℝ × ℝ)) :
    IsBlackScholesSolutionOn r v (fun _ _ ↦ 0) S :=
  fun x t _ ↦ IsBlackScholesSolutionAt.zero r v x t

/-- The zero function is a Black–Scholes solution on `(0, ∞) × (-∞, T)`. -/
theorem IsBlackScholesSolution.zero (r v T : ℝ) :
    IsBlackScholesSolution r v T (fun _ _ ↦ 0) :=
  IsBlackScholesSolutionOn.zero r v _

/-- Scalar multiples of pointwise Black–Scholes solutions remain pointwise solutions. -/
theorem IsBlackScholesSolutionAt.const_mul {r v : ℝ} {w : ℝ → ℝ → ℝ} {x t : ℝ} (c : ℝ)
    (hw : IsBlackScholesSolutionAt r v w x t) :
    IsBlackScholesSolutionAt r v (fun y s ↦ c * w y s) x t := by
  rcases hw with ⟨ht, hx, hxx, hpde⟩
  have h1 : deriv (fun u ↦ c * w x u) t = c * deriv (fun u ↦ w x u) t :=
    deriv_const_mul_eq c t
  have h2 : deriv (fun y ↦ c * w y t) x = c * deriv (fun y ↦ w y t) x :=
    deriv_const_mul_eq c x
  have h3 : (deriv (fun y ↦ c * w y t)) = fun y ↦ c * deriv (fun z ↦ w z t) y :=
    funext (deriv_const_mul_eq c)
  refine ⟨ht.const_mul c, hx.const_mul c, ?_, ?_⟩
  · rw [h3]
    exact hxx.const_mul c
  · rw [bsPdeResidual_def, h1, h2, h3, deriv_const_mul_eq c x]
    rw [bsPdeResidual_def] at hpde
    linear_combination c * hpde

/-- Scalar multiples of Black–Scholes solutions on `S` remain solutions on `S`. -/
theorem IsBlackScholesSolutionOn.const_mul {r v : ℝ} {w : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} (c : ℝ)
    (hw : IsBlackScholesSolutionOn r v w S) :
    IsBlackScholesSolutionOn r v (fun y s ↦ c * w y s) S :=
  fun x t hmem ↦ (hw x t hmem).const_mul c

/-- Scalar multiples of Black–Scholes solutions remain solutions. -/
theorem IsBlackScholesSolution.const_mul {r v T : ℝ} {w : ℝ → ℝ → ℝ} (c : ℝ)
    (hw : IsBlackScholesSolution r v T w) :
    IsBlackScholesSolution r v T (fun y s ↦ c * w y s) :=
  IsBlackScholesSolutionOn.const_mul c hw

/-- Sums of pointwise Black–Scholes solutions with neighborhood spot differentiability remain
pointwise solutions. -/
theorem IsBlackScholesSolutionAt.add {r v : ℝ} {w₁ w₂ : ℝ → ℝ → ℝ} {x t : ℝ}
    (h₁ : IsBlackScholesSolutionAt r v w₁ x t) (h₂ : IsBlackScholesSolutionAt r v w₂ x t)
    (hd₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ w₁ z t) y)
    (hd₂ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ w₂ z t) y) :
    IsBlackScholesSolutionAt r v (fun y s ↦ w₁ y s + w₂ y s) x t := by
  rcases h₁ with ⟨ht₁, hx₁, hxx₁, hpde₁⟩
  rcases h₂ with ⟨ht₂, hx₂, hxx₂, hpde₂⟩
  have hdt : deriv (fun u ↦ w₁ x u + w₂ x u) t =
      deriv (fun u ↦ w₁ x u) t + deriv (fun u ↦ w₂ x u) t := deriv_add ht₁ ht₂
  have hdx : deriv (fun y ↦ w₁ y t + w₂ y t) x =
      deriv (fun y ↦ w₁ y t) x + deriv (fun y ↦ w₂ y t) x := deriv_add hx₁ hx₂
  have hdxx : deriv (fun y ↦ deriv (fun z ↦ w₁ z t) y + deriv (fun z ↦ w₂ z t) y) x =
      deriv (deriv (fun y ↦ w₁ y t)) x + deriv (deriv (fun y ↦ w₂ y t)) x := deriv_add hxx₁ hxx₂
  have hev := deriv_add_eventuallyEq hd₁ hd₂
  refine ⟨ht₁.add ht₂, hx₁.add hx₂, ?_, ?_⟩
  · exact (hev.differentiableAt_iff.2 (hxx₁.add hxx₂))
  · rw [bsPdeResidual_def, hdt, hdx, hev.deriv_eq, hdxx]
    rw [bsPdeResidual_def] at hpde₁ hpde₂
    linear_combination hpde₁ + hpde₂

/-- Differences of pointwise Black–Scholes solutions with neighborhood spot differentiability
remain pointwise solutions. -/
theorem IsBlackScholesSolutionAt.sub {r v : ℝ} {w₁ w₂ : ℝ → ℝ → ℝ} {x t : ℝ}
    (h₁ : IsBlackScholesSolutionAt r v w₁ x t) (h₂ : IsBlackScholesSolutionAt r v w₂ x t)
    (hd₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ w₁ z t) y)
    (hd₂ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ w₂ z t) y) :
    IsBlackScholesSolutionAt r v (fun y s ↦ w₁ y s - w₂ y s) x t := by
  rcases h₁ with ⟨ht₁, hx₁, hxx₁, hpde₁⟩
  rcases h₂ with ⟨ht₂, hx₂, hxx₂, hpde₂⟩
  have hdt : deriv (fun u ↦ w₁ x u - w₂ x u) t =
      deriv (fun u ↦ w₁ x u) t - deriv (fun u ↦ w₂ x u) t := deriv_sub ht₁ ht₂
  have hdx : deriv (fun y ↦ w₁ y t - w₂ y t) x =
      deriv (fun y ↦ w₁ y t) x - deriv (fun y ↦ w₂ y t) x := deriv_sub hx₁ hx₂
  have hdxx : deriv (fun y ↦ deriv (fun z ↦ w₁ z t) y - deriv (fun z ↦ w₂ z t) y) x =
      deriv (deriv (fun y ↦ w₁ y t)) x - deriv (deriv (fun y ↦ w₂ y t)) x := deriv_sub hxx₁ hxx₂
  have hev := deriv_sub_eventuallyEq hd₁ hd₂
  refine ⟨ht₁.sub ht₂, hx₁.sub hx₂, ?_, ?_⟩
  · exact (hev.differentiableAt_iff.2 (hxx₁.sub hxx₂))
  · rw [bsPdeResidual_def, hdt, hdx, hev.deriv_eq, hdxx]
    rw [bsPdeResidual_def] at hpde₁ hpde₂
    linear_combination hpde₁ - hpde₂

/-- Finite sums of pointwise Black–Scholes solutions with neighborhood spot differentiability
remain pointwise solutions. -/
theorem IsBlackScholesSolutionAt.sum {ι : Type*} {s : Finset ι} {r v : ℝ}
    {w : ι → ℝ → ℝ → ℝ} {x t : ℝ}
    (hw : ∀ i ∈ s, IsBlackScholesSolutionAt r v (w i) x t)
    (hd : ∀ i ∈ s, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ w i z t) y) :
    IsBlackScholesSolutionAt r v (fun y u ↦ ∑ i ∈ s, w i y u) x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsBlackScholesSolutionAt.zero r v x t
  | @insert a s ha ih =>
    have hwa := hw a (Finset.mem_insert_self a s)
    have hws := ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
    have hda := hd a (Finset.mem_insert_self a s)
    have hds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ ∑ i ∈ s, w i z t) y := by
      have hall : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, DifferentiableAt ℝ (fun z ↦ w i z t) y :=
        (Filter.eventually_all_finset s).2 fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
      filter_upwards [hall] with y hy
      exact DifferentiableAt.fun_sum hy
    simpa [Finset.sum_insert ha] using hwa.add hws hda hds

/-- Sums of Black–Scholes solutions on an open set `S` remain solutions on `S`. -/
theorem IsBlackScholesSolutionOn.add {r v : ℝ} {w₁ w₂ : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (h₁ : IsBlackScholesSolutionOn r v w₁ S)
    (h₂ : IsBlackScholesSolutionOn r v w₂ S) :
    IsBlackScholesSolutionOn r v (fun y s ↦ w₁ y s + w₂ y s) S := by
  intro x t hmem
  have hev : ∀ᶠ y in 𝓝 x, (y, t) ∈ S :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hS.mem_nhds hmem)
  refine (h₁ x t hmem).add (h₂ x t hmem) ?_ ?_ <;>
    · filter_upwards [hev] with y hy
      first | exact (h₁ y t hy).2.1 | exact (h₂ y t hy).2.1

/-- Differences of Black–Scholes solutions on an open set `S` remain solutions on `S`. -/
theorem IsBlackScholesSolutionOn.sub {r v : ℝ} {w₁ w₂ : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (h₁ : IsBlackScholesSolutionOn r v w₁ S)
    (h₂ : IsBlackScholesSolutionOn r v w₂ S) :
    IsBlackScholesSolutionOn r v (fun y s ↦ w₁ y s - w₂ y s) S := by
  intro x t hmem
  have hev : ∀ᶠ y in 𝓝 x, (y, t) ∈ S :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hS.mem_nhds hmem)
  refine (h₁ x t hmem).sub (h₂ x t hmem) ?_ ?_ <;>
    · filter_upwards [hev] with y hy
      first | exact (h₁ y t hy).2.1 | exact (h₂ y t hy).2.1

/-- Finite sums of Black–Scholes solutions on an open set `S` remain solutions on `S`. -/
theorem IsBlackScholesSolutionOn.sum {ι : Type*} {s : Finset ι} {r v : ℝ}
    {w : ι → ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hw : ∀ i ∈ s, IsBlackScholesSolutionOn r v (w i) S) :
    IsBlackScholesSolutionOn r v (fun y u ↦ ∑ i ∈ s, w i y u) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsBlackScholesSolutionOn.zero r v S
  | @insert a s ha ih =>
    have hwa := hw a (Finset.mem_insert_self a s)
    have hws := ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using hwa.add hS hws

/-- Sums of Black–Scholes solutions remain solutions. -/
theorem IsBlackScholesSolution.add {r v T : ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (h₁ : IsBlackScholesSolution r v T w₁) (h₂ : IsBlackScholesSolution r v T w₂) :
    IsBlackScholesSolution r v T (fun y s ↦ w₁ y s + w₂ y s) :=
  IsBlackScholesSolutionOn.add (isOpen_Ioi.prod isOpen_Iio) h₁ h₂

/-- Differences of Black–Scholes solutions remain solutions. -/
theorem IsBlackScholesSolution.sub {r v T : ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (h₁ : IsBlackScholesSolution r v T w₁) (h₂ : IsBlackScholesSolution r v T w₂) :
    IsBlackScholesSolution r v T (fun y s ↦ w₁ y s - w₂ y s) :=
  IsBlackScholesSolutionOn.sub (isOpen_Ioi.prod isOpen_Iio) h₁ h₂

/-- Finite sums of Black–Scholes solutions remain solutions. -/
theorem IsBlackScholesSolution.sum {ι : Type*} {s : Finset ι} {r v T : ℝ}
    {w : ι → ℝ → ℝ → ℝ} (hw : ∀ i ∈ s, IsBlackScholesSolution r v T (w i)) :
    IsBlackScholesSolution r v T (fun y u ↦ ∑ i ∈ s, w i y u) :=
  IsBlackScholesSolutionOn.sum (isOpen_Ioi.prod isOpen_Iio) hw

/-! ### Terminal conditions at maturity -/

private lemma tendsto_nhdsLT_iff_tendsto_nhdsGT_sub {T : ℝ} {f : ℝ → ℝ} {l : Filter ℝ} :
    Tendsto f (𝓝[<] T) l ↔ Tendsto (fun τ ↦ f (T - τ)) (𝓝[>] 0) l := by
  have hcont : Continuous (fun s : ℝ ↦ T - s) := continuous_const.sub continuous_id
  have h1 : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (hcont.continuousWithinAt (s := Set.Iio T) (x := T)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 ht
  have h2 : Tendsto (fun τ : ℝ ↦ T - τ) (𝓝[>] 0) (𝓝[<] T) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact sub_lt_self T hτ
  refine ⟨fun h ↦ h.comp h2, fun h ↦ ?_⟩
  exact (h.comp h1).congr fun t ↦ by simp [Function.comp_apply]

/-- European call terminal condition away from the strike: for every `x > 0` with `x ≠ K`,
`w(x, t) → (x - K)⁺` as `t ↑ T`. -/
def HasCallTerminalCondition (K T : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → x ≠ K → Tendsto (fun t ↦ w x t) (𝓝[<] T) (𝓝 (x - K)⁺)

/-- Unfolding lemma for `HasCallTerminalCondition`. -/
theorem hasCallTerminalCondition_def (K T : ℝ) (w : ℝ → ℝ → ℝ) :
    HasCallTerminalCondition K T w =
      (∀ x, 0 < x → x ≠ K → Tendsto (fun t ↦ w x t) (𝓝[<] T) (𝓝 (x - K)⁺)) :=
  rfl

/-- European call terminal condition at every positive spot, including `x = K`. -/
def HasAllSpotCallTerminalCondition (K T : ℝ) (w : ℝ → ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → Tendsto (fun t ↦ w x t) (𝓝[<] T) (𝓝 (x - K)⁺)

/-- Unfolding lemma for `HasAllSpotCallTerminalCondition`. -/
theorem hasAllSpotCallTerminalCondition_def (K T : ℝ) (w : ℝ → ℝ → ℝ) :
    HasAllSpotCallTerminalCondition K T w =
      (∀ x, 0 < x → Tendsto (fun t ↦ w x t) (𝓝[<] T) (𝓝 (x - K)⁺)) :=
  rfl

/-- All-spot terminal convergence implies away-from-strike terminal convergence. -/
theorem HasAllSpotCallTerminalCondition.hasCallTerminalCondition {K T : ℝ} {w : ℝ → ℝ → ℝ}
    (hw : HasAllSpotCallTerminalCondition K T w) :
    HasCallTerminalCondition K T w :=
  fun x hx _ ↦ hw x hx

/-- European put terminal condition away from the strike: for every `x > 0` with `x ≠ K`,
`p(x, t) → (K - x)⁺` as `t ↑ T`. -/
def HasPutTerminalCondition (K T : ℝ) (p : ℝ → ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → x ≠ K → Tendsto (fun t ↦ p x t) (𝓝[<] T) (𝓝 (K - x)⁺)

/-- Unfolding lemma for `HasPutTerminalCondition`. -/
theorem hasPutTerminalCondition_def (K T : ℝ) (p : ℝ → ℝ → ℝ) :
    HasPutTerminalCondition K T p =
      (∀ x, 0 < x → x ≠ K → Tendsto (fun t ↦ p x t) (𝓝[<] T) (𝓝 (K - x)⁺)) :=
  rfl

/-- Remaining-maturity characterization of `HasCallTerminalCondition` via `τ = T - t`. -/
theorem hasCallTerminalCondition_iff_tau (K T : ℝ) (w : ℝ → ℝ → ℝ) :
    HasCallTerminalCondition K T w ↔
      ∀ x, 0 < x → x ≠ K → Tendsto (fun τ ↦ w x (T - τ)) (𝓝[>] 0) (𝓝 (x - K)⁺) :=
  ⟨fun h x hx hxK ↦ tendsto_nhdsLT_iff_tendsto_nhdsGT_sub.1 (h x hx hxK),
   fun h x hx hxK ↦ tendsto_nhdsLT_iff_tendsto_nhdsGT_sub.2 (h x hx hxK)⟩

/-- Remaining-maturity characterization of `HasAllSpotCallTerminalCondition` via `τ = T - t`. -/
theorem hasAllSpotCallTerminalCondition_iff_tau (K T : ℝ) (w : ℝ → ℝ → ℝ) :
    HasAllSpotCallTerminalCondition K T w ↔
      ∀ x, 0 < x → Tendsto (fun τ ↦ w x (T - τ)) (𝓝[>] 0) (𝓝 (x - K)⁺) :=
  ⟨fun h x hx ↦ tendsto_nhdsLT_iff_tendsto_nhdsGT_sub.1 (h x hx),
   fun h x hx ↦ tendsto_nhdsLT_iff_tendsto_nhdsGT_sub.2 (h x hx)⟩

/-- Remaining-maturity characterization of `HasPutTerminalCondition` via `τ = T - t`. -/
theorem hasPutTerminalCondition_iff_tau (K T : ℝ) (p : ℝ → ℝ → ℝ) :
    HasPutTerminalCondition K T p ↔
      ∀ x, 0 < x → x ≠ K → Tendsto (fun τ ↦ p x (T - τ)) (𝓝[>] 0) (𝓝 (K - x)⁺) :=
  ⟨fun h x hx hxK ↦ tendsto_nhdsLT_iff_tendsto_nhdsGT_sub.1 (h x hx hxK),
   fun h x hx hxK ↦ tendsto_nhdsLT_iff_tendsto_nhdsGT_sub.2 (h x hx hxK)⟩

/-! ### Canonical Gaussian functions and Black–Scholes option prices -/

/-- Standard normal probability density function. -/
def stdNormalPDF (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 1 x

/-- Unfolding lemma for `stdNormalPDF`. -/
theorem stdNormalPDF_def (x : ℝ) :
    stdNormalPDF x = ProbabilityTheory.gaussianPDFReal 0 1 x :=
  rfl

/-- Explicit closed form for `stdNormalPDF`. -/
theorem stdNormalPDF_eq (x : ℝ) :
    stdNormalPDF x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2)) := by
  rw [stdNormalPDF_def, gaussianPDFReal_zero_one, one_div]

/-- The standard normal density is even. -/
theorem stdNormalPDF_neg (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  rw [stdNormalPDF_def, stdNormalPDF_def, gaussianPDFReal_zero_neg]

/-- The standard normal density is strictly positive everywhere. -/
theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

/-- Derivative of the standard normal density. -/
theorem hasDerivAt_stdNormalPDF (x : ℝ) :
    HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
  refine (hasDerivAt_gaussianPDFReal 0 1 x).congr_deriv ?_
  rw [stdNormalPDF_def, NNReal.coe_one, div_one]
  ring

/-- Derivative of `Real.sqrt` at strictly positive `x > 0`. -/
theorem hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) ((2 : ℝ) * Real.sqrt x) (Real.sqrt x) := by
    simpa using hasDerivAt_pow 2 (Real.sqrt x)
  have hne : (2 : ℝ) * Real.sqrt x ≠ 0 := by positivity
  have hinv := hsq.of_local_left_inverse Real.continuous_sqrt.continuousAt hne ?_
  · rwa [one_div]
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.sq_sqrt hy.le

/-- Standard normal cumulative distribution function. -/
def stdNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Unfolding lemma for `stdNormalCDF`. -/
theorem stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x :=
  rfl

/-- Derivative of the standard normal cumulative distribution function. -/
theorem hasDerivAt_stdNormalCDF (x : ℝ) :
    HasDerivAt stdNormalCDF (stdNormalPDF x) x :=
  hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

/-- Normal probability density function with mean `μ` and variance `vSq`. -/
def normalPDF (μ vSq x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal μ vSq.toNNReal x

/-- Unfolding lemma for `normalPDF`. -/
theorem normalPDF_def (μ vSq x : ℝ) :
    normalPDF μ vSq x = ProbabilityTheory.gaussianPDFReal μ vSq.toNNReal x :=
  rfl

/-- Explicit closed form for `normalPDF` at strictly positive variance. -/
theorem normalPDF_eq {μ vSq x : ℝ} (hv : 0 < vSq) :
    normalPDF μ vSq x =
      (1 / Real.sqrt (2 * Real.pi * vSq)) * Real.exp (-((x - μ) ^ 2 / (2 * vSq))) := by
  rw [normalPDF_def, gaussianPDFReal, Real.coe_toNNReal vSq hv.le, one_div, neg_div]

/-- Standardization identity relating `normalPDF` and `stdNormalPDF` at positive variance. -/
theorem normalPDF_eq_stdNormalPDF {μ vSq x : ℝ} (hv : 0 < vSq) :
    normalPDF μ vSq x = stdNormalPDF ((x - μ) / Real.sqrt vSq) / Real.sqrt vSq := by
  rw [normalPDF_def, stdNormalPDF_def,
    gaussianPDFReal_eq_gaussianPDFReal_zero_one μ vSq.toNNReal x,
    Real.coe_toNNReal vSq hv.le]

/-- Upper Black–Scholes standardized argument `d₁` at spot `x` and calendar time `t`. -/
def d1 (r v K T x t : ℝ) : ℝ :=
  TauCeti.BlackScholes.dPlus x r v K (T - t)

/-- Unfolding lemma for `d1`. -/
theorem d1_def (r v K T x t : ℝ) :
    d1 r v K T x t = TauCeti.BlackScholes.dPlus x r v K (T - t) :=
  rfl

/-- Closed-form expression for `d1`. -/
theorem d1_eq (r v K T x t : ℝ) :
    d1 r v K T x t =
      (Real.log (x / K) + (r + v ^ 2 / 2) * (T - t)) / (v * Real.sqrt (T - t)) := by
  rw [d1_def, TauCeti.BlackScholes.dPlus_def]

/-- Lower Black–Scholes standardized argument `d₂` at spot `x` and calendar time `t`. -/
def d2 (r v K T x t : ℝ) : ℝ :=
  TauCeti.BlackScholes.dMinus x r v K (T - t)

/-- Unfolding lemma for `d2`. -/
theorem d2_def (r v K T x t : ℝ) :
    d2 r v K T x t = TauCeti.BlackScholes.dMinus x r v K (T - t) :=
  rfl

/-- Closed-form expression for `d2`. -/
theorem d2_eq (r v K T x t : ℝ) :
    d2 r v K T x t =
      (Real.log (x / K) + (r - v ^ 2 / 2) * (T - t)) / (v * Real.sqrt (T - t)) :=
  TauCeti.BlackScholes.dMinus_eq x r v K (T - t)

/-- Closed-form Black–Scholes European call price in calendar time `t`. -/
def wBS (r v K T x t : ℝ) : ℝ :=
  TauCeti.BlackScholes.callPrice x r v K (T - t)

/-- Unfolding lemma for `wBS`. -/
theorem wBS_def (r v K T x t : ℝ) :
    wBS r v K T x t = TauCeti.BlackScholes.callPrice x r v K (T - t) :=
  rfl

/-- Standard Black–Scholes call formula in terms of `stdNormalCDF`, `d1`, and `d2`. -/
theorem wBS_eq (r v K T x t : ℝ) :
    wBS r v K T x t =
      x * stdNormalCDF (d1 r v K T x t) -
        K * Real.exp (-r * (T - t)) * stdNormalCDF (d2 r v K T x t) := by
  simp only [wBS_def, TauCeti.BlackScholes.callPrice_def, d1_def, d2_def, stdNormalCDF_def]

/-- The Black–Scholes call formula solves the Black–Scholes PDE on `(0, ∞) × (-∞, T)`. -/
theorem wBS_isBlackScholesSolution {r v K T : ℝ} (hK : 0 < K) (hv : v ≠ 0) :
    IsBlackScholesSolution r v T (wBS r v K T) := by
  intro x t ⟨hx, ht⟩
  have hτ : 0 < T - t := sub_pos.2 ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_callPrice_maturity (r := r) hx hK hv hτ).comp_const_sub T t).differentiableAt
  · exact (hasDerivAt_callPrice_spot (r := r) hx hK hv hτ).differentiableAt
  · exact (hasDerivAt_deriv_callPrice_spot (r := r) hx hK hv hτ).differentiableAt
  · rw [bsPdeResidual_eq_zero_iff]
    exact callPrice_pde hx hK ht

/-- The Black–Scholes call formula satisfies the call terminal condition at every positive spot. -/
theorem wBS_hasAllSpotCallTerminalCondition {r v K T : ℝ} (hv : 0 < v) (hK : 0 < K) :
    HasAllSpotCallTerminalCondition K T (wBS r v K T) :=
  (hasAllSpotCallTerminalCondition_iff_tau K T (wBS r v K T)).2 fun x hx ↦ by
    simpa only [wBS_def, sub_sub_cancel] using tendsto_callPrice_maturity_zero (r := r) hx hv hK

/-- The Black–Scholes call formula satisfies the call terminal condition away from the strike. -/
theorem wBS_hasCallTerminalCondition {r v K T : ℝ} (hv : 0 < v) (hK : 0 < K) :
    HasCallTerminalCondition K T (wBS r v K T) :=
  (wBS_hasAllSpotCallTerminalCondition hv hK).hasCallTerminalCondition

/-- Closed-form Black–Scholes European put price in calendar time `t`. -/
def pBS (r v K T x t : ℝ) : ℝ :=
  TauCeti.BlackScholes.putPrice x r v K (T - t)

/-- Unfolding lemma for `pBS`. -/
theorem pBS_def (r v K T x t : ℝ) :
    pBS r v K T x t = TauCeti.BlackScholes.putPrice x r v K (T - t) :=
  rfl

/-- Standard Black–Scholes put formula in terms of `stdNormalCDF`, `d1`, and `d2`. -/
theorem pBS_eq (r v K T x t : ℝ) :
    pBS r v K T x t =
      K * Real.exp (-r * (T - t)) * stdNormalCDF (-d2 r v K T x t) -
        x * stdNormalCDF (-d1 r v K T x t) := by
  simp only [pBS_def, TauCeti.BlackScholes.putPrice_def, d1_def, d2_def, stdNormalCDF_def]

/-- Put–call parity for the Black–Scholes formulas in calendar time. -/
theorem wBS_sub_pBS (r v K T x t : ℝ) :
    wBS r v K T x t - pBS r v K T x t = x - K * Real.exp (-r * (T - t)) :=
  callPrice_sub_putPrice x r v K (T - t)

/-- The Black–Scholes put formula solves the Black–Scholes PDE on `(0, ∞) × (-∞, T)`. -/
theorem pBS_isBlackScholesSolution {r v K T : ℝ} (hK : 0 < K) (hv : v ≠ 0) :
    IsBlackScholesSolution r v T (pBS r v K T) := by
  intro x t ⟨hx, ht⟩
  have hτ : 0 < T - t := sub_pos.2 ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_putPrice_maturity (r := r) hx hK hv hτ).comp_const_sub T t).differentiableAt
  · exact (hasDerivAt_putPrice_spot (r := r) hx hK hv hτ).differentiableAt
  · exact (hasDerivAt_deriv_putPrice_spot (r := r) hx hK hv hτ).differentiableAt
  · rw [bsPdeResidual_eq_zero_iff]
    exact putPrice_pde hx hK ht

/-- The Black–Scholes put formula satisfies the put terminal condition away from the strike. -/
theorem pBS_hasPutTerminalCondition {r v K T : ℝ} (hv : 0 < v) (hK : 0 < K) :
    HasPutTerminalCondition K T (pBS r v K T) :=
  (hasPutTerminalCondition_iff_tau K T (pBS r v K T)).2 fun x hx _ ↦ by
    simpa only [pBS_def, sub_sub_cancel] using tendsto_putPrice_maturity_zero (r := r) hx hv hK

/-- Discounted binary (cash-or-nothing) call price `K * exp(-r (T - t)) * Φ(d₂)`. -/
def digitalCallPrice (r v K T x t : ℝ) : ℝ :=
  K * Real.exp (-r * (T - t)) * stdNormalCDF (d2 r v K T x t)

/-- Unfolding lemma for `digitalCallPrice`. -/
theorem digitalCallPrice_def (r v K T x t : ℝ) :
    digitalCallPrice r v K T x t =
      K * Real.exp (-r * (T - t)) * stdNormalCDF (d2 r v K T x t) :=
  rfl

private lemma hasDerivAt_d2_spot {r v K T x t : ℝ} (hx : x ≠ 0) (hK : K ≠ 0) :
    HasDerivAt (fun y ↦ d2 r v K T y t) (1 / (x * (v * Real.sqrt (T - t)))) x := by
  have h := ((((hasDerivAt_id x).div_const K).log (div_ne_zero hx hK)).add_const
    ((r - v ^ 2 / 2) * (T - t))).div_const (v * Real.sqrt (T - t))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
  · simp [d2_eq]
  · simp only [id_eq]
    field_simp

private lemma hasDerivAt_digitalCallPrice_spot {r v K T x t : ℝ}
    (hx : 0 < x) (hK : 0 < K) :
    HasDerivAt (fun y ↦ digitalCallPrice r v K T y t)
      (K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) /
        (x * (v * Real.sqrt (T - t)))) x := by
  have hd := (hasDerivAt_stdNormalCDF (d2 r v K T x t)).comp x
    (hasDerivAt_d2_spot (r := r) (v := v) (T := T) (t := t) hx.ne' hK.ne')
  refine (hd.const_mul (K * Real.exp (-r * (T - t)))).congr_deriv ?_
  ring

/-- The digital call price `K * exp(-r (T - t)) * Φ(d₂)` solves the Black–Scholes PDE. -/
theorem digitalCallPrice_isBlackScholesSolution {r v K T : ℝ} (hK : 0 < K) (hv : v ≠ 0) :
    IsBlackScholesSolution r v T (digitalCallPrice r v K T) := by
  intro x t ⟨hx, ht⟩
  have hτ : 0 < T - t := sub_pos.2 ht
  have hsq : Real.sqrt (T - t) ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
  have hden : v * Real.sqrt (T - t) ≠ 0 := mul_ne_zero hv hsq
  have hsp : HasDerivAt (fun y ↦ digitalCallPrice r v K T y t)
      (K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) /
        (x * (v * Real.sqrt (T - t)))) x :=
    hasDerivAt_digitalCallPrice_spot hx hK
  have hev : (deriv fun y ↦ digitalCallPrice r v K T y t) =ᶠ[𝓝 x]
      fun y ↦ K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T y t) /
        (y * (v * Real.sqrt (T - t))) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_digitalCallPrice_spot hy hK).deriv
  have hpdf : HasDerivAt (fun y ↦ stdNormalPDF (d2 r v K T y t))
      (-d2 r v K T x t * stdNormalPDF (d2 r v K T x t) *
        (1 / (x * (v * Real.sqrt (T - t))))) x :=
    (hasDerivAt_stdNormalPDF (d2 r v K T x t)).comp x
      (hasDerivAt_d2_spot (r := r) (v := v) (T := T) (t := t) hx.ne' hK.ne')
  have hden_sp : HasDerivAt (fun y ↦ y * (v * Real.sqrt (T - t))) (1 * (v * Real.sqrt (T - t))) x :=
    (hasDerivAt_id x).mul_const _
  have hsp2 : HasDerivAt (deriv fun y ↦ digitalCallPrice r v K T y t)
      (((K * Real.exp (-r * (T - t)) *
          (-d2 r v K T x t * stdNormalPDF (d2 r v K T x t) *
            (1 / (x * (v * Real.sqrt (T - t)))))) * (x * (v * Real.sqrt (T - t))) -
        (K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t)) *
          (1 * (v * Real.sqrt (T - t)))) / (x * (v * Real.sqrt (T - t))) ^ 2) x :=
    ((hpdf.const_mul (K * Real.exp (-r * (T - t)))).div hden_sp
      (mul_ne_zero hx.ne' hden)).congr_of_eventuallyEq hev
  have hd_tau : HasDerivAt (fun s ↦ TauCeti.BlackScholes.dMinus x r v K s)
      (((r - v ^ 2 / 2) * (v * Real.sqrt (T - t)) -
        (Real.log (x / K) + (r - v ^ 2 / 2) * (T - t)) *
          (v * (1 / (2 * Real.sqrt (T - t))))) / (v * Real.sqrt (T - t)) ^ 2) (T - t) := by
    have hnum : HasDerivAt (fun s ↦ Real.log (x / K) + (r - v ^ 2 / 2) * s)
        (0 + (r - v ^ 2 / 2) * 1) (T - t) :=
      (hasDerivAt_const _ _).add ((hasDerivAt_id (T - t)).const_mul (r - v ^ 2 / 2))
    have hden_t : HasDerivAt (fun s ↦ v * Real.sqrt s)
        (v * (1 / (2 * Real.sqrt (T - t)))) (T - t) :=
      (hasDerivAt_sqrt_pos hτ).const_mul v
    refine (hnum.div hden_t hden).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · dsimp only [Pi.div_apply]
      exact TauCeti.BlackScholes.dMinus_eq x r v K s
    · ring
  have hd_t : HasDerivAt (fun u ↦ d2 r v K T x u) _ t := hd_tau.comp_const_sub T t
  have hexp_t : HasDerivAt (fun u ↦ K * Real.exp (-r * (T - u)))
      (K * (Real.exp (-r * (T - t)) * r)) t := by
    have h := (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (-r)).exp.const_mul K
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
    · simp only [Pi.sub_apply, id_eq]
    · simp only [Pi.sub_apply, id_eq]
      ring
  have ht_deriv : HasDerivAt (fun u ↦ digitalCallPrice r v K T x u) _ t :=
    hexp_t.mul ((hasDerivAt_stdNormalCDF (d2 r v K T x t)).comp t hd_t)
  refine ⟨ht_deriv.differentiableAt, hsp.differentiableAt, hsp2.differentiableAt, ?_⟩
  rw [bsPdeResidual_eq_zero_iff, ht_deriv.deriv, hsp2.deriv, hsp.deriv, digitalCallPrice_def, d2_eq]
  have hsq2 : Real.sqrt (T - t) ^ 2 = T - t := Real.sq_sqrt hτ.le
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  rw [show Real.sqrt (T - t) ^ 3 = Real.sqrt (T - t) ^ 2 * Real.sqrt (T - t) by ring, hsq2]
  ring

/-! ### Kolmogorov–Fokker–Planck (heat) equation and change of variables -/

/-- Residual of the Kolmogorov–Fokker–Planck (heat) equation `y_τ - (v^2 / 2) y_{hh}`. -/
def kfpPdeResidual (v : ℝ) (y : ℝ → ℝ → ℝ) (h τ : ℝ) : ℝ :=
  deriv (fun s ↦ y h s) τ - 1 / 2 * v ^ 2 * deriv (deriv (fun u ↦ y u τ)) h

/-- Unfolding lemma for `kfpPdeResidual`. -/
theorem kfpPdeResidual_def (v : ℝ) (y : ℝ → ℝ → ℝ) (h τ : ℝ) :
    kfpPdeResidual v y h τ =
      deriv (fun s ↦ y h s) τ - 1 / 2 * v ^ 2 * deriv (deriv (fun u ↦ y u τ)) h :=
  rfl

/-- Characterization of `kfpPdeResidual v y h τ = 0`. -/
theorem kfpPdeResidual_eq_zero_iff (v : ℝ) (y : ℝ → ℝ → ℝ) (h τ : ℝ) :
    kfpPdeResidual v y h τ = 0 ↔
      deriv (fun s ↦ y h s) τ = 1 / 2 * v ^ 2 * deriv (deriv (fun u ↦ y u τ)) h := by
  rw [kfpPdeResidual_def, sub_eq_zero]

/-- Pointwise classical solution predicate for the Kolmogorov–Fokker–Planck equation at `(h, τ)`. -/
def IsHeatSolutionAt (v : ℝ) (y : ℝ → ℝ → ℝ) (h τ : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ y h s) τ ∧
    DifferentiableAt ℝ (fun u ↦ y u τ) h ∧
    DifferentiableAt ℝ (deriv (fun u ↦ y u τ)) h ∧
    kfpPdeResidual v y h τ = 0

/-- Unfolding lemma for `IsHeatSolutionAt`. -/
theorem isHeatSolutionAt_def (v : ℝ) (y : ℝ → ℝ → ℝ) (h τ : ℝ) :
    IsHeatSolutionAt v y h τ =
      (DifferentiableAt ℝ (fun s ↦ y h s) τ ∧
        DifferentiableAt ℝ (fun u ↦ y u τ) h ∧
        DifferentiableAt ℝ (deriv (fun u ↦ y u τ)) h ∧
        kfpPdeResidual v y h τ = 0) :=
  rfl

/-- Characterization of `IsHeatSolutionAt`. -/
theorem isHeatSolutionAt_iff (v : ℝ) (y : ℝ → ℝ → ℝ) (h τ : ℝ) :
    IsHeatSolutionAt v y h τ ↔
      DifferentiableAt ℝ (fun s ↦ y h s) τ ∧
        DifferentiableAt ℝ (fun u ↦ y u τ) h ∧
        DifferentiableAt ℝ (deriv (fun u ↦ y u τ)) h ∧
        kfpPdeResidual v y h τ = 0 :=
  Iff.rfl

/-- Classical heat solution on an arbitrary subset `S ⊆ ℝ × ℝ`. -/
def IsHeatSolutionOn (v : ℝ) (y : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ h τ, (h, τ) ∈ S → IsHeatSolutionAt v y h τ

/-- Unfolding lemma for `IsHeatSolutionOn`. -/
theorem isHeatSolutionOn_def (v : ℝ) (y : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsHeatSolutionOn v y S = (∀ h τ, (h, τ) ∈ S → IsHeatSolutionAt v y h τ) :=
  rfl

/-- Characterization of `IsHeatSolutionOn`. -/
theorem isHeatSolutionOn_iff (v : ℝ) (y : ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ)) :
    IsHeatSolutionOn v y S ↔ ∀ h τ, (h, τ) ∈ S → IsHeatSolutionAt v y h τ :=
  Iff.rfl

/-- Classical heat solution on the upper half-plane `ℝ × (0, ∞)`. -/
def IsHeatSolution (v : ℝ) (y : ℝ → ℝ → ℝ) : Prop :=
  IsHeatSolutionOn v y (Set.univ ×ˢ Set.Ioi 0)

/-- Unfolding lemma for `IsHeatSolution`. -/
theorem isHeatSolution_def (v : ℝ) (y : ℝ → ℝ → ℝ) :
    IsHeatSolution v y = IsHeatSolutionOn v y (Set.univ ×ˢ Set.Ioi 0) :=
  rfl

/-- Characterization of `IsHeatSolution`. -/
theorem isHeatSolution_iff (v : ℝ) (y : ℝ → ℝ → ℝ) :
    IsHeatSolution v y ↔ ∀ h τ, 0 < τ → IsHeatSolutionAt v y h τ :=
  ⟨fun hy h τ hτ ↦ hy h τ ⟨trivial, hτ⟩, fun hy h τ hmem ↦ hy h τ hmem.2⟩

/-- The zero function satisfies the heat equation at every point. -/
theorem IsHeatSolutionAt.zero (v h τ : ℝ) :
    IsHeatSolutionAt v (fun _ _ ↦ 0) h τ := by
  refine ⟨differentiableAt_const 0, differentiableAt_const 0, ?_, ?_⟩
  · simp [differentiableAt_const]
  · simp [kfpPdeResidual_def]

/-- The zero function satisfies the heat equation on any set. -/
theorem IsHeatSolutionOn.zero (v : ℝ) (S : Set (ℝ × ℝ)) :
    IsHeatSolutionOn v (fun _ _ ↦ 0) S :=
  fun h τ _ ↦ IsHeatSolutionAt.zero v h τ

/-- The zero function is a heat solution on `ℝ × (0, ∞)`. -/
theorem IsHeatSolution.zero (v : ℝ) : IsHeatSolution v (fun _ _ ↦ 0) :=
  IsHeatSolutionOn.zero v _

/-- Scalar multiples of pointwise heat solutions remain pointwise solutions. -/
theorem IsHeatSolutionAt.const_mul {v : ℝ} {y : ℝ → ℝ → ℝ} {h τ : ℝ} (c : ℝ)
    (hy : IsHeatSolutionAt v y h τ) :
    IsHeatSolutionAt v (fun u s ↦ c * y u s) h τ := by
  rcases hy with ⟨ht, hx, hxx, hpde⟩
  have h1 : deriv (fun s ↦ c * y h s) τ = c * deriv (fun s ↦ y h s) τ :=
    deriv_const_mul_eq c τ
  have h3 : (deriv (fun u ↦ c * y u τ)) = fun u ↦ c * deriv (fun z ↦ y z τ) u :=
    funext (deriv_const_mul_eq c)
  refine ⟨ht.const_mul c, hx.const_mul c, ?_, ?_⟩
  · rw [h3]
    exact hxx.const_mul c
  · rw [kfpPdeResidual_def, h1, h3, deriv_const_mul_eq c h]
    rw [kfpPdeResidual_def] at hpde
    linear_combination c * hpde

/-- Scalar multiples of heat solutions on `S` remain solutions on `S`. -/
theorem IsHeatSolutionOn.const_mul {v : ℝ} {y : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} (c : ℝ)
    (hy : IsHeatSolutionOn v y S) :
    IsHeatSolutionOn v (fun u s ↦ c * y u s) S :=
  fun h τ hmem ↦ (hy h τ hmem).const_mul c

/-- Scalar multiples of heat solutions remain solutions. -/
theorem IsHeatSolution.const_mul {v : ℝ} {y : ℝ → ℝ → ℝ} (c : ℝ)
    (hy : IsHeatSolution v y) :
    IsHeatSolution v (fun u s ↦ c * y u s) :=
  IsHeatSolutionOn.const_mul c hy

/-- Sums of pointwise heat solutions with neighborhood spatial differentiability remain pointwise
solutions. -/
theorem IsHeatSolutionAt.add {v : ℝ} {y₁ y₂ : ℝ → ℝ → ℝ} {h τ : ℝ}
    (h₁ : IsHeatSolutionAt v y₁ h τ) (h₂ : IsHeatSolutionAt v y₂ h τ)
    (hd₁ : ∀ᶠ u in 𝓝 h, DifferentiableAt ℝ (fun z ↦ y₁ z τ) u)
    (hd₂ : ∀ᶠ u in 𝓝 h, DifferentiableAt ℝ (fun z ↦ y₂ z τ) u) :
    IsHeatSolutionAt v (fun u s ↦ y₁ u s + y₂ u s) h τ := by
  rcases h₁ with ⟨ht₁, hx₁, hxx₁, hpde₁⟩
  rcases h₂ with ⟨ht₂, hx₂, hxx₂, hpde₂⟩
  have hdt : deriv (fun s ↦ y₁ h s + y₂ h s) τ =
      deriv (fun s ↦ y₁ h s) τ + deriv (fun s ↦ y₂ h s) τ := deriv_add ht₁ ht₂
  have hdxx : deriv (fun u ↦ deriv (fun z ↦ y₁ z τ) u + deriv (fun z ↦ y₂ z τ) u) h =
      deriv (deriv (fun u ↦ y₁ u τ)) h + deriv (deriv (fun u ↦ y₂ u τ)) h := deriv_add hxx₁ hxx₂
  have hev := deriv_add_eventuallyEq hd₁ hd₂
  refine ⟨ht₁.add ht₂, hx₁.add hx₂, ?_, ?_⟩
  · exact hev.differentiableAt_iff.2 (hxx₁.add hxx₂)
  · rw [kfpPdeResidual_def, hdt, hev.deriv_eq, hdxx]
    rw [kfpPdeResidual_def] at hpde₁ hpde₂
    linear_combination hpde₁ + hpde₂

/-- Differences of pointwise heat solutions with neighborhood spatial differentiability remain
pointwise solutions. -/
theorem IsHeatSolutionAt.sub {v : ℝ} {y₁ y₂ : ℝ → ℝ → ℝ} {h τ : ℝ}
    (h₁ : IsHeatSolutionAt v y₁ h τ) (h₂ : IsHeatSolutionAt v y₂ h τ)
    (hd₁ : ∀ᶠ u in 𝓝 h, DifferentiableAt ℝ (fun z ↦ y₁ z τ) u)
    (hd₂ : ∀ᶠ u in 𝓝 h, DifferentiableAt ℝ (fun z ↦ y₂ z τ) u) :
    IsHeatSolutionAt v (fun u s ↦ y₁ u s - y₂ u s) h τ := by
  rcases h₁ with ⟨ht₁, hx₁, hxx₁, hpde₁⟩
  rcases h₂ with ⟨ht₂, hx₂, hxx₂, hpde₂⟩
  have hdt : deriv (fun s ↦ y₁ h s - y₂ h s) τ =
      deriv (fun s ↦ y₁ h s) τ - deriv (fun s ↦ y₂ h s) τ := deriv_sub ht₁ ht₂
  have hdxx : deriv (fun u ↦ deriv (fun z ↦ y₁ z τ) u - deriv (fun z ↦ y₂ z τ) u) h =
      deriv (deriv (fun u ↦ y₁ u τ)) h - deriv (deriv (fun u ↦ y₂ u τ)) h := deriv_sub hxx₁ hxx₂
  have hev := deriv_sub_eventuallyEq hd₁ hd₂
  refine ⟨ht₁.sub ht₂, hx₁.sub hx₂, ?_, ?_⟩
  · exact hev.differentiableAt_iff.2 (hxx₁.sub hxx₂)
  · rw [kfpPdeResidual_def, hdt, hev.deriv_eq, hdxx]
    rw [kfpPdeResidual_def] at hpde₁ hpde₂
    linear_combination hpde₁ - hpde₂

/-- Finite sums of pointwise heat solutions with neighborhood spatial differentiability remain
pointwise solutions. -/
theorem IsHeatSolutionAt.sum {ι : Type*} {s : Finset ι} {v : ℝ}
    {y : ι → ℝ → ℝ → ℝ} {h τ : ℝ}
    (hy : ∀ i ∈ s, IsHeatSolutionAt v (y i) h τ)
    (hd : ∀ i ∈ s, ∀ᶠ u in 𝓝 h, DifferentiableAt ℝ (fun z ↦ y i z τ) u) :
    IsHeatSolutionAt v (fun u t ↦ ∑ i ∈ s, y i u t) h τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsHeatSolutionAt.zero v h τ
  | @insert a s ha ih =>
    have hya := hy a (Finset.mem_insert_self a s)
    have hys := ih (fun i hi ↦ hy i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
    have hda := hd a (Finset.mem_insert_self a s)
    have hds : ∀ᶠ u in 𝓝 h, DifferentiableAt ℝ (fun z ↦ ∑ i ∈ s, y i z τ) u := by
      have hall : ∀ᶠ u in 𝓝 h, ∀ i ∈ s, DifferentiableAt ℝ (fun z ↦ y i z τ) u :=
        (Filter.eventually_all_finset s).2 fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
      filter_upwards [hall] with u hu
      exact DifferentiableAt.fun_sum hu
    simpa [Finset.sum_insert ha] using hya.add hys hda hds

/-- Sums of heat solutions on an open set `S` remain solutions on `S`. -/
theorem IsHeatSolutionOn.add {v : ℝ} {y₁ y₂ : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (h₁ : IsHeatSolutionOn v y₁ S) (h₂ : IsHeatSolutionOn v y₂ S) :
    IsHeatSolutionOn v (fun u s ↦ y₁ u s + y₂ u s) S := by
  intro h τ hmem
  have hev : ∀ᶠ u in 𝓝 h, (u, τ) ∈ S :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hS.mem_nhds hmem)
  refine (h₁ h τ hmem).add (h₂ h τ hmem) ?_ ?_ <;>
    · filter_upwards [hev] with u hu
      first | exact (h₁ u τ hu).2.1 | exact (h₂ u τ hu).2.1

/-- Differences of heat solutions on an open set `S` remain solutions on `S`. -/
theorem IsHeatSolutionOn.sub {v : ℝ} {y₁ y₂ : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) (h₁ : IsHeatSolutionOn v y₁ S) (h₂ : IsHeatSolutionOn v y₂ S) :
    IsHeatSolutionOn v (fun u s ↦ y₁ u s - y₂ u s) S := by
  intro h τ hmem
  have hev : ∀ᶠ u in 𝓝 h, (u, τ) ∈ S :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hS.mem_nhds hmem)
  refine (h₁ h τ hmem).sub (h₂ h τ hmem) ?_ ?_ <;>
    · filter_upwards [hev] with u hu
      first | exact (h₁ u τ hu).2.1 | exact (h₂ u τ hu).2.1

/-- Finite sums of heat solutions on an open set `S` remain solutions on `S`. -/
theorem IsHeatSolutionOn.sum {ι : Type*} {s : Finset ι} {v : ℝ}
    {y : ι → ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hy : ∀ i ∈ s, IsHeatSolutionOn v (y i) S) :
    IsHeatSolutionOn v (fun u t ↦ ∑ i ∈ s, y i u t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsHeatSolutionOn.zero v S
  | @insert a s ha ih =>
    have hya := hy a (Finset.mem_insert_self a s)
    have hys := ih (fun i hi ↦ hy i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using hya.add hS hys

/-- Sums of heat solutions remain solutions. -/
theorem IsHeatSolution.add {v : ℝ} {y₁ y₂ : ℝ → ℝ → ℝ}
    (h₁ : IsHeatSolution v y₁) (h₂ : IsHeatSolution v y₂) :
    IsHeatSolution v (fun u s ↦ y₁ u s + y₂ u s) :=
  IsHeatSolutionOn.add (isOpen_univ.prod isOpen_Ioi) h₁ h₂

/-- Differences of heat solutions remain solutions. -/
theorem IsHeatSolution.sub {v : ℝ} {y₁ y₂ : ℝ → ℝ → ℝ}
    (h₁ : IsHeatSolution v y₁) (h₂ : IsHeatSolution v y₂) :
    IsHeatSolution v (fun u s ↦ y₁ u s - y₂ u s) :=
  IsHeatSolutionOn.sub (isOpen_univ.prod isOpen_Ioi) h₁ h₂

/-- Finite sums of heat solutions remain solutions. -/
theorem IsHeatSolution.sum {ι : Type*} {s : Finset ι} {v : ℝ}
    {y : ι → ℝ → ℝ → ℝ} (hy : ∀ i ∈ s, IsHeatSolution v (y i)) :
    IsHeatSolution v (fun u t ↦ ∑ i ∈ s, y i u t) :=
  IsHeatSolutionOn.sum (isOpen_univ.prod isOpen_Ioi) hy

/-- Dimensionless drift-to-variance ratio `k = 2 r / v^2`. -/
def kParam (r v : ℝ) : ℝ :=
  2 * r / v ^ 2

/-- Unfolding lemma for `kParam`. -/
theorem kParam_def (r v : ℝ) : kParam r v = 2 * r / v ^ 2 :=
  rfl

/-- Change of variables from a Black–Scholes function `w(x, t)` to a heat function `y(h, τ)`. -/
def yOfW (r v K T : ℝ) (w : ℝ → ℝ → ℝ) (h τ : ℝ) : ℝ :=
  (1 / K) * w (K * Real.exp h) (T - τ) *
    Real.exp ((kParam r v - 1) / 2 * h + (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ)

/-- Unfolding lemma for `yOfW`. -/
theorem yOfW_def (r v K T : ℝ) (w : ℝ → ℝ → ℝ) (h τ : ℝ) :
    yOfW r v K T w h τ =
      (1 / K) * w (K * Real.exp h) (T - τ) *
        Real.exp ((kParam r v - 1) / 2 * h + (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ) :=
  rfl

/-- Inverse change of variables from a heat function `y(h, τ)` to a Black–Scholes function
`w(x, t)`. -/
def wOfY (r v K T : ℝ) (y : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
      (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
    y (Real.log (x / K)) (T - t)

/-- Unfolding lemma for `wOfY`. -/
theorem wOfY_def (r v K T : ℝ) (y : ℝ → ℝ → ℝ) (x t : ℝ) :
    wOfY r v K T y x t =
      K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
        y (Real.log (x / K)) (T - t) :=
  rfl

/-- Round-trip identity `wOfY ∘ yOfW = id` on `K > 0`, `x > 0`. -/
theorem wOfY_yOfW {r v K T : ℝ} (hK : 0 < K) (w : ℝ → ℝ → ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    wOfY r v K T (yOfW r v K T w) x t = w x t := by
  rw [wOfY_def, yOfW_def]
  have hlog : K * Real.exp (Real.log (x / K)) = x := by
    rw [Real.exp_log (div_pos hx hK), mul_div_cancel₀ _ hK.ne']
  have hexp :
      Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
        Real.exp ((kParam r v - 1) / 2 * Real.log (x / K) +
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  rw [hlog, sub_sub_cancel]
  calc
    K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
        ((1 / K) * w x t * Real.exp ((kParam r v - 1) / 2 * Real.log (x / K) +
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)))
      = (K * (1 / K)) *
          (Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
              (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
            Real.exp ((kParam r v - 1) / 2 * Real.log (x / K) +
              (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t))) * w x t := by ring
    _ = w x t := by rw [mul_one_div_cancel hK.ne', hexp, one_mul, one_mul]

/-- Round-trip identity `yOfW ∘ wOfY = id` on `K > 0`. -/
theorem yOfW_wOfY {r v K T : ℝ} (hK : 0 < K) (y : ℝ → ℝ → ℝ) (h τ : ℝ) :
    yOfW r v K T (wOfY r v K T y) h τ = y h τ := by
  rw [yOfW_def, wOfY_def]
  have hlog : Real.log (K * Real.exp h / K) = h := by
    rw [mul_div_cancel_left₀ _ hK.ne', Real.log_exp]
  have hexp :
      Real.exp (-((kParam r v - 1) / 2) * h - (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ) *
        Real.exp ((kParam r v - 1) / 2 * h + (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  rw [hlog, sub_sub_cancel]
  calc
    (1 / K) * (K * Real.exp (-((kParam r v - 1) / 2) * h -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ) * y h τ) *
        Real.exp ((kParam r v - 1) / 2 * h + (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ)
      = ((1 / K) * K) *
          (Real.exp (-((kParam r v - 1) / 2) * h - (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ) *
            Real.exp ((kParam r v - 1) / 2 * h + (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ)) *
          y h τ := by ring
    _ = y h τ := by rw [one_div_mul_cancel hK.ne', hexp, one_mul, one_mul]

private lemma hasDerivAt_wOfY_spot {r v K T : ℝ} (hK : 0 < K)
    {y : ℝ → ℝ → ℝ} (hy : IsHeatSolution v y) {x t : ℝ} (hx : 0 < x) (ht : t < T) :
    HasDerivAt (fun z ↦ wOfY r v K T y z t)
      (K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) * x⁻¹ *
        (deriv (fun u ↦ y u (T - t)) (Real.log (x / K)) -
          (kParam r v - 1) / 2 * y (Real.log (x / K)) (T - t))) x := by
  have hlog : HasDerivAt (fun z ↦ Real.log (z / K)) x⁻¹ x := by
    have h := ((hasDerivAt_id x).div_const K).log (div_ne_zero hx.ne' hK.ne')
    convert h using 1
    · ext z
      simp
    · simp only [id_eq]
      field_simp
  have hexp :
      HasDerivAt (fun z ↦ K * Real.exp (-((kParam r v - 1) / 2) * Real.log (z / K) -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)))
        (K * (Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
            (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
          (-((kParam r v - 1) / 2) * x⁻¹))) x :=
    (((hlog.const_mul (-((kParam r v - 1) / 2))).sub_const _).exp).const_mul K
  have hy_h : HasDerivAt ((fun u ↦ y u (T - t)) ∘ fun z ↦ Real.log (z / K))
      (deriv (fun u ↦ y u (T - t)) (Real.log (x / K)) * x⁻¹) x :=
    (hy (Real.log (x / K)) (T - t) ⟨trivial, sub_pos.2 ht⟩).2.1.hasDerivAt.comp x hlog
  refine (hexp.mul hy_h).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_) |>.congr_deriv ?_
  · simp [wOfY_def]
  · simp only [Function.comp_apply]
    ring

/-- The inverse change of variables sends heat solutions on `ℝ × (0, ∞)` to Black–Scholes
solutions on `(0, ∞) × (-∞, T)`. -/
theorem wOfY_isBlackScholesSolution_of_isHeatSolution {r v K T : ℝ} (hK : 0 < K) (hv : v ≠ 0)
    {y : ℝ → ℝ → ℝ} (hy : IsHeatSolution v y) :
    IsBlackScholesSolution r v T (wOfY r v K T y) := by
  intro x t ⟨hx, ht⟩
  have hτ : 0 < T - t := sub_pos.2 ht
  have hy_pt := hy (Real.log (x / K)) (T - t) ⟨trivial, hτ⟩
  rcases hy_pt with ⟨hyτ, hyh, hyhh, hypde⟩
  have h_time :
      HasDerivAt (fun u ↦ wOfY r v K T y x u)
        (K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
            (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
          ((kParam r v + 1) ^ 2 / 8 * v ^ 2 * y (Real.log (x / K)) (T - t) -
            deriv (fun s ↦ y (Real.log (x / K)) s) (T - t))) t := by
    have hexp :
        HasDerivAt (fun u ↦ K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
            (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - u)))
          (K * (Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
              (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
            ((kParam r v + 1) ^ 2 / 8 * v ^ 2))) t := by
      have hsub := (hasDerivAt_const t T).sub (hasDerivAt_id t)
      have harg := (hsub.const_mul ((kParam r v + 1) ^ 2 / 8 * v ^ 2)).const_sub
        (-((kParam r v - 1) / 2) * Real.log (x / K))
      refine ((harg.exp).const_mul K).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
      · simp only [Pi.sub_apply, id_eq]
      · simp only [Pi.sub_apply, id_eq]
        ring
    have hy_comp : HasDerivAt (fun u ↦ y (Real.log (x / K)) (T - u))
        (-deriv (fun s ↦ y (Real.log (x / K)) s) (T - t)) t :=
      hyτ.hasDerivAt.comp_const_sub T t
    refine (hexp.mul hy_comp).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
    · simp [wOfY_def]
    · ring
  have h_sp1 := hasDerivAt_wOfY_spot (r := r) (v := v) hK hy hx ht
  have hev : (deriv fun z ↦ wOfY r v K T y z t) =ᶠ[𝓝 x]
      fun z ↦ K * Real.exp (-((kParam r v - 1) / 2) * Real.log (z / K) -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) * z⁻¹ *
        (deriv (fun u ↦ y u (T - t)) (Real.log (z / K)) -
          (kParam r v - 1) / 2 * y (Real.log (z / K)) (T - t)) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (hasDerivAt_wOfY_spot (r := r) (v := v) hK hy hz ht).deriv
  have hlog : HasDerivAt (fun z ↦ Real.log (z / K)) x⁻¹ x := by
    have h := ((hasDerivAt_id x).div_const K).log (div_ne_zero hx.ne' hK.ne')
    convert h using 1
    · ext z
      simp
    · simp only [id_eq]
      field_simp
  have hexp_sp :
      HasDerivAt (fun z ↦ K * Real.exp (-((kParam r v - 1) / 2) * Real.log (z / K) -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)))
        (K * (Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
            (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
          (-((kParam r v - 1) / 2) * x⁻¹))) x :=
    (((hlog.const_mul (-((kParam r v - 1) / 2))).sub_const _).exp).const_mul K
  have hinv : HasDerivAt (fun z : ℝ ↦ z⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
  have hderiv1 : HasDerivAt ((fun u ↦ deriv (fun z ↦ y z (T - t)) u) ∘ fun z ↦ Real.log (z / K))
      (deriv (deriv (fun u ↦ y u (T - t))) (Real.log (x / K)) * x⁻¹) x :=
    hyhh.hasDerivAt.comp x hlog
  have hy0 : HasDerivAt ((fun u ↦ y u (T - t)) ∘ fun z ↦ Real.log (z / K))
      (deriv (fun u ↦ y u (T - t)) (Real.log (x / K)) * x⁻¹) x :=
    hyh.hasDerivAt.comp x hlog
  have h_sp2 : HasDerivAt (deriv fun z ↦ wOfY r v K T y z t) _ x :=
    ((hexp_sp.mul hinv).mul
      (hderiv1.sub (hy0.const_mul ((kParam r v - 1) / 2)))).congr_of_eventuallyEq hev
  refine ⟨h_time.differentiableAt, h_sp1.differentiableAt, h_sp2.differentiableAt, ?_⟩
  rw [bsPdeResidual_def, h_time.deriv, h_sp2.deriv, h_sp1.deriv, wOfY_def]
  dsimp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply]
  rw [kfpPdeResidual_def] at hypde
  have hy_eq : deriv (fun s ↦ y (Real.log (x / K)) s) (T - t) =
      1 / 2 * v ^ 2 * deriv (deriv (fun u ↦ y u (T - t))) (Real.log (x / K)) :=
    sub_eq_zero.1 hypde
  rw [hy_eq, kParam_def]
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  ring

private lemma hasDerivAt_yOfW_space {r v K T : ℝ} (hK : 0 < K)
    {w : ℝ → ℝ → ℝ} (hw : IsBlackScholesSolution r v T w) {h τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun u ↦ yOfW r v K T w u τ)
      ((1 / K) * Real.exp ((kParam r v - 1) / 2 * h + (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ) *
        ((kParam r v - 1) / 2 * w (K * Real.exp h) (T - τ) +
          K * Real.exp h * deriv (fun z ↦ w z (T - τ)) (K * Real.exp h))) h := by
  have hx : 0 < K * Real.exp h := mul_pos hK (Real.exp_pos h)
  have ht : T - τ < T := sub_lt_self T hτ
  have hkexp : HasDerivAt (fun u ↦ K * Real.exp u) (K * Real.exp h) h :=
    (Real.hasDerivAt_exp h).const_mul K
  have hw_comp : HasDerivAt ((fun z ↦ w z (T - τ)) ∘ fun u ↦ K * Real.exp u)
      (deriv (fun z ↦ w z (T - τ)) (K * Real.exp h) * (K * Real.exp h)) h :=
    (hw (K * Real.exp h) (T - τ) ⟨hx, ht⟩).2.1.hasDerivAt.comp h hkexp
  have hexp :
      HasDerivAt (fun u ↦ Real.exp ((kParam r v - 1) / 2 * u +
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ))
        (Real.exp ((kParam r v - 1) / 2 * h + (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ) *
          ((kParam r v - 1) / 2)) h := by
    have hlin := ((hasDerivAt_id h).const_mul ((kParam r v - 1) / 2)).add_const
      ((kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ)
    convert hlin.exp using 1
    · ext u
      simp
    · simp only [id_eq, mul_one]
  refine ((hw_comp.const_mul (1 / K)).mul hexp).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
  · simp [yOfW_def]
  · simp only [Function.comp_apply]
    ring

/-- The forward change of variables sends Black–Scholes solutions on `(0, ∞) × (-∞, T)` to heat
solutions on `ℝ × (0, ∞)`. -/
theorem yOfW_isHeatSolution_of_isBlackScholesSolution {r v K T : ℝ} (hK : 0 < K) (hv : v ≠ 0)
    {w : ℝ → ℝ → ℝ} (hw : IsBlackScholesSolution r v T w) :
    IsHeatSolution v (yOfW r v K T w) := by
  intro h τ ⟨_, hτ⟩
  have hx : 0 < K * Real.exp h := mul_pos hK (Real.exp_pos h)
  have ht : T - τ < T := sub_lt_self T hτ
  rcases hw (K * Real.exp h) (T - τ) ⟨hx, ht⟩ with ⟨hwt, hwx, hwxx, hwpde⟩
  have h_time :
      HasDerivAt (fun s ↦ yOfW r v K T w h s)
        ((1 / K) * Real.exp ((kParam r v - 1) / 2 * h + (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ) *
          ((kParam r v + 1) ^ 2 / 8 * v ^ 2 * w (K * Real.exp h) (T - τ) -
            deriv (fun u ↦ w (K * Real.exp h) u) (T - τ))) τ := by
    have hw_t : HasDerivAt (fun s ↦ w (K * Real.exp h) (T - s))
        (-deriv (fun u ↦ w (K * Real.exp h) u) (T - τ)) τ :=
      hwt.hasDerivAt.comp_const_sub T τ
    have hexp_t :
        HasDerivAt (fun s ↦ Real.exp ((kParam r v - 1) / 2 * h +
            (kParam r v + 1) ^ 2 / 8 * v ^ 2 * s))
          (Real.exp ((kParam r v - 1) / 2 * h + (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ) *
            ((kParam r v + 1) ^ 2 / 8 * v ^ 2)) τ := by
      have hlin := ((hasDerivAt_id τ).const_mul ((kParam r v + 1) ^ 2 / 8 * v ^ 2)).const_add
        ((kParam r v - 1) / 2 * h)
      convert hlin.exp using 1
      · ext s
        simp
      · simp only [id_eq, mul_one]
    refine ((hw_t.const_mul (1 / K)).mul hexp_t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [yOfW_def]
    · ring
  have h_sp1 := hasDerivAt_yOfW_space (r := r) (v := v) hK hw hτ (h := h)
  have heq : (deriv fun u ↦ yOfW r v K T w u τ) =
      fun u ↦ (1 / K) * Real.exp ((kParam r v - 1) / 2 * u +
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ) *
        ((kParam r v - 1) / 2 * w (K * Real.exp u) (T - τ) +
          K * Real.exp u * deriv (fun z ↦ w z (T - τ)) (K * Real.exp u)) :=
    funext fun u ↦ (hasDerivAt_yOfW_space (r := r) (v := v) hK hw hτ (h := u)).deriv
  have hkexp : HasDerivAt (fun u ↦ K * Real.exp u) (K * Real.exp h) h :=
    (Real.hasDerivAt_exp h).const_mul K
  have hexp_h :
      HasDerivAt (fun u ↦ (1 / K) * Real.exp ((kParam r v - 1) / 2 * u +
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ))
        ((1 / K) * (Real.exp ((kParam r v - 1) / 2 * h +
            (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ) * ((kParam r v - 1) / 2))) h := by
    have hlin := ((hasDerivAt_id h).const_mul ((kParam r v - 1) / 2)).add_const
      ((kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ)
    convert hlin.exp.const_mul (1 / K) using 1
    · ext u
      simp
    · simp only [id_eq, mul_one]
  have hw0 : HasDerivAt ((fun z ↦ w z (T - τ)) ∘ fun u ↦ K * Real.exp u)
      (deriv (fun z ↦ w z (T - τ)) (K * Real.exp h) * (K * Real.exp h)) h :=
    hwx.hasDerivAt.comp h hkexp
  have hw1 : HasDerivAt ((fun z ↦ deriv (fun y ↦ w y (T - τ)) z) ∘ fun u ↦ K * Real.exp u)
      (deriv (deriv (fun z ↦ w z (T - τ))) (K * Real.exp h) * (K * Real.exp h)) h :=
    hwxx.hasDerivAt.comp h hkexp
  have h_sp2 : HasDerivAt (deriv fun u ↦ yOfW r v K T w u τ)
      ((1 / K * (Real.exp ((kParam r v - 1) / 2 * h +
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ) * ((kParam r v - 1) / 2))) *
        ((kParam r v - 1) / 2 * w (K * Real.exp h) (T - τ) +
          K * Real.exp h * deriv (fun z ↦ w z (T - τ)) (K * Real.exp h)) +
      (1 / K * Real.exp ((kParam r v - 1) / 2 * h +
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * τ)) *
        ((kParam r v - 1) / 2 * (deriv (fun z ↦ w z (T - τ)) (K * Real.exp h) * (K * Real.exp h)) +
          (K * Real.exp h * (deriv (deriv (fun z ↦ w z (T - τ))) (K * Real.exp h) *
              (K * Real.exp h)) +
            K * Real.exp h * deriv (fun z ↦ w z (T - τ)) (K * Real.exp h)))) h := by
    rw [heq]
    refine (hexp_h.mul ((hw0.const_mul ((kParam r v - 1) / 2)).add (hkexp.mul hw1))).congr_deriv ?_
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    ring
  refine ⟨h_time.differentiableAt, h_sp1.differentiableAt, h_sp2.differentiableAt, ?_⟩
  rw [kfpPdeResidual_def, h_time.deriv, h_sp2.deriv]
  rw [bsPdeResidual_def] at hwpde
  have hw_eq : deriv (fun u ↦ w (K * Real.exp h) u) (T - τ) =
      r * w (K * Real.exp h) (T - τ) -
        r * (K * Real.exp h) * deriv (fun z ↦ w z (T - τ)) (K * Real.exp h) -
        1 / 2 * v ^ 2 * (K * Real.exp h) ^ 2 *
          deriv (deriv (fun z ↦ w z (T - τ))) (K * Real.exp h) :=
    sub_eq_zero.1 hwpde
  rw [hw_eq, kParam_def]
  have hK0 : K ≠ 0 := hK.ne'
  field_simp
  ring

/-! ### Initial condition and fundamental heat solution -/

/-- Transformed call payoff as initial condition for the Kolmogorov–Fokker–Planck equation. -/
def yInit (r v u : ℝ) : ℝ :=
  (Real.exp ((kParam r v + 1) / 2 * u) - Real.exp ((kParam r v - 1) / 2 * u))⁺

/-- Unfolding lemma for `yInit`. -/
theorem yInit_def (r v u : ℝ) :
    yInit r v u =
      (Real.exp ((kParam r v + 1) / 2 * u) - Real.exp ((kParam r v - 1) / 2 * u))⁺ :=
  rfl

/-- `yInit` is nonnegative everywhere. -/
theorem yInit_nonneg (r v u : ℝ) : 0 ≤ yInit r v u :=
  posPart_nonneg _

/-- `yInit` vanishes for nonpositive spatial argument `u ≤ 0`. -/
theorem yInit_of_nonpos (r v : ℝ) {u : ℝ} (hu : u ≤ 0) : yInit r v u = 0 := by
  rw [yInit_def, posPart_eq_zero, sub_nonpos, Real.exp_le_exp]
  linarith

/-- Closed form of `yInit` for nonnegative `u ≥ 0`. -/
theorem yInit_of_nonneg (r v : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    yInit r v u = Real.exp ((kParam r v + 1) / 2 * u) - Real.exp ((kParam r v - 1) / 2 * u) := by
  rw [yInit_def, posPart_eq_self, sub_nonneg, Real.exp_le_exp]
  linarith

/-- Closed form of `yInit` for strictly positive `u > 0`. -/
theorem yInit_of_pos (r v : ℝ) {u : ℝ} (hu : 0 < u) :
    yInit r v u = Real.exp ((kParam r v + 1) / 2 * u) - Real.exp ((kParam r v - 1) / 2 * u) :=
  yInit_of_nonneg r v hu.le

/-- `yInit` agrees with the transformed European call terminal payoff for any `K > 0`. -/
theorem yInit_eq_transformed_payoff (r v : ℝ) {K : ℝ} (hK : 0 < K) (h : ℝ) :
    yInit r v h =
      (1 / K) * (K * Real.exp h - K)⁺ * Real.exp ((kParam r v - 1) / 2 * h) := by
  have hc : 0 ≤ (1 / K) * Real.exp ((kParam r v - 1) / 2 * h) := by positivity
  by_cases hh : 0 ≤ h
  · have hpay : 0 ≤ K * Real.exp h - K := by
      have : 1 ≤ Real.exp h := Real.one_le_exp hh
      nlinarith
    rw [yInit_of_nonneg r v hh, posPart_eq_self.2 hpay]
    calc
      Real.exp ((kParam r v + 1) / 2 * h) - Real.exp ((kParam r v - 1) / 2 * h)
        = Real.exp ((kParam r v - 1) / 2 * h + h) - Real.exp ((kParam r v - 1) / 2 * h) := by
          congr 2; ring
      _ = (Real.exp h - 1) * Real.exp ((kParam r v - 1) / 2 * h) := by
          rw [Real.exp_add]; ring
      _ = (1 / K) * (K * Real.exp h - K) * Real.exp ((kParam r v - 1) / 2 * h) := by
          have hK0 : K ≠ 0 := hK.ne'
          field_simp
  · have hh' : h ≤ 0 := (not_le.1 hh).le
    have hpay : K * Real.exp h - K ≤ 0 := by
      have : Real.exp h ≤ 1 := Real.exp_le_one_iff.2 hh'
      nlinarith
    rw [yInit_of_nonpos r v hh', posPart_eq_zero.2 hpay, mul_zero, zero_mul]

/-- Exponential upper bound on `|yInit r v u|`. -/
theorem yInit_abs_le (r v u : ℝ) :
    |yInit r v u| ≤ Real.exp ((kParam r v + 1) / 2 * u) := by
  rw [abs_of_nonneg (yInit_nonneg r v u)]
  by_cases hu : u ≤ 0
  · rw [yInit_of_nonpos r v hu]
    exact (Real.exp_pos _).le
  · rw [yInit_of_pos r v (lt_of_not_ge hu)]
    linarith [Real.exp_pos ((kParam r v - 1) / 2 * u)]

/-- Fundamental heat solution integral for the transformed Black–Scholes call problem. -/
def yFund (r v h τ : ℝ) : ℝ :=
  ∫ u, yInit r v u * normalPDF h (v ^ 2 * τ) u

/-- Unfolding lemma for `yFund`. -/
theorem yFund_def (r v h τ : ℝ) :
    yFund r v h τ = ∫ u, yInit r v u * normalPDF h (v ^ 2 * τ) u :=
  rfl

/-- Integrability of `u ↦ yInit r v u * normalPDF h (v^2 * τ) u` on `ℝ`. -/
theorem integrable_yInit_mul_normalPDF (r v h τ : ℝ) :
    Integrable (fun u ↦ yInit r v u * normalPDF h (v ^ 2 * τ) u) := by
  by_cases hv : v ^ 2 * τ ≤ 0
  · have hzero : (v ^ 2 * τ).toNNReal = 0 := Real.toNNReal_of_nonpos hv
    simp [normalPDF_def, hzero]
  · have hpos : 0 < v ^ 2 * τ := lt_of_not_ge hv
    have hne : (v ^ 2 * τ).toNNReal ≠ 0 := by
      intro hz
      have := congr_arg NNReal.toReal hz
      rw [Real.coe_toNNReal _ hpos.le, NNReal.coe_zero] at this
      exact hpos.ne' this
    have hexp_gauss : Integrable (fun u ↦ Real.exp ((kParam r v + 1) / 2 * u))
        (gaussianReal h (v ^ 2 * τ).toNNReal) :=
      integrable_exp_mul_gaussianReal ((kParam r v + 1) / 2)
    have hexp : Integrable (fun u ↦ Real.exp ((kParam r v + 1) / 2 * u) *
        gaussianPDFReal h (v ^ 2 * τ).toNNReal u) := by
      have h1 := (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hne).1 hexp_gauss
      simpa [smul_eq_mul, mul_comm] using h1
    refine hexp.mono ?_ ?_
    · have hm : Measurable (fun u ↦ yInit r v u * normalPDF h (v ^ 2 * τ) u) := by
        unfold yInit normalPDF
        simp only [posPart_def]
        fun_prop
      exact hm.aestronglyMeasurable
    · refine ae_of_all _ fun u ↦ ?_
      rw [normalPDF_def, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))]
      exact mul_le_mul_of_nonneg_right (yInit_abs_le r v u) (gaussianPDFReal_nonneg _ _ _)

/-- The fundamental heat solution integral is nonnegative. -/
theorem yFund_nonneg (r v h τ : ℝ) : 0 ≤ yFund r v h τ :=
  integral_nonneg fun u ↦ mul_nonneg (yInit_nonneg r v u) (gaussianPDFReal_nonneg _ _ _)

end Papers.arxiv_2609_36447
