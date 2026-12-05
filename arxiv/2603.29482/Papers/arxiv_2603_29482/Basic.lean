module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berthold-Georg Englert, "Thomas-Fermi
   equation revisited: A variation on a theme by Majorana", arXiv:2603.29482 (v2),
   https://arxiv.org/abs/2603.29482v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Basic
public import PaperLib.NumberTheory.Real.QuadraticSubfield

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations of the Thomas--Fermi Equation and Scale-Invariant Variables

Core constants, $\mathbb{Q}(\sqrt{73})$ rationality helpers (reusing `Real.IsRatSqrt 73`), the
second-order Thomas--Fermi differential equation, Emden--Fowler scaling symmetries, differential
identities, and Majorana's scale-invariant (homology-invariant) variables.

## Main declarations

- `Papers.arxiv_2603_29482.gamma`, `Papers.arxiv_2603_29482.sigma`: asymptotic exponents
  $(\sqrt{73} - 7)/2$ and $(\sqrt{73} + 7)/2$.
- `Papers.arxiv_2603_29482.isRatSqrt_gamma`, `Papers.arxiv_2603_29482.isRatSqrt_sigma`:
  $\mathbb{Q}(\sqrt{73})$ membership via `Real.IsRatSqrt 73`.
- `Papers.arxiv_2603_29482.tfRhs`, `Papers.arxiv_2603_29482.IsTFOn`: second-order
  Thomas--Fermi differential equation on a domain $S \subseteq \mathbb{R}$.
- `Papers.arxiv_2603_29482.IsNeutralTFSolution`, `Papers.arxiv_2603_29482.IsIonizedTFSolution`,
  `Papers.arxiv_2603_29482.IsPositiveIonTFSolution`: neutral, weakly-ionized, and positive-ion
  boundary value problems.
- `Papers.arxiv_2603_29482.emdenFowlerScale_solves`, `Papers.arxiv_2603_29482.tfScale_solves`:
  scaling invariance of generalized Emden--Fowler and Thomas--Fermi solutions.
- `Papers.arxiv_2603_29482.tf_differential_identity_one`,
  `Papers.arxiv_2603_29482.tf_differential_identity_two`,
  `Papers.arxiv_2603_29482.tf_differential_identity_three`: exact differential identities along
  positive Thomas--Fermi solutions.
- `Papers.arxiv_2603_29482.homP`, `Papers.arxiv_2603_29482.homQ`,
  `Papers.arxiv_2603_29482.homR`: Majorana's scale-invariant combinations and their first-order
  log-derivative system and endpoint limits.

## Source correspondence

- Compiled source `TFM-arXiv-v2.tex` (`arXiv:2603.29482v2`),
  Section 3 (`\label{sec:setstage}`, `\label{eq:M1a}`--`\label{eq:M2}`) and Section 10.

## Formalization Notes

- None in Section 3 or Section 10.
-/

public section

namespace Papers.arxiv_2603_29482

open Filter Topology

/-! ### Core Constants and Exponents -/

/-- The quadratic irrational $\sqrt{73}$ governing the asymptotic exponents of the Thomas--Fermi
equation. -/
@[expose] noncomputable def sqrt73 : ℝ := Real.sqrt 73

/-- The neutral-atom large-$x$ decay exponent $\gamma = (\sqrt{73} - 7)/2$. -/
@[expose] noncomputable def gamma : ℝ := (sqrt73 - 7) / 2

/-- The weakly-ionized small-$x$ correction exponent $\sigma = (\sqrt{73} + 7)/2$. -/
@[expose] noncomputable def sigma : ℝ := (sqrt73 + 7) / 2

/-- The Majorana scale parameter $\lambda = 144^{1/3}$ ensuring $F(0) = 1$ in Case (i). -/
@[expose] noncomputable def majoranaScale : ℝ := (144 : ℝ) ^ ((1 / 3 : ℝ))

lemma sqrt73_def : sqrt73 = Real.sqrt 73 := rfl
lemma gamma_def : gamma = (sqrt73 - 7) / 2 := rfl
lemma sigma_def : sigma = (sqrt73 + 7) / 2 := rfl
lemma majoranaScale_def : majoranaScale = (144 : ℝ) ^ ((1 / 3 : ℝ)) := rfl

lemma sqrt73_nonneg : 0 ≤ sqrt73 := Real.sqrt_nonneg 73

@[simp]
lemma sqrt73_sq : sqrt73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)

lemma sqrt73_pos : 0 < sqrt73 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt73_gt_eight : 8 < sqrt73 := by
  have h : (8 : ℝ) ^ 2 < 73 := by norm_num
  rw [← sqrt73_sq] at h
  nlinarith [sqrt73_nonneg]

lemma sqrt73_lt_nine : sqrt73 < 9 := by
  have h : (73 : ℝ) < 9 ^ 2 := by norm_num
  rw [← sqrt73_sq] at h
  nlinarith [sqrt73_nonneg]

lemma gamma_pos : 0 < gamma := by
  have h7 : (7 : ℝ) ^ 2 < 73 := by norm_num
  rw [← sqrt73_sq] at h7
  have hgt : 7 < sqrt73 := by nlinarith [sqrt73_nonneg]
  rw [gamma_def]; linarith

lemma sigma_pos : 0 < sigma := by
  rw [sigma_def]; linarith [sqrt73_pos]

lemma sigma_sub_gamma : sigma - gamma = 7 := by
  rw [sigma_def, gamma_def]; ring

lemma sigma_add_gamma : sigma + gamma = sqrt73 := by
  rw [sigma_def, gamma_def]; ring

lemma gamma_mul_sigma : gamma * sigma = 6 := by
  rw [gamma_def, sigma_def]
  have h : (sqrt73 - 7) / 2 * ((sqrt73 + 7) / 2) = (sqrt73 ^ 2 - 49) / 4 := by ring
  rw [h, sqrt73_sq]; norm_num

lemma gamma_sq_eq : gamma ^ 2 + 7 * gamma - 6 = 0 := by
  rw [gamma_def]
  have h : ((sqrt73 - 7) / 2) ^ 2 + 7 * ((sqrt73 - 7) / 2) - 6 = (sqrt73 ^ 2 - 73) / 4 := by ring
  rw [h, sqrt73_sq]; norm_num

lemma sigma_sq_eq : sigma ^ 2 - 7 * sigma - 6 = 0 := by
  rw [sigma_def]
  have h : ((sqrt73 + 7) / 2) ^ 2 - 7 * ((sqrt73 + 7) / 2) - 6 = (sqrt73 ^ 2 - 73) / 4 := by ring
  rw [h, sqrt73_sq]; norm_num

lemma majoranaScale_pos : 0 < majoranaScale :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma majoranaScale_pow_three : majoranaScale ^ 3 = 144 := by
  rw [majoranaScale_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-! ### Quadratic Field $\mathbb{Q}(\sqrt{73})$ (`Real.IsRatSqrt 73`) -/

lemma isRatSqrt_sqrt73 : Real.IsRatSqrt 73 sqrt73 := by
  simpa [sqrt73_def] using Real.isRatSqrt_sqrt 73

lemma isRatSqrt_gamma : Real.IsRatSqrt 73 gamma := by
  rw [gamma_def]
  exact (isRatSqrt_sqrt73.sub (Real.isRatSqrt_natCast 73 7)).div (Real.isRatSqrt_natCast 73 2)

lemma isRatSqrt_sigma : Real.IsRatSqrt 73 sigma := by
  rw [sigma_def]
  exact (isRatSqrt_sqrt73.add (Real.isRatSqrt_natCast 73 7)).div (Real.isRatSqrt_natCast 73 2)

lemma isRatSqrt_sum {ι : Type*} (d : ℕ) (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, Real.IsRatSqrt d (f i)) : Real.IsRatSqrt d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Real.isRatSqrt_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Second-Order Thomas--Fermi Differential Equation -/

/-- Right-hand side of the Thomas--Fermi equation $f''(x) = x^{-1/2} f(x)^{3/2}$ for $f(x) \ge 0$
and $0$ for $f(x) \le 0$. -/
@[expose] noncomputable def tfRhs (x y : ℝ) : ℝ :=
  if 0 ≤ y then x ^ (-(1 / 2 : ℝ)) * y ^ ((3 / 2 : ℝ)) else 0

lemma tfRhs_of_nonneg {x y : ℝ} (hy : 0 ≤ y) :
    tfRhs x y = x ^ (-(1 / 2 : ℝ)) * y ^ ((3 / 2 : ℝ)) :=
  ite_eq_left_iff.mpr (fun h => absurd hy h)

lemma tfRhs_of_nonpos {x y : ℝ} (hy : y ≤ 0) : tfRhs x y = 0 := by
  by_cases h0 : y = 0
  · subst h0; simp [tfRhs]
  · exact ite_eq_right_iff.mpr (fun h => absurd (lt_of_le_of_ne hy h0) (not_lt.mpr h))

/-- Predicate stating that $f : \mathbb{R} \to \mathbb{R}$ is twice differentiable on $S$ and
satisfies the second-order Thomas--Fermi differential equation at every $x \in S$. -/
@[expose] def IsTFOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (tfRhs x (f x)) x

lemma IsTFOn.hasDerivAt_first {f : ℝ → ℝ} {S : Set ℝ} (hf : IsTFOn f S) {x : ℝ} (hx : x ∈ S) :
    HasDerivAt f (deriv f x) x :=
  (hf x hx).1

lemma IsTFOn.hasDerivAt_second {f : ℝ → ℝ} {S : Set ℝ} (hf : IsTFOn f S) {x : ℝ} (hx : x ∈ S) :
    HasDerivAt (deriv f) (tfRhs x (f x)) x :=
  (hf x hx).2

lemma IsTFOn.second_deriv_of_pos {f : ℝ → ℝ} {S : Set ℝ} (hf : IsTFOn f S) {x : ℝ} (hx : x ∈ S)
    (hpos : 0 < f x) :
    HasDerivAt (deriv f) (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ))) x := by
  rw [← tfRhs_of_nonneg hpos.le]
  exact hf.hasDerivAt_second hx

lemma IsTFOn.hasDerivAt_deriv_deriv {f : ℝ → ℝ} {S : Set ℝ} (hf : IsTFOn f S) {x : ℝ}
    (hx : x ∈ S) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  (hf.hasDerivAt_second hx).congr_deriv (hf.hasDerivAt_second hx).deriv.symm

/-- Case (i) boundary and asymptotic conditions for the neutral-atom Thomas--Fermi function $F(x)$
on $[0, \infty)$ with initial slope $-B$ and large-$x$ coefficient $\beta$. -/
@[expose] def IsNeutralTFSolution (F : ℝ → ℝ) (B beta : ℝ) : Prop :=
  IsTFOn F (Set.Ioi 0) ∧
  ContinuousOn F (Set.Ici 0) ∧
  (∀ x ≥ 0, 0 < F x) ∧
  (∀ x > 0, deriv F x < 0) ∧
  F 0 = 1 ∧
  Tendsto (deriv F) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-B)) ∧
  Tendsto (fun x => (1 - x ^ 3 * F x / 144) * x ^ gamma) atTop (nhds beta)

lemma IsNeutralTFSolution.isTFOn {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) : IsTFOn F (Set.Ioi 0) := hF.1

lemma IsNeutralTFSolution.continuousOn {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) : ContinuousOn F (Set.Ici 0) := hF.2.1

lemma IsNeutralTFSolution.pos {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) {x : ℝ} (hx : 0 ≤ x) : 0 < F x := hF.2.2.1 x hx

lemma IsNeutralTFSolution.deriv_neg {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) {x : ℝ} (hx : 0 < x) : deriv F x < 0 := hF.2.2.2.1 x hx

lemma IsNeutralTFSolution.at_zero {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) : F 0 = 1 := hF.2.2.2.2.1

lemma IsNeutralTFSolution.deriv_at_zero {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    Tendsto (deriv F) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-B)) := hF.2.2.2.2.2.1

lemma IsNeutralTFSolution.asymptotic_beta {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    Tendsto (fun x => (1 - x ^ 3 * F x / 144) * x ^ gamma) atTop (nhds beta) :=
  hF.2.2.2.2.2.2

/-- Case (ii) boundary and asymptotic conditions for the weakly-ionized Thomas--Fermi function
$\Phi(x)$ on $(0, 1]$ with endpoint slope $-\Lambda^2$ and small-$x$ coefficient $\alpha$. -/
@[expose] def IsIonizedTFSolution (Phi : ℝ → ℝ) (Lam alpha : ℝ) : Prop :=
  IsTFOn Phi (Set.Ioo 0 1) ∧
  ContinuousOn Phi (Set.Ioc 0 1) ∧
  (∀ x ∈ Set.Ioo 0 1, 0 < Phi x) ∧
  (∀ x ∈ Set.Ioo 0 1, deriv Phi x < 0) ∧
  Phi 1 = 0 ∧
  Tendsto (deriv Phi) (nhdsWithin 1 (Set.Iio 1)) (nhds (-(Lam ^ 2))) ∧
  Tendsto (fun x => (1 - x ^ 3 * Phi x / 144) * x ^ (-sigma))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds alpha)

lemma IsIonizedTFSolution.isTFOn {Phi : ℝ → ℝ} {Lam alpha : ℝ}
    (hPhi : IsIonizedTFSolution Phi Lam alpha) : IsTFOn Phi (Set.Ioo 0 1) := hPhi.1

lemma IsIonizedTFSolution.continuousOn {Phi : ℝ → ℝ} {Lam alpha : ℝ}
    (hPhi : IsIonizedTFSolution Phi Lam alpha) : ContinuousOn Phi (Set.Ioc 0 1) := hPhi.2.1

lemma IsIonizedTFSolution.pos {Phi : ℝ → ℝ} {Lam alpha : ℝ}
    (hPhi : IsIonizedTFSolution Phi Lam alpha) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < Phi x := hPhi.2.2.1 x hx

lemma IsIonizedTFSolution.deriv_neg {Phi : ℝ → ℝ} {Lam alpha : ℝ}
    (hPhi : IsIonizedTFSolution Phi Lam alpha) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    deriv Phi x < 0 := hPhi.2.2.2.1 x hx

lemma IsIonizedTFSolution.at_one {Phi : ℝ → ℝ} {Lam alpha : ℝ}
    (hPhi : IsIonizedTFSolution Phi Lam alpha) : Phi 1 = 0 := hPhi.2.2.2.2.1

lemma IsIonizedTFSolution.deriv_at_one {Phi : ℝ → ℝ} {Lam alpha : ℝ}
    (hPhi : IsIonizedTFSolution Phi Lam alpha) :
    Tendsto (deriv Phi) (nhdsWithin 1 (Set.Iio 1)) (nhds (-(Lam ^ 2))) := hPhi.2.2.2.2.2.1

lemma IsIonizedTFSolution.asymptotic_alpha {Phi : ℝ → ℝ} {Lam alpha : ℝ}
    (hPhi : IsIonizedTFSolution Phi Lam alpha) :
    Tendsto (fun x => (1 - x ^ 3 * Phi x / 144) * x ^ (-sigma))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds alpha) := hPhi.2.2.2.2.2.2

/-! ### Generalized Emden--Fowler and Thomas--Fermi Scaling Symmetries -/

/-- Rescaling $f_\lambda(x) = \lambda^{(a+2)/(b-1)} f(\lambda x)$ for the generalized Emden--Fowler
equation $f''(x) = \pm x^a f(x)^b$ ($b \neq 1$). -/
@[expose] noncomputable def emdenFowlerScale (a b lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  lam ^ ((a + 2) / (b - 1)) * f (lam * x)

/-- Thomas--Fermi scaling transformation $f_\lambda(x) = \lambda^3 f(\lambda x)$ ($\lambda > 0$). -/
@[expose] noncomputable def tfScale (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  lam ^ 3 * f (lam * x)

@[simp]
lemma emdenFowlerScale_apply (a b lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    emdenFowlerScale a b lam f x = lam ^ ((a + 2) / (b - 1)) * f (lam * x) := rfl

@[simp]
lemma tfScale_apply (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    tfScale lam f x = lam ^ 3 * f (lam * x) := rfl

lemma tfScale_eq_emdenFowlerScale (lam : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    tfScale lam f x = emdenFowlerScale (-(1 / 2)) (3 / 2) lam f x := by
  simp only [tfScale_apply, emdenFowlerScale_apply]
  have hexp : (-(1 / 2 : ℝ) + 2) / (3 / 2 - 1) = (3 : ℝ) := by norm_num
  rw [hexp, Real.rpow_ofNat]

/-- Scaling invariance of $f''(x) = s \cdot x^a f(x)^b$ ($s \in \mathbb{R}$, $b \neq 1$) under
$f_\lambda(x) = \lambda^{(a+2)/(b-1)} f(\lambda x)$ for $\lambda > 0$, $x > 0$, and
$f(\lambda x) > 0$. -/
theorem emdenFowlerScale_solves {a b s lam x : ℝ} {f : ℝ → ℝ}
    (hb : b ≠ 1) (hlam : 0 < lam) (hx : 0 < x) (hpos : 0 < f (lam * x))
    (hf1 : ∀ y > 0, HasDerivAt f (deriv f y) y)
    (hf2 : HasDerivAt (deriv f) (s * (lam * x) ^ a * f (lam * x) ^ b) (lam * x)) :
    HasDerivAt (deriv (emdenFowlerScale a b lam f))
      (s * x ^ a * emdenFowlerScale a b lam f x ^ b) x := by
  set p := (a + 2) / (b - 1)
  have hp_eq : a + p + 2 - p * b = 0 := by
    dsimp only [p]
    have hb' : b - 1 ≠ 0 := sub_ne_zero.mpr hb
    field_simp [hb']
    ring
  have hev : deriv (emdenFowlerScale a b lam f) =ᶠ[nhds x]
      fun y => lam ^ (p + 1) * deriv f (lam * y) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    have hlin : HasDerivAt (fun z => lam * z) lam y := by
      simpa using (hasDerivAt_id y).const_mul lam
    have hcomp := (hf1 (lam * y) (mul_pos hlam hy)).comp y hlin
    have hsc : HasDerivAt (emdenFowlerScale a b lam f)
        (lam ^ p * (deriv f (lam * y) * lam)) y := by
      have hmul := hcomp.const_mul (lam ^ p)
      exact hmul
    rw [hsc.deriv, Real.rpow_add_one hlam.ne']
    ring
  have hlinx : HasDerivAt (fun z => lam * z) lam x := by
    simpa using (hasDerivAt_id x).const_mul lam
  have h2 := (hf2.comp x hlinx).const_mul (lam ^ (p + 1))
  refine (h2.congr_of_eventuallyEq hev).congr_deriv ?_
  have hpow_comb : lam ^ a * (lam ^ p * lam * lam) =
      lam ^ (p * b) * lam ^ (a + p + 2 - p * b) := by
    have hl : lam ^ a * (lam ^ p * lam * lam) = lam ^ (a + (p + 1 + 1)) := by
      rw [← Real.rpow_add_one hlam.ne', ← Real.rpow_add_one hlam.ne', ← Real.rpow_add hlam]
    have hr : lam ^ (p * b) * lam ^ (a + p + 2 - p * b) = lam ^ (p * b + (a + p + 2 - p * b)) := by
      rw [← Real.rpow_add hlam]
    rw [hl, hr]
    congr 1
    ring
  rw [Real.mul_rpow hlam.le hx.le, Real.rpow_add_one hlam.ne', emdenFowlerScale_apply,
    Real.mul_rpow (Real.rpow_nonneg hlam.le _) hpos.le, ← Real.rpow_mul hlam.le]
  calc
    lam ^ p * lam * (s * (lam ^ a * x ^ a) * f (lam * x) ^ b * lam)
      = s * x ^ a * f (lam * x) ^ b * (lam ^ a * (lam ^ p * lam * lam)) := by ring
    _ = s * x ^ a * f (lam * x) ^ b * (lam ^ (p * b) * lam ^ (a + p + 2 - p * b)) := by
        rw [hpow_comb]
    _ = s * x ^ a * (lam ^ (p * b) * f (lam * x) ^ b) * lam ^ (0 : ℝ) := by
        rw [hp_eq]; ring
    _ = s * x ^ a * (lam ^ (p * b) * f (lam * x) ^ b) := by simp

/-- Scaling invariance of positive Thomas--Fermi solutions under
$f_\lambda(x) = \lambda^3 f(\lambda x)$. -/
theorem tfScale_solves {lam x : ℝ} {f : ℝ → ℝ}
    (hlam : 0 < lam) (hx : 0 < x) (hpos : 0 < f (lam * x))
    (hf : IsTFOn f (Set.Ioi 0)) :
    HasDerivAt (deriv (tfScale lam f))
      ((x ^ (-(1 / 2 : ℝ))) * tfScale lam f x ^ ((3 / 2 : ℝ))) x := by
  have heq : tfScale lam f = emdenFowlerScale (-(1 / 2)) (3 / 2) lam f := by
    ext y; exact tfScale_eq_emdenFowlerScale lam f y
  rw [heq]
  have h2 := hf.second_deriv_of_pos (mul_pos hlam hx) hpos
  have h2' : HasDerivAt (deriv f)
      (1 * (lam * x) ^ (-(1 / 2 : ℝ)) * f (lam * x) ^ ((3 / 2 : ℝ))) (lam * x) := by
    simpa [one_mul] using h2
  have hres := emdenFowlerScale_solves (by norm_num : (3 / 2 : ℝ) ≠ 1) hlam hx hpos
    (fun y hy => hf.hasDerivAt_first hy) h2'
  simpa [one_mul] using hres

/-! ### Exact Differential Identities for Thomas--Fermi Solutions -/

private lemma hasDerivAt_tf_second_deriv {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0)) :
    HasDerivAt (deriv (deriv f))
      (-(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)) +
        (3 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * f x ^ ((1 / 2 : ℝ)) * deriv f x) x := by
  have hf1x : HasDerivAt f (deriv f x) x := hf.hasDerivAt_first hx
  have hev : deriv (deriv f) =ᶠ[nhds x]
      fun y => y ^ (-(1 / 2 : ℝ)) * f y ^ ((3 / 2 : ℝ)) := by
    have hcont : ContinuousAt f x := hf1x.continuousAt
    have hpos_ev : ∀ᶠ y in nhds x, 0 < f y := hcont.eventually (lt_mem_nhds hpos)
    filter_upwards [eventually_gt_nhds hx, hpos_ev] with y hy hyf
    exact (hf.second_deriv_of_pos hy hyf).deriv
  have hd1 : HasDerivAt (fun y : ℝ => y ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd2 : HasDerivAt (fun y : ℝ => f y ^ ((3 / 2 : ℝ)))
      (((3 / 2 : ℝ) * f x ^ ((3 / 2 : ℝ) - 1)) * deriv f x) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp x hf1x
  have hmul := hd1.mul hd2
  refine (hmul.congr_of_eventuallyEq hev).congr_deriv ?_
  have he1 : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  have he2 : (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) := by norm_num
  rw [he1, he2]
  ring

/-- First exact differential identity:
$\frac{d}{dx}(5 f f' - 5 x (f')^2 + 4 x f f'') = 7 x^{-1/2} f^{5/2}$. -/
theorem tf_differential_identity_one {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0)) :
    HasDerivAt
      (fun y => 5 * f y * deriv f y - 5 * y * deriv f y ^ 2 +
        4 * y * f y * deriv (deriv f) y)
      (7 * x ^ (-(1 / 2 : ℝ)) * f x ^ ((5 / 2 : ℝ))) x := by
  have hd1 := hf.hasDerivAt_first hx
  have hd2 := hf.hasDerivAt_deriv_deriv hx
  have hd3 := hasDerivAt_tf_second_deriv hx hpos hf
  have h2eq : deriv (deriv f) x = x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)) :=
    (hf.second_deriv_of_pos hx hpos).deriv
  have hterm1 : HasDerivAt (fun y => 5 * f y * deriv f y)
      (5 * deriv f x * deriv f x + 5 * f x * deriv (deriv f) x) x := by
    have h := (hd1.const_mul 5).mul hd2
    refine h.congr_deriv ?_
    ring
  have hd2_sq : HasDerivAt (fun y => deriv f y ^ 2)
      (deriv (deriv f) x * deriv f x + deriv f x * deriv (deriv f) x) x := by
    have h := hd2.mul hd2
    have hfun : deriv f * deriv f = (fun y => deriv f y ^ 2) := by
      ext y; simp [sq]
    rwa [hfun] at h
  have hterm2 : HasDerivAt (fun y => 5 * y * deriv f y ^ 2)
      (5 * 1 * deriv f x ^ 2 +
        5 * x * (deriv (deriv f) x * deriv f x + deriv f x * deriv (deriv f) x)) x :=
    ((hasDerivAt_id x).const_mul 5).mul hd2_sq
  have hterm3 : HasDerivAt (fun y => 4 * y * f y * deriv (deriv f) y)
      ((4 * 1 * f x + 4 * x * deriv f x) * deriv (deriv f) x +
        4 * x * f x *
          (-(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)) +
            (3 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * f x ^ ((1 / 2 : ℝ)) * deriv f x)) x :=
    (((hasDerivAt_id x).const_mul 4).mul hd1).mul hd3
  refine ((hterm1.sub hterm2).add hterm3).congr_deriv ?_
  rw [h2eq]
  have hx_pow : x * x ^ (-(3 / 2 : ℝ)) = x ^ (-(1 / 2 : ℝ)) := by
    calc
      x * x ^ (-(3 / 2 : ℝ)) = x ^ (1 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by simp
      _ = x ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by rw [← Real.rpow_add hx]
      _ = x ^ (-(1 / 2 : ℝ)) := by norm_num
  have hf_pow1 : f x * f x ^ ((3 / 2 : ℝ)) = f x ^ ((5 / 2 : ℝ)) := by
    calc
      f x * f x ^ ((3 / 2 : ℝ)) = f x ^ (1 : ℝ) * f x ^ ((3 / 2 : ℝ)) := by simp
      _ = f x ^ ((1 : ℝ) + (3 / 2 : ℝ)) := by rw [← Real.rpow_add hpos]
      _ = f x ^ ((5 / 2 : ℝ)) := by norm_num
  have hf_pow2 : f x * f x ^ ((1 / 2 : ℝ)) = f x ^ ((3 / 2 : ℝ)) := by
    calc
      f x * f x ^ ((1 / 2 : ℝ)) = f x ^ (1 : ℝ) * f x ^ ((1 / 2 : ℝ)) := by simp
      _ = f x ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by rw [← Real.rpow_add hpos]
      _ = f x ^ ((3 / 2 : ℝ)) := by norm_num
  calc
    5 * deriv f x * deriv f x + 5 * f x * (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ))) -
        (5 * 1 * deriv f x ^ 2 +
          5 * x * ((x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ))) * deriv f x +
            deriv f x * (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ))))) +
        ((4 * 1 * f x + 4 * x * deriv f x) * (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ))) +
          4 * x * f x *
            (-(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)) +
              (3 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * f x ^ ((1 / 2 : ℝ)) * deriv f x))
      = 9 * x ^ (-(1 / 2 : ℝ)) * (f x * f x ^ ((3 / 2 : ℝ))) -
          2 * (x * x ^ (-(3 / 2 : ℝ))) * (f x * f x ^ ((3 / 2 : ℝ))) +
          6 * x * x ^ (-(1 / 2 : ℝ)) * deriv f x * (f x * f x ^ ((1 / 2 : ℝ))) -
          6 * x * x ^ (-(1 / 2 : ℝ)) * deriv f x * f x ^ ((3 / 2 : ℝ)) := by
        ring
    _ = 7 * x ^ (-(1 / 2 : ℝ)) * f x ^ ((5 / 2 : ℝ)) := by
        rw [hx_pow, hf_pow1, hf_pow2]
        ring

/-- Second exact differential identity:
$\frac{d}{dx}(2 f f' + 5 x (f')^2 - 4 x f f'') = 7 (f')^2$. -/
theorem tf_differential_identity_two {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0)) :
    HasDerivAt
      (fun y => 2 * f y * deriv f y + 5 * y * deriv f y ^ 2 -
        4 * y * f y * deriv (deriv f) y)
      (7 * deriv f x ^ 2) x := by
  have hd1 := hf.hasDerivAt_first hx
  have hd2 := hf.hasDerivAt_deriv_deriv hx
  have h2eq : deriv (deriv f) x = x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)) :=
    (hf.second_deriv_of_pos hx hpos).deriv
  have hid1 := tf_differential_identity_one hx hpos hf
  have hprod : HasDerivAt (fun y => 7 * f y * deriv f y)
      (7 * deriv f x * deriv f x + 7 * f x * deriv (deriv f) x) x := by
    have h := (hd1.const_mul 7).mul hd2
    refine h.congr_deriv ?_
    ring
  have heq : (fun y => 2 * f y * deriv f y + 5 * y * deriv f y ^ 2 -
      4 * y * f y * deriv (deriv f) y) =
      fun y => 7 * f y * deriv f y -
        (5 * f y * deriv f y - 5 * y * deriv f y ^ 2 +
          4 * y * f y * deriv (deriv f) y) := by
    ext y; ring
  rw [heq]
  refine (hprod.sub hid1).congr_deriv ?_
  rw [h2eq]
  have hf_pow : f x * f x ^ ((3 / 2 : ℝ)) = f x ^ ((5 / 2 : ℝ)) := by
    calc
      f x * f x ^ ((3 / 2 : ℝ)) = f x ^ (1 : ℝ) * f x ^ ((3 / 2 : ℝ)) := by simp
      _ = f x ^ ((1 : ℝ) + (3 / 2 : ℝ)) := by rw [← Real.rpow_add hpos]
      _ = f x ^ ((5 / 2 : ℝ)) := by norm_num
  calc
    7 * deriv f x * deriv f x + 7 * f x * (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ))) -
        7 * x ^ (-(1 / 2 : ℝ)) * f x ^ ((5 / 2 : ℝ))
      = 7 * deriv f x ^ 2 + 7 * x ^ (-(1 / 2 : ℝ)) * (f x * f x ^ ((3 / 2 : ℝ))) -
          7 * x ^ (-(1 / 2 : ℝ)) * f x ^ ((5 / 2 : ℝ)) := by ring
    _ = 7 * deriv f x ^ 2 := by rw [hf_pow]; ring

/-- Third exact differential identity:
$\frac{d}{dx}(12 x f f' f'' - 3 f (f')^2 - 10 x (f')^3) = 12 f^4 - 13 (f')^3$. -/
theorem tf_differential_identity_three {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0)) :
    HasDerivAt
      (fun y => 12 * y * f y * deriv f y * deriv (deriv f) y -
        3 * f y * deriv f y ^ 2 - 10 * y * deriv f y ^ 3)
      (12 * f x ^ 4 - 13 * deriv f x ^ 3) x := by
  have hd1 := hf.hasDerivAt_first hx
  have hd2 := hf.hasDerivAt_deriv_deriv hx
  have hd3 := hasDerivAt_tf_second_deriv hx hpos hf
  have h2eq : deriv (deriv f) x = x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)) :=
    (hf.second_deriv_of_pos hx hpos).deriv
  have ht1 : HasDerivAt (fun y => 12 * y * f y * deriv f y * deriv (deriv f) y)
      ((((12 * 1 * f x + 12 * x * deriv f x) * deriv f x +
          12 * x * f x * deriv (deriv f) x) * deriv (deriv f) x) +
        12 * x * f x * deriv f x *
          (-(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)) +
            (3 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * f x ^ ((1 / 2 : ℝ)) * deriv f x)) x :=
    ((((hasDerivAt_id x).const_mul 12).mul hd1).mul hd2).mul hd3
  have hd2_sq : HasDerivAt (fun y => deriv f y ^ 2)
      (deriv (deriv f) x * deriv f x + deriv f x * deriv (deriv f) x) x := by
    have h := hd2.mul hd2
    have hfun : deriv f * deriv f = (fun y => deriv f y ^ 2) := by
      ext y; simp [sq]
    rwa [hfun] at h
  have hd2_cube : HasDerivAt (fun y => deriv f y ^ 3)
      ((deriv (deriv f) x * deriv f x + deriv f x * deriv (deriv f) x) * deriv f x +
        deriv f x ^ 2 * deriv (deriv f) x) x := by
    have h := hd2_sq.mul hd2
    have hfun : (fun y => deriv f y ^ 2) * deriv f = (fun y => deriv f y ^ 3) := by
      ext y; dsimp; ring
    rwa [hfun] at h
  have ht2 : HasDerivAt (fun y => 3 * f y * deriv f y ^ 2)
      (3 * deriv f x * deriv f x ^ 2 +
        3 * f x * (deriv (deriv f) x * deriv f x + deriv f x * deriv (deriv f) x)) x :=
    (hd1.const_mul 3).mul hd2_sq
  have ht3 : HasDerivAt (fun y => 10 * y * deriv f y ^ 3)
      (10 * 1 * deriv f x ^ 3 +
        10 * x * ((deriv (deriv f) x * deriv f x + deriv f x * deriv (deriv f) x) * deriv f x +
          deriv f x ^ 2 * deriv (deriv f) x)) x :=
    ((hasDerivAt_id x).const_mul 10).mul hd2_cube
  refine ((ht1.sub ht2).sub ht3).congr_deriv ?_
  rw [h2eq]
  have hx_pow : x * x ^ (-(3 / 2 : ℝ)) = x ^ (-(1 / 2 : ℝ)) := by
    calc
      x * x ^ (-(3 / 2 : ℝ)) = x ^ (1 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by simp
      _ = x ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by rw [← Real.rpow_add hx]
      _ = x ^ (-(1 / 2 : ℝ)) := by norm_num
  have hx_sq : x * (x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))) = 1 := by
    calc
      x * (x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)))
        = x ^ (1 : ℝ) * x ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hx]; simp
      _ = x ^ ((1 : ℝ) + (-(1 / 2 : ℝ) + -(1 / 2 : ℝ))) := by rw [← Real.rpow_add hx]
      _ = 1 := by norm_num
  have hf_pow1 : f x * f x ^ ((1 / 2 : ℝ)) = f x ^ ((3 / 2 : ℝ)) := by
    calc
      f x * f x ^ ((1 / 2 : ℝ)) = f x ^ (1 : ℝ) * f x ^ ((1 / 2 : ℝ)) := by simp
      _ = f x ^ ((1 : ℝ) + (1 / 2 : ℝ)) := by rw [← Real.rpow_add hpos]
      _ = f x ^ ((3 / 2 : ℝ)) := by norm_num
  have hf_four : f x * (f x ^ ((3 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ))) = f x ^ 4 := by
    calc
      f x * (f x ^ ((3 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)))
        = f x ^ (1 : ℝ) * f x ^ ((3 / 2 : ℝ) + (3 / 2 : ℝ)) := by
          rw [← Real.rpow_add hpos]; simp
      _ = f x ^ ((1 : ℝ) + ((3 / 2 : ℝ) + (3 / 2 : ℝ))) := by rw [← Real.rpow_add hpos]
      _ = f x ^ (4 : ℝ) := by norm_num
      _ = f x ^ (4 : ℕ) := Real.rpow_natCast _ 4
  calc
    (((12 * 1 * f x + 12 * x * deriv f x) * deriv f x +
        12 * x * f x * (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)))) *
          (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ))) +
        12 * x * f x * deriv f x *
          (-(1 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)) +
            (3 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) * f x ^ ((1 / 2 : ℝ)) * deriv f x)) -
        (3 * deriv f x * deriv f x ^ 2 +
          3 * f x * ((x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ))) * deriv f x +
            deriv f x * (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ))))) -
        (10 * 1 * deriv f x ^ 3 +
          10 * x * (((x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ))) * deriv f x +
            deriv f x * (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)))) * deriv f x +
            deriv f x ^ 2 * (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)))))
      = 12 * (x * (x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)))) *
          (f x * (f x ^ ((3 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)))) -
          13 * deriv f x ^ 3 -
          6 * (x * x ^ (-(3 / 2 : ℝ))) * f x * deriv f x * f x ^ ((3 / 2 : ℝ)) +
          6 * x ^ (-(1 / 2 : ℝ)) * f x * deriv f x * f x ^ ((3 / 2 : ℝ)) +
          18 * x * x ^ (-(1 / 2 : ℝ)) * deriv f x ^ 2 * (f x * f x ^ ((1 / 2 : ℝ))) -
          18 * x * x ^ (-(1 / 2 : ℝ)) * deriv f x ^ 2 * f x ^ ((3 / 2 : ℝ)) := by
        ring
    _ = 12 * f x ^ 4 - 13 * deriv f x ^ 3 := by
        rw [hx_pow, hx_sq, hf_pow1, hf_four]
        ring

/-! ### Exact Singular Solution (Non-Vacuity of `IsTFOn`) -/

/-- Sommerfeld's exact singular solution $f_{\mathrm{sing}}(x) = 144 x^{-3}$ on $(0, \infty)$. -/
@[expose] noncomputable def tfSingular (x : ℝ) : ℝ := 144 * x ^ (-(3 : ℝ))

@[simp] lemma tfSingular_apply (x : ℝ) : tfSingular x = 144 * x ^ (-(3 : ℝ)) := rfl

lemma tfSingular_pos {x : ℝ} (hx : 0 < x) : 0 < tfSingular x :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos hx _)

lemma tfSingular_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt tfSingular (-432 * x ^ (-(4 : ℝ))) x := by
  have hd : HasDerivAt (fun y : ℝ => y ^ (-(3 : ℝ))) ((-(3 : ℝ)) * x ^ (-(3 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  refine (hd.const_mul 144).congr_deriv ?_
  have he : -(3 : ℝ) - 1 = -(4 : ℝ) := by norm_num
  rw [he]; ring

/-- Non-vacuity witness: $f_{\mathrm{sing}}(x) = 144 x^{-3}$ solves the second-order
Thomas--Fermi equation at every $x > 0$. -/
theorem tfSingular_isTFOn : IsTFOn tfSingular (Set.Ioi 0) := by
  intro x hx
  have hx' : 0 < x := hx
  have hd1 := tfSingular_hasDerivAt hx'
  refine ⟨hd1.congr_deriv hd1.deriv.symm, ?_⟩
  have hev : deriv tfSingular =ᶠ[nhds x] fun y => -432 * y ^ (-(4 : ℝ)) := by
    filter_upwards [eventually_gt_nhds hx'] with y hy
    exact (tfSingular_hasDerivAt hy).deriv
  have hd2 : HasDerivAt (fun y : ℝ => y ^ (-(4 : ℝ))) ((-(4 : ℝ)) * x ^ (-(4 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx'.ne')
  refine ((hd2.const_mul (-432)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [tfRhs_of_nonneg (tfSingular_pos hx').le, tfSingular_apply]
  have he1 : -(4 : ℝ) - 1 = -(5 : ℝ) := by norm_num
  rw [he1, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 144) (Real.rpow_nonneg hx'.le _),
    ← Real.rpow_mul hx'.le]
  have h144 : (144 : ℝ) ^ ((3 / 2 : ℝ)) = 1728 := by
    have h12 : (144 : ℝ) = (12 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
    norm_num
  have hx_comb : x ^ (-(1 / 2 : ℝ)) * x ^ (-(3 : ℝ) * (3 / 2 : ℝ)) = x ^ (-(5 : ℝ)) := by
    rw [← Real.rpow_add hx']
    norm_num
  rw [h144]
  calc
    -432 * (-4 * x ^ (-(5 : ℝ))) = 1728 * x ^ (-(5 : ℝ)) := by ring
    _ = 1728 * (x ^ (-(1 / 2 : ℝ)) * x ^ (-(3 : ℝ) * (3 / 2 : ℝ))) := by rw [hx_comb]
    _ = x ^ (-(1 / 2 : ℝ)) * (1728 * x ^ (-(3 : ℝ) * (3 / 2 : ℝ))) := by ring

/-! ### Positive-Ion Finite-Radius Boundary Conditions -/

/-- Positive-ion Thomas--Fermi boundary value problem (Section 10, where
$x_{\mathrm{ch}}$ is denoted `x0` in Lean) on $[0, x_{\mathrm{ch}}]$ with degree of ionization
$q \in (0, 1)$, $f(0) = 1$, $f(x_{\mathrm{ch}}) = 0$, and
$-x_{\mathrm{ch}} f'(x_{\mathrm{ch}}) = q$. -/
@[expose] def IsPositiveIonTFSolution (f : ℝ → ℝ) (x0 q : ℝ) : Prop :=
  0 < x0 ∧ 0 < q ∧ q < 1 ∧
  IsTFOn f (Set.Ioo 0 x0) ∧
  ContinuousOn f (Set.Icc 0 x0) ∧
  (∀ x ∈ Set.Ico 0 x0, 0 < f x) ∧
  (∀ x ∈ Set.Ioo 0 x0, deriv f x < 0) ∧
  f 0 = 1 ∧
  f x0 = 0 ∧
  Tendsto (fun x => -x0 * deriv f x) (nhdsWithin x0 (Set.Iio x0)) (nhds q)

/-! ### Scale-Invariant (Homology-Invariant) Variables (`\label{eq:M1a}`--`\label{eq:M2}`) -/

/-- Majorana scale-invariant variable $P(x) = x^{3/2} f(x)^{1/2}$ for $f(x) > 0$ and $0$ for
$f(x) \le 0$. -/
@[expose] noncomputable def homP (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < f x then x ^ ((3 / 2 : ℝ)) * f x ^ ((1 / 2 : ℝ)) else 0

/-- Majorana scale-invariant variable $Q(x) = -x^4 f'(x)$. -/
@[expose] noncomputable def homQ (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -x ^ 4 * deriv f x

/-- Majorana scale-invariant variable $R(x) = -f(x)^{-4/3} f'(x)$ for $f(x) > 0$ and $0$ for
$f(x) \le 0$, so that $R(x)^{-1} = 0$ when $f(x) \le 0$. -/
@[expose] noncomputable def homR (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < f x then -f x ^ (-(4 / 3 : ℝ)) * deriv f x else 0

lemma homP_apply (f : ℝ → ℝ) (x : ℝ) :
    homP f x = if 0 < f x then x ^ ((3 / 2 : ℝ)) * f x ^ ((1 / 2 : ℝ)) else 0 := rfl

@[simp] lemma homP_apply_of_pos {f : ℝ → ℝ} {x : ℝ} (hf : 0 < f x) :
    homP f x = x ^ ((3 / 2 : ℝ)) * f x ^ ((1 / 2 : ℝ)) :=
  ite_eq_left_iff.mpr (fun h => absurd hf h)

@[simp] lemma homP_of_nonpos {f : ℝ → ℝ} {x : ℝ} (hf : f x ≤ 0) : homP f x = 0 :=
  ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hf))

@[simp] lemma homQ_apply (f : ℝ → ℝ) (x : ℝ) :
    homQ f x = -x ^ 4 * deriv f x := rfl

lemma homR_apply (f : ℝ → ℝ) (x : ℝ) :
    homR f x = if 0 < f x then -f x ^ (-(4 / 3 : ℝ)) * deriv f x else 0 := rfl

@[simp] lemma homR_apply_of_pos {f : ℝ → ℝ} {x : ℝ} (hf : 0 < f x) :
    homR f x = -f x ^ (-(4 / 3 : ℝ)) * deriv f x :=
  ite_eq_left_iff.mpr (fun h => absurd hf h)

@[simp] lemma homR_of_nonpos {f : ℝ → ℝ} {x : ℝ} (hf : f x ≤ 0) : homR f x = 0 :=
  ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hf))

lemma homR_inv_of_nonpos {f : ℝ → ℝ} {x : ℝ} (hf : f x ≤ 0) : (homR f x)⁻¹ = 0 := by
  simp [hf]

lemma homP_pos {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hf : 0 < f x) : 0 < homP f x := by
  rw [homP_apply_of_pos hf]
  exact mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hf _)

lemma homQ_pos {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hdf : deriv f x < 0) : 0 < homQ f x := by
  rw [homQ_apply]
  have hx4 : 0 < x ^ 4 := pow_pos hx 4
  nlinarith

lemma homR_pos {f : ℝ → ℝ} {x : ℝ} (hf : 0 < f x) (hdf : deriv f x < 0) : 0 < homR f x := by
  rw [homR_apply_of_pos hf]
  have hfr : 0 < f x ^ (-(4 / 3 : ℝ)) := Real.rpow_pos_of_pos hf _
  nlinarith

/-- Algebraic relation $Q(x)^3 = R(x)^3 P(x)^8$. -/
theorem homQ_pow_three {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hf : 0 < f x) :
    homQ f x ^ 3 = homR f x ^ 3 * homP f x ^ 8 := by
  rw [homP_apply_of_pos hf, homQ_apply, homR_apply_of_pos hf]
  have hx12 : (x ^ ((3 / 2 : ℝ))) ^ 8 = x ^ 12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have hf_cancel : (f x ^ (-(4 / 3 : ℝ))) ^ 3 * (f x ^ ((1 / 2 : ℝ))) ^ 8 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hf.le,
      ← Real.rpow_mul hf.le, ← Real.rpow_add hf]
    norm_num
  calc
    (-x ^ 4 * deriv f x) ^ 3 = -(x ^ 12 * deriv f x ^ 3) := by ring
    _ = -((f x ^ (-(4 / 3 : ℝ))) ^ 3 * (f x ^ ((1 / 2 : ℝ))) ^ 8) *
          (x ^ ((3 / 2 : ℝ))) ^ 8 * deriv f x ^ 3 := by
        rw [hf_cancel, hx12]; ring
    _ = (-f x ^ (-(4 / 3 : ℝ)) * deriv f x) ^ 3 *
          (x ^ ((3 / 2 : ℝ)) * f x ^ ((1 / 2 : ℝ))) ^ 8 := by ring

/-- Scale invariance of $P$ under $f \mapsto f_\lambda$. -/
theorem homP_tfScale {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (f : ℝ → ℝ)
    (hnonneg : 0 ≤ f (lam * x)) :
    homP (tfScale lam f) x = homP f (lam * x) := by
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · have hsc0 : tfScale lam f x = 0 := by rw [tfScale_apply, ← h0, mul_zero]
    rw [homP_of_nonpos hsc0.le, homP_of_nonpos h0.symm.le]
  · have hsc_pos : 0 < tfScale lam f x := mul_pos (pow_pos hlam 3) hpos
    rw [homP_apply_of_pos hsc_pos, homP_apply_of_pos hpos, tfScale_apply,
      Real.mul_rpow (pow_nonneg hlam.le 3) hpos.le,
      Real.mul_rpow hlam.le hx.le]
    have hlam_pow : (lam ^ 3) ^ ((1 / 2 : ℝ)) = lam ^ ((3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; norm_num
    rw [hlam_pow]
    ring

/-- Scale invariance of $Q$ under $f \mapsto f_\lambda$. -/
theorem homQ_tfScale (lam x : ℝ) (f : ℝ → ℝ)
    (hf : DifferentiableAt ℝ f (lam * x)) :
    homQ (tfScale lam f) x = homQ f (lam * x) := by
  rw [homQ_apply, homQ_apply]
  have hlin : HasDerivAt (fun z => lam * z) lam x := by
    simpa using (hasDerivAt_id x).const_mul lam
  have hsc : HasDerivAt (tfScale lam f)
      (lam ^ 3 * (deriv f (lam * x) * lam)) x :=
    (hf.hasDerivAt.comp x hlin).const_mul (lam ^ 3)
  rw [hsc.deriv]
  ring

/-- Scale invariance of $R$ under $f \mapsto f_\lambda$. -/
theorem homR_tfScale {lam x : ℝ} (hlam : 0 < lam) (f : ℝ → ℝ)
    (hpos : 0 < f (lam * x)) (hf : DifferentiableAt ℝ f (lam * x)) :
    homR (tfScale lam f) x = homR f (lam * x) := by
  have hsc_pos : 0 < tfScale lam f x := mul_pos (pow_pos hlam 3) hpos
  rw [homR_apply_of_pos hsc_pos, homR_apply_of_pos hpos, tfScale_apply]
  have hlin : HasDerivAt (fun z => lam * z) lam x := by
    simpa using (hasDerivAt_id x).const_mul lam
  have hsc : HasDerivAt (tfScale lam f)
      (lam ^ 3 * (deriv f (lam * x) * lam)) x :=
    (hf.hasDerivAt.comp x hlin).const_mul (lam ^ 3)
  rw [hsc.deriv, Real.mul_rpow (pow_nonneg hlam.le 3) hpos.le]
  have hlam_pow : (lam ^ 3) ^ (-(4 / 3 : ℝ)) = lam ^ (-(4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; norm_num
  have hlam4 : lam ^ (-(4 : ℝ)) * (lam ^ 3 * lam) = 1 := by
    calc
      lam ^ (-(4 : ℝ)) * (lam ^ 3 * lam)
        = lam ^ (-(4 : ℝ)) * lam ^ (4 : ℝ) := by
          have : lam ^ 3 * lam = lam ^ (4 : ℕ) := by ring
          rw [this, ← Real.rpow_natCast]
          norm_num
      _ = lam ^ (-(4 : ℝ) + (4 : ℝ)) := by rw [← Real.rpow_add hlam]
      _ = 1 := by norm_num
  rw [hlam_pow]
  calc
    -(lam ^ (-(4 : ℝ)) * f (lam * x) ^ (-(4 / 3 : ℝ))) *
        (lam ^ 3 * (deriv f (lam * x) * lam))
      = -(lam ^ (-(4 : ℝ)) * (lam ^ 3 * lam)) *
          (f (lam * x) ^ (-(4 / 3 : ℝ)) * deriv f (lam * x)) := by
        ring
    _ = -f (lam * x) ^ (-(4 / 3 : ℝ)) * deriv f (lam * x) := by rw [hlam4]; ring

/-- Logarithmic derivative of $P(x)$ (`\label{eq:M1a}`, first form). -/
theorem homP_log_deriv_Q {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0)) :
    HasDerivAt (homP f)
      (x⁻¹ * ((3 / 2 : ℝ) * homP f x - (1 / 2 : ℝ) * (homP f x)⁻¹ * homQ f x)) x := by
  have hd1 := hf.hasDerivAt_first hx
  have hpos_ev : ∀ᶠ y in nhds x, 0 < f y := hd1.continuousAt.eventually (lt_mem_nhds hpos)
  have hev : homP f =ᶠ[nhds x] fun y => y ^ ((3 / 2 : ℝ)) * f y ^ ((1 / 2 : ℝ)) := by
    filter_upwards [hpos_ev] with y hy
    exact homP_apply_of_pos hy
  have hpx : HasDerivAt (fun y : ℝ => y ^ ((3 / 2 : ℝ)))
      (((3 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) - 1))) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hpf : HasDerivAt (fun y : ℝ => f y ^ ((1 / 2 : ℝ)))
      (((1 / 2 : ℝ) * f x ^ ((1 / 2 : ℝ) - 1)) * deriv f x) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp x hd1
  refine ((hpx.mul hpf).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [homP_apply_of_pos hpos, homQ_apply]
  have hx1 : x⁻¹ * x ^ ((3 / 2 : ℝ)) = x ^ ((3 / 2 : ℝ) - 1) := by
    calc
      x⁻¹ * x ^ ((3 / 2 : ℝ)) = x ^ (-(1 : ℝ)) * x ^ ((3 / 2 : ℝ)) := by
        rw [Real.rpow_neg_one]
      _ = x ^ (-(1 : ℝ) + (3 / 2 : ℝ)) := by rw [← Real.rpow_add hx]
      _ = x ^ ((3 / 2 : ℝ) - 1) := by norm_num
  have hx2 : x⁻¹ * (x ^ ((3 / 2 : ℝ)))⁻¹ * x ^ 4 = x ^ ((3 / 2 : ℝ)) := by
    calc
      x⁻¹ * (x ^ ((3 / 2 : ℝ)))⁻¹ * x ^ 4
        = x ^ (-(1 : ℝ)) * x ^ (-(3 / 2 : ℝ)) * x ^ (4 : ℝ) := by
          rw [Real.rpow_neg_one, ← Real.rpow_neg hx.le, ← Real.rpow_natCast]
          norm_num
      _ = x ^ (-(1 : ℝ) + -(3 / 2 : ℝ) + (4 : ℝ)) := by
          rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      _ = x ^ ((3 / 2 : ℝ)) := by norm_num
  have hf2 : (f x ^ ((1 / 2 : ℝ)))⁻¹ = f x ^ ((1 / 2 : ℝ) - 1) := by
    rw [← Real.rpow_neg hpos.le]
    norm_num
  rw [mul_inv, ← hx1, ← hf2]
  have hxne : x ≠ 0 := hx.ne'
  calc
    (3 / 2 : ℝ) * (x⁻¹ * x ^ ((3 / 2 : ℝ))) * f x ^ ((1 / 2 : ℝ)) +
        x ^ ((3 / 2 : ℝ)) * ((1 / 2 : ℝ) * (f x ^ ((1 / 2 : ℝ)))⁻¹ * deriv f x)
      = (3 / 2 : ℝ) * (x⁻¹ * x ^ ((3 / 2 : ℝ))) * f x ^ ((1 / 2 : ℝ)) +
          (1 / 2 : ℝ) * (x⁻¹ * (x ^ ((3 / 2 : ℝ)))⁻¹ * x ^ 4) *
            (f x ^ ((1 / 2 : ℝ)))⁻¹ * deriv f x := by
        rw [hx2]
        field_simp [hxne]
    _ = x⁻¹ * ((3 / 2 : ℝ) * (x ^ ((3 / 2 : ℝ)) * f x ^ ((1 / 2 : ℝ))) -
          (1 / 2 : ℝ) * ((x ^ ((3 / 2 : ℝ)))⁻¹ * (f x ^ ((1 / 2 : ℝ)))⁻¹) *
            (-x ^ 4 * deriv f x)) := by
        ring

/-- Logarithmic derivative of $P(x)$ in terms of $P, R$ (`\label{eq:M1a}`, second form). -/
theorem homP_log_deriv_R {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0)) :
    HasDerivAt (homP f)
      (x⁻¹ * ((3 / 2 : ℝ) * homP f x -
        (1 / 2 : ℝ) * homP f x ^ ((5 / 3 : ℝ)) * homR f x)) x := by
  refine (homP_log_deriv_Q hx hpos hf).congr_deriv ?_
  congr 2
  rw [homP_apply_of_pos hpos, homQ_apply, homR_apply_of_pos hpos]
  rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hpos.le _),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hpos.le, mul_inv,
    ← Real.rpow_neg hx.le, ← Real.rpow_neg hpos.le]
  have hx_eq : x ^ (-(3 / 2 : ℝ)) * x ^ 4 = x ^ ((3 / 2 : ℝ) * (5 / 3 : ℝ)) := by
    calc
      x ^ (-(3 / 2 : ℝ)) * x ^ 4 = x ^ (-(3 / 2 : ℝ)) * x ^ (4 : ℝ) := by
        rw [← Real.rpow_natCast]; norm_num
      _ = x ^ (-(3 / 2 : ℝ) + (4 : ℝ)) := by rw [← Real.rpow_add hx]
      _ = x ^ ((3 / 2 : ℝ) * (5 / 3 : ℝ)) := by norm_num
  have hf_eq : f x ^ (-(1 / 2 : ℝ)) =
      f x ^ ((1 / 2 : ℝ) * (5 / 3 : ℝ)) * f x ^ (-(4 / 3 : ℝ)) := by
    rw [← Real.rpow_add hpos]
    norm_num
  calc
    (1 / 2 : ℝ) * (x ^ (-(3 / 2 : ℝ)) * f x ^ (-(1 / 2 : ℝ))) * (-x ^ 4 * deriv f x)
      = -(1 / 2 : ℝ) * (x ^ (-(3 / 2 : ℝ)) * x ^ 4) * f x ^ (-(1 / 2 : ℝ)) * deriv f x := by
        ring
    _ = (1 / 2 : ℝ) * (x ^ ((3 / 2 : ℝ) * (5 / 3 : ℝ)) * f x ^ ((1 / 2 : ℝ) * (5 / 3 : ℝ))) *
          (-f x ^ (-(4 / 3 : ℝ)) * deriv f x) := by
        rw [hx_eq, hf_eq]
        ring

/-- Logarithmic derivative of $Q(x)$ in terms of $P, Q$ (`\label{eq:M1b}`, first form). -/
theorem homQ_log_deriv_P {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0)) :
    HasDerivAt (homQ f) (x⁻¹ * (4 * homQ f x - homP f x ^ 3)) x := by
  have hd2 := hf.hasDerivAt_deriv_deriv hx
  have h2eq : deriv (deriv f) x = x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)) :=
    (hf.second_deriv_of_pos hx hpos).deriv
  have hpow : HasDerivAt (fun y : ℝ => -y ^ 4) (-4 * x ^ 3) x := by
    have h := (hasDerivAt_pow 4 x).neg
    refine h.congr_deriv ?_
    ring
  have hq := hpow.mul hd2
  refine hq.congr_deriv ?_
  rw [homQ_apply, homP_apply_of_pos hpos]
  rw [h2eq]
  have hx_eq : x⁻¹ * (x ^ ((3 / 2 : ℝ))) ^ 3 = x ^ 4 * x ^ (-(1 / 2 : ℝ)) := by
    calc
      x⁻¹ * (x ^ ((3 / 2 : ℝ))) ^ 3
        = x ^ (-(1 : ℝ)) * x ^ ((3 / 2 : ℝ) * (3 : ℝ)) := by
          rw [Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
          norm_num
      _ = x ^ (-(1 : ℝ) + (3 / 2 : ℝ) * (3 : ℝ)) := by rw [← Real.rpow_add hx]
      _ = x ^ ((4 : ℝ) + -(1 / 2 : ℝ)) := by norm_num
      _ = x ^ 4 * x ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_add hx, ← Real.rpow_natCast]; norm_num
  have hf_eq : (f x ^ ((1 / 2 : ℝ))) ^ 3 = f x ^ ((3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  have hxne : x ≠ 0 := hx.ne'
  calc
    -4 * x ^ 3 * deriv f x + -x ^ 4 * (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)))
      = x⁻¹ * (4 * (-x ^ 4 * deriv f x)) -
          (x⁻¹ * (x ^ ((3 / 2 : ℝ))) ^ 3) * (f x ^ ((1 / 2 : ℝ))) ^ 3 := by
        rw [hx_eq, hf_eq]
        field_simp [hxne]
        ring
    _ = x⁻¹ * (4 * (-x ^ 4 * deriv f x) - (x ^ ((3 / 2 : ℝ)) * f x ^ ((1 / 2 : ℝ))) ^ 3) := by
        ring

/-- Logarithmic derivative of $R(x)$ in terms of $P, R$ (`\label{eq:M1c}`, first form). -/
theorem homR_log_deriv_P {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hf : IsTFOn f (Set.Ioi 0)) :
    HasDerivAt (homR f)
      (x⁻¹ * ((4 / 3 : ℝ) * homR f x ^ 2 * homP f x ^ ((2 / 3 : ℝ)) -
        homP f x ^ ((1 / 3 : ℝ)))) x := by
  have hd1 := hf.hasDerivAt_first hx
  have hpos_ev : ∀ᶠ y in nhds x, 0 < f y := hd1.continuousAt.eventually (lt_mem_nhds hpos)
  have hev : homR f =ᶠ[nhds x] fun y => -f y ^ (-(4 / 3 : ℝ)) * deriv f y := by
    filter_upwards [hpos_ev] with y hy
    exact homR_apply_of_pos hy
  have hd2 := hf.hasDerivAt_deriv_deriv hx
  have h2eq : deriv (deriv f) x = x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)) :=
    (hf.second_deriv_of_pos hx hpos).deriv
  have hfr0 : HasDerivAt (fun y : ℝ => f y ^ (-(4 / 3 : ℝ)))
      ((-(4 / 3 : ℝ) * f x ^ (-(4 / 3 : ℝ) - 1)) * deriv f x) x :=
    (Real.hasDerivAt_rpow_const (p := -(4 / 3 : ℝ)) (Or.inl hpos.ne')).comp x hd1
  have hfr : HasDerivAt (fun y : ℝ => -f y ^ (-(4 / 3 : ℝ)))
      (-((-(4 / 3 : ℝ)) * f x ^ (-(4 / 3 : ℝ) - 1)) * deriv f x) x := by
    refine hfr0.neg.congr_deriv ?_
    ring
  refine ((hfr.mul hd2).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [homR_apply_of_pos hpos, homP_apply_of_pos hpos]
  rw [h2eq, Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hpos.le _),
    Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hpos.le _),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hpos.le,
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hpos.le]
  have hx1 : x⁻¹ * x ^ ((3 / 2 : ℝ) * (2 / 3 : ℝ)) = 1 := by
    calc
      x⁻¹ * x ^ ((3 / 2 : ℝ) * (2 / 3 : ℝ)) = x⁻¹ * x ^ (1 : ℝ) := by norm_num
      _ = 1 := by simp [hx.ne']
  have hx2 : x⁻¹ * x ^ ((3 / 2 : ℝ) * (1 / 3 : ℝ)) = x ^ (-(1 / 2 : ℝ)) := by
    calc
      x⁻¹ * x ^ ((3 / 2 : ℝ) * (1 / 3 : ℝ))
        = x ^ (-(1 : ℝ)) * x ^ ((1 / 2 : ℝ)) := by rw [Real.rpow_neg_one]; norm_num
      _ = x ^ (-(1 : ℝ) + (1 / 2 : ℝ)) := by rw [← Real.rpow_add hx]
      _ = x ^ (-(1 / 2 : ℝ)) := by norm_num
  have hf1 : f x ^ (-(4 / 3 : ℝ) - 1) =
      (f x ^ (-(4 / 3 : ℝ))) ^ 2 * f x ^ ((1 / 2 : ℝ) * (2 / 3 : ℝ)) := by
    calc
      f x ^ (-(4 / 3 : ℝ) - 1) = f x ^ (-(7 / 3 : ℝ)) := by norm_num
      _ = f x ^ (-(4 / 3 : ℝ) + (-(4 / 3 : ℝ) + (1 / 2 : ℝ) * (2 / 3 : ℝ))) := by norm_num
      _ = f x ^ (-(4 / 3 : ℝ)) * (f x ^ (-(4 / 3 : ℝ)) * f x ^ ((1 / 2 : ℝ) * (2 / 3 : ℝ))) := by
        rw [Real.rpow_add hpos, Real.rpow_add hpos]
      _ = (f x ^ (-(4 / 3 : ℝ))) ^ 2 * f x ^ ((1 / 2 : ℝ) * (2 / 3 : ℝ)) := by ring
  have hf2 : f x ^ (-(4 / 3 : ℝ)) * f x ^ ((3 / 2 : ℝ)) = f x ^ ((1 / 2 : ℝ) * (1 / 3 : ℝ)) := by
    rw [← Real.rpow_add hpos]
    norm_num
  rw [hf1]
  have hterm_b : -f x ^ (-(4 / 3 : ℝ)) * (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ))) =
      -x⁻¹ * (x ^ ((3 / 2 : ℝ) * (1 / 3 : ℝ)) * f x ^ ((1 / 2 : ℝ) * (1 / 3 : ℝ))) := by
    calc
      -f x ^ (-(4 / 3 : ℝ)) * (x ^ (-(1 / 2 : ℝ)) * f x ^ ((3 / 2 : ℝ)))
        = -x ^ (-(1 / 2 : ℝ)) * (f x ^ (-(4 / 3 : ℝ)) * f x ^ ((3 / 2 : ℝ))) := by ring
      _ = -(x⁻¹ * x ^ ((3 / 2 : ℝ) * (1 / 3 : ℝ))) * f x ^ ((1 / 2 : ℝ) * (1 / 3 : ℝ)) := by
        rw [← hx2, hf2]
      _ = -x⁻¹ * (x ^ ((3 / 2 : ℝ) * (1 / 3 : ℝ)) * f x ^ ((1 / 2 : ℝ) * (1 / 3 : ℝ))) := by ring
  have hterm_a : -(-(4 / 3 : ℝ) *
      ((f x ^ (-(4 / 3 : ℝ))) ^ 2 * f x ^ ((1 / 2 : ℝ) * (2 / 3 : ℝ)))) * deriv f x * deriv f x =
      x⁻¹ * ((4 / 3 : ℝ) * (-f x ^ (-(4 / 3 : ℝ)) * deriv f x) ^ 2 *
        (x ^ ((3 / 2 : ℝ) * (2 / 3 : ℝ)) * f x ^ ((1 / 2 : ℝ) * (2 / 3 : ℝ)))) := by
    calc
      -(-(4 / 3 : ℝ) *
          ((f x ^ (-(4 / 3 : ℝ))) ^ 2 * f x ^ ((1 / 2 : ℝ) * (2 / 3 : ℝ)))) *
          deriv f x * deriv f x
        = 1 * ((4 / 3 : ℝ) * (-f x ^ (-(4 / 3 : ℝ)) * deriv f x) ^ 2 *
            f x ^ ((1 / 2 : ℝ) * (2 / 3 : ℝ))) := by ring
      _ = (x⁻¹ * x ^ ((3 / 2 : ℝ) * (2 / 3 : ℝ))) *
            ((4 / 3 : ℝ) * (-f x ^ (-(4 / 3 : ℝ)) * deriv f x) ^ 2 *
              f x ^ ((1 / 2 : ℝ) * (2 / 3 : ℝ))) := by rw [hx1]
      _ = x⁻¹ * ((4 / 3 : ℝ) * (-f x ^ (-(4 / 3 : ℝ)) * deriv f x) ^ 2 *
            (x ^ ((3 / 2 : ℝ) * (2 / 3 : ℝ)) * f x ^ ((1 / 2 : ℝ) * (2 / 3 : ℝ)))) := by ring
  rw [hterm_a, hterm_b]
  ring

private lemma homP_eq_of_Q_R {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hdf : deriv f x < 0) :
    homP f x = homQ f x ^ ((3 / 8 : ℝ)) * homR f x ^ (-(3 / 8 : ℝ)) := by
  have hP := homP_pos hx hpos
  have hQ := homQ_pos hx hdf
  have hR := homR_pos hpos hdf
  have hcube := homQ_pow_three hx hpos
  have hpow8 : (homP f x ^ 8) ^ ((1 / 8 : ℝ)) = homP f x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le]
    norm_num
  have hrhs : homP f x ^ 8 = homQ f x ^ 3 * (homR f x ^ 3)⁻¹ := by
    have hR3 : homR f x ^ 3 ≠ 0 := pow_ne_zero 3 hR.ne'
    field_simp [hR3]
    linarith [hcube]
  calc
    homP f x = (homP f x ^ 8) ^ ((1 / 8 : ℝ)) := hpow8.symm
    _ = (homQ f x ^ 3 * (homR f x ^ 3)⁻¹) ^ ((1 / 8 : ℝ)) := by rw [hrhs]
    _ = (homQ f x ^ 3) ^ ((1 / 8 : ℝ)) * ((homR f x ^ 3)⁻¹) ^ ((1 / 8 : ℝ)) := by
        rw [Real.mul_rpow (pow_nonneg hQ.le 3) (inv_nonneg.mpr (pow_nonneg hR.le 3))]
    _ = homQ f x ^ ((3 / 8 : ℝ)) * homR f x ^ (-(3 / 8 : ℝ)) := by
        rw [Real.inv_rpow (pow_nonneg hR.le 3), ← Real.rpow_neg (pow_nonneg hR.le 3),
          ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hQ.le, ← Real.rpow_mul hR.le]
        norm_num

/-- Logarithmic derivative of $Q(x)$ in terms of $Q, R$ (`\label{eq:M1b}`, second form). -/
theorem homQ_log_deriv_R {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hdf : deriv f x < 0) (hf : IsTFOn f (Set.Ioi 0)) :
    HasDerivAt (homQ f)
      (x⁻¹ * (4 * homQ f x - homQ f x ^ ((9 / 8 : ℝ)) * homR f x ^ (-(9 / 8 : ℝ)))) x := by
  refine (homQ_log_deriv_P hx hpos hf).congr_deriv ?_
  congr 2
  have hP := homP_eq_of_Q_R hx hpos hdf
  have hQ := homQ_pos hx hdf
  have hR := homR_pos hpos hdf
  rw [hP, ← Real.rpow_natCast,
    Real.mul_rpow (Real.rpow_nonneg hQ.le _) (Real.rpow_nonneg hR.le _),
    ← Real.rpow_mul hQ.le, ← Real.rpow_mul hR.le]
  norm_num

/-- Logarithmic derivative of $R(x)$ in terms of $Q, R$ (`\label{eq:M1c}`, second form). -/
theorem homR_log_deriv_Q {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hpos : 0 < f x) (hdf : deriv f x < 0) (hf : IsTFOn f (Set.Ioi 0)) :
    HasDerivAt (homR f)
      (x⁻¹ * ((4 / 3 : ℝ) * homR f x ^ ((7 / 4 : ℝ)) * homQ f x ^ ((1 / 4 : ℝ)) -
        homR f x ^ (-(1 / 8 : ℝ)) * homQ f x ^ ((1 / 8 : ℝ)))) x := by
  refine (homR_log_deriv_P hx hpos hf).congr_deriv ?_
  congr 1
  have hP := homP_eq_of_Q_R hx hpos hdf
  have hQ := homQ_pos hx hdf
  have hR := homR_pos hpos hdf
  rw [hP,
    Real.mul_rpow (Real.rpow_nonneg hQ.le _) (Real.rpow_nonneg hR.le _),
    Real.mul_rpow (Real.rpow_nonneg hQ.le _) (Real.rpow_nonneg hR.le _),
    ← Real.rpow_mul hQ.le, ← Real.rpow_mul hR.le,
    ← Real.rpow_mul hQ.le, ← Real.rpow_mul hR.le]
  have hR_comb : homR f x ^ 2 * homR f x ^ ((3 / 8 : ℝ) * -(2 / 3 : ℝ)) =
      homR f x ^ ((7 / 4 : ℝ)) := by
    calc
      homR f x ^ 2 * homR f x ^ ((3 / 8 : ℝ) * -(2 / 3 : ℝ))
        = homR f x ^ (2 : ℝ) * homR f x ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast]; norm_num
      _ = homR f x ^ ((2 : ℝ) + -(1 / 4 : ℝ)) := by rw [← Real.rpow_add hR]
      _ = homR f x ^ ((7 / 4 : ℝ)) := by norm_num
  have hR1 : -(3 / 8 : ℝ) * (2 / 3 : ℝ) = (3 / 8 : ℝ) * -(2 / 3 : ℝ) := by norm_num
  have hQ1 : (3 / 8 : ℝ) * (2 / 3 : ℝ) = (1 / 4 : ℝ) := by norm_num
  have hQ2 : (3 / 8 : ℝ) * (1 / 3 : ℝ) = (1 / 8 : ℝ) := by norm_num
  have hR2 : -(3 / 8 : ℝ) * (1 / 3 : ℝ) = -(1 / 8 : ℝ) := by norm_num
  rw [hR1, hQ1, hQ2, hR2]
  calc
    (4 / 3 : ℝ) * homR f x ^ 2 * (homQ f x ^ ((1 / 4 : ℝ)) *
        homR f x ^ ((3 / 8 : ℝ) * -(2 / 3 : ℝ))) -
        homQ f x ^ ((1 / 8 : ℝ)) * homR f x ^ (-(1 / 8 : ℝ))
      = (4 / 3 : ℝ) * (homR f x ^ 2 * homR f x ^ ((3 / 8 : ℝ) * -(2 / 3 : ℝ))) *
          homQ f x ^ ((1 / 4 : ℝ)) -
          homR f x ^ (-(1 / 8 : ℝ)) * homQ f x ^ ((1 / 8 : ℝ)) := by ring
    _ = (4 / 3 : ℝ) * homR f x ^ ((7 / 4 : ℝ)) * homQ f x ^ ((1 / 4 : ℝ)) -
          homR f x ^ (-(1 / 8 : ℝ)) * homQ f x ^ ((1 / 8 : ℝ)) := by rw [hR_comb]

/-- Endpoint values of $P, Q, R$ on Sommerfeld's exact asymptotic solution $144 x^{-3}$
(`x → ∞` row of Case (i) and `x → 0` row of Case (ii) in `\label{eq:M2}`). -/
theorem homPQR_tfSingular {x : ℝ} (hx : 0 < x) :
    homP tfSingular x = 12 ∧
    homQ tfSingular x = 432 ∧
    homR tfSingular x = ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) := by
  have hd := (tfSingular_hasDerivAt hx).deriv
  have hsing_pos : 0 < tfSingular x := tfSingular_pos hx
  refine ⟨?_, ?_, ?_⟩
  · rw [homP_apply_of_pos hsing_pos, tfSingular_apply]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 144) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le]
    have h144 : (144 : ℝ) ^ ((1 / 2 : ℝ)) = 12 := by
      have h12 : (144 : ℝ) = (12 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
    have hx_cancel : x ^ ((3 / 2 : ℝ)) * x ^ (-(3 : ℝ) * (1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx]; norm_num
    calc
      x ^ ((3 / 2 : ℝ)) * ((144 : ℝ) ^ ((1 / 2 : ℝ)) * x ^ (-(3 : ℝ) * (1 / 2 : ℝ)))
        = (144 : ℝ) ^ ((1 / 2 : ℝ)) * (x ^ ((3 / 2 : ℝ)) * x ^ (-(3 : ℝ) * (1 / 2 : ℝ))) := by
          ring
      _ = 12 := by rw [h144, hx_cancel]; ring
  · rw [homQ_apply, hd]
    have hx_cancel : x ^ 4 * x ^ (-(4 : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]; norm_num
    calc
      -x ^ 4 * (-432 * x ^ (-(4 : ℝ))) = 432 * (x ^ 4 * x ^ (-(4 : ℝ))) := by ring
      _ = 432 := by rw [hx_cancel]; ring
  · rw [homR_apply_of_pos hsing_pos, hd, tfSingular_apply,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 144) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le]
    have hx_cancel : x ^ (-(3 : ℝ) * -(4 / 3 : ℝ)) * x ^ (-(4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx]; norm_num
    have hconst : (144 : ℝ) ^ (-(4 / 3 : ℝ)) * 432 = ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) := by
      have hc3 : ((144 : ℝ) ^ (-(4 / 3 : ℝ)) * 432) ^ (3 : ℝ) = (3 / 16 : ℝ) := by
        rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (by norm_num),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 144)]
        norm_num
      have hpos : 0 ≤ (144 : ℝ) ^ (-(4 / 3 : ℝ)) * 432 := by positivity
      calc
        (144 : ℝ) ^ (-(4 / 3 : ℝ)) * 432
          = (((144 : ℝ) ^ (-(4 / 3 : ℝ)) * 432) ^ (3 : ℝ)) ^ ((1 / 3 : ℝ)) := by
            rw [← Real.rpow_mul hpos]; norm_num
        _ = ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) := by rw [hc3]
    calc
      -((144 : ℝ) ^ (-(4 / 3 : ℝ)) * x ^ (-(3 : ℝ) * -(4 / 3 : ℝ))) * (-432 * x ^ (-(4 : ℝ)))
        = ((144 : ℝ) ^ (-(4 / 3 : ℝ)) * 432) *
            (x ^ (-(3 : ℝ) * -(4 / 3 : ℝ)) * x ^ (-(4 : ℝ))) := by ring
      _ = ((3 / 16 : ℝ)) ^ ((1 / 3 : ℝ)) := by rw [hconst, hx_cancel]; ring

/-- Case (i) origin limits $P(x) \to 0$, $Q(x) \to 0$, $R(x) \to B$ as $x \to 0^+$. -/
theorem homPQR_tendsto_zero_neutral {F : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta) :
    Tendsto (homP F) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (homQ F) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (homR F) (nhdsWithin 0 (Set.Ioi 0)) (nhds B) := by
  rcases hF with ⟨_, hcont, hFpos, _, hF0, hdF0, _⟩
  have hcont0 : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hc : Tendsto F (nhdsWithin 0 (Set.Ici 0)) (nhds (F 0)) :=
      (hcont 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).tendsto
    rw [hF0] at hc
    exact hc.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  refine ⟨?_, ?_, ?_⟩
  · have hx0 : Tendsto (fun x : ℝ => x ^ ((3 / 2 : ℝ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ => x ^ ((3 / 2 : ℝ))) 0 :=
        Real.continuousAt_rpow_const 0 (3 / 2) (Or.inr (by norm_num))
      have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hc.tendsto
      rwa [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] at ht
    have hf0 : Tendsto (fun x : ℝ => F x ^ ((1 / 2 : ℝ))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : ContinuousAt (fun y : ℝ => y ^ ((1 / 2 : ℝ))) 1 :=
        Real.continuousAt_rpow_const 1 (1 / 2) (Or.inl one_ne_zero)
      have ht : Tendsto ((fun y : ℝ => y ^ ((1 / 2 : ℝ))) ∘ F)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 : ℝ) ^ ((1 / 2 : ℝ)))) := hc.tendsto.comp hcont0
      rwa [Real.one_rpow] at ht
    have hm := hx0.mul hf0
    rw [zero_mul] at hm
    refine hm.congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    exact Filter.Eventually.of_forall fun x hx => (homP_apply_of_pos (hFpos x hx.le)).symm
  · have hx0 : Tendsto (fun x : ℝ => -x ^ 4) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun x : ℝ => -x ^ 4) := (continuous_pow 4).neg
      have ht := tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ)) (hc.continuousAt (x := 0)).tendsto
      have h0 : -(0 : ℝ) ^ 4 = 0 := by norm_num
      rwa [h0] at ht
    have hm := hx0.mul hdF0
    rw [zero_mul] at hm
    exact hm
  · have hf0 : Tendsto (fun x : ℝ => -F x ^ (-(4 / 3 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
      have hc : ContinuousAt (fun y : ℝ => -y ^ (-(4 / 3 : ℝ))) 1 :=
        (Real.continuousAt_rpow_const 1 (-(4 / 3)) (Or.inl one_ne_zero)).neg
      have ht : Tendsto ((fun y : ℝ => -y ^ (-(4 / 3 : ℝ))) ∘ F)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 : ℝ) ^ (-(4 / 3 : ℝ)))) := hc.tendsto.comp hcont0
      rwa [Real.one_rpow] at ht
    have hm := hf0.mul hdF0
    have hneg : (-1 : ℝ) * (-B) = B := by ring
    rw [hneg] at hm
    refine hm.congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    exact Filter.Eventually.of_forall fun x hx => (homR_apply_of_pos (hFpos x hx.le)).symm

/-- Case (ii) endpoint limits $P(x) \to 0$ and $Q(x) \to \Lambda^2$ as $x \to 1^-$. -/
theorem homPQ_tendsto_one_ionized {Phi : ℝ → ℝ} {Lam alpha : ℝ}
    (hPhi : IsIonizedTFSolution Phi Lam alpha) :
    Tendsto (homP Phi) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) ∧
    Tendsto (homQ Phi) (nhdsWithin 1 (Set.Iio 1)) (nhds (Lam ^ 2)) := by
  rcases hPhi with ⟨_, hcont, hpos, _, hPhi1, hdPhi1, _⟩
  have hnhds : nhdsWithin (1 : ℝ) (Set.Ioo 0 1) = nhdsWithin 1 (Set.Iio 1) := by
    apply le_antisymm
    · exact nhdsWithin_mono 1 (fun x hx => hx.2)
    · rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
      filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hxpos hlt
      exact ⟨hxpos, hlt⟩
  have hcont1 : Tendsto Phi (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hc : Tendsto Phi (nhdsWithin 1 (Set.Ioc 0 1)) (nhds (Phi 1)) :=
      (hcont 1 ⟨zero_lt_one, le_rfl⟩).tendsto
    rw [hPhi1] at hc
    rw [← hnhds]
    exact hc.mono_left (nhdsWithin_mono 1 Set.Ioo_subset_Ioc_self)
  have hev_pos : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1), 0 < Phi x := by
    rw [← hnhds, eventually_nhdsWithin_iff]
    exact Filter.Eventually.of_forall fun x hx => hpos x hx
  refine ⟨?_, ?_⟩
  · have hx1 : Tendsto (fun x : ℝ => x ^ ((3 / 2 : ℝ))) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
      have hc : ContinuousAt (fun x : ℝ => x ^ ((3 / 2 : ℝ))) 1 :=
        Real.continuousAt_rpow_const 1 (3 / 2) (Or.inl one_ne_zero)
      have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1 : ℝ)) hc.tendsto
      rwa [Real.one_rpow] at ht
    have hf1 : Tendsto (fun x : ℝ => Phi x ^ ((1 / 2 : ℝ)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hc : ContinuousAt (fun y : ℝ => y ^ ((1 / 2 : ℝ))) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))
      have ht : Tendsto ((fun y : ℝ => y ^ ((1 / 2 : ℝ))) ∘ Phi)
          (nhdsWithin 1 (Set.Iio 1)) (nhds ((0 : ℝ) ^ ((1 / 2 : ℝ)))) := hc.tendsto.comp hcont1
      rwa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at ht
    have hm := hx1.mul hf1
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [hev_pos] with x hx
    exact (homP_apply_of_pos hx).symm
  · have hx1 : Tendsto (fun x : ℝ => -x ^ 4) (nhdsWithin 1 (Set.Iio 1)) (nhds (-1)) := by
      have hc : Continuous (fun x : ℝ => -x ^ 4) := (continuous_pow 4).neg
      have ht := tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Iio (1 : ℝ)) (hc.continuousAt (x := 1)).tendsto
      have h1 : -(1 : ℝ) ^ 4 = -1 := by norm_num
      rwa [h1] at ht
    have hm := hx1.mul hdPhi1
    have hneg : (-1 : ℝ) * (-(Lam ^ 2)) = Lam ^ 2 := by ring
    rwa [hneg] at hm

/-- In Case (ii) with $\Lambda \neq 0$, $R(x) = -\Phi(x)^{-4/3} \Phi'(x) \to +\infty$ as
$x \to 1^-$. -/
theorem homR_tendsto_atTop_ionized {Phi : ℝ → ℝ} {Lam alpha : ℝ}
    (hPhi : IsIonizedTFSolution Phi Lam alpha) (hLam : Lam ≠ 0) :
    Tendsto (homR Phi) (nhdsWithin 1 (Set.Iio 1)) atTop := by
  rcases hPhi with ⟨_, hcont, hpos, _, hPhi1, hdPhi1, _⟩
  have hnhds : nhdsWithin (1 : ℝ) (Set.Ioo 0 1) = nhdsWithin 1 (Set.Iio 1) := by
    apply le_antisymm
    · exact nhdsWithin_mono 1 (fun x hx => hx.2)
    · rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
      filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hxpos hlt
      exact ⟨hxpos, hlt⟩
  have hcont1 : Tendsto Phi (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hc : Tendsto Phi (nhdsWithin 1 (Set.Ioc 0 1)) (nhds (Phi 1)) :=
      (hcont 1 ⟨zero_lt_one, le_rfl⟩).tendsto
    rw [hPhi1] at hc
    rw [← hnhds]
    exact hc.mono_left (nhdsWithin_mono 1 Set.Ioo_subset_Ioc_self)
  have hev_pos : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1), 0 < Phi x := by
    rw [← hnhds, eventually_nhdsWithin_iff]
    exact Filter.Eventually.of_forall (fun x hx => hpos x hx)
  have hpow_gt : Tendsto (fun x => Phi x ^ ((4 / 3 : ℝ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun y : ℝ => y ^ ((4 / 3 : ℝ))) 0 :=
        Real.continuousAt_rpow_const 0 (4 / 3) (Or.inr (by norm_num))
      have ht : Tendsto ((fun y : ℝ => y ^ ((4 / 3 : ℝ))) ∘ Phi)
          (nhdsWithin 1 (Set.Iio 1)) (nhds ((0 : ℝ) ^ ((4 / 3 : ℝ)))) := hc.tendsto.comp hcont1
      rwa [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)] at ht
    · filter_upwards [hev_pos] with x hx
      exact Real.rpow_pos_of_pos hx _
  have hinv_atTop : Tendsto (fun x => (Phi x ^ ((4 / 3 : ℝ)))⁻¹)
      (nhdsWithin 1 (Set.Iio 1)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hpow_gt
  have hneg_deriv : Tendsto (fun x => -deriv Phi x)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (Lam ^ 2)) := by
    simpa using hdPhi1.neg
  have hmul : Tendsto (fun x => (-deriv Phi x) * (Phi x ^ ((4 / 3 : ℝ)))⁻¹)
      (nhdsWithin 1 (Set.Iio 1)) atTop :=
    hneg_deriv.pos_mul_atTop (sq_pos_of_ne_zero hLam) hinv_atTop
  refine hmul.congr' ?_
  filter_upwards [hev_pos] with x hx
  rw [homR_apply_of_pos hx, ← Real.rpow_neg hx.le]
  ring

/-- Endpoint limits of $P$ and $Q$ at the ionic radius $x_{\mathrm{ch}}$ (Lean parameter `x0`)
for a positive-ion Thomas--Fermi solution (Section 10). -/
theorem homPQ_tendsto_x0_positiveIon {f : ℝ → ℝ} {x0 q : ℝ}
    (hf : IsPositiveIonTFSolution f x0 q) :
    Tendsto (homP f) (nhdsWithin x0 (Set.Iio x0)) (nhds 0) ∧
    Tendsto (homQ f) (nhdsWithin x0 (Set.Iio x0)) (nhds (x0 ^ 3 * q)) := by
  rcases hf with ⟨hx0, _, _, _, hcont, hpos, _, _, hfx0, hdf⟩
  have hnhds : nhdsWithin x0 (Set.Ioo 0 x0) = nhdsWithin x0 (Set.Iio x0) := by
    apply le_antisymm
    · exact nhdsWithin_mono x0 (fun x hx => hx.2)
    · rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
      filter_upwards [eventually_gt_nhds hx0] with x hxpos hlt
      exact ⟨hxpos, hlt⟩
  have hcont_x0 : Tendsto f (nhdsWithin x0 (Set.Iio x0)) (nhds 0) := by
    have hc : Tendsto f (nhdsWithin x0 (Set.Icc 0 x0)) (nhds (f x0)) :=
      (hcont x0 ⟨hx0.le, le_rfl⟩).tendsto
    rw [hfx0] at hc
    rw [← hnhds]
    exact hc.mono_left (nhdsWithin_mono x0 Set.Ioo_subset_Icc_self)
  have hev_pos : ∀ᶠ x in nhdsWithin x0 (Set.Iio x0), 0 < f x := by
    rw [← hnhds, eventually_nhdsWithin_iff]
    exact Filter.Eventually.of_forall fun x hx => hpos x ⟨hx.1.le, hx.2⟩
  refine ⟨?_, ?_⟩
  · have hx_lim : Tendsto (fun x : ℝ => x ^ ((3 / 2 : ℝ)))
        (nhdsWithin x0 (Set.Iio x0)) (nhds (x0 ^ ((3 / 2 : ℝ)))) := by
      have hc : ContinuousAt (fun x : ℝ => x ^ ((3 / 2 : ℝ))) x0 :=
        Real.continuousAt_rpow_const x0 (3 / 2) (Or.inl hx0.ne')
      exact tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    have hf_lim : Tendsto (fun x : ℝ => f x ^ ((1 / 2 : ℝ)))
        (nhdsWithin x0 (Set.Iio x0)) (nhds 0) := by
      have hc : ContinuousAt (fun y : ℝ => y ^ ((1 / 2 : ℝ))) 0 :=
        Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))
      have ht : Tendsto ((fun y : ℝ => y ^ ((1 / 2 : ℝ))) ∘ f)
          (nhdsWithin x0 (Set.Iio x0)) (nhds ((0 : ℝ) ^ ((1 / 2 : ℝ)))) :=
        hc.tendsto.comp hcont_x0
      rwa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at ht
    have hm := hx_lim.mul hf_lim
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [hev_pos] with x hx
    exact (homP_apply_of_pos hx).symm
  · have hx4_lim : Tendsto (fun x : ℝ => x ^ 4 / x0)
        (nhdsWithin x0 (Set.Iio x0)) (nhds (x0 ^ 3)) := by
      have hc : Continuous (fun x : ℝ => x ^ 4 / x0) := (continuous_pow 4).div_const x0
      have ht := tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Iio x0) (hc.continuousAt (x := x0)).tendsto
      have hval : x0 ^ 4 / x0 = x0 ^ 3 := by
        have hx0ne : x0 ≠ 0 := hx0.ne'
        field_simp [hx0ne]
      rwa [hval] at ht
    have hm := hx4_lim.mul hdf
    refine hm.congr' (Filter.Eventually.of_forall fun x => ?_)
    have hx0ne : x0 ≠ 0 := hx0.ne'
    rw [homQ_apply]
    field_simp [hx0ne]

/-- Scaling a positive-ion Thomas--Fermi solution $f$ on $[0, x_{\mathrm{ch}}]$ (Lean parameter
`x0`) by $\lambda = x_{\mathrm{ch}}$ transforms it into a solution of the Thomas--Fermi equation
on $(0, 1)$ with value $x_{\mathrm{ch}}^3$ at $0$, value $0$ at $1$, and boundary slope
$-x_{\mathrm{ch}}^3 q$ (Section 10, footnote 9). -/
theorem tfScale_positiveIon_boundary {f : ℝ → ℝ} {x0 q : ℝ}
    (hf : IsPositiveIonTFSolution f x0 q) :
    IsTFOn (tfScale x0 f) (Set.Ioo 0 1) ∧
    ContinuousOn (tfScale x0 f) (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Ioo 0 1, 0 < tfScale x0 f x ∧ deriv (tfScale x0 f) x < 0) ∧
    tfScale x0 f 0 = x0 ^ 3 ∧
    tfScale x0 f 1 = 0 ∧
    Tendsto (deriv (tfScale x0 f)) (nhdsWithin 1 (Set.Iio 1)) (nhds (-(x0 ^ 3 * q))) := by
  rcases hf with ⟨hx0, _, _, hfTF, hcont, hpos, hneg_deriv, hf0, hfx0, hdf⟩
  have hderiv_at : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (tfScale x0 f) (x0 ^ 4 * deriv f (x0 * x)) x := by
    intro x hx
    have hxy : x0 * x ∈ Set.Ioo 0 x0 :=
      ⟨mul_pos hx0 hx.1, (mul_lt_iff_lt_one_right hx0).mpr hx.2⟩
    have hlin : HasDerivAt (fun z => x0 * z) x0 x := by
      simpa using (hasDerivAt_id x).const_mul x0
    have hc := ((hfTF.hasDerivAt_first hxy).comp x hlin).const_mul (x0 ^ 3)
    refine hc.congr_deriv ?_
    ring
  have hderiv_ev : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (tfScale x0 f) =ᶠ[nhds x] fun y => x0 ^ 4 * deriv f (x0 * y) := by
    intro x hx
    filter_upwards [(isOpen_Ioo.mem_nhds hx)] with y hy
    exact (hderiv_at y hy).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hxpos : 0 < x := hx.1
    have hxy : x0 * x ∈ Set.Ioo 0 x0 :=
      ⟨mul_pos hx0 hx.1, (mul_lt_iff_lt_one_right hx0).mpr hx.2⟩
    have hfy_pos : 0 < f (x0 * x) := hpos (x0 * x) ⟨hxy.1.le, hxy.2⟩
    have hd1 := hderiv_at x hx
    refine ⟨hd1.congr_deriv hd1.deriv.symm, ?_⟩
    have hlin : HasDerivAt (fun z => x0 * z) x0 x := by
      simpa using (hasDerivAt_id x).const_mul x0
    have h2 := ((hfTF.second_deriv_of_pos hxy hfy_pos).comp x hlin).const_mul (x0 ^ 4)
    refine (h2.congr_of_eventuallyEq (hderiv_ev x hx)).congr_deriv ?_
    have hsc_pos : 0 < tfScale x0 f x := mul_pos (pow_pos hx0 3) hfy_pos
    rw [tfRhs_of_nonneg hsc_pos.le, tfScale_apply,
      Real.mul_rpow hx0.le hxpos.le,
      Real.mul_rpow (pow_nonneg hx0.le 3) hfy_pos.le,
      ← Real.rpow_natCast x0 3, ← Real.rpow_mul hx0.le]
    have hx0_pow : x0 ^ 4 * (x0 ^ (-(1 / 2 : ℝ)) * x0) = x0 ^ ((3 : ℝ) * (3 / 2 : ℝ)) := by
      have hl : x0 ^ 4 * (x0 ^ (-(1 / 2 : ℝ)) * x0) =
          x0 ^ ((4 : ℝ) + -(1 / 2 : ℝ) + 1) := by
        rw [← Real.rpow_natCast x0 4, Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
        ring
      rw [hl]
      norm_num
    push_cast
    rw [← hx0_pow]
    ring
  · have hlin_cont : ContinuousOn (fun x => x0 * x) (Set.Icc 0 1) :=
      (continuous_const_mul x0).continuousOn
    have hmap : Set.MapsTo (fun x => x0 * x) (Set.Icc 0 1) (Set.Icc 0 x0) := by
      intro x hx
      exact ⟨mul_nonneg hx0.le hx.1, by nlinarith [hx0, hx.2]⟩
    exact (hcont.comp hlin_cont hmap).const_mul (x0 ^ 3)
  · intro x hx
    have hxy : x0 * x ∈ Set.Ioo 0 x0 :=
      ⟨mul_pos hx0 hx.1, (mul_lt_iff_lt_one_right hx0).mpr hx.2⟩
    refine ⟨mul_pos (pow_pos hx0 3) (hpos (x0 * x) ⟨hxy.1.le, hxy.2⟩), ?_⟩
    rw [(hderiv_at x hx).deriv]
    exact mul_neg_of_pos_of_neg (pow_pos hx0 4) (hneg_deriv (x0 * x) hxy)
  · simp [tfScale_apply, hf0]
  · simp [tfScale_apply, hfx0]
  · have hmap : Tendsto (fun x => x0 * x) (nhdsWithin 1 (Set.Iio 1))
        (nhdsWithin x0 (Set.Iio x0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont_mul : Tendsto (fun x => x0 * x) (nhdsWithin 1 (Set.Iio 1)) (nhds (x0 * 1)) :=
          tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const_mul x0).continuousAt.tendsto)
        simpa using hcont_mul
      · rw [eventually_nhdsWithin_iff]
        exact Filter.Eventually.of_forall fun x hx => (mul_lt_iff_lt_one_right hx0).mpr hx
    have hdf_comp : Tendsto (fun x => -x0 * deriv f (x0 * x))
        (nhdsWithin 1 (Set.Iio 1)) (nhds q) :=
      hdf.comp hmap
    have hscaled : Tendsto (fun x => -(x0 ^ 3) * (-x0 * deriv f (x0 * x)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (-(x0 ^ 3 * q))) := by
      simpa [mul_assoc] using hdf_comp.const_mul (-(x0 ^ 3))
    have hnhds1 : nhdsWithin (1 : ℝ) (Set.Ioo 0 1) = nhdsWithin 1 (Set.Iio 1) := by
      apply le_antisymm
      · exact nhdsWithin_mono 1 (fun x hx => hx.2)
      · rw [nhdsWithin_le_iff, mem_nhdsWithin_iff_eventually]
        filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hxpos hlt
        exact ⟨hxpos, hlt⟩
    refine hscaled.congr' ?_
    rw [Filter.EventuallyEq, ← hnhds1, eventually_nhdsWithin_iff]
    exact Filter.Eventually.of_forall fun x hx => by
      rw [(hderiv_at x hx).deriv]
      ring

end Papers.arxiv_2603_29482
