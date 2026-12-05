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
public import PaperLib.Dynamics.IntervalMap.PisotBetaOrbit
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Reproducibility, Pisot Examples, and Online Circuit Constraints

This module formalizes the Pisot examples from Section 2 (the golden ratio $\varphi$ and the
plastic number $\rho$) and the analytical reproducibility and deployment results of Section 4 of
I. Dey and I. Cherkaoui, *Deterministic Johnson--Lindenstrauss
Projections from Pisot $\beta$-Transformations for Zero-Knowledge Private Routing*
(`arXiv:2608.13078v1`). All theorems are proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2608_13078.betaMap_sub_on_betaBranch`,
  `Papers.arxiv_2608_13078.betaMap_iterate_sub_on_betaCylinder`, and
  `Papers.arxiv_2608_13078.lyapunov_error_threshold`: exact branch/cylinder error amplification
  by $\beta^n$ and the IEEE-754 float64 Lyapunov divergence threshold $52 \log 2 / \log \beta$.
* `Papers.arxiv_2608_13078.pisot_finite_orbit_and_markov` and
  `Papers.arxiv_2608_13078.pisot_goldenRatio_finite_orbit_and_markov`: for every Pisot number
  $\beta$ (and concretely for the golden ratio $\varphi$), $\beta$ is a Parry $\beta$-number
  (Bertrand 1977), admits a finite half-open Markov partition of $[0, 1)$, and every
  $x \in \mathbb{Q}[\beta]$ has a finite, eventually periodic $\beta$-orbit (Schmidt 1980).
* `Papers.arxiv_2608_13078.plasticPoly`,
  `Papers.arxiv_2608_13078.exists_plasticNumber_isPisot`, and
  `Papers.arxiv_2608_13078.pisot_plasticNumber_finite_orbit_and_markov`: existence and
  uniqueness of the real plastic number $\rho \in (1.32, 1.33)$ satisfying $\rho^3 = \rho + 1$,
  proof that $\rho$ is a Pisot number and Parry $\beta$-number, and its finite-orbit/Markov
  closure.
* `Papers.arxiv_2608_13078.logisticMap`,
  `Papers.arxiv_2608_13078.logisticMap_iterate_one_third_den`,
  `Papers.arxiv_2608_13078.betaAdicBitCost`, and
  `Papers.arxiv_2608_13078.beta_adic_bit_cost_linear_vs_logistic_exp`: exact denominator growth
  $3^{2^k}$ for the rational logistic map $L(x) = 4 x (1 - x)$ seeded at $1/3$, contrasted with
  linear $\beta$-adic bit growth $k \log_2 \beta$.
* `Papers.arxiv_2608_13078.fullDimRoutingConstraints`,
  `Papers.arxiv_2608_13078.projectedRoutingConstraints`, and
  `Papers.arxiv_2608_13078.zk_routing_constraint_reduction`: reduction of online
  zero-knowledge routing multiply-add constraints from $d N$ to $m d + m N$.
-/

public section

namespace Papers.arxiv_2608_13078

open Set Polynomial PaperLib

/-! ### Error Amplification and Float64 Lyapunov Threshold -/

/-- On a single monotonicity branch `Dynamics.betaBranch β k`, `Dynamics.betaMap β` amplifies
differences by the exact factor $\beta$: $T_\beta(x) - T_\beta(y) = \beta (x - y)$. -/
theorem betaMap_sub_on_betaBranch (β : ℝ) (k : ℕ) {x y : ℝ}
    (hx : x ∈ Dynamics.betaBranch β k) (hy : y ∈ Dynamics.betaBranch β k) :
    Dynamics.betaMap β x - Dynamics.betaMap β y = β * (x - y) := by
  rw [Dynamics.betaMap_eq_on_betaBranch β k hx, Dynamics.betaMap_eq_on_betaBranch β k hy]
  ring

/-- On a rank-$n$ cylinder `Dynamics.betaCylinder β n w`, $n$ steps of the $\beta$-transformation
amplify initial error by $\beta^n$: $T_\beta^n(x) - T_\beta^n(y) = \beta^n (x - y)$. -/
theorem betaMap_iterate_sub_on_betaCylinder {β : ℝ} (hβ : 0 < β) (n : ℕ) (w : Fin n → ℕ)
    {x y : ℝ} (hx : x ∈ Dynamics.betaCylinder β n w)
    (hy : y ∈ Dynamics.betaCylinder β n w) :
    (Dynamics.betaMap β)^[n] x - (Dynamics.betaMap β)^[n] y = β ^ n * (x - y) := by
  obtain ⟨a, _, m, _, _, hlin, _⟩ :=
    Dynamics.exists_Ico_eq_betaCylinder_of_nonempty hβ n w ⟨x, hx⟩
  rw [hlin x hx, hlin y hy]
  ring

/-- Absolute-value error amplification on a rank-$n$ cylinder: for $\beta > 0$ and two points in
the same cylinder, $|T_\beta^n(x) - T_\beta^n(y)| = \beta^n |x - y|$. -/
theorem abs_betaMap_iterate_sub_on_betaCylinder {β : ℝ} (hβ : 0 < β) (n : ℕ) (w : Fin n → ℕ)
    {x y : ℝ} (hx : x ∈ Dynamics.betaCylinder β n w)
    (hy : y ∈ Dynamics.betaCylinder β n w) :
    |(Dynamics.betaMap β)^[n] x - (Dynamics.betaMap β)^[n] y| = β ^ n * |x - y| := by
  rw [betaMap_iterate_sub_on_betaCylinder hβ n w hx hy, abs_mul,
    abs_of_pos (pow_pos hβ n)]

/-- General Lyapunov divergence horizon: with initial relative precision $2^{-p}$ and positive
Lyapunov exponent $\lambda > 0$, the amplified error $2^{-p} e^{\lambda t}$ reaches unity if and
only if $t = p \log 2 / \lambda$. -/
theorem lyapunov_error_threshold_exp {p lam t : ℝ} (hlam : 0 < lam) :
    (2 : ℝ) ^ (-p) * Real.exp (lam * t) = 1 ↔ t = p * Real.log 2 / lam := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-p) := Real.rpow_pos_of_pos zero_lt_two _
  have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
  constructor
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_mul h2pos.ne' hexp_pos.ne', Real.log_rpow zero_lt_two,
      Real.log_exp, Real.log_one] at hlog
    rw [eq_div_iff hlam.ne']
    linarith
  · rintro rfl
    rw [← Real.exp_log h2pos, ← Real.exp_add, Real.exp_eq_one_iff,
      Real.log_rpow zero_lt_two, mul_div_cancel₀ _ hlam.ne']
    ring

/-- Float64 Lyapunov divergence threshold: for $\beta > 1$ and IEEE-754 float64 relative
precision $\delta_0 = 2^{-52}$, the amplified error $\delta_0 \beta^t = 2^{-52} e^{t \log \beta}$
with Lyapunov exponent $\lambda = \log \beta$ reaches unity if and only if
$t = 52 \log 2 / \log \beta$. -/
theorem lyapunov_error_threshold {β t : ℝ} (hβ : 1 < β) :
    (2 : ℝ) ^ (-52 : ℝ) * β ^ t = 1 ↔ t = 52 * Real.log 2 / Real.log β := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have hrpow : β ^ t = Real.exp (Real.log β * t) := by
    rw [Real.rpow_def_of_pos hβ0]
  rw [hrpow]
  exact lyapunov_error_threshold_exp (p := 52) hlogβ

/-- For the full logistic map with Lyapunov exponent $\lambda = \log 2$, the IEEE-754 float64
divergence threshold is $t = 52$. -/
theorem lyapunov_error_threshold_logistic {t : ℝ} :
    (2 : ℝ) ^ (-52 : ℝ) * (2 : ℝ) ^ t = 1 ↔ t = 52 := by
  rw [lyapunov_error_threshold (by norm_num : (1 : ℝ) < 2),
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-! ### General Pisot Reproducibility via Schmidt (1980) and Bertrand (1977) -/

/-- General Pisot reproducibility theorem combining Bertrand (1977) and Schmidt (1980): for every
Pisot number $\beta$,
1. $\beta$ is a Parry $\beta$-number (the $\beta$-expansion of $1$ is eventually periodic),
2. `Dynamics.betaMap β` admits a finite pairwise-disjoint half-open Markov refinement of
   `Dynamics.betaBranch β` partitioning $[0, 1)$, and
3. every $x \in \mathbb{Q}[\beta]$ has a finite and eventually periodic forward orbit under
   `Dynamics.betaMap β`. -/
theorem pisot_finite_orbit_and_markov {β : ℝ} (hβ : TauCeti.IsPisot β) :
    Dynamics.IsBetaNumber β ∧
      (∃ (M : ℕ) (J : Fin M → Set ℝ),
        1 ≤ M ∧
        (∀ i : Fin M, ∃ a b : ℝ, a < b ∧ J i = Set.Ico a b) ∧
        Pairwise (Function.onFun Disjoint J) ∧
        (⋃ i : Fin M, J i) = Set.Ico 0 1 ∧
        (∀ i : Fin M, ∃ k < Nat.ceil β, J i ⊆ Dynamics.betaBranch β k) ∧
        (∀ i : Fin M, ∃ S : Finset (Fin M),
          Dynamics.betaMap β '' J i = ⋃ j ∈ S, J j)) ∧
      ∀ x ∈ Algebra.adjoin ℚ ({β} : Set ℝ),
        (Set.range fun n : ℕ ↦ (Dynamics.betaMap β)^[n] x).Finite ∧
        ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N,
          (Dynamics.betaMap β)^[n + p] x = (Dynamics.betaMap β)^[n] x :=
  ⟨Dynamics.isBetaNumber_of_isPisot hβ,
    Dynamics.exists_finite_markov_refinement_of_isPisot hβ,
    fun _ hx ↦ ⟨Dynamics.finite_range_betaMap_iterate_of_isPisot hβ hx,
      Dynamics.eventually_periodic_betaMap_of_isPisot hβ hx⟩⟩

/-- Concrete instantiation of Pisot reproducibility for the golden ratio
$\varphi = (1 + \sqrt{5}) / 2$: $\varphi$ is a Pisot number and Parry $\beta$-number, admits a
finite half-open Markov partition of $[0, 1)$, and every $x \in \mathbb{Q}[\varphi]$ has a finite,
eventually periodic orbit under `Dynamics.betaMap Real.goldenRatio`. -/
theorem pisot_goldenRatio_finite_orbit_and_markov :
    TauCeti.IsPisot Real.goldenRatio ∧
      Dynamics.IsBetaNumber Real.goldenRatio ∧
      (∃ (M : ℕ) (J : Fin M → Set ℝ),
        1 ≤ M ∧
        (∀ i : Fin M, ∃ a b : ℝ, a < b ∧ J i = Set.Ico a b) ∧
        Pairwise (Function.onFun Disjoint J) ∧
        (⋃ i : Fin M, J i) = Set.Ico 0 1 ∧
        (∀ i : Fin M, ∃ k < Nat.ceil Real.goldenRatio,
          J i ⊆ Dynamics.betaBranch Real.goldenRatio k) ∧
        (∀ i : Fin M, ∃ S : Finset (Fin M),
          Dynamics.betaMap Real.goldenRatio '' J i = ⋃ j ∈ S, J j)) ∧
      ∀ x ∈ Algebra.adjoin ℚ ({Real.goldenRatio} : Set ℝ),
        (Set.range fun n : ℕ ↦ (Dynamics.betaMap Real.goldenRatio)^[n] x).Finite ∧
        ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N,
          (Dynamics.betaMap Real.goldenRatio)^[n + p] x =
            (Dynamics.betaMap Real.goldenRatio)^[n] x :=
  ⟨TauCeti.isPisot_goldenRatio, pisot_finite_orbit_and_markov TauCeti.isPisot_goldenRatio⟩

/-! ### The Plastic Number $\rho \approx 1.3247$ Is a Pisot Number -/

/-- Minimal polynomial $X^3 - X - 1 \in \mathbb{Z}[X]$ of the plastic number $\rho$. -/
noncomputable def plasticPoly : Polynomial ℤ :=
  Polynomial.X ^ 3 - Polynomial.X - 1

lemma plasticPoly_def :
    plasticPoly = Polynomial.X ^ 3 - Polynomial.X - 1 := by rfl

/-- The cubic polynomial `plasticPoly` is monic of degree $3$. -/
theorem plasticPoly_monic : plasticPoly.Monic := by
  have hle : plasticPoly.natDegree ≤ 3 := by
    rw [plasticPoly_def]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_X_pow_le 3
      · exact Polynomial.natDegree_X_le.trans (by decide)
    · simp
  have hcoeff : plasticPoly.coeff 3 = 1 := by
    rw [plasticPoly_def]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hge : 3 ≤ plasticPoly.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
  have hdeg : plasticPoly.natDegree = 3 := le_antisymm hle hge
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff]

/-- Every complex root $z \ne \rho$ of $z^3 - z - 1 = 0$, where $\rho \in (1.32, 1.33)$ is a real
root, satisfies $\|z\| < 1$. -/
private lemma plasticPoly_conjugate_norm_lt_one {ρ : ℝ} (hρ_eq : ρ ^ 3 = ρ + 1)
    (hρ_lo : (132 / 100 : ℝ) < ρ) {z : ℂ} (hz : z ∈ plasticPoly.aroots ℂ)
    (hne : z ≠ (ρ : ℂ)) : ‖z‖ < 1 := by
  have hρ_one : 1 < ρ := by linarith
  have hz_eval : Polynomial.aeval z plasticPoly = 0 :=
    (Polynomial.mem_aroots.mp hz).2
  have hz_eq : z ^ 3 - z - 1 = 0 := by
    rw [plasticPoly_def] at hz_eval
    simpa [map_sub, map_pow, map_one, Polynomial.aeval_X] using hz_eval
  have hρ_zero : ρ ^ 3 - ρ - 1 = 0 := by linarith
  have hρ_c : (ρ : ℂ) ^ 3 - (ρ : ℂ) - 1 = 0 := by exact_mod_cast hρ_zero
  have hfac : (z - (ρ : ℂ)) * (z ^ 2 + (ρ : ℂ) * z + ((ρ : ℂ) ^ 2 - 1)) = 0 := by
    calc
      (z - (ρ : ℂ)) * (z ^ 2 + (ρ : ℂ) * z + ((ρ : ℂ) ^ 2 - 1))
          = (z ^ 3 - z - 1) - ((ρ : ℂ) ^ 3 - (ρ : ℂ) - 1) := by ring
      _ = 0 := by rw [hz_eq, hρ_c, sub_zero]
  have hquad : z ^ 2 + (ρ : ℂ) * z + ((ρ : ℂ) ^ 2 - 1) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hre : z.re ^ 2 - z.im ^ 2 + ρ * z.re + (ρ ^ 2 - 1) = 0 := by
    have h := congrArg Complex.re hquad
    simp [pow_two, Complex.mul_re, Complex.add_re, Complex.sub_re] at h
    linarith
  have him : z.im * (2 * z.re + ρ) = 0 := by
    have h := congrArg Complex.im hquad
    simp [pow_two, Complex.mul_im, Complex.add_im, Complex.sub_im] at h
    linarith
  have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hρ_sq_lt : ρ ^ 2 - 1 < 1 := by nlinarith
  have hnorm_sq_lt : ‖z‖ ^ 2 < 1 := by
    rcases mul_eq_zero.mp him with him0 | hre0
    · exfalso
      nlinarith [sq_nonneg (2 * z.re + ρ)]
    · nlinarith
  nlinarith [norm_nonneg z]

/-- Uniqueness of the real root of $x^3 = x + 1$: any two real solutions coincide. -/
theorem plasticNumber_unique {ρ₁ ρ₂ : ℝ} (h₁ : ρ₁ ^ 3 = ρ₁ + 1) (h₂ : ρ₂ ^ 3 = ρ₂ + 1)
    (h₁_lo : (132 / 100 : ℝ) < ρ₁) : ρ₂ = ρ₁ := by
  have hfac : (ρ₂ - ρ₁) * (ρ₂ ^ 2 + ρ₁ * ρ₂ + (ρ₁ ^ 2 - 1)) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hfac with hsub | hquad
  · linarith
  · exfalso
    nlinarith [sq_nonneg (2 * ρ₂ + ρ₁)]

/-- Existence of the plastic number $\rho \in (1.32, 1.33)$ satisfying $\rho^3 = \rho + 1$,
together with the proof that $\rho$ is a Pisot number (`TauCeti.IsPisot ρ`) and a Parry
$\beta$-number (`Dynamics.IsBetaNumber ρ`). -/
theorem exists_plasticNumber_isPisot :
    ∃ ρ : ℝ, ρ ^ 3 = ρ + 1 ∧ (132 / 100 : ℝ) < ρ ∧ ρ < (133 / 100 : ℝ) ∧
      TauCeti.IsPisot ρ ∧ Dynamics.IsBetaNumber ρ := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x - 1
  have hf_cont : ContinuousOn f (Set.Icc (132 / 100 : ℝ) (133 / 100)) := by
    dsimp only [f]
    fun_prop
  have hf_lo : f (132 / 100) < 0 := by
    dsimp only [f]
    norm_num
  have hf_hi : 0 < f (133 / 100) := by
    dsimp only [f]
    norm_num
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (f (132 / 100)) (f (133 / 100)) :=
    ⟨hf_lo.le, hf_hi.le⟩
  obtain ⟨ρ, hρ_mem, hρ_zero⟩ :=
    intermediate_value_Icc (by norm_num : (132 / 100 : ℝ) ≤ 133 / 100) hf_cont hzero_mem
  have hρ_eq : ρ ^ 3 = ρ + 1 := by
    dsimp only [f] at hρ_zero
    linarith
  have hρ_lo : (132 / 100 : ℝ) < ρ := by
    refine lt_of_le_of_ne hρ_mem.1 ?_
    rintro rfl
    linarith
  have hρ_hi : ρ < (133 / 100 : ℝ) := by
    refine lt_of_le_of_ne hρ_mem.2 ?_
    rintro rfl
    linarith
  have hρ_aeval : Polynomial.aeval ρ plasticPoly = 0 := by
    rw [plasticPoly_def]
    simp [map_sub, map_pow, map_one, Polynomial.aeval_X]
    linarith
  have hρ_pisot : TauCeti.IsPisot ρ :=
    TauCeti.IsPisot.of_monic plasticPoly_monic hρ_aeval (by linarith)
      fun z hz hne ↦ plasticPoly_conjugate_norm_lt_one hρ_eq hρ_lo hz hne
  exact ⟨ρ, hρ_eq, hρ_lo, hρ_hi, hρ_pisot, Dynamics.isBetaNumber_of_isPisot hρ_pisot⟩

/-- Concrete instantiation of Pisot reproducibility for the plastic number $\rho$: $\rho$ is a
Pisot number and Parry $\beta$-number, admits a finite half-open Markov partition of $[0, 1)$,
and every $x \in \mathbb{Q}[\rho]$ has a finite, eventually periodic orbit under
`Dynamics.betaMap ρ`. -/
theorem pisot_plasticNumber_finite_orbit_and_markov :
    ∃ ρ : ℝ, ρ ^ 3 = ρ + 1 ∧ (132 / 100 : ℝ) < ρ ∧ ρ < (133 / 100 : ℝ) ∧
      TauCeti.IsPisot ρ ∧
      Dynamics.IsBetaNumber ρ ∧
      (∃ (M : ℕ) (J : Fin M → Set ℝ),
        1 ≤ M ∧
        (∀ i : Fin M, ∃ a b : ℝ, a < b ∧ J i = Set.Ico a b) ∧
        Pairwise (Function.onFun Disjoint J) ∧
        (⋃ i : Fin M, J i) = Set.Ico 0 1 ∧
        (∀ i : Fin M, ∃ k < Nat.ceil ρ, J i ⊆ Dynamics.betaBranch ρ k) ∧
        (∀ i : Fin M, ∃ S : Finset (Fin M),
          Dynamics.betaMap ρ '' J i = ⋃ j ∈ S, J j)) ∧
      ∀ x ∈ Algebra.adjoin ℚ ({ρ} : Set ℝ),
        (Set.range fun n : ℕ ↦ (Dynamics.betaMap ρ)^[n] x).Finite ∧
        ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N,
          (Dynamics.betaMap ρ)^[n + p] x = (Dynamics.betaMap ρ)^[n] x := by
  obtain ⟨ρ, hρ_eq, hρ_lo, hρ_hi, hρ_pisot, _⟩ := exists_plasticNumber_isPisot
  exact ⟨ρ, hρ_eq, hρ_lo, hρ_hi, hρ_pisot, pisot_finite_orbit_and_markov hρ_pisot⟩

/-! ### Rational Logistic Map Exponential Denominator Growth vs. Pisot Linear Bit Cost -/

/-- Exact rational logistic map $L(x) = 4 x (1 - x)$ on $\mathbb{Q}$. -/
def logisticMap (x : ℚ) : ℚ :=
  4 * x * (1 - x)

lemma logisticMap_def : logisticMap = fun x : ℚ ↦ 4 * x * (1 - x) := by rfl

@[simp]
lemma logisticMap_apply (x : ℚ) : logisticMap x = 4 * x * (1 - x) := by rfl

/-- Reduced-fraction invariant for iterates of `logisticMap` seeded at $1 / 3$: the $k$-th iterate
equals $p / 3^{2^k}$ with $0 < p < 3^{2^k}$ and $3 \nmid p$. -/
private lemma logisticMap_iterate_one_third_form (k : ℕ) :
    ∃ p : ℕ, 0 < p ∧ p < 3 ^ (2 ^ k) ∧ ¬ (3 ∣ p) ∧
      (logisticMap^[k]) (1 / 3 : ℚ) = (p : ℚ) / ((3 ^ (2 ^ k) : ℕ) : ℚ) := by
  induction k with
  | zero =>
    refine ⟨1, by decide, by norm_num, by decide, ?_⟩
    norm_num
  | succ k ih =>
    obtain ⟨p, hp0, hpN, hp3, heq⟩ := ih
    set N : ℕ := 3 ^ (2 ^ k) with hN_def
    have hN_pow : 3 ^ (2 ^ (k + 1)) = N ^ 2 := by
      rw [hN_def, pow_succ, pow_mul]
    have h3N : 3 ∣ N := dvd_pow_self 3 (by positivity)
    have h2p_ne_N : 2 * p ≠ N := by
      intro h
      have h3_mul : 3 ∣ 2 * p := h ▸ h3N
      rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h3_mul with h32 | h3p
      · omega
      · exact hp3 h3p
    refine ⟨4 * p * (N - p), ?_, ?_, ?_, ?_⟩
    · have hsub : 0 < N - p := Nat.sub_pos_of_lt hpN
      positivity
    · rw [hN_pow]
      have hsub_int : ((N - p : ℕ) : ℤ) = (N : ℤ) - (p : ℤ) := Nat.cast_sub hpN.le
      have hne_int : (2 : ℤ) * (p : ℤ) ≠ (N : ℤ) := by exact_mod_cast h2p_ne_N
      have hsq_pos : (0 : ℤ) < ((N : ℤ) - 2 * (p : ℤ)) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hne_int.symm)
      have hlt_int : (4 : ℤ) * (p : ℤ) * ((N : ℤ) - (p : ℤ)) < (N : ℤ) ^ 2 := by
        nlinarith
      have hlt_nat : ((4 * p * (N - p) : ℕ) : ℤ) < ((N ^ 2 : ℕ) : ℤ) := by
        push_cast [hsub_int]
        exact hlt_int
      exact_mod_cast hlt_nat
    · intro h3
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h3_4p | h3_sub
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3_4p with h34 | h3p
        · omega
        · exact hp3 h3p
      · have hadd : (N - p) + p = N := Nat.sub_add_cancel hpN.le
        exact hp3 ((Nat.dvd_add_right h3_sub).mp (hadd.symm ▸ h3N))
    · rw [Function.iterate_succ_apply', heq, logisticMap_apply, hN_pow]
      have hN_ne : (N : ℚ) ≠ 0 := by positivity
      have hsub_rat : ((N - p : ℕ) : ℚ) = (N : ℚ) - (p : ℚ) := Nat.cast_sub hpN.le
      push_cast [hsub_rat]
      field_simp [hN_ne]

/-- The $k$-th iterate of the exact rational logistic map $L(x) = 4 x (1 - x)$ seeded at $1/3$
remains strictly inside the open unit interval $(0, 1)$. -/
theorem logisticMap_iterate_one_third_mem_Ioo (k : ℕ) :
    (logisticMap^[k]) (1 / 3 : ℚ) ∈ Set.Ioo (0 : ℚ) 1 := by
  obtain ⟨p, hp0, hpN, _, heq⟩ := logisticMap_iterate_one_third_form k
  rw [heq]
  have hN_pos : (0 : ℚ) < ((3 ^ (2 ^ k) : ℕ) : ℚ) := by positivity
  refine ⟨div_pos (by exact_mod_cast hp0) hN_pos, (div_lt_one hN_pos).mpr ?_⟩
  exact_mod_cast hpN

/-- Exact denominator of a reduced nonnegative rational quotient $p / q$: if $\gcd(p, q) = 1$
and $q > 0$, then `((p : ℚ) / (q : ℚ)).den = q`. -/
private lemma rat_den_natCast_div_of_coprime {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) :
    ((p : ℚ) / (q : ℚ)).den = q := by
  let r : ℚ := Rat.mk' (p : ℤ) q hq.ne' (by simpa using hcop)
  have hr : (p : ℚ) / (q : ℚ) = r := by
    simpa [r] using Rat.num_div_den r
  rw [hr]

/-- Exact exponential denominator growth of the rational logistic map: the $k$-th iterate of
$L(x) = 4 x (1 - x)$ starting from $x_0 = 1/3$ has reduced denominator exactly $3^{2^k}$. -/
theorem logisticMap_iterate_one_third_den (k : ℕ) :
    ((logisticMap^[k]) (1 / 3 : ℚ)).den = 3 ^ (2 ^ k) := by
  obtain ⟨p, _, _, hp3, heq⟩ := logisticMap_iterate_one_third_form k
  have hcop : Nat.Coprime p (3 ^ (2 ^ k)) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hp3).symm.pow_right (2 ^ k)
  rw [heq]
  exact rat_den_natCast_div_of_coprime (by positivity) hcop

/-- Cumulative $\beta$-adic bit budget $k \log_2 \beta$ after $k$ orbit steps at the metric
entropy rate $\log_2 \beta$ bits per step. -/
noncomputable def betaAdicBitCost (β : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * Real.logb 2 β

lemma betaAdicBitCost_def (β : ℝ) :
    betaAdicBitCost β = fun k : ℕ ↦ (k : ℝ) * Real.logb 2 β := by rfl

@[simp]
lemma betaAdicBitCost_apply (β : ℝ) (k : ℕ) :
    betaAdicBitCost β k = (k : ℝ) * Real.logb 2 β := by rfl

/-- Exact contrast between linear Pisot $\beta$-adic bit growth ($k \log_2 \beta$, increment
$\log_2 \beta$ per step) and exponential rational logistic denominator bit growth
($\log_2(\mathrm{den}(L^k(1/3))) = 2^k \log_2 3$). -/
theorem beta_adic_bit_cost_linear_vs_logistic_exp (β : ℝ) (k : ℕ) :
    betaAdicBitCost β (k + 1) - betaAdicBitCost β k = Real.logb 2 β ∧
      ((logisticMap^[k]) (1 / 3 : ℚ)).den = 3 ^ (2 ^ k) ∧
      Real.logb 2 (((logisticMap^[k]) (1 / 3 : ℚ)).den : ℝ) =
        (2 : ℝ) ^ k * Real.logb 2 3 := by
  refine ⟨?_, logisticMap_iterate_one_third_den k, ?_⟩
  · simp only [betaAdicBitCost_apply]
    push_cast
    ring
  · rw [logisticMap_iterate_one_third_den, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Nat.cast_pow, Nat.cast_ofNat]

/-! ### Online Zero-Knowledge Routing Constraint Reduction -/

/-- Arithmetic multiply-add constraint scale $d N$ of the unprojected nearest-centroid routing
test comparing $v \in \mathbb{R}^d$ against $N$ centroids in $\mathbb{R}^d$. -/
def fullDimRoutingConstraints (d N : ℕ) : ℕ :=
  d * N

lemma fullDimRoutingConstraints_def :
    fullDimRoutingConstraints = fun d N : ℕ ↦ d * N := by rfl

@[simp]
lemma fullDimRoutingConstraints_apply (d N : ℕ) :
    fullDimRoutingConstraints d N = d * N := by rfl

/-- Arithmetic multiply-add constraint scale $m d + m N$ of the projected routing test: $m d$ to
form $v' = A v \in \mathbb{R}^m$ plus $m N$ to compare $v'$ against the $N$ projected centroids.
-/
def projectedRoutingConstraints (m d N : ℕ) : ℕ :=
  m * d + m * N

lemma projectedRoutingConstraints_def :
    projectedRoutingConstraints = fun m d N : ℕ ↦ m * d + m * N := by rfl

@[simp]
lemma projectedRoutingConstraints_apply (m d N : ℕ) :
    projectedRoutingConstraints m d N = m * d + m * N := by rfl

lemma projectedRoutingConstraints_eq (m d N : ℕ) :
    projectedRoutingConstraints m d N = m * (d + N) := by
  rw [projectedRoutingConstraints_apply, mul_add]

/-- Whenever $m (d + N) < d N$ (in particular when $m \ll \min(d, N)$), the public Pisot
projection strictly reduces the online zero-knowledge circuit multiply-add constraint count from
$d N$ to $m d + m N$. -/
theorem zk_routing_constraint_reduction {m d N : ℕ} (h : m * (d + N) < d * N) :
    projectedRoutingConstraints m d N < fullDimRoutingConstraints d N := by
  rwa [projectedRoutingConstraints_eq, fullDimRoutingConstraints_apply]

/-- Sufficient regime for strict online constraint reduction: whenever $2 m < d$ and
$2 m < N$, the projected circuit has strictly fewer multiply-add constraints than the unprojected
$d$-dimensional circuit. -/
theorem zk_routing_constraint_reduction_of_two_mul_lt {m d N : ℕ}
    (hd : 2 * m < d) (hN : 2 * m < N) :
    projectedRoutingConstraints m d N < fullDimRoutingConstraints d N := by
  refine zk_routing_constraint_reduction ?_
  nlinarith

end Papers.arxiv_2608_13078
