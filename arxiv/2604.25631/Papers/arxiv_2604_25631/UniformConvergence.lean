module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeraj Rajindran Nair, Christopher Ferrie,
   "Local tensor-train surrogates for quantum learning models", arXiv:2604.25631,
   https://arxiv.org/abs/2604.25631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2604_25631.VCPseudoDim
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.MachineLearning.PACLearning.DoubleSample
import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
import CslibFrontier.MachineLearning.Rademacher.Basic
import CslibFrontier.Probability.BitString.Massart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.McDiarmid.Basic

/-!
# Uniform Deviation Bounds via Pseudo-Dimension (`thm:pdim_uc`)

This module proves Theorem `thm:pdim_uc` (Mohri et al. 2018, Thm. 11.8) of Nair & Ferrie
(`arXiv:2604.25631`) unconditionally under standard Lean axioms, for any probability space
$(Z, P)$ and any countably pointwise-dense measurable loss class $\mathcal{G}$ valued in $[0, M]$
with finite pseudo-dimension $1 \le d \le n$:

- `CountablyPointwiseDense`: separability condition ensuring measurability of the empirical
  process supremum $\sup_{\ell \in \mathcal{G}} |\mathbb{E}[\ell] - \hat{\mathbb{E}}_n[\ell]|$.
- `two_mul_sum_choose_le_exp_div_pow`: factor-2 Sauer–Shelah inequality
  $2 \sum_{k=0}^d \binom{n}{k} \le (e n / d)^d$ for $1 \le d \le n$ and $n \ge 3$.
- `uniform_deviation_of_pdim` (**Theorem `thm:pdim_uc`**): with probability at least $1 - \delta$
  over $Z_1, \dots, Z_n \stackrel{\text{i.i.d.}}{\sim} P$,
  $\sup_{\ell \in \mathcal{G}} |\mathbb{E}[\ell(Z)] - \frac{1}{n}\sum_{i=1}^n \ell(Z_i)| \le
  M \sqrt{\frac{2 d \ln(e n / d)}{n}} + M \sqrt{\frac{\ln(1/\delta)}{2n}}$.
- `not_uniform_deviation_of_pdim_zero`: concrete counterexample at $d = 0, n = 1, \delta = 7/10$
  justifying the standard $1 \le d \le n$ domain condition.
-/

public section

namespace Papers.arxiv_2604_25631

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Cslib.MachineLearning Cslib.MachineLearning.PACLearning
open Cslib.BitString Filter Set

/-! ### Countable Pointwise Density and Measurable Suprema -/

/-- A function class $\mathcal{G} \subseteq \mathbb{R}^Z$ is countably pointwise-dense if it
contains a nonempty countable subclass $\mathcal{D} \subseteq \mathcal{G}$ such that every
$\ell \in \mathcal{G}$ is the pointwise limit of a sequence in $\mathcal{D}$. -/
def CountablyPointwiseDense {Z : Type*} (𝒢 : Set (Z → ℝ)) : Prop :=
  ∃ 𝒟 ⊆ 𝒢, 𝒟.Countable ∧ 𝒟.Nonempty ∧
    ∀ ℓ ∈ 𝒢, ∃ u : ℕ → (Z → ℝ), (∀ k, u k ∈ 𝒟) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (ℓ z))

lemma countablyPointwiseDense_iff {Z : Type*} {𝒢 : Set (Z → ℝ)} :
    CountablyPointwiseDense 𝒢 ↔
      ∃ 𝒟 ⊆ 𝒢, 𝒟.Countable ∧ 𝒟.Nonempty ∧
        ∀ ℓ ∈ 𝒢, ∃ u : ℕ → (Z → ℝ), (∀ k, u k ∈ 𝒟) ∧
          ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (ℓ z)) := by
  unfold CountablyPointwiseDense; rfl

private lemma measurable_ciSup_nat_real {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ} {M : ℝ}
    (hf : ∀ k, Measurable (f k)) (hnn : ∀ k x, 0 ≤ f k x) (hbdd : ∀ k x, f k x ≤ M) :
    Measurable (fun x ↦ ⨆ k : ℕ, f k x) := by
  have heq : (fun x ↦ ⨆ k : ℕ, f k x) = fun x ↦ (⨆ k : ℕ, ENNReal.ofReal (f k x)).toReal := by
    funext x
    have hsup_bdd : BddAbove (Set.range fun k : ℕ ↦ f k x) :=
      ⟨M, by rintro _ ⟨k, rfl⟩; exact hbdd k x⟩
    have htop : (⨆ k : ℕ, ENNReal.ofReal (f k x)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hbdd k x))
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      rw [← ENNReal.toReal_ofReal (hnn k x)]
      exact ENNReal.toReal_mono htop (le_iSup (fun j : ℕ ↦ ENNReal.ofReal (f j x)) k)
    · have hle_e : (⨆ k : ℕ, ENNReal.ofReal (f k x)) ≤ ENNReal.ofReal (⨆ k : ℕ, f k x) :=
        iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (le_ciSup hsup_bdd k)
      have hsup_nn : 0 ≤ ⨆ k : ℕ, f k x := (hnn 0 x).trans (le_ciSup hsup_bdd 0)
      calc (⨆ k : ℕ, ENNReal.ofReal (f k x)).toReal
          ≤ (ENNReal.ofReal (⨆ k : ℕ, f k x)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_e
        _ = ⨆ k : ℕ, f k x := ENNReal.toReal_ofReal hsup_nn
  rw [heq]
  exact ENNReal.measurable_toReal.comp
    (Measurable.iSup fun k ↦ ENNReal.measurable_ofReal.comp (hf k))

/-! ### Factor-2 Sauer–Shelah Combinatorial Inequality -/

private lemma mul_div_exp_pow_le_factorial {d d₀ : ℕ} {c : ℝ} (hc : 0 ≤ c) (hd₀ : 1 ≤ d₀)
    (hbase : c * ((d₀ : ℝ) / Real.exp 1) ^ d₀ ≤ (d₀.factorial : ℝ)) (hd : d₀ ≤ d) :
    c * ((d : ℝ) / Real.exp 1) ^ d ≤ (d.factorial : ℝ) := by
  induction d, hd using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      calc (1 + 1 / (k : ℝ)) ^ k
          ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by congr 1; field_simp [hk_pos.ne']
    have hpow_eq : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) =
        (((k + 1 : ℕ) : ℝ) * ((1 + 1 / (k : ℝ)) ^ k / Real.exp 1)) *
          ((k : ℝ) / Real.exp 1) ^ k := by
      have h1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + 1 / (k : ℝ)) := by
        push_cast; field_simp [hk_pos.ne']
      rw [pow_succ, h1]
      have hne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      rw [div_pow, div_pow, mul_pow]
      field_simp [hne]
    have hfac_le : (1 + 1 / (k : ℝ)) ^ k / Real.exp 1 ≤ 1 :=
      (div_le_one (Real.exp_pos 1)).mpr hstep
    calc c * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)
        = ((k + 1 : ℕ) : ℝ) * ((1 + 1 / (k : ℝ)) ^ k / Real.exp 1) *
            (c * ((k : ℝ) / Real.exp 1) ^ k) := by rw [hpow_eq]; ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * 1 * (k.factorial : ℝ) := by
          gcongr
      _ = ((k + 1).factorial : ℝ) := by
          rw [mul_one, Nat.factorial_succ, Nat.cast_mul]

private lemma sum_choose_le_geom {n d : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hd : d ≤ n)
    (hratio : (d : ℝ) ≤ q * ((n - d + 1 : ℕ) : ℝ)) :
    ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤ (1 - q)⁻¹ * (n.choose d : ℝ) := by
  have hterm : ∀ j : ℕ, j ≤ d → (n.choose (d - j) : ℝ) ≤ q ^ j * (n.choose d : ℝ) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_le : j ≤ d := by omega
      have hrel : (n.choose (d - j) : ℝ) * ((d - j : ℕ) : ℝ) =
          (n.choose (d - (j + 1)) : ℝ) * ((n - (d - (j + 1)) : ℕ) : ℝ) := by
        have hnat := Nat.choose_succ_right_eq n (d - (j + 1))
        have heq : d - (j + 1) + 1 = d - j := by omega
        rw [heq] at hnat
        exact_mod_cast hnat
      have hden_pos : (0 : ℝ) < ((n - (d - (j + 1)) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (by omega)
      have hnum_le : ((d - j : ℕ) : ℝ) ≤ q * ((n - (d - (j + 1)) : ℕ) : ℝ) := by
        have h1 : ((d - j : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d j
        have h2 : ((n - d + 1 : ℕ) : ℝ) ≤ ((n - (d - (j + 1)) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n - d + 1 ≤ n - (d - (j + 1)))
        exact h1.trans (hratio.trans (mul_le_mul_of_nonneg_left h2 hq0))
      have hstep : (n.choose (d - (j + 1)) : ℝ) ≤ q * (n.choose (d - j) : ℝ) := by
        have hmul : (n.choose (d - (j + 1)) : ℝ) * ((n - (d - (j + 1)) : ℕ) : ℝ) ≤
            (q * (n.choose (d - j) : ℝ)) * ((n - (d - (j + 1)) : ℕ) : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hnum_le (Nat.cast_nonneg (n.choose (d - j)))
          linarith
        exact le_of_mul_le_mul_right hmul hden_pos
      calc (n.choose (d - (j + 1)) : ℝ)
          ≤ q * (n.choose (d - j) : ℝ) := hstep
        _ ≤ q * (q ^ j * (n.choose d : ℝ)) := mul_le_mul_of_nonneg_left (ih hj_le) hq0
        _ = q ^ (j + 1) * (n.choose d : ℝ) := by rw [pow_succ']; ring
  have hrev : (∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) =
      ∑ j ∈ Finset.range (d + 1), (n.choose (d - j) : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ d - k) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega
    · intro j hj
      have := Finset.mem_range.mp hj
      exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      have := Finset.mem_range.mp hk
      rw [Nat.sub_sub_self (by omega)]
  have hgeom : ∑ j ∈ Finset.range (d + 1), q ^ j ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq1.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hpow_nn : 0 ≤ q ^ (d + 1) := pow_nonneg hq0 _
    rw [div_eq_mul_inv, show (q ^ (d + 1) - 1) * (q - 1)⁻¹ = (1 - q ^ (d + 1)) * (1 - q)⁻¹ by
      have : q - 1 = -(1 - q) := by ring
      rw [this, inv_neg]; ring]
    exact mul_le_of_le_one_left (inv_nonneg.mpr h1q.le) (by linarith)
  rw [Nat.cast_sum, hrev]
  calc ∑ j ∈ Finset.range (d + 1), (n.choose (d - j) : ℝ)
      ≤ ∑ j ∈ Finset.range (d + 1), q ^ j * (n.choose d : ℝ) :=
        Finset.sum_le_sum fun j hj ↦ hterm j (by have := Finset.mem_range.mp hj; omega)
    _ = (∑ j ∈ Finset.range (d + 1), q ^ j) * (n.choose d : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 - q)⁻¹ * (n.choose d : ℝ) := mul_le_mul_of_nonneg_right hgeom (Nat.cast_nonneg _)

private lemma log_one_add_le_sub_three_tenths_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.log (1 + x) ≤ x - 3 / 10 * x ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ t - 3 / 10 * t ^ 2 - Real.log (1 + t)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f (1 - 3 / 5 * t - (1 + t)⁻¹) t := by
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun u : ℝ ↦ u - 3 / 10 * u ^ 2) (1 - 3 / 5 * t) t := by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hsub := (hasDerivAt_id' t).sub (hp.const_mul (3 / 10 : ℝ))
      have heq : 1 - 3 / 10 * (2 * t) = 1 - 3 / 5 * t := by ring
      rwa [heq] at hsub
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + t)⁻¹) t := by
      have hcomp := (Real.hasDerivAt_log h1t).comp t ((hasDerivAt_id t).const_add 1)
      have hfn : Real.log ∘ (fun u : ℝ ↦ 1 + u) = fun u : ℝ ↦ Real.log (1 + u) := rfl
      simpa only [hfn, mul_one] using hcomp
    exact h1.sub h2
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
  have hsign : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      1 - 3 / 5 * t - (1 + t)⁻¹ = t * (2 - 3 * t) / (5 * (1 + t)) := by
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    field_simp [h1t]; ring
  have hf_nn : 0 ≤ f x := by
    by_cases hle : x ≤ 2 / 3
    · have hmono : MonotoneOn f (Set.Icc 0 (2 / 3)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 / 3))
          (hf_cont.mono (Set.Icc_subset_Icc_right (by norm_num)))
          (fun t ht ↦ by
            rw [interior_Icc] at ht
            have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
            exact (hf_deriv t ht1).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, by linarith [ht.2]⟩
        rw [(hf_deriv t ht1).deriv, hsign t ht1]
        have hnum : 0 ≤ t * (2 - 3 * t) := mul_nonneg ht.1.le (by linarith [ht.2])
        have hden : 0 < 5 * (1 + t) := by linarith [ht.1]
        exact div_nonneg hnum hden.le
      have h0 : f 0 = 0 := by simp [f]
      rw [← h0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hle⟩ hx0
    · push Not at hle
      have hanti : AntitoneOn f (Set.Icc (2 / 3) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (2 / 3) 1)
          (hf_cont.mono (Set.Icc_subset_Icc_left (by norm_num)))
          (fun t ht ↦ by
            rw [interior_Icc] at ht
            have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
            exact (hf_deriv t ht1).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ ?_)
        rw [interior_Icc] at ht
        have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2.le⟩
        rw [(hf_deriv t ht1).deriv, hsign t ht1]
        have hnum : t * (2 - 3 * t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by linarith [ht.1])
        have hden : 0 < 5 * (1 + t) := by linarith [ht.1]
        exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
      have hf1 : 0 ≤ f 1 := by
        have hlog2 := Real.log_two_lt_d9
        dsimp only [f]; norm_num; linarith
      exact hf1.trans (hanti ⟨hle.le, hx1⟩ ⟨by norm_num, le_rfl⟩ hx1)
  dsimp only [f] at hf_nn
  linarith

private lemma choose_le_pow_div_factorial (n d : ℕ) :
    (n.choose d : ℝ) ≤ (n : ℝ) ^ d / (d.factorial : ℝ) := by
  have hnat : n.choose d * d.factorial ≤ n ^ d := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n d
  have hR : (n.choose d : ℝ) * (d.factorial : ℝ) ≤ (n : ℝ) ^ d := by exact_mod_cast hnat
  exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))).mpr hR

/-- **Factor-2 Sauer–Shelah inequality**: for all $1 \le d \le n$ with $n \ge 3$,
$2 \sum_{k=0}^d \binom{n}{k} \le (e n / d)^d$. -/
private lemma two_mul_sum_choose_le_exp_div_pow {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) (hn3 : 3 ≤ n) :
    2 * ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
  have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  by_cases hd1 : d = 1
  · subst hd1
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    simp [Finset.sum_range_succ]
    nlinarith
  by_cases hd2 : d = 2
  · subst hd2
    have hsum : (∑ k ∈ Finset.range 3, n.choose k : ℕ) = 1 + n + n * (n - 1) / 2 := by
      simp [Finset.sum_range_succ, Nat.choose_two_right]
    have htwice : 2 * (∑ k ∈ Finset.range 3, n.choose k : ℕ) = 2 + 2 * n + n * (n - 1) := by
      rw [hsum]
      have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      omega
    have hcast : 2 * ((∑ k ∈ Finset.range 3, n.choose k : ℕ) : ℝ) =
        (n : ℝ) ^ 2 + (n : ℝ) + 2 := by
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hR : (2 * (∑ k ∈ Finset.range 3, n.choose k : ℕ) : ℝ) =
          (2 + 2 * n + n * (n - 1) : ℕ) := by exact_mod_cast htwice
      push_cast at hR ⊢
      rw [hn1] at hR
      linarith
    rw [hcast]
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hsq : (2.718 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    nlinarith
  have hd3 : 3 ≤ d := by omega
  by_cases h3d : 3 * d ≤ n
  · -- Regime A (`d ≥ 3, n ≥ 3d`): geometric ratio `≤ 1/2` and `4 (d/e)^d ≤ d!`
    have hgeom := sum_choose_le_geom (n := n) (d := d) (q := 1 / 2) (by norm_num) (by norm_num) hdn
      (by
        have hnat : 2 * d ≤ n - d + 1 := by omega
        have hR : (2 : ℝ) * (d : ℝ) ≤ ((n - d + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith)
    have hbase3 : (4 : ℝ) * ((3 : ℝ) / Real.exp 1) ^ 3 ≤ ((3 : ℕ).factorial : ℝ) := by
      have h3 : (18 : ℝ) ≤ (Real.exp 1) ^ 3 := by
        have : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
          pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
        linarith [show (18 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (Real.exp_pos 1) 3)]
      have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfac3]
      linarith
    have hfact := mul_div_exp_pow_le_factorial (by norm_num) (by norm_num) hbase3 hd3
    have hch := choose_le_pow_div_factorial n d
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    calc 2 * ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ)
        ≤ 2 * ((1 - (1 / 2 : ℝ))⁻¹ * (n.choose d : ℝ)) := by linarith
      _ = 4 * (n.choose d : ℝ) := by ring
      _ ≤ 4 * ((n : ℝ) ^ d / (d.factorial : ℝ)) := by linarith
      _ = (4 * ((d : ℝ) / Real.exp 1) ^ d / (d.factorial : ℝ)) *
            (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
          rw [div_pow, div_pow, mul_pow]
          field_simp [hfac_pos.ne', hd_pos.ne', (Real.exp_pos 1).ne']
      _ ≤ 1 * (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (div_le_one hfac_pos).mpr hfact
      _ = (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := one_mul _
  by_cases hd6 : 6 ≤ d
  · by_cases h5d : 5 * d ≤ 2 * n
    · -- Regime A' (`d ≥ 6, 2n ≥ 5d`): geometric ratio `≤ 2/3` and `6 (d/e)^d ≤ d!`
      have hgeom := sum_choose_le_geom (n := n) (d := d) (q := 2 / 3) (by norm_num) (by norm_num)
        hdn (by
          have hnat : 3 * d ≤ 2 * (n - d + 1) := by omega
          have hR : (3 : ℝ) * (d : ℝ) ≤ 2 * ((n - d + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith)
      have hbase6 : (6 : ℝ) * ((6 : ℝ) / Real.exp 1) ^ 6 ≤ ((6 : ℕ).factorial : ℝ) := by
        have h6 : (388.8 : ℝ) ≤ (Real.exp 1) ^ 6 := by
          have : (2.718 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
            pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
          linarith [show (388.8 : ℝ) < (2.718 : ℝ) ^ 6 by norm_num]
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (Real.exp_pos 1) 6)]
        have hfac6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
        rw [hfac6]
        linarith
      have hfact := mul_div_exp_pow_le_factorial (by norm_num) (by norm_num) hbase6 hd6
      have hch := choose_le_pow_div_factorial n d
      have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      calc 2 * ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ)
          ≤ 2 * ((1 - (2 / 3 : ℝ))⁻¹ * (n.choose d : ℝ)) := by linarith
        _ = 6 * (n.choose d : ℝ) := by ring
        _ ≤ 6 * ((n : ℝ) ^ d / (d.factorial : ℝ)) := by linarith
        _ = (6 * ((d : ℝ) / Real.exp 1) ^ d / (d.factorial : ℝ)) *
              (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
            rw [div_pow, div_pow, mul_pow]
            field_simp [hfac_pos.ne', hd_pos.ne', (Real.exp_pos 1).ne']
        _ ≤ 1 * (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (div_le_one hfac_pos).mpr hfact
        _ = (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := one_mul _
    · -- Regime B (`d ≥ 6, 2n < 5d`): `(1 + d/n)^n ≤ exp(d - 0.3 d^2/n) ≤ (1/2) exp d`
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      let x : ℝ := (d : ℝ) / (n : ℝ)
      have hx0 : 0 < x := div_pos hd_pos hn_pos
      have hx1 : x ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hdn)
      have h1 : x ^ d * ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤ (1 + x) ^ n := by
        rw [Nat.cast_sum, Finset.mul_sum]
        calc ∑ k ∈ Finset.range (d + 1), x ^ d * (n.choose k : ℝ)
            ≤ ∑ k ∈ Finset.range (d + 1), x ^ k * (n.choose k : ℝ) :=
              Finset.sum_le_sum fun k hk ↦
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_of_le_one hx0.le hx1 (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
                  (Nat.cast_nonneg _)
          _ ≤ ∑ k ∈ Finset.range (n + 1), x ^ k * (n.choose k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hdn))
                (fun _ _ _ ↦ by positivity)
          _ = (1 + x) ^ n := by
              rw [add_comm 1 x, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
      have hlogx := log_one_add_le_sub_three_tenths_sq hx0.le hx1
      have h2x : 2 * (1 + x) ^ n ≤ Real.exp (d : ℝ) := by
        rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_mul (by norm_num)
          (by positivity), Real.log_pow, Real.log_exp]
        have hnx : (n : ℝ) * x = (d : ℝ) := by dsimp only [x]; field_simp [hn_pos.ne']
        have hnx2 : (3 / 10 : ℝ) * ((n : ℝ) * x ^ 2) ≥ 18 / 25 := by
          have h5n : (2 : ℝ) * (n : ℝ) < 5 * (d : ℝ) := by exact_mod_cast (by omega : 2 * n < 5 * d)
          have hd6R : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
          have hmul : (n : ℝ) * x ^ 2 = (d : ℝ) ^ 2 / (n : ℝ) := by
            dsimp only [x]; field_simp [hn_pos.ne']
          rw [hmul, ge_iff_le]
          have hdiv : (2 : ℝ) * (d : ℝ) / 5 ≤ (d : ℝ) ^ 2 / (n : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hn_pos]; nlinarith
          nlinarith
        have hlog2 : Real.log 2 < 18 / 25 := by linarith [Real.log_two_lt_d9]
        have hmul_log : (n : ℝ) * Real.log (1 + x) ≤ (n : ℝ) * (x - 3 / 10 * x ^ 2) :=
          mul_le_mul_of_nonneg_left hlogx hn_pos.le
        linarith
      have hxd_pos : 0 < x ^ d := pow_pos hx0 d
      have hdiv : 2 * ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) ≤
          Real.exp (d : ℝ) / x ^ d := by
        rw [le_div_iff₀ hxd_pos]
        calc 2 * ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ) * x ^ d
            = 2 * (x ^ d * ((∑ k ∈ Finset.range (d + 1), n.choose k : ℕ) : ℝ)) := by ring
          _ ≤ 2 * (1 + x) ^ n := by linarith
          _ ≤ Real.exp (d : ℝ) := h2x
      have hrhs : Real.exp (d : ℝ) / x ^ d = (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
        rw [show Real.exp (d : ℝ) = Real.exp 1 ^ d by rw [← Real.exp_nat_mul, mul_one], ← div_pow]
        congr 1; dsimp only [x]; field_simp [hd_pos.ne', hn_pos.ne']
      rwa [hrhs] at hdiv
  · -- Remaining 24 small pairs `d ∈ {3, 4, 5}` and `d ≤ n < 3 d`
    have hpow_mono : ((2.718 : ℝ) * (n : ℝ) / (d : ℝ)) ^ d ≤
        (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
      refine pow_le_pow_left₀ (by positivity) ?_ d
      gcongr
    refine le_trans ?_ hpow_mono
    have hd_range : d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases hd_range with rfl | rfl | rfl
    · have : n < 9 := by omega
      interval_cases n <;> norm_num [Finset.sum_range_succ, Nat.choose]
    · have : n < 12 := by omega
      interval_cases n <;> norm_num [Finset.sum_range_succ, Nat.choose]
    · have : n < 15 := by omega
      interval_cases n <;> norm_num [Finset.sum_range_succ, Nat.choose]

/-! ### Centered Layer-Cake Identity and Expected Uniform Deviation -/

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_finsetSum s fun i hi ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hf i hi)

/-- Centered layer-cake identity: for $0 \le y \le M$,
$y - M / 2 = \frac{1}{2} \int_0^M (\mathbf{1}_{t < y} - \mathbf{1}_{t \ge y})\,dt$. -/
private lemma sub_half_eq_half_integral_sign {y M : ℝ} (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    y - M / 2 = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..M, (if t < y then (1 : ℝ) else -1) := by
  have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ y := by
    rw [ae_iff]; simp
  have h1 : IntervalIntegrable (fun t : ℝ ↦ if t < y then (1 : ℝ) else -1) volume 0 y := by
    exact (intervalIntegrable_const (c := (1 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr
        (by
          filter_upwards [hae_ne] with t ht hmem
          rw [Set.uIoc_of_le hy0] at hmem
          have hlt : t < y := lt_of_le_of_ne hmem.2 ht
          exact (ite_eq_left_iff.mpr fun h ↦ (h hlt).elim).symm))
  have h2 : IntervalIntegrable (fun t : ℝ ↦ if t < y then (1 : ℝ) else -1) volume y M := by
    exact (intervalIntegrable_const (c := (-1 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Filter.Eventually.of_forall fun t hmem ↦ by
          rw [Set.uIoc_of_le hyM] at hmem
          exact (ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr hmem.1.le) h).elim).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hint1 : ∫ t in (0 : ℝ)..y, (if t < y then (1 : ℝ) else -1) = y := by
    have hcongr : ∫ t in (0 : ℝ)..y, (if t < y then (1 : ℝ) else -1) =
        ∫ _t in (0 : ℝ)..y, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_ne] with t ht hmem
      rw [Set.uIoc_of_le hy0] at hmem
      exact ite_eq_left_iff.mpr fun h ↦ (h (lt_of_le_of_ne hmem.2 ht)).elim
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have hint2 : ∫ t in y..M, (if t < y then (1 : ℝ) else -1) = -(M - y) := by
    have hcongr : ∫ t in y..M, (if t < y then (1 : ℝ) else -1) =
        ∫ _t in y..M, (-1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall fun t hmem ↦ ?_
      rw [Set.uIoc_of_le hyM] at hmem
      exact ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr hmem.1.le) h).elim
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hint1, hint2]
  ring

/-- Pointwise empirical Rademacher bound via centered layer-cake, Massart's lemma, and the
factor-2 Sauer–Shelah inequality. -/
private lemma rademacher_centered_le {Z : Type*} {d n : ℕ} {M : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hn3 : 3 ≤ n) (hM : 0 ≤ M)
    {𝒢 : Set (Z → ℝ)} (hPdim : epseudoDim 𝒢 ≤ d)
    {seq : ℕ → Z → ℝ} (hseq_mem : ∀ k, seq k ∈ 𝒢)
    (hseq_bdd : ∀ k z, 0 ≤ seq k z ∧ seq k z ≤ M) (S : Fin n → Z) :
    (𝔼 σ : Fin n → Bool,
      ⨆ k : ℕ, 2 * |((n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (S i) - M / 2))|) ≤
      M * Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let sgn : ℕ → Fin n → ℝ → ℝ := fun k i t ↦ if t < seq k (S i) then (1 : ℝ) else -1
  let G : (Fin n → Bool) → ℝ → ℝ := fun σ t ↦
    ⨆ k : ℕ, |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn k i t|
  have hG_bdd : ∀ σ t, 0 ≤ G σ t ∧ G σ t ≤ 1 := by
    intro σ t
    have hterm : ∀ k, |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn k i t| ≤ 1 := fun k ↦ by
      rw [abs_mul, abs_inv, abs_of_pos hn_pos]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, signVal (σ i) * sgn k i t|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |signVal (σ i) * sgn k i t| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_signVal, one_mul]
            dsimp only [sgn]; split_ifs <;> norm_num
        _ = 1 := by simp [hn_pos.ne']
    have hbddA : BddAbove (Set.range fun k : ℕ ↦
        |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn k i t|) :=
      ⟨1, by rintro _ ⟨k, rfl⟩; exact hterm k⟩
    exact ⟨(abs_nonneg _).trans (le_ciSup hbddA 0), ciSup_le hterm⟩
  have hG_meas : ∀ σ, Measurable (G σ) := fun σ ↦ by
    refine measurable_ciSup_nat_real (M := 1) (fun k ↦ ?_) (fun k _ ↦ abs_nonneg _) (fun k t ↦ ?_)
    · refine continuous_abs.measurable.comp (Measurable.const_mul ?_ _)
      refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.const_mul ?_ _
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    · have hterm := hG_bdd σ t
      have hbddA : BddAbove (Set.range fun j : ℕ ↦
          |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn j i t|) :=
        ⟨1, by
          rintro _ ⟨j, rfl⟩
          dsimp only
          rw [abs_mul, abs_inv, abs_of_pos hn_pos]
          calc (n : ℝ)⁻¹ * |∑ i : Fin n, signVal (σ i) * sgn j i t|
              ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |signVal (σ i) * sgn j i t| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ = 1 := by
                have hs : ∑ i : Fin n, |signVal (σ i) * sgn j i t| = (n : ℝ) := by
                  calc ∑ i : Fin n, |signVal (σ i) * sgn j i t|
                      = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
                          rw [abs_mul, abs_signVal,
                            one_mul]; dsimp only [sgn]; split_ifs <;> norm_num
                    _ = (n : ℝ) := by simp
                rw [hs, inv_mul_cancel₀ hn_pos.ne']⟩
      exact (le_ciSup hbddA k).trans hterm.2
  have hG_int : ∀ σ, IntervalIntegrable (G σ) volume 0 M := fun σ ↦ by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (hG_meas σ).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (hG_bdd σ t).1, Real.norm_eq_abs, abs_one]
      exact (hG_bdd σ t).2
  -- Step 1: For each `σ`, bound `⨆ k, 2 * |...| ≤ ∫ t in 0..M, G σ t`
  have hstep1 : ∀ σ : Fin n → Bool,
      (⨆ k : ℕ, 2 * |((n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (S i) - M / 2))|) ≤
        ∫ t in (0 : ℝ)..M, G σ t := by
    intro σ
    refine ciSup_le fun k ↦ ?_
    have hint_k : ∀ i : Fin n,
        IntervalIntegrable (fun t ↦ signVal (σ i) * sgn k i t) volume 0 M := fun i ↦ by
      refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ?_ ?_
      · exact (Measurable.const_mul
          (Measurable.ite (measurableSet_lt measurable_id measurable_const)
            measurable_const measurable_const) _).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun t ↦ by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_signVal, one_mul, Real.norm_eq_abs, abs_one]
          dsimp only [sgn]; split_ifs <;> norm_num
    have hlin : (n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (S i) - M / 2) =
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..M, ((n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn k i t) := by
      have hsub : ∀ i : Fin n, signVal (σ i) * (seq k (S i) - M / 2) =
          (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..M, signVal (σ i) * sgn k i t := fun i ↦ by
        rw [sub_half_eq_half_integral_sign (hseq_bdd k (S i)).1 (hseq_bdd k (S i)).2,
          intervalIntegral.integral_const_mul]
        ring
      simp_rw [hsub, ← Finset.mul_sum,
        ← intervalIntegral_finset_sum Finset.univ hM (fun i _ ↦ hint_k i),
        intervalIntegral.integral_const_mul]
      ring
    rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      show (2 : ℝ) * (1 / 2 * |∫ t in (0 : ℝ)..M,
        ((n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn k i t)|) =
        |∫ t in (0 : ℝ)..M, ((n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn k i t)| by ring]
    have habs_int : IntervalIntegrable
        (fun t ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn k i t|) volume 0 M := by
      have hfun : (fun t ↦ ∑ i : Fin n, signVal (σ i) * sgn k i t) =
          ∑ i : Fin n, fun t ↦ signVal (σ i) * sgn k i t :=
        funext fun t ↦ (Finset.sum_apply t Finset.univ (fun i t ↦ signVal (σ i) * sgn k i t)).symm
      have hsum : IntervalIntegrable (fun t ↦ ∑ i : Fin n,
        signVal (σ i) * sgn k i t) volume 0 M := by
        rw [hfun]; exact IntervalIntegrable.sum Finset.univ (fun i _ ↦ hint_k i)
      exact (hsum.const_mul _).abs
    calc |∫ t in (0 : ℝ)..M, ((n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn k i t)|
        ≤ ∫ t in (0 : ℝ)..M, |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn k i t| :=
          intervalIntegral.abs_integral_le_integral_abs hM
      _ ≤ ∫ t in (0 : ℝ)..M, G σ t := by
          refine intervalIntegral.integral_mono_on hM habs_int (hG_int σ) fun t _ ↦ ?_
          have hbddA : BddAbove (Set.range fun j : ℕ ↦
              |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn j i t|) :=
            ⟨1, by
              rintro _ ⟨j, rfl⟩
              dsimp only
              rw [abs_mul, abs_inv, abs_of_pos hn_pos]
              have hs : ∑ i : Fin n, |signVal (σ i) * sgn j i t| = (n : ℝ) := by
                calc ∑ i : Fin n, |signVal (σ i) * sgn j i t|
                    = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
                        rw [abs_mul, abs_signVal, one_mul]; dsimp only [sgn]; split_ifs <;> norm_num
                  _ = (n : ℝ) := by simp
              calc (n : ℝ)⁻¹ * |∑ i : Fin n, signVal (σ i) * sgn j i t|
                  ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |signVal (σ i) * sgn j i t| :=
                    mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
                _ = 1 := by rw [hs, inv_mul_cancel₀ hn_pos.ne']⟩
          exact le_ciSup hbddA k
  -- Step 2: For every `t : ℝ`, Massart + factor-2 Sauer–Shelah bounds `𝔼 σ, G σ t`
  have hstep2 : ∀ t : ℝ, (𝔼 σ : Fin n → Bool, G σ t) ≤
      Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
    intro t
    let V : Finset (Fin n → Bool) :=
      Finset.univ.filter fun u : Fin n → Bool ↦ ∃ k : ℕ, ∀ i, u i = decide (t < seq k (S i))
    let W : Finset ((Fin n → Bool) × Bool) := V ×ˢ Finset.univ
    let a : W → Fin n → ℝ := fun w i ↦ signVal w.1.2 * (if w.1.1 i then (1 : ℝ) else -1)
    have ha_bdd : ∀ (w : W) (i : Fin n), |a w i| ≤ 1 := fun w i ↦ by
      dsimp only [a]; rw [abs_mul, abs_signVal, one_mul]; split_ifs <;> norm_num
    have hV_ne : V.Nonempty :=
      ⟨fun i ↦ decide (t < seq 0 (S i)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, fun _ ↦ rfl⟩⟩
    have hW_pos : 0 < W.card := by
      rw [Finset.card_product]
      exact Nat.mul_pos hV_ne.card_pos (by simp)
    have hG_le_rad : ∀ σ : Fin n → Bool,
        G σ t ≤ ⨆ w : W, 𝔼 i : Fin n, signVal (σ i) * a w i := by
      intro σ
      have hbddW : BddAbove (Set.range fun w : W ↦ 𝔼 i : Fin n, signVal (σ i) * a w i) :=
        Cslib.BitString.bddAbove_range_expect_signVal_mul a ha_bdd σ
      refine ciSup_le fun k ↦ ?_
      let u : Fin n → Bool := fun i ↦ decide (t < seq k (S i))
      have huV : u ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, fun _ ↦ rfl⟩
      have hsum_eq : ∀ b : Bool,
          𝔼 i : Fin n, signVal (σ i) * a ⟨(u, b), Finset.mem_product.mpr ⟨huV,
            Finset.mem_univ b⟩⟩ i =
            signVal b * ((n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn k i t) := by
        intro b
        rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_eq_inv_mul, Finset.mul_sum,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hif : (if u i then (1 : ℝ) else -1) = sgn k i t := by
          simp [u, sgn]
        dsimp only [a]; rw [hif]; ring
      by_cases hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * sgn k i t
      · rw [abs_of_nonneg hnn]
        have h1 := hsum_eq false
        rw [signVal_false, one_mul] at h1
        rw [← h1]
        exact le_ciSup hbddW ⟨(u, false), Finset.mem_product.mpr ⟨huV, Finset.mem_univ _⟩⟩
      · push Not at hnn
        rw [abs_of_neg hnn]
        have h1 := hsum_eq true
        rw [signVal_true, neg_one_mul] at h1
        rw [← h1]
        exact le_ciSup hbddW ⟨(u, true), Finset.mem_product.mpr ⟨huV, Finset.mem_univ _⟩⟩
    have hV_le : V.card ≤ ∑ j ∈ Finset.range (d + 1), n.choose j := by
      let x : Fin n → Z × ℝ := fun i ↦ (S i, t)
      have hsub : (V : Set (Fin n → Bool)) ⊆ restriction (thresholdConceptClass 𝒢) x := by
        intro u hu
        obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
        refine mem_restriction.mpr ⟨fun p ↦ decide (p.2 < seq k p.1),
          mem_thresholdConceptClass.mpr ⟨seq k, hseq_mem k, fun _ ↦ by simp⟩, fun i ↦ ?_⟩
        exact (hk i).symm
      have hPdim' : evcDim (thresholdConceptClass 𝒢) ≤ d := by
        rwa [← epseudoDim_eq_evcDim]
      calc V.card = (V : Set (Fin n → Bool)).ncard := (Set.ncard_coe_finset V).symm
        _ ≤ (restriction (thresholdConceptClass 𝒢) x).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ growthFunction (thresholdConceptClass 𝒢) n :=
            ncard_restriction_le_growthFunction _ x
        _ ≤ ∑ j ∈ Finset.range (d + 1), n.choose j :=
            growthFunction_le_sum_choose
              (fun U hU ↦ Nat.cast_le.mp (hU.card_le_evcDim.trans hPdim')) n
    have hW_card : (Fintype.card W : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
      have h1 : Fintype.card W = 2 * V.card := by
        rw [Fintype.card_coe, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
      rw [h1, Nat.cast_mul, Nat.cast_ofNat]
      have h2 : (V.card : ℝ) ≤ ((∑ j ∈ Finset.range (d + 1), n.choose j : ℕ) : ℝ) := by
        exact_mod_cast hV_le
      exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans
        (two_mul_sum_choose_le_exp_div_pow hd hdn hn3)
    have hlog_le : Real.log (Fintype.card W : ℝ) ≤
        (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) := by
      have hW_posR : (0 : ℝ) < (Fintype.card W : ℝ) := by
        rw [Fintype.card_coe]; exact Nat.cast_pos.mpr hW_pos
      calc Real.log (Fintype.card W : ℝ)
          ≤ Real.log ((Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d) :=
            Real.log_le_log hW_posR hW_card
        _ = (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) := Real.log_pow _ d
    calc (𝔼 σ : Fin n → Bool, G σ t)
        ≤ 𝔼 σ : Fin n → Bool, ⨆ w : W, 𝔼 i : Fin n, signVal (σ i) * a w i :=
          Finset.expect_le_expect fun σ _ ↦ hG_le_rad σ
      _ = rademacherAverage a := (rademacherAverage_def a).symm
      _ ≤ 1 * Real.sqrt (2 * Real.log (Fintype.card W : ℝ) / (n : ℝ)) :=
          rademacherAverage_le_mul_sqrt a zero_le_one ha_bdd
      _ ≤ Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
          rw [one_mul]
          refine Real.sqrt_le_sqrt ?_
          rw [mul_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
            hn_pos.le
  -- Step 3: Swap the finite average `𝔼 σ` with `∫ t in 0..M`
  calc (𝔼 σ : Fin n → Bool,
          ⨆ k : ℕ, 2 * |((n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (S i) - M / 2))|)
      ≤ 𝔼 σ : Fin n → Bool, ∫ t in (0 : ℝ)..M, G σ t :=
        Finset.expect_le_expect fun σ _ ↦ hstep1 σ
    _ = ∫ t in (0 : ℝ)..M, (𝔼 σ : Fin n → Bool, G σ t) := by
        simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
        rw [← intervalIntegral_finset_sum Finset.univ hM (fun σ _ ↦ hG_int σ),
          intervalIntegral.integral_const_mul]
    _ ≤ ∫ _t in (0 : ℝ)..M,
          Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
        have hint_avg : IntervalIntegrable (fun t ↦ 𝔼 σ : Fin n → Bool, G σ t) volume 0 M := by
          simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
          have hfun : (fun t ↦ ∑ σ : Fin n → Bool, G σ t) = ∑ σ : Fin n → Bool, G σ :=
            funext fun t ↦ (Finset.sum_apply t _ _).symm
          have hsum : IntervalIntegrable (fun t ↦ ∑ σ : Fin n → Bool, G σ t) volume 0 M := by
            rw [hfun]; exact IntervalIntegrable.sum Finset.univ (fun σ _ ↦ hG_int σ)
          exact hsum.const_mul _
        exact intervalIntegral.integral_mono_on hM hint_avg intervalIntegrable_const
          fun t _ ↦ hstep2 t
    _ = M * Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-! ### Theorem `thm:pdim_uc` (Mohri et al. 2018, Thm. 11.8) -/

/-- **Theorem `thm:pdim_uc` (Uniform deviation for bounded losses via pseudo-dimension,
Mohri et al. 2018, Thm. 11.8)**:
Let $\mathcal{G}$ be a countably pointwise-dense class of measurable loss functions
$\ell : Z \to [0, M]$ on a probability space $(Z, P)$ with $\mathrm{Pdim}(\mathcal{G}) \le d$
and $1 \le d \le n$. Then for every $\delta \in (0, 1)$, with probability at least $1 - \delta$
over $n$ i.i.d. samples $Z_1, \dots, Z_n \sim P$,
$$
\forall \ell \in \mathcal{G}, \qquad
\left|\mathbb{E}[\ell(Z)] - \frac{1}{n} \sum_{i=1}^n \ell(Z_i)\right|
\le M \sqrt{\frac{2 d \ln(e n / d)}{n}} + M \sqrt{\frac{\ln(1/\delta)}{2n}}.
$$ -/
theorem uniform_deviation_of_pdim {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P]
    {𝒢 : Set (Z → ℝ)} {M δ : ℝ} {d n : ℕ}
    (hM : 0 ≤ M) (hd : 1 ≤ d) (hdn : d ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmeas : ∀ ℓ ∈ 𝒢, Measurable ℓ)
    (hbdd : ∀ ℓ ∈ 𝒢, ∀ z, 0 ≤ ℓ z ∧ ℓ z ≤ M)
    (hdense : CountablyPointwiseDense 𝒢)
    (hPdim : epseudoDim 𝒢 ≤ d) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {S : Fin n → Z |
        ∀ ℓ ∈ 𝒢,
          |(∫ z, ℓ z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (S i))| ≤
            M * Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) +
            M * Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  classical
  let μn : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ P
  let radTerm : ℝ :=
    M * Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ))
  let tailTerm : ℝ := M * Real.sqrt (Real.log (1 / δ) / (2 * (n : ℝ)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have htail_nn : 0 ≤ tailTerm := mul_nonneg hM (Real.sqrt_nonneg _)
  by_cases hM0 : M = 0
  · subst hM0
    have hall : {S : Fin n → Z | ∀ ℓ ∈ 𝒢,
        |(∫ z, ℓ z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (S i))| ≤ radTerm + tailTerm} = Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro ℓ hℓ
      have hℓ0 : ℓ = 0 := funext fun z ↦ le_antisymm (hbdd ℓ hℓ z).2 (hbdd ℓ hℓ z).1
      simp [hℓ0, radTerm, tailTerm]
    rw [hall, probReal_univ]
    linarith
  have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  -- First handle the 3 tiny sample-size pairs `(d, n) ∈ {(1,1), (1,2), (2,2)}`, where `M ≤ radTerm`
  by_cases hn3 : n < 3
  · have hM_le_rad : M ≤ radTerm := by
      have hge1 : 1 ≤
        Real.sqrt (2 * (d : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (d : ℝ)) / (n : ℝ)) := by
        rw [Real.le_sqrt zero_le_one (by
          have h1 : (1 : ℝ) ≤ Real.exp 1 * (n : ℝ) / (d : ℝ) := by
            rw [one_le_div hd_pos]
            have : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
            have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            nlinarith
          have := Real.log_nonneg h1
          positivity)]
        have hcase : (d = 1 ∧ n = 1) ∨ (d = 1 ∧ n = 2) ∨ (d = 2 ∧ n = 2) := by omega
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · norm_num [Real.log_exp]
        · rw [Nat.cast_one, Nat.cast_ofNat, div_one,
          Real.log_mul (Real.exp_pos 1).ne' (by norm_num),
            Real.log_exp]
          have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          linarith
        · norm_num [Real.log_exp]
      calc M = M * 1 := (mul_one M).symm
        _ ≤ radTerm := mul_le_mul_of_nonneg_left hge1 hM
    have hall : {S : Fin n → Z | ∀ ℓ ∈ 𝒢,
        |(∫ z, ℓ z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (S i))| ≤ radTerm + tailTerm} = Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro ℓ hℓ
      have hint_nn : 0 ≤ ∫ z, ℓ z ∂P := integral_nonneg fun z ↦ (hbdd ℓ hℓ z).1
      have hint_le : ∫ z, ℓ z ∂P ≤ M := by
        calc ∫ z, ℓ z ∂P ≤ ∫ _z, M ∂P :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun z ↦ (hbdd ℓ hℓ z).1)
                (integrable_const M) (Filter.Eventually.of_forall fun z ↦ (hbdd ℓ hℓ z).2)
          _ = M := by simp
      have hemp_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (S i) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (hbdd ℓ hℓ (S i)).1)
      have hemp_le : (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (S i) ≤ M := by
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (S i)
            ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, M :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hbdd ℓ hℓ (S i)).2)
                (by positivity)
          _ = M := by simp [hn_pos.ne']
      have habs : |(∫ z, ℓ z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (S i))| ≤ M := by
        rw [abs_le]; constructor <;> linarith
      linarith
    rw [hall, probReal_univ]
    linarith
  push Not at hn3
  -- General case `n ≥ 3`: enumerate countable pointwise-dense subclass `𝒟 ⊆ 𝒢`
  obtain ⟨𝒟, h𝒟_sub, h𝒟_cnt, h𝒟_ne, h𝒟_dense⟩ := hdense
  obtain ⟨seq, hseq_range⟩ := h𝒟_cnt.exists_eq_range h𝒟_ne
  have hseq_mem : ∀ k, seq k ∈ 𝒢 := fun k ↦ h𝒟_sub (hseq_range ▸ Set.mem_range_self k)
  have hseq_meas : ∀ k, Measurable (seq k) := fun k ↦ hmeas _ (hseq_mem k)
  have hseq_bdd : ∀ k z, 0 ≤ seq k z ∧ seq k z ≤ M := fun k z ↦ hbdd _ (hseq_mem k) z
  have hseq_int : ∀ k, Integrable (seq k) P := fun k ↦
    Integrable.of_bound (hseq_meas k).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hseq_bdd k z).1]; exact (hseq_bdd k z).2)
  -- Empirical process supremum `Φ(S) = ⨆ k, |E[seq k] - Ê_S[seq k]|`
  let Φ : (Fin n → Z) → ℝ := fun S ↦
    ⨆ k : ℕ, |(∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, seq k (S i))|
  have hdev_bdd : ∀ (k : ℕ) (S : Fin n → Z),
      |(∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, seq k (S i))| ≤ M := by
    intro k S
    have h1 : 0 ≤ ∫ z, seq k z ∂P := integral_nonneg fun z ↦ (hseq_bdd k z).1
    have h2 : ∫ z, seq k z ∂P ≤ M := by
      calc ∫ z, seq k z ∂P ≤ ∫ _z, M ∂P :=
            integral_mono (hseq_int k) (integrable_const M) fun z ↦ (hseq_bdd k z).2
        _ = M := by simp
    have h3 : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, seq k (S i) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (hseq_bdd k (S i)).1)
    have h4 : (n : ℝ)⁻¹ * ∑ i : Fin n, seq k (S i) ≤ M := by
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, seq k (S i)
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hseq_bdd k (S i)).2)
              (by positivity)
        _ = M := by simp [hn_pos.ne']
    rw [abs_le]; constructor <;> linarith
  have hΦ_bdd : ∀ S, 0 ≤ Φ S ∧ Φ S ≤ M := fun S ↦ by
    have hbddA : BddAbove (Set.range fun k : ℕ ↦
        |(∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, seq k (S i))|) :=
      ⟨M, by rintro _ ⟨k, rfl⟩; exact hdev_bdd k S⟩
    exact ⟨(abs_nonneg _).trans (le_ciSup hbddA 0), ciSup_le fun k ↦ hdev_bdd k S⟩
  have hΦ_meas : Measurable Φ := by
    refine measurable_ciSup_nat_real (M := M) (fun k ↦ ?_) (fun _ _ ↦ abs_nonneg _) hdev_bdd
    refine continuous_abs.measurable.comp (measurable_const.sub ?_)
    refine Measurable.const_mul ?_ _
    exact Finset.measurable_sum Finset.univ fun i _ ↦ (hseq_meas k).comp (measurable_pi_apply i)
  have hΦ_int : Integrable Φ μn :=
    Integrable.of_bound hΦ_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun S ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_bdd S).1]; exact (hΦ_bdd S).2)
  -- `Φ S` upper-bounds every `ℓ ∈ 𝒢` by dominated convergence
  have hΦ_ge_all : ∀ S, ∀ ℓ ∈ 𝒢,
      |(∫ z, ℓ z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (S i))| ≤ Φ S := by
    intro S ℓ hℓ
    obtain ⟨u, hu𝒟, hu_lim⟩ := h𝒟_dense ℓ hℓ
    have hu_int_lim : Tendsto (fun m ↦ ∫ z, u m z ∂P) atTop (𝓝 (∫ z, ℓ z ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) ?_ (integrable_const M) ?_ ?_
      · intro m; exact (hmeas _ (h𝒟_sub (hu𝒟 m))).aestronglyMeasurable
      · intro m; exact Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hbdd _ (h𝒟_sub (hu𝒟 m)) z).1]
          exact (hbdd _ (h𝒟_sub (hu𝒟 m)) z).2
      · exact Filter.Eventually.of_forall hu_lim
    have hu_emp_lim : Tendsto (fun m ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, u m (S i)) atTop
        (𝓝 ((n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (S i))) := by
      have hsum_cont : Continuous (fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i) := by fun_prop
      have hvec : Tendsto (fun m (i : Fin n) ↦ u m (S i)) atTop (𝓝 fun i ↦ ℓ (S i)) :=
        tendsto_pi_nhds.mpr fun i ↦ hu_lim (S i)
      exact (hsum_cont.continuousAt.tendsto.comp hvec).const_mul _
    have hu_abs_lim : Tendsto (fun m ↦ |(∫ z, u m z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, u m (S i))|)
        atTop (𝓝 (|(∫ z, ℓ z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (S i))|)) :=
      (hu_int_lim.sub hu_emp_lim).abs
    have hbddA : BddAbove (Set.range fun k : ℕ ↦
        |(∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, seq k (S i))|) :=
      ⟨M, by rintro _ ⟨k, rfl⟩; exact hdev_bdd k S⟩
    refine le_of_tendsto hu_abs_lim (Filter.Eventually.of_forall fun m ↦ ?_)
    obtain ⟨k, hk⟩ := hseq_range ▸ hu𝒟 m
    rw [← hk]
    exact le_ciSup hbddA k
  -- Symmetrization: `∫ S, Φ S ∂μn ≤ radTerm`
  have hEΦ_le : (∫ S, Φ S ∂μn) ≤ radTerm := by
    let ψ : (Fin n → Z) × (Fin n → Z) → ℝ := fun p ↦
      ⨆ k : ℕ, |(n : ℝ)⁻¹ * ∑ i : Fin n, ((seq k (p.2 i) - M / 2) - (seq k (p.1 i) - M / 2))|
    have hψ_term_bdd : ∀ k (p : (Fin n → Z) × (Fin n → Z)),
        |(n : ℝ)⁻¹ * ∑ i : Fin n, ((seq k (p.2 i) - M / 2) - (seq k (p.1 i) - M / 2))| ≤ M := by
      intro k p
      rw [abs_mul, abs_inv, abs_of_pos hn_pos]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((seq k (p.2 i) - M / 2) - (seq k (p.1 i) - M / 2))|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |(seq k (p.2 i) - M / 2) - (seq k (p.1 i) - M / 2)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, M := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            have h1 := hseq_bdd k (p.1 i)
            have h2 := hseq_bdd k (p.2 i)
            rw [abs_le]; constructor <;> linarith
        _ = M := by simp [hn_pos.ne']
    have hψ_bdd : ∀ p, 0 ≤ ψ p ∧ ψ p ≤ M := fun p ↦ by
      have hbddA : BddAbove (Set.range fun k : ℕ ↦
          |(n : ℝ)⁻¹ * ∑ i : Fin n, ((seq k (p.2 i) - M / 2) - (seq k (p.1 i) - M / 2))|) :=
        ⟨M, by rintro _ ⟨k, rfl⟩; exact hψ_term_bdd k p⟩
      exact ⟨(abs_nonneg _).trans (le_ciSup hbddA 0), ciSup_le fun k ↦ hψ_term_bdd k p⟩
    have hψ_meas : Measurable ψ := by
      refine measurable_ciSup_nat_real (M := M) (fun k ↦ ?_) (fun _ _ ↦ abs_nonneg _) hψ_term_bdd
      refine continuous_abs.measurable.comp (Measurable.const_mul ?_ _)
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hm2 : Measurable (fun p : (Fin n → Z) × (Fin n → Z) ↦ seq k (p.2 i) - M / 2) :=
        ((hseq_meas k).comp ((measurable_pi_apply i).comp measurable_snd)).sub measurable_const
      have hm1 : Measurable (fun p : (Fin n → Z) × (Fin n → Z) ↦ seq k (p.1 i) - M / 2) :=
        ((hseq_meas k).comp ((measurable_pi_apply i).comp measurable_fst)).sub measurable_const
      exact hm2.sub hm1
    have hψ_int : Integrable ψ (μn.prod μn) :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hψ_bdd p).1]; exact (hψ_bdd p).2)
    -- Step A: Jensen inequality `Φ S ≤ ∫ S', ψ (S, S') ∂μn`
    have hjensen : ∀ S, Φ S ≤ ∫ S', ψ (S, S') ∂μn := by
      intro S
      have hψS_meas : Measurable (fun S' : Fin n → Z ↦ ψ (S, S')) :=
        hψ_meas.comp (measurable_const.prodMk measurable_id)
      have hψS_int : Integrable (fun S' ↦ ψ (S, S')) μn :=
        Integrable.of_bound hψS_meas.aestronglyMeasurable M
          (Filter.Eventually.of_forall fun S' ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hψ_bdd (S, S')).1]; exact (hψ_bdd (S, S')).2)
      refine ciSup_le fun k ↦ ?_
      have hcenter_eq : (∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, seq k (S i)) =
          ∫ S', ((n : ℝ)⁻¹ * ∑ i : Fin n, ((seq k (S' i) - M / 2) - (seq k (S i) -
            M / 2))) ∂μn := by
        have hint_coord : ∀ i : Fin n, Integrable (fun S' : Fin n → Z ↦ seq k (S' i)) μn := fun i ↦
          Integrable.of_bound ((hseq_meas k).comp (measurable_pi_apply i)).aestronglyMeasurable M
            (Filter.Eventually.of_forall fun S' ↦ by
              rw [Real.norm_eq_abs,
                abs_of_nonneg (hseq_bdd k (S' i)).1]; exact (hseq_bdd k (S' i)).2)
        have hmean_coord : ∀ i : Fin n, (∫ S', seq k (S' i) ∂μn) = ∫ z, seq k z ∂P := fun i ↦ by
          have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
          rw [← hmp.map_eq,
            integral_map hmp.measurable.aemeasurable (hseq_meas k).aestronglyMeasurable]
        have hsub_simp : ∀ S' : Fin n → Z,
            (n : ℝ)⁻¹ * ∑ i : Fin n, ((seq k (S' i) - M / 2) - (seq k (S i) - M / 2)) =
              ((n : ℝ)⁻¹ * ∑ i : Fin n, seq k (S' i)) - ((n : ℝ)⁻¹ * ∑ i : Fin n, seq k (S i)) := by
          intro S'; simp_rw [sub_sub_sub_cancel_right, Finset.sum_sub_distrib, mul_sub]
        simp_rw [hsub_simp]
        rw [integral_sub ((integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i).const_mul _)
            (integrable_const _),
          integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hint_coord i)]
        simp_rw [hmean_coord]
        simp [hn_pos.ne']
      rw [hcenter_eq]
      have hf_meas : Measurable (fun S' : Fin n → Z ↦
          |(n : ℝ)⁻¹ * ∑ i : Fin n, ((seq k (S' i) - M / 2) - (seq k (S i) - M / 2))|) := by
        refine continuous_abs.measurable.comp (Measurable.const_mul
          (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _)
        exact (((hseq_meas k).comp (measurable_pi_apply i)).sub measurable_const).sub
          measurable_const
      have hf_int : Integrable
          (fun S' ↦ |(n : ℝ)⁻¹ * ∑ i : Fin n, ((seq k (S' i) - M / 2) - (seq k (S i) -
            M / 2))|) μn :=
        Integrable.of_bound hf_meas.aestronglyMeasurable M
          (Filter.Eventually.of_forall fun S' ↦ by
            rw [Real.norm_eq_abs, abs_abs]; exact hψ_term_bdd k (S, S'))
      calc |∫ S', ((n : ℝ)⁻¹ * ∑ i : Fin n, ((seq k (S' i) - M / 2) - (seq k (S i) - M / 2))) ∂μn|
          ≤ ∫ S', |(n : ℝ)⁻¹ * ∑ i : Fin n, ((seq k (S' i) - M / 2) - (seq k (S i) - M / 2))| ∂μn :=
            abs_integral_le_integral_abs
        _ ≤ ∫ S', ψ (S, S') ∂μn := by
            refine integral_mono hf_int hψS_int fun S' ↦ ?_
            have hbddA : BddAbove (Set.range fun j : ℕ ↦
                |(n : ℝ)⁻¹ * ∑ i : Fin n, ((seq j (S' i) - M / 2) - (seq j (S i) - M / 2))|) :=
              ⟨M, by rintro _ ⟨j, rfl⟩; exact hψ_term_bdd j (S, S')⟩
            exact le_ciSup hbddA k
    -- Step B: Sign-flip invariance via `measurePreserving_swapSamples`
    let ψσ : (Fin n → Bool) → (Fin n → Z) × (Fin n → Z) → ℝ := fun σ p ↦
      ⨆ k : ℕ, |(n : ℝ)⁻¹ * ∑ i : Fin n,
        signVal (σ i) * ((seq k (p.2 i) - M / 2) - (seq k (p.1 i) - M / 2))|
    have hswap_eq : ∀ σ p, ψ (swapSamples σ p) = ψσ σ p := by
      intro σ p
      dsimp only [ψ, ψσ]
      congr 1; funext k; congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fst_swapSamples_apply, snd_swapSamples_apply]
      cases hσ : σ i
      · simp [signVal_false]
      · simp [signVal_true]
    have hint_swap : ∀ σ, (∫ p, ψ p ∂(μn.prod μn)) = ∫ p, ψσ σ p ∂(μn.prod μn) := by
      intro σ
      have hmp := measurePreserving_swapSamples P σ
      have h1 : ∫ p, ψ (swapSamples σ p) ∂(μn.prod μn) = ∫ p, ψ p ∂(μn.prod μn) := by
        calc ∫ p, ψ (swapSamples σ p) ∂(μn.prod μn)
            = ∫ p, ψ p ∂(Measure.map (swapSamples σ) (μn.prod μn)) :=
              (integral_map hmp.measurable.aemeasurable hψ_meas.aestronglyMeasurable).symm
          _ = ∫ p, ψ p ∂(μn.prod μn) := by rw [hmp.map_eq]
      rw [← h1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ hswap_eq σ p)
    -- Step C: Triangle inequality splitting `S` and `S'`
    let R_fun : (Fin n → Bool) → (Fin n → Z) → ℝ := fun σ S ↦
      ⨆ k : ℕ, 2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (S i) - M / 2)|
    have hR_bdd : ∀ σ S, 0 ≤ R_fun σ S ∧ R_fun σ S ≤ M := by
      intro σ S
      have htk : ∀ k, 2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (S i) - M / 2)| ≤ M := by
        intro k
        rw [abs_mul, abs_inv, abs_of_pos hn_pos]
        calc 2 * ((n : ℝ)⁻¹ * |∑ i : Fin n, signVal (σ i) * (seq k (S i) - M / 2)|)
            ≤ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, |signVal (σ i) * (seq k (S i) - M / 2)|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
                (by norm_num)
          _ ≤ 2 * ((n : ℝ)⁻¹ * ∑ _i : Fin n, M / 2) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)) (by norm_num)
              rw [abs_mul, abs_signVal, one_mul, abs_le]
              have := hseq_bdd k (S i); constructor <;> linarith
          _ = M := by simp [hn_pos.ne']; ring
      have hbddA : BddAbove (Set.range fun k : ℕ ↦
          2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (S i) - M / 2)|) :=
        ⟨M, by rintro _ ⟨k, rfl⟩; exact htk k⟩
      exact ⟨(mul_nonneg (by norm_num) (abs_nonneg _)).trans (le_ciSup hbddA 0), ciSup_le htk⟩
    have hR_meas : ∀ σ, Measurable (R_fun σ) := fun σ ↦ by
      refine measurable_ciSup_nat_real (M :=
        M) (fun k ↦ ?_) (fun _ _ ↦ by positivity) (fun k S ↦ ?_)
      · refine Measurable.const_mul (continuous_abs.measurable.comp (Measurable.const_mul ?_ _)) _
        refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.const_mul ?_ _
        exact ((hseq_meas k).comp (measurable_pi_apply i)).sub measurable_const
      · have htk := (hR_bdd σ S).2
        have hbddA : BddAbove (Set.range fun j : ℕ ↦
            2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq j (S i) - M / 2)|) :=
          ⟨M, by
            rintro _ ⟨j, rfl⟩
            dsimp only
            rw [abs_mul, abs_inv, abs_of_pos hn_pos]
            calc 2 * ((n : ℝ)⁻¹ * |∑ i : Fin n, signVal (σ i) * (seq j (S i) - M / 2)|)
                ≤ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, |signVal (σ i) * (seq j (S i) - M / 2)|) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
                    (by norm_num)
              _ ≤ 2 * ((n : ℝ)⁻¹ * ∑ _i : Fin n, M / 2) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)) (by norm_num)
                  rw [abs_mul, abs_signVal, one_mul, abs_le]
                  have := hseq_bdd j (S i); constructor <;> linarith
              _ = M := by simp [hn_pos.ne']; ring⟩
        exact (le_ciSup hbddA k).trans htk
    have hR_int : ∀ σ, Integrable (R_fun σ) μn := fun σ ↦
      Integrable.of_bound (hR_meas σ).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun S ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hR_bdd σ S).1]; exact (hR_bdd σ S).2)
    have hψσ_le : ∀ σ p, ψσ σ p ≤ (1 / 2 : ℝ) * (R_fun σ p.2 + R_fun σ p.1) := by
      intro σ p
      have hbdd1 : BddAbove (Set.range fun k : ℕ ↦
          2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (p.1 i) - M / 2)|) :=
        ⟨M, by
          rintro _ ⟨k, rfl⟩
          dsimp only
          rw [abs_mul, abs_inv, abs_of_pos hn_pos]
          calc 2 * ((n : ℝ)⁻¹ * |∑ i : Fin n, signVal (σ i) * (seq k (p.1 i) - M / 2)|)
              ≤ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, |signVal (σ i) * (seq k (p.1 i) - M / 2)|) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
                  (by norm_num)
            _ ≤ 2 * ((n : ℝ)⁻¹ * ∑ _i : Fin n, M / 2) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)) (by norm_num)
                rw [abs_mul, abs_signVal, one_mul, abs_le]
                have := hseq_bdd k (p.1 i); constructor <;> linarith
            _ = M := by simp [hn_pos.ne']; ring⟩
      have hbdd2 : BddAbove (Set.range fun k : ℕ ↦
          2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (p.2 i) - M / 2)|) :=
        ⟨M, by
          rintro _ ⟨k, rfl⟩
          dsimp only
          rw [abs_mul, abs_inv, abs_of_pos hn_pos]
          calc 2 * ((n : ℝ)⁻¹ * |∑ i : Fin n, signVal (σ i) * (seq k (p.2 i) - M / 2)|)
              ≤ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, |signVal (σ i) * (seq k (p.2 i) - M / 2)|) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
                  (by norm_num)
            _ ≤ 2 * ((n : ℝ)⁻¹ * ∑ _i : Fin n, M / 2) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)) (by norm_num)
                rw [abs_mul, abs_signVal, one_mul, abs_le]
                have := hseq_bdd k (p.2 i); constructor <;> linarith
            _ = M := by simp [hn_pos.ne']; ring⟩
      refine ciSup_le fun k ↦ ?_
      have hsplit : (n : ℝ)⁻¹ * ∑ i : Fin n,
            signVal (σ i) * ((seq k (p.2 i) - M / 2) - (seq k (p.1 i) - M / 2)) =
          ((n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (p.2 i) - M / 2)) -
            ((n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (p.1 i) - M / 2)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
      rw [hsplit]
      have htri := abs_sub
        ((n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (p.2 i) - M / 2))
        ((n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (p.1 i) - M / 2))
      have h1 : 2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (p.1 i) - M / 2)| ≤
          R_fun σ p.1 := le_ciSup hbdd1 k
      have h2 : 2 * |(n : ℝ)⁻¹ * ∑ i : Fin n, signVal (σ i) * (seq k (p.2 i) - M / 2)| ≤
          R_fun σ p.2 := le_ciSup hbdd2 k
      linarith
    have hψ_le_R : ∀ σ, (∫ p, ψ p ∂(μn.prod μn)) ≤ ∫ S, R_fun σ S ∂μn := by
      intro σ
      rw [hint_swap σ]
      have hmp := measurePreserving_swapSamples P σ
      have hψσ_int : Integrable (ψσ σ) (μn.prod μn) := by
        have hmeas_eq : ψσ σ = fun p ↦ ψ (swapSamples σ p) :=
          funext fun p ↦ (hswap_eq σ p).symm
        rw [hmeas_eq]
        exact Integrable.of_bound (hψ_meas.comp hmp.measurable).aestronglyMeasurable M
          (Filter.Eventually.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hψ_bdd _).1]; exact (hψ_bdd _).2)
      have hsum_int : Integrable (fun p : (Fin n → Z) × (Fin n → Z) ↦
          (1 / 2 : ℝ) * (R_fun σ p.2 + R_fun σ p.1)) (μn.prod μn) :=
        (((hR_int σ).comp_snd μn).add ((hR_int σ).comp_fst μn)).const_mul _
      calc (∫ p, ψσ σ p ∂(μn.prod μn))
          ≤ ∫ p, (1 / 2 : ℝ) * (R_fun σ p.2 + R_fun σ p.1) ∂(μn.prod μn) :=
            integral_mono hψσ_int hsum_int (hψσ_le σ)
        _ = (1 / 2 : ℝ) * ((∫ p, R_fun σ p.2 ∂(μn.prod μn)) +
          (∫ p, R_fun σ p.1 ∂(μn.prod μn))) := by
            rw [integral_const_mul, integral_add ((hR_int σ).comp_snd μn) ((hR_int σ).comp_fst μn)]
        _ = ∫ S, R_fun σ S ∂μn := by
            have h2 : ∫ p : (Fin n → Z) × (Fin n → Z), R_fun σ p.2 ∂(μn.prod μn) =
                ∫ S, R_fun σ S ∂μn := by
              rw [integral_prod _ ((hR_int σ).comp_snd μn)]; simp
            have h1 : ∫ p : (Fin n → Z) × (Fin n → Z), R_fun σ p.1 ∂(μn.prod μn) =
                ∫ S, R_fun σ S ∂μn := by
              rw [integral_prod _ ((hR_int σ).comp_fst μn)]; simp
            rw [h1, h2]; ring
    calc (∫ S, Φ S ∂μn)
        ≤ ∫ S, (∫ S', ψ (S, S') ∂μn) ∂μn :=
          integral_mono hΦ_int hψ_int.integral_prod_left hjensen
      _ = ∫ p, ψ p ∂(μn.prod μn) := (integral_prod ψ hψ_int).symm
      _ = 𝔼 _σ : Fin n → Bool, ∫ p, ψ p ∂(μn.prod μn) := by simp
      _ ≤ 𝔼 σ : Fin n → Bool, ∫ S, R_fun σ S ∂μn := Finset.expect_le_expect fun σ _ ↦ hψ_le_R σ
      _ = ∫ S, (𝔼 σ : Fin n → Bool, R_fun σ S) ∂μn := by
          simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
          rw [← integral_finsetSum Finset.univ (fun σ _ ↦ hR_int σ), integral_const_mul]
      _ ≤ ∫ _S, radTerm ∂μn := by
          have hint_E : Integrable (fun S ↦ 𝔼 σ : Fin n → Bool, R_fun σ S) μn := by
            simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
            exact (integrable_finsetSum Finset.univ fun σ _ ↦ hR_int σ).const_mul _
          exact integral_mono hint_E (integrable_const radTerm) fun S ↦
            rademacher_centered_le hd hdn hn3 hM hPdim hseq_mem hseq_bdd S
      _ = radTerm := by simp
  -- McDiarmid bounded-differences concentration for `Φ` (oscillation ≤ `M / n`)
  have hosc : ∀ (S : Fin n → Z) (i : Fin n) (b : Z),
      |Φ (Function.update S i b) - Φ S| ≤ M / (n : ℝ) := by
    intro S i b
    have hone : ∀ (S₁ S₂ : Fin n → Z), (∀ j, j ≠ i → S₁ j = S₂ j) →
        Φ S₁ - Φ S₂ ≤ M / (n : ℝ) := by
      intro S₁ S₂ heq
      have hbdd2 : BddAbove (Set.range fun k : ℕ ↦
          |(∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ j : Fin n, seq k (S₂ j))|) :=
        ⟨M, by rintro _ ⟨k, rfl⟩; exact hdev_bdd k S₂⟩
      have hle : Φ S₁ ≤ Φ S₂ + M / (n : ℝ) := by
        refine ciSup_le fun k ↦ ?_
        have hdiff_sum :
            ((n : ℝ)⁻¹ * ∑ j : Fin n, seq k (S₂ j)) - ((n : ℝ)⁻¹ * ∑ j : Fin n, seq k (S₁ j)) =
              (seq k (S₂ i) - seq k (S₁ i)) / (n : ℝ) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
          · rw [div_eq_inv_mul]
          · intro j _ hji; rw [heq j hji, sub_self]
          · intro hmem; exact (hmem (Finset.mem_univ i)).elim
        have hstep : |((∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ j : Fin n, seq k (S₁ j))) -
              ((∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ j : Fin n, seq k (S₂ j)))| ≤ M / (n : ℝ) := by
          have hsub_eq : ((∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ j : Fin n, seq k (S₁ j))) -
                ((∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ j : Fin n, seq k (S₂ j))) =
              (seq k (S₂ i) - seq k (S₁ i)) / (n : ℝ) := by
            linarith
          rw [hsub_eq, abs_div, abs_of_pos hn_pos]
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          have h1 := hseq_bdd k (S₁ i)
          have h2 := hseq_bdd k (S₂ i)
          rw [abs_le]; constructor <;> linarith
        have habs_tri := abs_sub_abs_le_abs_sub
          ((∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ j : Fin n, seq k (S₁ j)))
          ((∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ j : Fin n, seq k (S₂ j)))
        have hle2 : |(∫ z, seq k z ∂P) - ((n : ℝ)⁻¹ * ∑ j : Fin n, seq k (S₂ j))| ≤ Φ S₂ :=
          le_ciSup hbdd2 k
        linarith
      linarith
    have h1 := hone S (Function.update S i b) (fun j hj ↦ (Function.update_of_ne hj b S).symm)
    have h2 := hone (Function.update S i b) S (fun j hj ↦ Function.update_of_ne hj b S)
    rw [abs_le]
    exact ⟨by linarith, h2⟩
  have hsubg := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin
    (fun _ : Fin n ↦ P) Φ hΦ_meas (M / (n : ℝ)) hosc
  have htail : μn.real {S | tailTerm ≤ Φ S - ∫ y, Φ y ∂μn} ≤ δ := by
    have hmg := hsubg.measure_ge_le htail_nn
    refine hmg.trans_eq ?_
    have hvar_eq :
        ((((n : ℝ≥0) * ((M / (n : ℝ)).toNNReal / 2) ^ 2 : ℝ≥0) : ℝ)) = M ^ 2 / (4 * (n : ℝ)) := by
      simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_natCast,
        NNReal.coe_ofNat, Real.coe_toNNReal _ (div_nonneg hM hn_pos.le)]
      field_simp [hn_pos.ne']
      ring
    have hlog_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
    have hexp_arg : -tailTerm ^ 2 / (2 * ((((n : ℝ≥0) * ((M / (n : ℝ)).toNNReal / 2) ^ 2 :
          ℝ≥0) : ℝ))) = Real.log δ := by
      rw [hvar_eq]
      dsimp only [tailTerm]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity)),
        Real.log_div one_ne_zero hδ0.ne', Real.log_one, zero_sub]
      field_simp [hM_pos.ne', hn_pos.ne']
      ring
    rw [hexp_arg, Real.exp_log hδ0]
  -- Conclude `1 - δ ≤ μn.real {S | ∀ ℓ ∈ 𝒢, ...}`
  have hmeas_good : MeasurableSet {S : Fin n → Z | Φ S ≤ radTerm + tailTerm} :=
    measurableSet_le hΦ_meas measurable_const
  have hcompl_sub : {S : Fin n → Z | Φ S ≤ radTerm + tailTerm}ᶜ ⊆
      {S : Fin n → Z | tailTerm ≤ Φ S - ∫ y, Φ y ∂μn} := by
    intro S hS
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hS
    change tailTerm ≤ Φ S - ∫ y, Φ y ∂μn
    linarith
  have hgood_sub : {S : Fin n → Z | Φ S ≤ radTerm + tailTerm} ⊆
      {S : Fin n → Z | ∀ ℓ ∈ 𝒢,
        |(∫ z, ℓ z ∂P) - ((n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (S i))| ≤ radTerm + tailTerm} :=
    fun S hS ℓ hℓ ↦ (hΦ_ge_all S ℓ hℓ).trans hS
  have h1 : 1 - δ ≤ μn.real {S : Fin n → Z | Φ S ≤ radTerm + tailTerm} := by
    have hbad_le : μn.real {S : Fin n → Z | Φ S ≤ radTerm + tailTerm}ᶜ ≤ δ :=
      (measureReal_mono hcompl_sub).trans htail
    have hcompl_eq : μn.real {S : Fin n → Z | Φ S ≤ radTerm + tailTerm}ᶜ =
        1 - μn.real {S : Fin n → Z | Φ S ≤ radTerm + tailTerm} := by
      rw [Measure.real, prob_compl_eq_one_sub hmeas_good,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      rfl
    linarith
  exact h1.trans (measureReal_mono hgood_sub)

/-! ### Domain Sharpness Witness at $d = 0$ -/

/-- Counterexample witnessing why `thm:pdim_uc` requires $1 \le d \le n$: for $d = 0$, $n = 1$,
$M = 1$, $\delta = 7/10$, a singleton class on `Bool` with fair Bernoulli($1/2$) law has
$\mathrm{Pdim}(\mathcal{G}) = 0$, yet every single sample incurs deviation $1/2 >
\sqrt{\ln(10/7)/2}$, so the uniform-deviation event has probability $0 < 1 - \delta = 3/10$. -/
theorem not_uniform_deviation_of_pdim_zero :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (𝒢 : Set (Bool → ℝ)),
      (∀ ℓ ∈ 𝒢, Measurable ℓ) ∧
      (∀ ℓ ∈ 𝒢, ∀ z, 0 ≤ ℓ z ∧ ℓ z ≤ 1) ∧
      CountablyPointwiseDense 𝒢 ∧
      epseudoDim 𝒢 ≤ (0 : ℕ) ∧
      (Measure.pi fun _ : Fin 1 ↦ P).real
        {S : Fin 1 → Bool |
          ∀ ℓ ∈ 𝒢,
            |(∫ z, ℓ z ∂P) - ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ℓ (S i))| ≤
              1 * Real.sqrt (2 * (0 : ℝ) * Real.log (Real.exp 1 * (1 : ℝ) / (0 : ℝ)) / (1 : ℝ)) +
              1 * Real.sqrt (Real.log (1 / (7 / 10 : ℝ)) / (2 * (1 : ℝ)))} <
        1 - (7 / 10 : ℝ) := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  let ℓ₀ : Bool → ℝ := fun b ↦ if b then 1 else 0
  let 𝒢 : Set (Bool → ℝ) := {ℓ₀}
  refine ⟨P, hP_prob, 𝒢, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ; subst hℓ; exact measurable_of_finite _
  · intro ℓ hℓ z; subst hℓ; cases z <;> simp [ℓ₀]
  · refine ⟨𝒢, Subset.rfl, Set.countable_singleton ℓ₀, Set.singleton_nonempty ℓ₀, fun ℓ hℓ ↦ ?_⟩
    exact ⟨fun _ ↦ ℓ, fun _ ↦ hℓ, fun _ ↦ tendsto_const_nhds⟩
  · rw [epseudoDim_eq_evcDim, evcDim_le_iff]
    intro W hW
    by_contra hlt
    push Not at hlt
    have hpos : 0 < W.card := by exact_mod_cast hlt
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hpos
    obtain ⟨c₁, hc₁_mem, h1⟩ :=
      hW {p₀} (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hp₀))
    obtain ⟨ℓ₁, hℓ₁, hc₁⟩ := mem_thresholdConceptClass.mp hc₁_mem
    obtain ⟨c₂, hc₂_mem, h2⟩ := hW ∅ (Set.empty_subset _)
    obtain ⟨ℓ₂, hℓ₂, hc₂⟩ := mem_thresholdConceptClass.mp hc₂_mem
    have h12 : ℓ₁ = ℓ₂ := (Set.mem_singleton_iff.mp hℓ₁).trans (Set.mem_singleton_iff.mp hℓ₂).symm
    have ht1 : c₁ p₀ = true := (h1.symm ▸ Set.mem_singleton p₀).1
    have ht2 : c₂ p₀ = true := (hc₂ p₀).mpr (h12 ▸ (hc₁ p₀).mp ht1)
    exact (h2 ▸ ⟨ht2, Finset.mem_coe.mpr hp₀⟩ : p₀ ∈ (∅ : Set _))
  · have hint : ∫ z, ℓ₀ z ∂P = 1 / 2 := by
      have hdirac_int : ∀ b : Bool, Integrable ℓ₀ ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦ by
        have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := ⟨by simp⟩
        exact Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun z ↦ by cases z <;> simp [ℓ₀])
      rw [show P = (1 / 2 : ℝ≥0∞) • Measure.dirac true +
            (1 / 2 : ℝ≥0∞) • Measure.dirac false from rfl,
        integral_add_measure (hdirac_int true) (hdirac_int false),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [ℓ₀]
    have hrhs_lt : Real.sqrt (Real.log (1 / (7 / 10 : ℝ)) / 2) < 1 / 2 := by
      have hlog : Real.log (1 / (7 / 10 : ℝ)) ≤ 3 / 7 := by
        have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (7 / 10 : ℝ))
        linarith
      have hsq : Real.log (1 / (7 / 10 : ℝ)) / 2 < (1 / 2 : ℝ) ^ 2 := by linarith
      rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) hsq
    have hempty : {S : Fin 1 → Bool |
        ∀ ℓ ∈ 𝒢, |(∫ z, ℓ z ∂P) - ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ℓ (S i))| ≤
          1 * Real.sqrt (2 * (0 : ℝ) * Real.log (Real.exp 1 * (1 : ℝ) / (0 : ℝ)) / (1 : ℝ)) +
          1 * Real.sqrt (Real.log (1 / (7 / 10 : ℝ)) / (2 * (1 : ℝ)))} = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hS
      have h0 := hS ℓ₀ (Set.mem_singleton ℓ₀)
      rw [hint] at h0
      simp only [inv_one, one_mul, Fin.sum_univ_one, mul_zero, zero_mul, zero_div, Real.sqrt_zero,
        zero_add, mul_one] at h0
      have hdev : |(1 / 2 : ℝ) - ℓ₀ (S 0)| = 1 / 2 := by
        cases S 0 <;> norm_num [ℓ₀]
      rw [hdev] at h0
      linarith
    rw [hempty, measureReal_empty]
    norm_num

end Papers.arxiv_2604_25631
