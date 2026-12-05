module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Muñiz Subiñas, Alejandro Mata Ali,
   Jorge Martínez Martín, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Quantum-inspired Tensor Network for QUBO, QUDO and Tensor QUDO Problems with k-neighbors",
   arXiv:2603.28065, https://arxiv.org/abs/2603.28065. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2603_28065.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Exactness of MeLoCoToN Extraction in the Imaginary-Time Limit

Formalizes the imaginary-time limit extraction theory of Sections 2.3, 3.1.1, and 3.4
of `arXiv:2603.28065`:

* Rescaled Boltzmann convergence for arbitrary finite subsets of configurations;
* Convergence of normalized marginals `ω̃^r_j(τ)` to the uniform distribution on global
  minimizers, and strict eventual argmax recovery under a unique global minimizer
  (`main.tex:270-272, 368-370`);
* Binary bit extraction via the Heaviside step function `lim_{τ→∞} H(Ω_{r,b}(τ))`
  (`main.tex:214, 373-375`);
* Exactness of iterative sequential conditioning (`main.tex:209, 272`) even in the presence
  of degenerate global minima;
* Concrete counterexamples documenting the unnormalized limit placement in `main.tex:369`
  and the necessity of uniqueness or sequential conditioning in `main.tex:367-374`.
-/

public section

namespace Papers.arxiv_2603_28065

open scoped BigOperators Topology
open Filter

/-! ### Global Minimality Predicates -/

/-- `x` is a global minimizer of the discrete cost function `C`. -/
def IsGlobalMin {n d : ℕ} (C : Config n d → ℝ) (x : Config n d) : Prop :=
  ∀ y : Config n d, C x ≤ C y

/-- Characterization of `IsGlobalMin`. -/
theorem isGlobalMin_iff {n d : ℕ} {C : Config n d → ℝ} {x : Config n d} :
    IsGlobalMin C x ↔ ∀ y : Config n d, C x ≤ C y := by rfl

/-- `x` is the unique global minimizer of `C`. -/
def IsUniqueGlobalMin {n d : ℕ} (C : Config n d → ℝ) (x : Config n d) : Prop :=
  ∀ y : Config n d, y ≠ x → C x < C y

/-- Characterization of `IsUniqueGlobalMin`. -/
theorem isUniqueGlobalMin_iff {n d : ℕ} {C : Config n d → ℝ} {x : Config n d} :
    IsUniqueGlobalMin C x ↔ ∀ y : Config n d, y ≠ x → C x < C y := by rfl

/-- A unique global minimizer is in particular a global minimizer. -/
theorem IsUniqueGlobalMin.isGlobalMin {n d : ℕ} {C : Config n d → ℝ} {x : Config n d}
    (h : IsUniqueGlobalMin C x) : IsGlobalMin C x := by
  intro y
  by_cases hy : y = x
  · subst hy; exact le_rfl
  · exact le_of_lt (h y hy)

/-- Every finite discrete cost function on a nonempty domain (`d > 0`) attains a global
minimum. -/
theorem exists_isGlobalMin {n d : ℕ} [NeZero d] (C : Config n d → ℝ) :
    ∃ x : Config n d, IsGlobalMin C x := by
  have hne : (Finset.univ : Finset (Config n d)).Nonempty := ⟨fun _ ↦ 0, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ C hne
  exact ⟨x, fun y ↦ hx y (Finset.mem_univ y)⟩

/-! ### Rescaled Boltzmann Convergence -/

private theorem tendsto_exp_neg_mul_pos {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun τ : ℝ ↦ Real.exp (-τ * δ)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun τ : ℝ ↦ -τ * δ) atTop atBot := by
    have hmul : Tendsto (fun τ : ℝ ↦ τ * (-δ)) atTop atBot :=
      Filter.Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_id
    simpa [mul_neg, neg_mul] using hmul
  exact Real.tendsto_exp_atBot.comp hneg

/-- Master rescaling convergence lemma: if `c` is a lower bound for `C` on a finite set `S`
of configurations, then `e^{τ c} ∑_{x ∈ S} e^{-τ C(x)}` converges to the number of elements
of `S` attaining cost `c`. -/
theorem tendsto_rescaled_boltzmann_sum {n d : ℕ} (C : Config n d → ℝ) (S : Finset (Config n d))
    (c : ℝ) (hc : ∀ x ∈ S, c ≤ C x) :
    Tendsto (fun τ : ℝ ↦ Real.exp (τ * c) * ∑ x ∈ S, Real.exp (-τ * C x)) atTop
      (𝓝 ((S.filter (fun x ↦ C x = c)).card : ℝ)) := by
  have hrewrite : ∀ τ : ℝ,
      Real.exp (τ * c) * ∑ x ∈ S, Real.exp (-τ * C x) =
        ∑ x ∈ S, Real.exp (-τ * (C x - c)) := by
    intro τ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hrewrite]
  have hcard : ((S.filter (fun x ↦ C x = c)).card : ℝ) =
      ∑ x ∈ S, if C x = c then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [hcard]
  have hpoint : ∀ x ∈ S,
      Tendsto (fun τ : ℝ ↦ Real.exp (-τ * (C x - c))) atTop
        (𝓝 (if C x = c then (1 : ℝ) else 0)) := by
    intro x hx
    by_cases hEq : C x = c
    · simp only [hEq, sub_self, mul_zero, Real.exp_zero, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hEq, ↓reduceIte]
      have hpos : 0 < C x - c := sub_pos.mpr (lt_of_le_of_ne (hc x hx) (Ne.symm hEq))
      exact tendsto_exp_neg_mul_pos hpos
  classical
  have hind : ∀ (T : Finset (Config n d)),
      (∀ x ∈ T, Tendsto (fun τ : ℝ ↦ Real.exp (-τ * (C x - c))) atTop
        (𝓝 (if C x = c then (1 : ℝ) else 0))) →
      Tendsto (fun τ : ℝ ↦ ∑ x ∈ T, Real.exp (-τ * (C x - c))) atTop
        (𝓝 (∑ x ∈ T, if C x = c then (1 : ℝ) else 0)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hT
      simp only [Finset.sum_insert ha]
      exact (hT a (Finset.mem_insert_self a s)).add
        (ih fun x hx ↦ hT x (Finset.mem_insert_of_mem hx))
  exact hind S hpoint

/-- Rescaled convergence of the marginal weight `ω^r_j(τ)` (`main.tex:270, 368`). -/
theorem tendsto_rescaled_marginalWeight {n d : ℕ} {C : Config n d → ℝ} {x₀ : Config n d}
    (hx₀ : IsGlobalMin C x₀) (r : Fin n) (j : Fin d) :
    Tendsto (fun τ : ℝ ↦ Real.exp (τ * C x₀) * marginalWeight C τ r j) atTop
      (𝓝 (((Finset.univ.filter (fun x : Config n d ↦ x r = j ∧ C x = C x₀)).card : ℝ))) := by
  have h := tendsto_rescaled_boltzmann_sum C
    (Finset.univ.filter (fun x : Config n d ↦ x r = j)) (C x₀) (fun x _ ↦ hx₀ x)
  have hfilt :
      (Finset.univ.filter (fun x : Config n d ↦ x r = j)).filter (fun x ↦ C x = C x₀) =
        Finset.univ.filter (fun x : Config n d ↦ x r = j ∧ C x = C x₀) := by
    ext x
    simp
  rw [hfilt] at h
  simpa [marginalWeight_eq_sum] using h

/-- Rescaled convergence of the partition function `Z(τ)`. -/
theorem tendsto_rescaled_partitionFunction {n d : ℕ} {C : Config n d → ℝ} {x₀ : Config n d}
    (hx₀ : IsGlobalMin C x₀) :
    Tendsto (fun τ : ℝ ↦ Real.exp (τ * C x₀) * partitionFunction C τ) atTop
      (𝓝 (((Finset.univ.filter (fun x : Config n d ↦ C x = C x₀)).card : ℝ))) := by
  have h := tendsto_rescaled_boltzmann_sum C Finset.univ (C x₀) (fun x _ ↦ hx₀ x)
  simpa [partitionFunction_eq_sum] using h

/-- Convergence of the normalized marginal `ω̃^r_j(τ) = ω^r_j(τ) / Z(τ)` to the fraction of
global minimizers with `x_r = j` (`main.tex:270-272, 369`). -/
theorem tendsto_normalizedMarginalWeight {n d : ℕ} {C : Config n d → ℝ} {x₀ : Config n d}
    (hx₀ : IsGlobalMin C x₀) (r : Fin n) (j : Fin d) :
    Tendsto (fun τ : ℝ ↦ normalizedMarginalWeight C τ r j) atTop
      (𝓝 (((Finset.univ.filter (fun x : Config n d ↦ x r = j ∧ C x = C x₀)).card : ℝ) /
        ((Finset.univ.filter (fun x : Config n d ↦ C x = C x₀)).card : ℝ))) := by
  have hnum := tendsto_rescaled_marginalWeight hx₀ r j
  have hden := tendsto_rescaled_partitionFunction hx₀
  have hne : ((Finset.univ.filter (fun x : Config n d ↦ C x = C x₀)).card : ℝ) ≠ 0 := by
    have hpos : 0 < (Finset.univ.filter (fun x : Config n d ↦ C x = C x₀)).card :=
      Finset.card_pos.mpr ⟨x₀, by simp⟩
    exact Nat.cast_ne_zero.mpr (ne_of_gt hpos)
  have hdiv := hnum.div hden hne
  refine hdiv.congr fun τ ↦ ?_
  simp only [Pi.div_apply, normalizedMarginalWeight_eq,
    mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))]

/-- Under a unique global minimizer `x*`, the normalized marginal `ω̃^r_j(τ)` converges to
`δ_{j, x*_r}` (`main.tex:369`, normalized repair). -/
theorem tendsto_normalizedMarginalWeight_of_unique_min {n d : ℕ} {C : Config n d → ℝ}
    {xStar : Config n d} (huniq : IsUniqueGlobalMin C xStar) (r : Fin n) (j : Fin d) :
    Tendsto (fun τ : ℝ ↦ normalizedMarginalWeight C τ r j) atTop
      (𝓝 (if j = xStar r then 1 else 0)) := by
  have hmain := tendsto_normalizedMarginalWeight huniq.isGlobalMin r j
  have hden : Finset.univ.filter (fun x : Config n d ↦ C x = C xStar) = {xStar} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hEq ↦ ?_, fun h ↦ h ▸ rfl⟩
    by_contra hne
    exact absurd hEq (ne_of_gt (huniq x hne))
  have hnum : Finset.univ.filter (fun x : Config n d ↦ x r = j ∧ C x = C xStar) =
      if j = xStar r then {xStar} else ∅ := by
    ext x
    by_cases hj : j = xStar r
    · subst hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, Finset.mem_singleton]
      refine ⟨fun ⟨_, hEq⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
      by_contra hne
      exact absurd hEq (ne_of_gt (huniq x hne))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj, ↓reduceIte,
        Finset.notMem_empty, iff_false, not_and]
      intro hxr hEq
      have hx : x = xStar := by
        by_contra hne
        exact absurd hEq (ne_of_gt (huniq x hne))
      exact hj (hxr.symm.trans (congrArg (fun f : Config n d ↦ f r) hx))
  rw [hden, hnum] at hmain
  by_cases hj : j = xStar r
  · simpa [hj] using hmain
  · simpa [hj] using hmain

/-! ### Exact Argmax and Heaviside Extraction in the Large-`τ` Limit -/

/-- Exactness of argmax extraction (`main.tex:272, 369` with `lim` outside `argmax`):
when `x*` is the unique global minimizer of `C`, for all sufficiently large `τ`, `x*_r` is
the strict unique maximizer of `ω^r(τ)`. -/
theorem marginalWeight_eventually_strict_max_of_unique_min {n d : ℕ} {C : Config n d → ℝ}
    {xStar : Config n d} (huniq : IsUniqueGlobalMin C xStar) (r : Fin n) :
    ∀ᶠ τ : ℝ in atTop, ∀ j : Fin d, j ≠ xStar r →
      marginalWeight C τ r j < marginalWeight C τ r (xStar r) := by
  have h1 : ∀ᶠ τ : ℝ in atTop, (1 / 2 : ℝ) < normalizedMarginalWeight C τ r (xStar r) := by
    have ht := tendsto_normalizedMarginalWeight_of_unique_min huniq r (xStar r)
    simp only [↓reduceIte] at ht
    exact ht.eventually (Ioi_mem_nhds (by norm_num))
  have hother : ∀ j : Fin d, j ≠ xStar r →
      ∀ᶠ τ : ℝ in atTop, normalizedMarginalWeight C τ r j < (1 / 2 : ℝ) := by
    intro j hj
    have ht := tendsto_normalizedMarginalWeight_of_unique_min huniq r j
    simp only [hj, ↓reduceIte] at ht
    exact ht.eventually (Iio_mem_nhds (by norm_num))
  have hall : ∀ᶠ τ : ℝ in atTop, ∀ j : Fin d, j ≠ xStar r →
      normalizedMarginalWeight C τ r j < (1 / 2 : ℝ) :=
    Filter.eventually_all.mpr fun j ↦ by
      by_cases hj : j = xStar r
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hj h
      · exact (hother j hj).mono fun _ h _ ↦ h
  have : NeZero d := ⟨by intro hd; exact Fin.elim0 (hd ▸ xStar r)⟩
  filter_upwards [h1, hall] with τ hτ1 hτother j hj
  have hlt : normalizedMarginalWeight C τ r j < normalizedMarginalWeight C τ r (xStar r) :=
    lt_trans (hτother j hj) hτ1
  rw [normalizedMarginalWeight_eq, normalizedMarginalWeight_eq] at hlt
  exact (div_lt_div_iff_of_pos_right (partitionFunction_pos C τ)).mp hlt

/-- Without uniqueness, for all sufficiently large `τ`, every maximizer `j` of `ω^r(τ)`
extends to some global minimizer of `C`. -/
theorem marginalWeight_eventually_max_attains_globalMin {n d : ℕ} [NeZero d]
    (C : Config n d → ℝ) (r : Fin n) :
    ∀ᶠ τ : ℝ in atTop, ∀ j : Fin d,
      (∀ j' : Fin d, marginalWeight C τ r j' ≤ marginalWeight C τ r j) →
      ∃ x : Config n d, x r = j ∧ IsGlobalMin C x := by
  obtain ⟨x₀, hx₀⟩ := exists_isGlobalMin C
  have hpos : 0 < (Finset.univ.filter (fun x : Config n d ↦ x r = x₀ r ∧ C x = C x₀)).card :=
    Finset.card_pos.mpr ⟨x₀, by simp⟩
  have hgood : ∀ᶠ τ : ℝ in atTop,
      (1 / 2 : ℝ) < Real.exp (τ * C x₀) * marginalWeight C τ r (x₀ r) := by
    have ht := tendsto_rescaled_marginalWeight hx₀ r (x₀ r)
    have hge : (1 : ℝ) ≤
        ((Finset.univ.filter (fun x : Config n d ↦ x r = x₀ r ∧ C x = C x₀)).card : ℝ) := by
      exact_mod_cast hpos
    exact ht.eventually (Ioi_mem_nhds (by linarith))
  have hbad : ∀ j : Fin d, (¬ ∃ x : Config n d, x r = j ∧ IsGlobalMin C x) →
      ∀ᶠ τ : ℝ in atTop, Real.exp (τ * C x₀) * marginalWeight C τ r j < (1 / 2 : ℝ) := by
    intro j hj
    have ht := tendsto_rescaled_marginalWeight hx₀ r j
    have hempty : Finset.univ.filter (fun x : Config n d ↦ x r = j ∧ C x = C x₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ ⟨hxr, hEq⟩
      exact hj ⟨x, hxr, fun y ↦ hEq ▸ hx₀ y⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero] at ht
    exact ht.eventually (Iio_mem_nhds (by norm_num))
  have hall : ∀ᶠ τ : ℝ in atTop, ∀ j : Fin d,
      (¬ ∃ x : Config n d, x r = j ∧ IsGlobalMin C x) →
      Real.exp (τ * C x₀) * marginalWeight C τ r j < (1 / 2 : ℝ) :=
    Filter.eventually_all.mpr fun j ↦ by
      by_cases hj : ∃ x : Config n d, x r = j ∧ IsGlobalMin C x
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hj h
      · exact (hbad j hj).mono fun _ h _ ↦ h
  filter_upwards [hgood, hall] with τ hτgood hτbad j hmax
  by_contra hnot
  have hle := hmax (x₀ r)
  have hmul : Real.exp (τ * C x₀) * marginalWeight C τ r (x₀ r) ≤
      Real.exp (τ * C x₀) * marginalWeight C τ r j :=
    mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))
  linarith [hτbad j hnot]

/-- Exactness of binary extraction via the Heaviside step function (`main.tex:214, 373-375`):
if `x*` is the unique global minimizer of `C`, then for every variable `r` and every bit
position `b`, `H(Ω_{r,b}(τ))` is eventually equal to the `b`-th bit of `x*_r`. -/
theorem eventually_heaviside_bitContraction_of_unique_min {n d : ℕ} {C : Config n d → ℝ}
    {xStar : Config n d} (huniq : IsUniqueGlobalMin C xStar) (r : Fin n) (b : ℕ) :
    ∀ᶠ τ : ℝ in atTop, heaviside (bitContraction C τ r b) = bitVal (xStar r) b := by
  have htrue := tendsto_rescaled_boltzmann_sum C
    (Finset.univ.filter (fun x : Config n d ↦ (x r).val.testBit b = true))
    (C xStar) (fun x _ ↦ huniq.isGlobalMin x)
  have hfalse := tendsto_rescaled_boltzmann_sum C
    (Finset.univ.filter (fun x : Config n d ↦ (x r).val.testBit b = false))
    (C xStar) (fun x _ ↦ huniq.isGlobalMin x)
  have hsub := htrue.sub hfalse
  have hrewrite : ∀ τ : ℝ,
      Real.exp (τ * C xStar) *
          (∑ x ∈ Finset.univ.filter (fun x : Config n d ↦ (x r).val.testBit b = true),
            Real.exp (-τ * C x)) -
        Real.exp (τ * C xStar) *
          (∑ x ∈ Finset.univ.filter (fun x : Config n d ↦ (x r).val.testBit b = false),
            Real.exp (-τ * C x)) =
      Real.exp (τ * C xStar) * bitContraction C τ r b := by
    intro τ
    rw [bitContraction_eq_sub, mul_sub]
  simp_rw [hrewrite] at hsub
  have hcard : ∀ v : Bool,
      ((Finset.univ.filter (fun x : Config n d ↦ (x r).val.testBit b = v)).filter
        (fun x ↦ C x = C xStar)).card =
      if (xStar r).val.testBit b = v then 1 else 0 := by
    intro v
    have hfilt :
        (Finset.univ.filter (fun x : Config n d ↦ (x r).val.testBit b = v)).filter
          (fun x ↦ C x = C xStar) =
        if (xStar r).val.testBit b = v then {xStar} else ∅ := by
      ext x
      by_cases hv : (xStar r).val.testBit b = v
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv, ↓reduceIte,
          Finset.mem_singleton]
        refine ⟨fun ⟨_, hEq⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hv, rfl⟩⟩
        by_contra hne
        exact absurd hEq (ne_of_gt (huniq x hne))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv, ↓reduceIte,
          Finset.notMem_empty, iff_false, not_and]
        intro hbit hEq
        have hx : x = xStar := by
          by_contra hne
          exact absurd hEq (ne_of_gt (huniq x hne))
        exact hv (hx ▸ hbit)
    rw [hfilt]
    split_ifs <;> simp
  rw [hcard true, hcard false] at hsub
  cases hb : (xStar r).val.testBit b
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_sub] at hsub
    have hev : ∀ᶠ τ : ℝ in atTop, Real.exp (τ * C xStar) * bitContraction C τ r b < 0 :=
      hsub.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hev] with τ hτ
    have hneg : bitContraction C τ r b ≤ 0 := by
      have hnot : ¬(Real.exp (τ * C xStar) < 0 ∧ 0 < bitContraction C τ r b) :=
        fun ⟨h1, _⟩ ↦ not_lt.mpr (le_of_lt (Real.exp_pos _)) h1
      exact le_of_lt ((mul_neg_iff.mp hτ).resolve_right hnot).2
    rw [heaviside_of_nonpos hneg, bitVal_eq, hb]
    simp
  · simp only [hb, ↓reduceIte, Bool.true_eq_false, Nat.cast_one, Nat.cast_zero, sub_zero] at hsub
    have hev : ∀ᶠ τ : ℝ in atTop, 0 < Real.exp (τ * C xStar) * bitContraction C τ r b :=
      hsub.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hev] with τ hτ
    have hpos : 0 < bitContraction C τ r b :=
      pos_of_mul_pos_right hτ (le_of_lt (Real.exp_pos _))
    rw [heaviside_of_pos hpos, bitVal_eq, hb]
    simp

/-- Limit form of Eqs. (11) and (21) (`main.tex:214, 373`):
`lim_{τ → ∞} H(Ω_{r,b}(τ)) = bit_b(x*_r)` under a unique global minimizer `x*`. -/
theorem tendsto_heaviside_bitContraction_of_unique_min {n d : ℕ} {C : Config n d → ℝ}
    {xStar : Config n d} (huniq : IsUniqueGlobalMin C xStar) (r : Fin n) (b : ℕ) :
    Tendsto (fun τ : ℝ ↦ heaviside (bitContraction C τ r b)) atTop
      (𝓝 (bitVal (xStar r) b)) :=
  tendsto_const_nhds.congr'
    ((eventually_heaviside_bitContraction_of_unique_min huniq r b).mono fun _ h ↦ h.symm)

/-- QUBO specialization of Eq. (11) (`main.tex:214`): for `d = 2`, the `0`-th bit recovers
`x*_r` directly. -/
theorem tendsto_heaviside_qubo_of_unique_min {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {xStar : Config n 2} (huniq : IsUniqueGlobalMin (quboCost Q) xStar) (r : Fin n) :
    Tendsto (fun τ : ℝ ↦ heaviside (bitContraction (quboCost Q) τ r 0)) atTop
      (𝓝 ((xStar r : ℕ) : ℝ)) := by
  have h := tendsto_heaviside_bitContraction_of_unique_min huniq r 0
  have hbit : bitVal (xStar r) 0 = ((xStar r : ℕ) : ℝ) := by
    rw [bitVal_eq]
    generalize xStar r = a
    fin_cases a <;> norm_num
  rwa [hbit] at h

/-! ### Exactness of Iterative Sequential Conditioning under Arbitrary Degeneracy -/

private theorem condMarginalWeight_eventually_preserves_opt {n d : ℕ}
    (C : Config n d → ℝ) {m : ℕ} (hm : m < n) (pref : Fin m → Fin d) :
    ∀ᶠ τ : ℝ in atTop,
      (∃ x : Config n d,
          (∀ i : Fin m, x ⟨i.val, lt_trans i.isLt hm⟩ = pref i) ∧ IsGlobalMin C x) →
      ∀ j : Fin d,
        (∀ j' : Fin d, condMarginalWeight C τ hm pref j' ≤ condMarginalWeight C τ hm pref j) →
        ∃ x : Config n d,
          (∀ i : Fin m, x ⟨i.val, lt_trans i.isLt hm⟩ = pref i) ∧
            x ⟨m, hm⟩ = j ∧ IsGlobalMin C x := by
  by_cases hex : ∃ x : Config n d,
      (∀ i : Fin m, x ⟨i.val, lt_trans i.isLt hm⟩ = pref i) ∧ IsGlobalMin C x
  · obtain ⟨x₀, hx₀pref, hx₀min⟩ := hex
    let S (j : Fin d) : Finset (Config n d) :=
      Finset.univ.filter (fun x : Config n d ↦
        (∀ i : Fin m, x ⟨i.val, lt_trans i.isLt hm⟩ = pref i) ∧ x ⟨m, hm⟩ = j)
    have hgood : ∀ᶠ τ : ℝ in atTop,
        (1 / 2 : ℝ) < Real.exp (τ * C x₀) * condMarginalWeight C τ hm pref (x₀ ⟨m, hm⟩) := by
      have ht := tendsto_rescaled_boltzmann_sum C (S (x₀ ⟨m, hm⟩)) (C x₀) (fun x _ ↦ hx₀min x)
      have hpos : 0 < ((S (x₀ ⟨m, hm⟩)).filter (fun x ↦ C x = C x₀)).card :=
        Finset.card_pos.mpr ⟨x₀, by simp [S, hx₀pref]⟩
      have hge : (1 : ℝ) ≤ (((S (x₀ ⟨m, hm⟩)).filter (fun x ↦ C x = C x₀)).card : ℝ) := by
        exact_mod_cast hpos
      have hgt := ht.eventually (Ioi_mem_nhds (a := (1 / 2 : ℝ)) (by linarith))
      simpa [S, condMarginalWeight_eq_sum] using hgt
    have hbad : ∀ j : Fin d,
        (¬ ∃ x : Config n d,
          (∀ i : Fin m, x ⟨i.val, lt_trans i.isLt hm⟩ = pref i) ∧
            x ⟨m, hm⟩ = j ∧ IsGlobalMin C x) →
        ∀ᶠ τ : ℝ in atTop,
          Real.exp (τ * C x₀) * condMarginalWeight C τ hm pref j < (1 / 2 : ℝ) := by
      intro j hj
      have ht := tendsto_rescaled_boltzmann_sum C (S j) (C x₀) (fun x _ ↦ hx₀min x)
      have hempty : (S j).filter (fun x ↦ C x = C x₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hxS hEq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS
        exact hj ⟨x, hxS.1, hxS.2, fun y ↦ hEq ▸ hx₀min y⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero] at ht
      have hlt : ∀ᶠ τ : ℝ in atTop,
          Real.exp (τ * C x₀) * ∑ x ∈ S j, Real.exp (-τ * C x) < (1 / 2 : ℝ) :=
        ht.eventually (Iio_mem_nhds (by norm_num))
      simpa [S, condMarginalWeight_eq_sum] using hlt
    have hall : ∀ᶠ τ : ℝ in atTop, ∀ j : Fin d,
        (¬ ∃ x : Config n d,
          (∀ i : Fin m, x ⟨i.val, lt_trans i.isLt hm⟩ = pref i) ∧
            x ⟨m, hm⟩ = j ∧ IsGlobalMin C x) →
        Real.exp (τ * C x₀) * condMarginalWeight C τ hm pref j < (1 / 2 : ℝ) :=
      Filter.eventually_all.mpr fun j ↦ by
        by_cases hj : ∃ x : Config n d,
            (∀ i : Fin m, x ⟨i.val, lt_trans i.isLt hm⟩ = pref i) ∧
              x ⟨m, hm⟩ = j ∧ IsGlobalMin C x
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hj h
        · exact (hbad j hj).mono fun _ h _ ↦ h
    filter_upwards [hgood, hall] with τ hτgood hτbad _ j hmax
    by_contra hnot
    have hle := hmax (x₀ ⟨m, hm⟩)
    have hmul : Real.exp (τ * C x₀) * condMarginalWeight C τ hm pref (x₀ ⟨m, hm⟩) ≤
        Real.exp (τ * C x₀) * condMarginalWeight C τ hm pref j :=
      mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))
    linarith [hτbad j hnot]
  · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hex

/-- Exactness of iterative sequential conditioning (`main.tex:209, 272`):
for any finite discrete cost function `C` (without assuming a unique global minimizer),
there exists a finite threshold `τ₀` such that for all `τ ≥ τ₀`, any configuration `a`
built iteratively by choosing each `a_m` to maximize the conditioned marginal
`condMarginalWeight C τ hm (prefix a m)` is a global minimizer of `C`. -/
theorem sequential_extraction_optimal {n d : ℕ} [NeZero d] (C : Config n d → ℝ) :
    ∃ τ₀ : ℝ, ∀ τ ≥ τ₀, ∀ a : Config n d,
      (∀ (m : ℕ) (hm : m < n) (j : Fin d),
        condMarginalWeight C τ hm (fun i : Fin m ↦ a ⟨i.val, lt_trans i.isLt hm⟩) j ≤
        condMarginalWeight C τ hm (fun i : Fin m ↦ a ⟨i.val, lt_trans i.isLt hm⟩)
          (a ⟨m, hm⟩)) →
      IsGlobalMin C a := by
  have hev : ∀ᶠ τ : ℝ in atTop,
      ∀ (m : Fin n) (pref : Fin m.val → Fin d),
        (∃ x : Config n d,
            (∀ i : Fin m.val, x ⟨i.val, lt_trans i.isLt m.isLt⟩ = pref i) ∧ IsGlobalMin C x) →
        ∀ j : Fin d,
          (∀ j' : Fin d,
            condMarginalWeight C τ m.isLt pref j' ≤ condMarginalWeight C τ m.isLt pref j) →
          ∃ x : Config n d,
            (∀ i : Fin m.val, x ⟨i.val, lt_trans i.isLt m.isLt⟩ = pref i) ∧
              x m = j ∧ IsGlobalMin C x :=
    Filter.eventually_all.mpr fun m ↦
      Filter.eventually_all.mpr fun pref ↦
        condMarginalWeight_eventually_preserves_opt C m.isLt pref
  obtain ⟨τ₀, hτ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨τ₀, fun τ hτ a ha ↦ ?_⟩
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ x : Config n d,
        (∀ i : Fin k, x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ =
          a ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ∧ IsGlobalMin C x := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨x₀, hx₀⟩ := exists_isGlobalMin C
      exact ⟨x₀, fun i ↦ Fin.elim0 i, hx₀⟩
    | succ k ih =>
      have hklt : k < n := hk
      obtain ⟨x, hxpref, hxmin⟩ := ih (le_of_lt hklt)
      have hnext := hτ₀ τ hτ ⟨k, hklt⟩
        (fun i : Fin k ↦ a ⟨i.val, lt_trans i.isLt hklt⟩)
        ⟨x, hxpref, hxmin⟩ (a ⟨k, hklt⟩) (ha k hklt)
      obtain ⟨x', hx'pref, hx'k, hx'min⟩ := hnext
      refine ⟨x', fun i ↦ ?_, hx'min⟩
      by_cases hik : i.val < k
      · exact hx'pref ⟨i.val, hik⟩
      · have hikEq : i.val = k := by omega
        have hfin : (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n) = ⟨k, hklt⟩ := Fin.ext hikEq
        simpa [hfin] using hx'k
  obtain ⟨x, hxEq, hxmin⟩ := hstep n le_rfl
  have hax : a = x := by
    funext i
    exact (hxEq i).symm
  rwa [hax]

/-! ### Formalization-Note Counterexamples and Joint Non-Vacuity Witness -/

/-- Discrepancy witness for `main.tex:369` (unnormalized `lim` inside `argmax`):
in a symmetric 2-variable QUBO with unique global minimizer `(1, 1)`, both components
`ω^0_0(τ)` and `ω^0_1(τ)` diverge to `+∞` as `τ → ∞`, so neither has a finite real limit. -/
theorem unnormalized_marginal_diverge_qubo :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (xStar : Config 2 2),
      Q.IsSymm ∧
      IsUniqueGlobalMin (quboCost Q) xStar ∧
      Tendsto (fun τ : ℝ ↦ marginalWeight (quboCost Q) τ 0 0) atTop atTop ∧
      Tendsto (fun τ : ℝ ↦ marginalWeight (quboCost Q) τ 0 1) atTop atTop := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
  let xStar : Config 2 2 := fun _ ↦ 1
  have hQsymm : Q.IsSymm := by
    ext i j; simp [Q]
  have hcost : ∀ x : Config 2 2,
      quboCost Q x =
        -(((x 0 : ℕ) : ℝ) ^ 2 + ((x 0 : ℕ) : ℝ) * ((x 1 : ℕ) : ℝ) + ((x 1 : ℕ) : ℝ) ^ 2) := by
    intro x
    rw [quboCost_eq_sum]
    simp only [Fin.sum_univ_two, Finset.sum_filter, Q, Matrix.of_apply]
    have h00 : (0 : Fin 2) ≤ 0 := le_rfl
    have h01 : (0 : Fin 2) ≤ 1 := by decide
    have h10 : ¬((1 : Fin 2) ≤ 0) := by decide
    have h11 : (1 : Fin 2) ≤ 1 := le_rfl
    simp only [h00, h01, h10, h11, ↓reduceIte]
    ring
  have huniq : IsUniqueGlobalMin (quboCost Q) xStar := by
    intro y hy
    rw [hcost xStar, hcost y]
    have hy0 := (y 0).isLt
    have hy1 := (y 1).isLt
    have hne : (y 0 : ℕ) ≠ 1 ∨ (y 1 : ℕ) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hy
      funext i
      fin_cases i
      · exact Fin.ext hall.1
      · exact Fin.ext hall.2
    have hcases2 : ∀ a : ℕ, a < 2 → a = 0 ∨ a = 1 := by omega
    rcases hcases2 _ hy0 with h0 | h0 <;>
      rcases hcases2 _ hy1 with h1 | h1 <;>
      simp [xStar, h0, h1] at hne ⊢; norm_num
  have hdiv0 : Tendsto (fun τ : ℝ ↦ marginalWeight (quboCost Q) τ 0 0) atTop atTop := by
    let x01 : Config 2 2 := ![0, 1]
    have hle : ∀ τ : ℝ, Real.exp τ ≤ marginalWeight (quboCost Q) τ 0 0 := by
      intro τ
      rw [marginalWeight_eq_sum]
      have hmem : x01 ∈ Finset.univ.filter (fun x : Config 2 2 ↦ x 0 = 0) := by
        simp [x01]
      have hterm :=
        Finset.single_le_sum (fun x _ ↦ le_of_lt (Real.exp_pos (-τ * quboCost Q x))) hmem
      have hc01 : quboCost Q x01 = -1 := by
        rw [hcost]; simp [x01]
      simpa [hc01] using hterm
    exact tendsto_atTop_mono hle Real.tendsto_exp_atTop
  have hdiv1 : Tendsto (fun τ : ℝ ↦ marginalWeight (quboCost Q) τ 0 1) atTop atTop := by
    have hle : ∀ τ : ℝ, Real.exp τ ≤ marginalWeight (quboCost Q) τ 0 1 := by
      intro τ
      rw [marginalWeight_eq_sum]
      let x10 : Config 2 2 := ![1, 0]
      have hmem : x10 ∈ Finset.univ.filter (fun x : Config 2 2 ↦ x 0 = 1) := by
        simp [x10]
      have hterm :=
        Finset.single_le_sum (fun x _ ↦ le_of_lt (Real.exp_pos (-τ * quboCost Q x))) hmem
      have hc10 : quboCost Q x10 = -1 := by
        rw [hcost]; simp [x10]
      simpa [hc10] using hterm
    exact tendsto_atTop_mono hle Real.tendsto_exp_atTop
  exact ⟨Q, xStar, hQsymm, huniq, hdiv0, hdiv1⟩

/-- Discrepancy witness for `main.tex:369` (positive T-QUDO): when `C(x) > 0` for all `x`,
every unnormalized marginal `ω^0_j(τ)` converges to `0`, so `lim_{τ→∞} ω^0_j(τ)` is
identically `0` and fails to distinguish the unique global minimizer. -/
theorem unnormalized_marginal_vanish_tqudo :
    ∃ (Qhat : Fin 1 → Fin 1 → Fin 2 → Fin 2 → ℝ) (xStar : Config 1 2),
      IsUniqueGlobalMin (tqudoCost Qhat) xStar ∧
      ∀ j : Fin 2, Tendsto (fun τ : ℝ ↦ marginalWeight (tqudoCost Qhat) τ 0 j) atTop (𝓝 0) := by
  let Qhat : Fin 1 → Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ a _ ↦ ((a : ℕ) : ℝ) + 1
  let xStar : Config 1 2 := fun _ ↦ 0
  have hcost : ∀ x : Config 1 2, tqudoCost Qhat x = ((x 0 : ℕ) : ℝ) + 1 := by
    intro x
    rw [tqudoCost_eq_sum]
    simp [Qhat]
  have huniq : IsUniqueGlobalMin (tqudoCost Qhat) xStar := by
    intro y hy
    rw [hcost xStar, hcost y]
    have hyne : y 0 ≠ 0 := by
      intro h0
      apply hy
      funext i; fin_cases i; exact h0
    have hypos : 0 < (y 0 : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hyne (Fin.ext h))
    have : (1 : ℝ) ≤ ((y 0 : ℕ) : ℝ) := by exact_mod_cast hypos
    simp only [xStar, Fin.val_zero, Nat.cast_zero, zero_add]
    linarith
  refine ⟨Qhat, xStar, huniq, fun j ↦ ?_⟩
  have hmw : ∀ τ : ℝ,
      marginalWeight (tqudoCost Qhat) τ 0 j = Real.exp (-τ * (((j : ℕ) : ℝ) + 1)) := by
    intro τ
    rw [marginalWeight_eq_sum]
    have hsing : Finset.univ.filter (fun x : Config 1 2 ↦ x 0 = j) = {fun _ ↦ j} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ congrFun h 0⟩
    rw [hsing, Finset.sum_singleton, hcost]
  simp_rw [hmw]
  exact tendsto_exp_neg_mul_pos (by positivity)

/-- Discrepancy witness for unconditioned coordinate-wise extraction under degeneracy
(`main.tex:367-374`): in the symmetric 3-variable QUBO `Q_{ii} = -1`, `Q_{ij} = 2` (`i ≠ j`),
the three weight-1 vectors are degenerate global minimizers (cost `-1`), yet for every `τ > 0`
and every coordinate `r`, `ω^r_1(τ) < ω^r_0(τ)` and `H(Ω_{r,0}(τ)) = 0`, selecting `(0, 0, 0)`
whose cost is `0 > -1`. -/
theorem unconditioned_extraction_nonoptimal_degenerate :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ,
      Q.IsSymm ∧
      (∀ τ : ℝ, 0 < τ → ∀ r : Fin 3,
        marginalWeight (quboCost Q) τ r 1 < marginalWeight (quboCost Q) τ r 0 ∧
        heaviside (bitContraction (quboCost Q) τ r 0) = 0) ∧
      ¬ IsGlobalMin (quboCost Q) (fun _ ↦ 0) := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then (-1 : ℝ) else 2
  have hQsymm : Q.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hcost : ∀ x : Config 3 2,
      quboCost Q x =
        -(((x 0 : ℕ) : ℝ) + ((x 1 : ℕ) : ℝ) + ((x 2 : ℕ) : ℝ)) +
        2 * (((x 0 : ℕ) : ℝ) * ((x 1 : ℕ) : ℝ) +
          ((x 0 : ℕ) : ℝ) * ((x 2 : ℕ) : ℝ) +
          ((x 1 : ℕ) : ℝ) * ((x 2 : ℕ) : ℝ)) := by
    intro x
    rw [quboCost_eq_sum]
    simp only [Fin.sum_univ_three, Finset.sum_filter, Q, Matrix.of_apply]
    have hsq0 : ((x 0 : ℕ) : ℝ) * ((x 0 : ℕ) : ℝ) = ((x 0 : ℕ) : ℝ) := by
      simpa [sq] using qubo_sq_eq_self (x 0)
    have hsq1 : ((x 1 : ℕ) : ℝ) * ((x 1 : ℕ) : ℝ) = ((x 1 : ℕ) : ℝ) := by
      simpa [sq] using qubo_sq_eq_self (x 1)
    have hsq2 : ((x 2 : ℕ) : ℝ) * ((x 2 : ℕ) : ℝ) = ((x 2 : ℕ) : ℝ) := by
      simpa [sq] using qubo_sq_eq_self (x 2)
    have hle : ∀ a b : Fin 3, (a ≤ b) ↔ (a.val ≤ b.val) := fun _ _ ↦ Iff.rfl
    simp only [hle]
    norm_num
    linear_combination -hsq0 - hsq1 - hsq2
  have hnotmin : ¬ IsGlobalMin (quboCost Q) (fun _ ↦ 0) := by
    intro hmin
    have hle := hmin ![1, 0, 0]
    rw [hcost, hcost] at hle
    norm_num at hle
  have hsym : ∀ τ : ℝ, 0 < τ → ∀ r : Fin 3,
      marginalWeight (quboCost Q) τ r 1 < marginalWeight (quboCost Q) τ r 0 := by
    intro τ hτ r
    have hfib : ∀ (a : Fin 2),
        marginalWeight (quboCost Q) τ r a =
          ∑ p : Fin 2 × Fin 2,
            Real.exp (-τ * (
              -(((a : ℕ) : ℝ) + ((p.1 : ℕ) : ℝ) + ((p.2 : ℕ) : ℝ)) +
              2 * (((a : ℕ) : ℝ) * ((p.1 : ℕ) : ℝ) +
                ((a : ℕ) : ℝ) * ((p.2 : ℕ) : ℝ) +
                ((p.1 : ℕ) : ℝ) * ((p.2 : ℕ) : ℝ)))) := by
      intro a
      rw [marginalWeight_eq_sum]
      fin_cases r
      · refine Finset.sum_bij (fun x _ ↦ (x 1, x 2))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          simp only [Prod.mk.injEq] at hEq
          funext i; fin_cases i
          · exact hx₁.trans hx₂.symm
          · exact hEq.1
          · exact hEq.2
        · intro p _
          refine ⟨![a, p.1, p.2], ?_, rfl⟩
          simp
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hx0 : x 0 = a := hx
          rw [hcost x, hx0]
      · refine Finset.sum_bij (fun x _ ↦ (x 0, x 2))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          simp only [Prod.mk.injEq] at hEq
          funext i; fin_cases i
          · exact hEq.1
          · exact hx₁.trans hx₂.symm
          · exact hEq.2
        · intro p _
          refine ⟨![p.1, a, p.2], ?_, rfl⟩
          simp
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hx1 : x 1 = a := hx
          rw [hcost x, hx1]; congr 2; ring
      · refine Finset.sum_bij (fun x _ ↦ (x 0, x 1))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro x₁ hx₁ x₂ hx₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          simp only [Prod.mk.injEq] at hEq
          funext i; fin_cases i
          · exact hEq.1
          · exact hEq.2
          · exact hx₁.trans hx₂.symm
        · intro p _
          refine ⟨![p.1, p.2, a], ?_, rfl⟩
          simp
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hx2 : x 2 = a := hx
          rw [hcost x, hx2]; congr 2; ring
    rw [hfib 1, hfib 0]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one]
    norm_num
    have hexp1 : Real.exp (-3 * τ) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    have hexp2 : Real.exp 0 < Real.exp τ := Real.exp_lt_exp.mpr hτ
    have hring : -(τ * 3) = -3 * τ := by ring
    rw [hring]
    linarith
  refine ⟨Q, hQsymm, fun τ hτ r ↦ ⟨hsym τ hτ r, ?_⟩, hnotmin⟩
  have hbc : bitContraction (quboCost Q) τ r 0 =
      marginalWeight (quboCost Q) τ r 1 - marginalWeight (quboCost Q) τ r 0 := by
    rw [bitContraction_eq_sub]
    have ht : Finset.univ.filter (fun x : Config 3 2 ↦ (x r).val.testBit 0 = true) =
        Finset.univ.filter (fun x : Config 3 2 ↦ x r = 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      generalize x r = a
      fin_cases a <;> decide
    have hf : Finset.univ.filter (fun x : Config 3 2 ↦ (x r).val.testBit 0 = false) =
        Finset.univ.filter (fun x : Config 3 2 ↦ x r = 0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      generalize x r = a
      fin_cases a <;> decide
    rw [ht, hf, marginalWeight_eq_sum, marginalWeight_eq_sum]
  rw [hbc]
  exact heaviside_of_nonpos (le_of_lt (sub_neg.mpr (hsym τ hτ r)))

/-- Joint non-vacuity witness on a non-degenerate 3-variable, `d = 3` symmetric QUDO with
nonzero off-diagonal coupling and linear field: `(1, 2, 1)` is the unique global minimizer. -/
theorem qudo_uniqueGlobalMin_nonvacuity :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (D : Fin 3 → ℝ) (xStar : Config 3 3),
      Q.IsSymm ∧ Q 0 1 ≠ 0 ∧ D 1 ≠ 0 ∧ xStar = ![1, 2, 1] ∧
        IsUniqueGlobalMin (qudoCost Q D) xStar := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = j then (1 : ℝ)
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (-1 : ℝ) else 0
  let D : Fin 3 → ℝ := ![0, -3, -2]
  let xStar : Config 3 3 := ![1, 2, 1]
  have hQsymm : Q.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hcost : ∀ x : Config 3 3,
      qudoCost Q D x =
        (((x 0 : ℕ) : ℝ) - ((x 1 : ℕ) : ℝ) / 2) ^ 2 +
        (3 / 4 : ℝ) * (((x 1 : ℕ) : ℝ) - 2) ^ 2 +
        (((x 2 : ℕ) : ℝ) - 1) ^ 2 - 4 := by
    intro x
    rw [qudoCost_eq_sum]
    simp only [Fin.sum_univ_three, Finset.sum_filter, Q, D, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hle : ∀ a b : Fin 3, (a ≤ b) ↔ (a.val ≤ b.val) := fun _ _ ↦ Iff.rfl
    simp only [hle]
    norm_num
    ring
  have huniq : IsUniqueGlobalMin (qudoCost Q D) xStar := by
    intro y hy
    rw [hcost xStar, hcost y]
    have hminStar :
        (((xStar 0 : ℕ) : ℝ) - ((xStar 1 : ℕ) : ℝ) / 2) ^ 2 +
        (3 / 4 : ℝ) * (((xStar 1 : ℕ) : ℝ) - 2) ^ 2 +
        (((xStar 2 : ℕ) : ℝ) - 1) ^ 2 - 4 = -4 := by
      simp only [xStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Fin.val_one, Fin.val_two]
      norm_num
    rw [hminStar]
    have hne : (y 0 : ℕ) ≠ 1 ∨ (y 1 : ℕ) ≠ 2 ∨ (y 2 : ℕ) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hy
      funext i
      fin_cases i
      · exact Fin.ext hall.1
      · exact Fin.ext hall.2.1
      · exact Fin.ext hall.2.2
    have h0 := (y 0).isLt
    have h1 := (y 1).isLt
    have h2 := (y 2).isLt
    have hcases : ∀ a : ℕ, a < 3 → a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases hcases _ h0 with ha | ha | ha <;>
      rcases hcases _ h1 with hb | hb | hb <;>
      rcases hcases _ h2 with hc | hc | hc <;>
      simp [ha, hb, hc] at hne ⊢ <;> norm_num
  refine ⟨Q, D, xStar, hQsymm, by simp [Q], by simp [D], rfl, huniq⟩

end Papers.arxiv_2603_28065

end
