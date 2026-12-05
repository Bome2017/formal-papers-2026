module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tathagata Gupta, Ankith Mohan, Shayeef
   Murshid, Vincent Russo, Jamie Sikora, Alice Zheng, "Local strategies are pretty good at
   computing Boolean properties of quantum sequences", arXiv:2603.05452,
   https://arxiv.org/abs/2603.05452. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2603_05452.Examples
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.CentralLimitTheorem.Lindeberg

/-!
# Asymptotic Greedy Success Probability for the Majority Function

This module completes Appendix C.2 (`main.tex:1303-1338`) of `arXiv:2603.05452` unconditionally
under standard Lean axioms, proving that for any fixed inner product `s ∈ (0, 1)`,
`P(2k + 1, MAJ, s, greedy) → 1/2 + arcsin(√(1 - s²)) / π = 1 - (2/π) arcsin(√(1 - p)) < 1`
as `k → ∞`.

The proof decomposes the greedy success event on `(x, y)` conditioned on the number
`M ~ Binom(2k + 1, p)` of matching coordinates into independent symmetric simple random walks of
lengths `M` and `2k + 1 - M`, applies the 1D Lindeberg CLT
(`TauCeti.Probability.CentralLimitTheorem.Lindeberg`) together with uniform CDF convergence and
binomial Chebyshev concentration, and evaluates the Gaussian limit via Sheppard's planar angle law
(`CslibFrontier.Foundations.Probability.Gaussian.Sheppard`).

## Main results

* `Papers.arxiv_2603_05452.majLimit_eq_one_sub_arcsin`: equivalence of the two limiting
  expressions `1/2 + arcsin(√(1 - s²))/π = 1 - (2/π) arcsin(√(1 - p))` (`main.tex:1323, 1337`).
* `Papers.arxiv_2603_05452.majLimit_lt_one`: the asymptotic majority success probability is
  strictly less than `1` for every `s ∈ (0, 1)` (`main.tex:1326`).
* `Papers.arxiv_2603_05452.tendsto_greedySuccessProb_majBool`: exact asymptotic limit
  `P(2k + 1, MAJ, s, greedy) → 1/2 + arcsin(√(1 - s²)) / π` (`main.tex:1323`).
-/

public section

namespace Papers.arxiv_2603_05452

open Finset Filter MeasureTheory ProbabilityTheory Cslib Cslib.BitString
open scoped Topology ENNReal

section TrigIdentities

/-- **Appendix C.2 trig identity**: for `s ∈ (0, 1)` and `p = singleQubitOptProb s`,
`(2 / π) arctan(√(p / (1 - p))) = 1/2 + arcsin(√(1 - s²)) / π`. -/
private theorem two_div_pi_mul_arctan_eq_majLimit {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    2 / Real.pi * Real.arctan (Real.sqrt (singleQubitOptProb s / (1 - singleQubitOptProb s))) =
      1 / 2 + Real.arcsin (Real.sqrt (1 - s ^ 2)) / Real.pi := by
  let p := singleQubitOptProb s
  have hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1 := singleQubitOptProb_mem_Ioo hs
  have h1mp : 0 < 1 - p := by linarith [hp.2]
  have hp_pos : 0 < p := by linarith [hp.1]
  let c := Real.sqrt (p / (1 - p))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hp_pos h1mp)
  let θ := Real.arctan c
  have hθ_pos : 0 < θ := Real.arctan_pos.mpr hc_pos
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two c
  have hcos_sq : Real.cos θ ^ 2 = 1 - p := by
    rw [Real.cos_arctan, one_div, inv_pow, Real.sq_sqrt (by positivity)]
    have hc2 : c ^ 2 = p / (1 - p) := Real.sq_sqrt (div_nonneg hp_pos.le h1mp.le)
    rw [hc2]
    field_simp [h1mp.ne']
    ring
  have hsin : Real.sin (2 * θ - Real.pi / 2) = Real.sqrt (1 - s ^ 2) := by
    rw [Real.sin_sub_pi_div_two, Real.cos_two_mul, hcos_sq]
    have h2p : 2 * p - 1 = Real.sqrt (1 - s ^ 2) := by
      dsimp only [p]; rw [singleQubitOptProb_eq]; ring
    linarith
  have harcsin : Real.arcsin (Real.sqrt (1 - s ^ 2)) = 2 * θ - Real.pi / 2 := by
    rw [← hsin]
    exact Real.arcsin_sin (by linarith) (by linarith)
  rw [harcsin]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- **Appendix C.2 identity** (`main.tex:1323, 1337`): the two forms of the limiting majority
success probability coincide for every `s ∈ (0, 1)`. -/
theorem majLimit_eq_one_sub_arcsin {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    1 / 2 + Real.arcsin (Real.sqrt (1 - s ^ 2)) / Real.pi =
      1 - 2 / Real.pi * Real.arcsin (Real.sqrt (1 - singleQubitOptProb s)) := by
  let p := singleQubitOptProb s
  have hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1 := singleQubitOptProb_mem_Ioo hs
  have h1mp_pos : 0 < 1 - p := by linarith [hp.2]
  have h1mp_lt : 1 - p < 1 := by linarith [hp.1]
  let φ := Real.arcsin (Real.sqrt (1 - p))
  have hrt_le : Real.sqrt (1 - p) ≤ 1 := Real.sqrt_le_one.mpr h1mp_lt.le
  have hrt_nn : 0 ≤ Real.sqrt (1 - p) := Real.sqrt_nonneg _
  have hφ_nn : 0 ≤ φ := Real.arcsin_nonneg.mpr hrt_nn
  have hφ_le : φ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsin_φ : Real.sin φ = Real.sqrt (1 - p) :=
    Real.sin_arcsin (by linarith) hrt_le
  have hsin : Real.sin (Real.pi / 2 - 2 * φ) = Real.sqrt (1 - s ^ 2) := by
    rw [Real.sin_pi_div_two_sub, Real.cos_two_mul',
      show Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ],
      hsin_φ, Real.sq_sqrt h1mp_pos.le]
    have h2p : 2 * p - 1 = Real.sqrt (1 - s ^ 2) := by
      dsimp only [p]; rw [singleQubitOptProb_eq]; ring
    linarith
  have harcsin : Real.arcsin (Real.sqrt (1 - s ^ 2)) = Real.pi / 2 - 2 * φ := by
    rw [← hsin]
    exact Real.arcsin_sin (by linarith) (by linarith)
  rw [harcsin]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- **Appendix C.2 strict suboptimality limit** (`main.tex:1326`): for every `s ∈ (0, 1)`, the
limiting greedy majority success probability is strictly less than `1`. -/
theorem majLimit_lt_one {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    1 / 2 + Real.arcsin (Real.sqrt (1 - s ^ 2)) / Real.pi < 1 := by
  have hsq_pos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have hsq_lt : 1 - s ^ 2 < 1 := by nlinarith [hs.1]
  have hrt_lt : Real.sqrt (1 - s ^ 2) < 1 := by
    calc
      Real.sqrt (1 - s ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt hsq_pos.le hsq_lt
      _ = 1 := Real.sqrt_one
  have harc_lt : Real.arcsin (Real.sqrt (1 - s ^ 2)) < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg (1 - s ^ 2)]) hrt_lt le_rfl
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.arcsin (Real.sqrt (1 - s ^ 2)) / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ hpi_pos]
    linarith
  linarith

end TrigIdentities

section RandomWalkDecomposition

/-- Signed sum `∑ i, (±1)` of a bitstring `u : BitString m` (`true ↦ 1`, `false ↦ -1`). -/
private def signSum {m : ℕ} (u : BitString m) : ℝ :=
  ∑ i : Fin m, if u i then (1 : ℝ) else -1

/-- Exact identity `signSum u = 2 * weight u - m`. -/
private theorem signSum_eq_two_weight_sub {m : ℕ} (u : BitString m) :
    signSum u = 2 * (weight u : ℝ) - (m : ℝ) := by
  rw [signSum, weight_eq_sum_toNat, Nat.cast_sum, Finset.mul_sum]
  have hcard : (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases u i <;> norm_num

/-- Finite combinatorial CDF `P(|R_m| ≤ r)` of the `m`-step symmetric simple random walk. -/
private noncomputable def symWalkCDF (m : ℕ) (r : ℝ) : ℝ :=
  (2 ^ m : ℝ)⁻¹ * ((Finset.univ.filter fun u : BitString m ↦ |signSum u| ≤ r).card : ℝ)

private theorem symWalkCDF_nonneg (m : ℕ) (r : ℝ) : 0 ≤ symWalkCDF m r := by
  unfold symWalkCDF; positivity

private theorem symWalkCDF_le_one (m : ℕ) (r : ℝ) : symWalkCDF m r ≤ 1 := by
  unfold symWalkCDF
  have hle : ((Finset.univ.filter fun u : BitString m ↦ |signSum u| ≤ r).card : ℝ) ≤
      (2 ^ m : ℝ) := by
    have hc : (Finset.univ.filter fun u : BitString m ↦ |signSum u| ≤ r).card ≤ 2 ^ m := by
      calc
        _ ≤ (Finset.univ : Finset (BitString m)).card := Finset.card_filter_le _ _
        _ = 2 ^ m := by simp
    exact_mod_cast hc
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  rw [inv_mul_le_iff₀ h2m, mul_one]
  exact hle

private theorem symWalkCDF_mono (m : ℕ) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    symWalkCDF m r₁ ≤ symWalkCDF m r₂ := by
  unfold symWalkCDF
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : (Finset.univ.filter fun u : BitString m ↦ |signSum u| ≤ r₁) ⊆
      Finset.univ.filter fun u : BitString m ↦ |signSum u| ≤ r₂ := fun u hu ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.trans h
  exact_mod_cast Finset.card_le_card hsub

/-- Conditional majority agreement probability given `a` agreeing coordinates and `b` disagreeing
coordinates (for odd total length `a + b = 2k + 1`). -/
private noncomputable def condMajProb (a b : ℕ) : ℝ :=
  (2 ^ a : ℝ)⁻¹ * ∑ u : BitString a, symWalkCDF b |signSum u|

private theorem condMajProb_nonneg (a b : ℕ) : 0 ≤ condMajProb a b := by
  unfold condMajProb
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ symWalkCDF_nonneg b _)

private theorem condMajProb_le_one (a b : ℕ) : condMajProb a b ≤ 1 := by
  unfold condMajProb
  have hsum : ∑ u : BitString a, symWalkCDF b |signSum u| ≤ (2 ^ a : ℝ) := by
    calc
      ∑ u : BitString a, symWalkCDF b |signSum u| ≤ ∑ _u : BitString a, (1 : ℝ) :=
        Finset.sum_le_sum fun u _ ↦ symWalkCDF_le_one b _
      _ = (2 ^ a : ℝ) := by simp
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  rw [inv_mul_le_iff₀ h2a, mul_one]
  exact hsum

/-- Exact binomial mixture decomposition of `greedySuccessProb (2k + 1) (majBool k) s` over the
number `M` of matching coordinates between `x` and `y`. -/
private theorem greedySuccessProb_majBool_eq_binom_condMaj (k : ℕ) (s : ℝ) :
    let p := singleQubitOptProb s
    let n := 2 * k + 1
    greedySuccessProb n (majBool k) s =
      ∑ M ∈ Finset.range (n + 1),
        (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * condMajProb M (n - M) := by
  dsimp only
  let p := singleQubitOptProb s
  let n := 2 * k + 1
  rw [greedySuccessProb_eq]
  -- Rewrite the inner sum over `y ∈ S_{f x}` via the agreement mask `m i := (x i == y i)`.
  have hmask :
      (2 ^ n : ℝ)⁻¹ * ∑ x : BitString n, ∑ y ∈ preimageSet (majBool k) (majBool k x),
          p ^ (n - hammingDist x y) * (1 - p) ^ hammingDist x y =
        ∑ m : BitString n,
          p ^ weight m * (1 - p) ^ (n - weight m) *
            ((2 ^ n : ℝ)⁻¹ * ∑ x : BitString n,
              if majBool k (fun i ↦ if m i then x i else !x i) = majBool k x then (1 : ℝ)
              else 0) := by
    have hinner : ∀ x : BitString n,
        ∑ y ∈ preimageSet (majBool k) (majBool k x),
            p ^ (n - hammingDist x y) * (1 - p) ^ hammingDist x y =
          ∑ m : BitString n,
            p ^ weight m * (1 - p) ^ (n - weight m) *
              (if majBool k (fun i ↦ if m i then x i else !x i) = majBool k x then (1 : ℝ)
                else 0) := by
      intro x
      rw [show preimageSet (majBool k) (majBool k x) =
          Finset.univ.filter (fun y ↦ majBool k y = majBool k x) from by ext y; simp,
        Finset.sum_filter]
      let e : BitString n ≃ BitString n :=
        { toFun := fun y i ↦ decide (x i = y i)
          invFun := fun m i ↦ if m i then x i else !x i
          left_inv := fun y ↦ by ext i; cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
          right_inv := fun m ↦ by ext i; cases hx : x i <;> cases hm : m i <;> simp [hx, hm] }
      refine Fintype.sum_equiv e _ _ fun y ↦ ?_
      have hinv : (fun i ↦ if e y i then x i else !x i) = y := e.left_inv y
      rw [hinv]
      have hw : weight (e y) = n - hammingDist x y := by
        rw [weight_eq_sum_toNat]
        have h1 : ∑ i : Fin n, (decide (x i = y i)).toNat =
            (Finset.univ.filter fun i : Fin n ↦ x i = y i).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h : x i = y i <;> simp [h]
        have h2 : (Finset.univ.filter fun i : Fin n ↦ x i = y i).card + hammingDist x y = n := by
          simpa [hammingDist] using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ x i = y i)
        change ∑ i : Fin n, (decide (x i = y i)).toNat = n - hammingDist x y
        rw [h1]; omega
      have hd : n - weight (e y) = hammingDist x y := by
        have hle : hammingDist x y ≤ n := by
          unfold hammingDist
          calc
            _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
            _ = n := Fintype.card_fin n
        omega
      rw [hd, hw]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ ↦ hinner x, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum]
    ring
  rw [hmask]
  -- For any fixed mask `m` with `weight m = M`, the inner average equals `condMajProb M (n - M)`.
  have hfixed_mask : ∀ m : BitString n,
      (2 ^ n : ℝ)⁻¹ * ∑ x : BitString n,
          (if majBool k (fun i ↦ if m i then x i else !x i) = majBool k x then (1 : ℝ) else 0) =
        condMajProb (weight m) (n - weight m) := by
    intro m
    let M := weight m
    have hM_le : M ≤ n := weight_le_length m
    let I1 := {i : Fin n // m i = true}
    let I0 := {i : Fin n // m i = false}
    have hcard1 : Fintype.card I1 = M := (weight_eq_card_subtype m).symm
    have hcard0 : Fintype.card I0 = n - M := by
      have h := card_filter_eq_false_eq_card_sub_weight m
      simpa [I0, Fintype.card_subtype, M] using h
    let e1 : I1 ≃ Fin M := Fintype.equivFinOfCardEq hcard1
    let e0 : I0 ≃ Fin (n - M) := Fintype.equivFinOfCardEq hcard0
    let ex : BitString n ≃ BitString M × BitString (n - M) :=
      { toFun := fun x ↦ (fun a ↦ x (e1.symm a).1, fun b ↦ x (e0.symm b).1)
        invFun := fun ⟨u, v⟩ i ↦
          if h : m i = true then u (e1 ⟨i, h⟩) else v (e0 ⟨i, Bool.eq_false_iff.mpr h⟩)
        left_inv := fun x ↦ by
          ext i
          by_cases h : m i = true
          · simp [h]
          · simp [h]
        right_inv := fun ⟨u, v⟩ ↦ by
          ext a
          · simp [(e1.symm a).2]
          · simp [(e0.symm a).2] }
    have hsign_split : ∀ (x : BitString n),
        signSum x = signSum (ex x).1 + signSum (ex x).2 ∧
          signSum (fun i ↦ if m i then x i else !x i) = signSum (ex x).1 - signSum (ex x).2 := by
      intro x
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ m i = true)
          (Finset.univ.filter fun i : Fin n ↦ m i = false) := by
        rw [Finset.disjoint_left]
        intro i h1 h0
        have h1' := (Finset.mem_filter.mp h1).2
        have h0' := (Finset.mem_filter.mp h0).2
        rw [h1'] at h0'; exact Bool.false_ne_true h0'.symm
      have hunion : (Finset.univ.filter fun i : Fin n ↦ m i = true) ∪
          (Finset.univ.filter fun i : Fin n ↦ m i = false) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases m i <;> simp
      have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m i = true),
            (if x i then (1 : ℝ) else -1) = signSum (ex x).1 := by
        rw [Finset.sum_subtype (p := fun i ↦ m i = true)
          (Finset.univ.filter fun i : Fin n ↦ m i = true) (fun _ ↦ by simp)]
        exact Fintype.sum_equiv e1 _ _ fun i ↦ by simp [ex]
      have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m i = false),
            (if x i then (1 : ℝ) else -1) = signSum (ex x).2 := by
        rw [Finset.sum_subtype (p := fun i ↦ m i = false)
          (Finset.univ.filter fun i : Fin n ↦ m i = false) (fun _ ↦ by simp)]
        exact Fintype.sum_equiv e0 _ _ fun i ↦ by simp [ex]
      constructor
      · rw [signSum, ← hunion, Finset.sum_union hdisj, hsum1, hsum0]
      · rw [signSum, ← hunion, Finset.sum_union hdisj]
        have h1' : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m i = true),
              (if (if m i then x i else !x i) then (1 : ℝ) else -1) = signSum (ex x).1 := by
          rw [← hsum1]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]; simp
        have h0' : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m i = false),
              (if (if m i then x i else !x i) then (1 : ℝ) else -1) = -signSum (ex x).2 := by
          rw [← hsum0, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
          cases x i <;> simp
        rw [h1', h0', sub_eq_add_neg]
    have hiff : ∀ x : BitString n,
        majBool k (fun i ↦ if m i then x i else !x i) = majBool k x ↔
          |signSum (ex x).2| ≤ |signSum (ex x).1| := by
      intro x
      let y : BitString n := fun i ↦ if m i then x i else !x i
      obtain ⟨hsx, hsy⟩ := hsign_split x
      have hx_pos : majBool k x = true ↔ 0 < signSum x := by
        rw [majBool_eq_true_iff, signSum_eq_two_weight_sub]
        have h1 : (k : ℝ) < (weight x : ℝ) ↔ k < weight x := Nat.cast_lt
        have h2 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
        constructor
        · intro h; have : (k : ℝ) + 1 ≤ (weight x : ℝ) := by exact_mod_cast h
          linarith
        · intro h
          by_contra hle; push Not at hle
          have : (weight x : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
          linarith
      have hy_pos : majBool k y = true ↔ 0 < signSum y := by
        rw [majBool_eq_true_iff, signSum_eq_two_weight_sub]
        have h2 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
        constructor
        · intro h; have : (k : ℝ) + 1 ≤ (weight y : ℝ) := by exact_mod_cast h
          linarith
        · intro h
          by_contra hle; push Not at hle
          have : (weight y : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
          linarith
      have hx_ne : signSum x ≠ 0 := by
        rw [signSum_eq_two_weight_sub]
        intro h0
        have hn_cast : (n : ℝ) = 2 * (k : ℝ) + 1 := by dsimp only [n]; push_cast; ring
        have hint : 2 * (weight x : ℤ) = (2 * k + 1 : ℤ) := by
          have : (2 * (weight x : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      have hy_ne : signSum y ≠ 0 := by
        rw [signSum_eq_two_weight_sub]
        intro h0
        have hn_cast : (n : ℝ) = 2 * (k : ℝ) + 1 := by dsimp only [n]; push_cast; ring
        have hint : 2 * (weight y : ℤ) = (2 * k + 1 : ℤ) := by
          have : (2 * (weight y : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      have hprod_pos : majBool k y = majBool k x ↔ 0 < signSum x * signSum y := by
        cases hfx : majBool k x <;> cases hfy : majBool k y
        · simp only [true_iff]
          have hxn : signSum x < 0 := lt_of_le_of_ne (not_lt.mp (by rw [← hx_pos, hfx]; simp)) hx_ne
          have hyn : signSum y < 0 := lt_of_le_of_ne (not_lt.mp (by rw [← hy_pos, hfy]; simp)) hy_ne
          nlinarith
        · simp only [Bool.true_eq_false, false_iff, not_lt]
          have hxn : signSum x < 0 := lt_of_le_of_ne (not_lt.mp (by rw [← hx_pos, hfx]; simp)) hx_ne
          have hyp : 0 < signSum y := hy_pos.mp hfy
          nlinarith
        · simp only [Bool.false_eq_true, false_iff, not_lt]
          have hxp : 0 < signSum x := hx_pos.mp hfx
          have hyn : signSum y < 0 := lt_of_le_of_ne (not_lt.mp (by rw [← hy_pos, hfy]; simp)) hy_ne
          nlinarith
        · simp only [true_iff]
          have hxp : 0 < signSum x := hx_pos.mp hfx
          have hyp : 0 < signSum y := hy_pos.mp hfy
          nlinarith
      have hmul : signSum x * signSum y = signSum (ex x).1 ^ 2 - signSum (ex x).2 ^ 2 := by
        rw [hsx, hsy]; ring
      rw [hprod_pos, hmul]
      have hne_abs : |signSum (ex x).2| ≠ |signSum (ex x).1| := by
        intro heq
        have hsq : signSum (ex x).1 ^ 2 = signSum (ex x).2 ^ 2 := by
          rw [← sq_abs, ← sq_abs (signSum (ex x).2), heq]
        have h0 : signSum x * signSum y = 0 := by rw [hmul, hsq, sub_self]
        exact mul_ne_zero hx_ne hy_ne h0
      constructor
      · intro hpos
        have hsq_lt : |signSum (ex x).2| ^ 2 < |signSum (ex x).1| ^ 2 := by
          rw [sq_abs, sq_abs]; linarith
        nlinarith [abs_nonneg (signSum (ex x).1), abs_nonneg (signSum (ex x).2)]
      · intro hle
        have hlt : |signSum (ex x).2| < |signSum (ex x).1| := lt_of_le_of_ne hle hne_abs
        have hsq_lt : |signSum (ex x).2| ^ 2 < |signSum (ex x).1| ^ 2 := by
          nlinarith [abs_nonneg (signSum (ex x).1), abs_nonneg (signSum (ex x).2)]
        rw [sq_abs, sq_abs] at hsq_lt
        linarith
    have hsum_eq :
        ∑ x : BitString n,
            (if majBool k (fun i ↦ if m i then x i else !x i) = majBool k x then (1 : ℝ) else 0) =
          ∑ u : BitString M, ∑ v : BitString (n - M),
            if |signSum v| ≤ |signSum u| then (1 : ℝ) else 0 := by
      have h1 :
          ∑ x : BitString n,
              (if majBool k (fun i ↦ if m i then x i else !x i) = majBool k x then (1 : ℝ)
                else 0) =
            ∑ x : BitString n, if |signSum (ex x).2| ≤ |signSum (ex x).1| then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : majBool k (fun i ↦ if m i then x i else !x i) = majBool k x
        · simp [h, (hiff x).mp h]
        · simp [h, mt (hiff x).mpr h]
      rw [h1, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ex _ _ fun x ↦ rfl
    rw [hsum_eq, condMajProb]
    have hpow : (2 ^ n : ℝ)⁻¹ = (2 ^ M : ℝ)⁻¹ * (2 ^ (n - M) : ℝ)⁻¹ := by
      rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hM_le]
    rw [hpow, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [symWalkCDF, Finset.card_filter, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun m _ ↦ by rw [hfixed_mask m]]
  rw [← Finset.sum_fiberwise_of_maps_to (g := weight) (t := Finset.range (n + 1))
    (fun m _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le_length m)))]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hcongr :
      ∑ m ∈ Finset.univ.filter (fun m : BitString n ↦ weight m = M),
          p ^ weight m * (1 - p) ^ (n - weight m) * condMajProb (weight m) (n - weight m) =
        ∑ _m ∈ Finset.univ.filter (fun m : BitString n ↦ weight m = M),
          p ^ M * (1 - p) ^ (n - M) * condMajProb M (n - M) := by
    refine Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_filter_weight_eq, Fintype.card_fin]
  ring

end RandomWalkDecomposition

section BinomialChebyshev

/-- Binomial sum normalization `∑_M C(n, M) p^M (1 - p)^{n - M} = 1`. -/
private theorem sum_binom_weights_eq_one (n : ℕ) (p : ℝ) :
    ∑ M ∈ Finset.range (n + 1), (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) = 1 := by
  have h := add_pow p (1 - p) n
  simp only [add_sub_cancel, one_pow] at h
  exact (h.trans (Finset.sum_congr rfl fun M _ ↦ by ring)).symm

/-- Binomial first moment `∑_M C(n, M) p^M (1 - p)^{n - M} M = n p`. -/
private theorem sum_binom_first_moment (n : ℕ) (p : ℝ) :
    ∑ M ∈ Finset.range (n + 1),
        (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * (M : ℝ) = (n : ℝ) * p := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1)) *
            ((j + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by
      intro j _
      have hch : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j := by
        have h := Nat.add_one_mul_choose_eq m j
        linarith
      have hchr : ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by exact_mod_cast hch
      rw [Nat.succ_sub_succ_eq_sub, pow_succ]
      linear_combination p ^ j * (1 - p) ^ (m - j) * p * hchr
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binom_weights_eq_one, mul_one]

/-- Binomial falling second moment `∑_M C(n, M) p^M (1 - p)^{n - M} M (M - 1) = n (n - 1) p²`. -/
private theorem sum_binom_falling_second_moment (n : ℕ) (p : ℝ) :
    ∑ M ∈ Finset.range (n + 1),
        (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * ((M : ℝ) * ((M : ℝ) - 1)) =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    | succ r =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h10 : ((0 + 1 : ℕ) : ℝ) - 1 = 0 := by norm_num
      simp only [Nat.cast_zero, h10, mul_zero, zero_mul, add_zero]
      have hterm : ∀ j ∈ Finset.range (r + 1),
          ((r + 2).choose (j + 2) : ℝ) * p ^ (j + 2) * (1 - p) ^ (r + 2 - (j + 2)) *
              (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) =
            (((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) * p ^ 2) *
              ((r.choose j : ℝ) * p ^ j * (1 - p) ^ (r - j)) := by
        intro j _
        have hch1 : (r + 2).choose (j + 2) * (j + 2) = (r + 2) * (r + 1).choose (j + 1) := by
          have h := Nat.add_one_mul_choose_eq (r + 1) (j + 1); linarith
        have hch2 : (r + 1).choose (j + 1) * (j + 1) = (r + 1) * r.choose j := by
          have h := Nat.add_one_mul_choose_eq r j; linarith
        have hch : (r + 2).choose (j + 2) * (j + 2) * (j + 1) = (r + 2) * (r + 1) * r.choose j := by
          calc
            (r + 2).choose (j + 2) * (j + 2) * (j + 1)
                = (r + 2) * ((r + 1).choose (j + 1) * (j + 1)) := by rw [hch1, mul_assoc]
            _ = (r + 2) * (r + 1) * r.choose j := by rw [hch2, mul_assoc]
        have hchr : ((r + 2).choose (j + 2) : ℝ) * (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) =
            (((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1)) * (r.choose j : ℝ) := by
          have hc : ((r + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
              ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (r.choose j : ℝ) := by exact_mod_cast hch
          push_cast at hc ⊢
          linarith
        have hsub : r + 2 - (j + 2) = r - j := by omega
        rw [hsub, pow_add]
        linear_combination p ^ j * (1 - p) ^ (r - j) * p ^ 2 * hchr
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binom_weights_eq_one, mul_one]

/-- Binomial variance `∑_M C(n, M) p^M (1 - p)^{n - M} (M - n p)² = n p (1 - p)`. -/
private theorem sum_binom_variance (n : ℕ) (p : ℝ) :
    ∑ M ∈ Finset.range (n + 1),
        (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * ((M : ℝ) - (n : ℝ) * p) ^ 2 =
      (n : ℝ) * p * (1 - p) := by
  have hexp : ∀ M : ℕ, ((M : ℝ) - (n : ℝ) * p) ^ 2 =
      ((M : ℝ) * ((M : ℝ) - 1)) + (1 - 2 * (n : ℝ) * p) * (M : ℝ) + ((n : ℝ) * p) ^ 2 := fun M ↦ by
    ring
  have hsum :
      ∑ M ∈ Finset.range (n + 1),
          (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * ((M : ℝ) - (n : ℝ) * p) ^ 2 =
        (∑ M ∈ Finset.range (n + 1),
          (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * ((M : ℝ) * ((M : ℝ) - 1))) +
        (1 - 2 * (n : ℝ) * p) * (∑ M ∈ Finset.range (n + 1),
          (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * (M : ℝ)) +
        ((n : ℝ) * p) ^ 2 * (∑ M ∈ Finset.range (n + 1),
          (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [hexp M]; ring
  rw [hsum, sum_binom_falling_second_moment, sum_binom_first_moment, sum_binom_weights_eq_one]
  ring

/-- Chebyshev tail bound for the binomial distribution: the total weight of `M` with
`|(M : ℝ) / n - p| ≥ δ` is at most `p (1 - p) / (n δ²)`. -/
private theorem sum_binom_tail_le {n : ℕ} (hn : 0 < n) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) :
    ∑ M ∈ (Finset.range (n + 1)).filter (fun M : ℕ ↦ δ ≤ |(M : ℝ) / (n : ℝ) - p|),
        (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) ≤
      p * (1 - p) / ((n : ℝ) * δ ^ 2) := by
  let tail : Finset ℕ := (Finset.range (n + 1)).filter fun M : ℕ ↦ δ ≤ |(M : ℝ) / (n : ℝ) - p|
  change ∑ M ∈ tail, (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) ≤ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm_le : ∀ M ∈ tail,
      (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * ((n : ℝ) * δ) ^ 2 ≤
        (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * ((M : ℝ) - (n : ℝ) * p) ^ 2 := by
    intro M hM
    have hge : δ ≤ |(M : ℝ) / (n : ℝ) - p| := (Finset.mem_filter.mp hM).2
    have hmul : (n : ℝ) * δ ≤ |(M : ℝ) - (n : ℝ) * p| := by
      have h1 := mul_le_mul_of_nonneg_left hge hn_pos.le
      have h2 : (n : ℝ) * |(M : ℝ) / (n : ℝ) - p| = |(M : ℝ) - (n : ℝ) * p| := by
        rw [show (n : ℝ) * |(M : ℝ) / (n : ℝ) - p| = |(n : ℝ)| * |(M : ℝ) / (n : ℝ) - p|
          by rw [abs_of_pos hn_pos], ← abs_mul]
        congr 1; field_simp [hn_pos.ne']
      linarith
    have hsq : ((n : ℝ) * δ) ^ 2 ≤ ((M : ℝ) - (n : ℝ) * p) ^ 2 := by
      rw [← sq_abs ((M : ℝ) - (n : ℝ) * p)]
      exact pow_le_pow_left₀ (by positivity) hmul 2
    refine mul_le_mul_of_nonneg_left hsq ?_
    have h1mp : 0 ≤ 1 - p := by linarith
    positivity
  have hsum_le :
      (∑ M ∈ tail, (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M)) * ((n : ℝ) * δ) ^ 2 ≤
        (n : ℝ) * p * (1 - p) := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ M ∈ tail,
            (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * ((M : ℝ) - (n : ℝ) * p) ^ 2 :=
        Finset.sum_le_sum hterm_le
      _ ≤ ∑ M ∈ Finset.range (n + 1),
            (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * ((M : ℝ) - (n : ℝ) * p) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M _ _ ↦ by
          have h1mp : 0 ≤ 1 - p := by linarith
          positivity
      _ = (n : ℝ) * p * (1 - p) := sum_binom_variance n p
  rw [le_div_iff₀ (by positivity)]
  have h1 : (∑ M ∈ tail, (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M)) * ((n : ℝ) * δ ^ 2) *
        (n : ℝ) =
      (∑ M ∈ tail, (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M)) * ((n : ℝ) * δ) ^ 2 := by ring
  nlinarith

end BinomialChebyshev

section GaussianAndCLT

/-- The standard Gaussian symmetric CDF `Φ_abs(t) = P(|Z| ≤ t) = P(Z ∈ [-t, t])`. -/
private noncomputable def gaussAbsCDF (t : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Icc (-t) t)

private theorem gaussAbsCDF_nonneg (t : ℝ) : 0 ≤ gaussAbsCDF t :=
  MeasureTheory.measureReal_nonneg

private theorem gaussAbsCDF_le_one (t : ℝ) : gaussAbsCDF t ≤ 1 := by
  rw [gaussAbsCDF, ← MeasureTheory.probReal_univ (μ := gaussianReal 0 1)]
  exact MeasureTheory.measureReal_mono (Set.subset_univ _)

private theorem gaussAbsCDF_mono {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    gaussAbsCDF t₁ ≤ gaussAbsCDF t₂ :=
  MeasureTheory.measureReal_mono (Set.Icc_subset_Icc (neg_le_neg h) h)

/-- Standard Gaussian measure is bounded above by Lebesgue measure since `φ(x) ≤ (√(2π))⁻¹ ≤ 1`. -/
private theorem gaussianReal_zero_one_le_volume :
    gaussianReal 0 1 ≤ (volume : Measure ℝ) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, Measure.le_iff]
  intro s hs
  rw [withDensity_apply _ hs]
  have hpdf : ∀ x : ℝ, gaussianPDF 0 1 x ≤ 1 := fun x ↦ by
    rw [gaussianPDF]
    have hle : gaussianPDFReal 0 1 x ≤ 1 := by
      calc
        gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ :=
          ProbabilityTheory.gaussianPDFReal_le 0 1 x
        _ ≤ 1 := by
          have h1 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
            simp only [NNReal.coe_one, mul_one]; linarith
          exact inv_le_one_of_one_le₀ h1
    exact ENNReal.ofReal_le_one.mpr hle
  calc
    ∫⁻ x in s, gaussianPDF 0 1 x ∂volume ≤ ∫⁻ _x in s, (1 : ℝ≥0∞) ∂volume :=
      MeasureTheory.setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x _ ↦ hpdf x)
    _ = volume s := by simp

/-- `gaussAbsCDF` is 2-Lipschitz: `t₁ ≤ t₂ → gaussAbsCDF t₂ - gaussAbsCDF t₁ ≤ 2 (t₂ - t₁)`. -/
private theorem gaussAbsCDF_sub_le {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    gaussAbsCDF t₂ - gaussAbsCDF t₁ ≤ 2 * (t₂ - t₁) := by
  have hsub : Set.Icc (-t₂) t₂ ⊆
      Set.Icc (-t₁) t₁ ∪ (Set.Ioc t₁ t₂ ∪ Set.Ico (-t₂) (-t₁)) := by
    intro x ⟨hx1, hx2⟩
    by_cases h1 : x ≤ t₁
    · by_cases h2 : -t₁ ≤ x
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inr ⟨hx1, lt_of_not_ge h2⟩)
    · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, hx2⟩)
  have h1 : gaussAbsCDF t₂ ≤ gaussAbsCDF t₁ +
      (gaussianReal 0 1).real (Set.Ioc t₁ t₂) +
      (gaussianReal 0 1).real (Set.Ico (-t₂) (-t₁)) := by
    calc
      gaussAbsCDF t₂
          ≤ (gaussianReal 0 1).real (Set.Icc (-t₁) t₁ ∪ (Set.Ioc t₁ t₂ ∪ Set.Ico (-t₂) (-t₁))) :=
            MeasureTheory.measureReal_mono hsub
      _ ≤ gaussAbsCDF t₁ +
            (gaussianReal 0 1).real (Set.Ioc t₁ t₂ ∪ Set.Ico (-t₂) (-t₁)) :=
            MeasureTheory.measureReal_union_le _ _
      _ ≤ gaussAbsCDF t₁ +
            ((gaussianReal 0 1).real (Set.Ioc t₁ t₂) +
              (gaussianReal 0 1).real (Set.Ico (-t₂) (-t₁))) := by
            gcongr; exact MeasureTheory.measureReal_union_le _ _
      _ = _ := by ring
  have hIoc : (gaussianReal 0 1).real (Set.Ioc t₁ t₂) ≤ t₂ - t₁ := by
    have hle_m := gaussianReal_zero_one_le_volume (Set.Ioc t₁ t₂)
    have hvol : volume (Set.Ioc t₁ t₂) = ENNReal.ofReal (t₂ - t₁) := Real.volume_Ioc
    rw [MeasureTheory.measureReal_def]
    calc
      ((gaussianReal 0 1) (Set.Ioc t₁ t₂)).toReal ≤ (volume (Set.Ioc t₁ t₂)).toReal :=
        ENNReal.toReal_mono (by rw [hvol]; exact ENNReal.ofReal_ne_top) hle_m
      _ = t₂ - t₁ := by rw [hvol, ENNReal.toReal_ofReal (by linarith)]
  have hIco : (gaussianReal 0 1).real (Set.Ico (-t₂) (-t₁)) ≤ t₂ - t₁ := by
    have hle_m := gaussianReal_zero_one_le_volume (Set.Ico (-t₂) (-t₁))
    have hvol : volume (Set.Ico (-t₂) (-t₁)) = ENNReal.ofReal (-t₁ - (-t₂)) := Real.volume_Ico
    rw [MeasureTheory.measureReal_def]
    calc
      ((gaussianReal 0 1) (Set.Ico (-t₂) (-t₁))).toReal ≤ (volume (Set.Ico (-t₂) (-t₁))).toReal :=
        ENNReal.toReal_mono (by rw [hvol]; exact ENNReal.ofReal_ne_top) hle_m
      _ = t₂ - t₁ := by
        rw [hvol, show -t₁ - (-t₂) = t₂ - t₁ by ring, ENNReal.toReal_ofReal (by linarith)]
  linarith

private theorem abs_gaussAbsCDF_sub_le (t₁ t₂ : ℝ) :
    |gaussAbsCDF t₁ - gaussAbsCDF t₂| ≤ 2 * |t₁ - t₂| := by
  rcases le_total t₁ t₂ with hle | hle
  · rw [abs_sub_comm, abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr (gaussAbsCDF_mono hle)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    exact gaussAbsCDF_sub_le hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (gaussAbsCDF_mono hle)), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact gaussAbsCDF_sub_le hle

/-- `gaussAbsCDF t → 1` as `t → ∞`. -/
private theorem tendsto_gaussAbsCDF_atTop : Tendsto gaussAbsCDF atTop (𝓝 1) := by
  have hunion : ⋃ n : ℕ, Set.Icc (-(n : ℝ)) (n : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, by linarith [neg_abs_le x], (le_abs_self x).trans hn⟩
  have hmono : Monotone fun n : ℕ ↦ Set.Icc (-(n : ℝ)) (n : ℝ) := fun m n hmn ↦
    Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn)
  have hnat : Tendsto (fun n : ℕ ↦ gaussAbsCDF (n : ℝ)) atTop (𝓝 1) := by
    have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := gaussianReal 0 1) hmono
    rw [hunion, measure_univ] at ht
    have htoReal : Tendsto (fun n : ℕ ↦ ((gaussianReal 0 1) (Set.Icc (-(n : ℝ)) (n : ℝ))).toReal)
        atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ht
    simpa [gaussAbsCDF, MeasureTheory.measureReal_def] using htoReal
  rw [Metric.tendsto_atTop] at hnat ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hnat ε hε
  refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
  have hNt := hN N le_rfl
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (gaussAbsCDF_le_one _))] at hNt
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (gaussAbsCDF_le_one _))]
  linarith [gaussAbsCDF_mono ht]

/-- **Sheppard Fubini identity**: `∫ x, Φ_abs(c |x|) dN(0,1) = (2/π) arctan c` for `c ≥ 0`. -/
private theorem integral_gaussAbsCDF_mul_abs {c : ℝ} (hc : 0 ≤ c) :
    ∫ x : ℝ, gaussAbsCDF (c * |x|) ∂(gaussianReal 0 1) = 2 / Real.pi * Real.arctan c := by
  let ν : Measure ℝ := gaussianReal 0 1
  have hcont : Continuous fun x : ℝ ↦ gaussAbsCDF (c * |x|) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (2 * c + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc
      |gaussAbsCDF (c * |y|) - gaussAbsCDF (c * |x|)|
          ≤ 2 * |(c * |y| - c * |x|)| := abs_gaussAbsCDF_sub_le (c * |y|) (c * |x|)
      _ = 2 * c * |(|y| - |x|)| := by
            rw [← mul_sub, abs_mul, abs_of_nonneg hc]; ring
      _ ≤ 2 * c * |y - x| :=
            mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y x) (by positivity)
      _ < 2 * c * (ε / (2 * c + 1)) + ε / (2 * c + 1) := by
            have h1 : 2 * c * |y - x| ≤ 2 * c * (ε / (2 * c + 1)) :=
              mul_le_mul_of_nonneg_left hy.le (by positivity)
            linarith [div_pos hε (by positivity : (0 : ℝ) < 2 * c + 1)]
      _ = ε := by field_simp [show (2 * c + 1 : ℝ) ≠ 0 by positivity]
  have hint : Integrable (fun x : ℝ ↦ gaussAbsCDF (c * |x|)) ν :=
    Integrable.of_bound hcont.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (gaussAbsCDF_nonneg _)]
        exact gaussAbsCDF_le_one _)
  have hofReal :
      ENNReal.ofReal (∫ x : ℝ, gaussAbsCDF (c * |x|) ∂ν) =
        ∫⁻ x : ℝ, ENNReal.ofReal (gaussAbsCDF (c * |x|)) ∂ν :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ gaussAbsCDF_nonneg _)
  have hsec : ∀ x : ℝ, ENNReal.ofReal (gaussAbsCDF (c * |x|)) =
      ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.2| ≤ c * |p.1|}) := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | |p.2| ≤ c * |p.1|} =
        Set.Icc (-(c * |x|)) (c * |x|) := by
      ext y; simp [abs_le]
    rw [hpre, gaussAbsCDF, MeasureTheory.measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hmeas : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ c * |p.1|} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hprod : (ν.prod ν) {p : ℝ × ℝ | |p.2| ≤ c * |p.1|} =
      ENNReal.ofReal (2 / Real.pi * Real.arctan c) := by
    have hswap : (ν.prod ν) {p : ℝ × ℝ | |p.2| ≤ c * |p.1|} =
        (ν.prod ν) {p : ℝ × ℝ | |p.1| ≤ c * |p.2|} := by
      have h1 : (Measure.map Prod.swap (ν.prod ν)) {p : ℝ × ℝ | |p.2| ≤ c * |p.1|} =
          (ν.prod ν) {p : ℝ × ℝ | |p.1| ≤ c * |p.2|} := by
        rw [Measure.map_apply measurable_swap hmeas]
        rfl
      rw [Measure.prod_swap] at h1
      exact h1
    rw [hswap]
    exact ProbabilityTheory.gaussianReal_prod_setOf_abs_le_mul_abs hc
  have hEQ : ENNReal.ofReal (∫ x : ℝ, gaussAbsCDF (c * |x|) ∂ν) =
      ENNReal.ofReal (2 / Real.pi * Real.arctan c) := by
    rw [hofReal, lintegral_congr hsec, ← Measure.prod_apply hmeas, hprod]
  have hnn1 : 0 ≤ ∫ x : ℝ, gaussAbsCDF (c * |x|) ∂ν :=
    MeasureTheory.integral_nonneg fun x ↦ gaussAbsCDF_nonneg _
  have hnn2 : 0 ≤ 2 / Real.pi * Real.arctan c :=
    mul_nonneg (by positivity) (Real.arctan_nonneg.mpr hc)
  have h := congrArg ENNReal.toReal hEQ
  rw [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] at h
  exact h

/-- Uniform probability measure on `Bool`: `2⁻¹ • Measure.count`. -/
private noncomputable def unifBool : Measure Bool :=
  ((2 : ℝ≥0∞)⁻¹) • Measure.count

private local instance instIsProbabilityMeasureUnifBool : IsProbabilityMeasure unifBool := by
  constructor
  simp only [unifBool, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat, ENat.toENNReal_ofNat]
  rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Product uniform probability measure on `BitString m`. -/
private noncomputable def unifBitMeasure (m : ℕ) : Measure (BitString m) :=
  Measure.pi fun _ : Fin m ↦ unifBool

private local instance instIsProbabilityMeasureUnifBit (m : ℕ) :
    IsProbabilityMeasure (unifBitMeasure m) := by
  unfold unifBitMeasure
  infer_instance

/-- Integral against `unifBitMeasure m` is the uniform finite average `2⁻ᵐ ∑ u, g u`. -/
private theorem integral_unifBitMeasure (m : ℕ) (g : BitString m → ℝ) :
    ∫ u : BitString m, g u ∂(unifBitMeasure m) = (2 ^ m : ℝ)⁻¹ * ∑ u : BitString m, g u := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite]
  have hsing : ∀ u : BitString m, (unifBitMeasure m).real {u} = (2 ^ m : ℝ)⁻¹ := fun u ↦ by
    rw [MeasureTheory.measureReal_def, unifBitMeasure, Measure.pi_singleton]
    have h1 : ∀ i : Fin m, unifBool {u i} = (2 : ℝ≥0∞)⁻¹ := fun i ↦ by
      simp [unifBool]
    simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.inv_pow, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  simp only [hsing, smul_eq_mul, ← Finset.mul_sum]

/-- **1D CLT for the symmetric simple random walk** via `TauCeti`'s Lindeberg CLT: for every
bounded continuous function `φ : ℝ →ᵇ ℝ`, the uniform average of `φ(R_{m+1} / √(m+1))` converges
to `∫ x, φ x dN(0, 1)`. -/
private theorem tendsto_unif_avg_signSum_div_sqrt (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m : ℕ ↦
        (2 ^ (m + 1) : ℝ)⁻¹ * ∑ u : BitString (m + 1), φ (signSum u / Real.sqrt (m + 1)))
      atTop (𝓝 (∫ x : ℝ, φ x ∂(gaussianReal 0 1))) := by
  let X : (m : ℕ) → Fin (m + 1) → BitString (m + 1) → ℝ :=
    fun _ i u ↦ if u i then (1 : ℝ) else -1
  have hindep : ∀ m : ℕ, iIndepFun (X m) (unifBitMeasure (m + 1)) := fun m ↦ by
    exact ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin (m + 1) ↦ unifBool)
      (X := fun (_ : Fin (m + 1)) (b : Bool) ↦ if b then (1 : ℝ) else -1)
      fun _ ↦ Measurable.aemeasurable (measurable_of_finite _)
  have hm : ∀ (m : ℕ) (i : Fin (m + 1)), AEMeasurable (X m i) (unifBitMeasure (m + 1)) :=
    fun _ _ ↦ Measurable.aemeasurable (measurable_of_finite _)
  have hmean : ∀ (m : ℕ) (i : Fin (m + 1)),
      ∫ u, X m i u ∂(unifBitMeasure (m + 1)) = 0 := fun m i ↦ by
    rw [integral_unifBitMeasure]
    have hsum0 : ∑ u : BitString (m + 1), X m i u = 0 := by
      have hneg : ∑ u : BitString (m + 1), X m i u = -∑ u : BitString (m + 1), X m i u := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun u _ ↦ flipBit u i) (fun _ _ ↦ Finset.mem_univ _)
          (fun u₁ _ u₂ _ h ↦ by simpa [flipBit_flipBit_self] using congrArg (flipBit · i) h)
          (fun u _ ↦ ⟨flipBit u i, Finset.mem_univ _, flipBit_flipBit_self u i⟩)
          (fun u _ ↦ by cases h : u i <;> simp [X, flipBit_self, h])
      linarith
    rw [hsum0, mul_zero]
  have hvar_i : ∀ (m : ℕ) (i : Fin (m + 1)),
      Var[X m i; unifBitMeasure (m + 1)] = 1 := fun m i ↦ by
    rw [ProbabilityTheory.variance_eq_integral (hm m i), hmean m i]
    have hsq : ∀ u : BitString (m + 1), (X m i u - 0) ^ 2 = 1 := fun u ↦ by
      cases u i <;> simp [X]
    simp only [hsq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hvar_sum : ∀ m : ℕ, ∑ i : Fin (m + 1), Var[X m i; unifBitMeasure (m + 1)] = (m + 1 : ℝ) :=
    fun m ↦ by simp [hvar_i]
  have hC : ∀ (m : ℕ) (i : Fin (m + 1)),
      ∀ᵐ u ∂(unifBitMeasure (m + 1)), |X m i u - ∫ v, X m i v ∂(unifBitMeasure (m + 1))| ≤ 1 :=
    fun m i ↦ ae_of_all _ fun u ↦ by
      rw [hmean m i, sub_zero]
      cases hu : u i <;> simp [X, hu]
  have hvar_top : Tendsto (fun m : ℕ ↦ ∑ i : Fin (m + 1), Var[X m i; unifBitMeasure (m + 1)])
      atTop atTop := by
    simp only [hvar_sum]
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact h.congr fun m ↦ by simp
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  have hclt := hY.tendstoInDistribution_sum_sub_div_sqrt_of_abs_sub_le
    hindep hm hC hvar_top
  have hiff := (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hclt.forall_aemeasurable hclt.aemeasurable_limit).mp hclt φ
  refine hiff.congr fun m ↦ ?_
  rw [integral_unifBitMeasure]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [hmean, sub_zero, hvar_sum, X, signSum]

/-- Pointwise convergence of the normalized symmetric random walk CDF to `gaussAbsCDF` for every
`t ≥ 0`. -/
private theorem tendsto_symWalkCDF_pointwise {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ ↦ symWalkCDF (m + 1) (t * Real.sqrt (m + 1))) atTop (𝓝 (gaussAbsCDF t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 8
  have hδ : 0 < δ := by positivity
  -- Continuous bounded upper and lower tent functions bracketing `1_{[-t, t]}`.
  let φPlus : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ max 0 (min 1 ((t + δ - |x|) / δ)), by fun_prop⟩ 1
      fun x y ↦ by
        rw [Real.dist_eq]
        change |max 0 (min 1 ((t + δ - |x|) / δ)) - max 0 (min 1 ((t + δ - |y|) / δ))| ≤ 1
        have hx0 : 0 ≤ max 0 (min 1 ((t + δ - |x|) / δ)) := le_max_left _ _
        have hx1 : max 0 (min 1 ((t + δ - |x|) / δ)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
        have hy0 : 0 ≤ max 0 (min 1 ((t + δ - |y|) / δ)) := le_max_left _ _
        have hy1 : max 0 (min 1 ((t + δ - |y|) / δ)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  let φMinus : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ max 0 (min 1 ((t - |x|) / δ)), by fun_prop⟩ 1
      fun x y ↦ by
        rw [Real.dist_eq]
        change |max 0 (min 1 ((t - |x|) / δ)) - max 0 (min 1 ((t - |y|) / δ))| ≤ 1
        have hx0 : 0 ≤ max 0 (min 1 ((t - |x|) / δ)) := le_max_left _ _
        have hx1 : max 0 (min 1 ((t - |x|) / δ)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
        have hy0 : 0 ≤ max 0 (min 1 ((t - |y|) / δ)) := le_max_left _ _
        have hy1 : max 0 (min 1 ((t - |y|) / δ)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hφPlus_ge : ∀ x : ℝ, (if |x| ≤ t then (1 : ℝ) else 0) ≤ φPlus x := fun x ↦ by
    change _ ≤ max 0 (min 1 ((t + δ - |x|) / δ))
    split_ifs with hx
    · have h1 : 1 ≤ (t + δ - |x|) / δ := by rw [le_div_iff₀ hδ]; linarith
      rw [min_eq_left h1]; exact le_max_right _ _
    · exact le_max_left _ _
  have hφPlus_le : ∀ x : ℝ, φPlus x ≤ if |x| ≤ t + δ then (1 : ℝ) else 0 := fun x ↦ by
    change max 0 (min 1 ((t + δ - |x|) / δ)) ≤ _
    split_ifs with hx
    · exact max_le (by norm_num) (min_le_left _ _)
    · have hneg : (t + δ - |x|) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      exact max_le le_rfl ((min_le_right _ _).trans hneg)
  have hφMinus_le : ∀ x : ℝ, φMinus x ≤ if |x| ≤ t then (1 : ℝ) else 0 := fun x ↦ by
    change max 0 (min 1 ((t - |x|) / δ)) ≤ _
    split_ifs with hx
    · exact max_le (by norm_num) (min_le_left _ _)
    · have hneg : (t - |x|) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      exact max_le le_rfl ((min_le_right _ _).trans hneg)
  have hφMinus_ge : ∀ x : ℝ, (if |x| ≤ t - δ then (1 : ℝ) else 0) ≤ φMinus x := fun x ↦ by
    change _ ≤ max 0 (min 1 ((t - |x|) / δ))
    split_ifs with hx
    · have h1 : 1 ≤ (t - |x|) / δ := by rw [le_div_iff₀ hδ]; linarith
      rw [min_eq_left h1]; exact le_max_right _ _
    · exact le_max_left _ _
  have hint_ind : ∀ r : ℝ,
      ∫ x : ℝ, (if |x| ≤ r then (1 : ℝ) else 0) ∂(gaussianReal 0 1) = gaussAbsCDF r := fun r ↦ by
    have heq : (fun x : ℝ ↦ if |x| ≤ r then (1 : ℝ) else 0) =
        (Set.Icc (-r) r).indicator (1 : ℝ → ℝ) := by
      ext x; simp [Set.indicator, abs_le]
    rw [heq, integral_indicator_one measurableSet_Icc, gaussAbsCDF]
  have hint_plus_le : ∫ x, φPlus x ∂(gaussianReal 0 1) ≤ gaussAbsCDF (t + δ) := by
    rw [← hint_ind (t + δ)]
    refine integral_mono
      (Integrable.of_bound φPlus.continuous.aestronglyMeasurable ‖φPlus‖
        (ae_of_all _ fun x ↦ φPlus.norm_coe_le_norm x)) ?_ hφPlus_le
    have heq : (fun x : ℝ ↦ if |x| ≤ t + δ then (1 : ℝ) else 0) =
        (Set.Icc (-(t + δ)) (t + δ)).indicator fun _ ↦ (1 : ℝ) := by
      ext x; simp [Set.indicator, abs_le]
    rw [heq]; exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hint_minus_ge : gaussAbsCDF (max 0 (t - δ)) ≤ ∫ x, φMinus x ∂(gaussianReal 0 1) := by
    by_cases htd : t ≤ δ
    · have hmax : max 0 (t - δ) = 0 := max_eq_left (by linarith)
      rw [hmax]
      have hzero : gaussAbsCDF 0 = 0 := by
        rw [gaussAbsCDF, neg_zero, Set.Icc_self, MeasureTheory.measureReal_def]
        have hle := gaussianReal_zero_one_le_volume {(0 : ℝ)}
        simp only [Real.volume_singleton, nonpos_iff_eq_zero] at hle
        rw [hle, ENNReal.toReal_zero]
      rw [hzero]
      exact integral_nonneg fun x ↦ le_max_left _ _
    · have hmax : max 0 (t - δ) = t - δ := max_eq_right (by linarith)
      rw [hmax, ← hint_ind (t - δ)]
      refine integral_mono ?_
        (Integrable.of_bound φMinus.continuous.aestronglyMeasurable ‖φMinus‖
          (ae_of_all _ fun x ↦ φMinus.norm_coe_le_norm x)) hφMinus_ge
      have heq : (fun x : ℝ ↦ if |x| ≤ t - δ then (1 : ℝ) else 0) =
          (Set.Icc (-(t - δ)) (t - δ)).indicator fun _ ↦ (1 : ℝ) := by
        ext x; simp [Set.indicator, abs_le]
      rw [heq]; exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hcltP := Metric.tendsto_atTop.mp (tendsto_unif_avg_signSum_div_sqrt φPlus)
    (ε / 2) (by linarith)
  have hcltM := Metric.tendsto_atTop.mp (tendsto_unif_avg_signSum_div_sqrt φMinus)
    (ε / 2) (by linarith)
  obtain ⟨N1, hN1⟩ := hcltP
  obtain ⟨N2, hN2⟩ := hcltM
  refine ⟨max N1 N2, fun m hm ↦ ?_⟩
  have hrt_pos : 0 < Real.sqrt (m + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have havg_eq :
      symWalkCDF (m + 1) (t * Real.sqrt (m + 1)) =
        (2 ^ (m + 1) : ℝ)⁻¹ * ∑ u : BitString (m + 1),
          if |signSum u / Real.sqrt (m + 1)| ≤ t then (1 : ℝ) else 0 := by
    rw [symWalkCDF, Finset.card_filter, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hiff : |signSum u / Real.sqrt (m + 1)| ≤ t ↔ |signSum u| ≤ t * Real.sqrt (m + 1) := by
      rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos]
    by_cases h : |signSum u| ≤ t * Real.sqrt (m + 1)
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  have hle_P : symWalkCDF (m + 1) (t * Real.sqrt (m + 1)) ≤
      (2 ^ (m + 1) : ℝ)⁻¹ * ∑ u : BitString (m + 1), φPlus (signSum u / Real.sqrt (m + 1)) := by
    rw [havg_eq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hφPlus_ge _) (by positivity)
  have hge_M :
      (2 ^ (m + 1) : ℝ)⁻¹ * ∑ u : BitString (m + 1), φMinus (signSum u / Real.sqrt (m + 1)) ≤
        symWalkCDF (m + 1) (t * Real.sqrt (m + 1)) := by
    rw [havg_eq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hφMinus_le _) (by positivity)
  have hP := hN1 m (le_trans (le_max_left _ _) hm)
  have hM := hN2 m (le_trans (le_max_right _ _) hm)
  rw [Real.dist_eq] at hP hM ⊢
  have hP' := (abs_lt.mp hP).2
  have hM' := (abs_lt.mp hM).1
  have hlipP : gaussAbsCDF (t + δ) - gaussAbsCDF t ≤ 2 * δ := by
    have h := gaussAbsCDF_sub_le (by linarith : t ≤ t + δ); linarith
  have hlipM : gaussAbsCDF t - gaussAbsCDF (max 0 (t - δ)) ≤ 2 * δ := by
    have h2 : max 0 (t - δ) ≤ t := max_le ht (by linarith)
    have h := gaussAbsCDF_sub_le h2
    have hdiff : t - max 0 (t - δ) ≤ δ := by
      have : t - δ ≤ max 0 (t - δ) := le_max_right _ _; linarith
    linarith
  have hδ_eq : δ = ε / 8 := rfl
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Polya uniform convergence**:
`sup_{t ≥ 0} |symWalkCDF (m + 1) (t √(m + 1)) - gaussAbsCDF t| → 0`. -/
private theorem uniform_tendsto_symWalkCDF :
    ∀ ε > 0, ∃ M0 : ℕ, ∀ m ≥ M0, ∀ t : ℝ, 0 ≤ t →
      |symWalkCDF (m + 1) (t * Real.sqrt (m + 1)) - gaussAbsCDF t| < ε := by
  intro ε hε
  -- Pick `T > 0` with `1 - gaussAbsCDF T < ε / 4`.
  have hT_ex := (Metric.tendsto_atTop.mp tendsto_gaussAbsCDF_atTop (ε / 4) (by positivity))
  obtain ⟨T0, hT0⟩ := hT_ex
  let T : ℝ := max T0 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hT_tail : 1 - gaussAbsCDF T < ε / 4 := by
    have h := hT0 T (le_max_left _ _)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (gaussAbsCDF_le_one _))] at h
    exact h
  -- Partition `[0, T]` into `K` equal steps of width `T / K ≤ ε / 8`.
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * T / ε)
  have hK_pos : 0 < K := by
    by_contra h0; push Not at h0
    have hK0 : K = 0 := Nat.eq_zero_of_le_zero h0
    rw [hK0, Nat.cast_zero] at hK
    have : 0 < 8 * T / ε := by positivity
    linarith
  have hstep : T / (K : ℝ) < ε / 8 := by
    have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    rw [div_lt_iff₀ hKr]
    have h1 := (div_lt_iff₀ hε).mp hK
    linarith
  let grid : ℕ → ℝ := fun j ↦ (j : ℝ) * (T / (K : ℝ))
  -- For each grid point `j ≤ K`, choose `N j` so pointwise error is `< ε / 4`.
  have hpt : ∀ j : Fin (K + 1), ∃ N : ℕ, ∀ m ≥ N,
      |symWalkCDF (m + 1) (grid j.1 * Real.sqrt (m + 1)) - gaussAbsCDF (grid j.1)| < ε / 4 :=
    fun j ↦ Metric.tendsto_atTop.mp
      (tendsto_symWalkCDF_pointwise (t := grid j.1) (by dsimp only [grid]; positivity))
      (ε / 4) (by positivity)
  choose N hN using hpt
  let M0 : ℕ := Finset.univ.sup N
  refine ⟨M0, fun m hm t ht ↦ ?_⟩
  have hgrid_err : ∀ j : Fin (K + 1),
      |symWalkCDF (m + 1) (grid j.1 * Real.sqrt (m + 1)) - gaussAbsCDF (grid j.1)| < ε / 4 :=
    fun j ↦ hN j m ((Finset.le_sup (Finset.mem_univ j)).trans hm)
  have hgridK : grid K = T := by
    dsimp only [grid]
    have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    field_simp [hKr]
  by_cases htT : T ≤ t
  · have hK_err := hgrid_err ⟨K, Nat.lt_succ_self K⟩
    rw [hgridK] at hK_err
    have h1 : symWalkCDF (m + 1) (T * Real.sqrt (m + 1)) ≤
        symWalkCDF (m + 1) (t * Real.sqrt (m + 1)) :=
      symWalkCDF_mono (m + 1) (mul_le_mul_of_nonneg_right htT (Real.sqrt_nonneg _))
    have h2 : symWalkCDF (m + 1) (t * Real.sqrt (m + 1)) ≤ 1 := symWalkCDF_le_one _ _
    have h3 : gaussAbsCDF T ≤ gaussAbsCDF t := gaussAbsCDF_mono htT
    have h4 : gaussAbsCDF t ≤ 1 := gaussAbsCDF_le_one _
    have hK' := abs_lt.mp hK_err
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · push Not at htT
    let j : ℕ := Nat.floor (t / (T / (K : ℝ)))
    have hstep_pos : 0 < T / (K : ℝ) := div_pos hT_pos (Nat.cast_pos.mpr hK_pos)
    have hj_lt : j < K := by
      have hdiv_lt : t / (T / (K : ℝ)) < (K : ℝ) := by
        rw [div_lt_iff₀ hstep_pos]
        have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
        calc
          t < T := htT
          _ = (K : ℝ) * (T / (K : ℝ)) := by field_simp [hKr]
      exact (Nat.floor_lt (div_nonneg ht hstep_pos.le)).mpr hdiv_lt
    have hlo : grid j ≤ t := by
      dsimp only [grid, j]
      exact (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg ht hstep_pos.le))
    have hhi : t ≤ grid (j + 1) := by
      dsimp only [grid, j]
      have h1 : t / (T / (K : ℝ)) < (Nat.floor (t / (T / (K : ℝ))) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hstep_pos).mp h1
      push_cast; linarith
    have hgap : gaussAbsCDF (grid (j + 1)) - gaussAbsCDF (grid j) ≤ 2 * (T / (K : ℝ)) := by
      have hle_grid : grid j ≤ grid (j + 1) := by
        dsimp only [grid]; push_cast; nlinarith [hstep_pos]
      have h := gaussAbsCDF_sub_le hle_grid
      have hdiff : grid (j + 1) - grid j = T / (K : ℝ) := by
        dsimp only [grid]; push_cast; ring
      linarith
    have hlo_err := abs_lt.mp (hgrid_err ⟨j, Nat.lt_succ_of_lt hj_lt⟩)
    have hhi_err := abs_lt.mp (hgrid_err ⟨j + 1, Nat.succ_lt_succ hj_lt⟩)
    have hmono_w1 : symWalkCDF (m + 1) (grid j * Real.sqrt (m + 1)) ≤
        symWalkCDF (m + 1) (t * Real.sqrt (m + 1)) :=
      symWalkCDF_mono (m + 1) (mul_le_mul_of_nonneg_right hlo (Real.sqrt_nonneg _))
    have hmono_w2 : symWalkCDF (m + 1) (t * Real.sqrt (m + 1)) ≤
        symWalkCDF (m + 1) (grid (j + 1) * Real.sqrt (m + 1)) :=
      symWalkCDF_mono (m + 1) (mul_le_mul_of_nonneg_right hhi (Real.sqrt_nonneg _))
    have hmono_g1 : gaussAbsCDF (grid j) ≤ gaussAbsCDF t := gaussAbsCDF_mono hlo
    have hmono_g2 : gaussAbsCDF t ≤ gaussAbsCDF (grid (j + 1)) := gaussAbsCDF_mono hhi
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Uniform continuity of `r ↦ gaussAbsCDF (|r| * α)` in the scale parameter `α` around `c > 0`,
uniformly over all `r : ℝ`. -/
private theorem uniform_scale_gaussAbsCDF {c : ℝ} (hc : 0 < c) :
    ∀ ε > 0, ∃ η > 0, ∀ α : ℝ, |α - c| < η → ∀ r : ℝ,
      |gaussAbsCDF (|r| * α) - gaussAbsCDF (|r| * c)| < ε := by
  intro ε hε
  obtain ⟨R0, hR0⟩ := Metric.tendsto_atTop.mp tendsto_gaussAbsCDF_atTop ε hε
  let R : ℝ := max (2 * max R0 1 / c) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_half : 1 - gaussAbsCDF (R * (c / 2)) < ε := by
    have hge : R0 ≤ R * (c / 2) := by
      have h1 : 2 * max R0 1 / c ≤ R := le_max_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ c / 2)
      have h3 : 2 * max R0 1 / c * (c / 2) = max R0 1 := by field_simp [hc.ne']
      linarith [le_max_left R0 1]
    have h := hR0 (R * (c / 2)) hge
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (gaussAbsCDF_le_one _))] at h
    exact h
  refine ⟨min (c / 2) (ε / (2 * R)), lt_min (by positivity) (by positivity), fun α hα r ↦ ?_⟩
  have hα_pos : c / 2 < α := by
    have h1 : |α - c| < c / 2 := lt_of_lt_of_le hα (min_le_left _ _)
    linarith [(abs_lt.mp h1).1]
  by_cases hr : |r| ≤ R
  · have hlip := abs_gaussAbsCDF_sub_le (|r| * α) (|r| * c)
    have h1 : |α - c| < ε / (2 * R) := lt_of_lt_of_le hα (min_le_right _ _)
    calc
      |gaussAbsCDF (|r| * α) - gaussAbsCDF (|r| * c)|
          ≤ 2 * |(|r| * α - |r| * c)| := hlip
      _ = 2 * |r| * |α - c| := by rw [← mul_sub, abs_mul, abs_abs]; ring
      _ ≤ 2 * R * |α - c| := by gcongr
      _ < 2 * R * (ε / (2 * R)) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε := by field_simp [hR_pos.ne']
  · push Not at hr
    have hge1 : R * (c / 2) ≤ |r| * α := by nlinarith
    have hge2 : R * (c / 2) ≤ |r| * c := by nlinarith
    have hg1 : gaussAbsCDF (R * (c / 2)) ≤ gaussAbsCDF (|r| * α) := gaussAbsCDF_mono hge1
    have hg2 : gaussAbsCDF (R * (c / 2)) ≤ gaussAbsCDF (|r| * c) := gaussAbsCDF_mono hge2
    have hle1 : gaussAbsCDF (|r| * α) ≤ 1 := gaussAbsCDF_le_one _
    have hle2 : gaussAbsCDF (|r| * c) ≤ 1 := gaussAbsCDF_le_one _
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- **Appendix C.2 asymptotic limit** (`main.tex:1323`): for every `s ∈ (0, 1)`, the greedy
success probability for the `(2k + 1)`-bit majority function converges to
`1/2 + arcsin(√(1 - s²)) / π` as `k → ∞`. -/
theorem tendsto_greedySuccessProb_majBool {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ ↦ greedySuccessProb (2 * k + 1) (majBool k) s) atTop
      (𝓝 (1 / 2 + Real.arcsin (Real.sqrt (1 - s ^ 2)) / Real.pi)) := by
  let p := singleQubitOptProb s
  have hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1 := singleQubitOptProb_mem_Ioo hs
  have hp_pos : 0 < p := by linarith [hp.1]
  have h1mp_pos : 0 < 1 - p := by linarith [hp.2]
  let c : ℝ := Real.sqrt (p / (1 - p))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hp_pos h1mp_pos)
  let L : ℝ := 2 / Real.pi * Real.arctan c
  rw [← two_div_pi_mul_arctan_eq_majLimit hs]
  change Tendsto (fun k : ℕ ↦ greedySuccessProb (2 * k + 1) (majBool k) s) atTop (𝓝 L)
  -- Construct bounded continuous function `φ_c(x) := gaussAbsCDF (c * |x|)`.
  let φc : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ gaussAbsCDF (c * |x|), by
        rw [Metric.continuous_iff]
        intro x ε hε
        refine ⟨ε / (2 * c + 1), by positivity, fun y hy ↦ ?_⟩
        rw [Real.dist_eq] at hy ⊢
        calc
          |gaussAbsCDF (c * |y|) - gaussAbsCDF (c * |x|)|
              ≤ 2 * |(c * |y| - c * |x|)| := abs_gaussAbsCDF_sub_le (c * |y|) (c * |x|)
          _ = 2 * c * |(|y| - |x|)| := by rw [← mul_sub, abs_mul, abs_of_nonneg hc_pos.le]; ring
          _ ≤ 2 * c * |y - x| :=
                mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y x) (by positivity)
          _ < 2 * c * (ε / (2 * c + 1)) + ε / (2 * c + 1) := by
                have h1 : 2 * c * |y - x| ≤ 2 * c * (ε / (2 * c + 1)) :=
                  mul_le_mul_of_nonneg_left hy.le (by positivity)
                linarith [div_pos hε (by positivity : (0 : ℝ) < 2 * c + 1)]
          _ = ε := by field_simp [show (2 * c + 1 : ℝ) ≠ 0 by positivity]⟩
      1 fun x y ↦ by
        rw [Real.dist_eq]
        change |gaussAbsCDF (c * |x|) - gaussAbsCDF (c * |y|)| ≤ 1
        exact abs_le.mpr ⟨by linarith [gaussAbsCDF_nonneg (c * |x|), gaussAbsCDF_le_one (c * |y|)],
          by linarith [gaussAbsCDF_nonneg (c * |y|), gaussAbsCDF_le_one (c * |x|)]⟩
  have hL_int : ∫ x : ℝ, φc x ∂(gaussianReal 0 1) = L :=
    integral_gaussAbsCDF_mul_abs hc_pos.le
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Uniform error `< ε / 6` for `symWalkCDF` vs `gaussAbsCDF`.
  obtain ⟨M_walk, hM_walk⟩ := uniform_tendsto_symWalkCDF (ε / 6) (by positivity)
  -- Step 2: Uniform scale continuity `< ε / 6` for `α` within `η` of `c`.
  obtain ⟨η, hη_pos, hη⟩ := uniform_scale_gaussAbsCDF hc_pos (ε / 6) (by positivity)
  -- Step 3: CLT convergence `< ε / 6` for `φc`.
  obtain ⟨M_clt, hM_clt⟩ := Metric.tendsto_atTop.mp (tendsto_unif_avg_signSum_div_sqrt φc)
    (ε / 6) (by positivity)
  -- Step 4: Continuity of `q ↦ √(q / (1 - q))` at `p` gives `δ > 0`.
  have hcont_q : ContinuousAt (fun q : ℝ ↦ Real.sqrt (q / (1 - q))) p := by
    refine Real.continuous_sqrt.continuousAt.comp ?_
    exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1mp_pos.ne'
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp hcont_q η hη_pos
  let δ : ℝ := min δ0 (min (p / 2) ((1 - p) / 2))
  have hδ_pos : 0 < δ := lt_min hδ0_pos (lt_min (by positivity) (by positivity))
  -- Step 5: Choose `K0` large enough so all good `M` satisfy `M ≥ M_clt + 1`, `n - M ≥ M_walk + 1`,
  -- and the Chebyshev tail weight is `< ε / 4`.
  let M_req : ℕ := max M_clt M_walk + 1
  obtain ⟨K1, hK1⟩ := exists_nat_gt ((M_req : ℝ) / min (p / 2) ((1 - p) / 2))
  obtain ⟨K2, hK2⟩ := exists_nat_gt (p * (1 - p) / ((ε / 4) * δ ^ 2))
  refine ⟨max K1 K2, fun k hk ↦ ?_⟩
  let n := 2 * k + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hn_ge_K1 : (K1 : ℝ) < (n : ℝ) := by
    have : K1 ≤ k := le_trans (le_max_left _ _) hk
    have h2 : (K1 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr this
    dsimp only [n]; push_cast; linarith
  have hn_ge_K2 : (K2 : ℝ) < (n : ℝ) := by
    have : K2 ≤ k := le_trans (le_max_right _ _) hk
    have h2 : (K2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr this
    dsimp only [n]; push_cast; linarith
  have hformula := greedySuccessProb_majBool_eq_binom_condMaj k s
  dsimp only at hformula
  rw [Real.dist_eq, hformula]
  have hL_sum : L = ∑ M ∈ Finset.range (n + 1),
      (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * L := by
    rw [← Finset.sum_mul, sum_binom_weights_eq_one, one_mul]
  rw [hL_sum, ← Finset.sum_sub_distrib]
  have hdiff_eq :
      ∑ M ∈ Finset.range (n + 1),
          ((n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * condMajProb M (n - M) -
            (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * L) =
        ∑ M ∈ Finset.range (n + 1),
          (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * (condMajProb M (n - M) - L) := by
    refine Finset.sum_congr rfl fun M _ ↦ by ring
  rw [hdiff_eq]
  -- Split the sum into good (`|M/n - p| < δ`) and bad (`δ ≤ |M/n - p|`) indices.
  let good := (Finset.range (n + 1)).filter fun M : ℕ ↦ |(M : ℝ) / (n : ℝ) - p| < δ
  let bad := (Finset.range (n + 1)).filter fun M : ℕ ↦ δ ≤ |(M : ℝ) / (n : ℝ) - p|
  have hdisj : Disjoint good bad := by
    rw [Finset.disjoint_left]
    intro M h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    linarith
  have hunion : good ∪ bad = Finset.range (n + 1) := by
    ext M; simp only [Finset.mem_union, good, bad, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : |(M : ℝ) / (n : ℝ) - p| < δ
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, not_lt.mp hlt⟩
  have hgood_bound : ∀ M ∈ good, |condMajProb M (n - M) - L| < ε / 2 := by
    intro M hM
    have hM_range : M ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hM).1)
    have hM_close : |(M : ℝ) / (n : ℝ) - p| < δ := (Finset.mem_filter.mp hM).2
    have hq_lo : p / 2 < (M : ℝ) / (n : ℝ) := by
      have h1 : δ ≤ p / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [(abs_lt.mp hM_close).1]
    have hq_hi : (M : ℝ) / (n : ℝ) < 1 - (1 - p) / 2 := by
      have h1 : δ ≤ (1 - p) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [(abs_lt.mp hM_close).2]
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hM_gt : (M_req : ℝ) < (M : ℝ) := by
      have hmin_pos : 0 < min (p / 2) ((1 - p) / 2) := lt_min (by positivity) (by positivity)
      have h1 : (M_req : ℝ) < (n : ℝ) * min (p / 2) ((1 - p) / 2) := by
        have h2 := (div_lt_iff₀ hmin_pos).mp (lt_trans hK1 hn_ge_K1)
        linarith
      have h2 : (n : ℝ) * min (p / 2) ((1 - p) / 2) ≤ (n : ℝ) * (p / 2) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hn_r.le
      have h3 : (n : ℝ) * (p / 2) < (M : ℝ) := (lt_div_iff₀' hn_r).mp hq_lo
      linarith
    have hNM_gt : (M_req : ℝ) < ((n - M : ℕ) : ℝ) := by
      have hmin_pos : 0 < min (p / 2) ((1 - p) / 2) := lt_min (by positivity) (by positivity)
      have h1 : (M_req : ℝ) < (n : ℝ) * min (p / 2) ((1 - p) / 2) := by
        have h2 := (div_lt_iff₀ hmin_pos).mp (lt_trans hK1 hn_ge_K1)
        linarith
      have h2 : (n : ℝ) * min (p / 2) ((1 - p) / 2) ≤ (n : ℝ) * ((1 - p) / 2) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hn_r.le
      have h3 : (n : ℝ) * ((1 - p) / 2) < (n : ℝ) - (M : ℝ) := by
        have hlt := (div_lt_iff₀ hn_r).mp hq_hi
        linarith
      rw [Nat.cast_sub hM_range]
      linarith
    have hM_ge : M_clt + 1 ≤ M := by
      have h1 : M_req < M := Nat.cast_lt.mp hM_gt
      have h2 : M_clt + 1 ≤ M_req := Nat.add_le_add_right (le_max_left _ _) 1
      omega
    have hNM_ge : M_walk + 1 ≤ n - M := by
      have h1 : M_req < n - M := Nat.cast_lt.mp hNM_gt
      have h2 : M_walk + 1 ≤ M_req := Nat.add_le_add_right (le_max_right _ _) 1
      omega
    obtain ⟨m1, hm1⟩ : ∃ m1, M = m1 + 1 := ⟨M - 1, by omega⟩
    obtain ⟨m2, hm2⟩ : ∃ m2, n - M = m2 + 1 := ⟨n - M - 1, by omega⟩
    have hm1_ge : M_clt ≤ m1 := by omega
    have hm2_ge : M_walk ≤ m2 := by omega
    let α : ℝ := Real.sqrt ((M : ℝ) / ((n - M : ℕ) : ℝ))
    have hα_eq : α = Real.sqrt (((M : ℝ) / (n : ℝ)) / (1 - (M : ℝ) / (n : ℝ))) := by
      dsimp only [α]
      congr 1
      rw [Nat.cast_sub hM_range]
      have hsub_ne : (n : ℝ) - (M : ℝ) ≠ 0 := by linarith [hNM_gt, Nat.cast_sub (R := ℝ) hM_range]
      field_simp [hn_r.ne', hsub_ne]
    have hα_close : |α - c| < η := by
      rw [hα_eq]
      have hlt0 : |(M : ℝ) / (n : ℝ) - p| < δ0 := lt_of_lt_of_le hM_close (min_le_left _ _)
      simpa [Real.dist_eq, c] using hδ0 (by simpa [Real.dist_eq] using hlt0)
    have hrt1_pos : 0 < Real.sqrt (M : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hrt2_pos : 0 < Real.sqrt ((n - M : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    -- Bound `condMajProb M (n - M)` against the `φc` average at `m1`.
    have hstep_walk : ∀ u : BitString M,
        |symWalkCDF (n - M) |signSum u| - φc (signSum u / Real.sqrt (M : ℝ))| < ε / 3 := by
      intro u
      let r : ℝ := signSum u / Real.sqrt (M : ℝ)
      have hrew : |signSum u| = (|r| * α) * Real.sqrt ((n - M : ℕ) : ℝ) := by
        dsimp only [r, α]
        rw [abs_div, abs_of_pos hrt1_pos, Real.sqrt_div (Nat.cast_nonneg M)]
        field_simp [hrt1_pos.ne', hrt2_pos.ne']
      have h1 : |symWalkCDF (n - M) |signSum u| - gaussAbsCDF (|r| * α)| < ε / 6 := by
        rw [hrew, hm2]
        have hcast : ((m2 + 1 : ℕ) : ℝ) = (m2 : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        exact hM_walk m2 hm2_ge (|r| * α) (mul_nonneg (abs_nonneg r) (Real.sqrt_nonneg _))
      have h2 : |gaussAbsCDF (|r| * α) - gaussAbsCDF (|r| * c)| < ε / 6 :=
        hη α hα_close r
      have hφ_eq : φc r = gaussAbsCDF (|r| * c) := by
        change gaussAbsCDF (c * |r|) = gaussAbsCDF (|r| * c); rw [mul_comm]
      rw [hφ_eq]
      calc
        |symWalkCDF (n - M) |signSum u| - gaussAbsCDF (|r| * c)|
            = |(symWalkCDF (n - M) |signSum u| - gaussAbsCDF (|r| * α)) +
                (gaussAbsCDF (|r| * α) - gaussAbsCDF (|r| * c))| := by ring_nf
        _ ≤ |symWalkCDF (n - M) |signSum u| - gaussAbsCDF (|r| * α)| +
              |gaussAbsCDF (|r| * α) - gaussAbsCDF (|r| * c)| := abs_add_le _ _
        _ < ε / 6 + ε / 6 := add_lt_add h1 h2
        _ = ε / 3 := by ring
    have havg1 : |condMajProb M (n - M) -
        (2 ^ M : ℝ)⁻¹ * ∑ u : BitString M, φc (signSum u / Real.sqrt (M : ℝ))| < ε / 3 := by
      rw [condMajProb, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 ^ M : ℝ)⁻¹)]
      calc
        (2 ^ M : ℝ)⁻¹ * |∑ u : BitString M,
            (symWalkCDF (n - M) |signSum u| - φc (signSum u / Real.sqrt (M : ℝ)))|
            ≤ (2 ^ M : ℝ)⁻¹ * ∑ u : BitString M,
                |symWalkCDF (n - M) |signSum u| - φc (signSum u / Real.sqrt (M : ℝ))| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ < (2 ^ M : ℝ)⁻¹ * ∑ _u : BitString M, (ε / 3) := by
              refine mul_lt_mul_of_pos_left ?_ (by positivity)
              exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦ hstep_walk u
        _ = ε / 3 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul]
              push_cast
              have h2M : (2 : ℝ) ^ M ≠ 0 := by positivity
              field_simp [h2M]
    have havg2 : |(2 ^ M : ℝ)⁻¹ * ∑ u : BitString M, φc (signSum u / Real.sqrt (M : ℝ)) - L| <
        ε / 6 := by
      have hgen : ∀ a m1' : ℕ, a = m1' + 1 → M_clt ≤ m1' →
          |(2 ^ a : ℝ)⁻¹ * ∑ u : BitString a, φc (signSum u / Real.sqrt (a : ℝ)) - L| < ε / 6 := by
        rintro _ m1' rfl hm1'
        have h := hM_clt m1' hm1'
        rw [Real.dist_eq, hL_int] at h
        simpa [Nat.cast_add, Nat.cast_one] using h
      exact hgen M m1 hm1 hm1_ge
    exact (abs_sub_le (condMajProb M (n - M))
      ((2 ^ M : ℝ)⁻¹ * ∑ u : BitString M, φc (signSum u / Real.sqrt (M : ℝ))) L).trans_lt
      (by linarith)
  have hbad_weight : ∑ M ∈ bad, (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) < ε / 4 := by
    calc
      ∑ M ∈ bad, (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M)
          ≤ p * (1 - p) / ((n : ℝ) * δ ^ 2) :=
            sum_binom_tail_le hn_pos hp_pos.le hp.2.le hδ_pos
      _ < ε / 4 := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (ε / 4) * δ ^ 2)).mp
              (lt_trans hK2 hn_ge_K2)
            linarith
  have hL_mem : 0 ≤ L ∧ L ≤ 1 := by
    have h1 := Real.arctan_nonneg.mpr hc_pos.le
    have h2 := (Real.arctan_lt_pi_div_two c).le
    have hpi := Real.pi_pos
    exact ⟨by positivity, by
      dsimp only [L]
      calc
        2 / Real.pi * Real.arctan c ≤ 2 / Real.pi * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 := by field_simp [hpi.ne']⟩
  have hbad_diff : ∀ M ∈ bad, |condMajProb M (n - M) - L| ≤ 1 := fun M _ ↦
    abs_le.mpr ⟨by linarith [condMajProb_nonneg M (n - M), hL_mem.2],
      by linarith [condMajProb_le_one M (n - M), hL_mem.1]⟩
  calc
    |∑ M ∈ Finset.range (n + 1),
        (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * (condMajProb M (n - M) - L)|
        ≤ ∑ M ∈ Finset.range (n + 1),
            |(n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * (condMajProb M (n - M) - L)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ M ∈ good, (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * |condMajProb M (n - M) - L| +
          ∑ M ∈ bad,
            (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * |condMajProb M (n - M) - L| := by
          rw [← hunion, Finset.sum_union hdisj]
          congr 1 <;> refine Finset.sum_congr rfl fun M _ ↦ by
            rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (∑ M ∈ good, (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * (ε / 2)) +
          ∑ M ∈ bad, (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) * 1 := by
          gcongr with M hM M hM
          · exact (hgood_bound M hM).le
          · exact hbad_diff M hM
    _ ≤ 1 * (ε / 2) + (∑ M ∈ bad, (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M)) := by
          rw [← Finset.sum_mul, Finset.sum_congr rfl fun M _ ↦ mul_one _]
          gcongr
          calc
            ∑ M ∈ good, (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M)
                ≤ ∑ M ∈ Finset.range (n + 1), (n.choose M : ℝ) * p ^ M * (1 - p) ^ (n - M) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
                positivity
            _ = 1 := sum_binom_weights_eq_one n p
    _ < ε := by linarith

end GaussianAndCLT

end Papers.arxiv_2603_05452
