module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Niedbala Giraudin, "The proportion of
   polynomials over F_2 with positive orthogonal multiplicity", arXiv:2610.02352,
   https://arxiv.org/abs/2610.02352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2610_02352.BlackburnDichotomy

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Euler Product $H(x)$, Zeta Normalization, Moment Conjecture, and Asymptotic Corollary

This module formalizes the Euler product $H(x)$ over nonlinear monic irreducibles of
$\mathbb{F}_2[T]$, its absolute logarithmic convergence for $x > -4$, the unconditional zeta
identity $\zeta_{\mathbb{A}}(2) = \sum_{f\ \mathrm{monic}} |f|^{-2} = 2$ and Euler product
normalization $H(1) = 1$, the moment asymptotic conjecture for
$\sum_{\deg f = d} m(f) x^{\omega_0(f)}$, its unconditional verification at $x = 1$, and the
conditional asymptotic formula $p(d) \sim L\, d^{-1/2}$ answering Blackburn's question.

## Main declarations

- `Papers.«arxiv-2610.02352».MonicIrreducible`,
  `Papers.«arxiv-2610.02352».NonLinearMonicIrreducible`: index types of monic irreducible and
  degree-`≥ 2` monic irreducible polynomials in $\mathbb{F}_2[T]$.
- `Papers.«arxiv-2610.02352».eulerFactor`, `Papers.«arxiv-2610.02352».momentConstantH`: local
  Euler factors $(1 + x/|P|)(1 - 1/|P|)^x$ and the global product $H(x)$.
- `Papers.«arxiv-2610.02352».summable_abs_log_eulerFactor`,
  `Papers.«arxiv-2610.02352».hasProd_eulerFactor_exp`,
  `Papers.«arxiv-2610.02352».multipliable_eulerFactor`: $O(|P|^{-2})$ logarithmic bound and
  unconditional absolute convergence of the Euler product for $x > -4$.
- `Papers.«arxiv-2610.02352».hasSum_inv_polyNorm_sq_monic`,
  `Papers.«arxiv-2610.02352».momentConstantH_one`: $\zeta_{\mathbb{A}}(2) = 2$, Euler product of
  $\zeta_{\mathbb{A}}(2)^{-1} = 1/2$, and $H(1) = 1$.
- `Papers.«arxiv-2610.02352».orthoMomentSum`,
  `Papers.«arxiv-2610.02352».OrthogonalMomentConjectureAt`,
  `Papers.«arxiv-2610.02352».OrthogonalMomentConjecture`,
  `Papers.«arxiv-2610.02352».orthogonalMomentConjectureAt_one`: the twisted moment sum, moment
  conjecture, and unconditional proof at $x = 1$.
- `Papers.«arxiv-2610.02352».blackburnConstantL`,
  `Papers.«arxiv-2610.02352».posOrthoProp_isEquivalent_of_conjecture`,
  `Papers.«arxiv-2610.02352».tendsto_posOrthoProp_zero_of_conjecture`: the constant $L$ and the
  conditional asymptotic $p(d) \sim L\, d^{-1/2}$ (in particular $p(d) \to 0$).

## Source correspondence

`main.tex` Section 1, lines 152–197: Conjecture 4 (`conj`,
L154–167), Proposition 5 (`prop:H1`, L173–182), and Corollary 6 (`cor`, L184–196). All
unconditional declarations depend only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_02352

open Polynomial Filter Asymptotics

/-! ### Prime Index Types and Local Euler Factors -/

/-- The type of monic irreducible polynomials in $\mathbb{F}_2[T]$. -/
abbrev MonicIrreducible : Type := {P : F2Poly // P.Monic ∧ Irreducible P}

/-- The type of nonlinear (`2 ≤ natDegree`) monic irreducible polynomials in $\mathbb{F}_2[T]$. -/
abbrev NonLinearMonicIrreducible : Type :=
  {P : F2Poly // P.Monic ∧ Irreducible P ∧ 2 ≤ P.natDegree}

/-- For a monic polynomial `f` over $\mathbb{F}_2$, its norm `f.polyNorm` equals
`2 ^ f.natDegree`. -/
theorem f2Poly_polyNorm_of_monic {f : F2Poly} (hf : f.Monic) :
    f.polyNorm = 2 ^ f.natDegree := by
  rw [hf.polyNorm, Nat.card_zmod]

/-- Every monic irreducible polynomial over $\mathbb{F}_2$ has norm at least `2`. -/
theorem two_le_polyNorm_monicIrreducible (P : MonicIrreducible) :
    2 ≤ P.1.polyNorm :=
  Polynomial.two_le_polyNorm_of_natDegree_pos P.2.2.natDegree_pos

/-- Every nonlinear monic irreducible polynomial over $\mathbb{F}_2$ has norm at least `4`. -/
theorem four_le_polyNorm_nonLinearMonicIrreducible (P : NonLinearMonicIrreducible) :
    4 ≤ P.1.polyNorm := by
  rw [f2Poly_polyNorm_of_monic P.2.1]
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ P.1.natDegree := Nat.pow_le_pow_right (by norm_num) P.2.2.2

/-- Local Euler factor `(1 + x / |P|) * (1 - 1 / |P|) ^ x` at a nonlinear monic irreducible `P`
of $\mathbb{F}_2[T]$. -/
noncomputable def eulerFactor (x : ℝ) (P : NonLinearMonicIrreducible) : ℝ :=
  (1 + x / (P.1.polyNorm : ℝ)) * (1 - 1 / (P.1.polyNorm : ℝ)) ^ x

/-- Definitional unfolding of `eulerFactor`. -/
theorem eulerFactor_def (x : ℝ) (P : NonLinearMonicIrreducible) :
    eulerFactor x P = (1 + x / (P.1.polyNorm : ℝ)) * (1 - 1 / (P.1.polyNorm : ℝ)) ^ x := by
  rfl

/-- Positivity of `eulerFactor x P` for every `x > -4` and nonlinear monic irreducible `P`. -/
theorem eulerFactor_pos {x : ℝ} (hx : -4 < x) (P : NonLinearMonicIrreducible) :
    0 < eulerFactor x P := by
  rw [eulerFactor_def]
  have hQ4 : (4 : ℝ) ≤ (P.1.polyNorm : ℝ) := by
    exact_mod_cast four_le_polyNorm_nonLinearMonicIrreducible P
  have hQpos : (0 : ℝ) < (P.1.polyNorm : ℝ) := by linarith
  have h1 : 0 < 1 + x / (P.1.polyNorm : ℝ) := by
    have hnum : 0 < (P.1.polyNorm : ℝ) + x := by linarith
    have heq : 1 + x / (P.1.polyNorm : ℝ) = ((P.1.polyNorm : ℝ) + x) / (P.1.polyNorm : ℝ) := by
      field_simp
    rw [heq]
    exact div_pos hnum hQpos
  have h2 : 0 < 1 - 1 / (P.1.polyNorm : ℝ) := by
    have hinv : 1 / (P.1.polyNorm : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hQ4
    linarith
  exact mul_pos h1 (Real.rpow_pos_of_pos h2 x)

/-! ### Zeta Function $\zeta_{\mathbb{A}}(2) = 2$ and Absolute Convergence of $H(x)$ -/

private noncomputable def monicPolysUpTo (D : ℕ) : Finset F2Poly :=
  (Finset.range (D + 1)).biUnion (Polynomial.monicPolysOfNatDegree (ZMod 2))

private lemma mem_monicPolysUpTo_iff {D : ℕ} {f : F2Poly} :
    f ∈ monicPolysUpTo D ↔ f.Monic ∧ f.natDegree ≤ D := by
  simp only [monicPolysUpTo, Finset.mem_biUnion, Finset.mem_range,
    Polynomial.mem_monicPolysOfNatDegree]
  exact ⟨fun ⟨d, hd, hfm, hfd⟩ ↦ ⟨hfm, by omega⟩,
    fun ⟨hfm, hle⟩ ↦ ⟨f.natDegree, by omega, hfm, rfl⟩⟩

private noncomputable def monicIrreduciblesUpTo (D : ℕ) : Finset MonicIrreducible := by
  classical
  exact (monicPolysUpTo D).subtype (fun P : F2Poly ↦ P.Monic ∧ Irreducible P)

private lemma mem_monicIrreduciblesUpTo_iff {D : ℕ} {P : MonicIrreducible} :
    P ∈ monicIrreduciblesUpTo D ↔ P.1.natDegree ≤ D := by
  classical
  unfold monicIrreduciblesUpTo
  rw [Finset.mem_subtype, mem_monicPolysUpTo_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨P.2.1, h⟩⟩

private noncomputable def nonLinearIrreduciblesUpTo (D : ℕ) :
    Finset NonLinearMonicIrreducible := by
  classical
  exact (monicPolysUpTo D).subtype
    (fun P : F2Poly ↦ P.Monic ∧ Irreducible P ∧ 2 ≤ P.natDegree)

private lemma mem_nonLinearIrreduciblesUpTo_iff {D : ℕ} {P : NonLinearMonicIrreducible} :
    P ∈ nonLinearIrreduciblesUpTo D ↔ P.1.natDegree ≤ D := by
  classical
  unfold nonLinearIrreduciblesUpTo
  rw [Finset.mem_subtype, mem_monicPolysUpTo_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨P.2.1, h⟩⟩

private lemma sum_inv_polyNorm_sq_monicPolysOfNatDegree (d : ℕ) :
    ∑ f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d, ((f.polyNorm : ℝ) ^ 2)⁻¹ =
      ((1 : ℝ) / 2) ^ d := by
  have hcongr : ∑ f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d, ((f.polyNorm : ℝ) ^ 2)⁻¹ =
      ∑ _f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d, (((2 : ℝ) ^ d) ^ 2)⁻¹ := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    obtain ⟨hfm, hfd⟩ := (Polynomial.mem_monicPolysOfNatDegree d).mp hf
    rw [f2Poly_polyNorm_of_monic hfm, hfd, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcongr, Finset.sum_const, Polynomial.card_monicPolysOfNatDegree, Nat.card_zmod,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  calc (2 : ℝ) ^ d * (((2 : ℝ) ^ d) ^ 2)⁻¹
      = (2 : ℝ) ^ d * ((2 : ℝ) ^ d * (2 : ℝ) ^ d)⁻¹ := by rw [sq]
    _ = ((2 : ℝ) ^ d)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    _ = ((1 : ℝ) / 2) ^ d := by rw [one_div, inv_pow]

/-- Exact zeta evaluation $\zeta_{\mathbb{A}}(2) = \sum_{f\ \mathrm{monic}} |f|^{-2} = 2$ over
$\mathbb{F}_2[T]$. -/
theorem hasSum_inv_polyNorm_sq_monic :
    HasSum (fun f : {f : F2Poly // f.Monic} ↦ ((f.1.polyNorm : ℝ) ^ 2)⁻¹) 2 := by
  let e : (Σ d : ℕ, {f : F2Poly // f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d}) ≃
      {f : F2Poly // f.Monic} :=
    { toFun := fun p ↦ ⟨p.2.1, ((Polynomial.mem_monicPolysOfNatDegree p.1).mp p.2.2).1⟩
      invFun := fun f ↦
        ⟨f.1.natDegree, ⟨f.1, (Polynomial.mem_monicPolysOfNatDegree _).mpr ⟨f.2, rfl⟩⟩⟩
      left_inv := fun ⟨d, ⟨f, hf⟩⟩ ↦ by
        have hd : f.natDegree = d := ((Polynomial.mem_monicPolysOfNatDegree d).mp hf).2
        cases hd
        rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.hasSum_iff]
  let g : (Σ d : ℕ, {f : F2Poly // f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d}) → ℝ :=
    (fun f : {f : F2Poly // f.Monic} ↦ ((f.1.polyNorm : ℝ) ^ 2)⁻¹) ∘ e
  have hslice : ∀ d : ℕ, HasSum (fun c ↦ g ⟨d, c⟩) (((1 : ℝ) / 2) ^ d) := by
    intro d
    have hfin := hasSum_fintype (fun c : {f // f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d} ↦
      g ⟨d, c⟩)
    have hval : (∑ c : {f // f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d}, g ⟨d, c⟩) =
        ((1 : ℝ) / 2) ^ d := by
      change (∑ c : {f // f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d},
        ((c.1.polyNorm : ℝ) ^ 2)⁻¹) = ((1 : ℝ) / 2) ^ d
      rw [Finset.sum_coe_sort _ (fun f : F2Poly ↦ ((f.polyNorm : ℝ) ^ 2)⁻¹)]
      exact sum_inv_polyNorm_sq_monicPolysOfNatDegree d
    rwa [hval] at hfin
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p ↦ by
    change 0 ≤ (((e p).1.polyNorm : ℝ) ^ 2)⁻¹
    positivity
  have hg_sum : Summable g := by
    rw [summable_sigma_of_nonneg hg_nonneg]
    refine ⟨fun d ↦ (hslice d).summable, ?_⟩
    have htsum : (fun d : ℕ ↦ ∑' c, g ⟨d, c⟩) = fun d : ℕ ↦ ((1 : ℝ) / 2) ^ d :=
      funext fun d ↦ (hslice d).tsum_eq
    rw [htsum]
    exact hasSum_geometric_two.summable
  exact HasSum.sigma_of_hasSum hasSum_geometric_two hslice hg_sum

/-- Summability of `|f| ^ (-2)` over all monic polynomials `f` in $\mathbb{F}_2[T]$. -/
theorem summable_inv_polyNorm_sq_monic :
    Summable (fun f : {f : F2Poly // f.Monic} ↦ ((f.1.polyNorm : ℝ) ^ 2)⁻¹) :=
  hasSum_inv_polyNorm_sq_monic.summable

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hu_bounds := abs_le.mp hu
  have hpos : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) - u ≤ 0 := by
    have h1 := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlow : -2 * u ^ 2 ≤ Real.log (1 + u) - u := by
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : u - 2 * u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      have hprod : (u - 2 * u ^ 2) * (1 + u) ≤ u := by nlinarith
      have h1u : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
      rw [h1u, le_div_iff₀ hpos]
      exact hprod
    linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma abs_log_eulerFactor_le_of_two_mul_abs_le {x : ℝ} (P : NonLinearMonicIrreducible)
    (hQ : 2 * |x| ≤ (P.1.polyNorm : ℝ)) :
    |Real.log (eulerFactor x P)| ≤ (2 * x ^ 2 + 2 * |x|) / (P.1.polyNorm : ℝ) ^ 2 := by
  have hQ4_raw : (4 : ℝ) ≤ (P.1.polyNorm : ℝ) := by
    exact_mod_cast four_le_polyNorm_nonLinearMonicIrreducible P
  set Q : ℝ := (P.1.polyNorm : ℝ)
  have hQ4 : (4 : ℝ) ≤ Q := hQ4_raw
  have hQpos : 0 < Q := by linarith
  have hu1 : |x / Q| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hQpos, div_le_iff₀ hQpos]
    linarith
  have hu2 : |-(1 / Q)| ≤ 1 / 2 := by
    rw [abs_neg, abs_div, abs_one, abs_of_pos hQpos, div_le_iff₀ hQpos]
    linarith
  have hp1 : 0 < 1 + x / Q := by
    have := (abs_le.mp hu1).1
    linarith
  have hp2 : 0 < 1 - 1 / Q := by
    have := (abs_le.mp hu2).1
    linarith
  have hlog : Real.log (eulerFactor x P) =
      (Real.log (1 + x / Q) - x / Q) + x * (Real.log (1 + -(1 / Q)) - -(1 / Q)) := by
    rw [eulerFactor_def, Real.log_mul hp1.ne' (Real.rpow_pos_of_pos hp2 x).ne',
      Real.log_rpow hp2]
    have hsub : (1 - 1 / Q : ℝ) = 1 + -(1 / Q) := by ring
    rw [hsub]
    ring
  rw [hlog]
  calc |(Real.log (1 + x / Q) - x / Q) + x * (Real.log (1 + -(1 / Q)) - -(1 / Q))|
      ≤ |Real.log (1 + x / Q) - x / Q| + |x * (Real.log (1 + -(1 / Q)) - -(1 / Q))| :=
        abs_add_le _ _
    _ = |Real.log (1 + x / Q) - x / Q| + |x| * |Real.log (1 + -(1 / Q)) - -(1 / Q)| := by
        rw [abs_mul]
    _ ≤ 2 * (x / Q) ^ 2 + |x| * (2 * (-(1 / Q)) ^ 2) := by
        gcongr
        · exact abs_log_one_add_sub_le hu1
        · exact abs_log_one_add_sub_le hu2
    _ = (2 * x ^ 2 + 2 * |x|) / Q ^ 2 := by ring

/-- Positivity and quadratic $O(|P|^{-2})$ bound on `|Real.log (eulerFactor x P)|` uniformly over
all nonlinear monic irreducibles `P` for fixed `x > -4`. -/
theorem exists_abs_log_eulerFactor_le {x : ℝ} (hx : -4 < x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : NonLinearMonicIrreducible,
      0 < eulerFactor x P ∧ |Real.log (eulerFactor x P)| ≤ C / (P.1.polyNorm : ℝ) ^ 2 := by
  classical
  let D : ℕ := Nat.ceil (2 * |x|)
  let S : Finset NonLinearMonicIrreducible := nonLinearIrreduciblesUpTo D
  let term : NonLinearMonicIrreducible → ℝ :=
    fun Q ↦ |Real.log (eulerFactor x Q)| * (Q.1.polyNorm : ℝ) ^ 2
  let C : ℝ := (2 * x ^ 2 + 2 * |x|) + ∑ Q ∈ S, term Q
  have hC_nonneg : 0 ≤ C := by
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun Q _ ↦ ?_)
    dsimp only [term]
    positivity
  refine ⟨C, hC_nonneg, fun P ↦ ⟨eulerFactor_pos hx P, ?_⟩⟩
  have hQ4 : (4 : ℝ) ≤ (P.1.polyNorm : ℝ) := by
    exact_mod_cast four_le_polyNorm_nonLinearMonicIrreducible P
  have hQsq_pos : 0 < (P.1.polyNorm : ℝ) ^ 2 := by positivity
  by_cases hmem : P ∈ S
  · have hterm : term P ≤ ∑ Q ∈ S, term Q :=
      Finset.single_le_sum (fun Q _ ↦ by dsimp only [term]; positivity) hmem
    have hleC : |Real.log (eulerFactor x P)| * (P.1.polyNorm : ℝ) ^ 2 ≤ C := by
      have h0 : 0 ≤ 2 * x ^ 2 + 2 * |x| := by positivity
      change term P ≤ (2 * x ^ 2 + 2 * |x|) + ∑ Q ∈ S, term Q
      linarith
    rwa [le_div_iff₀ hQsq_pos]
  · rw [mem_nonLinearIrreduciblesUpTo_iff] at hmem
    have hD_lt : D < P.1.natDegree := Nat.lt_of_not_ge hmem
    have hdeg_le_pow : P.1.natDegree ≤ P.1.polyNorm := by
      rw [f2Poly_polyNorm_of_monic P.2.1]
      exact Nat.le_of_lt Nat.lt_two_pow_self
    have h2x_le : 2 * |x| ≤ (P.1.polyNorm : ℝ) := by
      calc 2 * |x| ≤ (D : ℝ) := Nat.le_ceil _
        _ ≤ (P.1.natDegree : ℝ) := by exact_mod_cast hD_lt.le
        _ ≤ (P.1.polyNorm : ℝ) := by exact_mod_cast hdeg_le_pow
    have hmain := abs_log_eulerFactor_le_of_two_mul_abs_le P h2x_le
    have hsum_nonneg : 0 ≤ ∑ Q ∈ S, term Q :=
      Finset.sum_nonneg fun Q _ ↦ by dsimp only [term]; positivity
    exact hmain.trans (div_le_div_of_nonneg_right (by dsimp only [C]; linarith) hQsq_pos.le)

/-- Absolute convergence of the logarithmic Euler series `∑' P, |Real.log (eulerFactor x P)|`
for every `x > -4`. -/
theorem summable_abs_log_eulerFactor {x : ℝ} (hx : -4 < x) :
    Summable (fun P : NonLinearMonicIrreducible ↦ |Real.log (eulerFactor x P)|) := by
  obtain ⟨C, _, hC⟩ := exists_abs_log_eulerFactor_le hx
  let ι : NonLinearMonicIrreducible → {f : F2Poly // f.Monic} := fun P ↦ ⟨P.1, P.2.1⟩
  have hι : Function.Injective ι := fun P Q h ↦
    Subtype.ext (congrArg (fun z : {f : F2Poly // f.Monic} ↦ z.1) h)
  have hsub := summable_inv_polyNorm_sq_monic.comp_injective hι
  have hdom : Summable (fun P : NonLinearMonicIrreducible ↦ C / (P.1.polyNorm : ℝ) ^ 2) :=
    (hsub.mul_left C).congr fun P ↦ by
      dsimp only [Function.comp_apply, ι]
      rw [div_eq_mul_inv]
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun P ↦ (hC P).2) hdom

/-- Unconditional product convergence of `eulerFactor x` to the exponential of the logarithmic
series for every `x > -4`. -/
theorem hasProd_eulerFactor_exp {x : ℝ} (hx : -4 < x) :
    HasProd (eulerFactor x)
      (Real.exp (∑' P : NonLinearMonicIrreducible, Real.log (eulerFactor x P))) := by
  have hsum_log : Summable (fun P : NonLinearMonicIrreducible ↦ Real.log (eulerFactor x P)) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using summable_abs_log_eulerFactor hx)
  have hexp := hsum_log.hasSum.rexp
  have hcongr : (Real.exp ∘ fun P : NonLinearMonicIrreducible ↦ Real.log (eulerFactor x P)) =
      eulerFactor x :=
    funext fun P ↦ Real.exp_log (eulerFactor_pos hx P)
  rwa [hcongr] at hexp

/-- Unconditional multipliability of `eulerFactor x` for every `x > -4`. -/
theorem multipliable_eulerFactor {x : ℝ} (hx : -4 < x) :
    Multipliable (eulerFactor x) :=
  (hasProd_eulerFactor_exp hx).multipliable

/-- The global moment constant
`H(x) = (9 / 2) * 4 ^ (-x) * ∏' P : NonLinearMonicIrreducible, eulerFactor x P`. -/
noncomputable def momentConstantH (x : ℝ) : ℝ :=
  (9 / 2 : ℝ) * (4 : ℝ) ^ (-x) * ∏' P : NonLinearMonicIrreducible, eulerFactor x P

/-- Definitional unfolding of `momentConstantH`. -/
theorem momentConstantH_def (x : ℝ) :
    momentConstantH x =
      (9 / 2 : ℝ) * (4 : ℝ) ^ (-x) * ∏' P : NonLinearMonicIrreducible, eulerFactor x P := by
  rfl

/-- Strict positivity `0 < momentConstantH x` for every `x > -4`. -/
theorem momentConstantH_pos {x : ℝ} (hx : -4 < x) : 0 < momentConstantH x := by
  rw [momentConstantH_def, (hasProd_eulerFactor_exp hx).tprod_eq]
  exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) (-x)))
    (Real.exp_pos _)

/-! ### Euler Product of $\zeta_{\mathbb{A}}(2)$ and Exact Normalization $H(1) = 1$ -/

private lemma monic_prod_monicIrreducible {S : Finset MonicIrreducible} (g : S → ℕ) :
    (∏ P : S, P.1.1 ^ g P).Monic :=
  monic_prod_of_monic _ _ fun P _ ↦ P.1.2.1.pow (g P)

private lemma polyNorm_prod_monicIrreducible {S : Finset MonicIrreducible} (g : S → ℕ) :
    (∏ P : S, P.1.1 ^ g P).polyNorm = ∏ P : S, P.1.1.polyNorm ^ g P := by
  classical
  have hmul : ∀ s : Finset S, (∏ P ∈ s, P.1.1 ^ g P).polyNorm =
      ∏ P ∈ s, P.1.1.polyNorm ^ g P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.polyNorm_one]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Polynomial.polyNorm_mul, Polynomial.polyNorm_pow, ih,
        Finset.prod_insert ha]
  exact hmul Finset.univ

private lemma factorization_prod_monicIrreducible_apply {S : Finset MonicIrreducible} (g : S → ℕ)
    (Q : F2Poly) :
    factorization (∏ P : S, P.1.1 ^ g P) Q =
      ∑ P : S, if P.1.1 = Q then g P else 0 := by
  classical
  have hind : ∀ s : Finset S, factorization (∏ P ∈ s, P.1.1 ^ g P) Q =
      ∑ P ∈ s, if P.1.1 = Q then g P else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_ne : a.1.1 ^ g a ≠ 0 := pow_ne_zero _ a.1.2.1.ne_zero
      have hs_ne : ∏ P ∈ s, P.1.1 ^ g P ≠ 0 :=
        (monic_prod_of_monic _ _ fun P _ ↦ P.1.2.1.pow (g P)).ne_zero
      rw [Finset.prod_insert ha, factorization_mul ha_ne hs_ne, Finsupp.add_apply,
        factorization_pow, Finsupp.smul_apply, factorization_irreducible_f2Poly a.1.2.2,
        Finsupp.single_apply, smul_eq_mul, ih, Finset.sum_insert ha]
      by_cases h : a.1.1 = Q <;> simp [h]
  exact hind Finset.univ

private lemma prod_monicIrreducible_injective (S : Finset MonicIrreducible) :
    Function.Injective (fun g : S → ℕ ↦
      (⟨∏ P : S, P.1.1 ^ g P, monic_prod_monicIrreducible g⟩ : {f : F2Poly // f.Monic})) := by
  classical
  intro g₁ g₂ heq
  have hval : ∏ P : S, P.1.1 ^ g₁ P = ∏ P : S, P.1.1 ^ g₂ P := congrArg Subtype.val heq
  funext Q
  have hfac := congrArg (fun f : F2Poly ↦ factorization f Q.1.1) hval
  rw [factorization_prod_monicIrreducible_apply,
    factorization_prod_monicIrreducible_apply] at hfac
  have heval : ∀ g : S → ℕ,
      (∑ P : S, if P.1.1 = Q.1.1 then g P else 0) = g Q := by
    intro g
    have hcond : ∀ P : S, (if P.1.1 = Q.1.1 then g P else 0) = if P = Q then g P else 0 := by
      intro P
      by_cases hPQ : P = Q
      · subst hPQ; simp
      · have hval_ne : P.1.1 ≠ Q.1.1 := fun h ↦ hPQ (Subtype.ext (Subtype.ext h))
        simp [hPQ, hval_ne]
    simp [hcond]
  rwa [heval g₁, heval g₂] at hfac

private lemma eq_prod_monicIrreducible_of_subset {D : ℕ} {S : Finset MonicIrreducible}
    (hS : monicIrreduciblesUpTo D ⊆ S) {f : F2Poly} (hfm : f.Monic) (hfd : f.natDegree ≤ D) :
    let g : S → ℕ := fun P ↦ factorization f P.1.1
    (∀ P : S, g P ∈ Finset.range (D + 1)) ∧ ∏ P : S, P.1.1 ^ g P = f := by
  classical
  intro g
  refine ⟨fun P ↦ ?_, ?_⟩
  · rw [Finset.mem_range]
    have hdvd : P.1.1 ^ g P ∣ f := pow_factorization_dvd hfm.ne_zero P.1.1
    have hdeg_le : (P.1.1 ^ g P).natDegree ≤ f.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hfm.ne_zero
    rw [P.1.2.1.natDegree_pow] at hdeg_le
    have hPpos : 1 ≤ P.1.1.natDegree := P.1.2.2.natDegree_pos
    have hg_le : g P ≤ g P * P.1.1.natDegree := Nat.le_mul_of_pos_right _ hPpos
    omega
  · have hprod_monic : (∏ P : S, P.1.1 ^ g P).Monic := monic_prod_monicIrreducible g
    have hfac_eq : factorization (∏ P : S, P.1.1 ^ g P) = factorization f := by
      ext Q
      rw [factorization_prod_monicIrreducible_apply]
      by_cases hQ_supp : Q ∈ (factorization f).support
      · have hQ_nf : Q ∈ UniqueFactorizationMonoid.normalizedFactors f := by
          rwa [← Multiset.mem_toFinset, ← support_factorization]
        have hQi : Irreducible Q :=
          UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ_nf
        have hQm : Q.Monic := f2Poly_monic_of_ne_zero hQi.ne_zero
        have hQ_dvd : Q ∣ f :=
          dvd_trans (dvd_pow_self Q (Finsupp.mem_support_iff.mp hQ_supp))
            (pow_factorization_dvd hfm.ne_zero Q)
        have hQ_deg : Q.natDegree ≤ D :=
          (Polynomial.natDegree_le_of_dvd hQ_dvd hfm.ne_zero).trans hfd
        let Q_mi : MonicIrreducible := ⟨Q, hQm, hQi⟩
        have hQ_in_S : Q_mi ∈ S := hS (mem_monicIrreduciblesUpTo_iff.mpr hQ_deg)
        let Q_s : S := ⟨Q_mi, hQ_in_S⟩
        rw [Finset.sum_eq_single Q_s]
        · simp [g, Q_s, Q_mi]
        · intro P _ hne
          have hval_ne : P.1.1 ≠ Q := fun h ↦ hne (Subtype.ext (Subtype.ext h))
          simp [hval_ne]
        · intro hnot
          exact absurd (Finset.mem_univ Q_s) hnot
      · have hfQ : factorization f Q = 0 := Finsupp.notMem_support_iff.mp hQ_supp
        rw [hfQ, Finset.sum_eq_zero]
        intro P _
        by_cases hPQ : P.1.1 = Q
        · subst hPQ
          simp [g, hfQ]
        · simp [hPQ]
    have hnf_eq : UniqueFactorizationMonoid.normalizedFactors (∏ P : S, P.1.1 ^ g P) =
        UniqueFactorizationMonoid.normalizedFactors f := by
      ext Q
      have h := Finsupp.ext_iff.mp hfac_eq Q
      simpa only [factorization_eq_count] using h
    have hassoc : Associated (∏ P : S, P.1.1 ^ g P) f :=
      UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
        hprod_monic.ne_zero hfm.ne_zero |>.mpr hnf_eq
    exact Polynomial.eq_of_monic_of_associated hprod_monic hfm hassoc

private lemma prod_partial_geom_eq_sum_image [DecidableEq F2Poly] (S : Finset MonicIrreducible)
    (E : ℕ) :
    ∏ P ∈ S, ∑ e ∈ Finset.range (E + 1), (((P.1.polyNorm : ℝ) ^ 2)⁻¹) ^ e =
      ∑ f ∈ (Fintype.piFinset fun _ : S ↦ Finset.range (E + 1)).image
          (fun g : S → ℕ ↦
            (⟨∏ P : S, P.1.1 ^ g P, monic_prod_monicIrreducible g⟩ : {f : F2Poly // f.Monic})),
        ((f.1.polyNorm : ℝ) ^ 2)⁻¹ := by
  rw [← Finset.prod_coe_sort S, Finset.prod_univ_sum,
    Finset.sum_image (fun g₁ _ g₂ _ h ↦ prod_monicIrreducible_injective S h)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  change ∏ P : S, (((P.1.1.polyNorm : ℝ) ^ 2)⁻¹) ^ g P =
    ((((∏ P : S, P.1.1 ^ g P).polyNorm : ℝ) ^ 2)⁻¹)
  rw [polyNorm_prod_monicIrreducible g, Nat.cast_prod, ← Finset.prod_pow,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  rw [Nat.cast_pow, ← pow_mul, mul_comm (g P) 2, pow_mul, inv_pow]

/-- Euler product identity for $\zeta_{\mathbb{A}}(2)$ over all monic irreducibles of
$\mathbb{F}_2[T]$: `∏' P : MonicIrreducible, (1 - |P| ^ (-2))⁻¹ = 2`. -/
theorem hasProd_inv_one_sub_inv_polyNorm_sq :
    HasProd (fun P : MonicIrreducible ↦ (1 - ((P.1.polyNorm : ℝ) ^ 2)⁻¹)⁻¹) 2 := by
  classical
  set r : MonicIrreducible → ℝ := fun P ↦ ((P.1.polyNorm : ℝ) ^ 2)⁻¹
  have hr_nonneg : ∀ P : MonicIrreducible, 0 ≤ r P := fun P ↦ by positivity
  have hr_lt_one : ∀ P : MonicIrreducible, r P < 1 := fun P ↦ by
    have h2 : (2 : ℝ) ≤ (P.1.polyNorm : ℝ) := by
      exact_mod_cast two_le_polyNorm_monicIrreducible P
    have hsq : (4 : ℝ) ≤ (P.1.polyNorm : ℝ) ^ 2 := by nlinarith
    calc r P = ((P.1.polyNorm : ℝ) ^ 2)⁻¹ := rfl
      _ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hsq
      _ < 1 := by norm_num
  have hpart_le_two : ∀ (S : Finset MonicIrreducible) (E : ℕ),
      ∏ P ∈ S, ∑ e ∈ Finset.range (E + 1), r P ^ e ≤ 2 := by
    intro S E
    rw [prod_partial_geom_eq_sum_image S E, ← hasSum_inv_polyNorm_sq_monic.tsum_eq]
    exact Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) summable_inv_polyNorm_sq_monic
  have hprod_le_two : ∀ S : Finset MonicIrreducible, ∏ P ∈ S, (1 - r P)⁻¹ ≤ 2 := by
    intro S
    have htend : Tendsto (fun E : ℕ ↦ ∏ P ∈ S, ∑ e ∈ Finset.range (E + 1), r P ^ e)
        atTop (nhds (∏ P ∈ S, (1 - r P)⁻¹)) := by
      refine tendsto_finsetProd S fun P _ ↦ ?_
      have hgeom := (hasSum_geometric_of_lt_one (hr_nonneg P) (hr_lt_one P)).tendsto_sum_nat
      exact hgeom.comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto htend (Filter.Eventually.of_forall (hpart_le_two S))
  have hlower : ∀ (D : ℕ) (S : Finset MonicIrreducible),
      monicIrreduciblesUpTo D ⊆ S →
      ∑ d ∈ Finset.range (D + 1), ((1 : ℝ) / 2) ^ d ≤ ∏ P ∈ S, (1 - r P)⁻¹ := by
    intro D S hS
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (D + 1)) : Set ℕ)
        (Polynomial.monicPolysOfNatDegree (ZMod 2)) := by
      intro d₁ _ d₂ _ hne
      refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
      rw [← ((Polynomial.mem_monicPolysOfNatDegree d₁).mp hf₁).2,
        ((Polynomial.mem_monicPolysOfNatDegree d₂).mp hf₂).2]
    have hM_sum : ∑ f ∈ monicPolysUpTo D, ((f.polyNorm : ℝ) ^ 2)⁻¹ =
        ∑ d ∈ Finset.range (D + 1), ((1 : ℝ) / 2) ^ d := by
      rw [monicPolysUpTo, Finset.sum_biUnion hdisj]
      exact Finset.sum_congr rfl fun d _ ↦ sum_inv_polyNorm_sq_monicPolysOfNatDegree d
    let imgM : Finset {f : F2Poly // f.Monic} :=
      (Fintype.piFinset fun _ : S ↦ Finset.range (D + 1)).image
        (fun g : S → ℕ ↦ ⟨∏ P : S, P.1.1 ^ g P, monic_prod_monicIrreducible g⟩)
    have hsub : monicPolysUpTo D ⊆ imgM.image Subtype.val := by
      intro f hf
      obtain ⟨hfm, hfd⟩ := mem_monicPolysUpTo_iff.mp hf
      obtain ⟨hg_range, hg_prod⟩ := eq_prod_monicIrreducible_of_subset hS hfm hfd
      refine Finset.mem_image.mpr ⟨⟨f, hfm⟩, ?_, rfl⟩
      refine Finset.mem_image.mpr ⟨fun P ↦ factorization f P.1.1,
        Fintype.mem_piFinset.mpr hg_range, Subtype.ext hg_prod⟩
    have hle_part : ∑ d ∈ Finset.range (D + 1), ((1 : ℝ) / 2) ^ d ≤
        ∏ P ∈ S, ∑ e ∈ Finset.range (D + 1), r P ^ e := by
      rw [← hM_sum, prod_partial_geom_eq_sum_image S D]
      calc ∑ f ∈ monicPolysUpTo D, ((f.polyNorm : ℝ) ^ 2)⁻¹
          ≤ ∑ f ∈ imgM.image Subtype.val, ((f.polyNorm : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = ∑ f ∈ imgM, ((f.1.polyNorm : ℝ) ^ 2)⁻¹ :=
            Finset.sum_image fun a _ b _ h ↦ Subtype.ext h
    refine hle_part.trans ?_
    gcongr with P
    have hgeom := hasSum_geometric_of_lt_one (hr_nonneg P) (hr_lt_one P)
    rw [← hgeom.tsum_eq]
    exact Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) hgeom.summable
  change Tendsto (fun S : Finset MonicIrreducible ↦ ∏ P ∈ S, (1 - r P)⁻¹) atTop (nhds 2)
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun S ↦
    (hprod_le_two S).trans_lt hb⟩
  have hgeom2 := hasSum_geometric_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  obtain ⟨D, hD⟩ := (tendsto_order.mp hgeom2).1 a ha |>.exists
  filter_upwards [eventually_ge_atTop (monicIrreduciblesUpTo D)] with S hS
  exact hD.trans_le (hlower D S hS)

/-- Reciprocal Euler product over all monic irreducibles of $\mathbb{F}_2[T]$:
`∏' P : MonicIrreducible, (1 - |P| ^ (-2)) = 1 / 2`. -/
theorem hasProd_one_sub_inv_polyNorm_sq :
    HasProd (fun P : MonicIrreducible ↦ 1 - ((P.1.polyNorm : ℝ) ^ 2)⁻¹) (1 / 2) := by
  have h := HasProd.inv₀ hasProd_inv_one_sub_inv_polyNorm_sq (by norm_num : (2 : ℝ) ≠ 0)
  simpa [one_div] using h

private lemma irreducible_of_monic_natDegree_one {p : F2Poly} (hp : p.Monic)
    (hd : p.natDegree = 1) : Irreducible p := by
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hp.ne_zero)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hp.ne_zero)
  have hsum : a.natDegree + b.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hd]
  rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha_deg | hb_deg
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
    exact isUnit_C.mpr (IsUnit.mk0 _ (by rwa [Polynomial.eq_C_of_natDegree_eq_zero ha_deg,
      ne_eq, C_eq_zero] at ha0))
  · right
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
    exact isUnit_C.mpr (IsUnit.mk0 _ (by rwa [Polynomial.eq_C_of_natDegree_eq_zero hb_deg,
      ne_eq, C_eq_zero] at hb0))

private noncomputable def monicIrreducibleEquiv :
    Bool ⊕ NonLinearMonicIrreducible ≃ MonicIrreducible where
  toFun
    | .inl false => ⟨X, monic_X, irreducible_of_monic_natDegree_one monic_X natDegree_X⟩
    | .inl true =>
      have h : (X + 1 : F2Poly).Monic ∧ (X + 1 : F2Poly).natDegree = 1 := by
        simpa [map_one] using monic_and_natDegree_X_add_C 1
      ⟨X + 1, h.1, irreducible_of_monic_natDegree_one h.1 h.2⟩
    | .inr P => ⟨P.1, P.2.1, P.2.2.1⟩
  invFun P :=
    if hdeg : 2 ≤ P.1.natDegree then
      .inr ⟨P.1, P.2.1, P.2.2, hdeg⟩
    else
      .inl (decide (P.1.coeff 0 = 1))
  left_inv x := by
    rcases x with (_ | _) | P
    · simp [natDegree_X]
    · have hd1 : (X + 1 : F2Poly).natDegree = 1 := by
        have h := (monic_and_natDegree_X_add_C 1).2
        rwa [map_one] at h
      simp [hd1]
    · simp only [P.2.2.2, ↓reduceDIte]
  right_inv P := by
    by_cases hdeg : 2 ≤ P.1.natDegree
    · simp only [hdeg, ↓reduceDIte]
    · simp only [hdeg, ↓reduceDIte]
      have hd1 : P.1.natDegree = 1 := by
        have := P.2.2.natDegree_pos
        omega
      rcases (monic_and_natDegree_one_iff P.1).mp ⟨P.2.1, hd1⟩ with hX | hX1
      · apply Subtype.ext
        simp [hX]
      · apply Subtype.ext
        simp [hX1]

/-- At `x = 1`, each local Euler factor simplifies to `1 - |P| ^ (-2)`. -/
theorem eulerFactor_one (P : NonLinearMonicIrreducible) :
    eulerFactor 1 P = 1 - ((P.1.polyNorm : ℝ) ^ 2)⁻¹ := by
  rw [eulerFactor_def, Real.rpow_one]
  ring

/-- The nonlinear Euler product at `x = 1` evaluates to `8 / 9`. -/
theorem tprod_eulerFactor_one :
    (∏' P : NonLinearMonicIrreducible, eulerFactor 1 P) = 8 / 9 := by
  let g : MonicIrreducible → ℝ := fun P ↦ 1 - ((P.1.polyNorm : ℝ) ^ 2)⁻¹
  have hg_all : HasProd (g ∘ monicIrreducibleEquiv) (1 / 2) :=
    monicIrreducibleEquiv.hasProd_iff.mpr hasProd_one_sub_inv_polyNorm_sq
  have hinl : HasProd ((g ∘ monicIrreducibleEquiv) ∘ Sum.inl) (9 / 16) := by
    have hfin := hasProd_fintype ((g ∘ monicIrreducibleEquiv) ∘ Sum.inl)
    have hval : (∏ b : Bool, ((g ∘ monicIrreducibleEquiv) ∘ Sum.inl) b) = 9 / 16 := by
      rw [Fintype.prod_bool]
      have hX : (X : F2Poly).polyNorm = 2 := by
        rw [f2Poly_polyNorm_of_monic monic_X, natDegree_X, pow_one]
      have hX1 : (X + 1 : F2Poly).polyNorm = 2 := by
        have h : (X + 1 : F2Poly).Monic ∧ (X + 1 : F2Poly).natDegree = 1 := by
          simpa [map_one] using monic_and_natDegree_X_add_C 1
        rw [f2Poly_polyNorm_of_monic h.1, h.2, pow_one]
      simp only [Function.comp_apply, g, monicIrreducibleEquiv, Equiv.coe_fn_mk, hX, hX1]
      norm_num
    rwa [hval] at hfin
  have hinr_eq : ((g ∘ monicIrreducibleEquiv) ∘ Sum.inr) = eulerFactor 1 := by
    ext P
    exact (eulerFactor_one P).symm
  have hinr : HasProd ((g ∘ monicIrreducibleEquiv) ∘ Sum.inr)
      (∏' P : NonLinearMonicIrreducible, eulerFactor 1 P) := by
    rw [hinr_eq]
    exact (multipliable_eulerFactor (by norm_num : (-4 : ℝ) < 1)).hasProd
  have hsum := HasProd.sum hinl hinr
  have heq : (9 / 16 : ℝ) * (∏' P : NonLinearMonicIrreducible, eulerFactor 1 P) = 1 / 2 :=
    hsum.unique hg_all
  linarith

/-- Unconditional zeta normalization of the global Euler product constant: `H(1) = 1`. -/
theorem momentConstantH_one : momentConstantH 1 = 1 := by
  rw [momentConstantH_def, tprod_eulerFactor_one]
  have h4 : (4 : ℝ) ^ (-(1 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_one]
    norm_num
  rw [h4]
  norm_num

/-! ### Twisted Moment Conjecture and Unconditional Case $x = 1$ -/

/-- Degree-`d` orthogonal multiplicity moment sum
`∑_{f monic, deg f = d} m(f) * x ^ ω₀(f)`. -/
noncomputable def orthoMomentSum (x : ℝ) (d : ℕ) : ℝ :=
  ∑ f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d,
    (orthoMultiplicity f : ℝ) * x ^ (omega0 f : ℝ)

/-- Definitional unfolding of `orthoMomentSum`. -/
theorem orthoMomentSum_def (x : ℝ) (d : ℕ) :
    orthoMomentSum x d =
      ∑ f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d,
        (orthoMultiplicity f : ℝ) * x ^ (omega0 f : ℝ) := by
  rfl

/-- Natural-power form of `orthoMomentSum x d`: `x ^ (omega0 f : ℝ) = x ^ omega0 f`. -/
theorem orthoMomentSum_eq_sum_pow (x : ℝ) (d : ℕ) :
    orthoMomentSum x d =
      ∑ f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d,
        (orthoMultiplicity f : ℝ) * x ^ omega0 f := by
  rw [orthoMomentSum_def]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Real.rpow_natCast]

/-- Asymptotic moment conjecture at a single parameter `x`: as `d → ∞`,
`orthoMomentSum x d ~ 2 ^ d * H(x) * d ^ (x - 1) / Γ(x)`. -/
def OrthogonalMomentConjectureAt (x : ℝ) : Prop :=
  IsEquivalent atTop (orthoMomentSum x)
    (fun d : ℕ ↦ (2 : ℝ) ^ d * momentConstantH x * (d : ℝ) ^ (x - 1) / Real.Gamma x)

/-- Definitional unfolding of `OrthogonalMomentConjectureAt`. -/
theorem orthogonalMomentConjectureAt_def (x : ℝ) :
    OrthogonalMomentConjectureAt x =
      IsEquivalent atTop (orthoMomentSum x)
        (fun d : ℕ ↦ (2 : ℝ) ^ d * momentConstantH x * (d : ℝ) ^ (x - 1) / Real.Gamma x) := by
  rfl

/-- Equivalence characterization of `OrthogonalMomentConjectureAt`. -/
@[simp, grind =]
theorem orthogonalMomentConjectureAt_iff (x : ℝ) :
    OrthogonalMomentConjectureAt x ↔
      IsEquivalent atTop (orthoMomentSum x)
        (fun d : ℕ ↦ (2 : ℝ) ^ d * momentConstantH x * (d : ℝ) ^ (x - 1) / Real.Gamma x) := by
  rfl

/-- Full orthogonal multiplicity moment conjecture over $\mathbb{F}_2[T]$: for every real `x > 0`,
`OrthogonalMomentConjectureAt x` holds as `d → ∞`. -/
def OrthogonalMomentConjecture : Prop :=
  ∀ x : ℝ, 0 < x → OrthogonalMomentConjectureAt x

/-- Definitional unfolding of `OrthogonalMomentConjecture`. -/
theorem orthogonalMomentConjecture_def :
    OrthogonalMomentConjecture = ∀ x : ℝ, 0 < x → OrthogonalMomentConjectureAt x := by
  rfl

/-- Equivalence characterization of `OrthogonalMomentConjecture`. -/
@[simp, grind =]
theorem orthogonalMomentConjecture_iff :
    OrthogonalMomentConjecture ↔ ∀ x : ℝ, 0 < x → OrthogonalMomentConjectureAt x := by
  rfl

/-- Unconditional verification of `OrthogonalMomentConjectureAt 1`: at `x = 1`, both sides equal
`2 ^ d` for every `d ≥ 1`. -/
theorem orthogonalMomentConjectureAt_one : OrthogonalMomentConjectureAt 1 := by
  rw [orthogonalMomentConjectureAt_iff]
  refine Filter.EventuallyEq.isEquivalent ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [orthoMomentSum_eq_sum_pow]
  have hlhs : ∑ f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d,
      (orthoMultiplicity f : ℝ) * (1 : ℝ) ^ omega0 f = (2 : ℝ) ^ d := by
    simp only [one_pow, mul_one, ← Nat.cast_sum,
      sum_orthoMultiplicity_monicPolysOfNatDegree hd, Nat.cast_pow, Nat.cast_ofNat]
  rw [hlhs, momentConstantH_one, sub_self, Real.rpow_zero, Real.Gamma_one]
  ring

/-! ### Blackburn's Constant $L$ and Conditional Asymptotic for $p(d)$ -/

/-- The asymptotic constant
`L = (9 / (4 * √π)) * ∏' P, (1 + 1 / (2 * |P|)) * (1 - 1 / |P|) ^ (1 / 2)`
governing the positive-multiplicity proportion `p(d)`. -/
noncomputable def blackburnConstantL : ℝ :=
  9 / (4 * Real.sqrt Real.pi) *
    ∏' P : NonLinearMonicIrreducible,
      (1 + 1 / (2 * (P.1.polyNorm : ℝ))) * (1 - 1 / (P.1.polyNorm : ℝ)) ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `blackburnConstantL`. -/
theorem blackburnConstantL_def :
    blackburnConstantL =
      9 / (4 * Real.sqrt Real.pi) *
        ∏' P : NonLinearMonicIrreducible,
          (1 + 1 / (2 * (P.1.polyNorm : ℝ))) *
            (1 - 1 / (P.1.polyNorm : ℝ)) ^ ((1 : ℝ) / 2) := by
  rfl

/-- Relation between `blackburnConstantL` and `momentConstantH (1 / 2)`:
`L = H(1 / 2) / √π`. -/
theorem blackburnConstantL_eq_momentConstantH_half :
    blackburnConstantL = momentConstantH (1 / 2) / Real.sqrt Real.pi := by
  rw [blackburnConstantL_def, momentConstantH_def]
  have hfac : (fun P : NonLinearMonicIrreducible ↦
      (1 + 1 / (2 * (P.1.polyNorm : ℝ))) * (1 - 1 / (P.1.polyNorm : ℝ)) ^ ((1 : ℝ) / 2)) =
      eulerFactor (1 / 2) := by
    ext P
    rw [eulerFactor_def]
    congr 1
    ring
  have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [hsqrt4, one_div]
  rw [hfac, h4]
  ring

/-- Strict positivity `0 < blackburnConstantL`. -/
theorem blackburnConstantL_pos : 0 < blackburnConstantL := by
  rw [blackburnConstantL_eq_momentConstantH_half]
  exact div_pos (momentConstantH_pos (by norm_num)) (Real.sqrt_pos.mpr Real.pi_pos)

/-- Unconditional identity at `x = 1 / 2`: for every `d ≥ 1`,
`orthoMomentSum (1 / 2) d = posOrthoCount d`. -/
theorem orthoMomentSum_half_eq_posOrthoCount {d : ℕ} (hd : 1 ≤ d) :
    orthoMomentSum (1 / 2) d = (posOrthoCount d : ℝ) := by
  classical
  rw [orthoMomentSum_eq_sum_pow, posOrthoCount_def]
  have hpos_eq : posOrthoPolys d =
      (Polynomial.monicPolysOfNatDegree (ZMod 2) d).filter
        (fun f ↦ 0 < orthoMultiplicity f) := by
    ext f
    simp [mem_posOrthoPolys_iff, Polynomial.mem_monicPolysOfNatDegree, and_assoc]
  rw [hpos_eq, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  obtain ⟨hfm, hfd⟩ := (Polynomial.mem_monicPolysOfNatDegree d).mp hf
  rcases orthoMultiplicity_mem_zero_or_two_pow_omega0 hfm (hfd ▸ hd) with hm0 | hmpow
  · simp [hm0]
  · have hpos : 0 < orthoMultiplicity f := by rw [hmpow]; positivity
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), hmpow]
    push_cast
    rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]

/-- Unconditional identity at `x = 1 / 2`: for every `d ≥ 1`,
`orthoMomentSum (1 / 2) d = 2 ^ d * posOrthoProp d`. -/
theorem orthoMomentSum_half_eq_two_pow_mul_posOrthoProp {d : ℕ} (hd : 1 ≤ d) :
    orthoMomentSum (1 / 2) d = (2 : ℝ) ^ d * posOrthoProp d := by
  rw [orthoMomentSum_half_eq_posOrthoCount hd, posOrthoProp_def, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)), one_mul]

/-- Conditional asymptotic answer to Blackburn's question: assuming `OrthogonalMomentConjecture`,
`posOrthoProp d ~ blackburnConstantL * d ^ (-1 / 2)` as `d → ∞`. -/
theorem posOrthoProp_isEquivalent_of_conjecture (hconj : OrthogonalMomentConjecture) :
    IsEquivalent atTop posOrthoProp
      (fun d : ℕ ↦ blackburnConstantL * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hhalf : OrthogonalMomentConjectureAt (1 / 2) :=
    (orthogonalMomentConjecture_iff.mp hconj) (1 / 2) (by norm_num)
  rw [orthogonalMomentConjectureAt_iff] at hhalf
  have hmul : IsEquivalent atTop
      (fun d : ℕ ↦ ((2 : ℝ) ^ d)⁻¹ * orthoMomentSum (1 / 2) d)
      (fun d : ℕ ↦ ((2 : ℝ) ^ d)⁻¹ *
        ((2 : ℝ) ^ d * momentConstantH (1 / 2) * (d : ℝ) ^ ((1 / 2 : ℝ) - 1) /
          Real.Gamma (1 / 2))) :=
    IsEquivalent.refl.mul hhalf
  have hlhs : posOrthoProp =ᶠ[atTop]
      fun d : ℕ ↦ ((2 : ℝ) ^ d)⁻¹ * orthoMomentSum (1 / 2) d := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    rw [orthoMomentSum_half_eq_two_pow_mul_posOrthoProp hd, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)), one_mul]
  have hrhs : (fun d : ℕ ↦ ((2 : ℝ) ^ d)⁻¹ *
      ((2 : ℝ) ^ d * momentConstantH (1 / 2) * (d : ℝ) ^ ((1 / 2 : ℝ) - 1) /
        Real.Gamma (1 / 2))) =ᶠ[atTop]
      (fun d : ℕ ↦ blackburnConstantL * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine Filter.Eventually.of_forall fun d ↦ ?_
    have h2 : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have hexp : ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) := by norm_num
    rw [Real.Gamma_one_half_eq, hexp, blackburnConstantL_eq_momentConstantH_half]
    field_simp [h2, (Real.sqrt_pos.mpr Real.pi_pos).ne']
  exact (hlhs.trans_isEquivalent hmul).trans_eventuallyEq hrhs

/-- Assuming `OrthogonalMomentConjecture`, the positive-multiplicity proportion `posOrthoProp d`
tends to `0` as `d → ∞`. -/
theorem tendsto_posOrthoProp_zero_of_conjecture (hconj : OrthogonalMomentConjecture) :
    Tendsto posOrthoProp atTop (nhds 0) := by
  obtain ⟨φ, hφ, hev⟩ := (posOrthoProp_isEquivalent_of_conjecture hconj).exists_eq_mul
  have hrpow : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun d : ℕ ↦ φ d * (blackburnConstantL * (d : ℝ) ^ (-(1 / 2 : ℝ))))
      atTop (nhds (1 * (blackburnConstantL * 0))) :=
    hφ.mul (tendsto_const_nhds.mul hrpow)
  rw [mul_zero, mul_zero] at hprod
  exact hprod.congr' hev.symm

end Papers.arxiv_2610_02352
