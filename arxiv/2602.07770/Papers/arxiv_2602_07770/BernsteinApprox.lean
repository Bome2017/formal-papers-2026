module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.Compact

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Bivariate Bernstein Polynomial Approximation (`Section 5.2` Helper)

Univariate Bernstein basis identities, differentiation formulas, and bivariate uniform approximation
theorems on `[0, 1]^2` used to prove `C^2([-1, 1]^2)` universality of the tensor-product Chebyshev
parameter setting in `Papers.«arxiv-2602.07770».ChebyshevSetting`.

## Main declarations

* `Papers.«arxiv-2602.07770».bernsteinBasis`
* `Papers.«arxiv-2602.07770».sum_bernsteinBasis_eq_one`
* `Papers.«arxiv-2602.07770».hasDerivAt_bernsteinPoly`
* `Papers.«arxiv-2602.07770».bernstein_2d_rect_uniform_approx`
* `Papers.«arxiv-2602.07770».bernstein_2d_uniform_approx`
* `Papers.«arxiv-2602.07770».diff1_approx_uniform`
* `Papers.«arxiv-2602.07770».diff2_approx_uniform`
* `Papers.«arxiv-2602.07770».diff_uv_approx_uniform`

## Source correspondence

Auxiliary analytical lemmas supporting Section 5.2 (`subsec:setting`, lines 1458–1461) of
`main.tex` (`arXiv:2602.07770v2`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter Metric Set Topology

/-! ### Univariate and bivariate Bernstein polynomial approximation -/

section BernsteinApprox

/-- Univariate degree-`n` Bernstein basis polynomial
`B_{n,i}(u) = (n choose i) u^i (1 - u)^{n - i}`. -/
def bernsteinBasis (n i : ℕ) (u : ℝ) : ℝ :=
  (n.choose i : ℝ) * u ^ i * (1 - u) ^ (n - i)

theorem bernsteinBasis_def (n i : ℕ) (u : ℝ) :
    bernsteinBasis n i u = (n.choose i : ℝ) * u ^ i * (1 - u) ^ (n - i) := rfl

lemma bernsteinBasis_nonneg {n i : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ bernsteinBasis n i u := by
  have h1 : 0 ≤ 1 - u := sub_nonneg.2 hu1
  dsimp [bernsteinBasis]
  positivity

/-- Partition of unity for Bernstein basis polynomials: `∑_{i=0}^n B_{n,i}(u) = 1`. -/
lemma sum_bernsteinBasis_eq_one (n : ℕ) (u : ℝ) :
    ∑ i ∈ Finset.range (n + 1), bernsteinBasis n i u = 1 := by
  have h := add_pow u (1 - u) n
  rw [add_sub_cancel, one_pow] at h
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h.symm
  dsimp [bernsteinBasis]
  ring

private lemma choose_succ_mul_succ_cast (n i : ℕ) :
    ((n + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.choose i : ℝ) := by
  exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm

private lemma sum_bernsteinBasis_first_moment {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℝ) * bernsteinBasis n i u = (n : ℝ) * u := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ((i + 1 : ℕ) : ℝ) * bernsteinBasis (m + 1) (i + 1) u =
        ((m + 1 : ℕ) : ℝ) * u * bernsteinBasis m i u := fun i _ ↦ by
    dsimp [bernsteinBasis]
    rw [show m + 1 - (i + 1) = m - i by omega, pow_succ']
    calc ((i + 1 : ℕ) : ℝ) * (((m + 1).choose (i + 1) : ℝ) * (u * u ^ i) * (1 - u) ^ (m - i))
        = (((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) * u * u ^ i * (1 - u) ^ (m - i) := by
          ring
      _ = ((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ) * u * u ^ i * (1 - u) ^ (m - i) := by
          rw [choose_succ_mul_succ_cast]
      _ = ((m + 1 : ℕ) : ℝ) * u * ((m.choose i : ℝ) * u ^ i * (1 - u) ^ (m - i)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_bernsteinBasis_eq_one, mul_one]

private lemma sum_bernsteinBasis_second_moment {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    ∑ i ∈ Finset.range (n + 1), ((i : ℝ) * ((i : ℝ) - 1)) * bernsteinBasis n i u =
      (n : ℝ) * ((n : ℝ) - 1) * u ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * bernsteinBasis (m + 2) 0 u = 0 := by ring
  have hz1 : ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) *
      bernsteinBasis (m + 2) (0 + 1) u = 0 := by
    push_cast; ring
  rw [hz0, hz1, add_zero, add_zero]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ((i + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) - 1) *
          bernsteinBasis (m + 2) (i + 1 + 1) u =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * u ^ 2 * bernsteinBasis m i u := by
    intro i _
    have hc1 := choose_succ_mul_succ_cast (m + 1) (i + 1)
    have hc2 := choose_succ_mul_succ_cast m i
    have hsub : ((i + 1 + 1 : ℕ) : ℝ) - 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
    have hm1 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    dsimp [bernsteinBasis]
    rw [show m + 2 - (i + 1 + 1) = m - i by omega, hsub, hm1,
      show i + 1 + 1 = i + 2 by omega, pow_add]
    calc ((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) *
          (((m + 2).choose (i + 2) : ℝ) * (u ^ i * u ^ 2) * (1 - u) ^ (m - i))
        = ((((m + 1 + 1).choose (i + 1 + 1) : ℝ) * ((i + 1 + 1 : ℕ) : ℝ)) *
            ((i + 1 : ℕ) : ℝ)) * u ^ 2 * u ^ i * (1 - u) ^ (m - i) := by
          have : i + 2 = i + 1 + 1 := rfl
          have : m + 2 = m + 1 + 1 := rfl
          ring
      _ = ((m + 2 : ℕ) : ℝ) * (((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) *
            u ^ 2 * u ^ i * (1 - u) ^ (m - i) := by rw [hc1]; ring
      _ = ((m + 2 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ)) *
            u ^ 2 * u ^ i * (1 - u) ^ (m - i) := by rw [hc2]
      _ = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * u ^ 2 *
            ((m.choose i : ℝ) * u ^ i * (1 - u) ^ (m - i)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_bernsteinBasis_eq_one, mul_one]

private lemma sum_bernsteinBasis_sq_diff_le {n : ℕ} (hn : 1 ≤ n) {u : ℝ} :
    ∑ i ∈ Finset.range (n + 1), ((i : ℝ) / (n : ℝ) - u) ^ 2 * bernsteinBasis n i u ≤
      1 / (4 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hu_quad : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * u - 1)]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_one, Nat.cast_zero, zero_sub, div_one, bernsteinBasis,
      Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
      mul_one, one_mul]
    have h0 : ((0 : ℝ) / 1 - u) ^ 2 * (1 - u) + (1 - u) ^ 2 * u = u * (1 - u) := by ring
    linarith
  · have hdecomp : ∀ i : ℕ,
        ((i : ℝ) / (n : ℝ) - u) ^ 2 * bernsteinBasis n i u =
          (1 / (n : ℝ) ^ 2) * (((i : ℝ) * ((i : ℝ) - 1)) * bernsteinBasis n i u) +
          ((1 - 2 * (n : ℝ) * u) / (n : ℝ) ^ 2) * ((i : ℝ) * bernsteinBasis n i u) +
          u ^ 2 * bernsteinBasis n i u := fun i ↦ by
      field_simp [hn_pos.ne']; ring
    simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_bernsteinBasis_second_moment hn2 u, sum_bernsteinBasis_first_moment hn u,
      sum_bernsteinBasis_eq_one n u]
    have hsimp : (1 / (n : ℝ) ^ 2) * ((n : ℝ) * ((n : ℝ) - 1) * u ^ 2) +
        ((1 - 2 * (n : ℝ) * u) / (n : ℝ) ^ 2) * ((n : ℝ) * u) + u ^ 2 * 1 =
        (u * (1 - u)) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hsimp]
    exact (div_le_div_of_nonneg_right hu_quad hn_pos.le).trans_eq (div_div 1 4 (n : ℝ))

/-- Differentiation identity for a univariate Bernstein polynomial:
`d/du ∑_{i=0}^n c_i B_{n,i}(u) = n ∑_{i=0}^{n-1} (c_{i+1} - c_i) B_{n-1,i}(u)`. -/
lemma hasDerivAt_bernsteinPoly {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℝ) (u : ℝ) :
    HasDerivAt (fun t ↦ ∑ i ∈ Finset.range (n + 1), c i * bernsteinBasis n i t)
      ((n : ℝ) * ∑ i ∈ Finset.range n, (c (i + 1) - c i) * bernsteinBasis (n - 1) i u) u := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  have hterm_deriv : ∀ i ∈ Finset.range (m + 2),
      HasDerivAt (fun t ↦ c i * bernsteinBasis (m + 1) i t)
        (c i * ((m + 1).choose i : ℝ) *
          ((if i = 0 then (0 : ℝ) else (i : ℝ) * u ^ (i - 1)) * (1 - u) ^ (m + 1 - i) -
            u ^ i * (if m + 1 - i = 0 then (0 : ℝ) else
              ((m + 1 - i : ℕ) : ℝ) * (1 - u) ^ (m + 1 - i - 1)))) u := by
    intro i _
    have hu_pow : HasDerivAt (fun t : ℝ ↦ t ^ i)
        (if i = 0 then (0 : ℝ) else (i : ℝ) * u ^ (i - 1)) u := by
      cases i with
      | zero => simpa using hasDerivAt_const u (1 : ℝ)
      | succ k => simpa using hasDerivAt_pow (k + 1) u
    have h1u_pow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (m + 1 - i))
        (-(if m + 1 - i = 0 then (0 : ℝ) else
          ((m + 1 - i : ℕ) : ℝ) * (1 - u) ^ (m + 1 - i - 1))) u := by
      have h1u : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      cases hrem : m + 1 - i with
      | zero => simpa using hasDerivAt_const u (1 : ℝ)
      | succ r =>
        have hcomp := (hasDerivAt_pow (r + 1) (1 - u)).comp u h1u
        refine hcomp.congr_deriv ?_
        simp
    have hprod : HasDerivAt (fun t : ℝ ↦ c i * bernsteinBasis (m + 1) i t)
        (c i * ((m + 1).choose i : ℝ) *
          ((if i = 0 then (0 : ℝ) else (i : ℝ) * u ^ (i - 1)) * (1 - u) ^ (m + 1 - i) +
            u ^ i * -(if m + 1 - i = 0 then (0 : ℝ) else
              ((m + 1 - i : ℕ) : ℝ) * (1 - u) ^ (m + 1 - i - 1)))) u := by
      have hm := (hu_pow.fun_mul h1u_pow).const_mul (c i * ((m + 1).choose i : ℝ))
      have heq : (fun y : ℝ ↦ c i * ((m + 1).choose i : ℝ) * (y ^ i * (1 - y) ^ (m + 1 - i))) =
          fun t ↦ c i * bernsteinBasis (m + 1) i t := by
        ext t; dsimp [bernsteinBasis]; ring
      rwa [heq] at hm
    refine hprod.congr_deriv ?_
    ring
  have hsum_deriv : HasDerivAt
      (fun t ↦ ∑ i ∈ Finset.range (m + 2), c i * bernsteinBasis (m + 1) i t) _ u :=
    HasDerivAt.fun_sum hterm_deriv
  refine hsum_deriv.congr_deriv ?_
  set A : ℝ := ∑ i ∈ Finset.range (m + 2),
    c i * ((m + 1).choose i : ℝ) *
      (if i = 0 then (0 : ℝ) else (i : ℝ) * u ^ (i - 1)) * (1 - u) ^ (m + 1 - i)
  set B : ℝ := ∑ i ∈ Finset.range (m + 2),
    c i * ((m + 1).choose i : ℝ) * u ^ i *
      (if m + 1 - i = 0 then (0 : ℝ) else ((m + 1 - i : ℕ) : ℝ) * (1 - u) ^ (m + 1 - i - 1))
  have hsplit : ∑ i ∈ Finset.range (m + 2),
      c i * ((m + 1).choose i : ℝ) *
        ((if i = 0 then (0 : ℝ) else (i : ℝ) * u ^ (i - 1)) * (1 - u) ^ (m + 1 - i) -
          u ^ i * (if m + 1 - i = 0 then (0 : ℝ) else
            ((m + 1 - i : ℕ) : ℝ) * (1 - u) ^ (m + 1 - i - 1))) = A - B := by
    simp only [A, B, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hA_eq : A = ((m + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (m + 1),
      c (i + 1) * bernsteinBasis m i u := by
    dsimp only [A]
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, mul_zero, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Nat.add_sub_cancel]
    have hAt : ∀ i ∈ Finset.range (m + 1),
        c (i + 1) * ((m + 1).choose (i + 1) : ℝ) * (((i + 1 : ℕ) : ℝ) * u ^ i) *
            (1 - u) ^ (m + 1 - (i + 1)) =
          ((m + 1 : ℕ) : ℝ) * (c (i + 1) * bernsteinBasis m i u) := fun i _ ↦ by
      rw [show m + 1 - (i + 1) = m - i by omega]
      calc c (i + 1) * ((m + 1).choose (i + 1) : ℝ) * (((i + 1 : ℕ) : ℝ) * u ^ i) *
              (1 - u) ^ (m - i)
          = c (i + 1) * (((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ)) *
              u ^ i * (1 - u) ^ (m - i) := by ring
        _ = c (i + 1) * (((m + 1 : ℕ) : ℝ) * (m.choose i : ℝ)) *
              u ^ i * (1 - u) ^ (m - i) := by rw [choose_succ_mul_succ_cast]
        _ = ((m + 1 : ℕ) : ℝ) * (c (i + 1) * bernsteinBasis m i u) := by
            dsimp [bernsteinBasis]; ring
    rw [Finset.sum_congr rfl hAt, ← Finset.mul_sum]
  have hB_eq : B = ((m + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (m + 1),
      c i * bernsteinBasis m i u := by
    dsimp only [B]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
    have hBt : ∀ i ∈ Finset.range (m + 1),
        c i * ((m + 1).choose i : ℝ) * u ^ i *
            (if m + 1 - i = 0 then (0 : ℝ) else
              ((m + 1 - i : ℕ) : ℝ) * (1 - u) ^ (m + 1 - i - 1)) =
          ((m + 1 : ℕ) : ℝ) * (c i * bernsteinBasis m i u) := fun i hi ↦ by
      have hi_lt : i < m + 1 := Finset.mem_range.1 hi
      rw [ite_eq_right (fun h ↦ by omega), show m + 1 - i - 1 = m - i by omega]
      have hch : ((m + 1).choose i : ℝ) * ((m + 1 - i : ℕ) : ℝ) =
          (m.choose i : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.choose_mul_succ_eq m i).symm
      calc c i * ((m + 1).choose i : ℝ) * u ^ i *
              (((m + 1 - i : ℕ) : ℝ) * (1 - u) ^ (m - i))
          = c i * (((m + 1).choose i : ℝ) * ((m + 1 - i : ℕ) : ℝ)) *
              u ^ i * (1 - u) ^ (m - i) := by ring
        _ = c i * ((m.choose i : ℝ) * ((m + 1 : ℕ) : ℝ)) *
              u ^ i * (1 - u) ^ (m - i) := by rw [hch]
        _ = ((m + 1 : ℕ) : ℝ) * (c i * bernsteinBasis m i u) := by
            dsimp [bernsteinBasis]; ring
    rw [Finset.sum_congr rfl hBt, ← Finset.mul_sum]
  rw [hsplit, hA_eq, hB_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Uniform bivariate Bernstein approximation on `[0, 1]^2` with rectangular degrees `(N₁ m, N₂ m)`
and perturbed nodal values `a m i j`. -/
lemma bernstein_2d_rect_uniform_approx {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun uv : ℝ × ℝ ↦ g uv.1 uv.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {N₁ N₂ : ℕ → ℕ} (hN₁ : Tendsto N₁ atTop atTop) (hN₂ : Tendsto N₂ atTop atTop)
    {a : ℕ → ℕ → ℕ → ℝ} {ε : ℕ → ℝ}
    (ha : ∀ m, 1 ≤ N₁ m → 1 ≤ N₂ m → ∀ i ≤ N₁ m, ∀ j ≤ N₂ m,
      |a m i j - g ((i : ℝ) / (N₁ m : ℝ)) ((j : ℝ) / (N₂ m : ℝ))| ≤ ε m)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun m (uv : ℝ × ℝ) ↦
        ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
          a m i j * bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2)
      (fun uv ↦ g uv.1 uv.2) atTop (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), by simp [K]⟩
  obtain ⟨p_max, _, hM_max⟩ := hK_comp.exists_isMaxOn hK_ne hg.norm
  set M : ℝ := ‖g p_max.1 p_max.2‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have huc : UniformContinuousOn (fun uv : ℝ × ℝ ↦ g uv.1 uv.2) K :=
    hK_comp.uniformContinuousOn_of_continuous hg
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 4) (by positivity)
  have hN_ev : ∀ᶠ m : ℕ in atTop,
      1 ≤ N₁ m ∧ 1 ≤ N₂ m ∧ ε m < η / 4 ∧
        M / (δ ^ 2 * (N₁ m : ℝ)) < η / 4 ∧ M / (δ ^ 2 * (N₂ m : ℝ)) < η / 4 := by
    have h1 : ∀ᶠ m : ℕ in atTop, 1 ≤ N₁ m :=
      (tendsto_atTop.1 hN₁) 1
    have h2 : ∀ᶠ m : ℕ in atTop, 1 ≤ N₂ m :=
      (tendsto_atTop.1 hN₂) 1
    have h3 : ∀ᶠ m : ℕ in atTop, ε m < η / 4 :=
      (tendsto_order.1 hε_lim).2 (η / 4) (by positivity)
    have h4_lim : Tendsto (fun m : ℕ ↦ M / (δ ^ 2 * (N₁ m : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (sq_pos_of_pos hδ_pos) (tendsto_natCast_atTop_atTop.comp hN₁))
    have h5_lim : Tendsto (fun m : ℕ ↦ M / (δ ^ 2 * (N₂ m : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (sq_pos_of_pos hδ_pos) (tendsto_natCast_atTop_atTop.comp hN₂))
    have h4 : ∀ᶠ m : ℕ in atTop, M / (δ ^ 2 * (N₁ m : ℝ)) < η / 4 :=
      (tendsto_order.1 h4_lim).2 (η / 4) (by positivity)
    have h5 : ∀ᶠ m : ℕ in atTop, M / (δ ^ 2 * (N₂ m : ℝ)) < η / 4 :=
      (tendsto_order.1 h5_lim).2 (η / 4) (by positivity)
    exact h1.and (h2.and (h3.and (h4.and h5)))
  filter_upwards [hN_ev] with m ⟨hN1, hN2, hεm, htail1, htail2⟩ uv huv
  obtain ⟨hu0, hu1⟩ := huv.1
  obtain ⟨hv0, hv1⟩ := huv.2
  have hN1_pos : (0 : ℝ) < (N₁ m : ℝ) := Nat.cast_pos.2 (by omega)
  have hN2_pos : (0 : ℝ) < (N₂ m : ℝ) := Nat.cast_pos.2 (by omega)
  have hsum1 : ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
      bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2 = 1 := by
    simp_rw [← Finset.mul_sum, sum_bernsteinBasis_eq_one, mul_one]
    exact sum_bernsteinBasis_eq_one (N₁ m) uv.1
  have hg_repr : g uv.1 uv.2 = ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
      g uv.1 uv.2 * bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2 := by
    have h1 : ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
        g uv.1 uv.2 * bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2 =
        g uv.1 uv.2 * ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
          bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [h1, hsum1, mul_one]
  rw [Real.dist_eq, abs_sub_comm, hg_repr, ← Finset.sum_sub_distrib]
  have hbound_sum :
      |∑ i ∈ Finset.range (N₁ m + 1),
        ((∑ j ∈ Finset.range (N₂ m + 1),
            a m i j * bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) -
         (∑ j ∈ Finset.range (N₂ m + 1),
           g uv.1 uv.2 * bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2))| ≤
      ε m + (η / 4 + M / (δ ^ 2 * (N₁ m : ℝ)) + M / (δ ^ 2 * (N₂ m : ℝ))) := by
    calc |∑ i ∈ Finset.range (N₁ m + 1),
            ((∑ j ∈ Finset.range (N₂ m + 1),
                a m i j * bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) -
             (∑ j ∈ Finset.range (N₂ m + 1),
                g uv.1 uv.2 * bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2))|
        ≤ ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
            |a m i j - g uv.1 uv.2| *
              (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [← sub_mul, ← sub_mul, abs_mul, abs_mul,
            abs_of_nonneg (bernsteinBasis_nonneg hu0 hu1),
            abs_of_nonneg (bernsteinBasis_nonneg hv0 hv1), mul_assoc]
      _ ≤ ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
            (ε m + (η / 4 + (2 * M / δ ^ 2) *
              (((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 + ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2))) *
              (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) := by
          refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
          have hi_le : i ≤ N₁ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have hj_le : j ≤ N₂ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hwt_nn : 0 ≤ bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2 :=
            mul_nonneg (bernsteinBasis_nonneg hu0 hu1) (bernsteinBasis_nonneg hv0 hv1)
          refine mul_le_mul_of_nonneg_right ?_ hwt_nn
          have htri := abs_sub_le (a m i j)
            (g ((i : ℝ) / (N₁ m : ℝ)) ((j : ℝ) / (N₂ m : ℝ))) (g uv.1 uv.2)
          have ha_bd := ha m hN1 hN2 i hi_le j hj_le
          have hp_mem : ((i : ℝ) / (N₁ m : ℝ), (j : ℝ) / (N₂ m : ℝ)) ∈ K := by
            refine ⟨⟨div_nonneg (Nat.cast_nonneg _) hN1_pos.le,
              (div_le_one hN1_pos).2 (by exact_mod_cast hi_le)⟩,
              ⟨div_nonneg (Nat.cast_nonneg _) hN2_pos.le,
              (div_le_one hN2_pos).2 (by exact_mod_cast hj_le)⟩⟩
          have hsq_nn : 0 ≤ (2 * M / δ ^ 2) *
              (((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 + ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2) := by
            positivity
          by_cases hnear : dist ((i : ℝ) / (N₁ m : ℝ), (j : ℝ) / (N₂ m : ℝ)) uv < δ
          · have hg_near := (hδ _ hp_mem _ huv hnear).le
            rw [Real.dist_eq] at hg_near
            linarith
          · rw [not_lt, Prod.dist_eq] at hnear
            have hg_far : |g ((i : ℝ) / (N₁ m : ℝ)) ((j : ℝ) / (N₂ m : ℝ)) - g uv.1 uv.2| ≤
                2 * M := by
              have h1 : |g ((i : ℝ) / (N₁ m : ℝ)) ((j : ℝ) / (N₂ m : ℝ))| ≤ M := by
                rw [← Real.norm_eq_abs]; exact hM_max hp_mem
              have h2 : |g uv.1 uv.2| ≤ M := by
                rw [← Real.norm_eq_abs]; exact hM_max huv
              linarith [abs_sub (g ((i : ℝ) / (N₁ m : ℝ)) ((j : ℝ) / (N₂ m : ℝ))) (g uv.1 uv.2)]
            have hδ_sq : δ ^ 2 ≤
                ((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 + ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2 := by
              rcases le_max_iff.1 hnear with h1 | h2
              · rw [Real.dist_eq] at h1
                have := sq_abs ((i : ℝ) / (N₁ m : ℝ) - uv.1)
                nlinarith [pow_le_pow_left₀ hδ_pos.le h1 2,
                  sq_nonneg ((j : ℝ) / (N₂ m : ℝ) - uv.2)]
              · rw [Real.dist_eq] at h2
                have := sq_abs ((j : ℝ) / (N₂ m : ℝ) - uv.2)
                nlinarith [pow_le_pow_left₀ hδ_pos.le h2 2,
                  sq_nonneg ((i : ℝ) / (N₁ m : ℝ) - uv.1)]
            have hfar2 : 2 * M ≤ (2 * M / δ ^ 2) *
                (((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 + ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2) := by
              calc 2 * M = (2 * M / δ ^ 2) * δ ^ 2 := by field_simp [hδ_pos.ne']
                _ ≤ (2 * M / δ ^ 2) *
                      (((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 +
                        ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2) :=
                    mul_le_mul_of_nonneg_left hδ_sq (by positivity)
            linarith
      _ = ε m + (η / 4 + (2 * M / δ ^ 2) *
            ((∑ i ∈ Finset.range (N₁ m + 1),
                ((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 * bernsteinBasis (N₁ m) i uv.1) +
             (∑ j ∈ Finset.range (N₂ m + 1),
                ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2 * bernsteinBasis (N₂ m) j uv.2))) := by
          have h1 : ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
              (ε m + η / 4) * (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) =
              (ε m + η / 4) * ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
                bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2 := by
            simp_rw [← Finset.mul_sum]
          have h2 : ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
              ((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 *
                (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) =
              ∑ i ∈ Finset.range (N₁ m + 1),
                ((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 * bernsteinBasis (N₁ m) i uv.1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [← mul_assoc, ← Finset.mul_sum, sum_bernsteinBasis_eq_one, mul_one]
          have h3 : ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
              ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2 *
                (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) =
              ∑ j ∈ Finset.range (N₂ m + 1),
                ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2 * bernsteinBasis (N₂ m) j uv.2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hinner : ∀ i ∈ Finset.range (N₁ m + 1),
                ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2 *
                  (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) =
                (((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2 * bernsteinBasis (N₂ m) j uv.2) *
                  bernsteinBasis (N₁ m) i uv.1 := fun i _ ↦ by ring
            rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_bernsteinBasis_eq_one, mul_one]
          have hexp : ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
              (ε m + (η / 4 + (2 * M / δ ^ 2) *
                (((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 + ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2))) *
                (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) =
              (∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
                (ε m + η / 4) *
                  (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2)) +
              (2 * M / δ ^ 2) *
                ((∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
                    ((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 *
                      (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2)) +
                 (∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
                    ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2 *
                      (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2))) := by
            have hterm : ∀ i ∈ Finset.range (N₁ m + 1), ∀ j ∈ Finset.range (N₂ m + 1),
                (ε m + (η / 4 + (2 * M / δ ^ 2) *
                  (((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 + ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2))) *
                  (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) =
                (ε m + η / 4) *
                  (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) +
                ((2 * M / δ ^ 2) *
                  (((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 *
                    (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2)) +
                 (2 * M / δ ^ 2) *
                  (((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2 *
                    (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2))) :=
              fun i _ j _ ↦ by ring
            have hcongr : ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
                (ε m + (η / 4 + (2 * M / δ ^ 2) *
                  (((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 + ((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2))) *
                  (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) =
                ∑ i ∈ Finset.range (N₁ m + 1), ∑ j ∈ Finset.range (N₂ m + 1),
                  ((ε m + η / 4) *
                    (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2) +
                  ((2 * M / δ ^ 2) *
                    (((i : ℝ) / (N₁ m : ℝ) - uv.1) ^ 2 *
                      (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2)) +
                   (2 * M / δ ^ 2) *
                    (((j : ℝ) / (N₂ m : ℝ) - uv.2) ^ 2 *
                      (bernsteinBasis (N₁ m) i uv.1 * bernsteinBasis (N₂ m) j uv.2)))) :=
              Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj
            rw [hcongr]
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
          rw [hexp, h1, hsum1, mul_one, h2, h3]; ring
      _ ≤ ε m + (η / 4 + (2 * M / δ ^ 2) *
            (1 / (4 * (N₁ m : ℝ)) + 1 / (4 * (N₂ m : ℝ)))) := by
          gcongr
          · exact sum_bernsteinBasis_sq_diff_le hN1
          · exact sum_bernsteinBasis_sq_diff_le hN2
      _ = ε m + (η / 4 + M / (2 * δ ^ 2 * (N₁ m : ℝ)) + M / (2 * δ ^ 2 * (N₂ m : ℝ))) := by
          field_simp [hδ_pos.ne', hN1_pos.ne', hN2_pos.ne']; ring
      _ ≤ ε m + (η / 4 + M / (δ ^ 2 * (N₁ m : ℝ)) + M / (δ ^ 2 * (N₂ m : ℝ))) := by
          have h1 : M / (2 * δ ^ 2 * (N₁ m : ℝ)) ≤ M / (δ ^ 2 * (N₁ m : ℝ)) := by
            gcongr; linarith [sq_pos_of_pos hδ_pos, mul_pos (sq_pos_of_pos hδ_pos) hN1_pos]
          have h2 : M / (2 * δ ^ 2 * (N₂ m : ℝ)) ≤ M / (δ ^ 2 * (N₂ m : ℝ)) := by
            gcongr; linarith [sq_pos_of_pos hδ_pos, mul_pos (sq_pos_of_pos hδ_pos) hN2_pos]
          linarith
  linarith

/-- Square-degree bivariate Bernstein uniform approximation on `[0, 1]^2`. -/
lemma bernstein_2d_uniform_approx {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun uv : ℝ × ℝ ↦ g uv.1 uv.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {a : ℕ → ℕ → ℕ → ℝ} {ε : ℕ → ℝ}
    (ha : ∀ N ≥ 1, ∀ i ≤ N, ∀ j ≤ N, |a N i j - g ((i : ℝ) / N) ((j : ℝ) / N)| ≤ ε N)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun N (uv : ℝ × ℝ) ↦
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          a N i j * bernsteinBasis N i uv.1 * bernsteinBasis N j uv.2)
      (fun uv ↦ g uv.1 uv.2) atTop (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  bernstein_2d_rect_uniform_approx hg tendsto_id tendsto_id
    (fun N hN _ i hi j hj ↦ ha N hN i hi j hj) hε_lim

end BernsteinApprox

/-! ### Finite-difference approximations and Chebyshev polynomial expansion -/

section ChebyshevDensity

/-- Uniform forward-difference approximation of `∂_u g` at Bernstein nodal points on `[0, 1]^2`. -/
lemma diff1_approx_uniform {g g_u : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (fun uv : ℝ × ℝ ↦ g uv.1 uv.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hg_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ g s v) (g_u u v) u)
    (hgu_cont : ContinuousOn (fun uv : ℝ × ℝ ↦ g_u uv.1 uv.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ i ≤ N - 1, ∀ j ≤ N,
        |(N : ℝ) * (g (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) - g ((i : ℝ) / N) ((j : ℝ) / N)) -
          g_u ((i : ℝ) / ((N - 1 : ℕ) : ℝ)) ((j : ℝ) / N)| ≤ ε N := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), by simp [K]⟩
  have huc : UniformContinuousOn (fun uv : ℝ × ℝ ↦ g_u uv.1 uv.2) K :=
    hK_comp.uniformContinuousOn_of_continuous hgu_cont
  let ε : ℕ → ℝ := fun N ↦
    sSup {r : ℝ | ∃ p ∈ K, ∃ q ∈ K, dist p q ≤ 2 / (N : ℝ) ∧ r = |g_u p.1 p.2 - g_u q.1 q.2|}
  refine ⟨ε, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 2) (half_pos hη)
    have hN_ev : ∀ᶠ N : ℕ in atTop, 2 / (N : ℝ) < δ :=
      (tendsto_order.1 (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).2 δ hδ_pos
    filter_upwards [hN_ev] with N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    · have hle : ε N ≤ η / 2 := by
        refine csSup_le ⟨0, ⟨(0, 0), by simp [K], (0, 0), by simp [K],
          by simp only [dist_self]; positivity, by simp⟩⟩ ?_
        rintro _ ⟨p, hp, q, hq, hpq, rfl⟩
        have h1 := (hδ p hp q hq (hpq.trans_lt hN)).le
        rwa [Real.dist_eq] at h1
      linarith
    · exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
  · intro N hN2 i hi j hj
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    set a : ℝ := (i : ℝ) / N
    set b : ℝ := ((i + 1 : ℕ) : ℝ) / N
    set v : ℝ := (j : ℝ) / N
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hb1 : b ≤ 1 := (div_le_one hN_pos).2 (by exact_mod_cast (by omega : i + 1 ≤ N))
    have hab : a < b := div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hN_pos
    have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
      (div_le_one hN_pos).2 (by exact_mod_cast hj)⟩
    have hcont_seg : ContinuousOn (fun s ↦ g s v) (Icc a b) := by
      refine hg_cont.comp (continuousOn_id.prodMk continuousOn_const) ?_
      intro s hs; exact ⟨⟨ha0.trans hs.1, hs.2.trans hb1⟩, hv_mem⟩
    have hderiv_seg : ∀ s ∈ Ioo a b, HasDerivAt (fun t ↦ g t v) (g_u s v) s := fun s hs ↦
      hg_deriv s ⟨ha0.trans_lt hs.1, hs.2.trans_le hb1⟩ v hv_mem
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope (fun s ↦ g s v) (fun s ↦ g_u s v) hab hcont_seg hderiv_seg
    have hba : b - a = 1 / (N : ℝ) := by
      dsimp only [a, b]; push_cast; field_simp [hN_pos.ne']; ring
    have hslope : (N : ℝ) * (g b v - g a v) = g_u ξ v := by
      rw [hξ_eq, hba]; field_simp [hN_pos.ne']
    rw [hslope]
    have hξ_K : (ξ, v) ∈ K := ⟨⟨ha0.trans hξ_mem.1.le, hξ_mem.2.le.trans hb1⟩, hv_mem⟩
    have hq_K : ((i : ℝ) / ((N - 1 : ℕ) : ℝ), v) ∈ K :=
      ⟨⟨div_nonneg (Nat.cast_nonneg _) hN1_pos.le,
        (div_le_one hN1_pos).2 (by exact_mod_cast hi)⟩, hv_mem⟩
    have hdist_le : dist (ξ, v) ((i : ℝ) / ((N - 1 : ℕ) : ℝ), v) ≤ 2 / (N : ℝ) := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_le]
      dsimp only
      have hN1_eq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have hi_le_N1 : (i : ℝ) ≤ (N : ℝ) - 1 := by
        rw [← hN1_eq]; exact_mod_cast hi
      have h1N : 0 ≤ 1 / (N : ℝ) := by positivity
      have h2_le : a ≤ (i : ℝ) / ((N - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN1_pos (by rw [hN1_eq]; linarith)
      have h3_ge : (i : ℝ) / ((N - 1 : ℕ) : ℝ) - a ≤ 1 / (N : ℝ) := by
        rw [hN1_eq]
        have hsub : (i : ℝ) / ((N : ℝ) - 1) - (i : ℝ) / (N : ℝ) =
            (i : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
          field_simp [hN_pos.ne', show (N : ℝ) - 1 ≠ 0 by linarith]; ring
        have hle1 : (i : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) ≤
            ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hi_le_N1 (mul_pos hN_pos (by linarith)).le
        have hdiv : ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) = 1 / (N : ℝ) := by
          field_simp [hN_pos.ne', show (N : ℝ) - 1 ≠ 0 by linarith]
        dsimp only [a]
        linarith
      have h2N : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
      refine ⟨?_, ?_⟩
      · linarith [hξ_mem.1, h3_ge, h1N, h2N]
      · linarith [hξ_mem.2, h2_le, hba, h1N, h2N]
    have hbdd : BddAbove {r : ℝ | ∃ p ∈ K, ∃ q ∈ K,
        dist p q ≤ 2 / (N : ℝ) ∧ r = |g_u p.1 p.2 - g_u q.1 q.2|} := by
      obtain ⟨p₀, _, hM₀⟩ := hK_comp.exists_isMaxOn hK_ne hgu_cont.norm
      refine ⟨2 * ‖g_u p₀.1 p₀.2‖, ?_⟩
      rintro _ ⟨p, hp, q, hq, _, rfl⟩
      have h1 : |g_u p.1 p.2| ≤ ‖g_u p₀.1 p₀.2‖ := by
        rw [← Real.norm_eq_abs]; exact hM₀ hp
      have h2 : |g_u q.1 q.2| ≤ ‖g_u p₀.1 p₀.2‖ := by
        rw [← Real.norm_eq_abs]; exact hM₀ hq
      linarith [abs_sub (g_u p.1 p.2) (g_u q.1 q.2)]
    exact le_csSup hbdd ⟨(ξ, v), hξ_K, ((i : ℝ) / ((N - 1 : ℕ) : ℝ), v), hq_K, hdist_le, rfl⟩

/-- Uniform second-order forward-difference approximation of `∂_{uu} g` at Bernstein nodal points on
`[0, 1]^2`. -/
lemma diff2_approx_uniform {g g_u g_uu : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (fun uv : ℝ × ℝ ↦ g uv.1 uv.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hg_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ g s v) (g_u u v) u)
    (hgu_cont : ContinuousOn (fun uv : ℝ × ℝ ↦ g_u uv.1 uv.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hgu_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ g_u s v) (g_uu u v) u)
    (hguu_cont : ContinuousOn (fun uv : ℝ × ℝ ↦ g_uu uv.1 uv.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (N : ℕ), 3 ≤ N → ∀ i ≤ N - 2, ∀ j ≤ N,
        |(N : ℝ) * (((N - 1 : ℕ) : ℝ)) *
          (g (((i + 2 : ℕ) : ℝ) / N) ((j : ℝ) / N) -
            2 * g (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) + g ((i : ℝ) / N) ((j : ℝ) / N)) -
          g_uu ((i : ℝ) / ((N - 2 : ℕ) : ℝ)) ((j : ℝ) / N)| ≤ ε N := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), by simp [K]⟩
  obtain ⟨p_max, _, hM_max⟩ := hK_comp.exists_isMaxOn hK_ne hguu_cont.norm
  set M : ℝ := ‖g_uu p_max.1 p_max.2‖
  have huc : UniformContinuousOn (fun uv : ℝ × ℝ ↦ g_uu uv.1 uv.2) K :=
    hK_comp.uniformContinuousOn_of_continuous hguu_cont
  let ε : ℕ → ℝ := fun N ↦
    M / (N : ℝ) +
      sSup {r : ℝ | ∃ p ∈ K, ∃ q ∈ K, dist p q ≤ 3 / (N : ℝ) ∧ r = |g_uu p.1 p.2 - g_uu q.1 q.2|}
  refine ⟨ε, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 3) (by positivity)
    have h1_ev : ∀ᶠ N : ℕ in atTop, M / (N : ℝ) < η / 3 :=
      (tendsto_order.1 (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).2
        (η / 3) (by positivity)
    have h2_ev : ∀ᶠ N : ℕ in atTop, 3 / (N : ℝ) < δ :=
      (tendsto_order.1 (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).2 δ hδ_pos
    filter_upwards [h1_ev, h2_ev] with N h1 h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    · have hsup_le :
          sSup {r : ℝ | ∃ p ∈ K, ∃ q ∈ K,
            dist p q ≤ 3 / (N : ℝ) ∧ r = |g_uu p.1 p.2 - g_uu q.1 q.2|} ≤ η / 3 := by
        refine csSup_le ⟨0, ⟨(0, 0), by simp [K], (0, 0), by simp [K],
          by simp only [dist_self]; positivity, by simp⟩⟩ ?_
        rintro _ ⟨p, hp, q, hq, hpq, rfl⟩
        have h3 := (hδ p hp q hq (hpq.trans_lt h2)).le
        rwa [Real.dist_eq] at h3
      dsimp only [ε]
      linarith
    · refine add_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) ?_
      exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
  · intro N hN3 i hi j hj
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hN2_pos : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    set a : ℝ := (i : ℝ) / N
    set b : ℝ := ((i + 1 : ℕ) : ℝ) / N
    set v : ℝ := (j : ℝ) / N
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hb_plus1 : b + 1 / (N : ℝ) ≤ 1 := by
      have : b + 1 / (N : ℝ) = ((i + 2 : ℕ) : ℝ) / N := by
        dsimp only [b]; push_cast; field_simp [hN_pos.ne']; ring
      rw [this]
      exact (div_le_one hN_pos).2 (by exact_mod_cast (by omega : i + 2 ≤ N))
    have hab : a < b := div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hN_pos
    have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
      (div_le_one hN_pos).2 (by exact_mod_cast hj)⟩
    let φ1 : ℝ → ℝ := fun s ↦ g (s + 1 / (N : ℝ)) v - g s v
    have hφ1_cont : ContinuousOn φ1 (Icc a b) := by
      refine ContinuousOn.sub ?_ ?_
      · refine hg_cont.comp ((continuousOn_id.add continuousOn_const).prodMk continuousOn_const) ?_
        intro s hs
        dsimp only [Pi.add_apply, id_eq]
        exact ⟨⟨by linarith [ha0, hs.1, one_div_pos.2 hN_pos],
          by linarith [hs.2, hb_plus1]⟩, hv_mem⟩
      · refine hg_cont.comp (continuousOn_id.prodMk continuousOn_const) ?_
        intro s hs
        dsimp only [id_eq]
        exact ⟨⟨ha0.trans hs.1, by linarith [hs.2, hb_plus1, one_div_pos.2 hN_pos]⟩, hv_mem⟩
    have hφ1_deriv : ∀ s ∈ Ioo a b,
        HasDerivAt φ1 (g_u (s + 1 / (N : ℝ)) v - g_u s v) s := fun s hs ↦ by
      have h1N_pos : 0 < 1 / (N : ℝ) := one_div_pos.2 hN_pos
      have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hs.1, by linarith [hs.2, hb_plus1, h1N_pos]⟩
      have hs2 : s + 1 / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hs1.1, h1N_pos], by linarith [hs.2, hb_plus1]⟩
      have hshift : HasDerivAt (fun t : ℝ ↦ t + 1 / (N : ℝ)) 1 s := by
        simpa using (hasDerivAt_id s).add_const (1 / (N : ℝ))
      have hcomp : HasDerivAt (fun t : ℝ ↦ g (t + 1 / (N : ℝ)) v) (g_u (s + 1 / (N : ℝ)) v) s := by
        simpa [Function.comp_def, mul_one] using (hg_deriv _ hs2 v hv_mem).comp s hshift
      exact hcomp.fun_sub (hg_deriv s hs1 v hv_mem)
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ :=
      exists_hasDerivAt_eq_slope φ1 (fun s ↦ g_u (s + 1 / (N : ℝ)) v - g_u s v) hab
        hφ1_cont hφ1_deriv
    have hba : b - a = 1 / (N : ℝ) := by
      dsimp only [a, b]; push_cast; field_simp [hN_pos.ne']; ring
    have hξ₁_0 : 0 < ξ₁ := ha0.trans_lt hξ₁_mem.1
    have hξ₁_1 : ξ₁ + 1 / (N : ℝ) < 1 := by linarith [hξ₁_mem.2, hb_plus1]
    have hgu_cont_seg : ContinuousOn (fun s ↦ g_u s v) (Icc ξ₁ (ξ₁ + 1 / (N : ℝ))) := by
      refine hgu_cont.comp (continuousOn_id.prodMk continuousOn_const) ?_
      intro s hs
      dsimp only [id_eq]
      exact ⟨⟨by linarith [hξ₁_0, hs.1], by linarith [hs.2, hξ₁_1]⟩, hv_mem⟩
    have hgu_deriv_seg : ∀ s ∈ Ioo ξ₁ (ξ₁ + 1 / (N : ℝ)),
        HasDerivAt (fun t ↦ g_u t v) (g_uu s v) s := fun s hs ↦
      hgu_deriv s ⟨by linarith [hξ₁_0, hs.1], by linarith [hs.2, hξ₁_1]⟩ v hv_mem
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ :=
      exists_hasDerivAt_eq_slope (fun s ↦ g_u s v) (fun s ↦ g_uu s v)
        (by linarith [one_div_pos.2 hN_pos] : ξ₁ < ξ₁ + 1 / (N : ℝ))
        hgu_cont_seg hgu_deriv_seg
    have hdiff2_eq :
        (N : ℝ) * (((N - 1 : ℕ) : ℝ)) *
          (g (((i + 2 : ℕ) : ℝ) / N) v - 2 * g b v + g a v) =
          (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * g_uu ξ₂ v := by
      have hb_plus_eq : b + 1 / (N : ℝ) = ((i + 2 : ℕ) : ℝ) / N := by
        dsimp only [b]; push_cast; field_simp [hN_pos.ne']; ring
      have ha_plus_eq : a + 1 / (N : ℝ) = b := by
        dsimp only [a, b]; push_cast; field_simp [hN_pos.ne']
      have h1 : φ1 b - φ1 a = g (((i + 2 : ℕ) : ℝ) / N) v - 2 * g b v + g a v := by
        dsimp only [φ1]; rw [hb_plus_eq, ha_plus_eq]; ring
      have h2 : g_u (ξ₁ + 1 / (N : ℝ)) v - g_u ξ₁ v = (1 / (N : ℝ)) * g_uu ξ₂ v := by
        rw [add_sub_cancel_left] at hξ₂_eq
        have h2' := hξ₂_eq.symm
        field_simp [hN_pos.ne'] at h2' ⊢
        linarith
      have h1' := hξ₁_eq.symm
      rw [hba, h2] at h1'
      rw [← h1]
      field_simp [hN_pos.ne'] at h1' ⊢
      nlinarith
    rw [hdiff2_eq]
    have hξ₂_K : (ξ₂, v) ∈ K :=
      ⟨⟨by linarith [hξ₁_0, hξ₂_mem.1], by linarith [hξ₂_mem.2, hξ₁_1]⟩, hv_mem⟩
    have hq_K : ((i : ℝ) / ((N - 2 : ℕ) : ℝ), v) ∈ K :=
      ⟨⟨div_nonneg (Nat.cast_nonneg _) hN2_pos.le,
        (div_le_one hN2_pos).2 (by exact_mod_cast hi)⟩, hv_mem⟩
    have hM_bd : |g_uu ξ₂ v| ≤ M := by
      rw [← Real.norm_eq_abs]; exact hM_max hξ₂_K
    have hN1_eq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hN2_eq : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hterm1 : |(((N - 1 : ℕ) : ℝ) / (N : ℝ)) * g_uu ξ₂ v - g_uu ξ₂ v| ≤ M / (N : ℝ) := by
      have heq : (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * g_uu ξ₂ v - g_uu ξ₂ v =
          -(1 / (N : ℝ)) * g_uu ξ₂ v := by
        rw [hN1_eq]; field_simp [hN_pos.ne']; ring
      rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (N : ℝ)), one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hM_bd hN_pos.le
    have hdist_le : dist (ξ₂, v) ((i : ℝ) / ((N - 2 : ℕ) : ℝ), v) ≤ 3 / (N : ℝ) := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_le]
      dsimp only
      have hi_le_N2 : (i : ℝ) ≤ (N : ℝ) - 2 := by rw [← hN2_eq]; exact_mod_cast hi
      have h1N : 0 ≤ 1 / (N : ℝ) := by positivity
      have h2_le : a ≤ (i : ℝ) / ((N - 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN2_pos (by rw [hN2_eq]; linarith)
      have h3_ge : (i : ℝ) / ((N - 2 : ℕ) : ℝ) - a ≤ 2 / (N : ℝ) := by
        rw [hN2_eq]
        have hsub : (i : ℝ) / ((N : ℝ) - 2) - (i : ℝ) / (N : ℝ) =
            (2 * (i : ℝ)) / ((N : ℝ) * ((N : ℝ) - 2)) := by
          field_simp [hN_pos.ne', show (N : ℝ) - 2 ≠ 0 by linarith]; ring
        have hle2 : (2 * (i : ℝ)) / ((N : ℝ) * ((N : ℝ) - 2)) ≤
            (2 * ((N : ℝ) - 2)) / ((N : ℝ) * ((N : ℝ) - 2)) :=
          div_le_div_of_nonneg_right (by linarith) (mul_pos hN_pos (by linarith)).le
        have hdiv : (2 * ((N : ℝ) - 2)) / ((N : ℝ) * ((N : ℝ) - 2)) = 2 / (N : ℝ) := by
          field_simp [hN_pos.ne', show (N : ℝ) - 2 ≠ 0 by linarith]
        dsimp only [a]
        linarith
      have h2N : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
      have h3N : 3 / (N : ℝ) = 3 * (1 / (N : ℝ)) := by ring
      refine ⟨?_, ?_⟩
      · linarith [hξ₁_mem.1, hξ₂_mem.1, h3_ge, h1N, h2N, h3N]
      · linarith [hξ₁_mem.2, hξ₂_mem.2, h2_le, hba, h1N, h3N]
    have hbdd : BddAbove {r : ℝ | ∃ p ∈ K, ∃ q ∈ K,
        dist p q ≤ 3 / (N : ℝ) ∧ r = |g_uu p.1 p.2 - g_uu q.1 q.2|} := by
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨p, hp, q, hq, _, rfl⟩
      have h1 : |g_uu p.1 p.2| ≤ M := by rw [← Real.norm_eq_abs]; exact hM_max hp
      have h2 : |g_uu q.1 q.2| ≤ M := by rw [← Real.norm_eq_abs]; exact hM_max hq
      linarith [abs_sub (g_uu p.1 p.2) (g_uu q.1 q.2)]
    have hterm2 :=
      le_csSup hbdd ⟨(ξ₂, v), hξ₂_K, ((i : ℝ) / ((N - 2 : ℕ) : ℝ), v), hq_K, hdist_le, rfl⟩
    calc |(((N - 1 : ℕ) : ℝ) / (N : ℝ)) * g_uu ξ₂ v - g_uu ((i : ℝ) / ((N - 2 : ℕ) : ℝ)) v|
        ≤ |(((N - 1 : ℕ) : ℝ) / (N : ℝ)) * g_uu ξ₂ v - g_uu ξ₂ v| +
            |g_uu ξ₂ v - g_uu ((i : ℝ) / ((N - 2 : ℕ) : ℝ)) v| := abs_sub_le _ _ _
      _ ≤ ε N := by dsimp only [ε]; linarith

/-- Uniform mixed forward-difference approximation of `∂_{uv} g` at Bernstein nodal points on
`[0, 1]^2`. -/
lemma diff_uv_approx_uniform {g g_u g_uv : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (fun uv : ℝ × ℝ ↦ g uv.1 uv.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hg_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ g s v) (g_u u v) u)
    (hgu_cont : ContinuousOn (fun uv : ℝ × ℝ ↦ g_u uv.1 uv.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hgu_vderiv : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ g_u u t) (g_uv u v) v)
    (hguv_cont : ContinuousOn (fun uv : ℝ × ℝ ↦ g_uv uv.1 uv.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ i ≤ N - 1, ∀ j ≤ N - 1,
        |(N : ℝ) * ((N : ℝ) *
          (g (((i + 1 : ℕ) : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) -
            g (((i + 1 : ℕ) : ℝ) / N) ((j : ℝ) / N) -
            g ((i : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) +
            g ((i : ℝ) / N) ((j : ℝ) / N))) -
          g_uv ((i : ℝ) / ((N - 1 : ℕ) : ℝ)) ((j : ℝ) / ((N - 1 : ℕ) : ℝ))| ≤ ε N := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), by simp [K]⟩
  obtain ⟨p_max, _, hM_max⟩ := hK_comp.exists_isMaxOn hK_ne hguv_cont.norm
  set M : ℝ := ‖g_uv p_max.1 p_max.2‖
  have huc : UniformContinuousOn (fun uv : ℝ × ℝ ↦ g_uv uv.1 uv.2) K :=
    hK_comp.uniformContinuousOn_of_continuous hguv_cont
  let ε : ℕ → ℝ := fun N ↦
    sSup {r : ℝ | ∃ p ∈ K, ∃ q ∈ K, dist p q ≤ 2 / (N : ℝ) ∧ r = |g_uv p.1 p.2 - g_uv q.1 q.2|}
  refine ⟨ε, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (η / 2) (half_pos hη)
    have hN_ev : ∀ᶠ N : ℕ in atTop, 2 / (N : ℝ) < δ :=
      (tendsto_order.1 (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).2 δ hδ_pos
    filter_upwards [hN_ev] with N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    · have hsup_le : ε N ≤ η / 2 := by
        refine csSup_le ⟨0, ⟨(0, 0), by simp [K], (0, 0), by simp [K],
          by simp only [dist_self]; positivity, by simp⟩⟩ ?_
        rintro _ ⟨p, hp, q, hq, hpq, rfl⟩
        have h1 := (hδ p hp q hq (hpq.trans_lt hN)).le
        rwa [Real.dist_eq] at h1
      linarith
    · exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
  · intro N hN2 i hi j hj
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hN1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    set a : ℝ := (i : ℝ) / N
    set b : ℝ := ((i + 1 : ℕ) : ℝ) / N
    set c : ℝ := (j : ℝ) / N
    set d : ℝ := ((j + 1 : ℕ) : ℝ) / N
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hb1 : b ≤ 1 := (div_le_one hN_pos).2 (by exact_mod_cast (by omega : i + 1 ≤ N))
    have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hd1 : d ≤ 1 := (div_le_one hN_pos).2 (by exact_mod_cast (by omega : j + 1 ≤ N))
    have hab : a < b := div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) hN_pos
    have hcd : c < d := div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) hN_pos
    let ψ : ℝ → ℝ := fun s ↦ g s d - g s c
    have hψ_cont : ContinuousOn ψ (Icc a b) := by
      refine ContinuousOn.sub ?_ ?_
      · refine hg_cont.comp (continuousOn_id.prodMk continuousOn_const) ?_
        intro s hs; exact ⟨⟨ha0.trans hs.1, hs.2.trans hb1⟩, ⟨hc0.trans hcd.le, hd1⟩⟩
      · refine hg_cont.comp (continuousOn_id.prodMk continuousOn_const) ?_
        intro s hs; exact ⟨⟨ha0.trans hs.1, hs.2.trans hb1⟩, ⟨hc0, hcd.le.trans hd1⟩⟩
    have hψ_deriv : ∀ s ∈ Ioo a b, HasDerivAt ψ (g_u s d - g_u s c) s := fun s hs ↦
      (hg_deriv s ⟨ha0.trans_lt hs.1, hs.2.trans_le hb1⟩ d ⟨hc0.trans hcd.le, hd1⟩).sub
        (hg_deriv s ⟨ha0.trans_lt hs.1, hs.2.trans_le hb1⟩ c ⟨hc0, hcd.le.trans hd1⟩)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope ψ (fun s ↦ g_u s d - g_u s c) hab hψ_cont hψ_deriv
    have hξ_01 : ξ ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hξ_mem.1, hξ_mem.2.trans_le hb1⟩
    have hgu_cont_seg : ContinuousOn (fun t ↦ g_u ξ t) (Icc c d) := by
      refine hgu_cont.comp (continuousOn_const.prodMk continuousOn_id) ?_
      intro t ht; exact ⟨Ioo_subset_Icc_self hξ_01, ⟨hc0.trans ht.1, ht.2.trans hd1⟩⟩
    have hgu_deriv_seg : ∀ t ∈ Ioo c d, HasDerivAt (fun r ↦ g_u ξ r) (g_uv ξ t) t := fun t ht ↦
      hgu_vderiv ξ hξ_01 t ⟨hc0.trans_lt ht.1, ht.2.trans_le hd1⟩
    obtain ⟨η, hη_mem, hη_eq⟩ :=
      exists_hasDerivAt_eq_slope (fun t ↦ g_u ξ t) (fun t ↦ g_uv ξ t) hcd
        hgu_cont_seg hgu_deriv_seg
    have hba : b - a = 1 / (N : ℝ) := by
      dsimp only [a, b]; push_cast; field_simp [hN_pos.ne']; ring
    have hdc : d - c = 1 / (N : ℝ) := by
      dsimp only [c, d]; push_cast; field_simp [hN_pos.ne']; ring
    have hslope : (N : ℝ) * ((N : ℝ) * (g b d - g b c - g a d + g a c)) = g_uv ξ η := by
      have h1 : ψ b - ψ a = g b d - g b c - g a d + g a c := by dsimp only [ψ]; ring
      have hξ' := hξ_eq.symm
      have hη' := hη_eq.symm
      rw [hba] at hξ'
      rw [hdc] at hη'
      rw [← h1]
      field_simp [hN_pos.ne'] at hξ' hη' ⊢
      nlinarith
    rw [hslope]
    have hξη_K : (ξ, η) ∈ K :=
      ⟨Ioo_subset_Icc_self hξ_01, ⟨hc0.trans hη_mem.1.le, hη_mem.2.le.trans hd1⟩⟩
    have hq_K : ((i : ℝ) / ((N - 1 : ℕ) : ℝ), (j : ℝ) / ((N - 1 : ℕ) : ℝ)) ∈ K :=
      ⟨⟨div_nonneg (Nat.cast_nonneg _) hN1_pos.le,
        (div_le_one hN1_pos).2 (by exact_mod_cast hi)⟩,
       ⟨div_nonneg (Nat.cast_nonneg _) hN1_pos.le,
        (div_le_one hN1_pos).2 (by exact_mod_cast hj)⟩⟩
    have hN1_eq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hcoord_close : ∀ (k : ℕ) (hk : k ≤ N - 1) (z : ℝ),
        (k : ℝ) / (N : ℝ) ≤ z → z ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) →
          |z - (k : ℝ) / ((N - 1 : ℕ) : ℝ)| ≤ 2 / (N : ℝ) := by
      intro k hk z hlo hhi
      have hk_le_N1 : (k : ℝ) ≤ (N : ℝ) - 1 := by rw [← hN1_eq]; exact_mod_cast hk
      have h1N : 0 ≤ 1 / (N : ℝ) := by positivity
      have h2_le : (k : ℝ) / (N : ℝ) ≤ (k : ℝ) / ((N - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hN1_pos (by rw [hN1_eq]; linarith)
      have h3_ge : (k : ℝ) / ((N - 1 : ℕ) : ℝ) - (k : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
        rw [hN1_eq]
        have hsub : (k : ℝ) / ((N : ℝ) - 1) - (k : ℝ) / (N : ℝ) =
            (k : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
          field_simp [hN_pos.ne', show (N : ℝ) - 1 ≠ 0 by linarith]; ring
        have hle1 : (k : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) ≤
            ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hk_le_N1 (mul_pos hN_pos (by linarith)).le
        have hdiv : ((N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) = 1 / (N : ℝ) := by
          field_simp [hN_pos.ne', show (N : ℝ) - 1 ≠ 0 by linarith]
        linarith
      have hstep : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; field_simp [hN_pos.ne']; ring
      have h2N : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · linarith
      · linarith
    have hdist_le : dist (ξ, η) ((i : ℝ) / ((N - 1 : ℕ) : ℝ), (j : ℝ) / ((N - 1 : ℕ) : ℝ)) ≤
        2 / (N : ℝ) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only
      exact max_le (hcoord_close i hi ξ hξ_mem.1.le hξ_mem.2.le)
        (hcoord_close j hj η hη_mem.1.le hη_mem.2.le)
    have hbdd : BddAbove {r : ℝ | ∃ p ∈ K, ∃ q ∈ K,
        dist p q ≤ 2 / (N : ℝ) ∧ r = |g_uv p.1 p.2 - g_uv q.1 q.2|} := by
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨p, hp, q, hq, _, rfl⟩
      have h1 : |g_uv p.1 p.2| ≤ M := by rw [← Real.norm_eq_abs]; exact hM_max hp
      have h2 : |g_uv q.1 q.2| ≤ M := by rw [← Real.norm_eq_abs]; exact hM_max hq
      linarith [abs_sub (g_uv p.1 p.2) (g_uv q.1 q.2)]
    exact le_csSup hbdd ⟨(ξ, η), hξη_K,
      ((i : ℝ) / ((N - 1 : ℕ) : ℝ), (j : ℝ) / ((N - 1 : ℕ) : ℝ)), hq_K, hdist_le, rfl⟩

end ChebyshevDensity

end Papers.arxiv_2602_07770
