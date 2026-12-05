module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Bachmann, "A Weighted Sum Formula
   for Double Eisenstein Series", arXiv:2607.21358, https://arxiv.org/abs/2607.21358. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.MultipleEisenstein.DivisorGeneratingSeries
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Papers.arxiv_2607_21358.Weights

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating-Series Proof of the Weighted Sum Formula for Multiple Divisor Sums

This module formalizes the bivariate generating-series proof of the weighted sum formula for
multiple divisor generating series $g_k(q)$ and $g_{a,b}(q)$ on $\|q\| < 1$, under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2607.21358».diagCoeffSum`: diagonal coefficient extraction $n! [Z^n] f(Z, Z)$.
- `Papers.«arxiv-2607.21358».diffOpL`: differential operator
  $\mathcal{L} = \partial_X \partial_Y (\partial_X - \partial_Y)^2$.
- `Papers.«arxiv-2607.21358».diffOpA`: transformed differential operator
  $\partial_U \partial_V^2 (\partial_U + \partial_V)$.
- `Papers.«arxiv-2607.21358».calA`, `Papers.«arxiv-2607.21358».calB`,
  `Papers.«arxiv-2607.21358».calD`: diagonal coefficients $\mathcal{A}, \mathcal{B}, \mathcal{D}$.
- `Papers.«arxiv-2607.21358».calA_sub_calB_eq`: generating-series identity
  $\mathcal{A} - \mathcal{B} = \frac{1}{2}\mathcal{D}$.
- `Papers.«arxiv-2607.21358».power_sum_weighted_identity`: quartic power-sum identity.
- `Papers.«arxiv-2607.21358».main_divisorSum`: weighted sum formula for $g_k(q)$ and $g_{a,b}(q)$
  for all $k \ge 6$ and $\|q\| < 1$.
-/

@[expose] public section

namespace Papers.arxiv_2607_21358

open PaperLib.MultipleEisenstein

/-! ### Diagonal Coefficient Extraction and Differential Operators -/

/-- Coefficient of $Z^n / n!$ in the diagonal specialization $f(Z, Z)$ of a bivariate formal
power series $f \in \mathbb{C}[[X, Y]]$. -/
noncomputable def diagCoeffSum (n : ℕ) (f : MvPowerSeries (Fin 2) ℂ) : ℂ :=
  ((n.factorial : ℕ) : ℂ) *
    ∑ r ∈ Finset.range (n + 1),
      MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 (n - r)) f

/-- Definitional expansion of `diagCoeffSum`. -/
theorem diagCoeffSum_def :
    diagCoeffSum = fun (n : ℕ) (f : MvPowerSeries (Fin 2) ℂ) ↦ ((n.factorial : ℕ) : ℂ) *
      ∑ r ∈ Finset.range (n + 1),
        MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 (n - r)) f := rfl

/-- Applied equational lemma for `diagCoeffSum`. -/
theorem diagCoeffSum_apply (n : ℕ) (f : MvPowerSeries (Fin 2) ℂ) :
    diagCoeffSum n f = ((n.factorial : ℕ) : ℂ) *
      ∑ r ∈ Finset.range (n + 1),
        MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 (n - r)) f := rfl

/-- `diagCoeffSum n` vanishes on `0`. -/
@[simp] theorem diagCoeffSum_zero (n : ℕ) : diagCoeffSum n 0 = 0 := by
  simp [diagCoeffSum_apply]

/-- Additivity of `diagCoeffSum n`. -/
@[simp] theorem diagCoeffSum_add (n : ℕ) (f g : MvPowerSeries (Fin 2) ℂ) :
    diagCoeffSum n (f + g) = diagCoeffSum n f + diagCoeffSum n g := by
  simp only [diagCoeffSum_apply, map_add, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `diagCoeffSum n`. -/
@[simp] theorem diagCoeffSum_sub (n : ℕ) (f g : MvPowerSeries (Fin 2) ℂ) :
    diagCoeffSum n (f - g) = diagCoeffSum n f - diagCoeffSum n g := by
  simp only [diagCoeffSum_apply, map_sub, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `diagCoeffSum n`. -/
@[simp] theorem diagCoeffSum_smul (n : ℕ) (c : ℂ) (f : MvPowerSeries (Fin 2) ℂ) :
    diagCoeffSum n (c • f) = c * diagCoeffSum n f := by
  simp only [diagCoeffSum_apply, map_smul, smul_eq_mul, ← Finset.mul_sum]; ring

/-- The bivariate differential operator $\mathcal{L} = \partial_X \partial_Y
(\partial_X - \partial_Y)^2$ on $\mathbb{C}[[X, Y]]$. -/
noncomputable def diffOpL : MvPowerSeries (Fin 2) ℂ →ₗ[ℂ] MvPowerSeries (Fin 2) ℂ :=
  let dx := (MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)).toLinearMap
  let dy := (MvPowerSeries.pderiv (R := ℂ) (1 : Fin 2)).toLinearMap
  dx ∘ₗ dy ∘ₗ (dx ∘ₗ dx - (2 : ℂ) • (dx ∘ₗ dy) + dy ∘ₗ dy)

/-- Definitional expansion of `diffOpL`. -/
theorem diffOpL_def :
    diffOpL =
      let dx := (MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)).toLinearMap
      let dy := (MvPowerSeries.pderiv (R := ℂ) (1 : Fin 2)).toLinearMap
      dx ∘ₗ dy ∘ₗ (dx ∘ₗ dx - (2 : ℂ) • (dx ∘ₗ dy) + dy ∘ₗ dy) := rfl

/-- Applied equational lemma for `diffOpL`. -/
theorem diffOpL_apply (f : MvPowerSeries (Fin 2) ℂ) :
    diffOpL f = MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 1
      (MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 0 f) -
        (2 : ℂ) • MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 1 f) +
        MvPowerSeries.pderiv (R := ℂ) 1 (MvPowerSeries.pderiv (R := ℂ) 1 f))) := rfl

/-- The transformed differential operator $\partial_U \partial_V^2 (\partial_U + \partial_V)$
on $\mathbb{C}[[U, V]]$. -/
noncomputable def diffOpA : MvPowerSeries (Fin 2) ℂ →ₗ[ℂ] MvPowerSeries (Fin 2) ℂ :=
  let dx := (MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)).toLinearMap
  let dy := (MvPowerSeries.pderiv (R := ℂ) (1 : Fin 2)).toLinearMap
  dx ∘ₗ dy ∘ₗ dy ∘ₗ (dx + dy)

/-- Definitional expansion of `diffOpA`. -/
theorem diffOpA_def :
    diffOpA =
      let dx := (MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)).toLinearMap
      let dy := (MvPowerSeries.pderiv (R := ℂ) (1 : Fin 2)).toLinearMap
      dx ∘ₗ dy ∘ₗ dy ∘ₗ (dx + dy) := rfl

/-- Applied equational lemma for `diffOpA`. -/
theorem diffOpA_apply (f : MvPowerSeries (Fin 2) ℂ) :
    diffOpA f = MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 1
      (MvPowerSeries.pderiv (R := ℂ) 1
        (MvPowerSeries.pderiv (R := ℂ) 0 f + MvPowerSeries.pderiv (R := ℂ) 1 f))) := rfl

private lemma pderiv_comm (i j : Fin 2) (f : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.pderiv (R := ℂ) i (MvPowerSeries.pderiv (R := ℂ) j f) =
      MvPowerSeries.pderiv (R := ℂ) j (MvPowerSeries.pderiv (R := ℂ) i f) := by
  ext d; simp only [MvPowerSeries.coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · have hij' : j ≠ i := Ne.symm hij
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne hij', add_zero, add_right_comm d (Finsupp.single i 1)]; ring

private lemma coeff_pderiv_zero_pair (f : MvPowerSeries (Fin 2) ℂ) (r s : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 s)
        (MvPowerSeries.pderiv (R := ℂ) 0 f) =
      ((r : ℂ) + 1) * MvPowerSeries.coeff (Finsupp.single 0 (r + 1) + Finsupp.single 1 s) f := by
  rw [MvPowerSeries.coeff_pderiv]
  have hd : Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s + Finsupp.single 0 1 =
      Finsupp.single 0 (r + 1) + Finsupp.single 1 s := by ext i; fin_cases i <;> simp
  have h0 : ((Finsupp.single (0 : Fin 2) r + Finsupp.single (1 : Fin 2) s) : Fin 2 →₀ ℕ) 0 = r := by
    simp
  rw [hd, h0, mul_comm]

private lemma coeff_pderiv_one_pair (f : MvPowerSeries (Fin 2) ℂ) (r s : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 s)
        (MvPowerSeries.pderiv (R := ℂ) 1 f) =
      ((s : ℂ) + 1) * MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 (s + 1)) f := by
  rw [MvPowerSeries.coeff_pderiv]
  have hd : Finsupp.single (0 : Fin 2) r + Finsupp.single 1 s + Finsupp.single 1 1 =
      Finsupp.single 0 r + Finsupp.single 1 (s + 1) := by ext i; fin_cases i <;> simp
  have h1 : ((Finsupp.single (0 : Fin 2) r + Finsupp.single (1 : Fin 2) s) : Fin 2 →₀ ℕ) 1 = s := by
    simp
  rw [hd, h1, mul_comm]

private lemma coeff_diffOpL_pair (f : MvPowerSeries (Fin 2) ℂ) (r s : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 s) (diffOpL f) =
      ((r : ℂ) + 1) * ((r : ℂ) + 2) * ((r : ℂ) + 3) * ((s : ℂ) + 1) *
        MvPowerSeries.coeff (Finsupp.single 0 (r + 3) + Finsupp.single 1 (s + 1)) f
      - 2 * (((r : ℂ) + 1) * ((r : ℂ) + 2) * ((s : ℂ) + 1) * ((s : ℂ) + 2)) *
        MvPowerSeries.coeff (Finsupp.single 0 (r + 2) + Finsupp.single 1 (s + 2)) f
      + ((r : ℂ) + 1) * ((s : ℂ) + 1) * ((s : ℂ) + 2) * ((s : ℂ) + 3) *
        MvPowerSeries.coeff (Finsupp.single 0 (r + 1) + Finsupp.single 1 (s + 3)) f := by
  rw [diffOpL_apply]
  simp only [coeff_pderiv_zero_pair, coeff_pderiv_one_pair, map_add, map_sub, map_smul, smul_eq_mul]
  push_cast; ring

private lemma coeff_diffOpA_pair (f : MvPowerSeries (Fin 2) ℂ) (r s : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 s) (diffOpA f) =
      ((r : ℂ) + 1) * ((r : ℂ) + 2) * ((s : ℂ) + 1) * ((s : ℂ) + 2) *
        MvPowerSeries.coeff (Finsupp.single 0 (r + 2) + Finsupp.single 1 (s + 2)) f
      + ((r : ℂ) + 1) * ((s : ℂ) + 1) * ((s : ℂ) + 2) * ((s : ℂ) + 3) *
        MvPowerSeries.coeff (Finsupp.single 0 (r + 1) + Finsupp.single 1 (s + 3)) f := by
  rw [diffOpA_apply]; simp only [coeff_pderiv_zero_pair, coeff_pderiv_one_pair, map_add]
  push_cast; ring

/-! ### Annihilation of Diagonal Terms and Swap Symmetry -/

/-- Any series in $\mathbb{C}[[X, Y]]$ depending only on $X + Y$, i.e. whose $(r, s)$-coefficient
is $\binom{r+s}{r} c_{r+s}$, lies in the kernel of `diffOpL`. -/
theorem diffOpL_eq_zero_of_choose_mul {f : MvPowerSeries (Fin 2) ℂ} {c : ℕ → ℂ}
    (hf : ∀ d : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff d f = (Nat.choose (d 0 + d 1) (d 0) : ℂ) * c (d 0 + d 1)) :
    diffOpL f = 0 := by
  have hp : MvPowerSeries.pderiv (R := ℂ) 0 f = MvPowerSeries.pderiv (R := ℂ) 1 f := by
    ext d; rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, hf, hf]
    have h00 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = d 0 + 1 := by simp
    have h01 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = d 1 := by simp
    have h10 : (d + Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = d 0 := by simp
    have h11 : (d + Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = d 1 + 1 := by simp
    rw [h00, h01, h10, h11, add_right_comm (d 0) 1 (d 1), ← add_assoc (d 0) (d 1) 1]
    have hc0 : (Nat.choose (d 0 + d 1 + 1) (d 0 + 1) : ℂ) * ((d 0 : ℂ) + 1) =
        ((d 0 + d 1 + 1 : ℕ) : ℂ) * (Nat.choose (d 0 + d 1) (d 0) : ℂ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (d 0 + d 1) (d 0)).symm
    have hc1 : (Nat.choose (d 0 + d 1 + 1) (d 0) : ℂ) * ((d 1 : ℂ) + 1) =
        ((d 0 + d 1 + 1 : ℕ) : ℂ) * (Nat.choose (d 0 + d 1) (d 0) : ℂ) := by
      have hsym : Nat.choose (d 0 + d 1 + 1) (d 0) = Nat.choose (d 0 + d 1 + 1) (d 1 + 1) := by
        rw [← Nat.choose_symm (by omega : d 1 + 1 ≤ d 0 + d 1 + 1)]; congr 1; omega
      have hsym2 : Nat.choose (d 0 + d 1) (d 0) = Nat.choose (d 0 + d 1) (d 1) := by
        rw [← Nat.choose_symm (by omega : d 1 ≤ d 0 + d 1)]; congr 1; omega
      exact_mod_cast (by rw [hsym, ← Nat.add_one_mul_choose_eq (d 0 + d 1) (d 1), hsym2])
    calc
      (Nat.choose (d 0 + d 1 + 1) (d 0 + 1) : ℂ) * c (d 0 + d 1 + 1) * ((d 0 : ℂ) + 1)
          = ((Nat.choose (d 0 + d 1 + 1) (d 0 + 1) : ℂ) * ((d 0 : ℂ) + 1)) *
              c (d 0 + d 1 + 1) := by ring
      _ = ((d 0 + d 1 + 1 : ℕ) : ℂ) * (Nat.choose (d 0 + d 1) (d 0) : ℂ) *
            c (d 0 + d 1 + 1) := by rw [hc0]
      _ = ((Nat.choose (d 0 + d 1 + 1) (d 0) : ℂ) * ((d 1 : ℂ) + 1)) *
            c (d 0 + d 1 + 1) := by rw [hc1]
      _ = (Nat.choose (d 0 + d 1 + 1) (d 0) : ℂ) * c (d 0 + d 1 + 1) * ((d 1 : ℂ) + 1) := by ring
  have h00 : MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 0 f) =
      MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 1 f) :=
    congrArg (MvPowerSeries.pderiv (R := ℂ) 0) hp
  have h11 : MvPowerSeries.pderiv (R := ℂ) 1 (MvPowerSeries.pderiv (R := ℂ) 1 f) =
      MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 1 f) :=
    (congrArg (MvPowerSeries.pderiv (R := ℂ) 1) hp.symm).trans (pderiv_comm 1 0 f)
  rw [diffOpL_apply, h00, h11]
  have hz : MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 1 f) -
      (2 : ℂ) • MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 1 f) +
      MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 1 f) = 0 := by module
  rw [hz, map_zero, map_zero]

/-- `diffOpL` annihilates `gGenSeriesXY q`. -/
theorem diffOpL_gGenSeriesXY (q : ℂ) : diffOpL (gGenSeriesXY q) = 0 :=
  diffOpL_eq_zero_of_choose_mul (c := fun m ↦ singleGSeries (m + 1) q) fun d ↦
    coeff_gGenSeriesXY q d

/-- `diffOpL` annihilates `gShuffleRemSeries q`. -/
theorem diffOpL_gShuffleRemSeries (q : ℂ) : diffOpL (gShuffleRemSeries q) = 0 :=
  diffOpL_eq_zero_of_choose_mul (c := fun m ↦ singleGRem m q) fun d ↦
    coeff_gShuffleRemSeries_eq_choose_mul_singleGRem q d

/-- Invariance of `diagCoeffSum n (diffOpL ·)` under swapping $X$ and $Y$ in `gGenSeriesTwo q`. -/
theorem diagCoeffSum_diffOpL_swap (n : ℕ) (q : ℂ) :
    diagCoeffSum n (diffOpL (gGenSeriesTwoSwap q)) =
      diagCoeffSum n (diffOpL (gGenSeriesTwo q)) := by
  rw [diagCoeffSum_apply, diagCoeffSum_apply]; congr 1
  have hswap : ∀ r s : ℕ, MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 s)
      (diffOpL (gGenSeriesTwoSwap q)) =
      MvPowerSeries.coeff (Finsupp.single 0 s + Finsupp.single 1 r)
        (diffOpL (gGenSeriesTwo q)) := by
    intro r s; rw [coeff_diffOpL_pair, coeff_diffOpL_pair]
    simp only [coeff_gGenSeriesTwoSwap, coeff_gGenSeriesTwo, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]; ring
  calc
    ∑ r ∈ Finset.range (n + 1), MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 (n - r))
        (diffOpL (gGenSeriesTwoSwap q))
        = ∑ r ∈ Finset.range (n + 1), MvPowerSeries.coeff
            (Finsupp.single 0 (n - r) + Finsupp.single 1 r) (diffOpL (gGenSeriesTwo q)) :=
          Finset.sum_congr rfl fun r _ ↦ hswap r (n - r)
    _ = ∑ r ∈ Finset.range (n + 1), MvPowerSeries.coeff (Finsupp.single 0 (n + 1 - 1 - r) +
          Finsupp.single 1 (n - (n + 1 - 1 - r))) (diffOpL (gGenSeriesTwo q)) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          have h1 : n + 1 - 1 - r = n - r := by omega
          have h2 : n - (n - r) = r := by omega
          rw [h1, h2]
    _ = ∑ r ∈ Finset.range (n + 1), MvPowerSeries.coeff
          (Finsupp.single 0 r + Finsupp.single 1 (n - r)) (diffOpL (gGenSeriesTwo q)) :=
          Finset.sum_range_reflect (fun r ↦ MvPowerSeries.coeff
            (Finsupp.single 0 r + Finsupp.single 1 (n - r)) (diffOpL (gGenSeriesTwo q))) (n + 1)

/-! ### Chain Rule for Linear Substitutions and Diagonal Identity -/

private lemma hasSubst_XY_X : MvPowerSeries.HasSubst
    ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ), MvPowerSeries.X 0] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp

private lemma hasSubst_XY_Y : MvPowerSeries.HasSubst
    ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ), MvPowerSeries.X 1] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp

private lemma pderiv_subst_coe {a : Fin 2 → MvPowerSeries (Fin 2) ℂ}
    (ha : MvPowerSeries.HasSubst a) (i : Fin 2) (p : MvPolynomial (Fin 2) ℂ) :
    MvPowerSeries.pderiv (R := ℂ) i (MvPowerSeries.subst a (p : MvPowerSeries (Fin 2) ℂ)) =
      MvPowerSeries.pderiv (R := ℂ) i (a 0) * MvPowerSeries.subst a
          (MvPowerSeries.pderiv (R := ℂ) 0 (p : MvPowerSeries (Fin 2) ℂ)) +
        MvPowerSeries.pderiv (R := ℂ) i (a 1) * MvPowerSeries.subst a
          (MvPowerSeries.pderiv (R := ℂ) 1 (p : MvPowerSeries (Fin 2) ℂ)) := by
  have h0 : MvPowerSeries.subst a (0 : MvPowerSeries (Fin 2) ℂ) = 0 := by
    rw [← MvPowerSeries.substAlgHom_apply ha, map_zero]
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.coe_C, MvPowerSeries.subst_C, MvPowerSeries.pderiv_C, h0, mul_zero,
      add_zero]
  | add p q hp hq =>
    simp only [MvPolynomial.coe_add, MvPowerSeries.subst_add ha, map_add]; rw [hp, hq]; ring
  | mul_X p s hp =>
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, MvPowerSeries.subst_mul ha,
      MvPowerSeries.subst_X ha, Derivation.leibniz, smul_eq_mul]; rw [hp]
    by_cases hs : s = 0
    · subst hs
      simp only [MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne
        (by decide : (0 : Fin 2) ≠ 1), MvPowerSeries.subst_add ha, MvPowerSeries.subst_mul ha,
        MvPowerSeries.subst_X ha, h0, mul_one, mul_zero]; ring
    · have hs1 : s = 1 := Fin.eq_one_of_ne_zero s hs; subst hs1
      simp only [MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne
        (by decide : (1 : Fin 2) ≠ 0), MvPowerSeries.subst_add ha, MvPowerSeries.subst_mul ha,
        MvPowerSeries.subst_X ha, h0, mul_one, mul_zero]; ring

private lemma pderiv_subst_linear {a : Fin 2 → MvPowerSeries (Fin 2) ℂ}
    (ha0 : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) (i : Fin 2) (c : Fin 2 → ℂ)
    (hc : ∀ j, MvPowerSeries.pderiv (R := ℂ) i (a j) = MvPowerSeries.C (c j))
    (f : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.pderiv (R := ℂ) i (MvPowerSeries.subst a f) =
      c 0 • MvPowerSeries.subst a (MvPowerSeries.pderiv (R := ℂ) 0 f) +
        c 1 • MvPowerSeries.subst a (MvPowerSeries.pderiv (R := ℂ) 1 f) := by
  have ha : MvPowerSeries.HasSubst a := MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  ext d; let K : ℕ := d.degree + 2; let p : MvPolynomial (Fin 2) ℂ := f.truncTotal K
  have hdeg_d : d.degree < d.degree + 1 := Nat.lt_succ_self _
  have hdeg_di : (d + Finsupp.single i 1).degree < K := by simp [K]
  have hL : MvPowerSeries.coeff d (MvPowerSeries.pderiv (R := ℂ) i (MvPowerSeries.subst a f)) =
      MvPowerSeries.coeff d (MvPowerSeries.pderiv (R := ℂ) i
        (MvPowerSeries.subst a (p : MvPowerSeries (Fin 2) ℂ))) := by
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]; congr 1
    rw [← MvPowerSeries.coeff_truncTotal (n := K) _ hdeg_di,
      MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst (k := K) ha0,
      MvPowerSeries.coeff_truncTotal (n := K) _ hdeg_di]
  have hR : ∀ j : Fin 2, MvPowerSeries.coeff d
      (MvPowerSeries.subst a (MvPowerSeries.pderiv (R := ℂ) j f)) =
      MvPowerSeries.coeff d (MvPowerSeries.subst a
        (MvPowerSeries.pderiv (R := ℂ) j (p : MvPowerSeries (Fin 2) ℂ))) := by
    intro j
    have htrunc_eq : (MvPowerSeries.pderiv (R := ℂ) j f).truncTotal (d.degree + 1) =
        (MvPowerSeries.pderiv (R := ℂ) j
          (p : MvPowerSeries (Fin 2) ℂ)).truncTotal (d.degree + 1) := by
      ext e; by_cases he : e.degree < d.degree + 1
      · rw [MvPowerSeries.coeff_truncTotal _ he, MvPowerSeries.coeff_truncTotal _ he,
          MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
        have hej : (e + Finsupp.single j 1).degree < K := by
          simp only [map_add, Finsupp.degree_single, K]; omega
        congr 1; rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hej]
      · have hle : d.degree + 1 ≤ e.degree := not_lt.mp he
        rw [MvPowerSeries.coeff_truncTotal_eq_zero _ hle,
          MvPowerSeries.coeff_truncTotal_eq_zero _ hle]
    have h1 := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦ q.coeff d)
      (MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst (a := a)
        (f := MvPowerSeries.pderiv (R := ℂ) j f) (k := d.degree + 1) ha0)
    have h2 := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦ q.coeff d)
      (MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst (a := a)
        (f := MvPowerSeries.pderiv (R := ℂ) j (p : MvPowerSeries (Fin 2) ℂ))
        (k := d.degree + 1) ha0)
    rw [MvPowerSeries.coeff_truncTotal _ hdeg_d] at h1 h2; rw [h1, h2, htrunc_eq]
  rw [hL, pderiv_subst_coe ha i p, hc 0, hc 1]
  simp only [map_add, MvPowerSeries.coeff_C_mul, map_smul, smul_eq_mul, hR 0, hR 1]

private lemma pderiv_zero_subst_XY_X (f : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)
        (MvPowerSeries.subst ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
          MvPowerSeries.X 0] f) =
      MvPowerSeries.subst ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
          MvPowerSeries.X 0]
        (MvPowerSeries.pderiv (R := ℂ) 0 f + MvPowerSeries.pderiv (R := ℂ) 1 f) := by
  have hc : ∀ j : Fin 2, MvPowerSeries.pderiv (R := ℂ) 0
      (![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
        MvPowerSeries.X 0] j) = MvPowerSeries.C (![(1 : ℂ), 1] j) := fun j ↦ by
    fin_cases j <;> simp
  refine (pderiv_subst_linear (fun s ↦ by fin_cases s <;> simp) 0 ![1, 1] hc f).trans ?_
  simp [MvPowerSeries.subst_add hasSubst_XY_X]

private lemma pderiv_one_subst_XY_X (f : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.pderiv (R := ℂ) (1 : Fin 2)
        (MvPowerSeries.subst ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
          MvPowerSeries.X 0] f) =
      MvPowerSeries.subst ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
          MvPowerSeries.X 0] (MvPowerSeries.pderiv (R := ℂ) 0 f) := by
  have hc : ∀ j : Fin 2, MvPowerSeries.pderiv (R := ℂ) 1
      (![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
        MvPowerSeries.X 0] j) = MvPowerSeries.C (![(1 : ℂ), 0] j) := fun j ↦ by
    fin_cases j <;> simp
  refine (pderiv_subst_linear (fun s ↦ by fin_cases s <;> simp) 1 ![1, 0] hc f).trans ?_; simp

private lemma pderiv_zero_subst_XY_Y (f : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.pderiv (R := ℂ) (0 : Fin 2)
        (MvPowerSeries.subst ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
          MvPowerSeries.X 1] f) =
      MvPowerSeries.subst ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
          MvPowerSeries.X 1] (MvPowerSeries.pderiv (R := ℂ) 0 f) := by
  have hc : ∀ j : Fin 2, MvPowerSeries.pderiv (R := ℂ) 0
      (![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
        MvPowerSeries.X 1] j) = MvPowerSeries.C (![(1 : ℂ), 0] j) := fun j ↦ by
    fin_cases j <;> simp
  refine (pderiv_subst_linear (fun s ↦ by fin_cases s <;> simp) 0 ![1, 0] hc f).trans ?_; simp

private lemma pderiv_one_subst_XY_Y (f : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.pderiv (R := ℂ) (1 : Fin 2)
        (MvPowerSeries.subst ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
          MvPowerSeries.X 1] f) =
      MvPowerSeries.subst ![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
          MvPowerSeries.X 1]
        (MvPowerSeries.pderiv (R := ℂ) 0 f + MvPowerSeries.pderiv (R := ℂ) 1 f) := by
  have hc : ∀ j : Fin 2, MvPowerSeries.pderiv (R := ℂ) 1
      (![(MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ),
        MvPowerSeries.X 1] j) = MvPowerSeries.C (![(1 : ℂ), 1] j) := fun j ↦ by
    fin_cases j <;> simp
  refine (pderiv_subst_linear (fun s ↦ by fin_cases s <;> simp) 1 ![1, 1] hc f).trans ?_
  simp [MvPowerSeries.subst_add hasSubst_XY_Y]

/-- Chain rule for `diffOpL` applied to the substitution $(X, Y) \mapsto (X + Y, X)$. -/
theorem diffOpL_subst_XY_X (f : MvPowerSeries (Fin 2) ℂ) :
    diffOpL (MvPowerSeries.subst ![MvPowerSeries.X 0 + MvPowerSeries.X 1, MvPowerSeries.X 0] f) =
      MvPowerSeries.subst ![MvPowerSeries.X 0 + MvPowerSeries.X 1, MvPowerSeries.X 0]
        (diffOpA f) := by
  simp only [diffOpL_apply, pderiv_zero_subst_XY_X, pderiv_one_subst_XY_X]
  rw [← MvPowerSeries.subst_smul hasSubst_XY_X, ← MvPowerSeries.subst_sub hasSubst_XY_X,
    ← MvPowerSeries.subst_add hasSubst_XY_X, pderiv_one_subst_XY_X, pderiv_zero_subst_XY_X]
  congr 1
  have hid : MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 0 f +
        MvPowerSeries.pderiv (R := ℂ) 1 f) +
      MvPowerSeries.pderiv (R := ℂ) 1 (MvPowerSeries.pderiv (R := ℂ) 0 f +
        MvPowerSeries.pderiv (R := ℂ) 1 f) -
      (2 : ℂ) • (MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 0 f) +
        MvPowerSeries.pderiv (R := ℂ) 1 (MvPowerSeries.pderiv (R := ℂ) 0 f)) +
      MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 0 f) =
      MvPowerSeries.pderiv (R := ℂ) 1 (MvPowerSeries.pderiv (R := ℂ) 1 f) := by
    simp only [map_add]; rw [pderiv_comm 1 0 f]; module
  rw [hid, diffOpA_apply]; simp only [map_add]
  conv_rhs => rw [pderiv_comm 1 0 f, pderiv_comm 1 0 (MvPowerSeries.pderiv (R := ℂ) 1 f)]
  rw [pderiv_comm 1 0 (MvPowerSeries.pderiv (R := ℂ) 1 (MvPowerSeries.pderiv (R := ℂ) 1 f))]

/-- Chain rule for `diffOpL` applied to the substitution $(X, Y) \mapsto (X + Y, Y)$. -/
theorem diffOpL_subst_XY_Y (f : MvPowerSeries (Fin 2) ℂ) :
    diffOpL (MvPowerSeries.subst ![MvPowerSeries.X 0 + MvPowerSeries.X 1, MvPowerSeries.X 1] f) =
      MvPowerSeries.subst ![MvPowerSeries.X 0 + MvPowerSeries.X 1, MvPowerSeries.X 1]
        (diffOpA f) := by
  simp only [diffOpL_apply, pderiv_zero_subst_XY_Y, pderiv_one_subst_XY_Y]
  rw [← MvPowerSeries.subst_smul hasSubst_XY_Y, ← MvPowerSeries.subst_sub hasSubst_XY_Y,
    ← MvPowerSeries.subst_add hasSubst_XY_Y, pderiv_one_subst_XY_Y, pderiv_zero_subst_XY_Y]
  congr 1
  have hid : MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 0 f) -
      (2 : ℂ) • (MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 0 f +
        MvPowerSeries.pderiv (R := ℂ) 1 f)) +
      (MvPowerSeries.pderiv (R := ℂ) 0 (MvPowerSeries.pderiv (R := ℂ) 0 f +
        MvPowerSeries.pderiv (R := ℂ) 1 f) +
      MvPowerSeries.pderiv (R := ℂ) 1 (MvPowerSeries.pderiv (R := ℂ) 0 f +
        MvPowerSeries.pderiv (R := ℂ) 1 f)) =
      MvPowerSeries.pderiv (R := ℂ) 1 (MvPowerSeries.pderiv (R := ℂ) 1 f) := by
    simp only [map_add]; rw [pderiv_comm 1 0 f]; module
  rw [hid, diffOpA_apply]; simp only [map_add]
  conv_rhs => rw [pderiv_comm 1 0 f, pderiv_comm 1 0 (MvPowerSeries.pderiv (R := ℂ) 1 f)]

private lemma coeff_single_zero_subst_smul_X (α β : ℂ) (n : ℕ) (h : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) n)
        (MvPowerSeries.subst ![α • (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ),
          β • MvPowerSeries.X 0] h) =
      ∑ r ∈ Finset.range (n + 1), α ^ r * β ^ (n - r) *
        MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 (n - r)) h := by
  have ha : MvPowerSeries.HasSubst ![α • (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ),
      β • MvPowerSeries.X 0] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp
  rw [MvPowerSeries.coeff_subst (R := ℂ) (S := ℂ) ha h (Finsupp.single (0 : Fin 2) n)]
  have hprod : ∀ e : Fin 2 →₀ ℕ,
      (e.prod fun s m ↦ ![α • (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ),
          β • MvPowerSeries.X 0] s ^ m) =
        MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) (e 0 + e 1))
          (α ^ (e 0) * β ^ (e 1)) := by
    intro e
    rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ ↦ by simp),
      Fin.prod_univ_two]
    dsimp
    rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, mul_pow, mul_pow,
      ← map_pow MvPowerSeries.C, ← map_pow MvPowerSeries.C]
    have hmul : (MvPowerSeries.C (α ^ e 0) * MvPowerSeries.X (0 : Fin 2) ^ e 0 *
        (MvPowerSeries.C (β ^ e 1) * MvPowerSeries.X (0 : Fin 2) ^ e 1) :
          MvPowerSeries (Fin 2) ℂ) =
        MvPowerSeries.C (α ^ e 0 * β ^ e 1) *
          (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℂ) ^ (e 0 + e 1) := by
      rw [map_mul, pow_add]; ring
    ext d; rw [hmul, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial, mul_ite, mul_one, mul_zero]
  let φ : ℕ → (Fin 2 →₀ ℕ) := fun r ↦ Finsupp.single 0 r + Finsupp.single 1 (n - r)
  have hzero : ∀ e : Fin 2 →₀ ℕ, e ∉ (Finset.range (n + 1)).image φ →
      MvPowerSeries.coeff e h • MvPowerSeries.coeff (Finsupp.single 0 n)
        (e.prod fun s m ↦ ![α • (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ),
          β • MvPowerSeries.X 0] s ^ m) = 0 := by
    intro e he; rw [hprod e, MvPowerSeries.coeff_monomial]; split_ifs with hiff
    · exfalso; apply he; rw [Finset.mem_image]
      have hsum : e 0 + e 1 = n := by simpa using congrArg (· 0) hiff.symm
      refine ⟨e 0, Finset.mem_range.mpr (by omega), ?_⟩
      ext i; fin_cases i <;> simp [φ]; omega
    · simp
  rw [finsum_eq_sum_of_support_subset _ (fun e he ↦ by by_contra hnot; exact he (hzero e hnot)),
    Finset.sum_image (fun r₁ _ r₂ _ heq ↦ by simpa [φ] using congrArg (· 0) heq)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
  rw [hprod (φ r), MvPowerSeries.coeff_monomial]
  have hφ0 : (φ r) 0 = r := by simp [φ]
  have hφ1 : (φ r) 1 = n - r := by simp [φ]
  have hsum : r + (n - r) = n := by omega
  rw [hφ0, hφ1, hsum, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul]; ring

private lemma diagCoeffSum_subst_2_1 {a : Fin 2 → MvPowerSeries (Fin 2) ℂ}
    (ha : MvPowerSeries.HasSubst a)
    (hdiag_a : (fun s ↦ MvPowerSeries.subst ![MvPowerSeries.X 0, MvPowerSeries.X 0] (a s)) =
      ![(2 : ℂ) • (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ), (1 : ℂ) • MvPowerSeries.X 0])
    (n : ℕ) (g : MvPowerSeries (Fin 2) ℂ) :
    diagCoeffSum n (MvPowerSeries.subst a g) = ((n.factorial : ℕ) : ℂ) *
      ∑ r ∈ Finset.range (n + 1),
        (2 : ℂ) ^ r * MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 (n - r)) g := by
  have h1 := coeff_single_zero_subst_smul_X 1 1 n (MvPowerSeries.subst a g)
  simp only [one_smul, one_pow, mul_one, one_mul] at h1
  have hdiag : MvPowerSeries.HasSubst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ),
      MvPowerSeries.X 0] := MvPowerSeries.HasSubst.X_X
  rw [diagCoeffSum_apply, ← h1, MvPowerSeries.subst_comp_subst_apply (R := ℂ) (S := ℂ) (T := ℂ)
    ha hdiag g, hdiag_a, coeff_single_zero_subst_smul_X 2 1 n g]
  simp only [one_pow, mul_one]

/-- The diagonal coefficient $\mathcal{A}_n(q)$ arising from $T(X + Y, X)$ under $\mathcal{L}$.
-/
noncomputable def calA (q : ℂ) (n : ℕ) : ℂ := diagCoeffSum n (diffOpL
  (MvPowerSeries.subst ![MvPowerSeries.X 0 + MvPowerSeries.X 1, MvPowerSeries.X 0]
    (gGenSeriesTwo q)))

/-- Definitional expansion of `calA`. -/
theorem calA_def : calA = fun (q : ℂ) (n : ℕ) ↦ diagCoeffSum n (diffOpL (MvPowerSeries.subst
    ![MvPowerSeries.X 0 + MvPowerSeries.X 1, MvPowerSeries.X 0] (gGenSeriesTwo q))) := rfl

/-- Applied equational lemma for `calA`. -/
theorem calA_apply (q : ℂ) (n : ℕ) : calA q n = diagCoeffSum n (diffOpL (MvPowerSeries.subst
    ![MvPowerSeries.X 0 + MvPowerSeries.X 1, MvPowerSeries.X 0] (gGenSeriesTwo q))) := rfl

/-- The diagonal coefficient $\mathcal{B}_n(q)$ arising from $T(X, Y)$ under $\mathcal{L}$. -/
noncomputable def calB (q : ℂ) (n : ℕ) : ℂ := diagCoeffSum n (diffOpL (gGenSeriesTwo q))

/-- Definitional expansion of `calB`. -/
theorem calB_def :
    calB = fun (q : ℂ) (n : ℕ) ↦ diagCoeffSum n (diffOpL (gGenSeriesTwo q)) := rfl

/-- Applied equational lemma for `calB`. -/
theorem calB_apply (q : ℂ) (n : ℕ) :
    calB q n = diagCoeffSum n (diffOpL (gGenSeriesTwo q)) := rfl

/-- The diagonal coefficient $\mathcal{D}_n(q)$ arising from $\Delta(X, Y)$ under $\mathcal{L}$.
-/
noncomputable def calD (q : ℂ) (n : ℕ) : ℂ := diagCoeffSum n (diffOpL (gStuffleDiagSeries q))

/-- Definitional expansion of `calD`. -/
theorem calD_def :
    calD = fun (q : ℂ) (n : ℕ) ↦ diagCoeffSum n (diffOpL (gStuffleDiagSeries q)) := rfl

/-- Applied equational lemma for `calD`. -/
theorem calD_apply (q : ℂ) (n : ℕ) :
    calD q n = diagCoeffSum n (diffOpL (gStuffleDiagSeries q)) := rfl

/-- Expresses `calA q n` via `diffOpA (gGenSeriesTwo q)`. -/
theorem calA_eq_diagCoeffSum_diffOpA (q : ℂ) (n : ℕ) :
    calA q n = ((n.factorial : ℕ) : ℂ) * ∑ r ∈ Finset.range (n + 1), (2 : ℂ) ^ r *
      MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 (n - r))
        (diffOpA (gGenSeriesTwo q)) := by
  have hdiag : MvPowerSeries.HasSubst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ),
      MvPowerSeries.X 0] := MvPowerSeries.HasSubst.X_X
  rw [calA_apply, diffOpL_subst_XY_X]
  refine diagCoeffSum_subst_2_1 hasSubst_XY_X ?_ n _
  funext s; fin_cases s
  · simp [MvPowerSeries.subst_add hdiag, MvPowerSeries.subst_X hdiag, two_smul]
  · simp [MvPowerSeries.subst_X hdiag]

/-- The $T(X + Y, Y)$ term yields the same diagonal coefficient `calA q n` under
`diagCoeffSum n ∘ diffOpL`. -/
theorem diagCoeffSum_diffOpL_subst_XY_Y (q : ℂ) (n : ℕ) :
    diagCoeffSum n (diffOpL (MvPowerSeries.subst
        ![MvPowerSeries.X 0 + MvPowerSeries.X 1, MvPowerSeries.X 1] (gGenSeriesTwo q))) =
      calA q n := by
  have hdiag : MvPowerSeries.HasSubst ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ),
      MvPowerSeries.X 0] := MvPowerSeries.HasSubst.X_X
  rw [calA_eq_diagCoeffSum_diffOpA, diffOpL_subst_XY_Y]
  refine diagCoeffSum_subst_2_1 hasSubst_XY_Y ?_ n _
  funext s; fin_cases s
  · simp [MvPowerSeries.subst_add hdiag, MvPowerSeries.subst_X hdiag, two_smul]
  · simp [MvPowerSeries.subst_X hdiag]

/-- Fundamental relation $\mathcal{A} - \mathcal{B} = \frac{1}{2}\mathcal{D}$ between the
diagonal coefficients on $\|q\| < 1$. -/
theorem calA_sub_calB_eq {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    calA q n - calB q n = (1 / 2 : ℂ) * calD q n := by
  have hst :=
    congrArg (fun f ↦ diagCoeffSum n (diffOpL f)) (gGenSeriesX_mul_gGenSeriesY_eq_stuffle hq)
  have hsh :=
    congrArg (fun f ↦ diagCoeffSum n (diffOpL f)) (gGenSeriesX_mul_gGenSeriesY_eq_shuffle hq)
  simp only [map_add, map_sub, diagCoeffSum_add, diagCoeffSum_diffOpL_swap, diffOpL_gGenSeriesXY,
    diffOpL_gShuffleRemSeries, sub_zero, add_zero, diagCoeffSum_diffOpL_subst_XY_Y] at hst hsh
  have hrel : calB q n + calB q n + calD q n = calA q n + calA q n := by
    rw [← calB_apply, ← calD_apply] at hst; exact hst.symm.trans hsh
  linear_combination -(1 / 2 : ℂ) * hrel

/-! ### Left-Hand Side Coefficient Extraction via `mu_generating_poly` -/

private lemma choose_factorial_C {n r : ℕ} (hrn : r ≤ n) :
    (Nat.choose n r : ℂ) * ((r.factorial : ℂ) * ((n - r).factorial : ℂ)) =
      (n.factorial : ℂ) := by
  exact_mod_cast (by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hrn])

private lemma fac1C (m : ℕ) : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
  exact_mod_cast Nat.factorial_succ m

private lemma fac2C (m : ℕ) :
    ((m + 2).factorial : ℂ) = ((m : ℂ) + 1) * ((m : ℂ) + 2) * (m.factorial : ℂ) := by
  rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring

private lemma fac3C (m : ℕ) :
    ((m + 3).factorial : ℂ) =
      ((m : ℂ) + 1) * ((m : ℂ) + 2) * ((m : ℂ) + 3) * (m.factorial : ℂ) := by
  rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring

private lemma calA_eq_sum_gCoeffTwo (q : ℂ) (n : ℕ) :
    calA q n = ∑ r ∈ Finset.range (n + 1), (2 : ℂ) ^ r * (Nat.choose n r : ℂ) *
      (gCoeffTwo q (r + 2) (n - r + 2) + gCoeffTwo q (r + 1) (n - r + 3)) := by
  rw [calA_eq_diagCoeffSum_diffOpA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hchooseC := choose_factorial_C (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  rw [coeff_diffOpA_pair]
  simp only [coeff_gGenSeriesTwo, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
  rw [gCoeffTwo_def, gCoeffTwo_def]; push_cast
  rw [fac2C r, fac2C (n - r), fac1C r, fac3C (n - r), ← hchooseC]; ring

private lemma calB_eq_sum_gCoeffTwo (q : ℂ) (n : ℕ) :
    calB q n = ∑ r ∈ Finset.range (n + 1), (Nat.choose n r : ℂ) *
      (gCoeffTwo q (r + 3) (n - r + 1) - 2 * gCoeffTwo q (r + 2) (n - r + 2) +
        gCoeffTwo q (r + 1) (n - r + 3)) := by
  rw [calB_apply, diagCoeffSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hchooseC := choose_factorial_C (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  rw [coeff_diffOpL_pair]
  simp only [coeff_gGenSeriesTwo, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
  rw [gCoeffTwo_def, gCoeffTwo_def, gCoeffTwo_def]; push_cast
  rw [fac3C r, fac1C (n - r), fac2C r, fac2C (n - r), fac1C r, fac3C (n - r), ← hchooseC]; ring

private noncomputable def evalHomog (q : ℂ) (N : ℕ) (f : MvPowerSeries (Fin 2) ℂ) : ℂ :=
  ∑ r ∈ Finset.range (N + 1),
    MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 (N - r)) f * gCoeffTwo q r (N - r)

private lemma evalHomog_add (q : ℂ) (N : ℕ) (f g : MvPowerSeries (Fin 2) ℂ) :
    evalHomog q N (f + g) = evalHomog q N f + evalHomog q N g := by
  simp only [evalHomog, map_add, add_mul, Finset.sum_add_distrib]

private lemma evalHomog_sub (q : ℂ) (N : ℕ) (f g : MvPowerSeries (Fin 2) ℂ) :
    evalHomog q N (f - g) = evalHomog q N f - evalHomog q N g := by
  simp only [evalHomog, map_sub, sub_mul, Finset.sum_sub_distrib]

private lemma evalHomog_C_mul (q : ℂ) (N : ℕ) (c : ℂ) (f : MvPowerSeries (Fin 2) ℂ) :
    evalHomog q N (MvPowerSeries.C c * f) = c * evalHomog q N f := by
  simp only [evalHomog, MvPowerSeries.coeff_C_mul, Finset.mul_sum, mul_assoc]

private lemma evalHomog_sum {ι : Type*} (q : ℂ) (N : ℕ) (s : Finset ι)
    (F : ι → MvPowerSeries (Fin 2) ℂ) :
    evalHomog q N (∑ i ∈ s, F i) = ∑ i ∈ s, evalHomog q N (F i) := by
  simp only [evalHomog, map_sum, Finset.sum_mul]; exact Finset.sum_comm

private lemma evalHomog_X_pow_mul (q : ℂ) {N a b : ℕ} (hab : a + b = N) :
    evalHomog q N (MvPowerSeries.X 0 ^ a * MvPowerSeries.X 1 ^ b) = gCoeffTwo q a b := by
  have hmon : (MvPowerSeries.X (0 : Fin 2) ^ a * MvPowerSeries.X 1 ^ b : MvPowerSeries (Fin 2) ℂ) =
      MvPowerSeries.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
    ext d; rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
      one_mul]
  rw [evalHomog, hmon, Finset.sum_eq_single a]
  · have hba : N - a = b := by omega
    rw [hba, MvPowerSeries.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  · intro r _ hne; rw [MvPowerSeries.coeff_monomial]
    have hneq : Finsupp.single (0 : Fin 2) r + Finsupp.single 1 (N - r) ≠
        Finsupp.single 0 a + Finsupp.single 1 b := fun h ↦ hne (by simpa using congrArg (· 0) h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneq), zero_mul]
  · intro ha_mem; exact absurd (Finset.mem_range.mpr (by omega)) ha_mem

/-- Coefficient extraction for $\mathcal{A}_{k-6}(q) - \mathcal{B}_{k-6}(q)$ in terms of
$\mu_{i,k}$ and $A_{i, k-2-i}(q)$ for $k \ge 6$. -/
theorem calA_sub_calB_eq_sum_mu {k : ℕ} (hk : 6 ≤ k) (q : ℂ) :
    calA q (k - 6) - calB q (k - 6) =
      ∑ i ∈ Finset.Icc 2 (k - 3), (mu i k : ℂ) * gCoeffTwo q i (k - 2 - i) := by
  let x : MvPowerSeries (Fin 2) ℂ := MvPowerSeries.X 0
  let y : MvPowerSeries (Fin 2) ℂ := MvPowerSeries.X 1
  have hpoly := mu_generating_poly hk x y
  have heval := congrArg (evalHomog q (k - 2)) hpoly
  have hL : evalHomog q (k - 2) (∑ i ∈ Finset.Icc 2 (k - 3),
      (mu i k : MvPowerSeries (Fin 2) ℂ) * x ^ i * y ^ (k - 2 - i)) =
      ∑ i ∈ Finset.Icc 2 (k - 3), (mu i k : ℂ) * gCoeffTwo q i (k - 2 - i) := by
    rw [evalHomog_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
    rw [show (mu i k : MvPowerSeries (Fin 2) ℂ) * x ^ i * y ^ (k - 2 - i) =
      MvPowerSeries.C (mu i k : ℂ) * (x ^ i * y ^ (k - 2 - i)) from by
        rw [← map_intCast (MvPowerSeries.C : ℂ →+* MvPowerSeries (Fin 2) ℂ), mul_assoc],
      evalHomog_C_mul, evalHomog_X_pow_mul q (by omega)]
  let n : ℕ := k - 6
  have hpow2 : (2 * x + y) ^ n = ∑ r ∈ Finset.range (n + 1),
      (2 * x) ^ r * y ^ (n - r) * (Nat.choose n r : MvPowerSeries (Fin 2) ℂ) := add_pow (2 * x) y n
  have hpow1 : (x + y) ^ n = ∑ r ∈ Finset.range (n + 1),
      x ^ r * y ^ (n - r) * (Nat.choose n r : MvPowerSeries (Fin 2) ℂ) := add_pow x y n
  have hRA : evalHomog q (k - 2) (x * y * (y * (x + y) * (2 * x + y) ^ n)) = calA q n := by
    rw [hpow2, Finset.mul_sum, Finset.mul_sum, evalHomog_sum, calA_eq_sum_gCoeffTwo]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    have hterm : x * y * (y * (x + y) *
        ((2 * x) ^ r * y ^ (n - r) * (Nat.choose n r : MvPowerSeries (Fin 2) ℂ))) =
        MvPowerSeries.C ((2 : ℂ) ^ r * (Nat.choose n r : ℂ)) *
          (x ^ (r + 2) * y ^ (n - r + 2) + x ^ (r + 1) * y ^ (n - r + 3)) := by
      have h2x : (2 * x) ^ r = MvPowerSeries.C ((2 : ℂ) ^ r) * x ^ r := by
        rw [mul_pow, ← map_ofNat (MvPowerSeries.C : ℂ →+* MvPowerSeries (Fin 2) ℂ),
          ← map_pow (MvPowerSeries.C : ℂ →+* MvPowerSeries (Fin 2) ℂ)]
      have hch : (Nat.choose n r : MvPowerSeries (Fin 2) ℂ) =
          MvPowerSeries.C (Nat.choose n r : ℂ) := by
        rw [← map_natCast (MvPowerSeries.C : ℂ →+* MvPowerSeries (Fin 2) ℂ)]
      rw [h2x, hch, map_mul, pow_add, pow_add, pow_add, pow_add]; ring
    rw [hterm, evalHomog_C_mul, evalHomog_add, evalHomog_X_pow_mul q (by omega),
      evalHomog_X_pow_mul q (by omega)]
  have hRB : evalHomog q (k - 2) (x * y * ((x - y) ^ 2 * (x + y) ^ n)) = calB q n := by
    rw [hpow1, Finset.mul_sum, Finset.mul_sum, evalHomog_sum, calB_eq_sum_gCoeffTwo]
    refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    have hterm : x * y * ((x - y) ^ 2 * (x ^ r * y ^ (n - r) *
        (Nat.choose n r : MvPowerSeries (Fin 2) ℂ))) = MvPowerSeries.C (Nat.choose n r : ℂ) *
          (x ^ (r + 3) * y ^ (n - r + 1) -
            MvPowerSeries.C (2 : ℂ) * (x ^ (r + 2) * y ^ (n - r + 2)) +
            x ^ (r + 1) * y ^ (n - r + 3)) := by
      have hch : (Nat.choose n r : MvPowerSeries (Fin 2) ℂ) =
          MvPowerSeries.C (Nat.choose n r : ℂ) := by
        rw [← map_natCast (MvPowerSeries.C : ℂ →+* MvPowerSeries (Fin 2) ℂ)]
      have htwo : MvPowerSeries.C (2 : ℂ) = (2 : MvPowerSeries (Fin 2) ℂ) := by
        rw [← map_ofNat (MvPowerSeries.C : ℂ →+* MvPowerSeries (Fin 2) ℂ)]
      rw [hch, htwo, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]; ring
    rw [hterm, evalHomog_C_mul, evalHomog_add, evalHomog_sub, evalHomog_C_mul,
      evalHomog_X_pow_mul q (by omega), evalHomog_X_pow_mul q (by omega),
      evalHomog_X_pow_mul q (by omega)]
  have hR : evalHomog q (k - 2)
      (x * y * (y * (x + y) * (2 * x + y) ^ n - (x - y) ^ 2 * (x + y) ^ n)) =
      calA q n - calB q n := by
    rw [mul_sub, evalHomog_sub, hRA, hRB]
  exact (hR.symm.trans heval.symm).trans hL

/-! ### Right-Hand Side Power-Sum Identity and Diagonal Evaluation -/

private lemma sum_range_pow_one_rat (m : ℕ) :
    (2 : ℚ) * ∑ v ∈ Finset.range m, (v : ℚ) = (m : ℚ) * ((m : ℚ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_pow_two_rat (m : ℕ) :
    (6 : ℚ) * ∑ v ∈ Finset.range m, (v : ℚ) ^ 2 = ((m : ℚ) - 1) * (m : ℚ) * (2 * (m : ℚ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_pow_three_rat (m : ℕ) :
    (4 : ℚ) * ∑ v ∈ Finset.range m, (v : ℚ) ^ 3 = (m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_pow_four_rat (m : ℕ) :
    (30 : ℚ) * ∑ v ∈ Finset.range m, (v : ℚ) ^ 4 =
      ((m : ℚ) - 1) * (m : ℚ) * (2 * (m : ℚ) - 1) * (3 * (m : ℚ) ^ 2 - 3 * (m : ℚ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Elementary quartic power-sum identity:
$\sum_{v=1}^{m-1} v (m - v) (2v - m)^2 = \frac{m (m^2 - 1)(m^2 - 4)}{30}$. -/
theorem power_sum_weighted_identity (m : ℕ) :
    (∑ v ∈ Finset.Ico 1 m, (v : ℚ) * ((m : ℚ) - (v : ℚ)) * (2 * (v : ℚ) - (m : ℚ)) ^ 2) =
      (m : ℚ) * ((m : ℚ) ^ 2 - 1) * ((m : ℚ) ^ 2 - 4) / 30 := by
  have hIco : ∑ v ∈ Finset.Ico 1 m, (v : ℚ) * ((m : ℚ) - (v : ℚ)) * (2 * (v : ℚ) - (m : ℚ)) ^ 2 =
      ∑ v ∈ Finset.range m, (v : ℚ) * ((m : ℚ) - (v : ℚ)) * (2 * (v : ℚ) - (m : ℚ)) ^ 2 := by
    cases m with
    | zero => simp
    | succ m =>
      have h0 : (0 : ℕ) ∉ Finset.Ico 1 (m + 1) := by simp
      have hins : insert 0 (Finset.Ico 1 (m + 1)) = Finset.range (m + 1) := by
        ext v; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
      rw [← hins, Finset.sum_insert h0]; simp
  rw [hIco]
  have hexp : ∑ v ∈ Finset.range m,
      (30 : ℚ) * ((v : ℚ) * ((m : ℚ) - (v : ℚ)) * (2 * (v : ℚ) - (m : ℚ)) ^ 2) =
      (-4 : ℚ) * ((30 : ℚ) * ∑ v ∈ Finset.range m, (v : ℚ) ^ 4) +
        60 * (m : ℚ) * ((4 : ℚ) * ∑ v ∈ Finset.range m, (v : ℚ) ^ 3) -
        25 * (m : ℚ) ^ 2 * ((6 : ℚ) * ∑ v ∈ Finset.range m, (v : ℚ) ^ 2) +
        15 * (m : ℚ) ^ 3 * ((2 : ℚ) * ∑ v ∈ Finset.range m, (v : ℚ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  have h30 : (30 : ℚ) * ∑ v ∈ Finset.range m,
      (v : ℚ) * ((m : ℚ) - (v : ℚ)) * (2 * (v : ℚ) - (m : ℚ)) ^ 2 =
      (m : ℚ) * ((m : ℚ) ^ 2 - 1) * ((m : ℚ) ^ 2 - 4) := by
    rw [Finset.mul_sum, hexp, sum_range_pow_four_rat, sum_range_pow_three_rat,
      sum_range_pow_two_rat, sum_range_pow_one_rat]; ring
  linarith

private noncomputable def diagCoeffTerm (q : ℂ) (a b : ℕ) (x : ℕ+ × ℕ+ × ℕ+) : ℂ :=
  (((x.2.1 : ℂ) ^ a / (a.factorial : ℂ)) * ((x.2.2 : ℂ) ^ b / (b.factorial : ℂ))) *
    q ^ ((x.1 : ℕ) * ((x.2.1 : ℕ) + (x.2.2 : ℕ)))

private lemma summable_diagCoeffTerm (a b : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (diagCoeffTerm q a b) := by
  have hnorm_q : ‖(‖q‖ : ℝ)‖ < 1 := by
    simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq
  have ha : Summable (fun uv : ℕ+ × ℕ+ ↦
      ‖((uv.2 : ℂ) ^ a / (a.factorial : ℂ)) * q ^ ((uv.1 : ℕ) * (uv.2 : ℕ))‖) := by
    refine ((summable_prod_mul_pow a hnorm_q).mul_left ((a.factorial : ℝ)⁻¹)).congr fun uv ↦ ?_
    rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
      div_eq_mul_inv]; ring
  have hb : Summable (fun uv : ℕ+ × ℕ+ ↦
      ‖((uv.2 : ℂ) ^ b / (b.factorial : ℂ)) * q ^ ((uv.1 : ℕ) * (uv.2 : ℕ))‖) := by
    refine ((summable_prod_mul_pow b hnorm_q).mul_left ((b.factorial : ℝ)⁻¹)).congr fun uv ↦ ?_
    rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
      div_eq_mul_inv]; ring
  have hprod := summable_mul_of_summable_norm ha hb
  let emb : ℕ+ × ℕ+ × ℕ+ → (ℕ+ × ℕ+) × (ℕ+ × ℕ+) := fun x ↦ ((x.1, x.2.1), (x.1, x.2.2))
  have hemb : Function.Injective emb := by
    rintro ⟨u₁, v₁, w₁⟩ ⟨u₂, v₂, w₂⟩ h; dsimp [emb] at h
    exact Prod.ext (congrArg (fun p : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦ p.1.1) h)
      (Prod.ext (congrArg (fun p : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦ p.1.2) h)
        (congrArg (fun p : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦ p.2.2) h))
  refine (hprod.comp_injective hemb).congr fun x ↦ ?_
  dsimp [emb, diagCoeffTerm]; rw [Nat.mul_add, pow_add]; ring

private lemma tsum_diagCoeffTerm_eq (a b : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' x : ℕ+ × ℕ+ × ℕ+, diagCoeffTerm q a b x) =
      MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b) (gStuffleDiagSeries q) := by
  have hs := summable_diagCoeffTerm a b hq
  rw [hs.tsum_prod' hs.prod_factor, coeff_gStuffleDiagSeries]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
  refine tsum_congr fun u ↦ ?_; have hsu := hs.prod_factor u; exact hsu.tsum_prod' hsu.prod_factor

private lemma diagCoeffTerm_diffOpL_step (q : ℂ) (r s : ℕ) (x : ℕ+ × ℕ+ × ℕ+) :
    ((r : ℂ) + 1) * ((r : ℂ) + 2) * ((r : ℂ) + 3) * ((s : ℂ) + 1) *
        diagCoeffTerm q (r + 3) (s + 1) x
      - 2 * (((r : ℂ) + 1) * ((r : ℂ) + 2) * ((s : ℂ) + 1) * ((s : ℂ) + 2)) *
        diagCoeffTerm q (r + 2) (s + 2) x
      + ((r : ℂ) + 1) * ((s : ℂ) + 1) * ((s : ℂ) + 2) * ((s : ℂ) + 3) *
        diagCoeffTerm q (r + 1) (s + 3) x =
      (x.2.1 : ℂ) * (x.2.2 : ℂ) * ((x.2.1 : ℂ) - (x.2.2 : ℂ)) ^ 2 * diagCoeffTerm q r s x := by
  have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hs0 : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hr1 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hr2 : ((r : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 1)
  have hr3 : ((r : ℂ) + 3) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 2)
  have hs1 : ((s : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
  have hs2 : ((s : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (s + 1)
  have hs3 : ((s : ℂ) + 3) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (s + 2)
  dsimp [diagCoeffTerm]
  rw [fac1C r, fac2C r, fac3C r, fac1C s, fac2C s, fac3C s,
    pow_add (x.2.1 : ℂ) r 3, pow_add (x.2.1 : ℂ) r 2, pow_add (x.2.1 : ℂ) r 1,
    pow_add (x.2.2 : ℂ) s 1, pow_add (x.2.2 : ℂ) s 2, pow_add (x.2.2 : ℂ) s 3]
  field_simp; ring

private lemma calD_summand_eq {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    Summable (fun x : ℕ+ × ℕ+ × ℕ+ ↦
      (x.2.1 : ℂ) * (x.2.2 : ℂ) * ((x.2.1 : ℂ) - (x.2.2 : ℂ)) ^ 2 *
        ((x.2.1 : ℂ) + (x.2.2 : ℂ)) ^ n * q ^ ((x.1 : ℕ) * ((x.2.1 : ℕ) + (x.2.2 : ℕ)))) ∧
      calD q n = ∑' u : ℕ+, ∑' v : ℕ+ × ℕ+,
        (v.1 : ℂ) * (v.2 : ℂ) * ((v.1 : ℂ) - (v.2 : ℂ)) ^ 2 *
          ((v.1 : ℂ) + (v.2 : ℂ)) ^ n * q ^ ((u : ℕ) * ((v.1 : ℕ) + (v.2 : ℕ))) := by
  let term : ℕ → ℕ+ × ℕ+ × ℕ+ → ℂ := fun r x ↦
    ((r : ℂ) + 1) * ((r : ℂ) + 2) * ((r : ℂ) + 3) * (((n - r : ℕ) : ℂ) + 1) *
        diagCoeffTerm q (r + 3) (n - r + 1) x
      - 2 * (((r : ℂ) + 1) * ((r : ℂ) + 2) * (((n - r : ℕ) : ℂ) + 1) *
          (((n - r : ℕ) : ℂ) + 2)) * diagCoeffTerm q (r + 2) (n - r + 2) x
      + ((r : ℂ) + 1) * (((n - r : ℕ) : ℂ) + 1) * (((n - r : ℕ) : ℂ) + 2) *
          (((n - r : ℕ) : ℂ) + 3) * diagCoeffTerm q (r + 1) (n - r + 3) x
  have hsum_r : ∀ r ∈ Finset.range (n + 1), Summable (term r) := fun r _ ↦
    (((summable_diagCoeffTerm (r + 3) (n - r + 1) hq).mul_left _).sub
      ((summable_diagCoeffTerm (r + 2) (n - r + 2) hq).mul_left _)).add
      ((summable_diagCoeffTerm (r + 1) (n - r + 3) hq).mul_left _)
  let F : ℕ+ × ℕ+ × ℕ+ → ℂ := fun x ↦ ((n.factorial : ℕ) : ℂ) * ∑ r ∈ Finset.range (n + 1), term r x
  have hF_sum : Summable F := Summable.mul_left _ (summable_sum hsum_r)
  have hF_eval : ∀ x : ℕ+ × ℕ+ × ℕ+,
      F x = (x.2.1 : ℂ) * (x.2.2 : ℂ) * ((x.2.1 : ℂ) - (x.2.2 : ℂ)) ^ 2 *
        ((x.2.1 : ℂ) + (x.2.2 : ℂ)) ^ n * q ^ ((x.1 : ℕ) * ((x.2.1 : ℕ) + (x.2.2 : ℕ))) := by
    intro ⟨u, v₁, v₂⟩
    have hstep : ∀ r ∈ Finset.range (n + 1), ((n.factorial : ℕ) : ℂ) * term r (u, v₁, v₂) =
        ((v₁ : ℂ) * (v₂ : ℂ) * ((v₁ : ℂ) - (v₂ : ℂ)) ^ 2 *
          q ^ ((u : ℕ) * ((v₁ : ℕ) + (v₂ : ℕ)))) *
          ((v₁ : ℂ) ^ r * (v₂ : ℂ) ^ (n - r) * (Nat.choose n r : ℂ)) := by
      intro r hr
      have hchooseC := choose_factorial_C (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
      have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hs0 : ((n - r).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
      dsimp [term]
      rw [diagCoeffTerm_diffOpL_step q r (n - r) (u, v₁, v₂), ← hchooseC]
      dsimp [diagCoeffTerm]; field_simp
    dsimp [F]
    rw [Finset.mul_sum, Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← add_pow (v₁ : ℂ) (v₂ : ℂ) n]
    ring
  refine ⟨hF_sum.congr hF_eval, ?_⟩
  have hcoeff : ∀ r : ℕ, MvPowerSeries.coeff (Finsupp.single 0 r + Finsupp.single 1 (n - r))
      (diffOpL (gStuffleDiagSeries q)) = ∑' x : ℕ+ × ℕ+ × ℕ+, term r x := by
    intro r
    rw [coeff_diffOpL_pair, ← tsum_diagCoeffTerm_eq (r + 3) (n - r + 1) hq,
      ← tsum_diagCoeffTerm_eq (r + 2) (n - r + 2) hq,
      ← tsum_diagCoeffTerm_eq (r + 1) (n - r + 3) hq]
    have h1 := (summable_diagCoeffTerm (r + 3) (n - r + 1) hq).mul_left
      (((r : ℂ) + 1) * ((r : ℂ) + 2) * ((r : ℂ) + 3) * (((n - r : ℕ) : ℂ) + 1))
    have h2 := (summable_diagCoeffTerm (r + 2) (n - r + 2) hq).mul_left
      (2 * (((r : ℂ) + 1) * ((r : ℂ) + 2) * (((n - r : ℕ) : ℂ) + 1) *
        (((n - r : ℕ) : ℂ) + 2)))
    have h3 := (summable_diagCoeffTerm (r + 1) (n - r + 3) hq).mul_left
      (((r : ℂ) + 1) * (((n - r : ℕ) : ℂ) + 1) * (((n - r : ℕ) : ℂ) + 2) *
        (((n - r : ℕ) : ℂ) + 3))
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← h1.tsum_sub h2,
      ← (h1.sub h2).tsum_add h3]
  have hcalD_F : calD q n = ∑' x : ℕ+ × ℕ+ × ℕ+, F x := by
    rw [calD_apply, diagCoeffSum_apply]; simp_rw [hcoeff]
    rw [← Summable.tsum_finsetSum hsum_r, ← tsum_mul_left]
  rw [hcalD_F, hF_sum.tsum_prod' hF_sum.prod_factor]
  exact tsum_congr fun u ↦ tsum_congr fun v ↦ hF_eval (u, v)

private lemma pnat_sigma_heq {a b : ℕ+} (h : a = b) (v : ℕ)
    (ha : v ∈ Finset.Ico 1 (a : ℕ)) (hb : v ∈ Finset.Ico 1 (b : ℕ)) :
    HEq (⟨v, ha⟩ : ↥(Finset.Ico 1 (a : ℕ))) (⟨v, hb⟩ : ↥(Finset.Ico 1 (b : ℕ))) := by
  subst h; rfl

private def pnatPairSigmaEquiv : ℕ+ × ℕ+ ≃ Σ m : ℕ+, ↥(Finset.Ico 1 (m : ℕ)) where
  toFun v := ⟨v.1 + v.2, ⟨(v.1 : ℕ), Finset.mem_Ico.mpr ⟨v.1.pos, by
    change (v.1 : ℕ) < (v.1 : ℕ) + (v.2 : ℕ); exact lt_add_of_pos_right _ v.2.pos⟩⟩⟩
  invFun p := (⟨p.2.1, (Finset.mem_Ico.mp p.2.2).1⟩,
    ⟨(p.1 : ℕ) - p.2.1, Nat.sub_pos_of_lt (Finset.mem_Ico.mp p.2.2).2⟩)
  left_inv v := Prod.ext (PNat.eq rfl) (PNat.eq (by simp))
  right_inv p := by
    rcases p with ⟨m, ⟨v, hv⟩⟩
    have hm : (⟨v, (Finset.mem_Ico.mp hv).1⟩ +
        ⟨(m : ℕ) - v, Nat.sub_pos_of_lt (Finset.mem_Ico.mp hv).2⟩ : ℕ+) = m :=
      PNat.eq (add_tsub_cancel_of_le (Finset.mem_Ico.mp hv).2.le)
    exact Sigma.ext hm (pnat_sigma_heq hm v _ hv)

/-- Right-hand side coefficient extraction:
$\frac{1}{2} \mathcal{D}_{k-6}(q) = \frac{1}{60} (4 A_{k-5}(q) - 5 A_{k-3}(q) + A_{k-1}(q))$. -/
theorem half_calD_eq_gCoeffOne {k : ℕ} (hk : 6 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    (1 / 2 : ℂ) * calD q (k - 6) =
      (1 / 60 : ℂ) * (4 * gCoeffOne q (k - 5) - 5 * gCoeffOne q (k - 3) + gCoeffOne q (k - 1)) := by
  let n : ℕ := k - 6
  have hn1 : n + 1 = k - 5 := by omega
  have hn3 : n + 3 = k - 3 := by omega
  have hn5 : n + 5 = k - 1 := by omega
  obtain ⟨hD_sum, hD_eq⟩ := calD_summand_eq hq n
  rw [← hn1, ← hn3, ← hn5, hD_eq]
  have hinner : ∀ u : ℕ+,
      (∑' v : ℕ+ × ℕ+, (v.1 : ℂ) * (v.2 : ℂ) * ((v.1 : ℂ) - (v.2 : ℂ)) ^ 2 *
          ((v.1 : ℂ) + (v.2 : ℂ)) ^ n * q ^ ((u : ℕ) * ((v.1 : ℕ) + (v.2 : ℕ)))) =
        ∑' m : ℕ+, ((m : ℂ) * ((m : ℂ) ^ 2 - 1) * ((m : ℂ) ^ 2 - 4) / 30) * (m : ℂ) ^ n *
          q ^ ((u : ℕ) * (m : ℕ)) := by
    intro u
    have hsig := pnatPairSigmaEquiv.symm.summable_iff.mpr (hD_sum.prod_factor u)
    have htsig := hsig.tsum_sigma
    dsimp only [Function.comp_def] at htsig
    rw [← pnatPairSigmaEquiv.symm.tsum_eq, htsig]
    refine tsum_congr fun m ↦ ?_
    have hpair : ∀ b : ↥(Finset.Ico 1 (m : ℕ)),
        ((pnatPairSigmaEquiv.symm ⟨m, b⟩).1 : ℕ) = (b : ℕ) ∧
          ((pnatPairSigmaEquiv.symm ⟨m, b⟩).2 : ℕ) = (m : ℕ) - (b : ℕ) :=
      fun _ ↦ ⟨rfl, rfl⟩
    rw [tsum_fintype, Finset.univ_eq_attach]
    simp_rw [fun b ↦ (hpair b).1, fun b ↦ (hpair b).2]
    rw [Finset.sum_attach (Finset.Ico 1 (m : ℕ)) (fun v ↦
      (v : ℂ) * (((m : ℕ) - v : ℕ) : ℂ) * ((v : ℂ) - (((m : ℕ) - v : ℕ) : ℂ)) ^ 2 *
        ((v : ℂ) + (((m : ℕ) - v : ℕ) : ℂ)) ^ n * q ^ ((u : ℕ) * (v + ((m : ℕ) - v))))]
    have hterm_m : ∀ v ∈ Finset.Ico 1 (m : ℕ),
        (v : ℂ) * (((m : ℕ) - v : ℕ) : ℂ) * ((v : ℂ) - (((m : ℕ) - v : ℕ) : ℂ)) ^ 2 *
            ((v : ℂ) + (((m : ℕ) - v : ℕ) : ℂ)) ^ n * q ^ ((u : ℕ) * (v + ((m : ℕ) - v))) =
          ((v : ℂ) * ((m : ℂ) - (v : ℂ)) * (2 * (v : ℂ) - (m : ℂ)) ^ 2) *
            ((m : ℂ) ^ n * q ^ ((u : ℕ) * (m : ℕ))) := by
      intro v hv; have hle : v ≤ (m : ℕ) := (Finset.mem_Ico.mp hv).2.le
      rw [add_tsub_cancel_of_le hle, Nat.cast_sub hle]; ring
    have hpowQ := congrArg (Rat.cast : ℚ → ℂ) (power_sum_weighted_identity (m : ℕ))
    push_cast at hpowQ
    exact (Finset.sum_congr rfl hterm_m).trans (by rw [← Finset.sum_mul, hpowQ]; ring)
  simp_rw [hinner]
  have h1 : ∀ r : ℕ, gCoeffOne q r = ∑' u : ℕ+, ∑' m : ℕ+,
      (m : ℂ) ^ r * q ^ ((u : ℕ) * (m : ℕ)) := by
    intro r
    rw [gCoeffOne_def, singleGSeries_eq_tsum_pnat (r + 1) (Nat.succ_pos r) hq, ← tsum_mul_left]
    refine tsum_congr fun u ↦ ?_; rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    simp only [Nat.add_sub_cancel]; field_simp
  rw [h1 (n + 1), h1 (n + 3), h1 (n + 5)]
  have hs1 := summable_prod_mul_pow (n + 1) hq
  have hs3 := summable_prod_mul_pow (n + 3) hq
  have hs5 := summable_prod_mul_pow (n + 5) hq
  have hs_main : Summable (fun uv : ℕ+ × ℕ+ ↦
      ((uv.2 : ℂ) * ((uv.2 : ℂ) ^ 2 - 1) * ((uv.2 : ℂ) ^ 2 - 4)) * (uv.2 : ℂ) ^ n *
        q ^ ((uv.1 : ℕ) * (uv.2 : ℕ))) := by
    refine ((hs5.sub (hs3.mul_left 5)).add (hs1.mul_left 4)).congr fun uv ↦ ?_
    rw [pow_add, pow_add, pow_add]; ring
  have hprod_eq : (∑' u : ℕ+, ∑' m : ℕ+,
      ((m : ℂ) * ((m : ℂ) ^ 2 - 1) * ((m : ℂ) ^ 2 - 4) / 30) * (m : ℂ) ^ n *
        q ^ ((u : ℕ) * (m : ℕ))) =
      (1 / 30 : ℂ) * ∑' uv : ℕ+ × ℕ+,
        ((uv.2 : ℂ) * ((uv.2 : ℂ) ^ 2 - 1) * ((uv.2 : ℂ) ^ 2 - 4)) * (uv.2 : ℂ) ^ n *
          q ^ ((uv.1 : ℕ) * (uv.2 : ℕ)) := by
    symm; rw [hs_main.tsum_prod' hs_main.prod_factor, ← tsum_mul_left]
    refine tsum_congr fun u ↦ ?_; rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
  have h4 := hs1.mul_left (4 : ℂ)
  have h5 := hs3.mul_left (5 : ℂ)
  have hsum_split : (∑' uv : ℕ+ × ℕ+,
      ((uv.2 : ℂ) * ((uv.2 : ℂ) ^ 2 - 1) * ((uv.2 : ℂ) ^ 2 - 4)) * (uv.2 : ℂ) ^ n *
        q ^ ((uv.1 : ℕ) * (uv.2 : ℕ))) =
      4 * (∑' uv : ℕ+ × ℕ+, (uv.2 : ℂ) ^ (n + 1) * q ^ ((uv.1 : ℕ) * (uv.2 : ℕ))) -
        5 * (∑' uv : ℕ+ × ℕ+, (uv.2 : ℂ) ^ (n + 3) * q ^ ((uv.1 : ℕ) * (uv.2 : ℕ))) +
        (∑' uv : ℕ+ × ℕ+, (uv.2 : ℂ) ^ (n + 5) * q ^ ((uv.1 : ℕ) * (uv.2 : ℕ))) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← h4.tsum_sub h5, ← (h4.sub h5).tsum_add hs5]
    refine tsum_congr fun uv ↦ ?_; rw [pow_add, pow_add, pow_add]; ring
  rw [hprod_eq, hsum_split, hs1.tsum_prod' hs1.prod_factor, hs3.tsum_prod' hs3.prod_factor,
    hs5.tsum_prod' hs5.prod_factor]
  ring

/-! ### Main Theorem B: Weighted Sum Formula for Divisor Generating Series -/

/-- **Main Theorem B**: For every integer $k \ge 6$ and $\|q\| < 1$,
$$g_k(q) - \frac{5}{(k-1)(k-2)} g_{k-2}(q) + \frac{4}{(k-1)(k-2)(k-3)(k-4)} g_{k-4}(q)
  = \sum_{\substack{a+b=k \\ a \ge 3,\, b \ge 2}} \alpha_{a,b}\, g_{a,b}(q).$$ -/
theorem main_divisorSum (k : ℕ) (hk : 6 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    singleGSeries k q
      - (5 : ℂ) / (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ)) * singleGSeries (k - 2) q
      + (4 : ℂ) / (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) *
          ((k - 3 : ℕ) : ℂ) * ((k - 4 : ℕ) : ℂ)) * singleGSeries (k - 4) q =
      ∑ a ∈ Finset.Icc 3 (k - 2),
        (alpha a (k - a) : ℂ) * doubleGSeries a (k - a) q := by
  have heq := (calA_sub_calB_eq_sum_mu hk q).symm.trans
    ((calA_sub_calB_eq hq (k - 6)).trans (half_calD_eq_gCoeffOne hk hq))
  have hscale := congrArg (fun z : ℂ ↦ (60 : ℂ) / ((k - 1).factorial : ℂ) * z) heq
  have hk1_ne : ((k - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk2_ne : ((k - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk3_ne : ((k - 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk4_ne : ((k - 4 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac1_ne : ((k - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  have hfac3_ne : ((k - 3).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 3))
  have hfac5_ne : ((k - 5).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 5))
  have hfac13 : ((k - 1).factorial : ℂ) =
      ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) * ((k - 3).factorial : ℂ) := by
    have hnat : (k - 1).factorial = (k - 1) * (k - 2) * (k - 3).factorial := by
      have hk1 : k - 1 = (k - 3) + 2 := by omega
      conv_lhs => rw [hk1, Nat.factorial_succ, Nat.factorial_succ]
      rw [show k - 3 + 2 = k - 1 by omega, show k - 3 + 1 = k - 2 by omega]; ring
    exact_mod_cast hnat
  have hfac15 : ((k - 1).factorial : ℂ) = ((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) *
      ((k - 3 : ℕ) : ℂ) * ((k - 4 : ℕ) : ℂ) * ((k - 5).factorial : ℂ) := by
    have hnat : (k - 3).factorial = (k - 3) * (k - 4) * (k - 5).factorial := by
      have hk3 : k - 3 = (k - 5) + 2 := by omega
      conv_lhs => rw [hk3, Nat.factorial_succ, Nat.factorial_succ]
      rw [show k - 5 + 2 = k - 3 by omega, show k - 5 + 1 = k - 4 by omega]; ring
    rw [hfac13]; exact_mod_cast (by rw [hnat]; ring :
      (k - 1) * (k - 2) * (k - 3).factorial =
        (k - 1) * (k - 2) * (k - 3) * (k - 4) * (k - 5).factorial)
  have hT1 : ((k - 1).factorial : ℂ) / ((k - 1).factorial : ℂ) = 1 := div_self hfac1_ne
  have hT2 : 5 * ((k - 3).factorial : ℂ) / ((k - 1).factorial : ℂ) =
      (5 : ℂ) / (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ)) := by rw [hfac13]; field_simp
  have hT3 : 4 * ((k - 5).factorial : ℂ) / ((k - 1).factorial : ℂ) =
      (4 : ℂ) / (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) *
        ((k - 3 : ℕ) : ℂ) * ((k - 4 : ℕ) : ℂ)) := by rw [hfac15]; field_simp
  have hL : (60 : ℂ) / ((k - 1).factorial : ℂ) * ((1 / 60 : ℂ) *
      (4 * gCoeffOne q (k - 5) - 5 * gCoeffOne q (k - 3) + gCoeffOne q (k - 1))) =
      singleGSeries k q
        - (5 : ℂ) / (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ)) * singleGSeries (k - 2) q
        + (4 : ℂ) / (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) *
            ((k - 3 : ℕ) : ℂ) * ((k - 4 : ℕ) : ℂ)) * singleGSeries (k - 4) q := by
    rw [gCoeffOne_def, gCoeffOne_def, gCoeffOne_def, show k - 5 + 1 = k - 4 by omega,
      show k - 3 + 1 = k - 2 by omega, show k - 1 + 1 = k by omega]
    calc
      (60 : ℂ) / ((k - 1).factorial : ℂ) * ((1 / 60 : ℂ) *
          (4 * ((((k - 5).factorial : ℕ) : ℂ) * singleGSeries (k - 4) q) -
            5 * ((((k - 3).factorial : ℕ) : ℂ) * singleGSeries (k - 2) q) +
            (((k - 1).factorial : ℕ) : ℂ) * singleGSeries k q))
          = ((k - 1).factorial : ℂ) / ((k - 1).factorial : ℂ) * singleGSeries k q
            - 5 * ((k - 3).factorial : ℂ) / ((k - 1).factorial : ℂ) * singleGSeries (k - 2) q
            + 4 * ((k - 5).factorial : ℂ) / ((k - 1).factorial : ℂ) *
                singleGSeries (k - 4) q := by ring
      _ = singleGSeries k q
          - (5 : ℂ) / (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ)) * singleGSeries (k - 2) q
          + (4 : ℂ) / (((k - 1 : ℕ) : ℂ) * ((k - 2 : ℕ) : ℂ) *
              ((k - 3 : ℕ) : ℂ) * ((k - 4 : ℕ) : ℂ)) * singleGSeries (k - 4) q := by
          rw [hT1, one_mul, hT2, hT3]
  have hR : (60 : ℂ) / ((k - 1).factorial : ℂ) *
      ∑ i ∈ Finset.Icc 2 (k - 3), (mu i k : ℂ) * gCoeffTwo q i (k - 2 - i) =
      ∑ a ∈ Finset.Icc 3 (k - 2), (alpha a (k - a) : ℂ) * doubleGSeries a (k - a) q := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ _ i₂ _ h; omega
    · intro a ha; simp only [Finset.mem_Icc] at ha
      exact ⟨a - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; simp only [Finset.mem_Icc] at hi
      have halpha := congrArg (Rat.cast : ℚ → ℂ)
        (alpha_eq_factorial_mul_mu (by omega : 3 ≤ i + 1) (by omega : 2 ≤ k - (i + 1)))
      push_cast at halpha
      rw [show k - (i + 1) - 1 = k - 2 - i by omega,
        show i + 1 + (k - (i + 1)) - 1 = k - 1 by omega,
        show i + 1 + (k - (i + 1)) = k by omega] at halpha
      rw [halpha, gCoeffTwo_def, show k - 2 - i + 1 = k - (i + 1) by omega, Nat.cast_mul]; ring
  exact hL.symm.trans (hscale.symm.trans hR)

end Papers.arxiv_2607_21358
