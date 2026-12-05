module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Simplicial
   Regularizability of the Pseudo-Moment Cone and Carathéodory-Type Atomic Decomposition of
   Moment Matrices", arXiv:2605.06854, https://arxiv.org/abs/2605.06854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2605_06854.RankOneAtoms
public import Papers.arxiv_2605_06854.Varieties

/-!
# Simplicial Atom Bounds, Affine Rank-One Parameterization, and Hankel Tensor Bridge

This module formalizes the simplicial atom upper bound, $\Theta(n^d)$ asymptotics, theoretical
entries of Table 1, Zariski density of the homogenized rank-one tuple parameterization, the Hankel
symmetric-tensor inclusion $\iota : \mathcal{S}^{2d}(\mathbb{R}^{n+1}) \to
\mathcal{S}^2(\mathcal{S}^d(\mathbb{R}^{n+1}))$, its symmetric-square isomorphism onto the
multivariate Hankel matrix subspace, and generic full column rank of the Vandermonde moment matrix
of Kang and Yang (`arXiv:2605.06854v1`, Sections 4 and 6) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.06854».simplicialAtomBound`,
  `Papers.«arxiv-2605.06854».simplicialAtomBound_one`,
  `Papers.«arxiv-2605.06854».le_simplicialAtomBound_iff`,
  `Papers.«arxiv-2605.06854».le_choose_of_le_simplicialAtomBound`,
  `Papers.«arxiv-2605.06854».simplicialLeadingConst`,
  `Papers.«arxiv-2605.06854».tendsto_simplicialAtomBound_div_pow`,
  `Papers.«arxiv-2605.06854».isTheta_simplicialAtomBound`,
  `Papers.«arxiv-2605.06854».table1_theoretical_bounds`: simplicial atom bound
  `\eqref{eq:sim:minface-s}`, $\Theta(n^d)$ asymptotics for $d \ge 2$, and exact theoretical floor
  values in `\label{tab:exp:sbound}`.
- `Papers.«arxiv-2605.06854».paramToRankOneTuple`,
  `Papers.«arxiv-2605.06854».isPolynomialMap_paramToRankOneTuple`,
  `Papers.«arxiv-2605.06854».range_paramToRankOneTuple_subset`,
  `Papers.«arxiv-2605.06854».zariskiClosure_range_paramToRankOneTuple`,
  `Papers.«arxiv-2605.06854».HoldsGenericallyOn.comp_paramToRankOneTuple`: polynomial rank-one
  tuple map and Zariski density in $(\mathcal{X}_{\mathrm{sep}}^\vee)^s$.
- `Papers.«arxiv-2605.06854».hankelTensorInclusion`,
  `Papers.«arxiv-2605.06854».injective_hankelTensorInclusion`,
  `Papers.«arxiv-2605.06854».finrank_range_hankelTensorInclusion`,
  `Papers.«arxiv-2605.06854».hankelTensorInclusion_pureSymmTensor`,
  `Papers.«arxiv-2605.06854».map_symmSquareIso_range_hankelTensorInclusion`: Hankel tensor
  inclusion `\eqref{eq:sim:minface-proof-iota}` and symmetric-square identification with
  `hankelSubspace (n + 1) d`.
- `Papers.«arxiv-2605.06854».holdsGenericallyOn_weights_ne_zero`,
  `Papers.«arxiv-2605.06854».vandermondeMomentMatrix`,
  `Papers.«arxiv-2605.06854».holdsGenericallyOn_injective_vandermondeMomentMatrix`: generic weight
  nonvanishing `\eqref{eq:sim:minface-proof-nonzero}` and generic full column rank
  `\eqref{eq:sim:minface-proof-VdZ}`.

## Source correspondence

- `sections/simplex.tex` (`\label{sec:sim}`,
  `\label{thm:sim:minface-condition}`, `\eqref{eq:sim:minface-s}`,
  `\eqref{eq:sim:minface-proof-iota}`, `\eqref{eq:sim:minface-proof-s}`,
  `\eqref{eq:sim:minface-proof-psi}`, `\eqref{eq:sim:minface-proof-VdWC}`,
  `\eqref{eq:sim:minface-proof-nonzero}`, `\eqref{eq:sim:minface-proof-VdZ}`).
- `tables/s-bound.tex` (`\label{tab:exp:sbound}`).

-/

@[expose] public section

namespace Papers.arxiv_2605_06854

open Asymptotics Filter MvPolynomial Set
open scoped Matrix Topology

/-! ### Simplicial atom upper bound, $\Theta(n^d)$ asymptotics, and Table 1 -/

section SimplicialAtomBound

private lemma two_mul_choose_succ_two (k : ℕ) :
    2 * Nat.choose (k + 1) 2 = k * (k + 1) := by
  induction k with
  | zero => decide
  | succ m ih => rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, mul_add, ih]; ring

private lemma choose_pos_add (n k : ℕ) : 0 < Nat.choose (n + k) k :=
  Nat.choose_pos (Nat.le_add_left k n)

private lemma choose_pos_add_real (n k : ℕ) : (0 : ℝ) < (Nat.choose (n + k) k : ℝ) :=
  Nat.cast_pos.mpr (choose_pos_add n k)

private lemma choose_le_choose_two_mul (n d : ℕ) :
    Nat.choose (n + d) d ≤ Nat.choose (n + 2 * d) (2 * d) := by
  have h₁ : Nat.choose (n + d) d = Nat.choose (n + d) n := by
    simpa only [add_comm n d] using Nat.choose_symm_add (a := d) (b := n)
  have h₂ : Nat.choose (n + 2 * d) (2 * d) = Nat.choose (n + 2 * d) n := by
    simpa only [add_comm n (2 * d)] using Nat.choose_symm_add (a := 2 * d) (b := n)
  rw [h₁, h₂]; exact Nat.choose_le_choose n (by omega)

-- Source: \eqref{eq:sim:minface-s}
/-- Theoretical upper bound $\frac{1}{2}\bigl(\binom{n+d}{d} + 1\bigr) -
\binom{n+d}{d}^{-1}\binom{n+2d}{2d}$ on the number of planted atoms $s$. -/
noncomputable def simplicialAtomBound (n d : ℕ) : ℝ :=
  (2⁻¹ : ℝ) * ((Nat.choose (n + d) d : ℝ) + 1) -
    ((Nat.choose (n + d) d : ℝ))⁻¹ * (Nat.choose (n + 2 * d) (2 * d) : ℝ)

/-- Definitional formula for `simplicialAtomBound`. -/
theorem simplicialAtomBound_def (n d : ℕ) :
    simplicialAtomBound n d =
      (2⁻¹ : ℝ) * ((Nat.choose (n + d) d : ℝ) + 1) -
        ((Nat.choose (n + d) d : ℝ))⁻¹ * (Nat.choose (n + 2 * d) (2 * d) : ℝ) := rfl

@[simp, grind =] theorem simplicialAtomBound_zero_right (n : ℕ) : simplicialAtomBound n 0 = 0 := by
  rw [simplicialAtomBound_def]; norm_num

@[simp, grind =] theorem simplicialAtomBound_zero_left (d : ℕ) : simplicialAtomBound 0 d = 0 := by
  rw [simplicialAtomBound_def, zero_add, zero_add, Nat.choose_self, Nat.choose_self]; norm_num

/-- For $d = 1$, the simplicial atom bound `simplicialAtomBound n 1` vanishes identically. -/
@[simp, grind =] theorem simplicialAtomBound_one (n : ℕ) : simplicialAtomBound n 1 = 0 := by
  rw [simplicialAtomBound_def, mul_one, Nat.choose_one_right]
  have hnat : 2 * Nat.choose (n + 2) 2 = (n + 1) * (n + 2) := two_mul_choose_succ_two (n + 1)
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast at hcast
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hne ⊢
  field_simp [hne]; linarith

-- Source: \eqref{eq:sim:minface-proof-s}
/-- Natural-number equivalence for `(s: ℝ) ≤ simplicialAtomBound n d` matching the codimension
inequality $s \binom{n+d}{d} + \binom{n+2d}{2d} \le \binom{\binom{n+d}{d}+1}{2}$. -/
theorem le_simplicialAtomBound_iff (n d s : ℕ) :
    (s : ℝ) ≤ simplicialAtomBound n d ↔
      s * Nat.choose (n + d) d + Nat.choose (n + 2 * d) (2 * d) ≤
        Nat.choose (Nat.choose (n + d) d + 1) 2 := by
  let N := Nat.choose (n + d) d; let M := Nat.choose (n + 2 * d) (2 * d)
  have hN_ne : (N : ℝ) ≠ 0 := (choose_pos_add_real n d).ne'
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by have := choose_pos_add_real n d; positivity
  have hchoose : 2 * (Nat.choose (N + 1) 2 : ℝ) = (N : ℝ) * ((N : ℝ) + 1) := by
    have hcast := congrArg (Nat.cast (R := ℝ)) (two_mul_choose_succ_two N)
    push_cast at hcast; exact hcast
  have hrhs : (2 * (N : ℝ)) * simplicialAtomBound n d =
      2 * (Nat.choose (N + 1) 2 : ℝ) - 2 * (M : ℝ) := by
    rw [simplicialAtomBound_def, hchoose]
    change (2 * (N : ℝ)) * ((2⁻¹ : ℝ) * ((N : ℝ) + 1) - (N : ℝ)⁻¹ * (M : ℝ)) = _
    field_simp [hN_ne]
  rw [← mul_le_mul_iff_right₀ h2N_pos, hrhs, ← Nat.cast_le (α := ℝ)]
  push_cast; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any natural number $s$ satisfying `(s : ℝ) ≤ simplicialAtomBound n d` obeys the strict bound
$2s < \binom{n + d}{d}$. -/
theorem two_mul_lt_choose_of_le_simplicialAtomBound {n d s : ℕ}
    (h : (s : ℝ) ≤ simplicialAtomBound n d) :
    2 * s < Nat.choose (n + d) d := by
  have hnat := (le_simplicialAtomBound_iff n d s).mp h
  let N := Nat.choose (n + d) d; let M := Nat.choose (n + 2 * d) (2 * d)
  have hN_pos : 0 < N := choose_pos_add n d
  have hNM : N ≤ M := choose_le_choose_two_mul n d
  have hmul : 2 * (s * N + M) ≤ N * (N + 1) :=
    (Nat.mul_le_mul_left 2 hnat).trans_eq (two_mul_choose_succ_two N)
  nlinarith

/-- Any natural number $s$ satisfying `(s : ℝ) ≤ simplicialAtomBound n d` obeys
$s \le \binom{n + d}{d}$. -/
theorem le_choose_of_le_simplicialAtomBound {n d s : ℕ}
    (h : (s : ℝ) ≤ simplicialAtomBound n d) :
    s ≤ Nat.choose (n + d) d := by
  have := two_mul_lt_choose_of_le_simplicialAtomBound h; omega

/-- Leading asymptotic constant $\frac{1}{2 \, d!} - \frac{d!}{(2d)!}$ of
`simplicialAtomBound n d` for fixed $d \ge 2$. -/
noncomputable def simplicialLeadingConst (d : ℕ) : ℝ :=
  (2 * (d.factorial : ℝ))⁻¹ - (d.factorial : ℝ) / ((2 * d).factorial : ℝ)

/-- Definitional formula for `simplicialLeadingConst`. -/
theorem simplicialLeadingConst_def (d : ℕ) :
    simplicialLeadingConst d =
      (2 * (d.factorial : ℝ))⁻¹ - (d.factorial : ℝ) / ((2 * d).factorial : ℝ) := rfl

private lemma two_mul_sq_factorial_lt_two_mul_factorial {d : ℕ} (hd : 2 ≤ d) :
    2 * (d.factorial * d.factorial) < (2 * d).factorial := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have hfac1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hfac2 : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      change (2 * k + 2).factorial = _
      rw [Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k)]
    rw [hfac1, hfac2]
    have hcoef : (k + 1) * (k + 1) ≤ (2 * k + 2) * (2 * k + 1) := by nlinarith
    calc 2 * (((k + 1) * k.factorial) * ((k + 1) * k.factorial))
        = ((k + 1) * (k + 1)) * (2 * (k.factorial * k.factorial)) := by ring
      _ < ((k + 1) * (k + 1)) * (2 * k).factorial :=
          Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ ≤ ((2 * k + 2) * (2 * k + 1)) * (2 * k).factorial := Nat.mul_le_mul_right _ hcoef
      _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by ring

/-- Strict positivity of `simplicialLeadingConst d` for every $d \ge 2$. -/
theorem simplicialLeadingConst_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < simplicialLeadingConst d := by
  rw [simplicialLeadingConst_def]
  have hlt : (2 : ℝ) * ((d.factorial : ℝ) * (d.factorial : ℝ)) < ((2 * d).factorial : ℝ) := by
    exact_mod_cast two_mul_sq_factorial_lt_two_mul_factorial hd
  have hdf_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have h2df_pos : (0 : ℝ) < ((2 * d).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (2 * d))
  have h2df : (0 : ℝ) < 2 * (d.factorial : ℝ) := by positivity
  rw [sub_pos, div_lt_iff₀ h2df_pos, ← mul_lt_mul_iff_right₀ h2df, ← mul_assoc,
    mul_inv_cancel₀ h2df.ne', one_mul]
  linarith

private lemma factorial_mul_choose_add_eq_prod (n k : ℕ) :
    k.factorial * Nat.choose (n + k) k = ∏ i ∈ Finset.range k, (n + i + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, show n + (m + 1) = n + m + 1 by omega]
    have hchoose := Nat.add_one_mul_choose_eq (n + m) m
    calc (m + 1) * m.factorial * Nat.choose (n + m + 1) (m + 1)
        = m.factorial * (Nat.choose (n + m + 1) (m + 1) * (m + 1)) := by ring
      _ = m.factorial * ((n + m + 1) * Nat.choose (n + m) m) := by rw [← hchoose]
      _ = m.factorial * Nat.choose (n + m) m * (n + m + 1) := by ring

private lemma tendsto_finset_prod_one {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ ∏ i ∈ S, f i n) atTop (𝓝 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hmul := (hf a (Finset.mem_insert_self a S)).mul
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    rw [mul_one] at hmul
    exact hmul.congr fun n ↦ (Finset.prod_insert ha).symm

private lemma tendsto_prod_shifted_div_pow (c k : ℕ) :
    Tendsto (fun n : ℕ ↦ (∏ i ∈ Finset.range k, ((n : ℝ) + (c : ℝ) + (i : ℝ) + 1)) / ((n : ℝ) ^ k))
      atTop (𝓝 1) := by
  have hprod : Tendsto
      (fun n : ℕ ↦ ∏ i ∈ Finset.range k, (1 + ((c : ℝ) + (i : ℝ) + 1) / (n : ℝ)))
      atTop (𝓝 1) :=
    tendsto_finset_prod_one (Finset.range k) fun _ _ ↦ by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ((n : ℝ) ^ k) = ∏ _i ∈ Finset.range k, (n : ℝ) := by simp
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  field_simp [hn_ne]; ring

/-- Exact asymptotic limit $\lim_{n \to \infty} \mathrm{simplicialAtomBound}(n, d) / n^d =
\mathrm{simplicialLeadingConst}(d)$ for fixed $d \ge 2$. -/
theorem tendsto_simplicialAtomBound_div_pow {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ ↦ simplicialAtomBound n d / ((n : ℝ) ^ d))
      atTop (𝓝 (simplicialLeadingConst d)) := by
  have hd_ne : d ≠ 0 := by omega
  have hdf_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have h2df_ne : ((2 * d).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * d))
  have hchoose1 (n : ℕ) : (Nat.choose (n + d) d : ℝ) =
      (d.factorial : ℝ)⁻¹ * ∏ i ∈ Finset.range d, ((n : ℝ) + (0 : ℕ) + (i : ℝ) + 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) (factorial_mul_choose_add_eq_prod n d)
    push_cast at h
    calc (Nat.choose (n + d) d : ℝ)
        = (d.factorial : ℝ)⁻¹ * ((d.factorial : ℝ) * (Nat.choose (n + d) d : ℝ)) := by
            field_simp [hdf_ne]
      _ = (d.factorial : ℝ)⁻¹ * ∏ i ∈ Finset.range d, ((n : ℝ) + (0 : ℕ) + (i : ℝ) + 1) := by
            rw [h]; simp
  have hratio (n : ℕ) : ((Nat.choose (n + d) d : ℝ))⁻¹ * (Nat.choose (n + 2 * d) (2 * d) : ℝ) =
      ((d.factorial : ℝ) / ((2 * d).factorial : ℝ)) *
        ∏ i ∈ Finset.range d, ((n : ℝ) + (d : ℝ) + (i : ℝ) + 1) := by
    have h2d : 2 * d = d + d := two_mul d
    have h1 := congrArg (Nat.cast (R := ℝ)) (factorial_mul_choose_add_eq_prod n d)
    have h2 := congrArg (Nat.cast (R := ℝ)) (factorial_mul_choose_add_eq_prod n (2 * d))
    rw [h2d, Finset.prod_range_add, ← h2d] at h2
    push_cast at h1 h2
    have hN_ne : (Nat.choose (n + d) d : ℝ) ≠ 0 := (choose_pos_add_real n d).ne'
    have hprod_eq : (∏ x ∈ Finset.range d, ((n : ℝ) + ((d : ℝ) + (x : ℝ)) + 1)) =
        ∏ x ∈ Finset.range d, ((n : ℝ) + (d : ℝ) + (x : ℝ) + 1) :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [← h1, hprod_eq] at h2
    field_simp [hN_ne, hdf_ne, h2df_ne]
    linear_combination h2
  have ht1 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) * ((Nat.choose (n + d) d : ℝ) / ((n : ℝ) ^ d)))
      atTop (𝓝 ((2 * (d.factorial : ℝ))⁻¹)) := by
    have h := (tendsto_prod_shifted_div_pow 0 d).const_mul ((2⁻¹ : ℝ) * (d.factorial : ℝ)⁻¹)
    have hlim : (2⁻¹ : ℝ) * (d.factorial : ℝ)⁻¹ * 1 = (2 * (d.factorial : ℝ))⁻¹ := by
      field_simp [hdf_ne]
    rw [hlim] at h
    exact h.congr fun n ↦ by rw [hchoose1 n, mul_div_assoc, mul_assoc]
  have ht0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) / ((n : ℝ) ^ d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hd_ne).comp tendsto_natCast_atTop_atTop)
  have ht2 : Tendsto
      (fun n : ℕ ↦
        (((Nat.choose (n + d) d : ℝ))⁻¹ * (Nat.choose (n + 2 * d) (2 * d) : ℝ)) / ((n : ℝ) ^ d))
      atTop (𝓝 ((d.factorial : ℝ) / ((2 * d).factorial : ℝ))) := by
    have h := (tendsto_prod_shifted_div_pow d d).const_mul
      ((d.factorial : ℝ) / ((2 * d).factorial : ℝ))
    rw [mul_one] at h
    exact h.congr fun n ↦ by rw [hratio n, mul_div_assoc]
  rw [simplicialLeadingConst_def]
  have hcomb := (ht1.add ht0).sub ht2
  rw [add_zero] at hcomb
  exact hcomb.congr fun n ↦ by rw [simplicialAtomBound_def]; ring

-- Source: \label{thm:sim:minface-condition}
/-- For every fixed $d \ge 2$, `simplicialAtomBound n d` grows as $\Theta(n^d)$ as
$n \to \infty$. -/
theorem isTheta_simplicialAtomBound {d : ℕ} (hd : 2 ≤ d) :
    (fun n : ℕ ↦ simplicialAtomBound n d) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ d) :=
  (isTheta_of_div_tendsto_nhds_ne_zero (tendsto_simplicialAtomBound_div_pow hd)
    (simplicialLeadingConst_pos hd).ne').symm

private lemma floor_simplicialAtomBound_eq {n d k : ℕ}
    (hlo : 2 * k * Nat.choose (n + d) d + 2 * Nat.choose (n + 2 * d) (2 * d) ≤
      Nat.choose (n + d) d * (Nat.choose (n + d) d + 1))
    (hhi : Nat.choose (n + d) d * (Nat.choose (n + d) d + 1) <
      2 * (k + 1) * Nat.choose (n + d) d + 2 * Nat.choose (n + 2 * d) (2 * d)) :
    ⌊simplicialAtomBound n d⌋₊ = k := by
  let N := Nat.choose (n + d) d; let M := Nat.choose (n + 2 * d) (2 * d)
  have hN_ne : (N : ℝ) ≠ 0 := (choose_pos_add_real n d).ne'
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by have := choose_pos_add_real n d; positivity
  have hval : (2 * (N : ℝ)) * simplicialAtomBound n d =
      (N : ℝ) * ((N : ℝ) + 1) - 2 * (M : ℝ) := by
    rw [simplicialAtomBound_def]
    change (2 * (N : ℝ)) * ((2⁻¹ : ℝ) * ((N : ℝ) + 1) - (N : ℝ)⁻¹ * (M : ℝ)) = _
    field_simp [hN_ne]
  have hlo_r : (k : ℝ) ≤ simplicialAtomBound n d := by
    have hcast : ((2 * k * N + 2 * M : ℕ) : ℝ) ≤ ((N * (N + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hlo
    push_cast at hcast; rw [← mul_le_mul_iff_right₀ h2N_pos, hval]; linarith
  have hhi_r : simplicialAtomBound n d < (k : ℝ) + 1 := by
    have hcast : ((N * (N + 1) : ℕ) : ℝ) < ((2 * (k + 1) * N + 2 * M : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hhi
    push_cast at hcast; rw [← mul_lt_mul_iff_right₀ h2N_pos, hval]; linarith
  exact Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hlo_r) |>.mpr ⟨hlo_r, hhi_r⟩

-- Source: \label{tab:exp:sbound}
/-- Exact theoretical upper-bound floor values `⌊simplicialAtomBound n d⌋₊` for all twelve `(d, n)`
configurations for benchmark degrees $d \in \{2, 3\}$. -/
theorem table1_theoretical_bounds :
    ⌊simplicialAtomBound 3 2⌋₊ = 2 ∧ ⌊simplicialAtomBound 4 2⌋₊ = 3 ∧
    ⌊simplicialAtomBound 5 2⌋₊ = 5 ∧ ⌊simplicialAtomBound 6 2⌋₊ = 7 ∧
    ⌊simplicialAtomBound 7 2⌋₊ = 9 ∧ ⌊simplicialAtomBound 8 2⌋₊ = 12 ∧
    ⌊simplicialAtomBound 9 2⌋₊ = 15 ∧ ⌊simplicialAtomBound 10 2⌋₊ = 18 ∧
    ⌊simplicialAtomBound 2 3⌋₊ = 2 ∧ ⌊simplicialAtomBound 3 3⌋₊ = 6 ∧
    ⌊simplicialAtomBound 4 3⌋₊ = 12 ∧ ⌊simplicialAtomBound 5 3⌋₊ = 20 :=
  ⟨floor_simplicialAtomBound_eq (by decide) (by decide),
   floor_simplicialAtomBound_eq (by decide) (by decide),
   floor_simplicialAtomBound_eq (by decide) (by decide),
   floor_simplicialAtomBound_eq (by decide) (by decide),
   floor_simplicialAtomBound_eq (by decide) (by decide),
   floor_simplicialAtomBound_eq (by decide) (by decide),
   floor_simplicialAtomBound_eq (by decide) (by decide),
   floor_simplicialAtomBound_eq (by decide) (by decide),
   floor_simplicialAtomBound_eq (by decide) (by decide),
   floor_simplicialAtomBound_eq (by decide) (by decide),
   floor_simplicialAtomBound_eq (by decide) (by decide),
   floor_simplicialAtomBound_eq (by decide) (by decide)⟩

end SimplicialAtomBound

/-! ### Step 2: Affine rank-one tuple parameterization and Zariski density -/

section ParamToRankOneTuple

private def consZeroLinear (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun z := Fin.cons 0 z
  map_add' z₁ z₂ := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c z := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- Homogenizing coordinate map `prependOne : z ↦ [1; z]` is a polynomial map. -/
theorem isPolynomialMap_prependOne (n : ℕ) : IsPolynomialMap (prependOne (n := n)) := by
  have heq : (prependOne (n := n)) =
      fun z : Fin n → ℝ ↦ Fin.cons (1 : ℝ) (0 : Fin n → ℝ) + consZeroLinear n z := by
    funext z; ext i; rw [prependOne_def, Pi.add_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [consZeroLinear]
  rw [heq]; exact (isPolynomialMap_const _).add (LinearMap.isPolynomialMap (consZeroLinear n))

/-- Affine rank-one tuple parameterization $f: (\mathbb{R} \times \mathbb{R}^n)^s \to
(\mathcal{S}^d(\mathbb{R}^{n+1}))^s$ sending $\{(w_i, z_i)\}_{i=1}^s$ to
$\{w_i [1; z_i]^{\otimes d}\}_{i=1}^s$. -/
noncomputable def paramToRankOneTuple (n d s : ℕ) (p : Fin s → ℝ × (Fin n → ℝ)) :
    Fin s → SymmTensor (Fin (n + 1) → ℝ) d :=
  fun i ↦ (p i).1 • pureSymmTensor d (prependOne (p i).2)

/-- Definitional formula for `paramToRankOneTuple`. -/
theorem paramToRankOneTuple_def (n d s : ℕ) (p : Fin s → ℝ × (Fin n → ℝ)) :
    paramToRankOneTuple n d s p =
      fun i ↦ (p i).1 • pureSymmTensor d (prependOne (p i).2) := rfl

@[simp, grind =]
theorem paramToRankOneTuple_apply (n d s : ℕ) (p : Fin s → ℝ × (Fin n → ℝ)) (i : Fin s) :
    paramToRankOneTuple n d s p i = (p i).1 • pureSymmTensor d (prependOne (p i).2) := rfl

/-- `paramToRankOneTuple n d s` is a polynomial map. -/
theorem isPolynomialMap_paramToRankOneTuple (n d s : ℕ) :
    IsPolynomialMap (paramToRankOneTuple n d s) := by
  refine IsPolynomialMap.pi fun i ↦ ?_
  let proj : (Fin s → ℝ × (Fin n → ℝ)) →ₗ[ℝ] ℝ × (Fin n → ℝ) :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ × (Fin n → ℝ)) i
  have hw : IsPolynomialMap (fun p : Fin s → ℝ × (Fin n → ℝ) ↦ (p i).1) :=
    isPolynomialMap_fst.comp (LinearMap.isPolynomialMap proj)
  have hz : IsPolynomialMap (fun p : Fin s → ℝ × (Fin n → ℝ) ↦ prependOne (p i).2) :=
    (isPolynomialMap_prependOne n).comp (isPolynomialMap_snd.comp (LinearMap.isPolynomialMap proj))
  exact hw.smul ((isPolynomialMap_pureSymmTensor d).comp hz)

/-- The image of `paramToRankOneTuple n d s` lies in the $s$-fold product of
`symmRankOneVariety (Fin (n + 1) → ℝ) d`. -/
theorem range_paramToRankOneTuple_subset (n d s : ℕ) :
    Set.range (paramToRankOneTuple n d s) ⊆
      Set.univ.pi (fun _ : Fin s ↦ symmRankOneVariety (Fin (n + 1) → ℝ) d) := by
  rintro _ ⟨p, rfl⟩ i -
  rw [paramToRankOneTuple_apply, mem_symmRankOneVariety_iff]
  exact ⟨(p i).1, prependOne (p i).2, rfl⟩

private lemma continuous_homogMonomialVec (m d : ℕ) :
    Continuous (homogMonomialVec (n := m) d) := by
  refine continuous_pi fun α ↦ ?_
  have hprod : ∀ S : Finset (Fin m),
      Continuous (fun u : Fin m → ℝ ↦ ∏ k ∈ S, u k ^ α.1 k) := by
    intro S; induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a S ha ih =>
      simp only [Finset.prod_insert ha]
      exact Continuous.mul ((continuous_apply a).pow (α.1 a)) ih
  simpa only [homogMonomialVec_def, multiPower_def] using hprod Finset.univ

/-- For `1 ≤ d`, the Zariski closure of `Set.range (paramToRankOneTuple n d s)` equals
$(\mathcal{X}_{\mathrm{sep}}^\vee)^s$. -/
theorem zariskiClosure_range_paramToRankOneTuple {n d s : ℕ} (hd : 1 ≤ d) :
    @closure (Fin s → SymmTensor (Fin (n + 1) → ℝ) d)
      (Module.zariskiTopology ℝ (Fin s → SymmTensor (Fin (n + 1) → ℝ) d))
      (Set.range (paramToRankOneTuple n d s)) =
    Set.univ.pi (fun _ : Fin s ↦ symmRankOneVariety (Fin (n + 1) → ℝ) d) := by
  let V := Fin s → SymmTensor (Fin (n + 1) → ℝ) d
  let E := Fin s → HomogeneousIndex (n + 1) d → ℝ
  let X : Set V := Set.univ.pi (fun _ : Fin s ↦ symmRankOneVariety (Fin (n + 1) → ℝ) d)
  have hX_aff : IsAffineVariety X :=
    IsAffineVariety.pi fun _ ↦ (isConicVariety_symmRankOneVariety _ hd).isAffineVariety
  refine Subset.antisymm
    (@closure_minimal V (Module.zariskiTopology ℝ V) _ _
      (range_paramToRankOneTuple_subset n d s) hX_aff)
    fun y hy ↦ ?_
  choose w u hwu using fun i : Fin s ↦ mem_symmRankOneVariety_iff.mp (hy i (Set.mem_univ i))
  let L : V ≃ₗ[ℝ] E :=
    LinearEquiv.piCongrRight fun _ : Fin s ↦ (symmScaledStdBasis (n + 1) d).equivFun
  let tSeq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  let pSeq : ℕ → (Fin s → ℝ × (Fin n → ℝ)) := fun k i ↦
    if u i 0 = 0 then (w i * (tSeq k) ^ d, (tSeq k)⁻¹ • Fin.tail (u i))
    else (w i * (u i 0) ^ d, (u i 0)⁻¹ • Fin.tail (u i))
  have hparam_eq (k : ℕ) (i : Fin s) :
      paramToRankOneTuple n d s (pSeq k) i =
        w i • pureSymmTensor d
          (if u i 0 = 0 then Fin.cons (tSeq k) (Fin.tail (u i)) else u i) := by
    have ht_pos : 0 < tSeq k := by dsimp [tSeq]; positivity
    have ht_ne : tSeq k ≠ 0 := ht_pos.ne'
    dsimp only [paramToRankOneTuple_apply, pSeq]
    by_cases hu0 : u i 0 = 0
    · simp only [hu0, ↓reduceIte]
      have hcons : Fin.cons (tSeq k) (Fin.tail (u i)) =
          tSeq k • prependOne ((tSeq k)⁻¹ • Fin.tail (u i)) := by
        ext m; refine Fin.cases ?_ (fun j ↦ ?_) m
        · simp [prependOne_zero]
        · simp [prependOne_succ, mul_inv_cancel_left₀ ht_ne]
      rw [hcons, pureSymmTensor_smul, smul_smul]
    · simp only [hu0, ↓reduceIte]
      have hcons : u i = (u i 0) • prependOne ((u i 0)⁻¹ • Fin.tail (u i)) := by
        ext m; refine Fin.cases ?_ (fun j ↦ ?_) m
        · simp [prependOne_zero]
        · simp [prependOne_succ, mul_inv_cancel_left₀ hu0, Fin.tail]
      conv_rhs => rw [hcons]
      rw [pureSymmTensor_smul, smul_smul]
  have ht_lim : Tendsto tSeq atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact hdiv.congr fun k ↦ one_div ((k : ℝ) + 1)
  have hconv : Tendsto (fun k ↦ L (paramToRankOneTuple n d s (pSeq k))) atTop (𝓝 (L y)) := by
    rw [tendsto_pi_nhds]; intro i
    have hLi : L y i = w i • homogMonomialVec d (u i) := by
      change (symmScaledStdBasis (n + 1) d).equivFun (y i) = _
      rw [hwu i, map_smul, equivFun_symmScaledStdBasis_pureSymmTensor]
    have hLk (k : ℕ) : L (paramToRankOneTuple n d s (pSeq k)) i =
        w i • homogMonomialVec d
          (if u i 0 = 0 then Fin.cons (tSeq k) (Fin.tail (u i)) else u i) := by
      change (symmScaledStdBasis (n + 1) d).equivFun (paramToRankOneTuple n d s (pSeq k) i) = _
      rw [hparam_eq k i, map_smul, equivFun_symmScaledStdBasis_pureSymmTensor]
    rw [hLi, funext hLk]; refine Tendsto.const_smul ?_ (w i)
    by_cases hu0 : u i 0 = 0
    · simp only [hu0, ↓reduceIte]
      have hcons_cont : Continuous (fun t : ℝ ↦ Fin.cons t (Fin.tail (u i))) :=
        continuous_pi fun m ↦ Fin.cases continuous_id' (fun _ ↦ continuous_const) m
      have h0 : Fin.cons (0 : ℝ) (Fin.tail (u i)) = u i := by rw [← hu0, Fin.cons_self_tail]
      have hvec_cont := (continuous_homogMonomialVec (n + 1) d).comp hcons_cont
      simpa only [Function.comp_def, h0] using hvec_cont.continuousAt.tendsto.comp ht_lim
    · simp only [hu0, ↓reduceIte]; exact tendsto_const_nhds
  have hmem_euc : L y ∈ closure (L '' Set.range (paramToRankOneTuple n d s)) :=
    mem_closure_of_tendsto hconv <| Filter.Eventually.of_forall fun k ↦
      ⟨paramToRankOneTuple n d s (pSeq k), ⟨pSeq k, rfl⟩, rfl⟩
  have hmem_zarE : L y ∈ @closure E (Module.zariskiTopology ℝ E)
      (L '' Set.range (paramToRankOneTuple n d s)) :=
    closure_subset_zariskiClosure _ hmem_euc
  let _ : TopologicalSpace V := Module.zariskiTopology ℝ V
  let _ : TopologicalSpace E := Module.zariskiTopology ℝ E
  have himg := image_closure_subset_closure_image (f := L.symm)
    L.symm.toLinearMap.continuous_zariski ⟨L y, hmem_zarE, L.symm_apply_apply y⟩
  have hcancel : L.symm '' (L '' Set.range (paramToRankOneTuple n d s)) =
      Set.range (paramToRankOneTuple n d s) := by ext v; simp
  rwa [hcancel] at himg

/-- Pulling back a generic property on $(\mathcal{X}_{\mathrm{sep}}^\vee)^s$ along
`paramToRankOneTuple n d s` yields a generic property on $(\mathbb{R} \times \mathbb{R}^n)^s$. -/
theorem HoldsGenericallyOn.comp_paramToRankOneTuple {n d s : ℕ} (hd : 1 ≤ d)
    {P : (Fin s → SymmTensor (Fin (n + 1) → ℝ) d) → Prop}
    (hP : HoldsGenericallyOn
      (Set.univ.pi (fun _ : Fin s ↦ symmRankOneVariety (Fin (n + 1) → ℝ) d)) P) :
    HoldsGenericallyOn Set.univ (fun p ↦ P (paramToRankOneTuple n d s p)) :=
  hP.comp_isPolynomialMap (isPolynomialMap_paramToRankOneTuple n d s)
    (range_paramToRankOneTuple_subset n d s)
    (zariskiClosure_range_paramToRankOneTuple hd).symm.subset

end ParamToRankOneTuple

/-! ### Steps 3 and 4: `hankelTensorInclusion` and `symmSquareIso` onto `hankelSubspace` -/

section HankelTensorInclusion

-- Source: \eqref{eq:sim:minface-proof-iota}
/-- Linear map $\iota: \mathcal{S}^{2d}(\mathbb{R}^{n+1}) \to
\mathcal{S}^2(\mathcal{S}^d(\mathbb{R}^{n+1}))$ defined on the multinomial-scaled standard basis
$c_\gamma$ by $\iota(c_\gamma) = \sum_{\alpha + \beta = \gamma,\, \alpha \le \beta}
(2 - \delta_{\alpha, \beta}) \, b_\alpha \vee b_\beta$. -/
noncomputable def hankelTensorInclusion (n d : ℕ) :
    SymmTensor (Fin (n + 1) → ℝ) (2 * d) →ₗ[ℝ]
      SymmTensor (SymmTensor (Fin (n + 1) → ℝ) d) 2 :=
  (symmScaledStdBasis (n + 1) (2 * d)).constr ℝ fun γ ↦
    ∑ p ∈ hankelUpperFiber n d γ,
      (if p.1 = p.2 then (1 : ℝ) else 2) •
        symmSquareProd (symmScaledStdBasis (n + 1) d p.1) (symmScaledStdBasis (n + 1) d p.2)

/-- Definitional formula for `hankelTensorInclusion`. -/
theorem hankelTensorInclusion_def (n d : ℕ) :
    hankelTensorInclusion n d =
      (symmScaledStdBasis (n + 1) (2 * d)).constr ℝ fun γ ↦
        ∑ p ∈ hankelUpperFiber n d γ,
          (if p.1 = p.2 then (1 : ℝ) else 2) •
            symmSquareProd (symmScaledStdBasis (n + 1) d p.1)
              (symmScaledStdBasis (n + 1) d p.2) := rfl

-- Source: \eqref{eq:sim:minface-proof-iota}
/-- Evaluation of `hankelTensorInclusion n d` on $c_\gamma =
\mathrm{symmScaledStdBasis}\,(n+1)\,(2d)\,\gamma$. -/
theorem hankelTensorInclusion_symmScaledStdBasis (n d : ℕ)
    (γ : HomogeneousIndex (n + 1) (2 * d)) :
    hankelTensorInclusion n d (symmScaledStdBasis (n + 1) (2 * d) γ) =
      ∑ p ∈ hankelUpperFiber n d γ,
        (if p.1 = p.2 then (1 : ℝ) else 2) •
          symmSquareProd (symmScaledStdBasis (n + 1) d p.1)
            (symmScaledStdBasis (n + 1) d p.2) := by
  rw [hankelTensorInclusion_def, Module.Basis.constr_basis]

private lemma sum_hankelUpperFiber_symm {M : Type*} [AddCommGroup M] [Module ℝ M]
    (n d : ℕ) (γ : HomogeneousIndex (n + 1) (2 * d))
    (F : HomogeneousIndex (n + 1) d → HomogeneousIndex (n + 1) d → M)
    (hF : ∀ α β, F α β = F β α) :
    (∑ p ∈ hankelUpperFiber n d γ, (if p.1 = p.2 then (1 : ℝ) else 2) • F p.1 p.2) =
      ∑ α : HomogeneousIndex (n + 1) d, ∑ β : HomogeneousIndex (n + 1) d,
        if α.1 + β.1 = γ.1 then F α β else 0 := by
  let S := (Finset.univ : Finset (HomogeneousIndex (n + 1) d × HomogeneousIndex (n + 1) d)).filter
    fun p ↦ p.1.1 + p.2.1 = γ.1
  let S_lt := S.filter fun p ↦ p.1 < p.2
  let S_eq := S.filter fun p ↦ p.1 = p.2
  let S_gt := S.filter fun p ↦ p.2 < p.1
  have hgt_eq : ∑ p ∈ S_gt, F p.1 p.2 = ∑ p ∈ S_lt, F p.1 p.2 :=
    Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by
        obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hlt⟩
        simpa only [Prod.fst_swap, Prod.snd_swap, add_comm p.2.1 p.1.1] using
          (Finset.mem_filter.mp hpS).2)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ by
        obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
        refine ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hlt⟩,
          Prod.swap_swap p⟩
        simpa only [Prod.fst_swap, Prod.snd_swap, add_comm p.2.1 p.1.1] using
          (Finset.mem_filter.mp hpS).2)
      (fun p _ ↦ hF p.1 p.2)
  have hpart1 : S = (S.filter fun p ↦ p.1 ≤ p.2) ∪ S_gt := by
    ext p; simp only [S_gt, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp ↦ (le_or_gt p.1 p.2).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj1 : Disjoint (S.filter fun p ↦ p.1 ≤ p.2) S_gt :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hfib : S.filter (fun p ↦ p.1 ≤ p.2) = hankelUpperFiber n d γ := by
    ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_hankelUpperFiber_iff,
      and_comm]
  have hpart2 : hankelUpperFiber n d γ = S_eq ∪ S_lt := by
    rw [← hfib]; ext p; simp only [S_eq, S_lt, Finset.mem_union, Finset.mem_filter, le_iff_eq_or_lt]
    tauto
  have hdisj2 : Disjoint S_eq S_lt :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      ne_of_lt (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hlhs : ∑ p ∈ hankelUpperFiber n d γ, (if p.1 = p.2 then (1 : ℝ) else 2) • F p.1 p.2 =
      ∑ p ∈ S_eq, F p.1 p.2 + (∑ p ∈ S_lt, F p.1 p.2 + ∑ p ∈ S_lt, F p.1 p.2) := by
    rw [hpart2, Finset.sum_union hdisj2]; congr 1
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne (Finset.mem_filter.mp hp).2), one_smul]
    · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (ne_of_lt (Finset.mem_filter.mp hp).2 heq),
        two_smul]
  have hrhs : (∑ α : HomogeneousIndex (n + 1) d, ∑ β : HomogeneousIndex (n + 1) d,
      if α.1 + β.1 = γ.1 then F α β else 0) = ∑ p ∈ S, F p.1 p.2 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  rw [hlhs, hrhs, hpart1, Finset.sum_union hdisj1, hfib, hpart2, Finset.sum_union hdisj2, hgt_eq,
    add_assoc]

private lemma single_prod_sum_ite (n d : ℕ) (γ : HomogeneousIndex (n + 1) (2 * d))
    (ξ η : HomogeneousIndex (n + 1) d) :
    (∑ α : HomogeneousIndex (n + 1) d, ∑ β : HomogeneousIndex (n + 1) d,
      if α.1 + β.1 = γ.1 then
        (Pi.single (M := fun _ : HomogeneousIndex (n + 1) d ↦ ℝ) α 1 ξ *
          Pi.single (M := fun _ : HomogeneousIndex (n + 1) d ↦ ℝ) β 1 η)
      else 0) = if ξ.1 + η.1 = γ.1 then 1 else 0 := by
  rw [Finset.sum_eq_single ξ]
  · rw [Finset.sum_eq_single η]
    · simp
    · intro β _ hβη; simp [Pi.single_eq_of_ne hβη.symm]
    · intro hη; exact False.elim (hη (Finset.mem_univ η))
  · intro α _ hαξ; exact Finset.sum_eq_zero fun β _ ↦ by simp [Pi.single_eq_of_ne hαξ.symm]
  · intro hξ; exact False.elim (hξ (Finset.mem_univ ξ))

private lemma basis_equivFun_self {ι M : Type*} [Finite ι] [DecidableEq ι] [AddCommGroup M]
    [Module ℝ M] (b : Module.Basis ι ℝ M) (i : ι) :
    b.equivFun (b i) = Pi.single (M := fun _ : ι ↦ ℝ) i 1 := by
  ext j
  rw [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma basis_repr_sum {ι M : Type*} [Fintype ι] [AddCommGroup M]
    [Module ℝ M] (b : Module.Basis ι ℝ M) (f : ι → ℝ) (i : ι) :
    b.repr (∑ j : ι, f j • b j) i = f i := by
  classical
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

-- Source: \eqref{eq:sim:minface-proof-psi}
/-- Matrix entry of `symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun` applied to
`hankelTensorInclusion n d (symmScaledStdBasis (n + 1) (2 * d) γ)`. -/
theorem toMatrix_symmSquareIso_hankelTensorInclusion_basis (n d : ℕ)
    (γ : HomogeneousIndex (n + 1) (2 * d)) (ξ η : HomogeneousIndex (n + 1) d) :
    (symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun
      (hankelTensorInclusion n d (symmScaledStdBasis (n + 1) (2 * d) γ))).toMatrix ξ η =
      if ξ.1 + η.1 = γ.1 then 1 else 0 := by
  let b := symmScaledStdBasis (n + 1) d
  let toMat : SymmTensor (SymmTensor (Fin (n + 1) → ℝ) d) 2 →ₗ[ℝ]
      Matrix (HomogeneousIndex (n + 1) d) (HomogeneousIndex (n + 1) d) ℝ :=
    Matrix.SymmFrobenius.toMatrix.comp (symmSquareIso b.equivFun).toLinearMap
  have hfull : hankelTensorInclusion n d (symmScaledStdBasis (n + 1) (2 * d) γ) =
      ∑ α : HomogeneousIndex (n + 1) d, ∑ β : HomogeneousIndex (n + 1) d,
        if α.1 + β.1 = γ.1 then symmSquareProd (b α) (b β) else 0 := by
    rw [hankelTensorInclusion_symmScaledStdBasis]
    exact sum_hankelUpperFiber_symm n d γ (fun α β ↦ symmSquareProd (b α) (b β))
      (fun α β ↦ symmSquareProd_comm (b α) (b β))
  change toMat (hankelTensorInclusion n d (symmScaledStdBasis (n + 1) (2 * d) γ)) ξ η = _
  rw [hfull, map_sum toMat, Matrix.sum_apply]
  simp_rw [map_sum toMat, Matrix.sum_apply]
  have hterm (α β : HomogeneousIndex (n + 1) d) :
      toMat (if α.1 + β.1 = γ.1 then symmSquareProd (b α) (b β) else 0) ξ η =
        (2⁻¹ : ℝ) *
          ((if α.1 + β.1 = γ.1 then
              Pi.single (M := fun _ ↦ ℝ) α 1 ξ * Pi.single (M := fun _ ↦ ℝ) β 1 η else 0) +
           (if α.1 + β.1 = γ.1 then
              Pi.single (M := fun _ ↦ ℝ) β 1 ξ * Pi.single (M := fun _ ↦ ℝ) α 1 η else 0)) := by
    by_cases h : α.1 + β.1 = γ.1
    · rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h),
        ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h),
        ite_eq_left_iff.mpr fun hne ↦ False.elim (hne h)]
      change (symmSquareIso b.equivFun (symmSquareProd (b α) (b β))).toMatrix ξ η = _
      rw [toMatrix_symmSquareIso_symmSquareProd, basis_equivFun_self, basis_equivFun_self,
        Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
        smul_eq_mul]
    · rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (h heq),
        ite_eq_right_iff.mpr fun heq ↦ False.elim (h heq),
        ite_eq_right_iff.mpr fun heq ↦ False.elim (h heq), map_zero toMat]
      simp
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hswap : (∑ α : HomogeneousIndex (n + 1) d, ∑ β : HomogeneousIndex (n + 1) d,
      if α.1 + β.1 = γ.1 then
        Pi.single (M := fun _ ↦ ℝ) β 1 ξ * Pi.single (M := fun _ ↦ ℝ) α 1 η else 0) =
      if ξ.1 + η.1 = γ.1 then 1 else 0 := by
    rw [Finset.sum_comm]
    have hcongr : (∑ β : HomogeneousIndex (n + 1) d, ∑ α : HomogeneousIndex (n + 1) d,
        if α.1 + β.1 = γ.1 then
          Pi.single (M := fun _ ↦ ℝ) β 1 ξ * Pi.single (M := fun _ ↦ ℝ) α 1 η else 0) =
        ∑ β : HomogeneousIndex (n + 1) d, ∑ α : HomogeneousIndex (n + 1) d,
        if β.1 + α.1 = γ.1 then
          Pi.single (M := fun _ ↦ ℝ) β 1 ξ * Pi.single (M := fun _ ↦ ℝ) α 1 η else 0 :=
      Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by rw [add_comm α.1 β.1]
    rw [hcongr, single_prod_sum_ite]
  rw [single_prod_sum_ite, hswap]
  (by_cases h : ξ.1 + η.1 = γ.1 <;> simp [h]); norm_num

/-- Index-addition map $(\xi, \eta) \mapsto \xi + \eta$ sending pairs in
$\mathbb{N}_d^{n+1} \times \mathbb{N}_d^{n+1}$ into $\mathbb{N}_{2d}^{n+1}$. -/
def addHomogeneousIndex {m d : ℕ} (ξ η : HomogeneousIndex m d) : HomogeneousIndex m (2 * d) :=
  ⟨ξ.1 + η.1, by simp [Finset.sum_add_distrib, ξ.2, η.2, two_mul]⟩

@[simp, grind =]
theorem addHomogeneousIndex_val {m d : ℕ} (ξ η : HomogeneousIndex m d) :
    (addHomogeneousIndex ξ η).1 = ξ.1 + η.1 := rfl

/-- Coordinate-level Hankel matrix entry formula for
`symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun (hankelTensorInclusion n d p)`. -/
theorem toMatrix_symmSquareIso_hankelTensorInclusion (n d : ℕ)
    (p : SymmTensor (Fin (n + 1) → ℝ) (2 * d)) (ξ η : HomogeneousIndex (n + 1) d) :
    (symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun
      (hankelTensorInclusion n d p)).toMatrix ξ η =
      (symmScaledStdBasis (n + 1) (2 * d)).repr p (addHomogeneousIndex ξ η) := by
  let c := symmScaledStdBasis (n + 1) (2 * d)
  let F : SymmTensor (Fin (n + 1) → ℝ) (2 * d) →ₗ[ℝ]
      Matrix (HomogeneousIndex (n + 1) d) (HomogeneousIndex (n + 1) d) ℝ :=
    Matrix.SymmFrobenius.toMatrix.comp
      ((symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun).toLinearMap.comp
        (hankelTensorInclusion n d))
  let γ₀ : HomogeneousIndex (n + 1) (2 * d) := addHomogeneousIndex ξ η
  change F p ξ η = c.repr p γ₀
  conv_lhs => rw [← c.sum_repr p]
  rw [map_sum F, Matrix.sum_apply]
  simp_rw [map_smul F, Matrix.smul_apply, smul_eq_mul]
  have hterm (γ : HomogeneousIndex (n + 1) (2 * d)) :
      F (c γ) ξ η = if ξ.1 + η.1 = γ.1 then 1 else 0 :=
    toMatrix_symmSquareIso_hankelTensorInclusion_basis n d γ ξ η
  simp_rw [hterm]
  rw [Finset.sum_eq_single γ₀]
  · simp [γ₀]
  · intro γ _ hγ
    have hval : ξ.1 + η.1 ≠ γ.1 := fun heq ↦ hγ (HomogeneousIndex.ext heq.symm)
    simp [hval]
  · intro h0; exact False.elim (h0 (Finset.mem_univ γ₀))

/-- `hankelTensorInclusion n d` is injective. -/
theorem injective_hankelTensorInclusion (n d : ℕ) :
    Function.Injective (hankelTensorInclusion n d) := by
  intro p q hpq
  refine (symmScaledStdBasis (n + 1) (2 * d)).repr.injective (Finsupp.ext fun γ ↦ ?_)
  obtain ⟨⟨ξ, η⟩, hmem⟩ := hankelUpperFiber_nonempty n d γ
  have hsum : addHomogeneousIndex ξ η = γ :=
    HomogeneousIndex.ext (mem_hankelUpperFiber_iff.mp hmem).2
  have hentry := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix
    (congrArg (symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun) hpq)) ξ) η
  rwa [toMatrix_symmSquareIso_hankelTensorInclusion,
    toMatrix_symmSquareIso_hankelTensorInclusion, hsum] at hentry

/-- Exact dimension $\dim_{\mathbb{R}} \mathrm{im}(\iota) = \binom{n + 2d}{2d}$. -/
theorem finrank_range_hankelTensorInclusion (n d : ℕ) :
    Module.finrank ℝ (LinearMap.range (hankelTensorInclusion n d)) =
      Nat.choose (n + 2 * d) (2 * d) := by
  rw [LinearMap.finrank_range_of_inj (injective_hankelTensorInclusion n d),
    finrank_symmTensor_fin_succ]

-- Source: \eqref{eq:sim:minface-proof-s}
/-- Exact ambient dimension $\dim_{\mathbb{R}} \mathcal{S}^2(\mathcal{S}^d(\mathbb{R}^{n+1})) =
\binom{\binom{n+d}{d} + 1}{2}$. -/
theorem finrank_symmSquare_symmTensor (n d : ℕ) :
    Module.finrank ℝ (SymmTensor (SymmTensor (Fin (n + 1) → ℝ) d) 2) =
      Nat.choose (Nat.choose (n + d) d + 1) 2 := by
  have hpos : 1 ≤ Module.finrank ℝ (SymmTensor (Fin (n + 1) → ℝ) d) := by
    rw [finrank_symmTensor_fin_succ]; exact choose_pos_add n d
  rw [finrank_symmTensor hpos 2, finrank_symmTensor_fin_succ]
  rfl

/-- Pure-power compatibility $\iota(w^2 u^{\otimes 2d}) = (w u^{\otimes d}) \vee (w u^{\otimes
d})$. -/
theorem hankelTensorInclusion_pureSymmTensor (n d : ℕ) (w : ℝ) (u : Fin (n + 1) → ℝ) :
    hankelTensorInclusion n d ((w ^ 2) • pureSymmTensor (2 * d) u) =
      symmSquareProd (w • pureSymmTensor d u) (w • pureSymmTensor d u) := by
  let ϕ := (symmScaledStdBasis (n + 1) d).equivFun
  apply (symmSquareIso ϕ).injective
  apply Matrix.SymmFrobenius.toMatrix_injective
  refine Matrix.ext fun ξ η ↦ ?_
  rw [toMatrix_symmSquareIso_hankelTensorInclusion, toMatrix_symmSquareIso_symmSquareProd,
    map_smul, Finsupp.smul_apply, smul_eq_mul, symmScaledStdBasis_repr_pureSymmTensor,
    addHomogeneousIndex_val, multiPower_add]
  simp only [ϕ, map_smul, equivFun_symmScaledStdBasis_pureSymmTensor,
    Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
    homogMonomialVec_apply, smul_eq_mul]
  ring

/-- Under `symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun`, the image of
`hankelTensorInclusion n d` is precisely `hankelSubspace (n + 1) d`. -/
theorem map_symmSquareIso_range_hankelTensorInclusion (n d : ℕ) :
    Submodule.map (symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun).toLinearMap
      (LinearMap.range (hankelTensorInclusion n d)) =
    hankelSubspace (n + 1) d := by
  let ϕ := (symmScaledStdBasis (n + 1) d).equivFun
  let c := symmScaledStdBasis (n + 1) (2 * d)
  ext X; rw [Submodule.mem_map, mem_hankelSubspace_iff]
  refine ⟨?_, fun hX ↦ ?_⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩ α β α' β' hsum
    change (symmSquareIso ϕ (hankelTensorInclusion n d p)).toMatrix α β =
      (symmSquareIso ϕ (hankelTensorInclusion n d p)).toMatrix α' β'
    rw [toMatrix_symmSquareIso_hankelTensorInclusion, toMatrix_symmSquareIso_hankelTensorInclusion]
    exact congrArg (c.repr p) (HomogeneousIndex.ext hsum)
  · choose q hq using fun γ : HomogeneousIndex (n + 1) (2 * d) ↦ hankelUpperFiber_nonempty n d γ
    let p : SymmTensor (Fin (n + 1) → ℝ) (2 * d) :=
      ∑ γ : HomogeneousIndex (n + 1) (2 * d), X.toMatrix (q γ).1 (q γ).2 • c γ
    refine ⟨hankelTensorInclusion n d p, ⟨p, rfl⟩, ?_⟩
    apply Matrix.SymmFrobenius.toMatrix_injective; refine Matrix.ext fun ξ η ↦ ?_
    change (symmSquareIso ϕ (hankelTensorInclusion n d p)).toMatrix ξ η = X.toMatrix ξ η
    rw [toMatrix_symmSquareIso_hankelTensorInclusion]
    let γ₀ : HomogeneousIndex (n + 1) (2 * d) := addHomogeneousIndex ξ η
    change c.repr (∑ γ, X.toMatrix (q γ).1 (q γ).2 • c γ) γ₀ = X.toMatrix ξ η
    rw [basis_repr_sum c (fun γ ↦ X.toMatrix (q γ).1 (q γ).2) γ₀]
    exact hX (q γ₀).1 (q γ₀).2 ξ η (mem_hankelUpperFiber_iff.mp (hq γ₀)).2

/-- Explicit symmetric matrix image of $(w_1 u_1^{\otimes d}) \vee (w_2 u_2^{\otimes d})$ under
`symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun`. -/
theorem toMatrix_symmSquareIso_symmSquareProd_pureSymmTensor (n d : ℕ) (w₁ w₂ : ℝ)
    (u₁ u₂ : Fin (n + 1) → ℝ) :
    (symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun
      (symmSquareProd (w₁ • pureSymmTensor d u₁) (w₂ • pureSymmTensor d u₂))).toMatrix =
      (2⁻¹ * w₁ * w₂) •
        (Matrix.vecMulVec (homogMonomialVec d u₁) (homogMonomialVec d u₂) +
          (Matrix.vecMulVec (homogMonomialVec d u₁) (homogMonomialVec d u₂))ᵀ) := by
  ext α β; rw [toMatrix_symmSquareIso_symmSquareProd]
  simp only [map_smul, equivFun_symmScaledStdBasis_pureSymmTensor, Matrix.smul_apply,
    Matrix.add_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Image of $(w u^{\otimes d}) \vee (w u^{\otimes d})$ under
`symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun` as `outerSelf`. -/
theorem symmSquareIso_symmSquareProd_pureSymmTensor_self (n d : ℕ) (w : ℝ)
    (u : Fin (n + 1) → ℝ) :
    symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun
      (symmSquareProd (w • pureSymmTensor d u) (w • pureSymmTensor d u)) =
      (w ^ 2) • Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d u) := by
  apply Matrix.SymmFrobenius.toMatrix_injective; ext α β
  rw [toMatrix_symmSquareIso_symmSquareProd_pureSymmTensor]
  simp only [map_smul, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, homogMonomialVecLp_apply,
    homogMonomialVec_apply, smul_eq_mul]
  ring

/-- Image of $(w [1; z]^{\otimes d}) \vee (w [1; z]^{\otimes d})$ under
`symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun` equals `(w ^ 2) • plantedAtomMatrix d z`. -/
theorem symmSquareIso_symmSquareProd_prependOne_self (n d : ℕ) (w : ℝ) (z : Fin n → ℝ) :
    symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun
      (symmSquareProd (w • pureSymmTensor d (prependOne z))
        (w • pureSymmTensor d (prependOne z))) =
      (w ^ 2) • plantedAtomMatrix d z := by
  rw [symmSquareIso_symmSquareProd_pureSymmTensor_self, ← plantedAtomMatrix_def]

end HankelTensorInclusion

/-! ### Steps 4 and 5: Generic nonvanishing weights and Vandermonde moment matrix -/

section VandermondeMomentMatrix

private lemma isPolynomialMap_finset_prod {W α : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (S : Finset α) {f : α → W → ℝ}
    (hf : ∀ a ∈ S, IsPolynomialMap (f a)) :
    IsPolynomialMap (fun w ↦ ∏ a ∈ S, f a w) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isPolynomialMap_const (W := W) (1 : ℝ)
  | insert a S ha ih =>
    simpa only [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a S)).mul (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma holdsGenericallyOn_univ_of_isPolynomialMap_ne_zero {W : Type*}
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {g : W → ℝ}
    (hg : IsPolynomialMap g) (hne : ∃ w₀ : W, g w₀ ≠ 0) :
    HoldsGenericallyOn (Set.univ : Set W) (fun w ↦ g w ≠ 0) := by
  let _ : TopologicalSpace W := Module.zariskiTopology ℝ W
  let _ : TopologicalSpace ℝ := Module.zariskiTopology ℝ ℝ
  have h0_closed : IsClosed ({(0 : ℝ)} : Set ℝ) := by
    have hsub : IsAffineVariety ((⊥ : Submodule ℝ ℝ) : Set ℝ) :=
      isAffineVariety_submodule (⊥ : Submodule ℝ ℝ)
    simpa [isAffineVariety_iff] using hsub
  have hO_open : IsOpen {w : W | g w ≠ 0} :=
    h0_closed.isOpen_compl.preimage hg.continuous_zariski
  obtain ⟨w₀, hw₀⟩ := hne
  have hO_dense : Dense {w : W | g w ≠ 0} := Module.dense_of_isOpen_zariski hO_open ⟨w₀, hw₀⟩
  refine ⟨{w : W | g w ≠ 0}, hO_open, fun ⟨w, _⟩ ↦ ?_, fun w ⟨_, hw⟩ ↦ hw⟩
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have himg : Subtype.val '' (Subtype.val ⁻¹' {u : W | g u ≠ 0} : Set (Set.univ : Set W)) =
      {u : W | g u ≠ 0} := by ext u; simp
  rw [himg]; exact hO_dense w

-- Source: \eqref{eq:sim:minface-proof-nonzero}
/-- Generic weight nonvanishing: for generically chosen
$\{(w_i, z_i)\}_{i=1}^s \in (\mathbb{R} \times \mathbb{R}^n)^s$, every weight satisfies
$w_i \ne 0$. -/
theorem holdsGenericallyOn_weights_ne_zero (n s : ℕ) :
    HoldsGenericallyOn Set.univ (fun p : Fin s → ℝ × (Fin n → ℝ) ↦ ∀ i : Fin s, (p i).1 ≠ 0) := by
  have hpoly : IsPolynomialMap (fun p : Fin s → ℝ × (Fin n → ℝ) ↦ ∏ i : Fin s, (p i).1) :=
    isPolynomialMap_finset_prod Finset.univ fun i _ ↦ by
      let proj : (Fin s → ℝ × (Fin n → ℝ)) →ₗ[ℝ] ℝ × (Fin n → ℝ) :=
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ × (Fin n → ℝ)) i
      exact isPolynomialMap_fst.comp (LinearMap.isPolynomialMap proj)
  have hgen := holdsGenericallyOn_univ_of_isPolynomialMap_ne_zero hpoly
    ⟨fun _ ↦ ((1 : ℝ), (0 : Fin n → ℝ)), by simp⟩
  exact hgen.mono fun p _ hp i ↦ (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)

/-- Vandermonde-type moment matrix $V_d(Z) = [v_d([1; z_1]), \dots, v_d([1; z_s])] \in
\mathbb{R}^{\mathbb{N}_d^{n+1} \times [s]}$. -/
def vandermondeMomentMatrix (n d s : ℕ) (z : Fin s → Fin n → ℝ) :
    Matrix (HomogeneousIndex (n + 1) d) (Fin s) ℝ :=
  Matrix.of fun α i ↦ homogMonomialVec d (prependOne (z i)) α

/-- Definitional formula for `vandermondeMomentMatrix`. -/
theorem vandermondeMomentMatrix_def (n d s : ℕ) (z : Fin s → Fin n → ℝ) :
    vandermondeMomentMatrix n d s z =
      Matrix.of fun α i ↦ homogMonomialVec d (prependOne (z i)) α := rfl

@[simp, grind =]
theorem vandermondeMomentMatrix_apply (n d s : ℕ) (z : Fin s → Fin n → ℝ)
    (α : HomogeneousIndex (n + 1) d) (i : Fin s) :
    vandermondeMomentMatrix n d s z α i = homogMonomialVec d (prependOne (z i)) α := rfl

/-- Congruence of any diagonal matrix $\mathrm{diag}(c)$ by `vandermondeMomentMatrix n d s z`
equals $\sum_{i=1}^s c_i \, \mathrm{plantedAtomMatrix}\, d\, (z_i)$. -/
theorem congSymm_vandermondeMomentMatrix_diagonal (n d s : ℕ) (z : Fin s → Fin n → ℝ)
    (c : Fin s → ℝ) :
    congSymm (vandermondeMomentMatrix n d s z)
      (Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal c) (Matrix.isSymm_diagonal c)) =
      ∑ i : Fin s, c i • plantedAtomMatrix d (z i) := by
  apply Matrix.SymmFrobenius.toMatrix_injective; ext α β
  rw [toMatrix_congSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_sum, Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    vandermondeMomentMatrix_apply, map_smul, Matrix.smul_apply, smul_eq_mul,
    plantedAtomMatrix_def, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, homogMonomialVecLp_apply,
    homogMonomialVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hji; rw [ite_eq_right_iff.mpr fun hij ↦ False.elim (hji hij), mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Congruence factorization $\mathrm{plantedMomentMatrix}\, d\, w\, z =
V_d(Z)\, \mathrm{diag}(w_1^2, \dots, w_s^2)\, V_d(Z)^\top$. -/
theorem congSymm_vandermondeMomentMatrix_diag_sq (n d s : ℕ) (w : Fin s → ℝ)
    (z : Fin s → Fin n → ℝ) :
    congSymm (vandermondeMomentMatrix n d s z)
      (Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal fun i ↦ w i ^ 2)
        (Matrix.isSymm_diagonal _)) =
      plantedMomentMatrix d w z := by
  rw [congSymm_vandermondeMomentMatrix_diagonal, plantedMomentMatrix_eq_sum_plantedAtomMatrix]

/-- Under nonvanishing weights $w_i \ne 0$, `symmSquareIso` maps the span of the diagonal
symmetric squares $(w_i \tilde{z}_i^{\otimes d}) \vee (w_i \tilde{z}_i^{\otimes d})$ onto the span
of `{plantedAtomMatrix d (z i)}`. -/
theorem map_symmSquareIso_span_diag_paramToRankOneTuple {n d s : ℕ}
    {p : Fin s → ℝ × (Fin n → ℝ)} (hw : ∀ i : Fin s, (p i).1 ≠ 0) :
    Submodule.map (symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun).toLinearMap
      (Submodule.span ℝ (Set.range fun i : Fin s ↦
        symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p i))) =
    Submodule.span ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (p i).2) := by
  rw [Submodule.map_span, ← Set.range_comp]
  have hcomp : ((symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun).toLinearMap ∘
      fun i : Fin s ↦ symmSquareProd (paramToRankOneTuple n d s p i)
        (paramToRankOneTuple n d s p i)) =
      fun i : Fin s ↦ ((p i).1 ^ 2) • plantedAtomMatrix d (p i).2 := by
    funext i
    rw [Function.comp_apply, LinearEquiv.coe_coe, paramToRankOneTuple_apply,
      symmSquareIso_symmSquareProd_prependOne_self]
  rw [hcomp]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    have hsq_ne : (p i).1 ^ 2 ≠ 0 := pow_ne_zero 2 (hw i)
    have hmem := Submodule.smul_mem
      (Submodule.span ℝ (Set.range fun j : Fin s ↦ ((p j).1 ^ 2) • plantedAtomMatrix d (p j).2))
      (((p i).1 ^ 2)⁻¹) (Submodule.subset_span ⟨i, rfl⟩)
    rwa [inv_smul_smul₀ hsq_ne] at hmem

private noncomputable def symmPairBasisElem {s : ℕ} (i j : Fin s) :
    Matrix.SymmFrobenius (Fin s) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun k l ↦ (2⁻¹ : ℝ) *
      ((if k = i then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0) +
       (if k = j then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0)))
    (by ext k l; simp only [Matrix.transpose_apply, Matrix.of_apply]; ring)

@[simp]
private lemma toMatrix_symmPairBasisElem_apply {s : ℕ} (i j k l : Fin s) :
    (symmPairBasisElem i j).toMatrix k l =
      (2⁻¹ : ℝ) * ((if k = i then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0) +
        (if k = j then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0)) := rfl

private lemma quadForm_ite_pair {s : ℕ} (u v : Fin s → ℝ) (i j : Fin s) :
    (∑ l : Fin s, (∑ k : Fin s, u k *
      ((if k = i then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0) +
       (if k = j then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0))) * v l) =
    u i * v j + u j * v i := by
  have h1 (a b : Fin s) :
      (∑ l : Fin s, (∑ k : Fin s, u k * (if k = a then (1 : ℝ) else 0)) *
        ((if l = b then (1 : ℝ) else 0) * v l)) = u a * v b := by simp
  calc _ = (∑ l, (∑ k, u k * (if k = i then 1 else 0)) * ((if l = j then 1 else 0) * v l)) +
           (∑ l, (∑ k, u k * (if k = j then 1 else 0)) * ((if l = i then 1 else 0) * v l)) := by
         rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
         simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
         exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = u i * v j + u j * v i := by rw [h1 i j, h1 j i]

-- Source: \eqref{eq:sim:minface-proof-VdWC}
/-- Under nonvanishing weights $w_i \ne 0$, `symmSquareIso` maps the span of all upper-triangular
symmetric products $(w_i \tilde{z}_i^{\otimes d}) \vee (w_j \tilde{z}_j^{\otimes d})$ ($i \le j$)
onto `LinearMap.range (congSymm (vandermondeMomentMatrix n d s (fun i ↦ (p i).2)))`. -/
theorem map_symmSquareIso_span_le_paramToRankOneTuple {n d s : ℕ}
    {p : Fin s → ℝ × (Fin n → ℝ)} (hw : ∀ i : Fin s, (p i).1 ≠ 0) :
    Submodule.map (symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun).toLinearMap
      (Submodule.span ℝ {t | ∃ i j : Fin s, i ≤ j ∧
        t = symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p j)}) =
    LinearMap.range (congSymm (vandermondeMomentMatrix n d s (fun i ↦ (p i).2))) := by
  let ψL := (symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun).toLinearMap
  let V := vandermondeMomentMatrix n d s (fun i ↦ (p i).2)
  have hbasis_img (i j : Fin s) :
      congSymm V (((p i).1 * (p j).1) • symmPairBasisElem i j) =
        ψL (symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p j)) := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    refine Matrix.ext fun α β ↦ ?_
    change (congSymm V (((p i).1 * (p j).1) • symmPairBasisElem i j)).toMatrix α β =
      (symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun
        (symmSquareProd (paramToRankOneTuple n d s p i)
          (paramToRankOneTuple n d s p j))).toMatrix α β
    rw [map_smul (congSymm V), map_smul Matrix.SymmFrobenius.toMatrix, Matrix.smul_apply,
      toMatrix_congSymm, paramToRankOneTuple_apply, paramToRankOneTuple_apply,
      toMatrix_symmSquareIso_symmSquareProd_pureSymmTensor]
    simp only [Matrix.mul_apply, Matrix.smul_apply, toMatrix_symmPairBasisElem_apply,
      Matrix.add_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hpull :
        (∑ l : Fin s, (∑ k : Fin s, V α k * (2⁻¹ *
          ((if k = i then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0) +
           (if k = j then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0)))) * V β l) =
        2⁻¹ * (∑ l : Fin s, (∑ k : Fin s, V α k *
          ((if k = i then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0) +
           (if k = j then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0))) * V β l) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpull, quadForm_ite_pair (fun k ↦ V α k) (fun l ↦ V β l) i j]
    simp only [V, vandermondeMomentMatrix_apply]
    ring
  rw [Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨t, ⟨i, j, _, rfl⟩, rfl⟩; exact ⟨_, hbasis_img i j⟩
  · rintro _ ⟨C, rfl⟩
    let t := ∑ i : Fin s, ∑ j : Fin s,
      (C.toMatrix i j * ((p i).1 * (p j).1)⁻¹) •
        symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p j)
    have ht_mem : ψL t ∈ Submodule.span ℝ (ψL '' {u | ∃ i j : Fin s, i ≤ j ∧
        u = symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p j)}) := by
      dsimp only [t]; rw [map_sum ψL]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_sum ψL]; refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul ψL]; refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rcases le_total i j with hij | hji
      · exact ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩
      · exact ⟨_, ⟨j, i, hji, rfl⟩, congrArg ψL (symmSquareProd_comm _ _)⟩
    suffices hEq : ψL t = congSymm V C from hEq ▸ ht_mem
    dsimp only [t]; rw [map_sum ψL]
    simp_rw [map_sum ψL, map_smul ψL, ← hbasis_img, ← map_smul (congSymm V),
      ← map_sum (congSymm V)]
    congr 1; apply Matrix.SymmFrobenius.toMatrix_injective
    refine Matrix.ext fun k l ↦ ?_
    rw [map_sum Matrix.SymmFrobenius.toMatrix, Matrix.sum_apply]
    simp_rw [map_sum Matrix.SymmFrobenius.toMatrix, map_smul Matrix.SymmFrobenius.toMatrix,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, toMatrix_symmPairBasisElem_apply]
    have hcancel (i j : Fin s) :
        C.toMatrix i j * ((p i).1 * (p j).1)⁻¹ * (((p i).1 * (p j).1) * (2⁻¹ *
          ((if k = i then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0) +
           (if k = j then (1 : ℝ) else 0) * (if l = i then (1 : ℝ) else 0)))) =
        (2⁻¹ : ℝ) *
          (C.toMatrix i j * ((if k = i then (1 : ℝ) else 0) * (if l = j then (1 : ℝ) else 0)) +
           C.toMatrix i j * ((if l = i then (1 : ℝ) else 0) *
             (if k = j then (1 : ℝ) else 0))) := by
      rw [mul_assoc (C.toMatrix i j), inv_mul_cancel_left₀ (mul_ne_zero (hw i) (hw j))]; ring
    have hsingle (a b : Fin s) :
        (∑ i : Fin s, ∑ j : Fin s, C.toMatrix i j *
          ((if a = i then (1 : ℝ) else 0) * (if b = j then (1 : ℝ) else 0))) =
        C.toMatrix a b := by simp
    simp_rw [hcancel, ← Finset.mul_sum, Finset.sum_add_distrib, hsingle,
      C.toMatrix_apply_comm l k]
    ring

/-- Inhomogeneous bounded-degree monomial vectors $\{m_d(z) \mid z \in \mathbb{R}^n\}$ span
$\mathbb{R}^{\mathbb{N}_{\le d}^n}$. -/
theorem span_range_inhomogMonomialVec_eq_top (n d : ℕ) :
    Submodule.span ℝ (Set.range (inhomogMonomialVec (n := n) d)) = ⊤ := by
  by_contra hne
  let K := Submodule.span ℝ (Set.range (inhomogMonomialVec (n := n) d))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : BoundedMultiIndex n d → ℝ, v₀ ∉ K := by
    by_contra! hall; exact hne (eq_top_iff.mpr fun v _ ↦ hall v)
  have hq_ne : K.mkQ v₀ ≠ 0 := fun h0 ↦ hv₀ ((Submodule.Quotient.mk_eq_zero K).mp h0)
  let bQ := Module.Basis.ofVectorSpace ℝ ((BoundedMultiIndex n d → ℝ) ⧸ K)
  obtain ⟨j, hj⟩ : ∃ j, bQ.repr (K.mkQ v₀) j ≠ 0 := by
    by_contra! hall
    exact hq_ne (bQ.repr.injective (Finsupp.ext fun k ↦ by rw [hall k, map_zero]; rfl))
  let ℓ : Module.Dual ℝ (BoundedMultiIndex n d → ℝ) := (bQ.coord j).comp K.mkQ
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ hj (LinearMap.congr_fun h0 v₀)
  have hℓ_van : ∀ z : Fin n → ℝ, ℓ (inhomogMonomialVec d z) = 0 := fun z ↦ by
    have hzK : K.mkQ (inhomogMonomialVec d z) = 0 :=
      (Submodule.Quotient.mk_eq_zero K).mpr (Submodule.subset_span ⟨z, rfl⟩)
    rw [LinearMap.comp_apply, hzK, map_zero]
  let c : BoundedMultiIndex n d → ℝ :=
    fun α ↦ ℓ (Pi.single (M := fun _ : BoundedMultiIndex n d ↦ ℝ) α 1)
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ α : BoundedMultiIndex n d, monomial (Finsupp.equivFunOnFinite.symm α.1) (c α)
  have hP_eval (z : Fin n → ℝ) : eval z P = 0 := by
    have hv : inhomogMonomialVec d z =
        ∑ α : BoundedMultiIndex n d,
          inhomogMonomialVec d z α • Pi.single (M := fun _ ↦ ℝ) α 1 := by
      ext β; simp [Pi.single_apply]
    have h0 := hℓ_van z; rw [hv, map_sum] at h0; dsimp only [P]; rw [map_sum, ← h0]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmon : monomial (Finsupp.equivFunOnFinite.symm α.1) (c α) =
        C (c α) * monomial (Finsupp.equivFunOnFinite.symm α.1) 1 := by rw [C_mul_monomial, mul_one]
    rw [hmon, map_mul, eval_C, eval_monomial_eq_multiPower, map_smul, smul_eq_mul,
      inhomogMonomialVec_apply, mul_comm]
  have hP_zero : P = 0 := MvPolynomial.funext fun z ↦ by rw [hP_eval z, map_zero]
  have hc_zero (α : BoundedMultiIndex n d) : c α = 0 := by
    have hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm α.1) = 0 := by
      rw [hP_zero]; simp
    dsimp only [P] at hcoeff; rw [coeff_sum, Finset.sum_eq_single α] at hcoeff
    · simpa [coeff_monomial] using hcoeff
    · intro β _ hβα
      have hne_fs : Finsupp.equivFunOnFinite.symm β.1 ≠ Finsupp.equivFunOnFinite.symm α.1 :=
        fun h ↦ hβα (BoundedMultiIndex.ext (Finsupp.equivFunOnFinite.symm.injective h))
      simp [coeff_monomial, hne_fs]
    · intro hα; exact False.elim (hα (Finset.mem_univ α))
  refine hℓ_ne (LinearMap.ext fun v ↦ ?_)
  have hv : v = ∑ α : BoundedMultiIndex n d, v α • Pi.single (M := fun _ ↦ ℝ) α 1 := by
    ext β; simp [Pi.single_apply]
  rw [hv, map_sum]
  exact Finset.sum_eq_zero fun α _ ↦ by
    rw [map_smul, smul_eq_mul, show ℓ _ = c α from rfl, hc_zero α, mul_zero]

/-- Planted homogeneous monomial vectors $\{v_d([1; z]) \mid z \in \mathbb{R}^n\}$ span
$\mathbb{R}^{\mathbb{N}_d^{n+1}}$. -/
theorem span_range_homogMonomialVec_prependOne_eq_top (n d : ℕ) :
    Submodule.span ℝ (Set.range fun z : Fin n → ℝ ↦ homogMonomialVec d (prependOne z)) = ⊤ := by
  let e : (BoundedMultiIndex n d → ℝ) ≃ₗ[ℝ] (HomogeneousIndex (n + 1) d → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ homogenizeIndex.symm
  have hpt (z : Fin n → ℝ) : homogMonomialVec d (prependOne z) = e (inhomogMonomialVec d z) := by
    ext α
    change homogMonomialVec d (prependOne z) α = inhomogMonomialVec d z (homogenizeIndex.symm α)
    simpa only [Equiv.apply_symm_apply] using
      homogMonomialVec_prependOne d z (homogenizeIndex.symm α)
  have himg : (Set.range fun z : Fin n → ℝ ↦ homogMonomialVec d (prependOne z)) =
      e.toLinearMap '' Set.range (inhomogMonomialVec (n := n) d) := by ext v; simp [hpt]
  rw [himg, ← Submodule.map_span, span_range_inhomogMonomialVec_eq_top, Submodule.map_top,
    LinearMap.range_eq_top]
  exact e.surjective

-- Source: \eqref{eq:sim:minface-proof-VdZ}
/-- Generic full column rank of the Vandermonde moment matrix: whenever
$s \le \binom{n + d}{d}$, for generically chosen
$\{(w_i, z_i)\}_{i=1}^s \in (\mathbb{R} \times \mathbb{R}^n)^s$,
`vandermondeMomentMatrix n d s (fun i ↦ (p i).2)` has injective `mulVecLin`. -/
theorem holdsGenericallyOn_injective_vandermondeMomentMatrix {n d s : ℕ}
    (hs : s ≤ Nat.choose (n + d) d) :
    HoldsGenericallyOn Set.univ (fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      Function.Injective (vandermondeMomentMatrix n d s (fun i ↦ (p i).2)).mulVecLin) := by
  obtain ⟨κ₁, zIdx, _, hspan₁, hli₁⟩ :=
    exists_linearIndependent' ℝ (fun z : Fin n → ℝ ↦ homogMonomialVec d (prependOne z))
  rw [span_range_homogMonomialVec_prependOne_eq_top] at hspan₁
  let bCol : Module.Basis κ₁ ℝ (HomogeneousIndex (n + 1) d → ℝ) :=
    Module.Basis.span hli₁ |>.map (LinearEquiv.ofTop _ hspan₁)
  let _ : Fintype κ₁ := FiniteDimensional.fintypeBasisIndex bCol
  have hcard₁ : Fintype.card κ₁ = Nat.choose (n + d) d := by
    have hfr := Module.finrank_eq_card_basis bCol
    rw [Module.finrank_pi, card_homogeneousIndex_succ] at hfr; exact hfr.symm
  let colEmb : Fin s ↪ κ₁ :=
    (Fin.castLEEmb (hs.trans hcard₁.symm.le)).trans (Fintype.equivFin κ₁).symm.toEmbedding
  let z₀ : Fin s → Fin n → ℝ := fun i ↦ zIdx (colEmb i)
  have hli_cols : LinearIndependent ℝ (fun i : Fin s ↦ homogMonomialVec d (prependOne (z₀ i))) :=
    hli₁.comp colEmb colEmb.injective
  let V₀ := vandermondeMomentMatrix n d s z₀
  have hV₀_inj : Function.Injective V₀.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hcomb : ∑ i : Fin s, v i • homogMonomialVec d (prependOne (z₀ i)) = 0 := by
      ext α
      simpa [Finset.sum_apply, Matrix.mulVec, dotProduct, V₀, vandermondeMomentMatrix_apply,
        mul_comm] using congrFun hv α
    exact funext (Fintype.linearIndependent_iff.mp hli_cols v hcomb)
  have hVtV_inj : Function.Injective (V₀ᵀ * V₀).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hu
    have hdot : dotProduct (V₀.mulVec u) (V₀.mulVec u) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu, zero_dotProduct]
    exact hV₀_inj (by simpa only [Matrix.mulVecLin_apply, map_zero] using
      dotProduct_self_eq_zero.mp hdot)
  have hrow_span : Submodule.span ℝ (Set.range V₀.row) = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hVtV_inj) y
    let x := V₀.mulVec u
    have hyx : ∑ α : HomogeneousIndex (n + 1) d, x α • V₀.row α = y := by
      ext i; have hi := congrFun hu i
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hi
      rw [← hi, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun α _ ↦ mul_comm (x α) (V₀ α i)
    rw [← hyx]
    exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  obtain ⟨κ₂, rIdx, _, hspan₂, hli₂⟩ := exists_linearIndependent' ℝ V₀.row
  rw [hrow_span] at hspan₂
  let bRow : Module.Basis κ₂ ℝ (Fin s → ℝ) :=
    Module.Basis.span hli₂ |>.map (LinearEquiv.ofTop _ hspan₂)
  let _ : Fintype κ₂ := FiniteDimensional.fintypeBasisIndex bRow
  have hcard₂ : Fintype.card κ₂ = s := by
    have hfr := Module.finrank_eq_card_basis bRow; rw [Module.finrank_fin_fun] at hfr
    exact hfr.symm
  let rowEquiv : Fin s ≃ κ₂ := (Fintype.equivFinOfCardEq hcard₂).symm
  let r : Fin s → HomogeneousIndex (n + 1) d := rIdx ∘ rowEquiv
  let M : (Fin s → ℝ × (Fin n → ℝ)) → Matrix (Fin s) (Fin s) ℝ :=
    fun p ↦ (vandermondeMomentMatrix n d s (fun i ↦ (p i).2)).submatrix r id
  have hM₀_det : (M (fun i ↦ (0, z₀ i))).det ≠ 0 := by
    have hli_M₀ : LinearIndependent ℝ (M (fun i ↦ (0, z₀ i))).row := by
      have hrow_eq : (M (fun i ↦ (0, z₀ i))).row = (V₀.row ∘ rIdx) ∘ rowEquiv := by ext k i; rfl
      rw [hrow_eq]; exact hli₂.comp rowEquiv rowEquiv.injective
    have hunit : IsUnit (M (fun i ↦ (0, z₀ i))) := Matrix.linearIndependent_row_iff_isUnit.mp hli_M₀
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hdet_poly : IsPolynomialMap (fun p : Fin s → ℝ × (Fin n → ℝ) ↦ (M p).det) := by
    have hentry (k l : Fin s) :
        IsPolynomialMap (fun p : Fin s → ℝ × (Fin n → ℝ) ↦ M p k l) := by
      have heq : (fun p : Fin s → ℝ × (Fin n → ℝ) ↦ M p k l) =
          fun p ↦ ∏ m : Fin (n + 1), prependOne (p l).2 m ^ ((r k).1 m) := by
        funext p; simp [M, vandermondeMomentMatrix_apply, homogMonomialVec_apply, multiPower_def]
      rw [heq]; refine isPolynomialMap_finset_prod Finset.univ fun m _ ↦ ?_
      let proj_l : (Fin s → ℝ × (Fin n → ℝ)) →ₗ[ℝ] ℝ × (Fin n → ℝ) :=
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ × (Fin n → ℝ)) l
      let proj_m : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) m
      have hcoord : IsPolynomialMap (fun p : Fin s → ℝ × (Fin n → ℝ) ↦ prependOne (p l).2 m) :=
        (LinearMap.isPolynomialMap proj_m).comp
          ((isPolynomialMap_prependOne n).comp
            (isPolynomialMap_snd.comp (LinearMap.isPolynomialMap proj_l)))
      have hpow : ∀ q : ℕ, IsPolynomialMap
          (fun p : Fin s → ℝ × (Fin n → ℝ) ↦ prependOne (p l).2 m ^ q) := by
        intro q; induction q with
        | zero => simp only [pow_zero]; exact isPolynomialMap_const (1 : ℝ)
        | succ q ih => simpa only [pow_succ] using ih.mul hcoord
      exact hpow ((r k).1 m)
    have hdet_eq : (fun p : Fin s → ℝ × (Fin n → ℝ) ↦ (M p).det) =
        fun p ↦ ∑ σ : Equiv.Perm (Fin s),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ k : Fin s, M p (σ k) k := by
      funext p; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    exact IsPolynomialMap.sum Finset.univ fun σ _ ↦
      (isPolynomialMap_const _).smul (isPolynomialMap_finset_prod Finset.univ fun k _ ↦
        hentry (σ k) k)
  refine (holdsGenericallyOn_univ_of_isPolynomialMap_ne_zero hdet_poly
    ⟨fun i ↦ (0, z₀ i), hM₀_det⟩).mono fun p _ hp_det v₁ v₂ hv ↦ ?_
  have hunit : IsUnit (M p) :=
    (Matrix.isUnit_iff_isUnit_det (M p)).mpr (isUnit_iff_ne_zero.mpr hp_det)
  have hinj_sub : Function.Injective (M p).mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  refine hinj_sub (funext fun k ↦ ?_)
  simpa [M, Matrix.mulVec, dotProduct, Matrix.mulVecLin_apply] using congrFun hv (r k)

end VandermondeMomentMatrix

end Papers.arxiv_2605_06854
