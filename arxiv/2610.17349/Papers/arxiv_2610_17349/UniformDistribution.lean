module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Dundulis, Ramūnas Garunkštis,
   Antanas Laurinčikas, Raivydas Šimėnas, "Higher derivatives of the Gram function",
   arXiv:2610.17349, https://arxiv.org/abs/2610.17349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Distribution Modulo One and Kuipers–Niederreiter Criteria

This module formalizes uniform distribution modulo one for real sequences (`IsUDModOne`) and
continuous uniform distribution modulo one for measurable real functions (`IsCUDModOne`), together
with the Weyl, van der Corput, Fejér, higher-derivative, and almost-everywhere shift/dilation
criteria from Kuipers and Niederreiter (*Uniform Distribution of Sequences*, Chapter 1,
Theorems 2.5, 3.1, 3.5, and 9.6) invoked in the proofs of Theorem 4 (`thm:gramunifdist`) and
Corollary 5 (`prop:gramcontunifdist`) of Dundulis, Garunkštis, Laurinčikas, and Šimėnas
(`arXiv:2610.17349`).

## Main declarations

- `Papers.arxiv_2610_17349.IsUDModOne`, `Papers.arxiv_2610_17349.IsCUDModOne`:
  definitions of discrete and continuous uniform distribution modulo one.
- `Papers.arxiv_2610_17349.HasWeylLimit`, `Papers.arxiv_2610_17349.HasCWeylLimit`:
  vanishing of nontrivial Weyl exponential averages.
- `Papers.arxiv_2610_17349.isUDModOne_of_weyl`, `Papers.arxiv_2610_17349.weyl_of_isUDModOne`,
  `Papers.arxiv_2610_17349.isCUDModOne_of_weyl`: Weyl's criteria.
- `Papers.arxiv_2610_17349.weyl_of_diff`, `Papers.arxiv_2610_17349.isUDModOne_of_diff`:
  van der Corput's difference theorem (Kuipers–Niederreiter, Ch. 1, Theorem 3.1).
- `Papers.arxiv_2610_17349.weyl_of_deriv_tendsto_zero`,
  `Papers.arxiv_2610_17349.isUDModOne_of_deriv_tendsto_zero`:
  Fejér's theorem (Kuipers–Niederreiter, Ch. 1, Theorem 2.5).
- `Papers.arxiv_2610_17349.isUDModOne_of_iteratedDeriv`:
  higher-order derivative criterion (Kuipers–Niederreiter, Ch. 1, Theorem 3.5).
- `Papers.arxiv_2610_17349.isCUDModOne_of_ae_shift_and_dilate`:
  continuous uniform distribution from almost-everywhere shifts and dilations
  (Kuipers–Niederreiter, Ch. 1, Theorem 9.6).

## Source correspondence

Compiled source `gramderivatives.tex` (`arXiv:2610.17349`):
- Section 1 (`thm:gramunifdist`, `prop:gramcontunifdist`, lines 205–214): statements of discrete and
  continuous uniform distribution modulo one for $t_k^n$ and $t_u^n$.
- Section 3 (`Proof of Theorem \ref{thm:gramunifdist}`, lines 390–426): Kuipers–Niederreiter
  Ch. 1, Theorem 3.5.
- Section 3 (`Proof of Corollary \ref{prop:gramcontunifdist}`, lines 428–430): Kuipers–Niederreiter
  Ch. 1, Theorem 9.6.
- Section 4 (`Using AI and Lean`, lines 434–435): uniform distribution theory files.
-/

open Asymptotics Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2610_17349

@[expose] public section

/-! ### Definitions of uniform distribution modulo one -/

/-- A real sequence `x : ℕ → ℝ` is uniformly distributed modulo one if for every subinterval
`[a, b) ⊆ [0, 1]`, the asymptotic frequency of `k ∈ {1, ..., N}` with `Int.fract (x k) ∈ [a, b)`
equals `b - a`. -/
def IsUDModOne (x : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun k ↦ Int.fract (x k) ∈ Set.Ico a b).card : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds (b - a))

/-- A real function `f : ℝ → ℝ` is continuously uniformly distributed modulo one if for every
subinterval `[a, b) ⊆ [0, 1]`, the normalized Lebesgue measure of
`{t ∈ (0, T] | fract(f t) ∈ [a, b)}` tends to `b - a` as `T → +∞`. -/
def IsCUDModOne (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Filter.Tendsto
      (fun T : ℝ ↦
        (MeasureTheory.volume
          (Set.Ioc (0 : ℝ) T ∩ {t : ℝ | Int.fract (f t) ∈ Set.Ico a b})).toReal / T)
      Filter.atTop (nhds (b - a))

/-- The Weyl exponential sum condition for a real sequence `x : ℕ → ℝ`: for every nonzero integer
`h`, the Cesàro averages of `exp(2π i h x_k)` converge to `0`. -/
def HasWeylLimit (x : ℕ → ℝ) : Prop :=
  ∀ h : ℤ, h ≠ 0 →
    Filter.Tendsto
      (fun N : ℕ ↦
        (1 / (N : ℝ)) *
          ∑ k ∈ Finset.Icc 1 N,
            Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * (x k : ℝ)))
      Filter.atTop (nhds 0)

/-- The continuous Weyl exponential integral condition for a real function `f : ℝ → ℝ`: for every
nonzero integer `h`, `(1 / T) ∫_0^T exp(2π i h f(t)) dt → 0` as `T → +∞`. -/
def HasCWeylLimit (f : ℝ → ℝ) : Prop :=
  ∀ h : ℤ, h ≠ 0 →
    Filter.Tendsto
      (fun T : ℝ ↦
        (1 / T) *
          ∫ t in (0 : ℝ)..T,
            Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * (f t : ℝ)))
      Filter.atTop (nhds 0)

/-! ### Exponential character and summation helpers -/

/-- The additive character $y \mapsto \exp(2\pi i h y)$ on $\mathbb{R}$. -/
noncomputable def weylChar (h : ℤ) (y : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * (y : ℝ))

/-- Definitional formula for `weylChar`. -/
theorem weylChar_def (h : ℤ) (y : ℝ) :
    weylChar h y = Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * (y : ℝ)) := rfl

/-- Unit modulus of `weylChar`. -/
theorem norm_weylChar (h : ℤ) (y : ℝ) : ‖weylChar h y‖ = 1 := by
  have harg : (2 * Real.pi * Complex.I * (h : ℝ) * (y : ℝ) : ℂ) =
      ((2 * Real.pi * (h : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [weylChar_def, harg, Complex.norm_exp_ofReal_mul_I]

private lemma weylChar_fract (h : ℤ) (y : ℝ) : weylChar h (Int.fract y) = weylChar h y := by
  have hper : weylChar h (y - (⌊y⌋ : ℝ)) = weylChar h y := by
    rw [weylChar_def, weylChar_def]
    have hsplit : (2 * Real.pi * Complex.I * (h : ℝ) * ((y - (⌊y⌋ : ℝ) : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I * (h : ℝ) * (y : ℝ) +
          ((-h * ⌊y⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact hper

private lemma norm_exp_I_mul_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have hg : ∀ t ∈ Set.uIcc θ₂ θ₁, HasDerivAt g (Complex.I * g t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) (Complex.I * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ)) * (Complex.I * 1)) t :=
      (Complex.hasDerivAt_exp (Complex.I * (t : ℂ))).comp t h1
    convert h2 using 1; ring
  have hbound : ∀ t ∈ Set.uIcc θ₂ θ₁, ‖Complex.I * g t‖ ≤ 1 := fun t _ ↦ by
    have hcomm : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
    rw [norm_mul, Complex.norm_I, one_mul]; simp [g, hcomm, Complex.norm_exp_ofReal_mul_I]
  simpa [g, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hg t ht).hasDerivWithinAt) hbound (convex_uIcc θ₂ θ₁)
    Set.left_mem_uIcc Set.right_mem_uIcc

/-- Lipschitz bound for `weylChar h` in its real argument. -/
theorem norm_weylChar_sub_le (h : ℤ) (y₁ y₂ : ℝ) :
    ‖weylChar h y₁ - weylChar h y₂‖ ≤ 2 * Real.pi * |(h : ℝ)| * |y₁ - y₂| := by
  have h1 : 2 * Real.pi * Complex.I * (h : ℝ) * (y₁ : ℝ) =
      Complex.I * ((2 * Real.pi * (h : ℝ) * y₁ : ℝ) : ℂ) := by push_cast; ring
  have h2 : 2 * Real.pi * Complex.I * (h : ℝ) * (y₂ : ℝ) =
      Complex.I * ((2 * Real.pi * (h : ℝ) * y₂ : ℝ) : ℂ) := by push_cast; ring
  rw [weylChar_def, weylChar_def, h1, h2]
  refine (norm_exp_I_mul_sub_le _ _).trans_eq ?_
  have hfac : 2 * Real.pi * (h : ℝ) * y₁ - 2 * Real.pi * (h : ℝ) * y₂ =
      (2 * Real.pi * (h : ℝ)) * (y₁ - y₂) := by ring
  rw [hfac, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]

/-- Split `Finset.Icc K (M + 1)` at the right endpoint. -/
theorem Icc_insert_right {K M : ℕ} (hKM : K ≤ M + 1) :
    Finset.Icc K (M + 1) = insert (M + 1) (Finset.Icc K M) := by
  ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Telescoping sum of forward differences over `Finset.Icc K N`. -/
theorem sum_Icc_sub_succ (u : ℕ → ℝ) {K N : ℕ} (hKN : K ≤ N) :
    ∑ k ∈ Finset.Icc K N, (u (k + 1) - u k) = u (N + 1) - u K := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ M hKM ih =>
    rw [Icc_insert_right (by omega), Finset.sum_insert (by simp), ih]; ring

/-- Abel summation by parts over `Finset.Icc K N` for `1 ≤ K`. -/
theorem abel_sum_Icc (d E : ℕ → ℂ) {K N : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∑ k ∈ Finset.Icc K N, d k * (E (k + 1) - E k) =
      d N * E (N + 1) - d K * E K +
        ∑ k ∈ Finset.Icc K (N - 1), (d k - d (k + 1)) * E (k + 1) := by
  induction N, hKN using Nat.le_induction with
  | base =>
    have hemp : Finset.Icc K (K - 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp [hemp]; ring
  | succ M hKM ih =>
    have hM1 : M - 1 + 1 = M := by omega
    rw [Icc_insert_right (by omega), Finset.sum_insert (by simp), ih, Nat.add_sub_cancel,
      ← hM1, Icc_insert_right (by omega), Finset.sum_insert (by simp), hM1]
    ring

/-! ### Weyl's criteria for sequences and functions -/

private instance fact_zero_lt_one : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma integral_haarAddCircle_fourier (h : ℤ) :
    (∫ z : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) h z ∂AddCircle.haarAddCircle) =
      if h = 0 then 1 else 0 := by
  have h0 : fourierCoeff (T := (1 : ℝ)) (fourier (T := (1 : ℝ)) h) 0 =
      ∫ z : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) h z ∂AddCircle.haarAddCircle := by
    simp [fourierCoeff]
  rw [← h0, fourierCoeff_fourier]
  by_cases hh : h = 0
  · subst hh; simp
  · simp [hh, eq_comm]

private lemma tendsto_functional_of_fourier {ι : Type*} {l : Filter ι}
    (L : ι → C(AddCircle (1 : ℝ), ℂ) → ℂ)
    (hzero : ∀ᶠ i in l, L i 0 = 0)
    (hadd : ∀ f g, ∀ᶠ i in l, L i (f + g) = L i f + L i g)
    (hsmul : ∀ (c : ℂ) f, ∀ᶠ i in l, L i (c • f) = c * L i f)
    (hbound : ∀ f, ∀ᶠ i in l, ‖L i f‖ ≤ ‖f‖)
    (hfourier : ∀ h : ℤ, Filter.Tendsto (fun i ↦ L i (fourier (T := (1 : ℝ)) h)) l
      (nhds (∫ z : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) h z ∂AddCircle.haarAddCircle)))
    (g : C(AddCircle (1 : ℝ), ℂ)) :
    Filter.Tendsto (fun i ↦ L i g) l
      (nhds (∫ z : AddCircle (1 : ℝ), g z ∂AddCircle.haarAddCircle)) := by
  let S : Submodule ℂ C(AddCircle (1 : ℝ), ℂ) :=
    { carrier := {f | Filter.Tendsto (fun i ↦ L i f) l
        (nhds (∫ z : AddCircle (1 : ℝ), f z ∂AddCircle.haarAddCircle))}
      zero_mem' := by
        simpa using (tendsto_const_nhds (x := (0 : ℂ))).congr' (hzero.mono fun _ h ↦ h.symm)
      add_mem' := fun {f₁ f₂} hf₁ hf₂ ↦ by
        change Filter.Tendsto (fun i ↦ L i (f₁ + f₂)) l
          (nhds (∫ z : AddCircle (1 : ℝ), (f₁ + f₂) z ∂AddCircle.haarAddCircle))
        have hint : (∫ z : AddCircle (1 : ℝ), (f₁ + f₂) z ∂AddCircle.haarAddCircle) =
            (∫ z, f₁ z ∂AddCircle.haarAddCircle) + ∫ z, f₂ z ∂AddCircle.haarAddCircle :=
          integral_add
            (f₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (f₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        rw [hint]
        exact (hf₁.add hf₂).congr' ((hadd f₁ f₂).mono fun _ h ↦ h.symm)
      smul_mem' := fun c {f} hf ↦ by
        change Filter.Tendsto (fun i ↦ L i (c • f)) l
          (nhds (∫ z : AddCircle (1 : ℝ), (c • f) z ∂AddCircle.haarAddCircle))
        have hint : (∫ z : AddCircle (1 : ℝ), (c • f) z ∂AddCircle.haarAddCircle) =
            c * ∫ z, f z ∂AddCircle.haarAddCircle := by
          simpa [smul_eq_mul] using
            integral_const_mul c (fun z : AddCircle (1 : ℝ) ↦ f z) (μ := AddCircle.haarAddCircle)
        rw [hint]
        exact (hf.const_mul c).congr' ((hsmul c f).mono fun _ h ↦ h.symm) }
  have hspan : Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) ≤ S := by
    rw [Submodule.span_le]; rintro _ ⟨h, rfl⟩; exact hfourier h
  have hclosed : IsClosed (S : Set C(AddCircle (1 : ℝ), ℂ)) := by
    refine isClosed_of_closure_subset fun f hf ↦ ?_
    rw [Metric.mem_closure_iff] at hf
    change Filter.Tendsto (fun i ↦ L i f) l
      (nhds (∫ z : AddCircle (1 : ℝ), f z ∂AddCircle.haarAddCircle))
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨p, hpS, hfp⟩ := hf (ε / 3) (by positivity)
    rw [dist_comm, dist_eq_norm, norm_sub_rev] at hfp
    have h2 : dist (∫ z : AddCircle (1 : ℝ), p z ∂AddCircle.haarAddCircle)
        (∫ z : AddCircle (1 : ℝ), f z ∂AddCircle.haarAddCircle) ≤ ‖f - p‖ := by
      rw [dist_eq_norm, norm_sub_rev, ← integral_sub
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
          (ae_of_all _ fun z ↦ ContinuousMap.norm_coe_le_norm (f - p) z)).trans_eq (by simp))
    filter_upwards [hadd f (-p), hsmul (-1 : ℂ) p, hbound (f - p),
      Metric.tendsto_nhds.mp hpS (ε / 3) (by positivity)] with i hsub_i hneg_i hb_i hp_i
    have hdiff_i : L i f - L i p = L i (f - p) := by
      have h1 : f - p = f + -p := sub_eq_add_neg f p
      have h2 : (-1 : ℂ) • p = -p := neg_one_smul ℂ p
      rw [h1, hsub_i, ← h2, hneg_i]; ring
    have h1 : dist (L i f) (L i p) ≤ ‖f - p‖ := by rw [dist_eq_norm, hdiff_i]; exact hb_i
    linarith [dist_triangle4 (L i f) (L i p)
      (∫ z : AddCircle (1 : ℝ), p z ∂AddCircle.haarAddCircle)
      (∫ z : AddCircle (1 : ℝ), f z ∂AddCircle.haarAddCircle)]
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← span_fourier_closure_eq_top (T := (1 : ℝ))]
    exact (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure_minimal
      hspan hclosed
  have hg : g ∈ S := by rw [htop]; trivial
  exact hg

private lemma tendsto_average_continuousMap_of_hasWeylLimit {x : ℕ → ℝ} (hx : HasWeylLimit x)
    (g : C(AddCircle (1 : ℝ), ℂ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, g (x k : AddCircle (1 : ℝ)))
      Filter.atTop (nhds (∫ z : AddCircle (1 : ℝ), g z ∂AddCircle.haarAddCircle)) := by
  refine tendsto_functional_of_fourier
    (fun (N : ℕ) f ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, f (x k : AddCircle (1 : ℝ)))
    (Filter.Eventually.of_forall fun _ ↦ by simp)
    (fun f₁ f₂ ↦ Filter.Eventually.of_forall fun _ ↦ by
      simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add])
    (fun c f ↦ Filter.Eventually.of_forall fun _ ↦ by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring)
    (fun f ↦ ?_) (fun h ↦ ?_) g
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_natCast]
    calc (1 / (N : ℝ)) * ‖∑ k ∈ Finset.Icc 1 N, f (x k : AddCircle (1 : ℝ))‖
      _ ≤ (1 / (N : ℝ)) * ∑ _k ∈ Finset.Icc 1 N, ‖f‖ := by
          gcongr; exact (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ ↦ ContinuousMap.norm_coe_le_norm f _)
      _ = ‖f‖ := by simp [hNpos.ne']
  · rw [integral_haarAddCircle_fourier]
    by_cases hh : h = 0
    · subst hh
      simp only [↓reduceIte, fourier_zero, Finset.sum_const, Nat.card_Icc,
        add_tsub_cancel_right, nsmul_eq_mul, mul_one, one_div]
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    · simp only [hh, ↓reduceIte]
      have heq : (fun N : ℕ ↦ (1 / (N : ℝ)) *
          ∑ k ∈ Finset.Icc 1 N, fourier (T := (1 : ℝ)) h (x k : AddCircle (1 : ℝ))) =
          (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
            Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * (x k : ℝ))) := by
        ext N; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [fourier_coe_apply, Complex.ofReal_one, div_one, Complex.ofReal_intCast]
      rw [heq]; exact hx h hh

private lemma tendsto_integral_continuousMap_of_hasCWeylLimit {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf : HasCWeylLimit f) (g : C(AddCircle (1 : ℝ), ℂ)) :
    Filter.Tendsto
      (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T, g (f t : AddCircle (1 : ℝ)))
      Filter.atTop (nhds (∫ z : AddCircle (1 : ℝ), g z ∂AddCircle.haarAddCircle)) := by
  have hcont_mk : Continuous (fun y : ℝ ↦ (y : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.continuous_mk
  have hint_g : ∀ (h : C(AddCircle (1 : ℝ), ℂ)) (T : ℝ),
      IntervalIntegrable (fun t : ℝ ↦ h (f t : AddCircle (1 : ℝ))) volume 0 T := fun h T ↦ by
    rw [intervalIntegrable_iff]
    exact Integrable.mono' (integrableOn_const (C := ‖h‖) (hs := measure_Ioc_lt_top.ne))
      (Measurable.aestronglyMeasurable
        ((h.continuous.comp hcont_mk).measurable.comp hf_meas))
      (ae_of_all _ fun t ↦ ContinuousMap.norm_coe_le_norm h _)
  refine tendsto_functional_of_fourier
    (fun (T : ℝ) h ↦ (1 / T) * ∫ t in (0 : ℝ)..T, h (f t : AddCircle (1 : ℝ)))
    (Filter.Eventually.of_forall fun _ ↦ by simp)
    (fun h₁ h₂ ↦ Filter.Eventually.of_forall fun T ↦ by
      simp only [ContinuousMap.add_apply]
      rw [intervalIntegral.integral_add (hint_g h₁ T) (hint_g h₂ T), mul_add])
    (fun c h ↦ Filter.Eventually.of_forall fun T ↦ by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]; ring)
    (fun h ↦ ?_) (fun n ↦ ?_) g
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hT.le]
    calc (1 / T) * ‖∫ t in (0 : ℝ)..T, h (f t : AddCircle (1 : ℝ))‖
      _ ≤ (1 / T) * (‖h‖ * |T - 0|) := by
          gcongr; exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
            ContinuousMap.norm_coe_le_norm h _
      _ = ‖h‖ := by rw [sub_zero, abs_of_pos hT]; field_simp [hT.ne']
  · rw [integral_haarAddCircle_fourier]
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte, fourier_zero, intervalIntegral.integral_const, sub_zero,
        Complex.real_smul, mul_one, one_div]
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne')
    · simp only [hn, ↓reduceIte]
      have heq : (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
          fourier (T := (1 : ℝ)) n (f t : AddCircle (1 : ℝ))) =
          (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
            Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * (f t : ℝ))) := by
        ext T; congr 1
        exact intervalIntegral.integral_congr fun t _ ↦ by
          rw [fourier_coe_apply, Complex.ofReal_one, div_one, Complex.ofReal_intCast]
      rw [heq]; exact hf n hn

private noncomputable def trap (u v δ s : ℝ) : ℝ :=
  max 0 (min 1 (min ((s - (u - δ)) / δ) (((v + δ) - s) / δ)))

private lemma continuous_trap (u v δ : ℝ) : Continuous (trap u v δ) := by unfold trap; fun_prop

private lemma trap_nonneg (u v δ s : ℝ) : 0 ≤ trap u v δ s := le_max_left _ _

private lemma trap_le_one (u v δ s : ℝ) : trap u v δ s ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma trap_eq_one_of_mem_Icc {u v δ s : ℝ} (hδ : 0 < δ) (hs : s ∈ Set.Icc u v) :
    trap u v δ s = 1 := by
  unfold trap
  rw [min_eq_left (le_min ((le_div_iff₀ hδ).mpr (by linarith [hs.1]))
    ((le_div_iff₀ hδ).mpr (by linarith [hs.2])))]
  exact max_eq_right zero_le_one

private lemma trap_eq_zero_of_le {u v δ s : ℝ} (hδ : 0 < δ) (hs : s ≤ u - δ) :
    trap u v δ s = 0 := by
  unfold trap
  exact max_eq_left (le_trans (min_le_right _ _)
    (le_trans (min_le_left _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)))

private lemma trap_eq_zero_of_ge {u v δ s : ℝ} (hδ : 0 < δ) (hs : v + δ ≤ s) :
    trap u v δ s = 0 := by
  unfold trap
  exact max_eq_left (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)))

private lemma integral_trap_ge {u v δ : ℝ} (hδ : 0 < δ) (h0u : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    v - u ≤ ∫ s in (0 : ℝ)..1, trap u v δ s := by
  have hc := continuous_trap u v δ
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 u) (hc.intervalIntegrable u v)
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 v) (hc.intervalIntegrable v 1)
  rw [← hadj2, ← hadj1]
  have h1 := intervalIntegral.integral_nonneg (μ := volume) h0u fun s _ ↦ trap_nonneg u v δ s
  have h3 := intervalIntegral.integral_nonneg (μ := volume) hv1 fun s _ ↦ trap_nonneg u v δ s
  have h2 : ∫ s in u..v, trap u v δ s = v - u := by
    rw [intervalIntegral.integral_congr fun s hs ↦
      trap_eq_one_of_mem_Icc hδ (Set.uIcc_of_le huv ▸ hs),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith

private lemma integral_trap_le {u v δ : ℝ} (hδ : 0 < δ) (h0u : 0 ≤ u - δ) (huv : u ≤ v)
    (hv1 : v + δ ≤ 1) :
    ∫ s in (0 : ℝ)..1, trap u v δ s ≤ (v - u) + 2 * δ := by
  have hc := continuous_trap u v δ
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (u - δ)) (hc.intervalIntegrable (u - δ) (v + δ))
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (v + δ)) (hc.intervalIntegrable (v + δ) 1)
  rw [← hadj2, ← hadj1]
  have h1 : ∫ s in (0 : ℝ)..(u - δ), trap u v δ s = 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦
      trap_eq_zero_of_le hδ (Set.uIcc_of_le h0u ▸ hs).2, intervalIntegral.integral_zero]
  have h2 : ∫ s in (u - δ)..(v + δ), trap u v δ s ≤ (v + δ) - (u - δ) := by
    have hconst : ∫ _s in (u - δ)..(v + δ), (1 : ℝ) = (v + δ) - (u - δ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by linarith)
      (hc.intervalIntegrable _ _) intervalIntegrable_const fun s _ ↦ trap_le_one u v δ s
  have h3 : ∫ s in (v + δ)..1, trap u v δ s = 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦
      trap_eq_zero_of_ge hδ (Set.uIcc_of_le hv1 ▸ hs).1, intervalIntegral.integral_zero]
  linarith

private lemma exists_periodic_lower {a b ε : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1)
    (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = φ 1 ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ s ∧ φ s ≤ (Set.Ico a b).indicator 1 s) ∧
      (b - a) - ε ≤ ∫ s in (0 : ℝ)..1, φ s := by
  by_cases hba : b - a ≤ ε
  · exact ⟨fun _ ↦ 0, continuous_const, rfl, fun s _ ↦
      ⟨le_rfl, Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s⟩, by simp; linarith⟩
  · push Not at hba
    let δ := min (ε / 4) ((b - a) / 4)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ ε / 4 := min_le_left _ _
    have hδ2 : δ ≤ (b - a) / 4 := min_le_right _ _
    refine ⟨trap (a + δ) (b - δ) (δ / 2), continuous_trap _ _ _, ?_, fun s _ ↦ ?_, ?_⟩
    · rw [trap_eq_zero_of_le (by linarith) (by linarith),
        trap_eq_zero_of_ge (by linarith) (by linarith)]
    · refine ⟨trap_nonneg _ _ _ s, ?_⟩
      by_cases hmem : s ∈ Set.Ico a b
      · rw [Set.indicator_of_mem hmem, Pi.one_apply]; exact trap_le_one _ _ _ s
      · rw [Set.indicator_of_notMem hmem]
        simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hmem
        rcases hmem with hsa | hsb
        · exact le_of_eq (trap_eq_zero_of_le (by linarith) (by linarith))
        · exact le_of_eq (trap_eq_zero_of_ge (by linarith) (by linarith))
    · have hint := integral_trap_ge (u := a + δ) (v := b - δ) (δ := δ / 2)
        (by linarith) (by linarith) (by linarith) (by linarith)
      linarith

private lemma exists_periodic_upper {a b ε : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = φ 1 ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1, (Set.Ico a b).indicator 1 s ≤ φ s ∧ φ s ≤ 1) ∧
      ∫ s in (0 : ℝ)..1, φ s ≤ (b - a) + ε := by
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb1 : b = 1
    · subst hb1
      exact ⟨fun _ ↦ 1, continuous_const, rfl,
        fun s hs ↦ ⟨by rw [Set.indicator_of_mem hs, Pi.one_apply], le_rfl⟩,
        by simp; linarith⟩
    · have hb_lt : b < 1 := lt_of_le_of_ne hb hb1
      let δ := min (ε / 4) ((1 - b) / 4)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ ≤ ε / 4 := min_le_left _ _
      have hδ2 : δ ≤ (1 - b) / 4 := min_le_right _ _
      let ψ := trap (b + δ) (1 - δ) (δ / 2)
      have hψ0 : ψ 0 = 0 := trap_eq_zero_of_le (u := b + δ) (v := 1 - δ) (δ := δ / 2)
        (by linarith) (by linarith)
      have hψ1 : ψ 1 = 0 := trap_eq_zero_of_ge (u := b + δ) (v := 1 - δ) (δ := δ / 2)
        (by linarith) (by linarith)
      refine ⟨fun s ↦ 1 - ψ s, continuous_const.sub (continuous_trap _ _ _),
        by simp [hψ0, hψ1], fun s _ ↦ ?_, ?_⟩
      · refine ⟨?_, sub_le_self 1 (trap_nonneg _ _ _ s)⟩
        dsimp only
        by_cases hmem : s ∈ Set.Ico (0 : ℝ) b
        · have hψs : ψ s = 0 := trap_eq_zero_of_le (u := b + δ) (v := 1 - δ) (δ := δ / 2)
            (by linarith) (by linarith [hmem.2])
          rw [Set.indicator_of_mem hmem, Pi.one_apply, hψs, sub_zero]
        · rw [Set.indicator_of_notMem hmem]; linarith [trap_le_one (b + δ) (1 - δ) (δ / 2) s]
      · have hint := integral_trap_ge (u := b + δ) (v := 1 - δ) (δ := δ / 2)
          (by linarith) (by linarith) (by linarith) (by linarith)
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_trap _ _ _).intervalIntegrable 0 1),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    by_cases hb1 : b = 1
    · subst hb1
      let δ := min (ε / 4) (a / 4)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ ≤ ε / 4 := min_le_left _ _
      have hδ2 : δ ≤ a / 4 := min_le_right _ _
      let ψ := trap δ (a - δ) (δ / 2)
      have hψ0 : ψ 0 = 0 := trap_eq_zero_of_le (u := δ) (v := a - δ) (δ := δ / 2)
        (by linarith) (by linarith)
      have hψ1 : ψ 1 = 0 := trap_eq_zero_of_ge (u := δ) (v := a - δ) (δ := δ / 2)
        (by linarith) (by linarith)
      refine ⟨fun s ↦ 1 - ψ s, continuous_const.sub (continuous_trap _ _ _),
        by simp [hψ0, hψ1], fun s _ ↦ ?_, ?_⟩
      · refine ⟨?_, sub_le_self 1 (trap_nonneg _ _ _ s)⟩
        dsimp only
        by_cases hmem : s ∈ Set.Ico a 1
        · have hψs : ψ s = 0 := trap_eq_zero_of_ge (u := δ) (v := a - δ) (δ := δ / 2)
            (by linarith) (by linarith [hmem.1])
          rw [Set.indicator_of_mem hmem, Pi.one_apply, hψs, sub_zero]
        · rw [Set.indicator_of_notMem hmem]; linarith [trap_le_one δ (a - δ) (δ / 2) s]
      · have hint := integral_trap_ge (u := δ) (v := a - δ) (δ := δ / 2)
          (by linarith) (by linarith) (by linarith) (by linarith)
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_trap _ _ _).intervalIntegrable 0 1),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        linarith
    · have hb_lt : b < 1 := lt_of_le_of_ne hb hb1
      let δ := min (ε / 4) (min (a / 2) ((1 - b) / 2))
      have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have hδ1 : δ ≤ ε / 4 := min_le_left _ _
      have hδ2 : δ ≤ a / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ3 : δ ≤ (1 - b) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      refine ⟨trap a b δ, continuous_trap a b δ, ?_, fun s _ ↦ ?_, ?_⟩
      · rw [trap_eq_zero_of_le hδ (by linarith), trap_eq_zero_of_ge hδ (by linarith)]
      · refine ⟨?_, trap_le_one a b δ s⟩
        by_cases hmem : s ∈ Set.Ico a b
        · rw [Set.indicator_of_mem hmem, Pi.one_apply]
          exact le_of_eq (trap_eq_one_of_mem_Icc hδ ⟨hmem.1, hmem.2.le⟩).symm
        · rw [Set.indicator_of_notMem hmem]; exact trap_nonneg a b δ s
      · have hint := integral_trap_le hδ (by linarith) hab (by linarith)
        linarith

private noncomputable def liftPeriodicCMap (φ : ℝ → ℝ) (hcont : Continuous φ) (hper : φ 0 = φ 1) :
    C(AddCircle (1 : ℝ), ℂ) where
  toFun := AddCircle.liftIco (1 : ℝ) 0 (fun s : ℝ ↦ (φ s : ℂ))
  continuous_toFun := AddCircle.liftIco_zero_continuous
    (by simp [hper]) (Complex.continuous_ofReal.comp hcont).continuousOn

private lemma liftPeriodicCMap_apply_coe {φ : ℝ → ℝ} (hcont : Continuous φ) (hper : φ 0 = φ 1)
    (y : ℝ) :
    liftPeriodicCMap φ hcont hper (y : AddCircle (1 : ℝ)) = (φ (Int.fract y) : ℂ) := by
  have hfract : Int.fract y ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
  change AddCircle.liftIco (1 : ℝ) 0 (fun s : ℝ ↦ (φ s : ℂ)) (y : AddCircle (1 : ℝ)) = _
  rw [← AddCircle.coe_fract y, AddCircle.liftIco_zero_coe_apply hfract]

private lemma integral_liftPeriodicCMap {φ : ℝ → ℝ} (hcont : Continuous φ) (hper : φ 0 = φ 1) :
    (∫ z : AddCircle (1 : ℝ), liftPeriodicCMap φ hcont hper z ∂AddCircle.haarAddCircle) =
      ((∫ s in (0 : ℝ)..1, φ s : ℝ) : ℂ) := by
  have h0 : fourierCoeff (T := (1 : ℝ)) (liftPeriodicCMap φ hcont hper) 0 =
      ∫ z : AddCircle (1 : ℝ), liftPeriodicCMap φ hcont hper z ∂AddCircle.haarAddCircle := by
    simp [fourierCoeff]
  have hcoe : (⇑(liftPeriodicCMap φ hcont hper) : AddCircle (1 : ℝ) → ℂ) =
      AddCircle.liftIco (1 : ℝ) 0 (fun s : ℝ ↦ (φ s : ℂ)) := rfl
  rw [← h0, hcoe, fourierCoeff_liftIco_eq (T := (1 : ℝ)) (a := (0 : ℝ))
    (fun s : ℝ ↦ (φ s : ℂ)) 0]
  simp only [fourierCoeffOn_eq_integral, zero_add, sub_zero, div_one, one_smul, neg_zero,
    fourier_zero]
  exact intervalIntegral.integral_ofReal

private lemma tendsto_of_periodic_sandwich {ι : Type*} {l : Filter ι} {A : ι → ℝ} {target : ℝ}
    (hsand : ∀ ε > 0, ∃ φ_lo φ_hi : ℝ → ℝ,
      target - ε ≤ (∫ s in (0 : ℝ)..1, φ_lo s) ∧
      (∫ s in (0 : ℝ)..1, φ_hi s) ≤ target + ε ∧
      ∀ᶠ i in l,
        (∫ s in (0 : ℝ)..1, φ_lo s) - ε < A i ∧ A i < (∫ s in (0 : ℝ)..1, φ_hi s) + ε) :
    Filter.Tendsto A l (nhds target) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨φ_lo, φ_hi, hlo, hhi, hev⟩ := hsand (ε / 2) (by positivity)
  filter_upwards [hev] with i ⟨hi1, hi2⟩
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Weyl's criterion (sufficient direction)**: if for every nonzero integer `h` the Weyl
exponential averages `(1 / N) ∑_{k=1}^N exp(2π i h x_k)` tend to `0`, then `x` is uniformly
distributed modulo one. -/
theorem isUDModOne_of_weyl {x : ℕ → ℝ} (hx : HasWeylLimit x) : IsUDModOne x := by
  intro a b ha hab hb
  refine tendsto_of_periodic_sandwich fun ε hε ↦ ?_
  obtain ⟨φ_lo, hclo, hplo, hslo, hint_lo⟩ := exists_periodic_lower ha hab hb hε
  obtain ⟨φ_hi, hchi, hphi, hshi, hint_hi⟩ := exists_periodic_upper ha hab hb hε
  refine ⟨φ_lo, φ_hi, hint_lo, hint_hi, ?_⟩
  have hlim_lo := (Complex.continuous_re.tendsto _).comp
    (tendsto_average_continuousMap_of_hasWeylLimit hx (liftPeriodicCMap φ_lo hclo hplo))
  have hlim_hi := (Complex.continuous_re.tendsto _).comp
    (tendsto_average_continuousMap_of_hasWeylLimit hx (liftPeriodicCMap φ_hi hchi hphi))
  rw [integral_liftPeriodicCMap] at hlim_lo hlim_hi
  filter_upwards [Metric.tendsto_nhds.mp hlim_lo ε hε,
    Metric.tendsto_nhds.mp hlim_hi ε hε, Filter.eventually_ge_atTop 1] with N h1 h2 hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_eq : (((Finset.Icc 1 N).filter fun k ↦ Int.fract (x k) ∈ Set.Ico a b).card : ℝ) /
      (N : ℝ) = (1 / (N : ℝ)) *
        ∑ k ∈ Finset.Icc 1 N, (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract (x k)) := by
    rw [Finset.sum_indicator_eq_sum_filter]; simp [div_eq_inv_mul]
  have hre_lo : ((1 / (N : ℝ)) *
      ∑ k ∈ Finset.Icc 1 N, liftPeriodicCMap φ_lo hclo hplo (x k : AddCircle (1 : ℝ))).re =
      (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, φ_lo (Int.fract (x k)) := by
    simp [liftPeriodicCMap_apply_coe]
  have hre_hi : ((1 / (N : ℝ)) *
      ∑ k ∈ Finset.Icc 1 N, liftPeriodicCMap φ_hi hchi hphi (x k : AddCircle (1 : ℝ))).re =
      (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, φ_hi (Int.fract (x k)) := by
    simp [liftPeriodicCMap_apply_coe]
  simp only [Function.comp_apply, Complex.ofReal_re, Real.dist_eq, hre_lo, hre_hi] at h1 h2
  have hlow : (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, φ_lo (Int.fract (x k)) ≤
      (((Finset.Icc 1 N).filter fun k ↦ Int.fract (x k) ∈ Set.Ico a b).card : ℝ) / (N : ℝ) := by
    rw [hcard_eq]; gcongr with k _
    exact (hslo _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).2
  have hhigh :
      (((Finset.Icc 1 N).filter fun k ↦ Int.fract (x k) ∈ Set.Ico a b).card : ℝ) / (N : ℝ) ≤
        (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, φ_hi (Int.fract (x k)) := by
    rw [hcard_eq]; gcongr with k _
    exact (hshi _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).1
  exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩

/-- **Weyl's criterion (necessary direction)**: if `x` is uniformly distributed modulo one, then
for every nonzero integer `h` the Weyl exponential averages tend to `0`. -/
theorem weyl_of_isUDModOne {x : ℕ → ℝ} (hx : IsUDModOne x) : HasWeylLimit x := by
  intro h hh
  rw [Metric.tendsto_atTop]; intro ε hε
  let M : ℕ := max (Nat.ceil (6 * Real.pi * |(h : ℝ)| / ε) + 1) (h.natAbs + 1)
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hM_step : 2 * Real.pi * |(h : ℝ)| / (M : ℝ) < ε / 3 := by
    have h1 : 6 * Real.pi * |(h : ℝ)| / ε < (M : ℝ) := by
      refine lt_of_le_of_lt (Nat.le_ceil _) ?_
      have hlt : Nat.ceil (6 * Real.pi * |(h : ℝ)| / ε) < M :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      exact_mod_cast hlt
    rw [div_lt_iff₀ hε] at h1; rw [div_lt_div_iff₀ hMreal (by norm_num)]; linarith
  have hgeom_zero : ∑ j ∈ Finset.range M, weylChar h ((j : ℝ) / (M : ℝ)) = 0 := by
    let r : ℂ := weylChar h (1 / (M : ℝ))
    have hpow : ∀ j : ℕ, weylChar h ((j : ℝ) / (M : ℝ)) = r ^ j := fun j ↦ by
      dsimp [r, weylChar]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    have hrM : r ^ M = 1 := by
      dsimp [r, weylChar]; rw [← Complex.exp_nat_mul]
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (h : ℂ) * ((1 / (M : ℝ) : ℝ) : ℂ)) =
          (h : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hM_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hr_ne : r ≠ 1 := by
      intro hr1; dsimp [r, weylChar] at hr1; rw [Complex.exp_eq_one_iff] at hr1
      obtain ⟨k, hk⟩ := hr1
      have hre : (2 * Real.pi * (h : ℝ) * (1 / (M : ℝ))) = (k : ℝ) * (2 * Real.pi) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using congr_arg Complex.im hk
      have hdiv : (h : ℝ) = (k : ℝ) * (M : ℝ) := by
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        field_simp [hMreal.ne'] at hre; linarith
      have hdvd : (M : ℤ) ∣ h := ⟨k, by exact_mod_cast hdiv.trans (mul_comm _ _)⟩
      have hle : M ≤ h.natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hh
      have hlt : h.natAbs < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      omega
    have hgs := geom_sum_mul r M
    rw [hrM, sub_self, mul_eq_zero] at hgs
    exact hgs.resolve_right (sub_ne_zero.mpr hr_ne)
  let bin : ℕ → ℕ → Finset ℕ := fun N j ↦
    (Finset.Icc 1 N).filter fun k ↦
      Int.fract (x k) ∈ Set.Ico ((j : ℝ) / (M : ℝ)) (((j + 1 : ℕ) : ℝ) / (M : ℝ))
  have hsum_lim : Filter.Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range M,
        (((bin N j).card : ℝ) / (N : ℝ) : ℂ) * weylChar h ((j : ℝ) / (M : ℝ)))
      Filter.atTop (nhds 0) := by
    simp_rw [← Complex.ofReal_div]
    have htarget :
        (∑ j ∈ Finset.range M, ((1 / (M : ℝ) : ℝ) : ℂ) * weylChar h ((j : ℝ) / (M : ℝ))) = 0 := by
      rw [← Finset.mul_sum, hgeom_zero, mul_zero]
    rw [← htarget]
    have hterm : ∀ j ∈ Finset.range M, Filter.Tendsto
        (fun N : ℕ ↦ ((((bin N j).card : ℝ) / (N : ℝ) : ℝ) : ℂ) * weylChar h ((j : ℝ) / (M : ℝ)))
        Filter.atTop (nhds (((1 / (M : ℝ) : ℝ) : ℂ) * weylChar h ((j : ℝ) / (M : ℝ)))) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hb1 : ((j + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hMreal]; exact_mod_cast Nat.succ_le_of_lt hj
      have hbin := hx ((j : ℝ) / (M : ℝ)) (((j + 1 : ℕ) : ℝ) / (M : ℝ)) (by positivity)
        (by gcongr; exact Nat.le_succ j) hb1
      have hdiff : ((j + 1 : ℕ) : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        push_cast; ring
      rw [hdiff] at hbin
      exact ((Complex.continuous_ofReal.tendsto _).comp hbin).mul_const
        (weylChar h ((j : ℝ) / (M : ℝ)))
    have hsum_gen : ∀ s : Finset ℕ, (∀ j ∈ s, j < M) → Filter.Tendsto
        (fun N : ℕ ↦ ∑ j ∈ s,
          ((((bin N j).card : ℝ) / (N : ℝ) : ℝ) : ℂ) * weylChar h ((j : ℝ) / (M : ℝ)))
        Filter.atTop
        (nhds (∑ j ∈ s, ((1 / (M : ℝ) : ℝ) : ℂ) * weylChar h ((j : ℝ) / (M : ℝ)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert j s hj ih =>
        intro hs
        simp only [Finset.sum_insert hj]
        exact (hterm j (Finset.mem_range.mpr (hs j (Finset.mem_insert_self j s)))).add
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
    exact hsum_gen (Finset.range M) fun j hj ↦ Finset.mem_range.mp hj
  rw [Metric.tendsto_atTop] at hsum_lim
  obtain ⟨N₀, hN₀⟩ := hsum_lim (ε / 2) (by positivity)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpart : ∀ k ∈ Finset.Icc 1 N, ∃! j ∈ Finset.range M,
      Int.fract (x k) ∈ Set.Ico ((j : ℝ) / (M : ℝ)) (((j + 1 : ℕ) : ℝ) / (M : ℝ)) := by
    intro k _
    refine ⟨⌊Int.fract (x k) * (M : ℝ)⌋₊, ⟨Finset.mem_range.mpr ((Nat.floor_lt (by positivity)).mpr
      (by simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one _) hMreal)),
      (div_le_iff₀ hMreal).mpr (Nat.floor_le (by positivity)),
      (lt_div_iff₀ hMreal).mpr (by push_cast; exact Nat.lt_floor_add_one _)⟩, ?_⟩
    rintro j' ⟨_, hj'1, hj'2⟩
    rw [div_le_iff₀ hMreal] at hj'1; rw [lt_div_iff₀ hMreal] at hj'2; push_cast at hj'2
    exact ((Nat.floor_eq_iff (by positivity)).mpr ⟨hj'1, hj'2⟩).symm
  have hdisj : ∀ j₁ ∈ Finset.range M, ∀ j₂ ∈ Finset.range M, j₁ ≠ j₂ →
      Disjoint (bin N j₁) (bin N j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne; rw [Finset.disjoint_left]; intro k hk₁ hk₂
    simp only [bin, Finset.mem_filter] at hk₁ hk₂
    exact hne ((hpart k hk₁.1).unique ⟨hj₁, hk₁.2⟩ ⟨hj₂, hk₂.2⟩)
  have hbi : (Finset.range M).biUnion (bin N) = Finset.Icc 1 N := by
    ext k; simp only [bin, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hk, _⟩ ↦ hk, fun hk ↦ let ⟨j, hj, _⟩ := hpart k hk; ⟨j, hj.1, hk, hj.2⟩⟩
  have hdecomp : ∑ k ∈ Finset.Icc 1 N, weylChar h (x k) =
      ∑ j ∈ Finset.range M, ∑ k ∈ bin N j, weylChar h (Int.fract (x k)) := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_congr hbi.symm fun k _ ↦ (weylChar_fract h (x k)).symm
  let S₁ : ℂ := (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
    Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * (x k : ℝ))
  let S₂ : ℂ := ∑ j ∈ Finset.range M,
    (((bin N j).card : ℝ) / (N : ℝ) : ℂ) * weylChar h ((j : ℝ) / (M : ℝ))
  have happrox : ‖S₁ - S₂‖ ≤ ε / 3 := by
    have hinv : ((1 / (N : ℝ) : ℝ) : ℂ) = ((N : ℂ))⁻¹ := by push_cast; rw [one_div]
    have hrewrite : S₁ - S₂ = ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range M,
        ∑ k ∈ bin N j, (weylChar h (Int.fract (x k)) - weylChar h ((j : ℝ) / (M : ℝ))) := by
      calc S₁ - S₂
        _ = ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range M,
              ∑ k ∈ bin N j, weylChar h (Int.fract (x k)) -
            ∑ j ∈ Finset.range M,
              (((bin N j).card : ℝ) / (N : ℝ) : ℂ) * weylChar h ((j : ℝ) / (M : ℝ)) := by
            dsimp only [S₁]
            have hsum_eq : ∑ k ∈ Finset.Icc 1 N,
                Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * (x k : ℝ)) =
                ∑ j ∈ Finset.range M, ∑ k ∈ bin N j, weylChar h (Int.fract (x k)) := hdecomp
            rw [hsum_eq, Complex.ofReal_div, Complex.ofReal_one]
        _ = ∑ j ∈ Finset.range M,
              (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k ∈ bin N j, weylChar h (Int.fract (x k)) -
               (((bin N j).card : ℝ) / (N : ℝ) : ℂ) * weylChar h ((j : ℝ) / (M : ℝ))) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        _ = ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range M,
              ∑ k ∈ bin N j, (weylChar h (Int.fract (x k)) - weylChar h ((j : ℝ) / (M : ℝ))) := by
            rw [hinv, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum,
              Complex.ofReal_natCast, div_eq_inv_mul]
            rw [mul_sub, Finset.mul_sum, mul_assoc]
    rw [hrewrite, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hcard_sum : (∑ j ∈ Finset.range M, ((bin N j).card : ℝ)) = (N : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_biUnion hdisj, hbi, Nat.card_Icc, add_tsub_cancel_right])
    have hinner : ‖∑ j ∈ Finset.range M,
        ∑ k ∈ bin N j, (weylChar h (Int.fract (x k)) - weylChar h ((j : ℝ) / (M : ℝ)))‖ ≤
        (N : ℝ) * (ε / 3) := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)).trans ?_
      calc ∑ j ∈ Finset.range M,
              ∑ k ∈ bin N j, ‖weylChar h (Int.fract (x k)) - weylChar h ((j : ℝ) / (M : ℝ))‖
        _ ≤ ∑ j ∈ Finset.range M, ∑ _k ∈ bin N j, (ε / 3) := by
            gcongr with j _ k hk
            simp only [bin, Finset.mem_filter, Set.mem_Ico] at hk
            have hdist : |Int.fract (x k) - (j : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
              rw [abs_of_nonneg (sub_nonneg.mpr hk.2.1)]
              have hlt := hk.2.2; push_cast at hlt
              linarith [show ((j : ℝ) + 1) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) by ring]
            exact (norm_weylChar_sub_le h _ _).trans
              ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans (by
                convert hM_step.le using 1; ring))
        _ = (N : ℝ) * (ε / 3) := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hcard_sum]
    calc (1 / (N : ℝ)) * _ ≤ (1 / (N : ℝ)) * ((N : ℝ) * (ε / 3)) := by gcongr
      _ = ε / 3 := by field_simp [hNpos.ne']
  have d : ‖S₂‖ < ε / 2 := by
    simpa [S₂, dist_zero_right] using hN₀ N (le_trans (le_max_left _ _) hN)
  rw [dist_zero_right]; change ‖S₁‖ < ε
  have htri : ‖S₁‖ ≤ ‖S₁ - S₂‖ + ‖S₂‖ := by
    simpa [sub_add_cancel] using norm_add_le (S₁ - S₂) S₂
  linarith

/-- **Continuous Weyl criterion (sufficient direction)**: if `f : ℝ → ℝ` is measurable and
`(1 / T) ∫_0^T exp(2π i h f(t)) dt → 0` as `T → +∞` for every nonzero integer `h`, then `f` is
continuously uniformly distributed modulo one. -/
theorem isCUDModOne_of_weyl {f : ℝ → ℝ} (hf_meas : Measurable f) (hf : HasCWeylLimit f) :
    IsCUDModOne f := by
  intro a b ha hab hb
  have hfract_meas : Measurable (Int.fract : ℝ → ℝ) :=
    measurable_id.sub (measurable_from_top.comp Int.floor_mono.measurable)
  have hcont_mk : Continuous (fun y : ℝ ↦ (y : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.continuous_mk
  refine tendsto_of_periodic_sandwich fun ε hε ↦ ?_
  obtain ⟨φ_lo, hclo, hplo, hslo, hint_lo⟩ := exists_periodic_lower ha hab hb hε
  obtain ⟨φ_hi, hchi, hphi, hshi, hint_hi⟩ := exists_periodic_upper ha hab hb hε
  refine ⟨φ_lo, φ_hi, hint_lo, hint_hi, ?_⟩
  have hlim_lo := (Complex.continuous_re.tendsto _).comp
    (tendsto_integral_continuousMap_of_hasCWeylLimit hf_meas hf (liftPeriodicCMap φ_lo hclo hplo))
  have hlim_hi := (Complex.continuous_re.tendsto _).comp
    (tendsto_integral_continuousMap_of_hasCWeylLimit hf_meas hf (liftPeriodicCMap φ_hi hchi hphi))
  rw [integral_liftPeriodicCMap] at hlim_lo hlim_hi
  filter_upwards [Metric.tendsto_nhds.mp hlim_lo ε hε,
    Metric.tendsto_nhds.mp hlim_hi ε hε, Filter.eventually_gt_atTop (0 : ℝ)] with T h1 h2 hTpos
  let E : Set ℝ := {t : ℝ | Int.fract (f t) ∈ Set.Ico a b}
  have hE_meas : MeasurableSet E := measurableSet_Ico.preimage (hfract_meas.comp hf_meas)
  have hvol_eq : (MeasureTheory.volume (Set.Ioc (0 : ℝ) T ∩ E)).toReal / T =
      (1 / T) * ∫ t in (0 : ℝ)..T, E.indicator (1 : ℝ → ℝ) t := by
    rw [intervalIntegral.integral_of_le hTpos.le, MeasureTheory.integral_indicator hE_meas]
    simp only [Pi.one_apply, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply hE_meas,
      Set.inter_comm, div_eq_inv_mul]
  have hint_φ : ∀ {φ : ℝ → ℝ} (hc : Continuous φ) (hp : φ 0 = φ 1),
      ((1 / T) * ∫ t in (0 : ℝ)..T, liftPeriodicCMap φ hc hp (f t : AddCircle (1 : ℝ))).re =
      (1 / T) * ∫ t in (0 : ℝ)..T, φ (Int.fract (f t)) := by
    intro φ hc hp
    have hint_lift : IntervalIntegrable
        (fun t : ℝ ↦ liftPeriodicCMap φ hc hp (f t : AddCircle (1 : ℝ))) volume 0 T := by
      rw [intervalIntegrable_iff]
      exact Integrable.mono'
        (integrableOn_const (C := ‖liftPeriodicCMap φ hc hp‖) (hs := measure_Ioc_lt_top.ne))
        (Measurable.aestronglyMeasurable
          (((liftPeriodicCMap φ hc hp).continuous.comp hcont_mk).measurable.comp hf_meas))
        (ae_of_all _ fun t ↦ ContinuousMap.norm_coe_le_norm _ _)
    have hre_int : (∫ t in (0 : ℝ)..T, liftPeriodicCMap φ hc hp (f t : AddCircle (1 : ℝ))).re =
        ∫ t in (0 : ℝ)..T, (liftPeriodicCMap φ hc hp (f t : AddCircle (1 : ℝ))).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hint_lift).symm
    have hmul : (1 / (T : ℂ)) * ∫ t in (0 : ℝ)..T,
        liftPeriodicCMap φ hc hp (f t : AddCircle (1 : ℝ)) =
        ((1 / T : ℝ) : ℂ) * ∫ t in (0 : ℝ)..T,
        liftPeriodicCMap φ hc hp (f t : AddCircle (1 : ℝ)) := by push_cast; rfl
    rw [hmul, Complex.re_ofReal_mul, hre_int]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [liftPeriodicCMap_apply_coe, Complex.ofReal_re]
  have hint_int_lo : IntervalIntegrable (fun t : ℝ ↦ φ_lo (Int.fract (f t))) volume 0 T := by
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      ((hclo.measurable.comp hfract_meas).comp hf_meas).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (hslo (Int.fract (f t)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).1]
    refine le_trans (hslo (Int.fract (f t)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).2 ?_
    rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hint_int_hi : IntervalIntegrable (fun t : ℝ ↦ φ_hi (Int.fract (f t))) volume 0 T := by
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
      ((hchi.measurable.comp hfract_meas).comp hf_meas).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (le_trans (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (hshi (Int.fract (f t)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).1)]
    exact (hshi (Int.fract (f t)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).2
  have hint_ind : IntervalIntegrable (E.indicator (1 : ℝ → ℝ)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hTpos.le]
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hE_meas
  simp only [Function.comp_apply, Complex.ofReal_re, Real.dist_eq,
    hint_φ hclo hplo, hint_φ hchi hphi] at h1 h2
  have hlow : (1 / T) * ∫ t in (0 : ℝ)..T, φ_lo (Int.fract (f t)) ≤
      (MeasureTheory.volume (Set.Ioc (0 : ℝ) T ∩ E)).toReal / T := by
    rw [hvol_eq]; gcongr
    exact intervalIntegral.integral_mono_on hTpos.le hint_int_lo hint_ind fun t _ ↦
      (hslo (Int.fract (f t)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).2
  have hhigh : (MeasureTheory.volume (Set.Ioc (0 : ℝ) T ∩ E)).toReal / T ≤
      (1 / T) * ∫ t in (0 : ℝ)..T, φ_hi (Int.fract (f t)) := by
    rw [hvol_eq]; gcongr
    exact intervalIntegral.integral_mono_on hTpos.le hint_ind hint_int_hi fun t _ ↦
      (hshi (Int.fract (f t)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).1
  exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩

end

end Papers.arxiv_2610_17349
