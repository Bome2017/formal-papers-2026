module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava,
"An Oskolkov--Zhizhiashvili Criterion for Rectangular Fourier Sums",
arXiv:2606.12920 (v1), https://arxiv.org/abs/2606.12920v1.
Original paper copyright (c) 2026 Ushangi Goginava, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2606_12920/README.md.
-/

public import Papers.arxiv_2606_12920.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

/-!
# Finite Rectangular Maximal Estimates on the Multidimensional Periodic Torus

This module formalizes Section 4 of Ushangi Goginava, *"An Oskolkov--Zhizhiashvili Criterion for
Rectangular Fourier Sums"* (`arXiv:2606.12920v1`), establishing quantitative $L^1$, $L^2$, and
$L^p$ ($1 < p < 2$) operator-norm growth bounds for the fixed dyadic finite rectangular maximal
operator $\mathcal{M}_r f(x) = \max_{0 \le n_1, \dots, n_d \le 2^r} |S_{\mathbf{n}} f(x)|$ on
$\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$, together with the resulting $L^p$
($1 \le p \le 2$) maximal inequality for trigonometric polynomials with spectrum in
$[-2^r, 2^r]^d$.

## Main declarations

* `Papers.arxiv_2606_12920.dyadicFreqCube`, `Papers.arxiv_2606_12920.finiteRectMaximal`,
  `Papers.arxiv_2606_12920.rectMaximal`,
  `Papers.arxiv_2606_12920.rectMaximal_eq_finiteRectMaximal_of_hasRectSpectrumLe`: the dyadic
  frequency cube $\{0, \dots, 2^r\}^d$, the fixed finite rectangular maximal operator
  $\mathcal{M}_r f$, the unrestricted rectangular maximal operator $\mathcal{M} P$ on trigonometric
  polynomials, and spectral stabilization $\mathcal{M} P = \mathcal{M}_r P$ when
  $\mathrm{supp}\,\widehat{P} \subset [-2^r, 2^r]^d$.
* `Papers.arxiv_2606_12920.dirichletMaxKernel`,
  `Papers.arxiv_2606_12920.norm_circleDirichletKernel_le_two_mul_add_one`,
  `Papers.arxiv_2606_12920.norm_circleDirichletKernel_le_pi_div_norm`,
  `Papers.arxiv_2606_12920.integral_dirichletMaxKernel_le`: the one-dimensional maximal Dirichlet
  kernel $D_r^*(t) = \max_{0 \le n \le 2^r} |D_n(t)|$, uniform and off-origin pointwise Dirichlet
  kernel bounds, and the logarithmic $L^1(\mathbb{T})$ growth estimate $\|D_r^*\|_1 \le C(1 + r)$.
* `Papers.arxiv_2606_12920.exists_periodicLpNorm_one_finiteRectMaximal_le`,
  `Papers.arxiv_2606_12920.exists_periodicLpNorm_two_finiteRectMaximal_le`,
  `Papers.arxiv_2606_12920.exists_periodicLpNorm_finiteRectMaximal_le`,
  `Papers.arxiv_2606_12920.exists_periodicLpNorm_rectMaximal_le`: the $L^1$, $L^2$
  (Kolmogorov--Seliverstov--Plessner $T T^*$), and $L^p$ ($1 < p < 2$, Marcinkiewicz
  interpolation) bounds for $\mathcal{M}_r$, and the $L^p$ ($1 \le p \le 2$) maximal estimate for
  trigonometric polynomials with rectangular spectrum in $[-2^r, 2^r]^d$.

## Source correspondence

* Section 4 (`\eqref{eq:Mr-definition}`, `\eqref{eq:Mrect-polynomial}`):
  `Papers.arxiv_2606_12920.dyadicFreqCube`, `Papers.arxiv_2606_12920.finiteRectMaximal`,
  `rectMaximal`, `bddAbove_range_norm_rectPartialSum`,
  `Papers.arxiv_2606_12920.le_rectMaximal_of_isMultiTrigPoly`,
  `Papers.arxiv_2606_12920.norm_le_rectMaximal_of_isMultiTrigPoly`,
  `Papers.arxiv_2606_12920.rectMaximal_eq_finiteRectMaximal_of_hasRectSpectrumLe`.
* Section 4 (`\eqref{eq:Dstar-L1}`): `Papers.arxiv_2606_12920.dirichletMaxKernel`,
  `Papers.arxiv_2606_12920.norm_circleDirichletKernel_le_two_mul_add_one`,
  `Papers.arxiv_2606_12920.norm_circleDirichletKernel_le_pi_div_norm`,
  `Papers.arxiv_2606_12920.integral_dirichletMaxKernel_le`.
* Section 4 (`\label{prop:finite-max}`, `\eqref{eq:Mr-L1}`, `\eqref{eq:Mr-L2}`,
  `\eqref{eq:Mr-Lp}`, `\eqref{eq:poly-max-p}`):
  `Papers.arxiv_2606_12920.exists_periodicLpNorm_one_finiteRectMaximal_le`,
  `Papers.arxiv_2606_12920.exists_periodicLpNorm_two_finiteRectMaximal_le`,
  `Papers.arxiv_2606_12920.exists_periodicLpNorm_finiteRectMaximal_le`,
  `Papers.arxiv_2606_12920.exists_periodicLpNorm_rectMaximal_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Finset Topology

namespace Papers.arxiv_2606_12920

open AddCircle

/-! ### 1. Finite and Unrestricted Rectangular Maximal Operators -/

private lemma continuous_finset_sup'_apply {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun x : α ↦ s.sup' hs (fun i ↦ g i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.sup'_singleton] using hg i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    have hstep : (fun x : α ↦ (Finset.cons i t hit).sup' (Finset.cons_nonempty hit)
        (fun j ↦ g j x)) = fun x ↦ max (g i x) (t.sup' hne (fun j ↦ g j x)) := by
      ext x; exact Finset.sup'_cons hne _
    rw [hstep]
    exact (hg i (Finset.mem_cons_self i t)).max
      (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

/-- Dyadic frequency cube `{0, …, 2^r}^d` indexing `AddCircle.finiteRectMaximal`. -/
def dyadicFreqCube (d r : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Iic (2 ^ r)

/-- Definitional formula for `AddCircle.dyadicFreqCube`. -/
theorem dyadicFreqCube_def (d r : ℕ) :
    dyadicFreqCube d r = Fintype.piFinset fun _ : Fin d ↦ Finset.Iic (2 ^ r) := by rfl

/-- `AddCircle.dyadicFreqCube d r` is nonempty, as it contains `0`. -/
theorem dyadicFreqCube_nonempty (d r : ℕ) : (dyadicFreqCube d r).Nonempty := by
  refine ⟨0, ?_⟩
  rw [dyadicFreqCube_def, Fintype.mem_piFinset]
  exact fun _ ↦ Finset.mem_Iic.mpr (Nat.zero_le _)

@[simp, grind =]
theorem mem_dyadicFreqCube {d r : ℕ} {n : Fin d → ℕ} :
    n ∈ dyadicFreqCube d r ↔ ∀ j : Fin d, n j ≤ 2 ^ r := by
  rw [dyadicFreqCube_def, Fintype.mem_piFinset]
  simp only [Finset.mem_Iic]

/-- Fixed finite rectangular maximal operator
`ℳ_r f(x) = max_{0 ≤ n_1, …, n_d ≤ 2^r} ‖S_n f(x)‖` on `PeriodicTorus d`. -/
def finiteRectMaximal {d : ℕ} (r : ℕ) (f : PeriodicTorus d → ℂ) (x : PeriodicTorus d) : ℝ :=
  (dyadicFreqCube d r).sup' (dyadicFreqCube_nonempty d r) fun n ↦ ‖rectPartialSum n f x‖

/-- Function-level definitional formula for `AddCircle.finiteRectMaximal`. -/
theorem finiteRectMaximal_def {d : ℕ} (r : ℕ) (f : PeriodicTorus d → ℂ) :
    finiteRectMaximal r f = fun x : PeriodicTorus d ↦
      (dyadicFreqCube d r).sup' (dyadicFreqCube_nonempty d r) fun n ↦ ‖rectPartialSum n f x‖ := by
  rfl

@[simp, grind =]
theorem finiteRectMaximal_apply {d : ℕ} (r : ℕ) (f : PeriodicTorus d → ℂ) (x : PeriodicTorus d) :
    finiteRectMaximal r f x =
      (dyadicFreqCube d r).sup' (dyadicFreqCube_nonempty d r) fun n ↦ ‖rectPartialSum n f x‖ := by
  rfl

/-- Nonnegativity of `AddCircle.finiteRectMaximal r f x`. -/
theorem finiteRectMaximal_nonneg {d : ℕ} (r : ℕ) (f : PeriodicTorus d → ℂ) (x : PeriodicTorus d) :
    0 ≤ finiteRectMaximal r f x :=
  (norm_nonneg (rectPartialSum 0 f x)).trans <|
    Finset.le_sup' (fun n ↦ ‖rectPartialSum n f x‖)
      (mem_dyadicFreqCube.mpr fun _ ↦ Nat.zero_le _)

/-- Pointwise domination `‖S_n f(x)‖ ≤ ℳ_r f(x)` whenever `n_j ≤ 2^r` for every coordinate `j`. -/
theorem le_finiteRectMaximal {d r : ℕ} {n : Fin d → ℕ} (hn : ∀ j : Fin d, n j ≤ 2 ^ r)
    (f : PeriodicTorus d → ℂ) (x : PeriodicTorus d) :
    ‖rectPartialSum n f x‖ ≤ finiteRectMaximal r f x :=
  Finset.le_sup' (fun m ↦ ‖rectPartialSum m f x‖) (mem_dyadicFreqCube.mpr hn)

/-- Upper-bound characterization of `AddCircle.finiteRectMaximal r f x`. -/
theorem finiteRectMaximal_le_iff {d r : ℕ} {f : PeriodicTorus d → ℂ} {x : PeriodicTorus d}
    {M : ℝ} :
    finiteRectMaximal r f x ≤ M ↔ ∀ n ∈ dyadicFreqCube d r, ‖rectPartialSum n f x‖ ≤ M := by
  rw [finiteRectMaximal_apply, Finset.sup'_le_iff]

/-- Attainment of the maximum defining `AddCircle.finiteRectMaximal r f x` on
`AddCircle.dyadicFreqCube d r`. -/
theorem exists_mem_dyadicFreqCube_eq_finiteRectMaximal {d : ℕ} (r : ℕ) (f : PeriodicTorus d → ℂ)
    (x : PeriodicTorus d) :
    ∃ n ∈ dyadicFreqCube d r, ‖rectPartialSum n f x‖ = finiteRectMaximal r f x := by
  obtain ⟨n, hn, heq⟩ := Finset.exists_mem_eq_sup' (dyadicFreqCube_nonempty d r)
    (fun m ↦ ‖rectPartialSum m f x‖)
  exact ⟨n, hn, heq.symm⟩

/-- Continuity of `AddCircle.finiteRectMaximal r f` on `PeriodicTorus d`. -/
@[fun_prop]
theorem continuous_finiteRectMaximal {d : ℕ} (r : ℕ) (f : PeriodicTorus d → ℂ) :
    Continuous (finiteRectMaximal r f) := by
  rw [finiteRectMaximal_def]
  exact continuous_finset_sup'_apply _ _ fun n _ ↦ (continuous_rectPartialSum n f).norm

/-- `x ↦ (finiteRectMaximal r f x : ℂ)` belongs to `L^q(𝕋^d)` for every `0 ≤ q ≤ ∞`. -/
theorem memLp_finiteRectMaximal_ofReal {d : ℕ} (r : ℕ) (f : PeriodicTorus d → ℂ) (q : ℝ≥0∞) :
    MemLp (fun x ↦ (finiteRectMaximal r f x : ℂ)) q (periodicTorusHaar d) := by
  have hcont : Continuous fun x : PeriodicTorus d ↦ (finiteRectMaximal r f x : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_finiteRectMaximal r f)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact (memLp_top_of_bound hcont.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ hM x (Set.mem_univ x))).mono_exponent le_top

/-- `AddCircle.finiteRectMaximal r` vanishes identically on the zero function. -/
theorem finiteRectMaximal_zero {d : ℕ} (r : ℕ) (x : PeriodicTorus d) :
    finiteRectMaximal r (0 : PeriodicTorus d → ℂ) x = 0 :=
  le_antisymm
    (finiteRectMaximal_le_iff.mpr fun n _ ↦ by rw [rectPartialSum_zero, norm_zero])
    (finiteRectMaximal_nonneg r 0 x)

/-- Absolute scalar homogeneity `ℳ_r(c • f)(x) = ‖c‖ ℳ_r f(x)` of
`AddCircle.finiteRectMaximal`. -/
theorem finiteRectMaximal_const_smul {d : ℕ} (r : ℕ) (c : ℂ) (f : PeriodicTorus d → ℂ)
    (x : PeriodicTorus d) :
    finiteRectMaximal r (c • f) x = ‖c‖ * finiteRectMaximal r f x := by
  refine le_antisymm ?_ ?_
  · rw [finiteRectMaximal_le_iff]
    intro n hn
    rw [rectPartialSum_const_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left (le_finiteRectMaximal (mem_dyadicFreqCube.mp hn) f x)
      (norm_nonneg c)
  · obtain ⟨n, hn, heq⟩ := exists_mem_dyadicFreqCube_eq_finiteRectMaximal r f x
    rw [← heq, ← norm_mul, ← rectPartialSum_const_smul]
    exact le_finiteRectMaximal (mem_dyadicFreqCube.mp hn) (c • f) x

/-- Subadditivity `ℳ_r(f + g)(x) ≤ ℳ_r f(x) + ℳ_r g(x)` for integrable `f` and `g` on
`PeriodicTorus d`. -/
theorem finiteRectMaximal_add_le {d : ℕ} (r : ℕ) {f g : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (hg : Integrable g (periodicTorusHaar d))
    (x : PeriodicTorus d) :
    finiteRectMaximal r (f + g) x ≤ finiteRectMaximal r f x + finiteRectMaximal r g x := by
  rw [finiteRectMaximal_le_iff]
  intro n hn
  have hn' := mem_dyadicFreqCube.mp hn
  rw [rectPartialSum_add n hf hg x]
  exact (norm_add_le _ _).trans
    (add_le_add (le_finiteRectMaximal hn' f x) (le_finiteRectMaximal hn' g x))

/-- Almost-everywhere congruence invariance of `AddCircle.finiteRectMaximal r`. -/
theorem finiteRectMaximal_congr_ae {d : ℕ} (r : ℕ) {f g : PeriodicTorus d → ℂ}
    (hfg : f =ᵐ[periodicTorusHaar d] g) :
    finiteRectMaximal r f = finiteRectMaximal r g := by
  ext x
  simp only [finiteRectMaximal_apply, rectPartialSum_congr_ae _ hfg]

/-- Unrestricted rectangular maximal operator
`ℳ P(x) = sup_{n ∈ ℕ^d} ‖S_n P(x)‖` on `PeriodicTorus d`. -/
def rectMaximal {d : ℕ} (P : PeriodicTorus d → ℂ) (x : PeriodicTorus d) : ℝ :=
  ⨆ n : Fin d → ℕ, ‖rectPartialSum n P x‖

/-- Function-level definitional formula for `AddCircle.rectMaximal`. -/
theorem rectMaximal_def {d : ℕ} (P : PeriodicTorus d → ℂ) :
    rectMaximal P = fun x : PeriodicTorus d ↦ ⨆ n : Fin d → ℕ, ‖rectPartialSum n P x‖ := by rfl

@[grind =]
theorem rectMaximal_apply {d : ℕ} (P : PeriodicTorus d → ℂ) (x : PeriodicTorus d) :
    rectMaximal P x = ⨆ n : Fin d → ℕ, ‖rectPartialSum n P x‖ := by rfl

/-- Nonnegativity of `AddCircle.rectMaximal P x`. -/
theorem rectMaximal_nonneg {d : ℕ} (P : PeriodicTorus d → ℂ) (x : PeriodicTorus d) :
    0 ≤ rectMaximal P x := by
  rw [rectMaximal_apply, iSup]
  exact Real.sSup_nonneg <| by rintro _ ⟨n, rfl⟩; exact norm_nonneg _

private lemma rectPartialSum_eq_min_of_hasRectSpectrumLe {d N : ℕ} {f : PeriodicTorus d → ℂ}
    (hspec : HasRectSpectrumLe N f) (n : Fin d → ℕ) (x : PeriodicTorus d) :
    rectPartialSum n f x = rectPartialSum (fun j ↦ min (n j) N) f x := by
  rw [rectPartialSum_apply, rectPartialSum_apply]
  refine (Finset.sum_subset (rectFreqBox_mono fun j ↦ min_le_left (n j) N) fun k hk hnot ↦ ?_).symm
  rw [mem_rectFreqBox] at hk hnot
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  have hNj : (N : ℤ) < |k j| := by
    have hkj := hk j
    omega
  rw [hasRectSpectrumLe_iff.mp hspec k ⟨j, hNj⟩, zero_mul]

private lemma exists_hasRectSpectrumLe_two_pow_of_isMultiTrigPoly {d : ℕ} {P : PeriodicTorus d → ℂ}
    (hP : IsMultiTrigPoly P) : ∃ r : ℕ, HasRectSpectrumLe (2 ^ r) P := by
  rw [isMultiTrigPoly_iff] at hP
  obtain ⟨S, c, hc⟩ := hP
  let N : ℕ := S.sup fun k ↦ Finset.univ.sup fun j ↦ (k j).natAbs
  refine ⟨N, HasRectSpectrumLe.mono (Nat.lt_two_pow_self (n := N)).le ?_⟩
  rw [hasRectSpectrumLe_iff]
  rintro k ⟨j, hj⟩
  have hk_not : k ∉ S := by
    intro hkS
    have h1 : (k j).natAbs ≤ Finset.univ.sup fun i ↦ (k i).natAbs :=
      Finset.le_sup (f := fun i ↦ (k i).natAbs) (Finset.mem_univ j)
    have h2 : (Finset.univ.sup fun i ↦ (k i).natAbs) ≤ N :=
      Finset.le_sup (f := fun m : Fin d → ℤ ↦ Finset.univ.sup fun i ↦ (m i).natAbs) hkS
    have h3 : |k j| ≤ (N : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans h2
    exact hj.not_ge h3
  rw [funext hc, multiFourierCoeff_finset_sum S (fun m x ↦ c m * multiFourier m x)
    (fun m _ ↦ ((continuous_multiFourier m).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) k]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmk : m ≠ k := fun h ↦ hk_not (h ▸ hm)
  rw [show (fun x ↦ c m * multiFourier m x) = c m • multiFourier m from rfl,
    multiFourierCoeff_const_smul, multiFourierCoeff_multiFourier, ite_eq_right hmk, mul_zero]

/-- For every trigonometric polynomial `P` on `PeriodicTorus d`, the family of partial-sum norms
`{‖S_n P(x)‖ : n ∈ ℕ^d}` is bounded above. -/
theorem bddAbove_range_norm_rectPartialSum {d : ℕ} {P : PeriodicTorus d → ℂ}
    (hP : IsMultiTrigPoly P) (x : PeriodicTorus d) :
    BddAbove (Set.range fun n : Fin d → ℕ ↦ ‖rectPartialSum n P x‖) := by
  obtain ⟨r, hspec⟩ := exists_hasRectSpectrumLe_two_pow_of_isMultiTrigPoly hP
  refine ⟨finiteRectMaximal r P x, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [rectPartialSum_eq_min_of_hasRectSpectrumLe hspec n x]
  exact le_finiteRectMaximal (fun j ↦ min_le_right _ _) P x

/-- Pointwise domination `‖S_n P(x)‖ ≤ ℳ P(x)` for a trigonometric polynomial `P`. -/
theorem le_rectMaximal_of_isMultiTrigPoly {d : ℕ} {P : PeriodicTorus d → ℂ}
    (hP : IsMultiTrigPoly P) (n : Fin d → ℕ) (x : PeriodicTorus d) :
    ‖rectPartialSum n P x‖ ≤ rectMaximal P x := by
  rw [rectMaximal_apply]
  exact le_ciSup (bddAbove_range_norm_rectPartialSum hP x) n

/-- Pointwise domination `‖P(x)‖ ≤ ℳ P(x)` for a trigonometric polynomial `P`. -/
theorem norm_le_rectMaximal_of_isMultiTrigPoly {d : ℕ} {P : PeriodicTorus d → ℂ}
    (hP : IsMultiTrigPoly P) (x : PeriodicTorus d) :
    ‖P x‖ ≤ rectMaximal P x := by
  obtain ⟨r, hspec⟩ := exists_hasRectSpectrumLe_two_pow_of_isMultiTrigPoly hP
  rw [← rectPartialSum_eq_self_of_isMultiTrigPoly_of_hasRectSpectrumLe hP hspec
    (fun _ ↦ le_rfl) x]
  exact le_rectMaximal_of_isMultiTrigPoly hP (fun _ ↦ 2 ^ r) x

/-- **Spectrum stabilization**: if `P` is a trigonometric polynomial with rectangular spectrum in
`[-2^r, 2^r]^d`, then `ℳ P(x) = ℳ_r P(x)` for every `x ∈ PeriodicTorus d`. -/
theorem rectMaximal_eq_finiteRectMaximal_of_hasRectSpectrumLe {d r : ℕ} {P : PeriodicTorus d → ℂ}
    (hP : IsMultiTrigPoly P) (hspec : HasRectSpectrumLe (2 ^ r) P) (x : PeriodicTorus d) :
    rectMaximal P x = finiteRectMaximal r P x := by
  refine le_antisymm ?_ ?_
  · rw [rectMaximal_apply]
    refine ciSup_le fun n ↦ ?_
    rw [rectPartialSum_eq_min_of_hasRectSpectrumLe hspec n x]
    exact le_finiteRectMaximal (fun j ↦ min_le_right _ _) P x
  · rw [finiteRectMaximal_le_iff]
    exact fun n _ ↦ le_rectMaximal_of_isMultiTrigPoly hP n x

/-- Continuity of `AddCircle.rectMaximal P` for any trigonometric polynomial `P` with
rectangular spectrum in `[-2^r, 2^r]^d`. -/
theorem continuous_rectMaximal_of_hasRectSpectrumLe {d r : ℕ} {P : PeriodicTorus d → ℂ}
    (hP : IsMultiTrigPoly P) (hspec : HasRectSpectrumLe (2 ^ r) P) :
    Continuous (rectMaximal P) := by
  rw [funext (rectMaximal_eq_finiteRectMaximal_of_hasRectSpectrumLe hP hspec)]
  exact continuous_finiteRectMaximal r P

/-- `x ↦ (rectMaximal P x : ℂ)` belongs to `L^q(𝕋^d)` for any trigonometric polynomial `P` with
rectangular spectrum in `[-2^r, 2^r]^d` and `0 ≤ q ≤ ∞`. -/
theorem memLp_rectMaximal_ofReal_of_hasRectSpectrumLe {d r : ℕ} {P : PeriodicTorus d → ℂ}
    (hP : IsMultiTrigPoly P) (hspec : HasRectSpectrumLe (2 ^ r) P) (q : ℝ≥0∞) :
    MemLp (fun x ↦ (rectMaximal P x : ℂ)) q (periodicTorusHaar d) := by
  have heq : (fun x ↦ (rectMaximal P x : ℂ)) = fun x ↦ (finiteRectMaximal r P x : ℂ) :=
    funext fun x ↦ congrArg Complex.ofReal
      (rectMaximal_eq_finiteRectMaximal_of_hasRectSpectrumLe hP hspec x)
  rw [heq]
  exact memLp_finiteRectMaximal_ofReal r P q

/-- Continuity of `AddCircle.rectMaximal P` for any trigonometric polynomial `P`. -/
theorem IsMultiTrigPoly.continuous_rectMaximal {d : ℕ} {P : PeriodicTorus d → ℂ}
    (hP : IsMultiTrigPoly P) : Continuous (rectMaximal P) := by
  obtain ⟨r, hspec⟩ := exists_hasRectSpectrumLe_two_pow_of_isMultiTrigPoly hP
  exact continuous_rectMaximal_of_hasRectSpectrumLe hP hspec

/-- `x ↦ (rectMaximal P x : ℂ)` belongs to `L^q(𝕋^d)` for any trigonometric polynomial `P` and
`0 ≤ q ≤ ∞`. -/
theorem IsMultiTrigPoly.memLp_rectMaximal_ofReal {d : ℕ} {P : PeriodicTorus d → ℂ}
    (hP : IsMultiTrigPoly P) (q : ℝ≥0∞) :
    MemLp (fun x ↦ (rectMaximal P x : ℂ)) q (periodicTorusHaar d) := by
  obtain ⟨r, hspec⟩ := exists_hasRectSpectrumLe_two_pow_of_isMultiTrigPoly hP
  exact memLp_rectMaximal_ofReal_of_hasRectSpectrumLe hP hspec q

/-! ### 2. One-Dimensional Maximal Dirichlet Kernel Bound -/

/-- One-dimensional dyadic maximal Dirichlet kernel
`D_r^*(t) = max_{0 ≤ n ≤ 2^r} ‖D_n(t)‖` on `AddCircle (2 * Real.pi)`. -/
def dirichletMaxKernel (r : ℕ) (t : AddCircle (2 * Real.pi)) : ℝ :=
  (Finset.Iic (2 ^ r)).sup' Finset.nonempty_Iic fun n ↦ ‖circleDirichletKernel n t‖

/-- Function-level definitional formula for `AddCircle.dirichletMaxKernel`. -/
theorem dirichletMaxKernel_def (r : ℕ) :
    dirichletMaxKernel r = fun t : AddCircle (2 * Real.pi) ↦
      (Finset.Iic (2 ^ r)).sup' Finset.nonempty_Iic fun n ↦ ‖circleDirichletKernel n t‖ := by
  rfl

@[simp, grind =]
theorem dirichletMaxKernel_apply (r : ℕ) (t : AddCircle (2 * Real.pi)) :
    dirichletMaxKernel r t =
      (Finset.Iic (2 ^ r)).sup' Finset.nonempty_Iic fun n ↦ ‖circleDirichletKernel n t‖ := by
  rfl

/-- Continuity of `AddCircle.dirichletMaxKernel r` on `AddCircle (2 * Real.pi)`. -/
@[fun_prop]
theorem continuous_dirichletMaxKernel (r : ℕ) : Continuous (dirichletMaxKernel r) := by
  rw [dirichletMaxKernel_def]
  exact continuous_finset_sup'_apply _ _ fun n _ ↦ (continuous_circleDirichletKernel n).norm

/-- Nonnegativity of `AddCircle.dirichletMaxKernel r t`. -/
theorem dirichletMaxKernel_nonneg (r : ℕ) (t : AddCircle (2 * Real.pi)) :
    0 ≤ dirichletMaxKernel r t :=
  (norm_nonneg (circleDirichletKernel 0 t)).trans <|
    Finset.le_sup' (fun n ↦ ‖circleDirichletKernel n t‖) (Finset.mem_Iic.mpr (Nat.zero_le _))

/-- Evenness `D_r^*(-t) = D_r^*(t)` of `AddCircle.dirichletMaxKernel`. -/
@[grind =]
theorem dirichletMaxKernel_neg (r : ℕ) (t : AddCircle (2 * Real.pi)) :
    dirichletMaxKernel r (-t) = dirichletMaxKernel r t := by
  simp only [dirichletMaxKernel_apply, circleDirichletKernel_neg]

/-- Pointwise domination `‖D_n(t)‖ ≤ D_r^*(t)` for `n ≤ 2^r`. -/
theorem le_dirichletMaxKernel {r n : ℕ} (hn : n ≤ 2 ^ r) (t : AddCircle (2 * Real.pi)) :
    ‖circleDirichletKernel n t‖ ≤ dirichletMaxKernel r t :=
  Finset.le_sup' (fun m ↦ ‖circleDirichletKernel m t‖) (Finset.mem_Iic.mpr hn)

/-- Uniform pointwise bound `‖D_n(t)‖ ≤ 2 n + 1` on `AddCircle (2 * Real.pi)`. -/
theorem norm_circleDirichletKernel_le_two_mul_add_one (n : ℕ) (t : AddCircle (2 * Real.pi)) :
    ‖circleDirichletKernel n t‖ ≤ 2 * (n : ℝ) + 1 := by
  rw [congr_fun (circleDirichletKernel_def (T := 2 * Real.pi) n) t]
  calc
    ‖∑ k ∈ Finset.Icc (-(n : ℤ)) n, fourier k t‖
        ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ‖fourier k t‖ := norm_sum_le _ _
    _ = ∑ _k ∈ Finset.Icc (-(n : ℤ)) n, (1 : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [fourier_apply, Circle.norm_coe]
    _ = 2 * (n : ℝ) + 1 := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one,
            show ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 by omega]
          push_cast; ring

/-- Off-origin pointwise bound `‖D_n(t)‖ ≤ π / ‖t‖` for `t ≠ 0` on `AddCircle (2 * Real.pi)`. -/
theorem norm_circleDirichletKernel_le_pi_div_norm (n : ℕ) {t : AddCircle (2 * Real.pi)}
    (ht : t ≠ 0) :
    ‖circleDirichletKernel n t‖ ≤ Real.pi / ‖t‖ := by
  obtain ⟨u, rfl, hu_abs, hu_le⟩ := exists_real_lift_norm_addCircle_two_pi t
  have hnorm_pos : 0 < ‖(u : AddCircle (2 * Real.pi))‖ := norm_pos_iff.mpr ht
  have harg_eq : Real.pi * u / (2 * Real.pi) = u / 2 := by
    field_simp [Real.pi_ne_zero]
  have hjordan : ‖(u : AddCircle (2 * Real.pi))‖ / Real.pi ≤ |Real.sin (u / 2)| := by
    have h0 : 0 ≤ |u| / 2 := by positivity
    have hpi : |u| / 2 ≤ Real.pi / 2 := by linarith
    have hsin := Real.mul_le_sin h0 hpi
    have hlhs : 2 / Real.pi * (|u| / 2) = ‖(u : AddCircle (2 * Real.pi))‖ / Real.pi := by
      rw [hu_abs]; field_simp [Real.pi_ne_zero]
    rw [hlhs] at hsin
    have habs_sin : |Real.sin (u / 2)| = Real.sin (|u| / 2) := by
      have hsin_pos : 0 ≤ Real.sin (|u| / 2) :=
        (div_nonneg hnorm_pos.le Real.pi_pos.le).trans hsin
      rcases le_total 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0, abs_of_nonneg (by rwa [abs_of_nonneg hu0] at hsin_pos)]
      · rw [abs_of_nonpos hu0, show u / 2 = -(-u / 2) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg (by rwa [abs_of_nonpos hu0] at hsin_pos)]
    rwa [habs_sin]
  have hsin_pos : 0 < |Real.sin (Real.pi * u / (2 * Real.pi))| := by
    rw [harg_eq]; exact (div_pos hnorm_pos Real.pi_pos).trans_le hjordan
  have hsin_ne : Real.sin (Real.pi * u / (2 * Real.pi)) ≠ 0 := abs_pos.mp hsin_pos
  rw [circleDirichletKernel_coe_of_sin_ne_zero n hsin_ne, Complex.norm_real, Real.norm_eq_abs,
    abs_div]
  calc
    |Real.sin ((2 * (n : ℝ) + 1) * Real.pi * u / (2 * Real.pi))| /
        |Real.sin (Real.pi * u / (2 * Real.pi))|
        ≤ 1 / (‖(u : AddCircle (2 * Real.pi))‖ / Real.pi) := by
          rw [harg_eq]
          exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _)
            (div_pos hnorm_pos Real.pi_pos) hjordan
    _ = Real.pi / ‖(u : AddCircle (2 * Real.pi))‖ := one_div_div _ _

private lemma dirichletMaxKernel_le_two_mul_two_pow_add_one (r : ℕ)
    (t : AddCircle (2 * Real.pi)) :
    dirichletMaxKernel r t ≤ 2 * (2 : ℝ) ^ r + 1 := by
  rw [dirichletMaxKernel_apply, Finset.sup'_le_iff]
  intro n hn
  have hn' : (n : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Finset.mem_Iic.mp hn
  linarith [norm_circleDirichletKernel_le_two_mul_add_one n t]

private lemma dirichletMaxKernel_le_pi_div_norm (r : ℕ) {t : AddCircle (2 * Real.pi)}
    (ht : t ≠ 0) :
    dirichletMaxKernel r t ≤ Real.pi / ‖t‖ := by
  rw [dirichletMaxKernel_apply, Finset.sup'_le_iff]
  exact fun n _ ↦ norm_circleDirichletKernel_le_pi_div_norm n ht

/-- **Logarithmic $L^1(\mathbb{T})$ growth bound** `∫_𝕋 D_r^*(t) dm_1(t) ≤ C (1 + r)` for the
maximal Dirichlet kernel `AddCircle.dirichletMaxKernel`. -/
theorem integral_dirichletMaxKernel_le :
    ∃ C > 0, ∀ r : ℕ,
      ∫ t : AddCircle (2 * Real.pi), dirichletMaxKernel r t ∂haarAddCircle ≤ C * (1 + (r : ℝ)) := by
  refine ⟨3 * Real.pi⁻¹ + Real.log Real.pi + Real.log 2, ?_, fun r ↦ ?_⟩
  · have hlog_pi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.two_le_pi])
    have hlog_two : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  · let g : ℝ → ℝ := fun x ↦ dirichletMaxKernel r (x : AddCircle (2 * Real.pi))
    have hg_cont : Continuous g :=
      (continuous_dirichletMaxKernel r).comp continuous_quotient_mk'
    have hlift : ∫ t : AddCircle (2 * Real.pi), dirichletMaxKernel r t ∂haarAddCircle =
        (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, g x := by
      rw [AddCircle.integral_haarAddCircle,
        ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi) (dirichletMaxKernel r),
        show -Real.pi + 2 * Real.pi = Real.pi by ring, smul_eq_mul]
    have heven : ∫ x in (-Real.pi)..Real.pi, g x = 2 * ∫ x in (0 : ℝ)..Real.pi, g x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi)]
      have hneg : ∫ x in (-Real.pi)..(0 : ℝ), g x = ∫ x in (0 : ℝ)..Real.pi, g x := by
        have hcomp := intervalIntegral.integral_comp_neg g (a := -Real.pi) (b := 0)
        rw [neg_zero, neg_neg] at hcomp
        have hfun : (fun x : ℝ ↦ g (-x)) = g := by
          ext x; simp only [g, AddCircle.coe_neg, dirichletMaxKernel_neg]
        rwa [hfun] at hcomp
      linarith
    have hhalf : ∫ t : AddCircle (2 * Real.pi), dirichletMaxKernel r t ∂haarAddCircle =
        Real.pi⁻¹ * ∫ x in (0 : ℝ)..Real.pi, g x := by
      rw [hlift, heven]; field_simp [Real.pi_ne_zero]
    set δ : ℝ := ((2 : ℝ) ^ r)⁻¹
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hδ_pos : 0 < δ := inv_pos.mpr h2r_pos
    have hδ_le_one : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hδ_le_pi : δ ≤ Real.pi := hδ_le_one.trans (by linarith [Real.two_le_pi])
    have hsplit : ∫ x in (0 : ℝ)..Real.pi, g x =
        (∫ x in (0 : ℝ)..δ, g x) + ∫ x in δ..Real.pi, g x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 δ) (hg_cont.intervalIntegrable δ Real.pi)).symm
    have hpart1 : ∫ x in (0 : ℝ)..δ, g x ≤ 3 := by
      have hmono := intervalIntegral.integral_mono_on hδ_pos.le
        (hg_cont.intervalIntegrable 0 δ) (intervalIntegrable_const (μ := volume))
        fun x _ ↦ dirichletMaxKernel_le_two_mul_two_pow_add_one r (x : AddCircle (2 * Real.pi))
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hcalc : δ * (2 * (2 : ℝ) ^ r + 1) = 2 + δ := by
        simp only [δ]; field_simp [h2r_pos.ne']
      linarith
    have hinv_cont : ContinuousOn (fun x : ℝ ↦ Real.pi * x⁻¹) (Set.uIcc δ Real.pi) := by
      rw [Set.uIcc_of_le hδ_le_pi]
      exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx ↦ (hδ_pos.trans_le hx.1).ne')
    have hpart2 : ∫ x in δ..Real.pi, g x ≤ Real.pi * (Real.log Real.pi + (r : ℝ) * Real.log 2) := by
      have hmono : ∫ x in δ..Real.pi, g x ≤ ∫ x in δ..Real.pi, Real.pi * x⁻¹ := by
        refine intervalIntegral.integral_mono_on hδ_le_pi
          (hg_cont.intervalIntegrable δ Real.pi)
          (hinv_cont.intervalIntegrable (μ := volume)) fun x hx ↦ ?_
        have hx_pos : 0 < x := hδ_pos.trans_le hx.1
        have habs_half : |x| ≤ |2 * Real.pi| / 2 := by
          rw [abs_of_pos hx_pos, abs_of_pos Real.two_pi_pos]; linarith [hx.2]
        have hnorm_x : ‖(x : AddCircle (2 * Real.pi))‖ = x := by
          rw [(AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne').mpr habs_half,
            abs_of_pos hx_pos]
        have hx_ne : (x : AddCircle (2 * Real.pi)) ≠ 0 :=
          norm_ne_zero_iff.mp (hnorm_x.symm ▸ hx_pos.ne')
        exact (dirichletMaxKernel_le_pi_div_norm r hx_ne).trans_eq
          (by rw [hnorm_x, div_eq_mul_inv])
      have hftc : ∫ x in δ..Real.pi, x⁻¹ = Real.log Real.pi - Real.log δ := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ ?_)
          ((continuousOn_inv₀.mono fun x hx ↦ ?_).intervalIntegrable (μ := volume))
        · rw [Set.uIcc_of_le hδ_le_pi] at hx
          exact Real.hasDerivAt_log (hδ_pos.trans_le hx.1).ne'
        · rw [Set.uIcc_of_le hδ_le_pi] at hx
          exact (hδ_pos.trans_le hx.1).ne'
      have hlog_δ : Real.log δ = -(r : ℝ) * Real.log 2 := by
        simp only [δ, Real.log_inv, Real.log_pow]; ring
      rw [intervalIntegral.integral_const_mul, hftc, hlog_δ] at hmono
      linarith
    rw [hhalf, hsplit]
    have hsum : Real.pi⁻¹ * ((∫ x in (0 : ℝ)..δ, g x) + ∫ x in δ..Real.pi, g x) ≤
        (3 * Real.pi⁻¹ + Real.log Real.pi) + Real.log 2 * (r : ℝ) := by
      calc
        Real.pi⁻¹ * ((∫ x in (0 : ℝ)..δ, g x) + ∫ x in δ..Real.pi, g x)
            ≤ Real.pi⁻¹ * (3 + Real.pi * (Real.log Real.pi + (r : ℝ) * Real.log 2)) :=
              mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (inv_nonneg.mpr Real.pi_pos.le)
        _ = (3 * Real.pi⁻¹ + Real.log Real.pi) + Real.log 2 * (r : ℝ) := by
              field_simp [Real.pi_ne_zero]; ring
    have hlog_pi : 0 ≤ Real.log Real.pi := (Real.log_pos (by linarith [Real.two_le_pi])).le
    have hlog_two : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    have hpi_inv : 0 ≤ 3 * Real.pi⁻¹ := by positivity
    have hr_nonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith

/-! ### 3. Quantitative $L^1$, $L^2$, and $L^p$ Finite Maximal Estimates -/

private def prodDirichletMaxKernel (d r : ℕ) (z : PeriodicTorus d) : ℝ :=
  ∏ j : Fin d, dirichletMaxKernel r (z j)

private lemma continuous_prodDirichletMaxKernel (d r : ℕ) :
    Continuous (prodDirichletMaxKernel d r) := by
  unfold prodDirichletMaxKernel; fun_prop

private lemma prodDirichletMaxKernel_nonneg (d r : ℕ) (z : PeriodicTorus d) :
    0 ≤ prodDirichletMaxKernel d r z :=
  Finset.prod_nonneg fun j _ ↦ dirichletMaxKernel_nonneg r (z j)

private lemma norm_rectDirichletKernel_le_prodDirichletMaxKernel {d r : ℕ} {n : Fin d → ℕ}
    (hn : ∀ j : Fin d, n j ≤ 2 ^ r) (z : PeriodicTorus d) :
    ‖rectDirichletKernel n z‖ ≤ prodDirichletMaxKernel d r z := by
  rw [rectDirichletKernel_apply, norm_prod, prodDirichletMaxKernel]
  gcongr with j
  exact le_dirichletMaxKernel (hn j) (z j)

private lemma integral_prodDirichletMaxKernel (d r : ℕ) :
    ∫ z : PeriodicTorus d, prodDirichletMaxKernel d r z ∂periodicTorusHaar d =
      (∫ t : AddCircle (2 * Real.pi), dirichletMaxKernel r t ∂haarAddCircle) ^ d := by
  unfold prodDirichletMaxKernel
  rw [integral_periodicTorusHaar_fintype_prod
    (fun _ t ↦ dirichletMaxKernel r t), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **$L^1(\mathbb{T}^d)$ bound for `AddCircle.finiteRectMaximal`**: there exists `C > 0`
depending only on `d` such that `‖ℳ_r f‖_1 ≤ C (1 + r)^d ‖f‖_1` for every `r : ℕ` and
`f ∈ L^1(\mathbb{T}^d)`. -/
theorem exists_periodicLpNorm_one_finiteRectMaximal_le (d : ℕ) :
    ∃ C > 0, ∀ (r : ℕ) (f : PeriodicTorus d → ℂ),
      Integrable f (periodicTorusHaar d) →
        periodicLpNorm 1 (fun x ↦ (finiteRectMaximal r f x : ℂ)) ≤
          C * (1 + (r : ℝ)) ^ d * periodicLpNorm 1 f := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := integral_dirichletMaxKernel_le
  refine ⟨C₁ ^ d, pow_pos hC₁_pos d, fun r f hf ↦ ?_⟩
  let K : PeriodicTorus d → ℝ := prodDirichletMaxKernel d r
  have hK_cont : Continuous K := continuous_prodDirichletMaxKernel d r
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
  have hslice_int (x : PeriodicTorus d) :
      Integrable (fun y ↦ K (x - y) * ‖f y‖) (periodicTorusHaar d) :=
    hf.norm.bdd_smul B (hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hB (x - y) (Set.mem_univ _))
  have hpoint (x : PeriodicTorus d) :
      finiteRectMaximal r f x ≤ ∫ y, K (x - y) * ‖f y‖ ∂periodicTorusHaar d := by
    rw [finiteRectMaximal_le_iff]
    intro n hn
    rw [rectPartialSum_eq_multiCircleConv n hf x, multiCircleConv_eq_swap]
    refine norm_integral_le_of_norm_le (hslice_int x) (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_rectDirichletKernel_le_prodDirichletMaxKernel (mem_dyadicFreqCube.mp hn) (x - y))
      (norm_nonneg _)
  have hprod_int : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ K (p.1 - p.2) * ‖f p.2‖)
      ((periodicTorusHaar d).prod (periodicTorusHaar d)) := by
    have hf_prod : Integrable (fun p : PeriodicTorus d × PeriodicTorus d ↦ ‖f p.2‖)
        ((periodicTorusHaar d).prod (periodicTorusHaar d)) :=
      ((integrable_const (1 : ℝ)).mul_prod hf.norm).congr
        (Eventually.of_forall fun p ↦ one_mul _)
    exact hf_prod.bdd_smul B (hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hB (p.1 - p.2) (Set.mem_univ _))
  have hM_int : Integrable (fun x ↦ (finiteRectMaximal r f x : ℂ)) (periodicTorusHaar d) :=
    (memLp_finiteRectMaximal_ofReal r f 1).integrable le_rfl
  have hM_real_int : Integrable (finiteRectMaximal r f) (periodicTorusHaar d) :=
    (continuous_finiteRectMaximal r f).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlhs : periodicLpNorm 1 (fun x ↦ (finiteRectMaximal r f x : ℂ)) =
      ∫ x, finiteRectMaximal r f x ∂periodicTorusHaar d := by
    rw [periodicLpNorm_one_eq_integral_norm hM_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (finiteRectMaximal_nonneg r f x)])
  rw [hlhs]
  calc
    ∫ x, finiteRectMaximal r f x ∂periodicTorusHaar d
        ≤ ∫ x, (∫ y, K (x - y) * ‖f y‖ ∂periodicTorusHaar d) ∂periodicTorusHaar d :=
          integral_mono hM_real_int hprod_int.integral_prod_left hpoint
    _ = ∫ y, (∫ x, K (x - y) * ‖f y‖ ∂periodicTorusHaar d) ∂periodicTorusHaar d :=
          integral_integral_swap hprod_int
    _ = (∫ z, K z ∂periodicTorusHaar d) * periodicLpNorm 1 f := by
          have hinner (y : PeriodicTorus d) :
              (∫ x, K (x - y) * ‖f y‖ ∂periodicTorusHaar d) =
                (∫ z, K z ∂periodicTorusHaar d) * ‖f y‖ := by
            rw [integral_mul_const, integral_sub_right_eq_self K y]
          simp_rw [hinner]
          rw [integral_const_mul, periodicLpNorm_one_eq_integral_norm hf]
    _ ≤ C₁ ^ d * (1 + (r : ℝ)) ^ d * periodicLpNorm 1 f := by
          refine mul_le_mul_of_nonneg_right ?_ (periodicLpNorm_nonneg 1 f)
          rw [integral_prodDirichletMaxKernel d r, ← mul_pow]
          exact pow_le_pow_left₀
            (integral_nonneg fun t ↦ dirichletMaxKernel_nonneg r t) (hC₁ r) d

private def maxSelectorAux {d : ℕ} (r : ℕ) (f : PeriodicTorus d → ℂ) :
    List (Fin d → ℕ) → PeriodicTorus d → Fin d → ℕ
  | [], _ => 0
  | n :: rest, x =>
      have := Classical.propDecidable (finiteRectMaximal r f x ≤ ‖rectPartialSum n f x‖)
      if finiteRectMaximal r f x ≤ ‖rectPartialSum n f x‖ then n
      else maxSelectorAux r f rest x

private lemma measurableSet_maxSelectorAux_eq {d : ℕ} (r : ℕ) (f : PeriodicTorus d → ℂ) :
    ∀ (L : List (Fin d → ℕ)) (m : Fin d → ℕ),
      MeasurableSet {x : PeriodicTorus d | maxSelectorAux r f L x = m}
  | [], m => by
      by_cases hm : (0 : Fin d → ℕ) = m
      · simp [maxSelectorAux, hm]
      · simp [maxSelectorAux, hm]
  | n :: rest, m => by
      let A : Set (PeriodicTorus d) := {x | finiteRectMaximal r f x ≤ ‖rectPartialSum n f x‖}
      have hA : MeasurableSet A :=
        (isClosed_le (continuous_finiteRectMaximal r f)
          (continuous_rectPartialSum n f).norm).measurableSet
      have hrec := measurableSet_maxSelectorAux_eq r f rest m
      have hset : {x : PeriodicTorus d | maxSelectorAux r f (n :: rest) x = m} =
          (if n = m then A else ∅) ∪ (Aᶜ ∩ {x | maxSelectorAux r f rest x = m}) := by
        ext x
        change (have := Classical.propDecidable (finiteRectMaximal r f x ≤ ‖rectPartialSum n f x‖)
          if finiteRectMaximal r f x ≤ ‖rectPartialSum n f x‖ then n
          else maxSelectorAux r f rest x) = m ↔
          x ∈ (if n = m then A else ∅) ∪ (Aᶜ ∩ {x | maxSelectorAux r f rest x = m})
        by_cases hx : finiteRectMaximal r f x ≤ ‖rectPartialSum n f x‖
        · rw [ite_eq_left hx]
          have hxA : x ∈ A := hx
          by_cases hnm : n = m <;> simp [hnm, hxA]
        · rw [ite_eq_right hx]
          have hxA : x ∉ A := hx
          by_cases hnm : n = m <;> simp [hnm, hxA]
      rw [hset]
      refine MeasurableSet.union ?_ (hA.compl.inter hrec)
      by_cases hnm : n = m <;> simp [hnm, hA]

private lemma maxSelectorAux_spec {d : ℕ} (r : ℕ) (f : PeriodicTorus d → ℂ) :
    ∀ {L : List (Fin d → ℕ)} {x : PeriodicTorus d},
      (∀ n ∈ L, n ∈ dyadicFreqCube d r) →
      (∃ n ∈ L, finiteRectMaximal r f x ≤ ‖rectPartialSum n f x‖) →
      maxSelectorAux r f L x ∈ dyadicFreqCube d r ∧
        finiteRectMaximal r f x ≤ ‖rectPartialSum (maxSelectorAux r f L x) f x‖
  | [], _, _, ⟨_, hmem, _⟩ => nomatch hmem
  | n :: rest, x, hsub, hex => by
      by_cases hx : finiteRectMaximal r f x ≤ ‖rectPartialSum n f x‖
      · dsimp only [maxSelectorAux]
        rw [ite_eq_left hx]
        exact ⟨hsub n List.mem_cons_self, hx⟩
      · dsimp only [maxSelectorAux]
        rw [ite_eq_right hx]
        rcases hex with ⟨m, hm, hmx⟩
        rcases List.mem_cons.mp hm with rfl | hm_rest
        · exact absurd hmx hx
        · exact maxSelectorAux_spec r f (fun k hk ↦ hsub k (List.mem_cons_of_mem n hk))
            ⟨m, hm_rest, hmx⟩

private lemma exists_measurable_selector_finiteRectMaximal {d : ℕ} (r : ℕ)
    (f : PeriodicTorus d → ℂ) :
    ∃ sel : PeriodicTorus d → Fin d → ℕ,
      (∀ m : Fin d → ℕ, MeasurableSet {x : PeriodicTorus d | sel x = m}) ∧
      (∀ x : PeriodicTorus d, sel x ∈ dyadicFreqCube d r) ∧
      (∀ x : PeriodicTorus d, ‖rectPartialSum (sel x) f x‖ = finiteRectMaximal r f x) := by
  let L := (dyadicFreqCube d r).toList
  refine ⟨maxSelectorAux r f L, measurableSet_maxSelectorAux_eq r f L, ?_, ?_⟩
  · intro x
    obtain ⟨n, hn, heq⟩ := exists_mem_dyadicFreqCube_eq_finiteRectMaximal r f x
    exact (maxSelectorAux_spec r f (fun m hm ↦ Finset.mem_toList.mp hm)
      ⟨n, Finset.mem_toList.mpr hn, heq.symm.le⟩).1
  · intro x
    obtain ⟨n, hn, heq⟩ := exists_mem_dyadicFreqCube_eq_finiteRectMaximal r f x
    have hspec := maxSelectorAux_spec r f (fun m hm ↦ Finset.mem_toList.mp hm)
      ⟨n, Finset.mem_toList.mpr hn, heq.symm.le⟩
    exact le_antisymm (le_finiteRectMaximal (mem_dyadicFreqCube.mp hspec.1) f x) hspec.2

private lemma measurable_of_dyadic_selector {d r : ℕ}
    {sel : PeriodicTorus d → Fin d → ℕ}
    (hsel_meas : ∀ m : Fin d → ℕ, MeasurableSet {x : PeriodicTorus d | sel x = m})
    (hsel_mem : ∀ x : PeriodicTorus d, sel x ∈ dyadicFreqCube d r)
    (H : (Fin d → ℕ) → PeriodicTorus d → ℂ) (hH : ∀ m ∈ dyadicFreqCube d r, Continuous (H m)) :
    Measurable fun x : PeriodicTorus d ↦ H (sel x) x := by
  have heq : (fun x : PeriodicTorus d ↦ H (sel x) x) =
      fun x ↦ ∑ m ∈ dyadicFreqCube d r, {y : PeriodicTorus d | sel y = m}.indicator (H m) x := by
    ext x
    rw [Finset.sum_eq_single (sel x)]
    · simp [Set.indicator_of_mem]
    · intro m _ hmx
      exact Set.indicator_of_notMem (by simpa [eq_comm] using hmx) _
    · intro hnot
      exact absurd (hsel_mem x) hnot
  rw [heq]
  exact Finset.measurable_sum (dyadicFreqCube d r) fun m hm ↦
    (hH m hm).measurable.indicator (hsel_meas m)

private lemma integral_prodDirichletMaxKernel_quadratic_le {d r : ℕ} {u : PeriodicTorus d → ℝ}
    (hu_cont : Continuous u) :
    ∫ x, (∫ y, u x * u y * prodDirichletMaxKernel d r (x - y) ∂periodicTorusHaar d)
        ∂periodicTorusHaar d ≤
      (∫ t : AddCircle (2 * Real.pi), dirichletMaxKernel r t ∂haarAddCircle) ^ d *
        ∫ x, u x ^ 2 ∂periodicTorusHaar d := by
  let μ := periodicTorusHaar d
  let K := prodDirichletMaxKernel d r
  have hK_cont : Continuous K := continuous_prodDirichletMaxKernel d r
  have hmaj_prod : Integrable
      (fun p : PeriodicTorus d × PeriodicTorus d ↦ u p.1 * u p.2 * K (p.1 - p.2)) (μ.prod μ) :=
    (((hu_cont.comp continuous_fst).mul (hu_cont.comp continuous_snd)).mul
      (hK_cont.comp (continuous_fst.sub continuous_snd))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h1_prod : Integrable
      (fun p : PeriodicTorus d × PeriodicTorus d ↦ u p.1 ^ 2 * K (p.1 - p.2)) (μ.prod μ) :=
    (((hu_cont.pow 2).comp continuous_fst).mul
      (hK_cont.comp (continuous_fst.sub continuous_snd))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h2_prod : Integrable
      (fun p : PeriodicTorus d × PeriodicTorus d ↦ u p.2 ^ 2 * K (p.1 - p.2)) (μ.prod μ) :=
    (((hu_cont.pow 2).comp continuous_snd).mul
      (hK_cont.comp (continuous_fst.sub continuous_snd))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hle_prod : 2 * ∫ p : PeriodicTorus d × PeriodicTorus d, u p.1 * u p.2 * K (p.1 - p.2)
      ∂(μ.prod μ) ≤
      ∫ p : PeriodicTorus d × PeriodicTorus d,
        (u p.1 ^ 2 * K (p.1 - p.2) + u p.2 ^ 2 * K (p.1 - p.2)) ∂(μ.prod μ) := by
    rw [← integral_const_mul]
    refine integral_mono (hmaj_prod.const_mul 2) (h1_prod.add h2_prod) fun p ↦ ?_
    have hK_nn : 0 ≤ K (p.1 - p.2) := prodDirichletMaxKernel_nonneg d r (p.1 - p.2)
    dsimp only; nlinarith [sq_nonneg (u p.1 - u p.2)]
  have heval1 : ∫ x, (∫ y, u x ^ 2 * K (x - y) ∂μ) ∂μ = (∫ z, K z ∂μ) * ∫ x, u x ^ 2 ∂μ := by
    simp_rw [integral_const_mul, integral_sub_left_eq_self K μ, integral_mul_const, mul_comm]
  have heval2 : ∫ x, (∫ y, u y ^ 2 * K (x - y) ∂μ) ∂μ = (∫ z, K z ∂μ) * ∫ x, u x ^ 2 ∂μ := by
    rw [integral_integral_swap h2_prod]
    simp_rw [integral_const_mul, integral_sub_right_eq_self K, integral_mul_const, mul_comm]
  rw [integral_prod _ hmaj_prod, integral_add h1_prod h2_prod,
    integral_prod _ h1_prod, integral_prod _ h2_prod] at hle_prod
  dsimp only at hle_prod
  rw [heval1, heval2, integral_prodDirichletMaxKernel d r] at hle_prod
  linarith

private lemma sum_norm_sq_selector_coeff_le {d r : ℕ} {g : PeriodicTorus d → ℂ}
    {u : PeriodicTorus d → ℝ} {sel : PeriodicTorus d → Fin d → ℕ}
    (hu_cont : Continuous u) (hu_nn : ∀ x, 0 ≤ u x) (hg_norm : ∀ x, ‖g x‖ = u x)
    (hsel_mem : ∀ x, sel x ∈ dyadicFreqCube d r)
    (hgψ_int : ∀ k : Fin d → ℤ, Integrable (fun x ↦ conj (g x) *
      if ∀ j : Fin d, |k j| ≤ (sel x j : ℤ) then multiFourier k x else 0)
      (periodicTorusHaar d)) :
    ∑ k ∈ rectFreqBox (fun _ : Fin d ↦ 2 ^ r),
      ‖∫ x, conj (g x) *
        (if ∀ j : Fin d, |k j| ≤ (sel x j : ℤ) then multiFourier k x else 0)
        ∂periodicTorusHaar d‖ ^ 2 ≤
      ∫ x, (∫ y, u x * u y * prodDirichletMaxKernel d r (x - y) ∂periodicTorusHaar d)
        ∂periodicTorusHaar d := by
  classical
  let μ := periodicTorusHaar d
  let K := prodDirichletMaxKernel d r
  have hK_cont : Continuous K := continuous_prodDirichletMaxKernel d r
  let S : Finset (Fin d → ℤ) := rectFreqBox (fun _ : Fin d ↦ 2 ^ r)
  let ψ : (Fin d → ℤ) → PeriodicTorus d → ℂ := fun k x ↦
    if ∀ j : Fin d, |k j| ≤ (sel x j : ℤ) then multiFourier k x else 0
  let c : (Fin d → ℤ) → ℂ := fun k ↦ ∫ x, conj (g x) * ψ k x ∂μ
  have hck (k : Fin d → ℤ) : ((‖c k‖ ^ 2 : ℝ) : ℂ) =
      ∫ x, (∫ y, (conj (g x) * ψ k x) * (g y * conj (ψ k y)) ∂μ) ∂μ := by
    have hconj_c : conj (c k) = ∫ y, g y * conj (ψ k y) ∂μ := by
      rw [← integral_conj]; exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hconj_c, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (integral_const_mul _ _).symm)
  have hslice_y (k : Fin d → ℤ) (x : PeriodicTorus d) :
      Integrable (fun y ↦ (conj (g x) * ψ k x) * (g y * conj (ψ k y))) μ := by
    have heq : (fun y ↦ (conj (g x) * ψ k x) * (g y * conj (ψ k y))) =
        fun y ↦ (conj (g x) * ψ k x) * conj (conj (g y) * ψ k y) := by ext y; simp
    rw [heq]; exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hgψ_int k)).const_mul _
  have hslice_x (k : Fin d → ℤ) :
      Integrable (fun x ↦ ∫ y, (conj (g x) * ψ k x) * (g y * conj (ψ k y)) ∂μ) μ := by
    have heq : (fun x ↦ ∫ y, (conj (g x) * ψ k x) * (g y * conj (ψ k y)) ∂μ) =
        fun x ↦ (conj (g x) * ψ k x) * (∫ y, g y * conj (ψ k y) ∂μ) :=
      funext fun x ↦ integral_const_mul _ _
    rw [heq]; exact (hgψ_int k).mul_const _
  have hc_sum_eq : ∑ k ∈ S, ((‖c k‖ ^ 2 : ℝ) : ℂ) =
      ∫ x, (∫ y, conj (g x) * g y *
        rectDirichletKernel (fun j ↦ min (sel x j) (sel y j)) (x - y) ∂μ) ∂μ := by
    simp_rw [hck]
    rw [← integral_finsetSum S fun k _ ↦ hslice_x k]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [← integral_finsetSum S fun k _ ↦ hslice_y k x]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    have hker : ∑ k ∈ S, (conj (g x) * ψ k x) * (g y * conj (ψ k y)) =
        conj (g x) * g y * ∑ k ∈ S, ψ k x * conj (ψ k y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hker]; congr 1
    let mxy : Fin d → ℕ := fun j ↦ min (sel x j) (sel y j)
    have hmxy_sub : rectFreqBox mxy ⊆ S :=
      rectFreqBox_mono fun j ↦ (min_le_left _ _).trans (mem_dyadicFreqCube.mp (hsel_mem x) j)
    have hterm : ∑ k ∈ S, ψ k x * conj (ψ k y) =
        ∑ k ∈ S, if k ∈ rectFreqBox mxy then multiFourier k (x - y) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [ψ, mxy]; simp only [mem_rectFreqBox]
      by_cases hx : ∀ j : Fin d, |k j| ≤ (sel x j : ℤ)
      · by_cases hy : ∀ j : Fin d, |k j| ≤ (sel y j : ℤ)
        · have hmin : ∀ j : Fin d, |k j| ≤ ((min (sel x j) (sel y j) : ℕ) : ℤ) := fun j ↦ by
            have := hx j; have := hy j; omega
          rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left hmin, ← multiFourier_neg,
            ← multiFourier_sub_right]
        · have hnot : ¬ ∀ j : Fin d, |k j| ≤ ((min (sel x j) (sel y j) : ℕ) : ℤ) := fun h ↦
            hy fun j ↦ (h j).trans (Nat.cast_le.mpr (min_le_right _ _))
          rw [ite_eq_right hy, ite_eq_right hnot, map_zero, mul_zero]
      · have hnot : ¬ ∀ j : Fin d, |k j| ≤ ((min (sel x j) (sel y j) : ℕ) : ℤ) := fun h ↦
          hx fun j ↦ (h j).trans (Nat.cast_le.mpr (min_le_left _ _))
        rw [ite_eq_right hx, ite_eq_right hnot, zero_mul]
    rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hmxy_sub, ← rectDirichletKernel_eq_sum_multiFourier]
  have hnorm_sum : ‖∑ k ∈ S, ((‖c k‖ ^ 2 : ℝ) : ℂ)‖ = ∑ k ∈ S, ‖c k‖ ^ 2 := by
    rw [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hmaj_prod : Integrable
      (fun p : PeriodicTorus d × PeriodicTorus d ↦ u p.1 * u p.2 * K (p.1 - p.2)) (μ.prod μ) :=
    (((hu_cont.comp continuous_fst).mul (hu_cont.comp continuous_snd)).mul
      (hK_cont.comp (continuous_fst.sub continuous_snd))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hmaj_slice (x : PeriodicTorus d) : Integrable (fun y ↦ u x * u y * K (x - y)) μ :=
    ((continuous_const.mul hu_cont).mul
      (hK_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← hnorm_sum, hc_sum_eq]
  refine norm_integral_le_of_norm_le hmaj_prod.integral_prod_left (Eventually.of_forall fun x ↦ ?_)
  refine norm_integral_le_of_norm_le (hmaj_slice x) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, hg_norm x, hg_norm y]
  exact mul_le_mul_of_nonneg_left
    (norm_rectDirichletKernel_le_prodDirichletMaxKernel
      (fun j ↦ (min_le_left _ _).trans (mem_dyadicFreqCube.mp (hsel_mem x) j)) (x - y))
    (mul_nonneg (hu_nn x) (hu_nn y))

/-- **$L^2(\mathbb{T}^d)$ bound for `AddCircle.finiteRectMaximal`** via the
Kolmogorov--Seliverstov--Plessner $T T^*$ method: there exists `C > 0` depending only on `d` such
that `‖ℳ_r f‖_2 ≤ C (1 + r)^{d/2} ‖f‖_2` for every `r : ℕ` and `f ∈ L^2(\mathbb{T}^d)`. -/
theorem exists_periodicLpNorm_two_finiteRectMaximal_le (d : ℕ) :
    ∃ C > 0, ∀ (r : ℕ) (f : PeriodicTorus d → ℂ),
      MemLp f 2 (periodicTorusHaar d) →
        periodicLpNorm 2 (fun x ↦ (finiteRectMaximal r f x : ℂ)) ≤
          C * (1 + (r : ℝ)) ^ ((d : ℝ) / 2) * periodicLpNorm 2 f := by
  classical
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := integral_dirichletMaxKernel_le
  refine ⟨C₁ ^ ((d : ℝ) / 2), Real.rpow_pos_of_pos hC₁_pos _, fun r f hf ↦ ?_⟩
  let μ := periodicTorusHaar d
  obtain ⟨sel, hsel_meas, hsel_mem, hsel_eq⟩ := exists_measurable_selector_finiteRectMaximal r f
  let u : PeriodicTorus d → ℝ := finiteRectMaximal r f
  have hu_cont : Continuous u := continuous_finiteRectMaximal r f
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu_cont.continuousOn
  have hB_nonneg : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0 (Set.mem_univ 0))
  let g : PeriodicTorus d → ℂ := fun x ↦ rectPartialSum (sel x) f x
  have hg_meas : Measurable g :=
    measurable_of_dyadic_selector hsel_meas hsel_mem (fun m x ↦ rectPartialSum m f x)
      fun m _ ↦ continuous_rectPartialSum m f
  let ψ : (Fin d → ℤ) → PeriodicTorus d → ℂ := fun k x ↦
    if ∀ j : Fin d, |k j| ≤ (sel x j : ℤ) then multiFourier k x else 0
  have hψ_meas (k : Fin d → ℤ) : Measurable (ψ k) :=
    measurable_of_dyadic_selector hsel_meas hsel_mem
      (fun m x ↦ if ∀ j : Fin d, |k j| ≤ (m j : ℤ) then multiFourier k x else 0) fun m _ ↦ by
        by_cases hkm : ∀ j : Fin d, |k j| ≤ (m j : ℤ)
        · exact (continuous_multiFourier k).congr fun x ↦ (ite_eq_left hkm).symm
        · exact continuous_const.congr fun x ↦ (ite_eq_right hkm).symm
  let S : Finset (Fin d → ℤ) := rectFreqBox (fun _ : Fin d ↦ 2 ^ r)
  let c : (Fin d → ℤ) → ℂ := fun k ↦ ∫ x, conj (g x) * ψ k x ∂μ
  have hgψ_int (k : Fin d → ℤ) : Integrable (fun x ↦ conj (g x) * ψ k x) μ := by
    refine Integrable.of_bound
      ((Complex.continuous_conj.measurable.comp hg_meas).mul (hψ_meas k)).aestronglyMeasurable B
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_conj, hsel_eq x]
    have hψ_le : ‖ψ k x‖ ≤ 1 := by
      dsimp only [ψ]; split_ifs; exacts [(norm_multiFourier k x).le, by simp]
    exact (mul_le_mul ((le_abs_self _).trans (hB x (Set.mem_univ x))) hψ_le
      (norm_nonneg _) hB_nonneg).trans_eq (mul_one B)
  let I : ℝ := ∫ x, u x ^ 2 ∂μ
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hI_linear : ((I : ℝ) : ℂ) = ∑ k ∈ S, multiFourierCoeff f k * c k := by
    have hpoint (x : PeriodicTorus d) :
        ((u x ^ 2 : ℝ) : ℂ) = ∑ k ∈ S, multiFourierCoeff f k * (conj (g x) * ψ k x) := by
      have hgg : ((u x ^ 2 : ℝ) : ℂ) = conj (g x) * g x := by
        dsimp only [u, g]; rw [← hsel_eq x, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hsub : rectFreqBox (sel x) ⊆ S :=
        rectFreqBox_mono (mem_dyadicFreqCube.mp (hsel_mem x))
      have hg_sum : g x = ∑ k ∈ S, multiFourierCoeff f k * ψ k x := by
        dsimp only [g, ψ]; rw [rectPartialSum_apply]
        have h1 : ∑ k ∈ S, multiFourierCoeff f k *
            (if ∀ j : Fin d, |k j| ≤ (sel x j : ℤ) then multiFourier k x else 0) =
            ∑ k ∈ S, if k ∈ rectFreqBox (sel x) then multiFourierCoeff f k * multiFourier k x
              else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by simp only [mem_rectFreqBox]; split_ifs <;> ring
        rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      rw [hgg, hg_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [I]; rw [← integral_complex_ofReal]; simp_rw [hpoint]
    rw [integral_finsetSum S fun k _ ↦ (hgψ_int k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hI_cs : I ^ 2 ≤ periodicLpNorm 2 f ^ 2 * ∑ k ∈ S, ‖c k‖ ^ 2 := by
    have hI_le : I ≤ ∑ k ∈ S, ‖multiFourierCoeff f k‖ * ‖c k‖ := by
      have hnorm : ‖((I : ℝ) : ℂ)‖ = I := by rw [Complex.norm_real, Real.norm_of_nonneg hI_nonneg]
      rw [← hnorm, hI_linear]
      exact (norm_sum_le S _).trans (Finset.sum_le_sum fun _ _ ↦ le_of_eq (norm_mul _ _))
    refine (pow_le_pow_left₀ hI_nonneg hI_le 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    rw [periodicLpNorm_two_sq_eq_integral_norm_sq hf]; exact sum_norm_sq_multiFourierCoeff_le S hf
  have hc_sum_le : ∑ k ∈ S, ‖c k‖ ^ 2 ≤ (C₁ * (1 + (r : ℝ))) ^ d * I :=
    (sum_norm_sq_selector_coeff_le hu_cont (finiteRectMaximal_nonneg r f) hsel_eq hsel_mem
      hgψ_int).trans <| (integral_prodDirichletMaxKernel_quadratic_le hu_cont).trans <|
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (integral_nonneg fun t ↦ dirichletMaxKernel_nonneg r t) (hC₁ r) d)
        hI_nonneg
  have hM2_sq : periodicLpNorm 2 (fun x ↦ (u x : ℂ)) ^ 2 = I := by
    rw [periodicLpNorm_two_sq_eq_integral_norm_sq (memLp_finiteRectMaximal_ofReal r f 2)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (finiteRectMaximal_nonneg r f x)])
  have hmain_sq : I ^ 2 ≤ periodicLpNorm 2 f ^ 2 * ((C₁ * (1 + (r : ℝ))) ^ d * I) :=
    hI_cs.trans (mul_le_mul_of_nonneg_left hc_sum_le (sq_nonneg _))
  set M₂ : ℝ := periodicLpNorm 2 (fun x ↦ (u x : ℂ))
  have hM₂_nonneg : 0 ≤ M₂ := periodicLpNorm_nonneg 2 _
  have hrhs_nn : 0 ≤ C₁ ^ ((d : ℝ) / 2) * (1 + (r : ℝ)) ^ ((d : ℝ) / 2) * periodicLpNorm 2 f :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hC₁_pos.le _) (by positivity))
      (periodicLpNorm_nonneg 2 f)
  rcases eq_or_lt_of_le hI_nonneg with hI0 | hI_pos
  · rwa [sq_eq_zero_iff.mp (hM2_sq.trans hI0.symm)]
  · have hI_le_bound : I ≤ (C₁ * (1 + (r : ℝ))) ^ d * periodicLpNorm 2 f ^ 2 := by nlinarith
    have hrhs_sq : (C₁ ^ ((d : ℝ) / 2) * (1 + (r : ℝ)) ^ ((d : ℝ) / 2) * periodicLpNorm 2 f) ^ 2 =
        (C₁ * (1 + (r : ℝ))) ^ d * periodicLpNorm 2 f ^ 2 := by
      have h1r_nn : (0 : ℝ) ≤ 1 + (r : ℝ) := by positivity
      rw [← Real.mul_rpow hC₁_pos.le h1r_nn, mul_pow, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (mul_nonneg hC₁_pos.le h1r_nn), Nat.cast_ofNat,
        div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    rw [← hM2_sq, ← hrhs_sq] at hI_le_bound; nlinarith

private def safeFiniteRectMaximal {d : ℕ} (r : ℕ) (g : PeriodicTorus d → ℂ)
    (x : PeriodicTorus d) : ℝ≥0∞ :=
  have := Classical.propDecidable (Integrable g (periodicTorusHaar d))
  if Integrable g (periodicTorusHaar d) then ‖(finiteRectMaximal r g x : ℂ)‖ₑ else ⊤

private lemma safeFiniteRectMaximal_of_integrable {d : ℕ} (r : ℕ) {g : PeriodicTorus d → ℂ}
    (hg : Integrable g (periodicTorusHaar d)) (x : PeriodicTorus d) :
    safeFiniteRectMaximal r g x = ‖(finiteRectMaximal r g x : ℂ)‖ₑ := by
  simp [safeFiniteRectMaximal, hg]

private lemma safeFiniteRectMaximal_add_le {d : ℕ} (r : ℕ) (g h : PeriodicTorus d → ℂ)
    (x : PeriodicTorus d) :
    safeFiniteRectMaximal r (g + h) x ≤
      safeFiniteRectMaximal r g x + safeFiniteRectMaximal r h x := by
  by_cases hg : Integrable g (periodicTorusHaar d)
  · by_cases hh : Integrable h (periodicTorusHaar d)
    · rw [safeFiniteRectMaximal_of_integrable r (hg.add hh) x,
        safeFiniteRectMaximal_of_integrable r hg x, safeFiniteRectMaximal_of_integrable r hh x]
      have h1 (z : ℝ) (hz : 0 ≤ z) : ‖(z : ℂ)‖ₑ = ENNReal.ofReal z := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hz]
      rw [h1 _ (finiteRectMaximal_nonneg r (g + h) x),
        h1 _ (finiteRectMaximal_nonneg r g x), h1 _ (finiteRectMaximal_nonneg r h x),
        ← ENNReal.ofReal_add (finiteRectMaximal_nonneg r g x) (finiteRectMaximal_nonneg r h x)]
      exact ENNReal.ofReal_le_ofReal (finiteRectMaximal_add_le r hg hh x)
    · simp [safeFiniteRectMaximal, hh]
  · simp [safeFiniteRectMaximal, hg]

private lemma weak_one_safeFiniteRectMaximal {d r : ℕ} {C₁ : ℝ} (hC₁_pos : 0 < C₁)
    (hC₁ : ∀ f : PeriodicTorus d → ℂ, Integrable f (periodicTorusHaar d) →
      periodicLpNorm 1 (fun x ↦ (finiteRectMaximal r f x : ℂ)) ≤
        C₁ * (1 + (r : ℝ)) ^ d * periodicLpNorm 1 f)
    {g : PeriodicTorus d → ℂ} (hg : AEMeasurable g (periodicTorusHaar d)) (s : ℝ≥0∞) :
    s ^ (1 : ℝ) * periodicTorusHaar d {y | s < safeFiniteRectMaximal r g y} ≤
      ENNReal.ofReal (C₁ * (1 + (r : ℝ)) ^ d) *
        ∫⁻ x, ‖g x‖ₑ ^ (1 : ℝ) ∂periodicTorusHaar d := by
  let μ := periodicTorusHaar d
  have h1r_pos : (0 : ℝ) < (1 + (r : ℝ)) ^ d := by positivity
  simp only [ENNReal.rpow_one]
  by_cases hg_int : Integrable g μ
  · rw [funext (safeFiniteRectMaximal_of_integrable r hg_int)]
    have hM_mem := memLp_finiteRectMaximal_ofReal r g 1
    have hmarkov : s * μ {y | s < ‖(finiteRectMaximal r g y : ℂ)‖ₑ} ≤
        ∫⁻ y, ‖(finiteRectMaximal r g y : ℂ)‖ₑ ∂μ := by
      refine (?_ : s * μ {y | s < ‖(finiteRectMaximal r g y : ℂ)‖ₑ} ≤
        s * μ {y | s ≤ ‖(finiteRectMaximal r g y : ℂ)‖ₑ}).trans
        (mul_meas_ge_le_lintegral₀ hM_mem.aestronglyMeasurable.eNorm s)
      gcongr; exact fun hy ↦ hy.le
    have hlhs_eq : ∫⁻ y, ‖(finiteRectMaximal r g y : ℂ)‖ₑ ∂μ =
        ENNReal.ofReal (periodicLpNorm 1 (fun y ↦ (finiteRectMaximal r g y : ℂ))) := by
      rw [periodicLpNorm_def, ENNReal.ofReal_one, ENNReal.ofReal_toReal hM_mem.eLpNorm_lt_top.ne,
        eLpNorm_one_eq_lintegral_eNorm hM_mem.aestronglyMeasurable]
    have hrhs_eq : ∫⁻ x, ‖g x‖ₑ ∂μ = ENNReal.ofReal (periodicLpNorm 1 g) := by
      have hg_mem : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg_int
      rw [periodicLpNorm_def, ENNReal.ofReal_one, ENNReal.ofReal_toReal hg_mem.eLpNorm_lt_top.ne,
        eLpNorm_one_eq_lintegral_eNorm hg_mem.aestronglyMeasurable]
    rw [hrhs_eq, ← ENNReal.ofReal_mul (mul_nonneg hC₁_pos.le h1r_pos.le)]
    exact hmarkov.trans (hlhs_eq.trans_le (ENNReal.ofReal_le_ofReal (hC₁ g hg_int)))
  · have hnot_fin : ¬ HasFiniteIntegral g μ := fun hfin ↦ hg_int ⟨hg.aestronglyMeasurable, hfin⟩
    rw [eq_top_iff.mpr (not_lt.mp hnot_fin),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hC₁_pos h1r_pos)).ne']
    exact le_top

private lemma weak_two_safeFiniteRectMaximal {d r : ℕ} {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hC₂ : ∀ f : PeriodicTorus d → ℂ, MemLp f 2 (periodicTorusHaar d) →
      periodicLpNorm 2 (fun x ↦ (finiteRectMaximal r f x : ℂ)) ≤
        C₂ * (1 + (r : ℝ)) ^ ((d : ℝ) / 2) * periodicLpNorm 2 f)
    {g : PeriodicTorus d → ℂ} (hg : AEMeasurable g (periodicTorusHaar d)) (s : ℝ≥0∞) :
    s ^ (2 : ℝ) * periodicTorusHaar d {y | s < safeFiniteRectMaximal r g y} ≤
      ENNReal.ofReal (C₂ ^ 2 * (1 + (r : ℝ)) ^ d) *
        ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂periodicTorusHaar d := by
  let μ := periodicTorusHaar d
  have h1r_pos : (0 : ℝ) < (1 + (r : ℝ)) ^ d := by positivity
  by_cases hg_l2 : MemLp g 2 μ
  · rw [funext (safeFiniteRectMaximal_of_integrable r (hg_l2.integrable one_le_two))]
    have hM_mem := memLp_finiteRectMaximal_ofReal r g 2
    have hmarkov : s ^ (2 : ℝ) * μ {y | s < ‖(finiteRectMaximal r g y : ℂ)‖ₑ} ≤
        ∫⁻ y, ‖(finiteRectMaximal r g y : ℂ)‖ₑ ^ (2 : ℝ) ∂μ := by
      refine (?_ : s ^ (2 : ℝ) * μ {y | s < ‖(finiteRectMaximal r g y : ℂ)‖ₑ} ≤
        s ^ (2 : ℝ) * μ {y | s ^ (2 : ℝ) ≤ ‖(finiteRectMaximal r g y : ℂ)‖ₑ ^ (2 : ℝ)}).trans
        (mul_meas_ge_le_lintegral₀
          (hM_mem.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)) (s ^ (2 : ℝ)))
      gcongr; exact fun hy ↦ ENNReal.rpow_le_rpow hy.le zero_le_two
    have hl2_ident {h : PeriodicTorus d → ℂ} (hh : MemLp h 2 μ) :
        ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (periodicLpNorm 2 h ^ 2) := by
      have heq2 : eLpNorm h 2 μ = eLpNorm' h 2 μ := by
        simpa using eLpNorm_eq_eLpNorm' (p := 2) two_ne_zero ENNReal.ofNat_ne_top
          hh.aestronglyMeasurable
      rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' zero_lt_two, ← heq2, ENNReal.rpow_two,
        periodicLpNorm_def, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hh.eLpNorm_lt_top.ne, pow_two]
    rw [hl2_ident hg_l2, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) h1r_pos.le)]
    have hsq_bound : periodicLpNorm 2 (fun y ↦ (finiteRectMaximal r g y : ℂ)) ^ 2 ≤
        C₂ ^ 2 * (1 + (r : ℝ)) ^ d * periodicLpNorm 2 g ^ 2 := by
      have h := pow_le_pow_left₀ (periodicLpNorm_nonneg 2 _) (hC₂ g hg_l2) 2
      have h1r_nn : (0 : ℝ) ≤ 1 + (r : ℝ) := by positivity
      rwa [mul_pow, mul_pow, ← Real.rpow_natCast ((1 + (r : ℝ)) ^ _) 2,
        ← Real.rpow_mul h1r_nn, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
        at h
    exact hmarkov.trans ((hl2_ident hM_mem).trans_le (ENNReal.ofReal_le_ofReal hsq_bound))
  · have hnot_lint : ¬ (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ < ⊤) :=
      mt (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) two_ne_zero
        ENNReal.ofNat_ne_top hg.aestronglyMeasurable).mpr (memLp_iff.not.mp hg_l2)
    rw [ENNReal.toReal_ofNat] at hnot_lint
    rw [eq_top_iff.mpr (not_lt.mp hnot_lint),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hC₂_pos 2) h1r_pos)).ne']
    exact le_top

/-- **$L^p(\mathbb{T}^d)$ bound for `AddCircle.finiteRectMaximal` (`1 < p < 2`)** via
Marcinkiewicz interpolation: there exists `C > 0` depending only on `d` and `p` such that
`‖ℳ_r f‖_p ≤ C (1 + r)^{d/p} ‖f‖_p` for every `r : ℕ` and `f ∈ L^p(\mathbb{T}^d)`. -/
theorem exists_periodicLpNorm_finiteRectMaximal_le (d : ℕ) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    ∃ C > 0, ∀ (r : ℕ) (f : PeriodicTorus d → ℂ),
      MemLp f (ENNReal.ofReal p) (periodicTorusHaar d) →
        periodicLpNorm p (fun x ↦ (finiteRectMaximal r f x : ℂ)) ≤
          C * (1 + (r : ℝ)) ^ ((d : ℝ) / p) * periodicLpNorm p f := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_periodicLpNorm_one_finiteRectMaximal_le d
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_periodicLpNorm_two_finiteRectMaximal_le d
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hp1_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hp2_sub : 0 < 2 - p := sub_pos.mpr hp2
  let K_p : ℝ := p * (1 : ℝ) ^ (1 - p) / (p - 1) * (C₁ * (1 / 2 : ℝ) ^ (-(1 : ℝ))) +
    p * (1 : ℝ) ^ (2 - p) / (2 - p) * (C₂ ^ 2 * (1 / 2 : ℝ) ^ (-(2 : ℝ)))
  have hKp_pos : 0 < K_p := by positivity
  refine ⟨K_p ^ (1 / p), Real.rpow_pos_of_pos hKp_pos _, fun r f hf ↦ ?_⟩
  let μ := periodicTorusHaar d
  have h1r_pos : (0 : ℝ) < (1 + (r : ℝ)) ^ d := by positivity
  let A₀ : ℝ≥0∞ := ENNReal.ofReal (C₁ * (1 + (r : ℝ)) ^ d)
  let A₁ : ℝ≥0∞ := ENNReal.ofReal (C₂ ^ 2 * (1 + (r : ℝ)) ^ d)
  have hf_int : Integrable f μ := hf.integrable (ENNReal.one_le_ofReal.mpr hp1.le)
  have hTf_eq : safeFiniteRectMaximal r f = fun x ↦ ‖(finiteRectMaximal r f x : ℂ)‖ₑ :=
    funext (safeFiniteRectMaximal_of_integrable r hf_int)
  have hM_mem := memLp_finiteRectMaximal_ofReal r f (ENNReal.ofReal p)
  have hmarc := TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le
    (T := safeFiniteRectMaximal r) (μ := μ) (ν := μ)
    (p₀ := 1) (p := p) (p₁ := 2) (c := 1) (d := 1 / 2) (e := 1 / 2) (A₀ := A₀) (A₁ := A₁)
    hf.aemeasurable (by rw [hTf_eq]; exact hM_mem.aestronglyMeasurable.eNorm)
    zero_lt_one hp1 hp2 zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (fun g h _ _ ↦ Eventually.of_forall (safeFiniteRectMaximal_add_le r g h))
    (fun g hg s ↦ weak_one_safeFiniteRectMaximal hC₁_pos (hC₁ r) hg s)
    (fun g hg s ↦ weak_two_safeFiniteRectMaximal hC₂_pos (hC₂ r) hg s)
  rw [hTf_eq] at hmarc
  have hconst_eq : ENNReal.ofReal (p * (1 : ℝ) ^ (1 - p) / (p - 1)) *
        (A₀ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(1 : ℝ)))) +
      ENNReal.ofReal (p * (1 : ℝ) ^ (2 - p) / (2 - p)) *
        (A₁ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(2 : ℝ)))) =
      ENNReal.ofReal (K_p * (1 + (r : ℝ)) ^ d) := by
    have hc0 : 0 ≤ p * (1 : ℝ) ^ (1 - p) / (p - 1) := by positivity
    have hc1 : 0 ≤ p * (1 : ℝ) ^ (2 - p) / (2 - p) := by positivity
    have ha0 : 0 ≤ C₁ * (1 + (r : ℝ)) ^ d := mul_nonneg hC₁_pos.le h1r_pos.le
    have ha1 : 0 ≤ C₂ ^ 2 * (1 + (r : ℝ)) ^ d := mul_nonneg (sq_nonneg _) h1r_pos.le
    dsimp only [A₀, A₁]
    rw [← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul hc0,
      ← ENNReal.ofReal_mul ha1, ← ENNReal.ofReal_mul hc1,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp only [K_p]; ring
  rw [hconst_eq] at hmarc
  have hp0_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have h1p_nn : 0 ≤ 1 / p := div_nonneg zero_le_one hp_pos.le
  have helLp : eLpNorm (fun x ↦ (finiteRectMaximal r f x : ℂ)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((K_p * (1 + (r : ℝ)) ^ d) ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0_ne ENNReal.ofReal_ne_top
        hM_mem.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0_ne ENNReal.ofReal_ne_top
        hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le,
      ← ENNReal.ofReal_rpow_of_pos (mul_pos hKp_pos h1r_pos),
      ← ENNReal.mul_rpow_of_nonneg _ _ h1p_nn]
    exact ENNReal.rpow_le_rpow hmarc h1p_nn
  have hfin : ENNReal.ofReal ((K_p * (1 + (r : ℝ)) ^ d) ^ (1 / p)) *
      eLpNorm f (ENNReal.ofReal p) μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne
  have hreal := ENNReal.toReal_mono hfin helLp
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_pos hKp_pos h1r_pos).le _),
    Real.mul_rpow hKp_pos.le h1r_pos.le, ← Real.rpow_natCast (1 + (r : ℝ)) d,
    ← Real.rpow_mul (by positivity : 0 ≤ 1 + (r : ℝ)), mul_one_div,
    ← periodicLpNorm_def, ← periodicLpNorm_def] at hreal

/-- **$L^p(\mathbb{T}^d)$ maximal inequality (`1 ≤ p ≤ 2`) for trigonometric polynomials** with
rectangular spectrum in `[-2^r, 2^r]^d`: there exists `C > 0` depending only on `d` and `p` such
that `‖ℳ P‖_p ≤ C (1 + r)^{d/p} ‖P‖_p` whenever `P` is a trigonometric polynomial satisfying
`HasRectSpectrumLe (2 ^ r) P`. -/
theorem exists_periodicLpNorm_rectMaximal_le (d : ℕ) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∃ C > 0, ∀ (r : ℕ) (P : PeriodicTorus d → ℂ),
      IsMultiTrigPoly P → HasRectSpectrumLe (2 ^ r) P →
        periodicLpNorm p (fun x ↦ (rectMaximal P x : ℂ)) ≤
          C * (1 + (r : ℝ)) ^ ((d : ℝ) / p) * periodicLpNorm p P := by
  have heq (q : ℝ) (r : ℕ) (P : PeriodicTorus d → ℂ) (hP : IsMultiTrigPoly P)
      (hspec : HasRectSpectrumLe (2 ^ r) P) :
      periodicLpNorm q (fun x ↦ (rectMaximal P x : ℂ)) =
        periodicLpNorm q (fun x ↦ (finiteRectMaximal r P x : ℂ)) :=
    congrArg (periodicLpNorm q) (funext fun x ↦ congrArg Complex.ofReal
      (rectMaximal_eq_finiteRectMaximal_of_hasRectSpectrumLe hP hspec x))
  rcases eq_or_lt_of_le hp1 with rfl | hp1_lt
  · obtain ⟨C, hC_pos, hC⟩ := exists_periodicLpNorm_one_finiteRectMaximal_le d
    refine ⟨C, hC_pos, fun r P hP hspec ↦ ?_⟩
    rw [heq 1 r P hP hspec, div_one, Real.rpow_natCast]
    exact hC r P hP.integrable
  · rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
    · obtain ⟨C, hC_pos, hC⟩ := exists_periodicLpNorm_two_finiteRectMaximal_le d
      exact ⟨C, hC_pos, fun r P hP hspec ↦ heq 2 r P hP hspec ▸ hC r P (hP.memLp 2)⟩
    · obtain ⟨C, hC_pos, hC⟩ := exists_periodicLpNorm_finiteRectMaximal_le d hp1_lt hp2_lt
      exact ⟨C, hC_pos, fun r P hP hspec ↦
        heq p r P hP hspec ▸ hC r P (hP.memLp (ENNReal.ofReal p))⟩

end Papers.arxiv_2606_12920
