/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, "On the coefficient
   formula for de Branges-Rovnyak norms", arXiv:2605.30114 (v3),
   https://arxiv.org/abs/2605.30114v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30114.Defs
public import PaperLib.Analysis.DeBrangesRovnyak.PythagoreanSmirnov
public import PaperLib.Analysis.Fourier.Pseudomeasure.SobolevDuality

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# The $H^p$ Case ($\phi \in H^p$, $0 < p \le 2$) (`arXiv:2605.30114v3`, Section 4)

Formalization of Section 4 of Thomas Ransford,
*"On the coefficient formula for de Branges--Rovnyak norms"*, `arXiv:2605.30114v3`.

## Main declarations

* `Papers.arxiv_2605_30114.memDiskHardySpace_smirnovQuot_iff_defect_integrable`,
  `Papers.arxiv_2605_30114.isBoundedHolomorphicOn_smirnovQuot_iff_defect_ae_le`,
  `Papers.arxiv_2605_30114.isBoundedHolomorphicOn_smirnovQuot_iff_defect_memLp_top`,
  `Papers.arxiv_2605_30114.memDiskHardy_smirnovQuot_iff_defect_memLp`:
  defect integrability ($0 < p < \infty$), essential boundedness ($p = \infty$), and unified
  $0 < p \le \infty$ $L^p(\mathbb{T})$ criteria for $\phi = b / a \in H^p(\mathbb{D})$
  (`arXiv_R2.tex:389-393`).
* `Papers.arxiv_2605_30114.lemma_hardy_sobolev`: Hardy--Sobolev embedding
  $H^p(\mathbb{D}) \hookrightarrow W^{-(1/p - 1/2), 2}(\mathbb{T})$.
* `Papers.arxiv_2605_30114.lemma_prod_repaired`,
  `Papers.arxiv_2605_30114.lemma_prod_repaired_nonneg`: distributional Sobolev duality product
  (`\label{L:prod}`, proved both for all $s \in \mathbb{R}$ and specialized to $s \ge 0$).
* `Papers.arxiv_2605_30114.taylorCoeffZ`: $\mathbb{Z}$-indexed Taylor coefficient $\hat{f}(k)$
  (`0` for $k < 0$).
* `Papers.arxiv_2605_30114.hp_case_abs_summable`,
  `Papers.arxiv_2605_30114.hp_case_mem_and_norm_sq`: Section 4 main theorem.

## Source correspondence

* `arXiv_R2.tex` (`\label{S:Hp}`, lines `387-633`):
  - Defect characterization ($0 < p \le \infty$, `arXiv_R2.tex:389-393`):
    `memDiskHardySpace_smirnovQuot_iff_defect_integrable`,
    `isBoundedHolomorphicOn_smirnovQuot_iff_defect_ae_le`,
    `isBoundedHolomorphicOn_smirnovQuot_iff_defect_memLp_top`,
    `memDiskHardy_smirnovQuot_iff_defect_memLp`.
  - `\label{L:HardySobolev,E:HardySobolev}` (`arXiv_R2.tex:475-487`): `lemma_hardy_sobolev`.
  - `\label{L:prod,E:convest,E:prodcoeffs,E:prodest}` (`arXiv_R2.tex:498-548`):
    `lemma_prod_repaired`, `lemma_prod_repaired_nonneg`.
  - `\label{T:Hp,E:Hphyp,E:Hpcond,E:Hpformula}` (`arXiv_R2.tex:398-420, 552-632`):
    `hp_case_abs_summable`, `hp_case_mem_and_norm_sq`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_30114

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal Real

open TauCeti DeBrangesRovnyak

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T : Type := Lp ℂ 2 μT
private abbrev LinfT : Type := Lp ℂ ∞ μT
private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

/-! ### 1. Defect integrability equivalence and preliminary Section 4 lemmas -/

/-- For a Pythagorean pair `(a, b)` (paper $(b, a)$) and $0 < p < \infty$, the Smirnov quotient
$\phi = b / a$ belongs to $H^p(\mathbb{D})$ if and only if
$(1 - |b^*|^2)^{-p/2} \in L^1(\mathbb{T})$ (`arXiv:2605.30114v3`, `arXiv_R2.tex:389-393`). -/
theorem memDiskHardySpace_smirnovQuot_iff_defect_integrable
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) {p : ℝ} (hp : 0 < p) :
    Complex.MemDiskHardySpace (smirnovQuot a b) p ↔
      Integrable (fun t : UnitAddCircle ↦ (1 - ‖Complex.radialBoundaryValue b t‖ ^ 2) ^ (-p / 2))
        volume := by
  have hfn : smirnovQuot a b = fun z ↦ Complex.evalHInftyDisc b z / Complex.evalHInftyDisc a z :=
    funext fun z ↦ smirnovQuot_def a b z
  rw [hfn, neg_div]
  exact Complex.memDiskHardySpace_smirnov_iff_defect_integrable hab hp

/-- For a Pythagorean pair `(a, b)` (paper $(b, a)$), the Smirnov quotient $\phi = b / a$ belongs
to $H^\infty(\mathbb{D})$ if and only if $(1 - |b^*|^2)^{-1/2}$ is essentially bounded on
$\mathbb{T}$ (`arXiv:2605.30114v3`, `arXiv_R2.tex:389-393`). -/
theorem isBoundedHolomorphicOn_smirnovQuot_iff_defect_ae_le
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) :
    Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (smirnovQuot a b) ↔
      ∃ M : ℝ, ∀ᵐ t : UnitAddCircle ∂volume,
        (1 - ‖Complex.radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ M := by
  have hfn : smirnovQuot a b = fun z ↦ Complex.evalHInftyDisc b z / Complex.evalHInftyDisc a z :=
    funext fun z ↦ smirnovQuot_def a b z
  rw [hfn]
  exact Complex.isBoundedHolomorphicOn_smirnov_iff_defect_ae_le hab

/-- For a Pythagorean pair `(a, b)` (paper $(b, a)$), the Smirnov quotient $\phi = b / a$ belongs
to $H^\infty(\mathbb{D})$ if and only if $(1 - |b^*|^2)^{-1/2} \in L^\infty(\mathbb{T})$
(`arXiv:2605.30114v3`, `arXiv_R2.tex:389-393`). -/
theorem isBoundedHolomorphicOn_smirnovQuot_iff_defect_memLp_top
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) :
    Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (smirnovQuot a b) ↔
      MemLp (fun t : UnitAddCircle ↦
        (1 - ‖Complex.radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ))) ∞ volume := by
  have hfn : smirnovQuot a b = fun z ↦ Complex.evalHInftyDisc b z / Complex.evalHInftyDisc a z :=
    funext fun z ↦ smirnovQuot_def a b z
  rw [hfn]
  exact Complex.isBoundedHolomorphicOn_smirnov_iff_defect_memLp_top hab

/-- Unified $0 < p \le \infty$ defect characterization (`arXiv:2605.30114v3`,
`arXiv_R2.tex:389-393`): for a Pythagorean pair `(a, b)` and $p \in (0, \infty]$,
$\phi = b / a \in H^p(\mathbb{D})$ if and only if $(1 - |b^*|^2)^{-1/2} \in L^p(\mathbb{T})$. -/
theorem memDiskHardy_smirnovQuot_iff_defect_memLp
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) {p : ℝ≥0∞} (hp : 0 < p) :
    Complex.MemDiskHardy (smirnovQuot a b) p ↔
      MemLp (fun t : UnitAddCircle ↦
        (1 - ‖Complex.radialBoundaryValue b t‖ ^ 2) ^ (-(1 / 2 : ℝ))) p volume := by
  have hfn : smirnovQuot a b = fun z ↦ Complex.evalHInftyDisc b z / Complex.evalHInftyDisc a z :=
    funext fun z ↦ smirnovQuot_def a b z
  rw [hfn]
  exact Complex.memDiskHardy_smirnov_iff_defect_memLp hab hp

/-- **Hardy--Sobolev embedding** (`arXiv:2605.30114v3`, Lemma `\label{L:HardySobolev}`):
for $0 < p \le 2$ and $s = 1 / p - 1 / 2$, there exists $C > 0$ depending only on $p$ such that
every $\phi \in H^p(\mathbb{D})$ satisfies $\phi \in W^{-s, 2}(\mathbb{T})$ and
$\|\phi\|_{W^{-s, 2}(\mathbb{T})} \le C \|\phi\|_{H^p}$. -/
theorem lemma_hardy_sobolev {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) :
    ∃ C > 0, ∀ (φ : ℂ → ℂ) (hφ : Complex.MemDiskHardySpace φ p),
      Fourier.MemCircleSobolevDist (-(1 / p - 1 / 2))
          (Fourier.PeriodicDist.ofDiskHardySpace hφ) ∧
        Fourier.circleSobolevNorm (-(1 / p - 1 / 2))
            (Fourier.PeriodicDist.ofDiskHardySpace hφ) ≤
          C * ‖Complex.DiskHardySpace.ofMemDiskHardySpace hφ‖ :=
  Fourier.exists_circleSobolevNorm_ofDiskHardySpace_le hp₀ hp₂

/-- **Distributional Sobolev duality product** (`arXiv:2605.30114v3`,
Lemma `\label{L:prod}`, extended to all $s \in \mathbb{R}$): for all $s \in \mathbb{R}$,
$u \in W^{s, 2}(\mathbb{T})$, and $v \in W^{-s, 2}(\mathbb{T})$:
- (i) $\sum_{n \in \mathbb{Z}} |\hat{u}(n) \hat{v}(m - n)| \le
  2^{|s|/2} (1 + m^2)^{|s|/2} \|u\|_{W^{s,2}} \|v\|_{W^{-s,2}}$ for all $m \in \mathbb{Z}$;
- (ii) there exists a unique distribution `w` with $\hat{w}(m) = \sum_n \hat{u}(n)\hat{v}(m-n)$;
- (iii) there exists $C > 0$ (depending only on $s$) such that for all $u, v, \psi$,
  $|\langle u v, \psi \rangle| \le C \|u\|_{W^{s,2}} \|v\|_{W^{-s,2}}
  \sum_{j=0}^{\lfloor |s| \rfloor + 2} \|\psi^{(j)}\|_{L^\infty}$. -/
theorem lemma_prod_repaired (s : ℝ) :
    (∀ {u v : Fourier.PeriodicDist 1 ℂ},
      Fourier.MemCircleSobolevDist s u → Fourier.MemCircleSobolevDist (-s) v → ∀ m : ℤ,
      Summable (fun n : ℤ ↦
        ‖Fourier.fourierCoeffDist u (fun _ ↦ n) * Fourier.fourierCoeffDist v (fun _ ↦ m - n)‖) ∧
      ∑' n : ℤ, ‖Fourier.fourierCoeffDist u (fun _ ↦ n) *
          Fourier.fourierCoeffDist v (fun _ ↦ m - n)‖ ≤
        (2 : ℝ) ^ (|s| / 2) * (1 + (m : ℝ) ^ 2) ^ (|s| / 2) *
          Fourier.circleSobolevNorm s u * Fourier.circleSobolevNorm (-s) v) ∧
    (∀ {u v : Fourier.PeriodicDist 1 ℂ}
      (_hu : Fourier.MemCircleSobolevDist s u) (_hv : Fourier.MemCircleSobolevDist (-s) v),
      ∃! w : Fourier.PeriodicDist 1 ℂ, ∀ m : ℤ,
        Fourier.fourierCoeffDist w (fun _ ↦ m) =
          ∑' n : ℤ, Fourier.fourierCoeffDist u (fun _ ↦ n) *
            Fourier.fourierCoeffDist v (fun _ ↦ m - n)) ∧
    (∃ C > 0, ∀ {u v : Fourier.PeriodicDist 1 ℂ}
      (hu : Fourier.MemCircleSobolevDist s u) (hv : Fourier.MemCircleSobolevDist (-s) v)
      (ψ : Fourier.SmoothTwoPiFun 1),
      ‖Fourier.prodSobolev hu hv ψ‖ ≤
        C * Fourier.circleSobolevNorm s u * Fourier.circleSobolevNorm (-s) v *
          ∑ j ∈ Finset.range (Nat.floor |s| + 3),
            Fourier.smoothSupNorm (Fourier.smoothAngDeriv j ψ)) := by
  refine ⟨fun hu hv m ↦ ⟨Fourier.summable_fourierCoeffDist_mul_of_memCircleSobolev hu hv m,
      Fourier.tsum_norm_fourierCoeffDist_mul_le hu hv m⟩,
    fun hu hv ↦ ⟨Fourier.prodSobolev hu hv,
      Fourier.fourierCoeffDist_prodSobolev hu hv,
      fun w hw ↦ (Fourier.eq_prodSobolev_iff hu hv).mpr hw⟩,
    Fourier.exists_norm_prodSobolev_apply_le s⟩

/-- Nonnegative-$s$ specialization of `lemma_prod_repaired` where $|s| = s$. -/
theorem lemma_prod_repaired_nonneg {s : ℝ} (hs : 0 ≤ s) :
    (∀ {u v : Fourier.PeriodicDist 1 ℂ},
      Fourier.MemCircleSobolevDist s u → Fourier.MemCircleSobolevDist (-s) v → ∀ m : ℤ,
      Summable (fun n : ℤ ↦
        ‖Fourier.fourierCoeffDist u (fun _ ↦ n) * Fourier.fourierCoeffDist v (fun _ ↦ m - n)‖) ∧
      ∑' n : ℤ, ‖Fourier.fourierCoeffDist u (fun _ ↦ n) *
          Fourier.fourierCoeffDist v (fun _ ↦ m - n)‖ ≤
        (2 : ℝ) ^ (s / 2) * (1 + (m : ℝ) ^ 2) ^ (s / 2) *
          Fourier.circleSobolevNorm s u * Fourier.circleSobolevNorm (-s) v) ∧
    (∀ {u v : Fourier.PeriodicDist 1 ℂ}
      (_hu : Fourier.MemCircleSobolevDist s u) (_hv : Fourier.MemCircleSobolevDist (-s) v),
      ∃! w : Fourier.PeriodicDist 1 ℂ, ∀ m : ℤ,
        Fourier.fourierCoeffDist w (fun _ ↦ m) =
          ∑' n : ℤ, Fourier.fourierCoeffDist u (fun _ ↦ n) *
            Fourier.fourierCoeffDist v (fun _ ↦ m - n)) ∧
    (∃ C > 0, ∀ {u v : Fourier.PeriodicDist 1 ℂ}
      (hu : Fourier.MemCircleSobolevDist s u) (hv : Fourier.MemCircleSobolevDist (-s) v)
      (ψ : Fourier.SmoothTwoPiFun 1),
      ‖Fourier.prodSobolev hu hv ψ‖ ≤
        C * Fourier.circleSobolevNorm s u * Fourier.circleSobolevNorm (-s) v *
          ∑ j ∈ Finset.range (Nat.floor s + 3),
            Fourier.smoothSupNorm (Fourier.smoothAngDeriv j ψ)) := by
  simpa only [abs_of_nonneg hs] using lemma_prod_repaired s

/-! ### 2. Integer-indexed Taylor coefficients and Sobolev membership of $f$ -/

/-- Integer-indexed Taylor coefficient $\hat{f}(k)$ of $f : \mathbb{C} \to \mathbb{C}$, defined to
be `Complex.diskTaylorCoeff f k.toNat` for $k \ge 0$ and `0` for $k < 0$. -/
def taylorCoeffZ (f : ℂ → ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then Complex.diskTaylorCoeff f k.toNat else 0

/-- Unfolding lemma for `taylorCoeffZ`. -/
theorem taylorCoeffZ_def (f : ℂ → ℂ) (k : ℤ) :
    taylorCoeffZ f k = if 0 ≤ k then Complex.diskTaylorCoeff f k.toNat else 0 := by rfl

@[simp]
theorem taylorCoeffZ_natCast (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZ f n = Complex.diskTaylorCoeff f n := by
  simp [taylorCoeffZ]

@[simp]
theorem taylorCoeffZ_neg (f : ℂ → ℂ) {k : ℤ} (hk : k < 0) :
    taylorCoeffZ f k = 0 := by
  simp [taylorCoeffZ, hk.not_ge]

@[simp]
theorem taylorCoeffZ_diskFunction (x : HardySpace) (k : ℤ) :
    taylorCoeffZ x.diskFunction k = hardyCoeff x k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [taylorCoeffZ_neg _ hk, hardyCoeff_neg _ hk]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [taylorCoeffZ_natCast, hardyCoeff_natCast, hardyBasis_repr_eq_diskTaylorCoeff]

private lemma summable_norm_sq_diskTaylorCoeff_of_weighted {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    {f : ℂ → ℂ} (hfh : Summable fun m : ℕ ↦ (m : ℝ) ^ (2 / p - 1) *
      ‖Complex.diskTaylorCoeff f m‖ ^ 2) :
    Summable fun m : ℕ ↦ ‖Complex.diskTaylorCoeff f m‖ ^ 2 := by
  have hexp : 0 ≤ 2 / p - 1 := by
    have h1 : 1 ≤ 2 / p := (one_le_div hp₀).mpr hp₂
    linarith
  have hge : ∀ m : ℕ, 1 ≤ m →
      ‖Complex.diskTaylorCoeff f m‖ ^ 2 ≤
        (m : ℝ) ^ (2 / p - 1) * ‖Complex.diskTaylorCoeff f m‖ ^ 2 := fun m hm ↦ by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hm1 hexp)
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ hge (m + 1) (by omega))
    ((summable_nat_add_iff 1).mpr hfh)

private lemma inSobolev_of_weighted_taylor {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    (F₀ : HardySpace) {f : ℂ → ℂ}
    (hF₀_coeff : ∀ n : ℕ, hardyBasis.repr F₀ n = Complex.diskTaylorCoeff f n)
    (hfh : Summable fun m : ℕ ↦ (m : ℝ) ^ (2 / p - 1) * ‖Complex.diskTaylorCoeff f m‖ ^ 2) :
    Fourier.MemCircleSobolevDist (1 / p - 1 / 2)
      (Fourier.PeriodicDist.ofDiskHardySpace (Complex.memDiskHardySpace_diskFunction F₀)) := by
  let s : ℝ := 1 / p - 1 / 2
  have hs : 0 ≤ s := by
    have h1 : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp₀ hp₂
    dsimp [s]; linarith
  have h2s : 2 * s = 2 / p - 1 := by dsimp [s]; ring
  rw [Fourier.memCircleSobolevDist_iff]
  have hcoeff_nat : ∀ m : ℕ,
      Fourier.fourierCoeffDist (Fourier.PeriodicDist.ofDiskHardySpace
          (Complex.memDiskHardySpace_diskFunction F₀)) (fun _ ↦ (m : ℤ)) =
        Complex.diskTaylorCoeff f m := fun m ↦ by
    rw [Fourier.fourierCoeffDist_ofDiskHardySpace_natCast,
      ← hardyBasis_repr_eq_diskTaylorCoeff, hF₀_coeff]
  have hcoeff_neg : ∀ k : ℤ, k < 0 →
      Fourier.fourierCoeffDist (Fourier.PeriodicDist.ofDiskHardySpace
          (Complex.memDiskHardySpace_diskFunction F₀)) (fun _ ↦ k) = 0 := fun k hk ↦
    Fourier.fourierCoeffDist_ofDiskHardySpace_neg _ hk
  have hnat : Summable fun m : ℕ ↦
      (1 + (m : ℝ) ^ 2) ^ s * ‖Complex.diskTaylorCoeff f m‖ ^ 2 := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (((summable_nat_add_iff 1).mpr hfh).mul_left ((2 : ℝ) ^ s))
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    have hsq : 1 + ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hrpow : (1 + ((m + 1 : ℕ) : ℝ) ^ 2) ^ s ≤
        (2 : ℝ) ^ s * ((m + 1 : ℕ) : ℝ) ^ (2 / p - 1) := by
      calc
        (1 + ((m + 1 : ℕ) : ℝ) ^ 2) ^ s
            ≤ (2 * ((m + 1 : ℕ) : ℝ) ^ 2) ^ s :=
          Real.rpow_le_rpow (by positivity) hsq hs
        _ = (2 : ℝ) ^ s * (((m + 1 : ℕ) : ℝ) ^ (2 : ℝ)) ^ s := by
          rw [Real.mul_rpow zero_le_two (sq_nonneg _), Real.rpow_two]
        _ = (2 : ℝ) ^ s * ((m + 1 : ℕ) : ℝ) ^ (2 / p - 1) := by
          rw [← Real.rpow_mul (by positivity), h2s]
    calc
      (1 + ((m + 1 : ℕ) : ℝ) ^ 2) ^ s * ‖Complex.diskTaylorCoeff f (m + 1)‖ ^ 2
          ≤ ((2 : ℝ) ^ s * ((m + 1 : ℕ) : ℝ) ^ (2 / p - 1)) *
              ‖Complex.diskTaylorCoeff f (m + 1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hrpow (sq_nonneg _)
      _ = (2 : ℝ) ^ s * (((m + 1 : ℕ) : ℝ) ^ (2 / p - 1) *
              ‖Complex.diskTaylorCoeff f (m + 1)‖ ^ 2) := by ring
  let g : ℤ → ℝ := fun k ↦
    (1 + (k : ℝ) ^ 2) ^ s *
      ‖Fourier.fourierCoeffDist (Fourier.PeriodicDist.ofDiskHardySpace
        (Complex.memDiskHardySpace_diskFunction F₀)) (fun _ ↦ k)‖ ^ 2
  have hsupp : ∀ k : ℤ, k ∉ Set.range (Nat.cast : ℕ → ℤ) → g k = 0 := fun k hk ↦ by
    have hlt : k < 0 := by
      by_contra hge
      push Not at hge
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hge
      exact hk ⟨m, rfl⟩
    dsimp [g]
    rw [hcoeff_neg k hlt, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hnat_g : Summable (g ∘ (Nat.cast : ℕ → ℤ)) :=
    hnat.congr fun m ↦ by dsimp [g]; rw [hcoeff_nat m, Int.cast_natCast]
  exact ((Nat.cast_injective (R := ℤ)).summable_iff hsupp).mp hnat_g

/-! ### 3. Section 4 main theorem (`\label{T:Hp}` parts (i) and (ii)) -/

private lemma fourierCoeff_prodSobolev_conj_hardy {φ : ℂ → ℂ} {p : ℝ}
    (hφ : Complex.MemDiskHardySpace φ p) (hp₂ : p ≤ 2)
    (F₀ : HardySpace) {f : ℂ → ℂ}
    (hF₀_coeff : ∀ n : ℕ, hardyBasis.repr F₀ n = Complex.diskTaylorCoeff f n)
    (hF₀_sob : Fourier.MemCircleSobolevDist (1 / p - 1 / 2)
      (Fourier.PeriodicDist.ofDiskHardySpace (Complex.memDiskHardySpace_diskFunction F₀))) :
    let uφ := (Fourier.PeriodicDist.ofDiskHardySpace hφ).conjDist
    let uf := Fourier.PeriodicDist.ofDiskHardySpace (Complex.memDiskHardySpace_diskFunction F₀)
    have huφ : Fourier.MemCircleSobolevDist (-(1 / p - 1 / 2)) uφ :=
      (Fourier.memCircleSobolevDist_ofDiskHardySpace hp₂ hφ).conjDist
    have huf : Fourier.MemCircleSobolevDist (-(-(1 / p - 1 / 2))) uf := by
      simpa only [neg_neg] using hF₀_sob
    ∀ m : ℤ,
      (Summable fun n : ℕ ↦
        ‖starRingEnd ℂ (Complex.diskTaylorCoeff φ n) * taylorCoeffZ f (m + n)‖) ∧
      Fourier.fourierCoeffDist (Fourier.prodSobolev huφ huf) (fun _ ↦ m) =
        ∑' n : ℕ, starRingEnd ℂ (Complex.diskTaylorCoeff φ n) * taylorCoeffZ f (m + n) := by
  intro uφ uf huφ huf m
  have huφ_fc : ∀ k : ℤ, Fourier.fourierCoeffDist uφ (fun _ ↦ k) =
      if k ≤ 0 then starRingEnd ℂ (Complex.diskTaylorCoeff φ (-k).toNat) else 0 := fun k ↦ by
    dsimp [uφ]
    have hneg : -(fun _ : Fin 1 ↦ k) = fun _ ↦ -k := rfl
    rw [Fourier.fourierCoeffDist_conjDist, hneg, Fourier.fourierCoeffDist_ofDiskHardySpace]
    split_ifs <;> simp_all
  have huf_fc : ∀ k : ℤ, Fourier.fourierCoeffDist uf (fun _ ↦ k) = taylorCoeffZ f k := fun k ↦ by
    dsimp [uf]
    rcases lt_or_ge k 0 with hk | hk
    · rw [Fourier.fourierCoeffDist_ofDiskHardySpace_neg _ hk, taylorCoeffZ_neg _ hk]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [Fourier.fourierCoeffDist_ofDiskHardySpace_natCast, taylorCoeffZ_natCast,
        ← hardyBasis_repr_eq_diskTaylorCoeff, hF₀_coeff]
  have hterm : ∀ n : ℕ,
      starRingEnd ℂ (Complex.diskTaylorCoeff φ n) * taylorCoeffZ f (m + n) =
        Fourier.fourierCoeffDist uφ (fun _ ↦ -(n : ℤ)) *
          Fourier.fourierCoeffDist uf (fun _ ↦ m - (-n : ℤ)) := fun n ↦ by
    rw [huφ_fc, ite_eq_left_iff.mpr (by intro h; omega), neg_neg, Int.toNat_natCast,
      huf_fc, show m - (-n : ℤ) = m + n by ring]
  have hsum_Z := Fourier.summable_fourierCoeffDist_mul_of_memCircleSobolev huφ huf m
  let ι : ℕ → ℤ := fun n ↦ -(n : ℤ)
  have hι_inj : Function.Injective ι := fun a b hab ↦ by dsimp [ι] at hab; omega
  have hsum_nat_norm : Summable fun n : ℕ ↦
      ‖Fourier.fourierCoeffDist uφ (fun _ ↦ -(n : ℤ)) *
        Fourier.fourierCoeffDist uf (fun _ ↦ m - (-n : ℤ))‖ :=
    hsum_Z.comp_injective hι_inj
  have hsum_nat : Summable fun n : ℕ ↦
      ‖starRingEnd ℂ (Complex.diskTaylorCoeff φ n) * taylorCoeffZ f (m + n)‖ :=
    hsum_nat_norm.congr fun n ↦ by rw [hterm n]
  have hsupp : ∀ k : ℤ, k ∉ Set.range ι →
      Fourier.fourierCoeffDist uφ (fun _ ↦ k) *
        Fourier.fourierCoeffDist uf (fun _ ↦ m - k) = 0 := fun k hk ↦ by
    have hk_pos : 0 < k := by
      by_contra hle
      push Not at hle
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
      exact hk ⟨n, by dsimp [ι]; omega⟩
    rw [huφ_fc k, ite_eq_right_iff.mpr (by intro h; omega), zero_mul]
  have hprod_eq :
      Fourier.fourierCoeffDist (Fourier.prodSobolev huφ huf) (fun _ ↦ m) =
        ∑' n : ℕ, starRingEnd ℂ (Complex.diskTaylorCoeff φ n) * taylorCoeffZ f (m + n) := by
    rw [Fourier.fourierCoeffDist_prodSobolev]
    have htsum_eq :
        (∑' k : ℤ, Fourier.fourierCoeffDist uφ (fun _ ↦ k) *
            Fourier.fourierCoeffDist uf (fun _ ↦ m - k)) =
          ∑' n : ℕ, Fourier.fourierCoeffDist uφ (fun _ ↦ ι n) *
            Fourier.fourierCoeffDist uf (fun _ ↦ m - ι n) := by
      have hhas : HasSum (fun n : ℕ ↦
            Fourier.fourierCoeffDist uφ (fun _ ↦ ι n) *
              Fourier.fourierCoeffDist uf (fun _ ↦ m - ι n))
          (∑' n : ℕ, Fourier.fourierCoeffDist uφ (fun _ ↦ ι n) *
            Fourier.fourierCoeffDist uf (fun _ ↦ m - ι n)) :=
        (hsum_nat_norm.of_norm).hasSum
      exact ((hι_inj.hasSum_iff hsupp).mp hhas).tsum_eq
    rw [htsum_eq]
    exact tsum_congr fun n ↦ (hterm n).symm
  exact ⟨hsum_nat, hprod_eq⟩

/-- **Theorem `\label{T:Hp}` part (i)** (`arXiv:2605.30114v3`, `arXiv_R2.tex:398-409`):
for $p \in (0, 2]$, a Pythagorean pair $(a, b)$ (paper $(b, a)$) with $\phi = b / a \in H^p$,
and $f$ holomorphic on $B(0, 1)$ satisfying $\sum_{m \ge 0} m^{2/p - 1} |\hat{f}(m)|^2 < \infty$,
the series $\sum_{n \ge 0} |\overline{\hat{\phi}(n)} \hat{f}(m + n)|$ converges for every
$m \in \mathbb{Z}$. -/
theorem hp_case_abs_summable {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (_hab : Complex.IsPythagoreanPair a b)
    (hφ : Complex.MemDiskHardySpace (smirnovQuot a b) p)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfh : Summable fun m : ℕ ↦ (m : ℝ) ^ (2 / p - 1) * ‖Complex.diskTaylorCoeff f m‖ ^ 2)
    (m : ℤ) :
    Summable fun n : ℕ ↦
      ‖starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) * taylorCoeffZ f (m + n)‖ := by
  have hf_l2 := summable_norm_sq_diskTaylorCoeff_of_weighted hp₀ hp₂ hfh
  obtain ⟨F₀, _, hF₀_coeff, _⟩ :=
    exists_hardySpace_of_differentiableOn_summable hf hf_l2
  have hF₀_sob := inSobolev_of_weighted_taylor hp₀ hp₂ F₀ hF₀_coeff hfh
  exact (fourierCoeff_prodSobolev_conj_hardy hφ hp₂ F₀ hF₀_coeff hF₀_sob m).1

private lemma diskTaylorCoeff_radDil (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Complex.diskTaylorCoeff (fun z ↦ g ((r : ℂ) * z)) k =
      (r : ℂ) ^ k * Complex.diskTaylorCoeff g k := by
  rw [Complex.diskTaylorCoeff_def, Complex.diskTaylorCoeff_def]
  rcases hr0.eq_or_lt with rfl | _
  · rcases k with _ | k
    · simp
    · have hc : (fun z : ℂ ↦ g ((0 : ℂ) * z)) = fun _ ↦ g 0 := funext fun z ↦ by simp
      have h0 : iteratedDeriv (k + 1) (fun _ : ℂ ↦ g 0) 0 = 0 := by
        rw [iteratedDeriv_succ']
        simp [deriv_const']
      simp [h0]
  · have hg_ball : ContDiffOn ℂ k g (ball (0 : ℂ) 1) :=
      ((hg.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn).of_le le_top
    have hmaps : Set.MapsTo ((r : ℂ) * ·) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1
    have hwithin :
        iteratedDerivWithin k (fun z ↦ g ((r : ℂ) * z)) (ball (0 : ℂ) 1) 0 =
          (r : ℂ) ^ k * iteratedDerivWithin k g (ball (0 : ℂ) 1) 0 := by
      have h := iteratedDerivWithin_comp_const_smul (mem_ball_self zero_lt_one)
        isOpen_ball.uniqueDiffOn hg_ball (r : ℂ) hmaps
      simpa only [mul_zero, smul_eq_mul] using h
    have hcd1 : ContDiffAt ℂ k (fun z ↦ g ((r : ℂ) * z)) 0 := by
      have hcomp : DifferentiableOn ℂ (fun z ↦ g ((r : ℂ) * z)) (ball (0 : ℂ) 1) :=
        hg.comp ((differentiable_const _).mul differentiable_id).differentiableOn hmaps
      exact ((hcomp.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt).of_le
        le_top
    have hcd2 : ContDiffAt ℂ k g 0 :=
      ((hg.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt).of_le le_top
    rw [← iteratedDerivWithin_eq_iteratedDeriv isOpen_ball.uniqueDiffOn hcd1
          (mem_ball_self zero_lt_one),
        ← iteratedDerivWithin_eq_iteratedDeriv isOpen_ball.uniqueDiffOn hcd2
          (mem_ball_self zero_lt_one),
        hwithin]
    ring

private lemma diskTaylorCoeff_sub_ball {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (n : ℕ) :
    Complex.diskTaylorCoeff (g - h) n =
      Complex.diskTaylorCoeff g n - Complex.diskTaylorCoeff h n := by
  have hg_an : ContDiffAt ℂ n g 0 :=
    ((hg.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt).of_le le_top
  have hh_an : ContDiffAt ℂ n h 0 :=
    ((hh.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).contDiffAt).of_le le_top
  rw [Complex.diskTaylorCoeff_def, Complex.diskTaylorCoeff_def, Complex.diskTaylorCoeff_def,
    iteratedDeriv_sub hg_an hh_an, sub_div]

private lemma isDiskSmirnov_radDil_evalHInftyDisc
    (a : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.IsDiskSmirnov (fun z ↦ Complex.evalHInftyDisc a ((r : ℂ) * z)) := by
  have har_hol : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun z ↦ Complex.evalHInftyDisc a ((r : ℂ) * z)) := by
    refine Complex.isBoundedHolomorphicOn_iff.mpr ⟨?_, ‖a‖, norm_nonneg a, fun z _ ↦
      Complex.norm_evalHInftyDisc_le a _⟩
    refine (Complex.differentiableOn_evalHInftyDisc a).comp
      ((differentiable_const _).mul differentiable_id).differentiableOn fun z hz ↦ ?_
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1
  refine (Complex.IsDiskSmirnov.of_hInfty (Complex.toHInftyBanachAlg har_hol)).congr fun z hz ↦ ?_
  rw [Complex.evalHInftyDisc_def, Complex.bcfZeroExtend_of_mem _ hz,
    Complex.coe_toHInftyBanachAlg_apply]

private lemma memDiskHardySpace_radDil_mul {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) {p : ℝ}
    (hφ : Complex.MemDiskHardySpace (smirnovQuot a b) p) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Complex.MemDiskHardySpace
      (fun z ↦ Complex.evalHInftyDisc a ((r : ℂ) * z) * smirnovQuot a b z) p := by
  have hp : 0 < p := hφ.pos
  have ha_out : Complex.IsOuterElement a := (Complex.isPythagoreanPair_iff.mp hab).2.2.1
  have hφ_sm : Complex.IsDiskSmirnov (smirnovQuot a b) :=
    hab.isDiskSmirnov_div.congr fun z _ ↦ (smirnovQuot_def a b z).symm
  have hsm : Complex.IsDiskSmirnov
      (fun z ↦ Complex.evalHInftyDisc a ((r : ℂ) * z) * smirnovQuot a b z) :=
    (isDiskSmirnov_radDil_evalHInftyDisc a hr0 hr1).mul hφ_sm
  obtain ⟨hint_φ, _⟩ := hφ_sm.integrable_rpow_smirnovBoundaryValue_of_memDiskHardySpace hφ
  have hae : ∀ᵐ t : UnitAddCircle ∂volume,
      Complex.smirnovBoundaryValue
          (fun z ↦ Complex.evalHInftyDisc a ((r : ℂ) * z) * smirnovQuot a b z) t =
        Complex.evalHInftyDisc a ((r : ℂ) * toC t) *
          Complex.smirnovBoundaryValue (smirnovQuot a b) t := by
    filter_upwards [hφ_sm.ae_tendsto_smirnovBoundaryValue] with t ht
    have hmem : (r : ℂ) * toC t ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Circle.norm_coe, mul_one]
      exact hr1
    have har_lim : Filter.Tendsto
        (fun ρ : ℝ ↦ Complex.evalHInftyDisc a ((r : ℂ) * ((ρ : ℂ) * toC t)))
        (𝓝[<] (1 : ℝ)) (𝓝 (Complex.evalHInftyDisc a ((r : ℂ) * toC t))) := by
      have hca := ((Complex.differentiableOn_evalHInftyDisc a).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hmem)).comp (continuous_const.mul continuous_id).continuousAt
      have hray : Filter.Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * toC t) (𝓝[<] (1 : ℝ)) (𝓝 (toC t)) := by
        simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const
          (toC t)
      exact hca.tendsto.comp hray
    exact Complex.smirnovBoundaryValue_eq_of_tendsto (har_lim.mul ht)
  have hint : Integrable (fun t : UnitAddCircle ↦
      ‖Complex.smirnovBoundaryValue
        (fun z ↦ Complex.evalHInftyDisc a ((r : ℂ) * z) * smirnovQuot a b z) t‖ ^ p) volume := by
    refine (hint_φ.const_mul (‖a‖ ^ p)).mono'
      (((Real.continuous_rpow_const hp.le).comp continuous_norm).comp_aestronglyMeasurable
        hsm.aestronglyMeasurable_smirnovBoundaryValue) ?_
    filter_upwards [hae] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), ht, norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (Complex.norm_evalHInftyDisc_le a _) hp.le)
      (Real.rpow_nonneg (norm_nonneg _) p)
  exact (hsm.memDiskHardySpace_of_integrable_rpow hp hint).1

private lemma mulSmooth_star_radialSlice_conjDist_ofDiskHardySpace
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    {p : ℝ} (hφ : Complex.MemDiskHardySpace (smirnovQuot a b) p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h_arφ : Complex.MemDiskHardySpace
      (fun z ↦ Complex.evalHInftyDisc a ((r : ℂ) * z) * smirnovQuot a b z) p) :
    let a_r : Fourier.SmoothTwoPiFun 1 :=
      Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) hr0 hr1
    (Fourier.PeriodicDist.ofDiskHardySpace hφ).conjDist.mulSmooth (Fourier.smoothConj a_r) =
      (Fourier.PeriodicDist.ofDiskHardySpace h_arφ).conjDist := by
  intro a_r
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine Fourier.PeriodicDist.ext_circleFourierCoeff fun m ↦ ?_
  have hneg_m : -(fun _ : Fin 1 ↦ m) = fun _ ↦ -m := rfl
  rw [Fourier.fourierCoeffDist_mulSmooth_circle, Fourier.fourierCoeffDist_conjDist, hneg_m,
    Fourier.fourierCoeffDist_ofDiskHardySpace]
  have hstar_fc : ∀ k : ℤ,
      _root_.fourierCoeff (Fourier.circleFunOfSmooth (Fourier.smoothConj a_r)) k =
        if k ≤ 0 then star ((r : ℂ) ^ (-k).toNat *
          Complex.diskTaylorCoeff (Complex.evalHInftyDisc a) (-k).toNat)
        else 0 := fun k ↦ by
    have hst : _root_.fourierCoeff (Fourier.circleFunOfSmooth (Fourier.smoothConj a_r)) k =
        star (_root_.fourierCoeff (Fourier.circleFunOfSmooth a_r) (-k)) := by
      rw [_root_.fourierCoeff, _root_.fourierCoeff, Complex.star_def,
        ← integral_conj (μ := AddCircle.haarAddCircle (T := 1))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      have hf : star (fourier (T := 1) (-(-k)) t) = fourier (T := 1) (-k) t := by
        rw [neg_neg, Complex.star_def, fourier_neg]
      dsimp only
      rw [Fourier.circleFunOfSmooth_conj, Pi.star_apply, smul_eq_mul, smul_eq_mul, map_mul,
        ← Complex.star_def, hf, Complex.star_def]
    rw [hst, Fourier.fourierCoeff_radialSlice]
    split_ifs with hk1 hk2
    · rw [Complex.diskTaylorCoeff_def, div_eq_inv_mul, mul_comm (((-k).toNat.factorial : ℂ)⁻¹)]
    · exfalso; omega
    · exfalso; omega
    · rw [star_zero]
  have hterm_zero : ∀ n : ℤ,
      _root_.fourierCoeff (Fourier.circleFunOfSmooth (Fourier.smoothConj a_r)) (m - n) *
          Fourier.fourierCoeffDist (Fourier.PeriodicDist.ofDiskHardySpace hφ).conjDist
            (fun _ ↦ n) =
        if n ∈ Finset.Icc m 0 then
          star ((r : ℂ) ^ (n - m).toNat *
            Complex.diskTaylorCoeff (Complex.evalHInftyDisc a) (n - m).toNat *
            Complex.diskTaylorCoeff (smirnovQuot a b) (-n).toNat)
        else 0 := fun n ↦ by
    have hneg_n : -(fun _ : Fin 1 ↦ n) = fun _ ↦ -n := rfl
    rw [hstar_fc (m - n), Fourier.fourierCoeffDist_conjDist, hneg_n,
      Fourier.fourierCoeffDist_ofDiskHardySpace]
    simp only [Finset.mem_Icc]
    split_ifs <;> first | (exfalso; omega) | (simp only [neg_sub, ← star_mul, mul_comm]; done) |
      simp
  rw [tsum_congr hterm_zero]
  have hsum_fin :
      (∑' n : ℤ, if n ∈ Finset.Icc m 0 then
          star ((r : ℂ) ^ (n - m).toNat *
            Complex.diskTaylorCoeff (Complex.evalHInftyDisc a) (n - m).toNat *
            Complex.diskTaylorCoeff (smirnovQuot a b) (-n).toNat)
        else 0) =
        ∑ n ∈ Finset.Icc m 0,
          star ((r : ℂ) ^ (n - m).toNat *
            Complex.diskTaylorCoeff (Complex.evalHInftyDisc a) (n - m).toNat *
            Complex.diskTaylorCoeff (smirnovQuot a b) (-n).toNat) := by
    rw [tsum_eq_sum (s := Finset.Icc m 0) fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd hn h
  rw [hsum_fin]
  rcases le_or_gt m 0 with hm | hm
  · rw [ite_eq_left_iff.mpr (by intro h; omega), Complex.star_def]
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have hmN : m = -(N : ℤ) := by omega
    subst hmN
    have hmul :
        Complex.diskTaylorCoeff
            (fun z ↦ Complex.evalHInftyDisc a ((r : ℂ) * z) * smirnovQuot a b z)
            (- -(N : ℤ)).toNat =
          ∑ j ∈ Finset.range (N + 1),
            ((r : ℂ) ^ j * Complex.diskTaylorCoeff (Complex.evalHInftyDisc a) j) *
              Complex.diskTaylorCoeff (smirnovQuot a b) (N - j) := by
      rw [neg_neg, Int.toNat_natCast]
      have hdiff_ar : DifferentiableOn ℂ (fun z ↦ Complex.evalHInftyDisc a ((r : ℂ) * z))
          (ball (0 : ℂ) 1) := by
        refine (Complex.differentiableOn_evalHInftyDisc a).comp
          ((differentiable_const _).mul differentiable_id).differentiableOn fun z hz ↦ ?_
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1
      rw [diskTaylorCoeff_mul_of_differentiableOn hdiff_ar (differentiableOn_smirnovQuot hab) N]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [diskTaylorCoeff_radDil (Complex.evalHInftyDisc a)
        (Complex.differentiableOn_evalHInftyDisc a) hr0 hr1 j]
    rw [hmul, map_sum, ← Complex.star_def]
    refine Finset.sum_bij (fun n _ ↦ (n - -(N : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨(j : ℤ) - N, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn; rw [Finset.mem_Icc] at hn
      have hsub : (-n).toNat = N - (n - -(N : ℤ)).toNat := by omega
      rw [hsub]
  · rw [ite_eq_right_iff.mpr (by intro h; omega), star_zero]
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private lemma memLp_star_radialBoundaryValue_mul
    (a : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (G : HardySpace) :
    MemLp (star (Complex.radialBoundaryValue a) * ((G : L2T) : UnitAddCircle → ℂ)) 2 μT := by
  have ha_meas : AEStronglyMeasurable (star (Complex.radialBoundaryValue a)) volume :=
    continuous_star.comp_aestronglyMeasurable
      (Complex.integrable_radialBoundaryValue_hInfty a).1
  have ha_top : MemLp (star (Complex.radialBoundaryValue a)) ∞ μT :=
    memLp_top_of_bound (haar_vol ▸ ha_meas) ‖a‖
      (Filter.Eventually.of_forall fun t ↦ by
        simpa only [Pi.star_apply, norm_star] using
          Complex.norm_radialBoundaryValue_le_norm a t)
  exact (ha_top.smul (MeasureTheory.Lp.memLp (G : L2T))).ae_eq
    (Filter.Eventually.of_forall fun t ↦ smul_eq_mul _ _)

private lemma tendstoInDist_mulSmooth_hardySpace
    (a : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (G : HardySpace) :
    Fourier.PeriodicDist.TendstoInDist
      (fun r : ℝ ↦
        if h : 0 ≤ r ∧ r < 1 then
          (Fourier.PeriodicDist.ofCircleIntegrable
            ((MeasureTheory.Lp.memLp (G : L2T)).integrable one_le_two)).mulSmooth
            (Fourier.smoothConj
              (Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) h.1 h.2))
        else 0)
      (𝓝[<] (1 : ℝ))
      (Fourier.PeriodicDist.ofCircleIntegrable
        ((memLp_star_radialBoundaryValue_mul a G).integrable one_le_two)) := by
  let a_bd : UnitAddCircle → ℂ := Complex.radialBoundaryValue a
  let g_fn : UnitAddCircle → ℂ := (G : L2T)
  have hmem_bd : MemLp (star a_bd * g_fn) 2 μT := memLp_star_radialBoundaryValue_mul a G
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let u_g : Fourier.PeriodicDist 1 ℂ :=
    Fourier.PeriodicDist.ofCircleIntegrable ((MeasureTheory.Lp.memLp (G : L2T)).integrable
      one_le_two)
  let F : ℝ → UnitAddCircle → ℂ := fun r t ↦
    if h : 0 ≤ r ∧ r < 1 then
      star (Complex.evalHInftyDisc a ((r : ℂ) * toC t)) * g_fn t
    else 0
  have hF_int : ∀ r : ℝ, Integrable (F r) μT := fun r ↦ by
    by_cases h : 0 ≤ r ∧ r < 1
    · have hc : Continuous (fun t : UnitAddCircle ↦
          star (Complex.evalHInftyDisc a ((r : ℂ) * toC t))) := by
        simpa only [Fourier.circleFunOfSmooth_conj, Pi.star_def,
          Fourier.circleFunOfSmooth_radialSlice] using
          Fourier.continuous_circleFunOfSmooth (Fourier.smoothConj
            (Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) h.1 h.2))
      have htop : MemLp (fun t : UnitAddCircle ↦
          star (Complex.evalHInftyDisc a ((r : ℂ) * toC t))) ∞ μT :=
        memLp_top_of_bound hc.aestronglyMeasurable ‖a‖ (Filter.Eventually.of_forall fun t ↦ by
          rw [norm_star]; exact Complex.norm_evalHInftyDisc_le a _)
      have hmem : MemLp (F r) 2 μT :=
        (htop.smul (MeasureTheory.Lp.memLp (G : L2T))).ae_eq
          (Filter.Eventually.of_forall fun t ↦ by
            rw [Pi.smul_apply', smul_eq_mul]
            dsimp only [F]; rw [dite_eq_left_of_eq_true (eq_true h)])
      exact hmem.integrable one_le_two
    · simp [F, h]
  have hdist_eq : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      (if h : 0 ≤ r ∧ r < 1 then
        u_g.mulSmooth (Fourier.smoothConj
          (Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) h.1 h.2))
      else 0) = Fourier.PeriodicDist.ofCircleIntegrable (hF_int r) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hmem : 0 ≤ r ∧ r < 1 := ⟨hr.1.le, hr.2⟩
    rw [dite_eq_left_of_eq_true (eq_true hmem)]
    ext ψ
    rw [Fourier.PeriodicDist.toLinearMap_apply, Fourier.PeriodicDist.toLinearMap_apply,
      Fourier.PeriodicDist.mulSmooth_apply, Fourier.PeriodicDist.ofCircleIntegrable_apply,
      Fourier.PeriodicDist.ofCircleIntegrable_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [F, dite_eq_left_of_eq_true (eq_true hmem), Fourier.circleFunOfSmooth_mul,
      Fourier.circleFunOfSmooth_conj, Fourier.circleFunOfSmooth_radialSlice, Pi.mul_apply,
      Pi.star_apply, smul_eq_mul, g_fn]
    ring
  have hlim_L1 : Filter.Tendsto
      (fun r : ℝ ↦ ∫ t : UnitAddCircle, ‖F r t - (star a_bd * g_fn) t‖ ∂μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hbound_int : Integrable (fun t : UnitAddCircle ↦ 2 * ‖a‖ * ‖g_fn t‖) μT :=
      ((MeasureTheory.Lp.memLp (G : L2T)).integrable one_le_two).norm.const_mul (2 * ‖a‖)
    have hmeas : ∀ᶠ r in 𝓝[<] (1 : ℝ),
        AEStronglyMeasurable (fun t ↦ ‖F r t - (star a_bd * g_fn) t‖) μT := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
      exact ((hF_int r).sub (hmem_bd.integrable one_le_two)).norm.aestronglyMeasurable
    have hbd : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ᵐ t ∂μT,
        ‖‖F r t - (star a_bd * g_fn) t‖‖ ≤ 2 * ‖a‖ * ‖g_fn t‖ := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      refine Filter.Eventually.of_forall fun t ↦ ?_
      have hmem : 0 ≤ r ∧ r < 1 := ⟨hr.1.le, hr.2⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 : ‖F r t‖ ≤ ‖a‖ * ‖g_fn t‖ := by
        simp only [F, dite_eq_left_of_eq_true (eq_true hmem), norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (Complex.norm_evalHInftyDisc_le a _) (norm_nonneg _)
      have h2 : ‖(star a_bd * g_fn) t‖ ≤ ‖a‖ * ‖g_fn t‖ := by
        simp only [Pi.mul_apply, Pi.star_apply, norm_mul, norm_star, a_bd]
        exact mul_le_mul_of_nonneg_right (Complex.norm_radialBoundaryValue_le_norm a t)
          (norm_nonneg _)
      calc
        ‖F r t - (star a_bd * g_fn) t‖ ≤ ‖F r t‖ + ‖(star a_bd * g_fn) t‖ := norm_sub_le _ _
        _ ≤ ‖a‖ * ‖g_fn t‖ + ‖a‖ * ‖g_fn t‖ := add_le_add h1 h2
        _ = 2 * ‖a‖ * ‖g_fn t‖ := by ring
    have hlim_ae : ∀ᵐ t ∂μT, Filter.Tendsto
        (fun r : ℝ ↦ ‖F r t - (star a_bd * g_fn) t‖) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      filter_upwards [haar_vol ▸ Complex.fatouRadialLimitProperty a] with t ⟨L, hL⟩
      have ha_lim : Filter.Tendsto
          (fun r : ℝ ↦ Complex.evalHInftyDisc a ((r : ℂ) * toC t))
          (𝓝[<] (1 : ℝ)) (𝓝 (a_bd t)) := by
        rw [show a_bd t = L from hL.radialBoundaryValue_eq]
        refine (Complex.hasRadialBoundaryLimitAt_iff.mp hL).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
        rw [Complex.evalHInftyDisc_def]
      have hsub_lim : Filter.Tendsto
          (fun r : ℝ ↦ ‖(star (Complex.evalHInftyDisc a ((r : ℂ) * toC t)) -
            star (a_bd t)) * g_fn t‖)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have h0 : ‖(star (a_bd t) - star (a_bd t)) * g_fn t‖ = 0 := by simp
        rw [← h0]
        exact (((continuous_star.tendsto (a_bd t)).comp ha_lim).sub_const _ |>.mul_const
          (g_fn t)).norm
      refine hsub_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hmem : 0 ≤ r ∧ r < 1 := ⟨hr.1.le, hr.2⟩
      simp only [F, dite_eq_left_of_eq_true (eq_true hmem), Pi.mul_apply, Pi.star_apply, sub_mul]
    have hdc := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ 2 * ‖a‖ * ‖g_fn t‖) hmeas hbd hbound_int hlim_ae
    simpa only [integral_zero] using hdc
  rw [Fourier.PeriodicDist.tendstoInDist_iff]
  intro ψ
  exact ((Fourier.PeriodicDist.tendstoInDist_iff.mp
    (Fourier.PeriodicDist.tendstoInDist_ofCircleIntegrable_of_L1 hF_int
      (hmem_bd.integrable one_le_two) hlim_L1)) ψ).congr'
    (hdist_eq.mono fun r hr ↦ by dsimp only; dsimp only [u_g] at hr; rw [hr])

private lemma memDiskHardySpace_radDil_mul_sub
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    {p : ℝ} (hφ : Complex.MemDiskHardySpace (smirnovQuot a b) p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let ψ := fun z ↦ Complex.evalHInftyDisc a ((r : ℂ) * z) * smirnovQuot a b z -
      Complex.evalHInftyDisc b z
    Complex.MemDiskHardySpace ψ p ∧
      ∀ hψ : Complex.MemDiskHardySpace ψ p,
        ‖Complex.DiskHardySpace.ofMemDiskHardySpace hψ‖ ^ p ≤ ∫ t : UnitAddCircle,
          ‖Complex.evalHInftyDisc a ((r : ℂ) * toC t) - Complex.radialBoundaryValue a t‖ ^ p *
            ‖Complex.smirnovBoundaryValue (smirnovQuot a b) t‖ ^ p ∂volume := by
  intro ψ
  have hp : 0 < p := hφ.pos
  have ha_out : Complex.IsOuterElement a := (Complex.isPythagoreanPair_iff.mp hab).2.2.1
  have hφ_sm : Complex.IsDiskSmirnov (smirnovQuot a b) :=
    hab.isDiskSmirnov_div.congr fun z _ ↦ (smirnovQuot_def a b z).symm
  obtain ⟨hint_φ, _⟩ := hφ_sm.integrable_rpow_smirnovBoundaryValue_of_memDiskHardySpace hφ
  have hsm : Complex.IsDiskSmirnov ψ :=
    ((isDiskSmirnov_radDil_evalHInftyDisc a hr0 hr1).mul hφ_sm).sub
      (Complex.IsDiskSmirnov.of_hInfty b)
  have hae : ∀ᵐ t : UnitAddCircle ∂volume,
      ‖Complex.smirnovBoundaryValue ψ t‖ ^ p =
        ‖Complex.evalHInftyDisc a ((r : ℂ) * toC t) - Complex.radialBoundaryValue a t‖ ^ p *
          ‖Complex.smirnovBoundaryValue (smirnovQuot a b) t‖ ^ p := by
    have hdiv := Complex.IsDiskSmirnov.smirnovBoundaryValue_eq_div ha_out
      (ψ := b) (φ := smirnovQuot a b) (fun _ _ ↦ smirnovQuot_def a b _)
    filter_upwards [hdiv, hφ_sm.ae_tendsto_smirnovBoundaryValue,
      Complex.fatouRadialLimitProperty b, ha_out.2.2.1] with t hdivt hφ_lim ⟨Lb, hLb⟩ ha_nz
    have har_lim : Filter.Tendsto
        (fun ρ : ℝ ↦ Complex.evalHInftyDisc a ((r : ℂ) * ((ρ : ℂ) * toC t)))
        (𝓝[<] (1 : ℝ)) (𝓝 (Complex.evalHInftyDisc a ((r : ℂ) * toC t))) := by
      have hmem : (r : ℂ) * toC t ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          Circle.norm_coe, mul_one]
        exact hr1
      have hca := ((Complex.differentiableOn_evalHInftyDisc a).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hmem)).comp (continuous_const.mul continuous_id).continuousAt
      have hray : Filter.Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * toC t) (𝓝[<] (1 : ℝ)) (𝓝 (toC t)) := by
        simpa using ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const
          (toC t)
      exact hca.tendsto.comp hray
    have hb_lim : Filter.Tendsto
        (fun ρ : ℝ ↦ Complex.evalHInftyDisc b ((ρ : ℂ) * toC t))
        (𝓝[<] (1 : ℝ)) (𝓝 (Complex.radialBoundaryValue b t)) := by
      rw [hLb.radialBoundaryValue_eq]
      refine (Complex.hasRadialBoundaryLimitAt_iff.mp hLb).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ _; rw [Complex.evalHInftyDisc_def]
    have hprod_lim : Filter.Tendsto (fun ρ : ℝ ↦ ψ ((ρ : ℂ) * toC t)) (𝓝[<] (1 : ℝ))
        (𝓝 (Complex.evalHInftyDisc a ((r : ℂ) * toC t) *
          Complex.smirnovBoundaryValue (smirnovQuot a b) t - Complex.radialBoundaryValue b t)) :=
      (har_lim.mul hφ_lim).sub hb_lim
    rw [Complex.smirnovBoundaryValue_eq_of_tendsto hprod_lim, hdivt]
    have heq : Complex.evalHInftyDisc a ((r : ℂ) * toC t) *
        (Complex.radialBoundaryValue b t / Complex.radialBoundaryValue a t) -
        Complex.radialBoundaryValue b t =
        (Complex.evalHInftyDisc a ((r : ℂ) * toC t) - Complex.radialBoundaryValue a t) *
          (Complex.radialBoundaryValue b t / Complex.radialBoundaryValue a t) := by
      rw [sub_mul, mul_div_cancel₀ _ ha_nz]
    rw [heq, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hint : Integrable (fun t : UnitAddCircle ↦ ‖Complex.smirnovBoundaryValue ψ t‖ ^ p)
      volume := by
    refine (hint_φ.const_mul ((2 * ‖a‖) ^ p)).mono'
      (((Real.continuous_rpow_const hp.le).comp continuous_norm).comp_aestronglyMeasurable
        hsm.aestronglyMeasurable_smirnovBoundaryValue) ?_
    filter_upwards [hae] with t ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), ht]
    have hdiff_le : ‖Complex.evalHInftyDisc a ((r : ℂ) * toC t) -
        Complex.radialBoundaryValue a t‖ ≤ 2 * ‖a‖ :=
      (norm_sub_le _ _).trans (by
        linarith [Complex.norm_evalHInftyDisc_le a ((r : ℂ) * toC t),
          Complex.norm_radialBoundaryValue_le_norm a t])
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hdiff_le hp.le)
      (Real.rpow_nonneg (norm_nonneg _) p)
  have hmax := hsm.memDiskHardySpace_of_integrable_rpow hp hint
  exact ⟨hmax.1, fun hψ ↦ (hmax.2 hψ).trans_eq (integral_congr_ae hae)⟩

private lemma tendsto_diskHardySpace_norm_radDil_mul_sub
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    {p : ℝ} (hφ : Complex.MemDiskHardySpace (smirnovQuot a b) p) :
    Filter.Tendsto
      (fun r : ℝ ↦
        if h : 0 ≤ r ∧ r < 1 then
          ‖Complex.DiskHardySpace.ofMemDiskHardySpace
            (memDiskHardySpace_radDil_mul_sub hab hφ h.1 h.2).1‖
        else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hp : 0 < p := hφ.pos
  have hφ_sm : Complex.IsDiskSmirnov (smirnovQuot a b) :=
    hab.isDiskSmirnov_div.congr fun z _ ↦ (smirnovQuot_def a b z).symm
  obtain ⟨hint_φ, _⟩ := hφ_sm.integrable_rpow_smirnovBoundaryValue_of_memDiskHardySpace hφ
  let bound : UnitAddCircle → ℝ := fun t ↦
    (2 * ‖a‖) ^ p * ‖Complex.smirnovBoundaryValue (smirnovQuot a b) t‖ ^ p
  have hbound_int : Integrable bound volume := hint_φ.const_mul ((2 * ‖a‖) ^ p)
  let G : ℝ → UnitAddCircle → ℝ := fun r t ↦
    ‖Complex.evalHInftyDisc a ((r : ℂ) * toC t) - Complex.radialBoundaryValue a t‖ ^ p *
      ‖Complex.smirnovBoundaryValue (smirnovQuot a b) t‖ ^ p
  have hG_meas : ∀ᶠ r in 𝓝[<] (1 : ℝ), AEStronglyMeasurable (G r) volume := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hc : Continuous (fun t : UnitAddCircle ↦
        Complex.evalHInftyDisc a ((r : ℂ) * toC t)) := by
      have hball : ∀ t : UnitAddCircle, (r : ℂ) * toC t ∈ ball (0 : ℂ) 1 := fun t ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          Circle.norm_coe, mul_one]; exact hr.2
      exact (Complex.differentiableOn_evalHInftyDisc a).continuousOn.comp_continuous
        (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)) hball
    have ha_meas : AEStronglyMeasurable
        (fun t : UnitAddCircle ↦ Complex.evalHInftyDisc a ((r : ℂ) * toC t) -
          Complex.radialBoundaryValue a t) volume :=
      hc.aestronglyMeasurable.sub (Complex.integrable_radialBoundaryValue_hInfty a).1
    exact (((Real.continuous_rpow_const hp.le).comp continuous_norm).comp_aestronglyMeasurable
      ha_meas).mul
      (((Real.continuous_rpow_const hp.le).comp continuous_norm).comp_aestronglyMeasurable
        hφ_sm.aestronglyMeasurable_smirnovBoundaryValue)
  have hG_bd : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ᵐ t : UnitAddCircle ∂volume, ‖G r t‖ ≤ bound t := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _
    refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (norm_nonneg _) p))]
    have hdiff_le : ‖Complex.evalHInftyDisc a ((r : ℂ) * toC t) -
        Complex.radialBoundaryValue a t‖ ≤ 2 * ‖a‖ :=
      (norm_sub_le _ _).trans (by
        linarith [Complex.norm_evalHInftyDisc_le a ((r : ℂ) * toC t),
          Complex.norm_radialBoundaryValue_le_norm a t])
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hdiff_le hp.le)
      (Real.rpow_nonneg (norm_nonneg _) p)
  have hG_lim : ∀ᵐ t : UnitAddCircle ∂volume,
      Filter.Tendsto (fun r : ℝ ↦ G r t) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    filter_upwards [Complex.fatouRadialLimitProperty a] with t ⟨La, hLa⟩
    have ha_lim : Filter.Tendsto
        (fun r : ℝ ↦ Complex.evalHInftyDisc a ((r : ℂ) * toC t))
        (𝓝[<] (1 : ℝ)) (𝓝 (Complex.radialBoundaryValue a t)) := by
      rw [hLa.radialBoundaryValue_eq]
      refine (Complex.hasRadialBoundaryLimitAt_iff.mp hLa).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r _; rw [Complex.evalHInftyDisc_def]
    have hsub_norm : Filter.Tendsto
        (fun r : ℝ ↦ ‖Complex.evalHInftyDisc a ((r : ℂ) * toC t) -
          Complex.radialBoundaryValue a t‖) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        (ha_lim.sub_const (Complex.radialBoundaryValue a t)).norm
    have hpow_lim : Filter.Tendsto
        (fun r : ℝ ↦ ‖Complex.evalHInftyDisc a ((r : ℂ) * toC t) -
          Complex.radialBoundaryValue a t‖ ^ p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
        ((Real.continuous_rpow_const hp.le).tendsto 0).comp hsub_norm
    simpa only [zero_mul] using hpow_lim.mul_const
      (‖Complex.smirnovBoundaryValue (smirnovQuot a b) t‖ ^ p)
  have hdc : Filter.Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle, G r t ∂volume)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [integral_zero] using MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      bound hG_meas hG_bd hbound_int hG_lim
  have hrpow_lim : Filter.Tendsto
      (fun r : ℝ ↦
        (if h : 0 ≤ r ∧ r < 1 then
          ‖Complex.DiskHardySpace.ofMemDiskHardySpace
            (memDiskHardySpace_radDil_mul_sub hab hφ h.1 h.2).1‖
        else 0) ^ p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun r ↦ ?_) ?_ hdc
    · split_ifs
      · exact Real.rpow_nonneg (Complex.DiskHardySpace.norm_nonneg_of_pos _) p
      · simp [Real.zero_rpow hp.ne']
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [dite_eq_left_of_eq_true (eq_true ⟨hr.1.le, hr.2⟩)]
      exact (memDiskHardySpace_radDil_mul_sub hab hφ hr.1.le hr.2).2 _
  have h1p : (0 : ℝ) < 1 / p := one_div_pos.mpr hp
  have hcont_inv : Filter.Tendsto
      (fun r : ℝ ↦
        ((if h : 0 ≤ r ∧ r < 1 then
            ‖Complex.DiskHardySpace.ofMemDiskHardySpace
              (memDiskHardySpace_radDil_mul_sub hab hφ h.1 h.2).1‖
          else 0) ^ p) ^ (1 / p)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hp.ne')] using
      ((Real.continuous_rpow_const h1p.le).tendsto 0).comp hrpow_lim
  refine hcont_inv.congr fun r ↦ ?_
  have hnn : 0 ≤ if h : 0 ≤ r ∧ r < 1 then
      ‖Complex.DiskHardySpace.ofMemDiskHardySpace
        (memDiskHardySpace_radDil_mul_sub hab hφ h.1 h.2).1‖
    else 0 := by
    split_ifs
    · exact Complex.DiskHardySpace.norm_nonneg_of_pos _
    · exact le_rfl
  rw [← Real.rpow_mul hnn, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Theorem `\label{T:Hp}` part (ii)** (`arXiv:2605.30114v3`, `arXiv_R2.tex:398-420, 552-632`):
under the hypotheses of `hp_case_abs_summable`, if in addition
$\sum_{m \ge 0} \bigl|\sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{f}(m+n)\bigr|^2 < \infty$,
then $f \in \mathcal{H}(b)$ and
$$\|f\|_{\mathcal{H}(b)}^2 = \sum_{m \ge 0} |\hat{f}(m)|^2
  + \sum_{m \ge 0} \Bigl|\sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{f}(m+n)\Bigr|^2.$$ -/
theorem hp_case_mem_and_norm_sq {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2)
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (hφ : Complex.MemDiskHardySpace (smirnovQuot a b) p)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hfh : Summable fun m : ℕ ↦ (m : ℝ) ^ (2 / p - 1) * ‖Complex.diskTaylorCoeff f m‖ ^ 2)
    (hcond : Summable fun m : ℕ ↦
      ‖∑' n : ℕ, starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
        Complex.diskTaylorCoeff f (m + n)‖ ^ 2) :
    ∃ F : DeBrangesRovnyakSpace b,
      (∀ z ∈ ball (0 : ℂ) 1, F.diskFunction z = f z) ∧
      ‖F‖ ^ 2 = (∑' m : ℕ, ‖Complex.diskTaylorCoeff f m‖ ^ 2) +
        ∑' m : ℕ, ‖∑' n : ℕ,
          starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
            Complex.diskTaylorCoeff f (m + n)‖ ^ 2 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hf_l2 := summable_norm_sq_diskTaylorCoeff_of_weighted hp₀ hp₂ hfh
  obtain ⟨F₀, hF₀_disk, hF₀_coeff, hF₀_norm⟩ :=
    exists_hardySpace_of_differentiableOn_summable hf hf_l2
  have hF₀_sob := inSobolev_of_weighted_taylor hp₀ hp₂ F₀ hF₀_coeff hfh
  let s : ℝ := 1 / p - 1 / 2
  let uφ := (Fourier.PeriodicDist.ofDiskHardySpace hφ).conjDist
  let uf := Fourier.PeriodicDist.ofDiskHardySpace (Complex.memDiskHardySpace_diskFunction F₀)
  have huφ : Fourier.MemCircleSobolevDist (-s) uφ :=
    (Fourier.memCircleSobolevDist_ofDiskHardySpace hp₂ hφ).conjDist
  have huf : Fourier.MemCircleSobolevDist (-(-s)) uf := by
    simpa only [neg_neg] using hF₀_sob
  let P : Fourier.PeriodicDist 1 ℂ := Fourier.prodSobolev huφ huf
  let G : HardySpace := hardySpaceOfSummable hcond
  let ug : Fourier.PeriodicDist 1 ℂ := Fourier.PeriodicDist.ofCircleIntegrable
    ((MeasureTheory.Lp.memLp (G : L2T)).integrable one_le_two)
  have hP_sub_ug_nonneg : ∀ k : ℤ, 0 ≤ k →
      Fourier.fourierCoeffDist (P - ug) (fun _ ↦ k) = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Fourier.fourierCoeffDist_sub,
      (fourierCoeff_prodSobolev_conj_hardy hφ hp₂ F₀ hF₀_coeff hF₀_sob m).2,
      Fourier.fourierCoeffDist_ofCircleIntegrable, ← hardyBasis_repr,
      hardyBasis_repr_hardySpaceOfSummable, sub_eq_zero]
    refine tsum_congr fun n ↦ ?_
    rw [show (m : ℤ) + n = ((m + n : ℕ) : ℤ) by omega, taylorCoeffZ_natCast]
  have hmul_zero : ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℤ), 0 ≤ m →
      Fourier.fourierCoeffDist
        ((P - ug).mulSmooth (Fourier.smoothConj
          (Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) hr0 hr1)))
        (fun _ ↦ m) = 0 := fun r hr0 hr1 m hm ↦ by
    refine Fourier.fourierCoeffDist_mulSmooth_conj_eq_zero_of_analytic (fun k hk ↦ ?_)
      hP_sub_ug_nonneg hm
    rw [Fourier.fourierCoeff_radialSlice, ite_eq_right_iff.mpr (by intro h; omega)]
  let a_bd : UnitAddCircle → ℂ := Complex.radialBoundaryValue a
  let b_bd : UnitAddCircle → ℂ := Complex.radialBoundaryValue b
  let f_fn : UnitAddCircle → ℂ := (F₀ : L2T)
  let g_fn : UnitAddCircle → ℂ := (G : L2T)
  have hb_top : MemLp (star b_bd) ∞ μT :=
    memLp_top_of_bound (haar_vol ▸ continuous_star.comp_aestronglyMeasurable
      (Complex.integrable_radialBoundaryValue_hInfty b).1) ‖b‖
      (Filter.Eventually.of_forall fun t ↦ by
        simpa only [b_bd, Pi.star_apply, norm_star] using
          Complex.norm_radialBoundaryValue_le_norm b t)
  have hmem_ag : MemLp (star a_bd * g_fn) 2 μT := memLp_star_radialBoundaryValue_mul a G
  have hmem_bf : MemLp (star b_bd * f_fn) 2 μT := memLp_star_radialBoundaryValue_mul b F₀
  let limit_ag :=
    Fourier.PeriodicDist.ofCircleIntegrable (hmem_ag.integrable one_le_two)
  let limit_bf :=
    Fourier.PeriodicDist.ofCircleIntegrable (hmem_bf.integrable one_le_two)
  have hlim_ag := tendstoInDist_mulSmooth_hardySpace a G
  have hb_hardy : Complex.MemDiskHardySpace (Complex.evalHInftyDisc b) p :=
    Complex.memDiskHardySpace_evalHInftyDisc b hp₀
  let ub : Fourier.PeriodicDist 1 ℂ := (Fourier.PeriodicDist.ofDiskHardySpace hb_hardy).conjDist
  have hub : Fourier.MemCircleSobolevDist (-s) ub :=
    (Fourier.memCircleSobolevDist_ofDiskHardySpace hp₂ hb_hardy).conjDist
  have hP_b_eq : Fourier.prodSobolev hub huf = limit_bf := by
    have hb_eq : Fourier.PeriodicDist.ofDiskHardySpace hb_hardy =
        Fourier.PeriodicDist.ofCircleIntegrable
          (by
            rw [show (AddCircle.haarAddCircle (T := 1)) = volume from haar_vol.symm]
            exact Complex.integrable_radialBoundaryValue_hInfty b) := by
      have hsym :=
        Fourier.ofDiskHardySpace_diskFunction_eq_ofCircleIntegrable (symbolHardy b)
      have hdisk_eq : Fourier.PeriodicDist.ofDiskHardySpace hb_hardy =
          Fourier.PeriodicDist.ofDiskHardySpace
            (Complex.memDiskHardySpace_diskFunction (symbolHardy b)) := by
        refine Fourier.PeriodicDist.ext_circleFourierCoeff fun n ↦ ?_
        rw [Fourier.fourierCoeffDist_ofDiskHardySpace, Fourier.fourierCoeffDist_ofDiskHardySpace]
        split_ifs with hn
        · simp only [Complex.diskTaylorCoeff_def]
          congr 1
          exact Filter.EventuallyEq.iteratedDeriv_eq _ (Filter.eventually_of_mem
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
            fun z hz ↦ (diskFunction_symbolHardy b (mem_ball_zero_iff.mp hz)).symm)
        · rfl
      rw [hdisk_eq, hsym]
      refine Fourier.PeriodicDist.ext_circleFourierCoeff fun n ↦ ?_
      rw [Fourier.fourierCoeffDist_ofCircleIntegrable,
        Fourier.fourierCoeffDist_ofCircleIntegrable]
      refine congrFun (fourierCoeff_congr_ae (f := ((symbolHardy b : HardySpace) : L2T)) ?_) n
      rw [symbolHardy_def, analyticToeplitz_def,
        TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (Complex.hInftyBoundaryEquiv b).2]
      have h0 : ((hardyBasis 0 : HardySpace) : L2T) =ᵐ[μT] fun _ ↦ (1 : ℂ) := by
        rw [coe_hardyBasis, coe_fourierBasis]
        filter_upwards [coeFn_fourierLp (T := 1) 2 (0 : ℤ)] with t ht
        change ((fourierLp (T := 1) 2 (0 : ℤ) : L2T) t) = 1
        rw [ht, fourier_zero]
      filter_upwards [Lp.multiplicationOperator_ae (Complex.hInftyBoundaryEquiv b : LinfT)
        (hardyBasis 0 : L2T), Complex.ae_hInftyBoundaryEquiv b, h0] with t ht hbd h1
      rw [ht, smul_eq_mul, hbd, h1, mul_one]
    have hub_eq : ub = Fourier.PeriodicDist.ofCircleIntegrable (hb_top.integrable le_top) := by
      dsimp [ub]
      rw [hb_eq, Fourier.PeriodicDist.conjDist_ofCircleIntegrable]
    have huf_eq : uf = Fourier.PeriodicDist.ofCircleIntegrable
        ((MeasureTheory.Lp.memLp (F₀ : L2T)).integrable one_le_two) :=
      Fourier.ofDiskHardySpace_diskFunction_eq_ofCircleIntegrable F₀
    have hub_0 : Fourier.MemCircleSobolevDist (0 : ℝ) ub := by
      rw [hub_eq]
      exact Fourier.memCircleSobolevDist_zero_of_memLp (hb_top.mono_exponent le_top)
    have huf_0 : Fourier.MemCircleSobolevDist (-0 : ℝ) uf := by
      rw [neg_zero, huf_eq]
      exact Fourier.memCircleSobolevDist_zero_of_memLp (MeasureTheory.Lp.memLp (F₀ : L2T))
    rw [Fourier.prodSobolev_congr_order hub huf hub_0 huf_0]
    have hmul := Fourier.prodSobolev_eq_ofCircleIntegrable_mul
      (hb_top.mono_exponent le_top) (MeasureTheory.Lp.memLp (F₀ : L2T))
    refine (Fourier.PeriodicDist.ext_circleFourierCoeff fun m ↦ ?_).trans hmul
    rw [Fourier.fourierCoeffDist_prodSobolev, Fourier.fourierCoeffDist_prodSobolev]
    exact tsum_congr fun n ↦ by rw [hub_eq, huf_eq]
  have hlim_bf : Fourier.PeriodicDist.TendstoInDist
      (fun r : ℝ ↦
        if h : 0 ≤ r ∧ r < 1 then
          P.mulSmooth (Fourier.smoothConj
            (Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) h.1 h.2))
        else 0)
      (𝓝[<] (1 : ℝ)) limit_bf := by
    obtain ⟨C, hC_pos, hC_bd⟩ :=
      Fourier.exists_circleSobolevNorm_ofDiskHardySpace_le hp₀ hp₂
    let u_r : ℝ → Fourier.PeriodicDist 1 ℂ := fun r ↦
      if h : 0 ≤ r ∧ r < 1 then
        (Fourier.PeriodicDist.ofDiskHardySpace
          (memDiskHardySpace_radDil_mul hab hφ h.1 h.2)).conjDist
      else ub
    have hu_r : ∀ r : ℝ, Fourier.MemCircleSobolevDist (-s) (u_r r) := fun r ↦ by
      dsimp [u_r]
      split_ifs with h
      · exact (Fourier.memCircleSobolevDist_ofDiskHardySpace hp₂
          (memDiskHardySpace_radDil_mul hab hφ h.1 h.2)).conjDist
      · exact hub
    have hnorm_lim : Filter.Tendsto (fun r : ℝ ↦ Fourier.circleSobolevNorm (-s) (u_r r - ub))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hsqz : Filter.Tendsto
          (fun r : ℝ ↦ C *
            if h : 0 ≤ r ∧ r < 1 then
              ‖Complex.DiskHardySpace.ofMemDiskHardySpace
                (memDiskHardySpace_radDil_mul_sub hab hφ h.1 h.2).1‖
            else 0)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_diskHardySpace_norm_radDil_mul_sub hab hφ).const_mul C
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
        Fourier.circleSobolevNorm_nonneg _ _) ?_ hsqz
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hmem : 0 ≤ r ∧ r < 1 := ⟨hr.1.le, hr.2⟩
      simp only [u_r, dite_eq_left_of_eq_true (eq_true hmem)]
      have hdiff_mem := (memDiskHardySpace_radDil_mul_sub hab hφ hmem.1 hmem.2).1
      have hsub_eq :
          (Fourier.PeriodicDist.ofDiskHardySpace
              (memDiskHardySpace_radDil_mul hab hφ hmem.1 hmem.2)).conjDist - ub =
            (Fourier.PeriodicDist.ofDiskHardySpace hdiff_mem).conjDist := by
        refine Fourier.PeriodicDist.ext_circleFourierCoeff fun n ↦ ?_
        have hneg_n : -(fun _ : Fin 1 ↦ n) = fun _ ↦ -n := rfl
        rw [Fourier.fourierCoeffDist_sub, Fourier.fourierCoeffDist_conjDist,
          Fourier.fourierCoeffDist_conjDist, Fourier.fourierCoeffDist_conjDist, hneg_n,
          Fourier.fourierCoeffDist_ofDiskHardySpace, Fourier.fourierCoeffDist_ofDiskHardySpace,
          Fourier.fourierCoeffDist_ofDiskHardySpace]
        split_ifs with hn
        · rw [← star_sub, ← diskTaylorCoeff_sub_ball
            (memDiskHardySpace_radDil_mul hab hφ hmem.1 hmem.2).differentiableOn
            hb_hardy.differentiableOn]
          rfl
        · simp
      rw [hsub_eq, Fourier.circleSobolevNorm_conjDist]
      exact (hC_bd _ hdiff_mem).2
    have hprod_lim := Fourier.tendstoInDist_prodSobolev_of_tendsto_circleSobolevNorm_left
      hu_r hub huf hnorm_lim
    rw [hP_b_eq] at hprod_lim
    rw [Fourier.PeriodicDist.tendstoInDist_iff]
    intro ψ
    refine (Fourier.PeriodicDist.tendstoInDist_iff.mp hprod_lim ψ).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hmem : 0 ≤ r ∧ r < 1 := ⟨hr.1.le, hr.2⟩
    have h_rhs :
        (if h : 0 ≤ r ∧ r < 1 then
            P.mulSmooth (Fourier.smoothConj
              (Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) h.1 h.2))
          else 0) =
          P.mulSmooth (Fourier.smoothConj
            (Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) hmem.1 hmem.2)) :=
      dite_eq_left_of_eq_true (eq_true hmem)
    rw [h_rhs, Fourier.mulSmooth_prodSobolev]
    have hconj_eq := mulSmooth_star_radialSlice_conjDist_ofDiskHardySpace hab hφ hmem.1 hmem.2
      (memDiskHardySpace_radDil_mul hab hφ hmem.1 hmem.2)
    congr 1
    refine Fourier.PeriodicDist.ext_circleFourierCoeff fun m ↦ ?_
    rw [Fourier.fourierCoeffDist_prodSobolev, Fourier.fourierCoeffDist_prodSobolev]
    refine tsum_congr fun n ↦ ?_
    congr 1
    dsimp [u_r]
    rw [dite_eq_left_of_eq_true (eq_true hmem), hconj_eq]
  have hlim_sub := hlim_bf.sub hlim_ag
  have hzero_lim : ∀ m : ℤ, 0 ≤ m →
      Fourier.fourierCoeffDist (limit_bf - limit_ag) (fun _ ↦ m) = 0 := fun m hm ↦ by
    have hfc := hlim_sub.fourierCoeffDist (fun _ ↦ m)
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
        Fourier.fourierCoeffDist
          ((if h : 0 ≤ r ∧ r < 1 then
              P.mulSmooth (Fourier.smoothConj
                (Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) h.1 h.2))
            else 0) -
            (if h : 0 ≤ r ∧ r < 1 then
              ug.mulSmooth (Fourier.smoothConj
                (Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) h.1 h.2))
            else 0))
          (fun _ ↦ m) = 0 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hmem : 0 ≤ r ∧ r < 1 := ⟨hr.1.le, hr.2⟩
      rw [dite_eq_left_of_eq_true (eq_true hmem), dite_eq_left_of_eq_true (eq_true hmem)]
      have hlin :
          P.mulSmooth (Fourier.smoothConj
              (Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) hmem.1 hmem.2)) -
            ug.mulSmooth (Fourier.smoothConj
              (Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) hmem.1 hmem.2)) =
            (P - ug).mulSmooth (Fourier.smoothConj
              (Fourier.radialSlice (Complex.differentiableOn_evalHInftyDisc a) hmem.1 hmem.2)) := by
        ext ψ
        simp [Fourier.PeriodicDist.sub_apply, Fourier.PeriodicDist.mulSmooth_apply]
      rw [hlin]
      exact hmul_zero r hmem.1 hmem.2 m hm
    exact tendsto_nhds_unique hfc (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hfc_adj : ∀ (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u : HardySpace) (m : ℕ),
      hardyBasis.repr (((analyticToeplitz ψ)†) u) m =
        _root_.fourierCoeff (star (Complex.radialBoundaryValue ψ) * ((u : L2T) : UnitAddCircle → ℂ))
          (m : ℤ) := by
    intro ψ u m
    rw [analyticToeplitz_def, TauCeti.adjoint_toeplitz, TauCeti.hardyBasis_repr_toeplitz_apply]
    refine congrFun (fourierCoeff_congr_ae
      (f := (star (Complex.hInftyBoundaryEquiv ψ : LinfT) • (u : L2T) : L2T)) ?_) (m : ℤ)
    filter_upwards
      [Lp.coeFn_lpSMul (r := 2) (star (Complex.hInftyBoundaryEquiv ψ : LinfT)) (u : L2T),
      Lp.coeFn_star (Complex.hInftyBoundaryEquiv ψ : LinfT),
      Complex.ae_hInftyBoundaryEquiv ψ] with t hsmul hst hbd
    rw [hsmul, Pi.smul_apply', hst, Pi.star_apply, hbd, smul_eq_mul, Pi.mul_apply, Pi.star_apply]
  have htb_ta : ((analyticToeplitz b)†) F₀ = ((analyticToeplitz a)†) G := by
    refine hardyBasis.repr.injective ?_
    ext m
    rw [hfc_adj b F₀ m, hfc_adj a G m]
    have h0 := hzero_lim m (Int.natCast_nonneg m)
    rw [Fourier.fourierCoeffDist_sub, Fourier.fourierCoeffDist_ofCircleIntegrable,
      Fourier.fourierCoeffDist_ofCircleIntegrable] at h0
    exact sub_eq_zero.mp h0
  obtain ⟨_, F, ⟨hF_hardy, hF_norm⟩, _⟩ := sarason_tb_ta_unique_norm_sq hab htb_ta
  refine ⟨F, fun z hz ↦ ?_, ?_⟩
  · rw [DeBrangesRovnyakSpace.diskFunction_def, hF_hardy, hF₀_disk z hz]
  · rw [hF_norm, hF₀_norm, norm_sq_hardySpaceOfSummable hcond]

end Papers.arxiv_2605_30114

end
