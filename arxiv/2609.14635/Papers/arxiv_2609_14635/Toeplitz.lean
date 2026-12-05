/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.BergmanProjection
public import PaperLib.Analysis.Complex.DiskSpace.HarmonicBergmanProjection

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Commuting Analytic and Co-Analytic Toeplitz Operators on $L_h^2(\mathbb{D})$: Foundations

Develops the harmonic polynomial subspace, densely defined Toeplitz operators on
`Complex.DiskHarmonicBergmanSpace 2`, basic projection properties (Section 2), and the WLOG
reduction, Taylor-coefficient matching, row system, and symmetrized quadratic form identity
(Section 3, Part 1) from Xianchi Tian, Jiawei Wang, and Xianfeng Zhao, *Commuting analytic and
co-analytic Toeplitz operators on the harmonic Bergman space* (`arXiv:2609.14635`).

## Main declarations

* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.memLp_star_of_memLp`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicPolySubmodule`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.mem_harmonicPolySubmodule_monomial`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.mem_harmonicPolySubmodule_conjMonomial`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.exists_bound_of_mem_harmonicPolySubmodule`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.memLp_mul_of_mem_harmonicPolySubmodule`:
  harmonic polynomial domain in `Complex.DiskHarmonicBergmanSpace 2` and $L^2$ multiplication.
* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzPoly`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzPoly_apply`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzPoly_monomial`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzPoly_conjMonomial`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.integrable_mul_of_memLp`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzL1`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzL1_apply_of_mem`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzL1_of_poly`:
  densely defined Toeplitz operators on harmonic polynomials and $L^1$-extension.
* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.ToeplitzCommutes`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzPoly_const`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzL1_const`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.toeplitzCommutes_of_const_left`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.toeplitzCommutes_of_const_right`:
  commutation relation $T_f T_{\bar{g}} = T_{\bar{g}} T_f$ and constant-symbol commutativity.
* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.lemma_projection`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.lemma_bergmanProj_continuous`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.lemma_harmonicProj_conjugation`:
  projection formula $Q(z^p \bar{z}^q)$, compact-open continuity of `Complex.bergmanProjL1`, and
  conjugation equivariance of $Q$.
* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.toeplitzCommutes_sub_const_iff`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.kernelQ`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.kernelV`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.toeplitzKernel`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.summable_kernelV_mul_taylorPair`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.taylorCoeff_toeplitz_monomial_lhs`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.taylorCoeff_toeplitz_monomial_rhs`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.coeff_toeplitz_monomial_eq`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.tsum_toeplitzKernel_mul_eq_zero`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.tsum_symm_quadratic_eq_zero`:
  WLOG reduction to $f(0) = g(0) = 0$, Taylor-coefficient comparison, kernel row system, and
  symmetrized quadratic form vanishing.

## Source correspondence

* `arXiv:2609.14635`
  `Commuting-analytic-and-coanalytic-Toeplitz-operators-on-the-harmonic-Bergman-space-v11.tex`
  (`arXiv:2609.14635`):
  - Section 1 (`\label{S1}`, lines 137–150): `harmonicPolySubmodule`, `harmonicToeplitzPoly`,
    `harmonicToeplitzL1`, `ToeplitzCommutes`.
  - Section 2 (`\label{S2}`, lines 183–261): `\label{lem:projection}` (`lemma_projection`),
    `\label{Lbdd}` (`lemma_bergmanProj_continuous`), `\label{Lconjugation}`
    (`lemma_harmonicProj_conjugation`).
  - Section 3 (`\label{S3}`, lines 277–482, `\label{thm:main}`): WLOG reduction
    (`toeplitzCommutes_sub_const_iff`), Taylor coefficients (`taylorCoeff_toeplitz_monomial_lhs`,
    `taylorCoeff_toeplitz_monomial_rhs`, `coeff_toeplitz_monomial_eq`), row system
    `\label{eq:rowsystem}` (`kernelQ`, `kernelV`, `toeplitzKernel`,
    `tsum_toeplitzKernel_mul_eq_zero`), and `\label{eq:fullquadraticzero2}`
    (`summable_kernelV_mul_taylorPair`, `tsum_symm_quadratic_eq_zero`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal InnerProductSpace Real

namespace Papers.arxiv_2609_14635.HarmonicBergmanToeplitz

/-! ### Section 1: Harmonic Polynomials and Toeplitz Operators on $b^2(\mathbb{D})$ -/

section ToeplitzDefinitions

/-- Complex conjugation preserves `MemLp` against `Complex.diskAreaMeasure`. -/
theorem memLp_star_of_memLp {φ : ℂ → ℂ} {p : ℝ≥0∞}
    (hφ : MemLp φ p Complex.diskAreaMeasure) :
    MemLp (fun w ↦ star (φ w)) p Complex.diskAreaMeasure :=
  hφ.of_le_mul (c := 1)
    (continuous_star.comp_aestronglyMeasurable hφ.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp)

/-- Harmonic polynomial subspace in `Complex.DiskHarmonicBergmanSpace 2`. -/
def harmonicPolySubmodule : Submodule ℂ (Complex.DiskHarmonicBergmanSpace 2) :=
  Submodule.span ℂ
    (Set.range (Complex.DiskHarmonicBergmanSpace.monomial 2) ∪
      Set.range (Complex.DiskHarmonicBergmanSpace.conjMonomial 2))

/-- Definitional expansion of
`Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicPolySubmodule`. -/
theorem harmonicPolySubmodule_def :
    harmonicPolySubmodule =
      Submodule.span ℂ
        (Set.range (Complex.DiskHarmonicBergmanSpace.monomial 2) ∪
          Set.range (Complex.DiskHarmonicBergmanSpace.conjMonomial 2)) :=
  rfl

/-- Every holomorphic monomial `DiskHarmonicBergmanSpace.monomial 2 n` lies in
`harmonicPolySubmodule`. -/
theorem mem_harmonicPolySubmodule_monomial (n : ℕ) :
    Complex.DiskHarmonicBergmanSpace.monomial 2 n ∈ harmonicPolySubmodule :=
  Submodule.subset_span (Or.inl ⟨n, rfl⟩)

/-- Every anti-holomorphic monomial `DiskHarmonicBergmanSpace.conjMonomial 2 n` lies in
`harmonicPolySubmodule`. -/
theorem mem_harmonicPolySubmodule_conjMonomial (n : ℕ) :
    Complex.DiskHarmonicBergmanSpace.conjMonomial 2 n ∈ harmonicPolySubmodule :=
  Submodule.subset_span (Or.inr ⟨n, rfl⟩)

/-- Every harmonic polynomial `p : harmonicPolySubmodule` is uniformly bounded on `ℂ`. -/
theorem exists_bound_of_mem_harmonicPolySubmodule (p : harmonicPolySubmodule) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖(p : Complex.DiskHarmonicBergmanSpace 2) w‖ ≤ C := by
  refine Submodule.span_induction (p := fun u _ ↦ ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖u w‖ ≤ C)
    ?_ ⟨0, le_rfl, fun _ ↦ by simp⟩ ?_ ?_ p.2
  · rintro u (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · refine ⟨1, zero_le_one, fun w ↦ ?_⟩
      by_cases hw : w ∈ ball (0 : ℂ) 1
      · rw [Complex.DiskHarmonicBergmanSpace.monomial_apply_of_mem 2 n hw, norm_pow]
        exact pow_le_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le
      · simp [Complex.DiskHarmonicBergmanSpace.monomial_apply_of_notMem 2 n hw]
    · refine ⟨1, zero_le_one, fun w ↦ ?_⟩
      by_cases hw : w ∈ ball (0 : ℂ) 1
      · rw [Complex.DiskHarmonicBergmanSpace.conjMonomial_apply_of_mem 2 n hw, norm_pow, norm_star]
        exact pow_le_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le
      · simp [Complex.DiskHarmonicBergmanSpace.conjMonomial_apply_of_notMem 2 n hw]
  · rintro u v _ _ ⟨Cu, hCu, hbu⟩ ⟨Cv, hCv, hbv⟩
    exact ⟨Cu + Cv, add_nonneg hCu hCv, fun w ↦
      (Complex.DiskHarmonicBergmanSpace.add_apply u v w ▸ norm_add_le _ _).trans
        (add_le_add (hbu w) (hbv w))⟩
  · rintro c u _ ⟨Cu, hCu, hbu⟩
    exact ⟨‖c‖ * Cu, mul_nonneg (norm_nonneg c) hCu, fun w ↦
      (Complex.DiskHarmonicBergmanSpace.smul_apply c u w ▸ norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hbu w) (norm_nonneg c))⟩

/-- Multiplying an $L^2(\mathbb{D}, \mathrm{d}A)$ symbol `φ` by a harmonic polynomial `p` yields an
$L^2(\mathbb{D}, \mathrm{d}A)$ function. -/
theorem memLp_mul_of_mem_harmonicPolySubmodule {φ : ℂ → ℂ}
    (hφ : MemLp φ (ENNReal.ofReal 2) Complex.diskAreaMeasure) (p : harmonicPolySubmodule) :
    MemLp (fun w ↦ φ w * (p : Complex.DiskHarmonicBergmanSpace 2) w) 2
      Complex.diskAreaMeasure := by
  obtain ⟨C, _, hC⟩ := exists_bound_of_mem_harmonicPolySubmodule p
  have hφ2 : MemLp φ 2 Complex.diskAreaMeasure := by simpa [ENNReal.ofReal_ofNat] using hφ
  refine hφ2.of_le_mul (c := C) (hφ2.aestronglyMeasurable.mul
    (Complex.DiskHarmonicBergmanSpace.memLp_two p.1).aestronglyMeasurable)
    (Eventually.of_forall fun w ↦ by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC w) (norm_nonneg _))

/-- Densely defined Toeplitz operator $T_\varphi : \mathrm{Poly}_h \to b^2(\mathbb{D})$
given by $T_\varphi p = Q(\varphi p)$ for $\varphi \in L^2(\mathbb{D}, \mathrm{d}A)$. -/
def harmonicToeplitzPoly (φ : ℂ → ℂ)
    (hφ : MemLp φ (ENNReal.ofReal 2) Complex.diskAreaMeasure) :
    harmonicPolySubmodule →ₗ[ℂ] Complex.DiskHarmonicBergmanSpace 2 where
  toFun p := Complex.harmonicBergmanProjSpace ((memLp_mul_of_mem_harmonicPolySubmodule hφ p).toLp
    (fun w ↦ φ w * (p : Complex.DiskHarmonicBergmanSpace 2) w))
  map_add' p q := by
    rw [← map_add]; congr 1; apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule hφ (p + q)),
      Lp.coeFn_add ((memLp_mul_of_mem_harmonicPolySubmodule hφ p).toLp _)
        ((memLp_mul_of_mem_harmonicPolySubmodule hφ q).toLp _),
      MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule hφ p),
      MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule hφ q)] with w hpq hadd hp hq
    rw [hpq, hadd, Pi.add_apply, hp, hq]
    change φ w * ((p : Complex.DiskHarmonicBergmanSpace 2) w +
      (q : Complex.DiskHarmonicBergmanSpace 2) w) = _; ring
  map_smul' c p := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule hφ (c • p)),
      Lp.coeFn_smul c ((memLp_mul_of_mem_harmonicPolySubmodule hφ p).toLp _),
      MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule hφ p)] with w hcp hsmul hp
    rw [hcp, hsmul, Pi.smul_apply, smul_eq_mul, hp]
    change φ w * (c * (p : Complex.DiskHarmonicBergmanSpace 2) w) = _; ring

/-- Definitional expansion of
`Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzPoly`. -/
theorem harmonicToeplitzPoly_def (φ : ℂ → ℂ)
    (hφ : MemLp φ (ENNReal.ofReal 2) Complex.diskAreaMeasure) (p : harmonicPolySubmodule) :
    harmonicToeplitzPoly φ hφ p = Complex.harmonicBergmanProjSpace
      ((memLp_mul_of_mem_harmonicPolySubmodule hφ p).toLp
        (fun w ↦ φ w * (p : Complex.DiskHarmonicBergmanSpace 2) w)) :=
  rfl

@[simp, grind =]
theorem harmonicToeplitzPoly_apply (φ : ℂ → ℂ)
    (hφ : MemLp φ (ENNReal.ofReal 2) Complex.diskAreaMeasure) (p : harmonicPolySubmodule) :
    harmonicToeplitzPoly φ hφ p = Complex.harmonicBergmanProjSpace
      ((memLp_mul_of_mem_harmonicPolySubmodule hφ p).toLp
        (fun w ↦ φ w * (p : Complex.DiskHarmonicBergmanSpace 2) w)) :=
  rfl

private lemma harmonicBergmanProjL1Fun_congr_ae {f₁ f₂ : ℂ → ℂ}
    (hae : f₁ =ᵐ[Complex.diskAreaMeasure] f₂) (z : ℂ) :
    Complex.harmonicBergmanProjL1Fun f₁ z = Complex.harmonicBergmanProjL1Fun f₂ z := by
  have hb : ∀ g₁ g₂ : ℂ → ℂ, g₁ =ᵐ[Complex.diskAreaMeasure] g₂ → ∀ x : ℂ,
      Complex.bergmanProjL1Fun g₁ x = Complex.bergmanProjL1Fun g₂ x := fun g₁ g₂ hg x ↦ by
    rw [Complex.bergmanProjL1Fun_def, Complex.bergmanProjL1Fun_def]
    exact integral_congr_ae (hg.mono fun w hw ↦ by dsimp only; rw [hw])
  rw [Complex.harmonicBergmanProjL1Fun_def, Complex.harmonicBergmanProjL1Fun_def,
    hb f₁ f₂ hae z, hb f₁ f₂ hae 0, hb _ _ (hae.mono fun _ hw ↦ congrArg star hw) z]

private lemma harmonicBergmanProjSpace_toLp_congr_ball {f₁ f₂ : ℂ → ℂ}
    (hf₁ : MemLp f₁ 2 Complex.diskAreaMeasure)
    (heq : ∀ w ∈ ball (0 : ℂ) 1, f₁ w = f₂ w) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.harmonicBergmanProjSpace (hf₁.toLp f₁) z = Complex.harmonicBergmanProjL1Fun f₂ z :=
  (Complex.harmonicBergmanProjSpace_eq_harmonicBergmanProjL1Fun _ hz).trans
    (harmonicBergmanProjL1Fun_congr_ae (by
      filter_upwards [hf₁.coeFn_toLp, Complex.ae_mem_ball_diskAreaMeasure] with w hw hwb
      rw [hw, heq w hwb]) z)

/-- Pointwise evaluation of `harmonicToeplitzPoly` on a holomorphic monomial `z ^ n`. -/
theorem harmonicToeplitzPoly_monomial (φ : ℂ → ℂ)
    (hφ : MemLp φ (ENNReal.ofReal 2) Complex.diskAreaMeasure) (n : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicToeplitzPoly φ hφ
        ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 n, mem_harmonicPolySubmodule_monomial n⟩ z =
      Complex.harmonicBergmanProjL1Fun (fun w ↦ φ w * w ^ n) z :=
  harmonicToeplitzPoly_apply φ hφ _ ▸ harmonicBergmanProjSpace_toLp_congr_ball _
    (fun w hw ↦ by simp [Complex.DiskHarmonicBergmanSpace.monomial_apply_of_mem 2 n hw]) hz

/-- Pointwise evaluation of `harmonicToeplitzPoly` on an anti-holomorphic monomial `star z ^ n`. -/
theorem harmonicToeplitzPoly_conjMonomial (φ : ℂ → ℂ)
    (hφ : MemLp φ (ENNReal.ofReal 2) Complex.diskAreaMeasure) (n : ℕ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicToeplitzPoly φ hφ
        ⟨Complex.DiskHarmonicBergmanSpace.conjMonomial 2 n,
          mem_harmonicPolySubmodule_conjMonomial n⟩ z =
      Complex.harmonicBergmanProjL1Fun (fun w ↦ φ w * star w ^ n) z :=
  harmonicToeplitzPoly_apply φ hφ _ ▸ harmonicBergmanProjSpace_toLp_congr_ball _
    (fun w hw ↦ by simp [Complex.DiskHarmonicBergmanSpace.conjMonomial_apply_of_mem 2 n hw]) hz

/-- Pointwise product of an $L^2(\mathbb{D}, \mathrm{d}A)$ symbol `φ` with
`u : Complex.DiskHarmonicBergmanSpace 2` is integrable against `Complex.diskAreaMeasure`. -/
theorem integrable_mul_of_memLp {φ : ℂ → ℂ}
    (hφ : MemLp φ (ENNReal.ofReal 2) Complex.diskAreaMeasure)
    (u : Complex.DiskHarmonicBergmanSpace 2) :
    Integrable (fun w ↦ φ w * u w) Complex.diskAreaMeasure := by
  have hφ2 : MemLp φ 2 Complex.diskAreaMeasure := by simpa [ENNReal.ofReal_ofNat] using hφ
  exact hφ2.integrable_mul (Complex.DiskHarmonicBergmanSpace.memLp_two u)

/-- $L^1$-extended harmonic Toeplitz evaluation $(T_\varphi u)(z) = Q(\varphi u)(z)$ on
`Metric.ball (0 : ℂ) 1` (extended by `0` outside). -/
def harmonicToeplitzL1 (φ : ℂ → ℂ) (u : Complex.DiskHarmonicBergmanSpace 2) (z : ℂ) : ℂ :=
  (ball (0 : ℂ) 1).indicator (Complex.harmonicBergmanProjL1Fun (fun w ↦ φ w * u w)) z

/-- Definitional expansion of
`Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.harmonicToeplitzL1`. -/
theorem harmonicToeplitzL1_def (φ : ℂ → ℂ) (u : Complex.DiskHarmonicBergmanSpace 2) (z : ℂ) :
    harmonicToeplitzL1 φ u z =
      (ball (0 : ℂ) 1).indicator (Complex.harmonicBergmanProjL1Fun (fun w ↦ φ w * u w)) z :=
  rfl

@[simp, grind =]
theorem harmonicToeplitzL1_apply_of_mem (φ : ℂ → ℂ) (u : Complex.DiskHarmonicBergmanSpace 2)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicToeplitzL1 φ u z = Complex.harmonicBergmanProjL1Fun (fun w ↦ φ w * u w) z :=
  indicator_of_mem hz _

/-- Outside `Metric.ball (0 : ℂ) 1`, `harmonicToeplitzL1 φ u` vanishes. -/
@[grind =]
theorem harmonicToeplitzL1_apply_of_notMem (φ : ℂ → ℂ) (u : Complex.DiskHarmonicBergmanSpace 2)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    harmonicToeplitzL1 φ u z = 0 :=
  indicator_of_notMem hz _

/-- Agreement of `harmonicToeplitzL1` with `harmonicToeplitzPoly` on harmonic polynomials. -/
theorem harmonicToeplitzL1_of_poly (φ : ℂ → ℂ)
    (hφ : MemLp φ (ENNReal.ofReal 2) Complex.diskAreaMeasure)
    (p : harmonicPolySubmodule) (z : ℂ) :
    harmonicToeplitzL1 φ (p : Complex.DiskHarmonicBergmanSpace 2) z =
      harmonicToeplitzPoly φ hφ p z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [harmonicToeplitzL1_apply_of_mem _ _ hz, harmonicToeplitzPoly_apply]
    exact (harmonicBergmanProjSpace_toLp_congr_ball _ (fun _ _ ↦ rfl) hz).symm
  · rw [harmonicToeplitzL1_apply_of_notMem _ _ hz,
      (harmonicToeplitzPoly φ hφ p).eq_zero_of_notMem hz]

/-- Commutativity of $T_f$ and $T_{\bar{g}}$ on `harmonicPolySubmodule`. -/
def ToeplitzCommutes (f g : Complex.DiskBergmanSpace 2) : Prop :=
  ∀ p : harmonicPolySubmodule, ∀ z ∈ ball (0 : ℂ) 1,
    harmonicToeplitzL1 (f : ℂ → ℂ)
      (harmonicToeplitzPoly (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp) p) z =
    harmonicToeplitzL1 (fun w ↦ star (g w))
      (harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp p) z

/-- Characterization of `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.ToeplitzCommutes`. -/
theorem toeplitzCommutes_iff (f g : Complex.DiskBergmanSpace 2) :
    ToeplitzCommutes f g ↔
      ∀ p : harmonicPolySubmodule, ∀ z ∈ ball (0 : ℂ) 1,
        harmonicToeplitzL1 (f : ℂ → ℂ)
          (harmonicToeplitzPoly (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp) p) z =
        harmonicToeplitzL1 (fun w ↦ star (g w))
          (harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp p) z :=
  Iff.rfl

private lemma harmonicBergmanProjL1Fun_coe_diskHarmonic (u : Complex.DiskHarmonicBergmanSpace 2)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.harmonicBergmanProjL1Fun (u : ℂ → ℂ) z = u z := by
  have h1 := Complex.harmonicBergmanProjSpace_toLpTwo u
  have h2 := Complex.harmonicBergmanProjSpace_eq_harmonicBergmanProjL1Fun
    (Complex.DiskHarmonicBergmanSpace.toLpTwo u) hz
  rw [h1] at h2; rw [h2]
  exact (harmonicBergmanProjL1Fun_congr_ae
    (Complex.DiskHarmonicBergmanSpace.toLpTwo_coeFn_ae u) z).symm

/-- Action of `harmonicToeplitzPoly` for a constant symbol `c`. -/
theorem harmonicToeplitzPoly_const (c : ℂ) (p : harmonicPolySubmodule) :
    harmonicToeplitzPoly (fun _ ↦ c) (memLp_const c) p =
      c • (p : Complex.DiskHarmonicBergmanSpace 2) := by
  have heq : (memLp_mul_of_mem_harmonicPolySubmodule (memLp_const c) p).toLp
      (fun w ↦ c * (p : Complex.DiskHarmonicBergmanSpace 2) w) =
      Complex.DiskHarmonicBergmanSpace.toLpTwo (c • (p : Complex.DiskHarmonicBergmanSpace 2)) := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule (memLp_const c) p),
      Complex.DiskHarmonicBergmanSpace.toLpTwo_coeFn_ae
        (c • (p : Complex.DiskHarmonicBergmanSpace 2))] with w h1 h2
    rw [h1, h2, Complex.DiskHarmonicBergmanSpace.smul_apply]
  rw [harmonicToeplitzPoly_apply, heq, Complex.harmonicBergmanProjSpace_toLpTwo]

/-- Action of `harmonicToeplitzL1` for a constant symbol `c`. -/
theorem harmonicToeplitzL1_const (c : ℂ) (u : Complex.DiskHarmonicBergmanSpace 2) (z : ℂ) :
    harmonicToeplitzL1 (fun _ ↦ c) u z = c * u z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [harmonicToeplitzL1_apply_of_mem _ _ hz, Complex.harmonicBergmanProjL1Fun_const_mul,
      harmonicBergmanProjL1Fun_coe_diskHarmonic u hz]
  · rw [harmonicToeplitzL1_apply_of_notMem _ _ hz, u.eq_zero_of_notMem hz, mul_zero]

private lemma harmonicToeplitzPoly_congr_ball {φ₁ φ₂ : ℂ → ℂ}
    (h₁ : MemLp φ₁ (ENNReal.ofReal 2) Complex.diskAreaMeasure)
    (h₂ : MemLp φ₂ (ENNReal.ofReal 2) Complex.diskAreaMeasure)
    (heq : ∀ w ∈ ball (0 : ℂ) 1, φ₁ w = φ₂ w) (p : harmonicPolySubmodule) :
    harmonicToeplitzPoly φ₁ h₁ p = harmonicToeplitzPoly φ₂ h₂ p := by
  rw [harmonicToeplitzPoly_apply, harmonicToeplitzPoly_apply]; congr 1; apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule h₁ p),
    MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule h₂ p),
    Complex.ae_mem_ball_diskAreaMeasure] with w hw1 hw2 hwb
  rw [hw1, hw2, heq w hwb]

private lemma harmonicToeplitzL1_congr_ball {φ₁ φ₂ : ℂ → ℂ}
    (heq : ∀ w ∈ ball (0 : ℂ) 1, φ₁ w = φ₂ w)
    (u : Complex.DiskHarmonicBergmanSpace 2) (z : ℂ) :
    harmonicToeplitzL1 φ₁ u z = harmonicToeplitzL1 φ₂ u z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [harmonicToeplitzL1_apply_of_mem _ _ hz, harmonicToeplitzL1_apply_of_mem _ _ hz]
    exact harmonicBergmanProjL1Fun_congr_ae
      (Complex.ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ by rw [heq w hw]) z
  · rw [harmonicToeplitzL1_apply_of_notMem _ _ hz, harmonicToeplitzL1_apply_of_notMem _ _ hz]

/-- If `f` is constant on `Metric.ball (0 : ℂ) 1`, then $T_f$ commutes with $T_{\bar{g}}$. -/
theorem toeplitzCommutes_of_const_left {f g : Complex.DiskBergmanSpace 2}
    (hf : ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) : ToeplitzCommutes f g := by
  obtain ⟨c, hc⟩ := hf; intro p z hz
  rw [harmonicToeplitzL1_congr_ball hc, harmonicToeplitzL1_const,
    harmonicToeplitzPoly_congr_ball f.memLp (memLp_const c) hc, harmonicToeplitzPoly_const,
    ← harmonicToeplitzL1_of_poly _ (memLp_star_of_memLp g.memLp) p z,
    harmonicToeplitzL1_apply_of_mem _ _ hz, harmonicToeplitzL1_apply_of_mem _ _ hz,
    show (fun w ↦ star (g w) * (c • (p : Complex.DiskHarmonicBergmanSpace 2)) w) =
      fun w ↦ c * (star (g w) * (p : Complex.DiskHarmonicBergmanSpace 2) w) from by
        ext w; rw [Complex.DiskHarmonicBergmanSpace.smul_apply]; ring,
    Complex.harmonicBergmanProjL1Fun_const_mul]

/-- If `g` is constant on `Metric.ball (0 : ℂ) 1`, then $T_f$ commutes with $T_{\bar{g}}$. -/
theorem toeplitzCommutes_of_const_right {f g : Complex.DiskBergmanSpace 2}
    (hg : ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, g z = c) : ToeplitzCommutes f g := by
  obtain ⟨c, hc⟩ := hg
  have hsc : ∀ w ∈ ball (0 : ℂ) 1, star (g w) = star c := fun w hw ↦ by rw [hc w hw]
  intro p z hz
  rw [harmonicToeplitzPoly_congr_ball (memLp_star_of_memLp g.memLp) (memLp_const (star c)) hsc,
    harmonicToeplitzPoly_const, harmonicToeplitzL1_congr_ball hsc, harmonicToeplitzL1_const,
    ← harmonicToeplitzL1_of_poly (f : ℂ → ℂ) f.memLp p z,
    harmonicToeplitzL1_apply_of_mem _ _ hz, harmonicToeplitzL1_apply_of_mem _ _ hz,
    show (fun w ↦ f w * (star c • (p : Complex.DiskHarmonicBergmanSpace 2)) w) =
      fun w ↦ star c * (f w * (p : Complex.DiskHarmonicBergmanSpace 2) w) from by
        ext w; rw [Complex.DiskHarmonicBergmanSpace.smul_apply]; ring,
    Complex.harmonicBergmanProjL1Fun_const_mul]

end ToeplitzDefinitions

/-! ### Section 2: Projections on $L^1(\mathbb{D})$ and $L^2(\mathbb{D})$ -/

section Section2Preliminaries

/-- Explicit harmonic Bergman projection formula for monomial products $z^p \bar{z}^q$. -/
theorem lemma_projection (p q : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.harmonicBergmanProjL1Fun (fun w ↦ w ^ p * star w ^ q) z =
      (if q ≤ p then (((p - q + 1 : ℝ) / (p + 1 : ℝ) : ℝ) : ℂ) * z ^ (p - q)
       else (((q - p + 1 : ℝ) / (q + 1 : ℝ) : ℝ) : ℂ) * star z ^ (q - p)) ∧
    Complex.harmonicBergmanProjSpace
        ((Complex.memLp_pow_mul_star_pow p q).toLp (fun w : ℂ ↦ w ^ p * star w ^ q)) =
      (if q ≤ p then
         (((p - q + 1 : ℝ) / (p + 1 : ℝ) : ℝ) : ℂ) •
           Complex.DiskHarmonicBergmanSpace.monomial 2 (p - q)
       else
         (((q - p + 1 : ℝ) / (q + 1 : ℝ) : ℝ) : ℂ) •
           Complex.DiskHarmonicBergmanSpace.conjMonomial 2 (q - p)) :=
  ⟨Complex.harmonicBergmanProjL1Fun_pow_mul_star_pow p q hz,
   Complex.harmonicBergmanProjSpace_pow_mul_star_pow p q⟩

/-- Compact-open continuity of `Complex.bergmanProjL1` with uniform compact estimate
`(1 - ρ)⁻¹ ^ 2 * ‖f - g‖`. -/
theorem lemma_bergmanProj_continuous :
    Continuous (Complex.bergmanProjL1 :
      Lp ℂ 1 Complex.diskAreaMeasure → C(↥(ball (0 : ℂ) 1), ℂ)) ∧
    ∀ (f g : Lp ℂ 1 Complex.diskAreaMeasure) {K : Set ℂ} {ρ : ℝ},
      K ⊆ closedBall (0 : ℂ) ρ → ρ < 1 → ∀ z : ↥(ball (0 : ℂ) 1), z.1 ∈ K →
        ‖Complex.bergmanProjL1 f z - Complex.bergmanProjL1 g z‖ ≤ (1 - ρ)⁻¹ ^ 2 * ‖f - g‖ := by
  refine ⟨Complex.continuous_bergmanProjL1, fun f g K ρ hK hρ z hz ↦ ?_⟩
  rw [Complex.bergmanProjL1_apply, Complex.bergmanProjL1_apply]
  have hle := Complex.norm_bergmanProjL1Fun_sub_le (L1.integrable_coeFn f)
    (L1.integrable_coeFn g) hK hρ hz
  have hnorm : ‖f - g‖ = ∫ w, ‖f w - g w‖ ∂Complex.diskAreaMeasure := by
    rw [L1.norm_sub_eq_lintegral]
    have hint : Integrable (fun w ↦ ‖f w - g w‖) Complex.diskAreaMeasure :=
      ((L1.integrable_coeFn f).sub (L1.integrable_coeFn g)).norm
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hint.aestronglyMeasurable]
    congr 1; exact lintegral_congr fun w ↦ (ofReal_norm _).symm
  rwa [← hnorm] at hle

/-- Conjugation equivariance $Q(\bar{u}) = \overline{Q(u)}$ for integrable functions on $\mathbb{D}$
and for $L^2(\mathbb{D}, \mathrm{d}A)$ classes. -/
theorem lemma_harmonicProj_conjugation :
    (∀ u : ℂ → ℂ, Integrable u Complex.diskAreaMeasure → ∀ z ∈ ball (0 : ℂ) 1,
      Complex.harmonicBergmanProjL1Fun (fun w ↦ star (u w)) z =
        star (Complex.harmonicBergmanProjL1Fun u z)) ∧
    (∀ u : Lp ℂ 2 Complex.diskAreaMeasure,
      Complex.harmonicBergmanProjSpace (star u) =
        Complex.DiskHarmonicBergmanSpace.conjMap 2 (Complex.harmonicBergmanProjSpace u)) := by
  refine ⟨fun u hu z _ ↦ ?_, Complex.harmonicBergmanProjSpace_star⟩
  rw [Complex.harmonicBergmanProjL1Fun_def, Complex.harmonicBergmanProjL1Fun_def,
    Complex.bergmanProjL1Fun_zero, Complex.bergmanProjL1Fun_zero]
  have h0 : ∫ w, star (u w) ∂Complex.diskAreaMeasure =
      star (∫ w, u w ∂Complex.diskAreaMeasure) :=
    Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hu
  rw [h0, star_sub, star_add]; simp only [star_star]; ring

end Section2Preliminaries

/-! ### Section 3 (Part 1): WLOG Reduction and Toeplitz Kernel System -/

section WLOGReduction

private lemma harmonicToeplitzPoly_add_ball {φ φ₁ φ₂ : ℂ → ℂ}
    (hφ : MemLp φ (ENNReal.ofReal 2) Complex.diskAreaMeasure)
    (h₁ : MemLp φ₁ (ENNReal.ofReal 2) Complex.diskAreaMeasure)
    (h₂ : MemLp φ₂ (ENNReal.ofReal 2) Complex.diskAreaMeasure)
    (heq : ∀ w ∈ ball (0 : ℂ) 1, φ w = φ₁ w + φ₂ w) (p : harmonicPolySubmodule) :
    harmonicToeplitzPoly φ hφ p =
      harmonicToeplitzPoly φ₁ h₁ p + harmonicToeplitzPoly φ₂ h₂ p := by
  rw [harmonicToeplitzPoly_apply, harmonicToeplitzPoly_apply, harmonicToeplitzPoly_apply,
    ← map_add]
  congr 1; apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule hφ p),
    Lp.coeFn_add
      ((memLp_mul_of_mem_harmonicPolySubmodule h₁ p).toLp
        (fun w ↦ φ₁ w * (p : Complex.DiskHarmonicBergmanSpace 2) w))
      ((memLp_mul_of_mem_harmonicPolySubmodule h₂ p).toLp
        (fun w ↦ φ₂ w * (p : Complex.DiskHarmonicBergmanSpace 2) w)),
    MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule h₁ p),
    MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule h₂ p),
    Complex.ae_mem_ball_diskAreaMeasure] with w hw hadd hw1 hw2 hwb
  rw [hw, hadd, Pi.add_apply, hw1, hw2, heq w hwb]; ring

private lemma harmonicToeplitzL1_add_left_ball {φ φ₁ φ₂ : ℂ → ℂ}
    (h₁ : MemLp φ₁ (ENNReal.ofReal 2) Complex.diskAreaMeasure)
    (h₂ : MemLp φ₂ (ENNReal.ofReal 2) Complex.diskAreaMeasure)
    (heq : ∀ w ∈ ball (0 : ℂ) 1, φ w = φ₁ w + φ₂ w)
    (u : Complex.DiskHarmonicBergmanSpace 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicToeplitzL1 φ u z = harmonicToeplitzL1 φ₁ u z + harmonicToeplitzL1 φ₂ u z := by
  have hae : (fun w ↦ φ w * u w) =ᵐ[Complex.diskAreaMeasure]
      (fun x ↦ φ₁ x * u x) + (fun x ↦ φ₂ x * u x) :=
    Complex.ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ by
      simp only [Pi.add_apply]; rw [heq w hw, add_mul]
  rw [harmonicToeplitzL1_apply_of_mem _ _ hz, harmonicToeplitzL1_apply_of_mem _ _ hz,
    harmonicToeplitzL1_apply_of_mem _ _ hz, harmonicBergmanProjL1Fun_congr_ae hae z,
    Complex.harmonicBergmanProjL1Fun_add (integrable_mul_of_memLp h₁ u)
      (integrable_mul_of_memLp h₂ u) hz]

private lemma harmonicToeplitzL1_add_right {φ : ℂ → ℂ}
    (hφ : MemLp φ (ENNReal.ofReal 2) Complex.diskAreaMeasure)
    (u₁ u₂ : Complex.DiskHarmonicBergmanSpace 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicToeplitzL1 φ (u₁ + u₂) z = harmonicToeplitzL1 φ u₁ z + harmonicToeplitzL1 φ u₂ z := by
  have heq : (fun w ↦ φ w * (u₁ + u₂) w) = (fun w ↦ φ w * u₁ w) + (fun w ↦ φ w * u₂ w) := by
    ext w; rw [Complex.DiskHarmonicBergmanSpace.add_apply, Pi.add_apply, mul_add]
  rw [harmonicToeplitzL1_apply_of_mem _ _ hz, harmonicToeplitzL1_apply_of_mem _ _ hz,
    harmonicToeplitzL1_apply_of_mem _ _ hz, heq,
    Complex.harmonicBergmanProjL1Fun_add (integrable_mul_of_memLp hφ u₁)
      (integrable_mul_of_memLp hφ u₂) hz]

private lemma harmonicToeplitzL1_smul_right (φ : ℂ → ℂ) (c : ℂ)
    (u : Complex.DiskHarmonicBergmanSpace 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicToeplitzL1 φ (c • u) z = c * harmonicToeplitzL1 φ u z := by
  have heq : (fun w ↦ φ w * (c • u) w) = fun w ↦ c * (φ w * u w) := by
    ext w; rw [Complex.DiskHarmonicBergmanSpace.smul_apply]; ring
  rw [harmonicToeplitzL1_apply_of_mem _ _ hz, harmonicToeplitzL1_apply_of_mem _ _ hz, heq,
    Complex.harmonicBergmanProjL1Fun_const_mul]

/-- WLOG reduction of `ToeplitzCommutes f g` to the normalized symbols
`f - f 0 • DiskBergmanSpace.monomial 2 0` and `g - g 0 • DiskBergmanSpace.monomial 2 0`
vanishing at `0`. -/
theorem toeplitzCommutes_sub_const_iff (f g : Complex.DiskBergmanSpace 2) :
    ToeplitzCommutes f g ↔
      ToeplitzCommutes
        (f - f 0 • Complex.DiskBergmanSpace.monomial 2 0)
        (g - g 0 • Complex.DiskBergmanSpace.monomial 2 0) := by
  let f₀ := f - f 0 • Complex.DiskBergmanSpace.monomial 2 0
  let g₀ := g - g 0 • Complex.DiskBergmanSpace.monomial 2 0
  let c : ℂ := f 0; let d : ℂ := star (g 0)
  have hf_eq : ∀ w ∈ ball (0 : ℂ) 1, f w = f₀ w + c := fun w hw ↦ by
    change f w = (f w - f 0 * Complex.DiskBergmanSpace.monomial 2 0 w) + f 0
    rw [Complex.DiskBergmanSpace.monomial_apply_of_mem 2 0 hw, pow_zero, mul_one]; ring
  have hg_eq : ∀ w ∈ ball (0 : ℂ) 1, star (g w) = star (g₀ w) + d := fun w hw ↦ by
    change star (g w) = star (g w - g 0 * Complex.DiskBergmanSpace.monomial 2 0 w) + star (g 0)
    rw [Complex.DiskBergmanSpace.monomial_apply_of_mem 2 0 hw, pow_zero, mul_one, star_sub]; ring
  have hid : ∀ p : harmonicPolySubmodule, ∀ z ∈ ball (0 : ℂ) 1,
      harmonicToeplitzL1 (f : ℂ → ℂ)
          (harmonicToeplitzPoly (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp) p) z -
        harmonicToeplitzL1 (fun w ↦ star (g w)) (harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp p) z =
      harmonicToeplitzL1 (f₀ : ℂ → ℂ)
          (harmonicToeplitzPoly (fun w ↦ star (g₀ w)) (memLp_star_of_memLp g₀.memLp) p) z -
        harmonicToeplitzL1 (fun w ↦ star (g₀ w))
          (harmonicToeplitzPoly (f₀ : ℂ → ℂ) f₀.memLp p) z := fun p z hz ↦ by
    rw [harmonicToeplitzPoly_add_ball f.memLp f₀.memLp (memLp_const c) hf_eq,
      harmonicToeplitzPoly_add_ball (memLp_star_of_memLp g.memLp)
        (memLp_star_of_memLp g₀.memLp) (memLp_const d) hg_eq,
      harmonicToeplitzPoly_const, harmonicToeplitzPoly_const,
      harmonicToeplitzL1_add_right f.memLp _ _ hz, harmonicToeplitzL1_smul_right _ d _ hz,
      harmonicToeplitzL1_add_left_ball f₀.memLp (memLp_const c) hf_eq _ hz,
      harmonicToeplitzL1_add_left_ball f₀.memLp (memLp_const c) hf_eq _ hz,
      harmonicToeplitzL1_add_right (memLp_star_of_memLp g.memLp) _ _ hz,
      harmonicToeplitzL1_smul_right _ c _ hz,
      harmonicToeplitzL1_add_left_ball (memLp_star_of_memLp g₀.memLp) (memLp_const d) hg_eq _ hz,
      harmonicToeplitzL1_add_left_ball (memLp_star_of_memLp g₀.memLp) (memLp_const d) hg_eq _ hz,
      harmonicToeplitzL1_const, harmonicToeplitzL1_const, harmonicToeplitzL1_const,
      harmonicToeplitzL1_const, harmonicToeplitzL1_of_poly (f₀ : ℂ → ℂ) f₀.memLp p z,
      harmonicToeplitzL1_of_poly (fun w ↦ star (g₀ w)) (memLp_star_of_memLp g₀.memLp) p z]
    ring
  simp only [toeplitzCommutes_iff]
  exact ⟨fun h p z hz ↦ by rw [← sub_eq_zero, ← hid p z hz, sub_eq_zero]; exact h p z hz,
    fun h p z hz ↦ by rw [← sub_eq_zero, hid p z hz, sub_eq_zero]; exact h p z hz⟩

end WLOGReduction

section KernelDefinitions

/-- Weight sequence $q_k = k(k+s)(k+1)(k+s+1)$ in the kernel factorization. -/
def kernelQ (s k : ℕ) : ℝ :=
  (k : ℝ) * ((k + s : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ)

/-- Definitional expansion of `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.kernelQ`. -/
theorem kernelQ_def (s k : ℕ) :
    kernelQ s k = (k : ℝ) * ((k + s : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ) :=
  rfl

/-- Inverse weight sequence $v_k = ((k+1)(k+s+1))^{-1}$ in the kernel factorization. -/
def kernelV (s k : ℕ) : ℝ :=
  (((k + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ))⁻¹

/-- Definitional expansion of `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.kernelV`. -/
theorem kernelV_def (s k : ℕ) :
    kernelV s k = (((k + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ))⁻¹ :=
  rfl

/-- Symmetric Toeplitz kernel $K_s(n, k)$ from the row system `\label{eq:rowsystem}`. -/
def toeplitzKernel (s n k : ℕ) : ℝ :=
  if k ≤ n then
    ((k : ℝ) * ((k + s : ℕ) : ℝ)) /
      (((n + 1 : ℕ) : ℝ) * ((n + s + 1 : ℕ) : ℝ) * ((n + k + s + 1 : ℕ) : ℝ))
  else
    ((n : ℝ) * ((n + s : ℕ) : ℝ)) /
      (((k + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ) * ((n + k + s + 1 : ℕ) : ℝ))

/-- Definitional expansion of `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.toeplitzKernel`. -/
theorem toeplitzKernel_def (s n k : ℕ) :
    toeplitzKernel s n k =
      if k ≤ n then
        ((k : ℝ) * ((k + s : ℕ) : ℝ)) /
          (((n + 1 : ℕ) : ℝ) * ((n + s + 1 : ℕ) : ℝ) * ((n + k + s + 1 : ℕ) : ℝ))
      else
        ((n : ℝ) * ((n + s : ℕ) : ℝ)) /
          (((k + 1 : ℕ) : ℝ) * ((k + s + 1 : ℕ) : ℝ) * ((n + k + s + 1 : ℕ) : ℝ)) :=
  rfl

/-- Positivity of `kernelQ s k` for `0 < k`. -/
theorem kernelQ_pos {s k : ℕ} (hk : 0 < k) : 0 < kernelQ s k := by
  rw [kernelQ_def]
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hks0 : (0 : ℝ) < ((k + s : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- Monotonicity of `kernelQ s` on `ℕ`. -/
theorem kernelQ_mono (s : ℕ) : Monotone (kernelQ s) := fun a b hab ↦ by
  rw [kernelQ_def, kernelQ_def]
  have h1 : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  have h2 : ((a + s : ℕ) : ℝ) ≤ ((b + s : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have h3 : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have h4 : ((a + s + 1 : ℕ) : ℝ) ≤ ((b + s + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  gcongr

/-- Positivity of `kernelV s k` for all `s, k : ℕ`. -/
theorem kernelV_pos (s k : ℕ) : 0 < kernelV s k := by rw [kernelV_def]; positivity

/-- Nonnegativity of `toeplitzKernel s n k`. -/
theorem toeplitzKernel_nonneg (s n k : ℕ) : 0 ≤ toeplitzKernel s n k := by
  rw [toeplitzKernel_def]; split_ifs <;> positivity

/-- Symmetry of `toeplitzKernel`: `toeplitzKernel s n k = toeplitzKernel s k n`. -/
theorem toeplitzKernel_symm (s n k : ℕ) : toeplitzKernel s n k = toeplitzKernel s k n := by
  rw [toeplitzKernel_def, toeplitzKernel_def]
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte, not_le.mpr hlt, add_comm n k]
  · simp only [le_refl, ↓reduceIte]
  · simp only [not_le.mpr hgt, ↓reduceIte, hgt.le, add_comm n k]

/-- Factorization $K_s(n, k) = \frac{q_{\min\{n,k\}} v_n v_k}{n + k + s + 1}$. -/
theorem toeplitzKernel_eq_kernelQ_mul_kernelV (s n k : ℕ) :
    toeplitzKernel s n k =
      kernelQ s (min n k) * kernelV s n * kernelV s k / ((n + k + s + 1 : ℕ) : ℝ) := by
  rw [toeplitzKernel_def, kernelQ_def, kernelV_def, kernelV_def]
  split_ifs with hkn
  · rw [min_eq_right hkn]; field_simp
  · rw [min_eq_left (le_of_not_ge hkn)]; field_simp

private lemma toeplitzKernel_div_kernelQ_le (s n k : ℕ) (hn : 0 < n) :
    toeplitzKernel s n k / kernelQ s n ≤ kernelV s n * kernelV s k := by
  rw [toeplitzKernel_eq_kernelQ_mul_kernelV]
  have hq_ratio : kernelQ s (min n k) / kernelQ s n ≤ 1 :=
    (div_le_one (kernelQ_pos hn)).mpr (kernelQ_mono s (min_le_left n k))
  have hden : (1 : ℝ) ≤ ((n + k + s + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ n + k + s + 1)
  have hv_nn : 0 ≤ kernelV s n * kernelV s k := mul_nonneg (kernelV_pos s n).le (kernelV_pos s k).le
  rw [show kernelQ s (min n k) * kernelV s n * kernelV s k / ((n + k + s + 1 : ℕ) : ℝ) /
      kernelQ s n = (kernelQ s (min n k) / kernelQ s n) * (kernelV s n * kernelV s k) /
        ((n + k + s + 1 : ℕ) : ℝ) by ring]
  exact (div_le_div₀ (mul_nonneg zero_le_one hv_nn)
    (mul_le_mul_of_nonneg_right hq_ratio hv_nn) zero_lt_one hden).trans_eq (by ring)

private lemma toeplitzKernel_mul_inv_add_inv (s n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    toeplitzKernel s n k * ((kernelQ s k)⁻¹ + (kernelQ s n)⁻¹) =
      (kernelV s k * kernelV s n / ((n + k + s + 1 : ℕ) : ℝ)) *
        (1 + kernelQ s (min n k) / kernelQ s (max n k)) := by
  rw [toeplitzKernel_eq_kernelQ_mul_kernelV]
  have hqn : kernelQ s n ≠ 0 := (kernelQ_pos hn).ne'
  have hqk : kernelQ s k ≠ 0 := (kernelQ_pos hk).ne'
  rcases le_total n k with hnk | hkn
  · rw [min_eq_left hnk, max_eq_right hnk]; field_simp [hqn, hqk]; rw [add_comm (kernelQ s n)]
  · rw [min_eq_right hkn, max_eq_left hkn]; field_simp [hqn, hqk]

private lemma kernel_diff_le (s n k : ℕ) (hk : k ≤ n) :
    ((n - k + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) -
      ((n + 1 + s + 1 : ℕ) : ℝ) / ((n + 1 + (k + 1) + s + 1 : ℕ) : ℝ) =
      -((n + 1 + s + 1 : ℕ) : ℝ) * toeplitzKernel s (n + 1) (k + 1) := by
  rw [toeplitzKernel_def]; split_ifs with hkle
  · rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]; push_cast
    field_simp; ring
  · exfalso; exact hkle (Nat.succ_le_succ hk)

private lemma kernel_diff_gt (s n m : ℕ) :
    ((n + 1 + s + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) /
        (((n + m + 3 : ℕ) : ℝ) * ((n + m + s + 3 : ℕ) : ℝ)) -
      ((n + 1 + s + 1 : ℕ) : ℝ) / ((n + 1 + (m + (n + 1) + 1) + s + 1 : ℕ) : ℝ) =
      -((n + 1 + s + 1 : ℕ) : ℝ) * toeplitzKernel s (n + 1) (m + (n + 1) + 1) := by
  rw [toeplitzKernel_def]; split_ifs with hle
  · exfalso; omega
  · push_cast
    rw [show (m : ℝ) + (n + 1) + 1 + 1 = n + m + 3 by ring,
      show (m : ℝ) + (n + 1) + 1 + s + 1 = n + m + s + 3 by ring]
    field_simp; ring

end KernelDefinitions

section SummabilityAndTaylorCoeffs

private lemma summable_inv_mul_taylorPair (f g : Complex.DiskBergmanSpace 2) (s : ℕ) :
    Summable fun k : ℕ ↦
      ‖Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f‖ *
        ‖Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g‖ /
          (((k + 1 + s : ℕ) : ℝ) + 1) := by
  have hf : Summable fun k : ℕ ↦ ‖Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f‖ ^ 2 /
      (((k + 1 + s : ℕ) : ℝ) + 1) := by
    have h := (summable_nat_add_iff (1 + s)).mpr
      (Complex.DiskBergmanSpace.summable_norm_sq_taylorCoeffCLM f)
    exact h.congr fun k ↦ by rw [add_assoc, add_comm 1 s, ← add_assoc, Nat.cast_add, Nat.cast_add,
      Nat.cast_one]
  have hg : Summable fun k : ℕ ↦ ‖Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g‖ ^ 2 /
      (((k + 1 : ℕ) : ℝ) + 1) :=
    (summable_nat_add_iff 1).mpr (Complex.DiskBergmanSpace.summable_norm_sq_taylorCoeffCLM g)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) ((hf.add hg).div_const 2)
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
  have hks1 : (0 : ℝ) < ((k + 1 + s : ℕ) : ℝ) + 1 := by positivity
  have hsqrt_le : Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) ≤
      Real.sqrt (((k + 1 + s : ℕ) : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k + 1 + 1 ≤ k + 1 + s + 1))
  have hsqrt_prod : Real.sqrt (((k + 1 + s : ℕ) : ℝ) + 1) *
      Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) ≤ ((k + 1 + s : ℕ) : ℝ) + 1 :=
    (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hks1.le)
  set u := ‖Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f‖ /
    Real.sqrt (((k + 1 + s : ℕ) : ℝ) + 1)
  set v := ‖Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g‖ /
    Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)
  have h1 : ‖Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f‖ *
      ‖Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g‖ / (((k + 1 + s : ℕ) : ℝ) + 1) ≤
      u * v := by
    rw [show u * v = _ from div_mul_div_comm _ _ _ _]
    exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos (Real.sqrt_pos.mpr hks1) (Real.sqrt_pos.mpr hk1)) hsqrt_prod
  have h2 : u * v ≤ (u ^ 2 + v ^ 2) / 2 := by nlinarith [sq_nonneg (u - v)]
  rw [div_pow, div_pow, Real.sq_sqrt hks1.le, Real.sq_sqrt hk1.le] at h2
  exact h1.trans h2

/-- Absolute summability of `{v_k c_k}_{k ≥ 1}` via Cauchy–Schwarz/AM-GM and the Parseval
identity on `Complex.DiskBergmanSpace 2`. -/
theorem summable_kernelV_mul_taylorPair (f g : Complex.DiskBergmanSpace 2) (s : ℕ) :
    Summable fun k : ℕ ↦
      ‖(kernelV s (k + 1) : ℂ) *
        (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f *
          star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g))‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_inv_mul_taylorPair f g s)
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (kernelV_pos s _).le,
    kernelV_def, mul_comm ((((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 + s + 1 : ℕ) : ℝ))⁻¹),
    ← div_eq_mul_inv]
  have hk2 : (1 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1 + 1)
  have hden : ((k + 1 + s : ℕ) : ℝ) + 1 ≤ ((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 + s + 1 : ℕ) : ℝ) := by
    rw [show ((k + 1 + s : ℕ) : ℝ) + 1 = ((k + 1 + s + 1 : ℕ) : ℝ) by push_cast; ring]
    exact le_mul_of_one_le_left (by positivity) hk2
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

private lemma summable_taylorPair_div_succ (f g : Complex.DiskBergmanSpace 2) (n s : ℕ) :
    Summable fun k : ℕ ↦
      ‖(((n + 1 + s + 1 : ℕ) : ℂ) / ((n + 1 + (k + 1) + s + 1 : ℕ) : ℂ)) *
        (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f *
          star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g))‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_inv_mul_taylorPair f g s).mul_left ((n + 1 + s + 1 : ℕ) : ℝ))
  rw [norm_mul, norm_mul, norm_star, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hle : ((k + 1 + s : ℕ) : ℝ) + 1 ≤ ((n + 1 + (k + 1) + s + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k + 1 + s + 1 ≤ n + 1 + (k + 1) + s + 1)
  exact ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (by positivity) hle) (by positivity))).trans_eq (by ring)

private lemma summable_A2_term (f g : Complex.DiskBergmanSpace 2) (n s : ℕ) :
    Summable fun m : ℕ ↦
      (((n + 1 + s + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) /
        (((n + m + 3 : ℕ) : ℂ) * ((n + m + s + 3 : ℕ) : ℂ))) *
        (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + m + 2 + s) f *
          star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + m + 2) g)) := by
  have hshift := (((summable_nat_add_iff (n + 1)).mpr
    (summable_inv_mul_taylorPair f g s)).mul_left ((n + 1 + s + 1 : ℕ) : ℝ)).congr fun m ↦ by
      rw [show m + (n + 1) + 1 + s = n + m + 2 + s by omega,
        show m + (n + 1) + 1 = n + m + 2 by omega]
  refine Summable.of_norm_bounded hshift fun m ↦ ?_
  have hnorm_coeff : ‖(((n + 1 + s + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) /
        (((n + m + 3 : ℕ) : ℂ) * ((n + m + s + 3 : ℕ) : ℂ)))‖ ≤
      ((n + 1 + s + 1 : ℕ) : ℝ) / (((n + m + 2 + s : ℕ) : ℝ) + 1) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_natCast, Complex.norm_natCast,
      show ((n + m + 2 + s : ℕ) : ℝ) + 1 = ((n + m + s + 3 : ℕ) : ℝ) by push_cast; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : ((m + 2 : ℕ) : ℝ) ≤ ((n + m + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + 2 ≤ n + m + 3)
    nlinarith [hnum, show (0 : ℝ) ≤ ((n + 1 + s + 1 : ℕ) : ℝ) * ((n + m + s + 3 : ℕ) : ℝ)
      by positivity]
  rw [norm_mul, norm_mul, norm_star]
  exact (mul_le_mul_of_nonneg_right hnorm_coeff (by positivity)).trans_eq (by ring)

private lemma eq_of_hasSum_pow_on_ball {c₁ c₂ : ℕ → ℂ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c₁ n * z ^ n) (F₁ z))
    (h₂ : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c₂ n * z ^ n) (F₂ z))
    (heq : ∀ z ∈ ball (0 : ℂ) 1, F₁ z = F₂ z) : ∀ n : ℕ, c₁ n = c₂ n := by
  have toFPS : ∀ {c : ℕ → ℂ} {F : ℂ → ℂ},
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (F z)) →
      HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ c) 0 := fun h ↦ by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
    rw [zero_add]; exact (h z hz).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((toFPS h₁).eq_formalMultilinearSeries_of_eventually (toFPS h₂)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) heq)))

private def mulPow (k : ℕ) (f : Complex.DiskBergmanSpace 2) : Complex.DiskBergmanSpace 2 :=
  Complex.DiskBergmanSpace.mkOfDifferentiableOn 2 (fun w ↦ w ^ k * f w)
    ((differentiableOn_pow k).mul f.differentiableOn)
    (by
      have h2 := Complex.DiskBergmanSpace.memLp_two f
      have hmem : MemLp (fun w : ℂ ↦ w ^ k * f w) 2 Complex.diskAreaMeasure :=
        h2.of_le_mul (c := 1) ((continuous_pow k).aestronglyMeasurable.mul h2.aestronglyMeasurable)
          (Complex.ae_norm_lt_one_diskAreaMeasure.mono fun w hw ↦ by
            rw [norm_mul, norm_pow, one_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw.le))
      simpa [ENNReal.ofReal_ofNat] using hmem)

private lemma mulPow_apply_eq (k : ℕ) (f : Complex.DiskBergmanSpace 2) (w : ℂ) :
    mulPow k f w = w ^ k * f w := by
  dsimp only [mulPow]
  by_cases hw : w ∈ ball (0 : ℂ) 1
  · exact Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hw
  · rw [Complex.DiskBergmanSpace.mkOfDifferentiableOn_apply_of_notMem 2 _ _ _ hw,
      f.apply_of_notMem hw, mul_zero]

private lemma eq_mulPow_one_backwardShift {f : Complex.DiskBergmanSpace 2} (hf0 : f 0 = 0) :
    f = mulPow 1 (Complex.DiskBergmanSpace.backwardShift 2 f) := by
  ext z hz; rw [mulPow_apply_eq, pow_one]
  have h := Complex.DiskBergmanSpace.mul_backwardShift_add_eval_zero f hz
  rw [hf0, add_zero] at h; exact h.symm

private lemma taylorCoeffCLM_mulPow (k m : ℕ) (f : Complex.DiskBergmanSpace 2) :
    Complex.DiskBergmanSpace.taylorCoeffCLM 2 m (mulPow k f) =
      if k ≤ m then Complex.DiskBergmanSpace.taylorCoeffCLM 2 (m - k) f else 0 := by
  refine eq_of_hasSum_pow_on_ball
    (c₁ := fun n ↦ Complex.DiskBergmanSpace.taylorCoeffCLM 2 n (mulPow k f))
    (c₂ := fun n ↦ if k ≤ n then Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n - k) f else 0)
    (fun _ hz ↦ (mulPow k f).hasSum_taylorCoeffCLM_mul_pow hz)
    (fun z hz ↦ ?_) (fun _ _ ↦ rfl) m
  rw [mulPow_apply_eq]
  have h2 : HasSum (fun j : ℕ ↦
      Complex.DiskBergmanSpace.taylorCoeffCLM 2 j f * z ^ (j + k)) (z ^ k * f z) :=
    ((f.hasSum_taylorCoeffCLM_mul_pow hz).mul_left (z ^ k)).congr_fun fun j ↦ by
      rw [pow_add]; ring
  refine (hasSum_nat_add_iff' k).mp ?_
  rw [Finset.sum_eq_zero fun i hi ↦ by simp [not_le.mpr (Finset.mem_range.mp hi)], sub_zero]
  exact h2.congr_fun fun j ↦ by simp [Nat.le_add_left k j]

private lemma taylorCoeffCLM_backwardShift (f : Complex.DiskBergmanSpace 2) (k : ℕ) :
    Complex.DiskBergmanSpace.taylorCoeffCLM 2 k (Complex.DiskBergmanSpace.backwardShift 2 f) =
      Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) f := by
  have hsub : f - f 0 • Complex.DiskBergmanSpace.monomial 2 0 =
      mulPow 1 (Complex.DiskBergmanSpace.backwardShift 2 f) := by
    ext z hz
    rw [Complex.DiskBergmanSpace.sub_apply, Complex.DiskBergmanSpace.smul_apply,
      Complex.DiskBergmanSpace.monomial_apply_of_mem 2 0 hz, pow_zero, mul_one, mulPow_apply_eq,
      pow_one, ← Complex.DiskBergmanSpace.mul_backwardShift_add_eval_zero f hz]; ring
  have h0 : Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1)
      (Complex.DiskBergmanSpace.monomial 2 0) = 0 := by
    have hi := Complex.DiskBergmanSpace.inner_monomial_eq_taylorCoeffCLM
      (Complex.DiskBergmanSpace.monomial 2 0) (k + 1)
    rw [Complex.DiskBergmanSpace.inner_monomial_monomial] at hi
    simp only [show k + 1 ≠ 0 by omega, ↓reduceIte] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left
      (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero (k + 1)))
  have h1 := congrArg (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1)) hsub
  rw [map_sub, map_smul, h0, smul_zero, sub_zero, taylorCoeffCLM_mulPow] at h1
  simpa using h1.symm

private lemma inner_monomial_mulPow (m k : ℕ) (f : Complex.DiskBergmanSpace 2) :
    ∫ w, f w * w ^ k * star w ^ m ∂Complex.diskAreaMeasure =
      if k ≤ m then
        ((m + 1 : ℂ))⁻¹ * Complex.DiskBergmanSpace.taylorCoeffCLM 2 (m - k) f
      else 0 := by
  have hint : ∫ w, f w * w ^ k * star w ^ m ∂Complex.diskAreaMeasure =
      ⟪Complex.DiskBergmanSpace.monomial 2 m, mulPow k f⟫_ℂ := by
    rw [Complex.DiskBergmanSpace.inner_eq_integral]
    exact integral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ by
      dsimp only; rw [Complex.DiskBergmanSpace.monomial_apply_of_mem 2 m hw, mulPow_apply_eq,
        star_pow]; ring)
  rw [hint, Complex.DiskBergmanSpace.inner_monomial_eq_taylorCoeffCLM, taylorCoeffCLM_mulPow]
  split_ifs <;> simp

private lemma harmonicToeplitzPoly_of_bergman (f : Complex.DiskBergmanSpace 2) (n : ℕ) :
    harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp
        ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 n, mem_harmonicPolySubmodule_monomial n⟩ =
      Complex.DiskHarmonicBergmanSpace.ofBergman 2 (mulPow n f) := by
  let p_n : harmonicPolySubmodule :=
    ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 n, mem_harmonicPolySubmodule_monomial n⟩
  have heq : (memLp_mul_of_mem_harmonicPolySubmodule f.memLp p_n).toLp
      (fun w ↦ f w * (p_n : Complex.DiskHarmonicBergmanSpace 2) w) =
      Complex.DiskHarmonicBergmanSpace.toLpTwo
        (Complex.DiskHarmonicBergmanSpace.ofBergman 2 (mulPow n f)) := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule f.memLp p_n),
      Complex.DiskHarmonicBergmanSpace.toLpTwo_coeFn_ae
        (Complex.DiskHarmonicBergmanSpace.ofBergman 2 (mulPow n f)),
      Complex.ae_mem_ball_diskAreaMeasure] with w h1 h2 hw
    rw [h1, h2, Complex.DiskHarmonicBergmanSpace.ofBergman_apply, mulPow_apply_eq]
    dsimp only [p_n]; rw [Complex.DiskHarmonicBergmanSpace.monomial_apply_of_mem 2 n hw]; ring
  rw [harmonicToeplitzPoly_apply, heq, Complex.harmonicBergmanProjSpace_toLpTwo]

private def intEquivNatSumNat : ℕ ⊕ ℕ ≃ ℤ where
  toFun x := match x with | Sum.inl k => (k : ℤ) | Sum.inr k => -((k + 1 : ℕ) : ℤ)
  invFun z := if 0 ≤ z then Sum.inl z.toNat else Sum.inr ((-z).toNat - 1)
  left_inv := by
    rintro (k | k)
    · simp
    · dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), neg_neg, Int.toNat_natCast,
        Nat.add_sub_cancel]
  right_inv z := by
    by_cases hz : 0 ≤ z
    · simp [hz, Int.toNat_of_nonneg hz]
    · simp only [hz, ↓reduceIte]; omega

private lemma inner_harmonicProj_eq_left {h : ℂ → ℂ} (hh : MemLp h 2 Complex.diskAreaMeasure)
    (v : Complex.DiskHarmonicBergmanSpace 2) :
    ⟪Complex.harmonicBergmanProjSpace (hh.toLp h), v⟫_ℂ =
      ∫ w, star (h w) * v w ∂Complex.diskAreaMeasure := by
  have h1 : ⟪Complex.harmonicBergmanProjSpace (hh.toLp h), v⟫_ℂ =
      ⟪Complex.harmonicBergmanProj (hh.toLp h), Complex.DiskHarmonicBergmanSpace.toLpTwo v⟫_ℂ :=
    Complex.harmonicBergmanProj_eq_toLpTwo_harmonicBergmanProjSpace (hh.toLp h) ▸ rfl
  have hv : Complex.DiskHarmonicBergmanSpace.toLpTwo v ∈ Complex.harmonicBergmanSubmodule :=
    ⟨v, rfl⟩
  rw [h1, Complex.inner_harmonicBergmanProj_left, Complex.harmonicBergmanProj_eq_self_of_mem hv,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp, Complex.DiskHarmonicBergmanSpace.toLpTwo_coeFn_ae v] with w hhw hvw
  rw [hhw, hvw, RCLike.inner_apply, mul_comm, Complex.star_def]

private lemma inner_left_harmonicProj_eq {h : ℂ → ℂ} (hh : MemLp h 2 Complex.diskAreaMeasure)
    (v : Complex.DiskHarmonicBergmanSpace 2) :
    ⟪v, Complex.harmonicBergmanProjSpace (hh.toLp h)⟫_ℂ =
      ∫ w, star (v w) * h w ∂Complex.diskAreaMeasure := by
  rw [← inner_conj_symm (𝕜 := ℂ), inner_harmonicProj_eq_left hh v]
  have hint : Integrable (fun w ↦ star (h w) * v w) Complex.diskAreaMeasure :=
    (hh.of_le_mul (c := 1) (continuous_star.comp_aestronglyMeasurable hh.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by simp)).integrable_mul
      (Complex.DiskHarmonicBergmanSpace.memLp_two v)
  change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ w, star (h w) * v w ∂Complex.diskAreaMeasure) = _
  rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def,
      star_mul', star_star, mul_comm])

private lemma memLp_star_mul_pow (f : Complex.DiskBergmanSpace 2) (m : ℕ) :
    MemLp (fun w ↦ star (f w) * w ^ m) 2 Complex.diskAreaMeasure := by
  have h2 := Complex.DiskBergmanSpace.memLp_two f
  have hstar : MemLp (fun w ↦ star (f w)) 2 Complex.diskAreaMeasure :=
    h2.of_le_mul (c := 1) (continuous_star.comp_aestronglyMeasurable h2.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by simp)
  exact hstar.of_le_mul (c := 1)
    (hstar.aestronglyMeasurable.mul (continuous_pow m).aestronglyMeasurable)
    (Complex.ae_norm_lt_one_diskAreaMeasure.mono fun w hw ↦ by
      rw [norm_mul, norm_pow, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw.le))

private def lhsProj (f : Complex.DiskBergmanSpace 2) (m : ℕ) :
    Complex.DiskHarmonicBergmanSpace 2 :=
  Complex.harmonicBergmanProjSpace ((memLp_star_mul_pow f m).toLp (fun w ↦ star (f w) * w ^ m))

private def toeplitzStarMonomial (g : Complex.DiskBergmanSpace 2) (n : ℕ) :
    Complex.DiskHarmonicBergmanSpace 2 :=
  harmonicToeplitzPoly (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp)
    ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
      mem_harmonicPolySubmodule_monomial (n + 1)⟩

private lemma inner_toeplitzStarMonomial_eq (g : Complex.DiskBergmanSpace 2) (n : ℕ)
    (v : Complex.DiskHarmonicBergmanSpace 2) (φ : ℂ → ℂ)
    (hφ : Integrable φ Complex.diskAreaMeasure)
    (hcongr : ∀ w ∈ ball (0 : ℂ) 1, star (v w) * (star (g w) * w ^ (n + 1)) = star (φ w)) :
    ⟪v, toeplitzStarMonomial g n⟫_ℂ = star (∫ w, φ w ∂Complex.diskAreaMeasure) := by
  let p_n : harmonicPolySubmodule :=
    ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
      mem_harmonicPolySubmodule_monomial (n + 1)⟩
  rw [toeplitzStarMonomial, harmonicToeplitzPoly_apply,
    inner_left_harmonicProj_eq
      (memLp_mul_of_mem_harmonicPolySubmodule (memLp_star_of_memLp g.memLp) p_n)]
  change _ = (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∫ w, φ w ∂Complex.diskAreaMeasure)
  rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hφ]
  exact integral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ by
    dsimp only [p_n]
    rw [Complex.DiskHarmonicBergmanSpace.monomial_apply_of_mem 2 (n + 1) hw,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ← Complex.star_def]
    exact hcongr w hw)

private lemma memLp_star_pow (k : ℕ) :
    MemLp (fun w : ℂ ↦ star w ^ k) 2 Complex.diskAreaMeasure :=
  MemLp.of_bound (continuous_star.pow k).aestronglyMeasurable 1
    (Complex.ae_norm_lt_one_diskAreaMeasure.mono fun w hw ↦ by
      rw [norm_pow, norm_star]; exact pow_le_one₀ (norm_nonneg w) hw.le)

private lemma inner_monomial_toeplitzStarMonomial (g : Complex.DiskBergmanSpace 2) (n k : ℕ) :
    ⟪Complex.DiskHarmonicBergmanSpace.monomial 2 k, toeplitzStarMonomial g n⟫_ℂ =
      if k ≤ n + 1 then
        ((n + 2 : ℂ))⁻¹ * star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + 1 - k) g)
      else 0 := by
  have hint_g : Integrable (fun w ↦ g w * w ^ k * star w ^ (n + 1)) Complex.diskAreaMeasure := by
    have h2 := Complex.DiskBergmanSpace.memLp_two g
    have h1 : MemLp (fun w ↦ g w * w ^ k) 2 Complex.diskAreaMeasure :=
      h2.of_le_mul (c := 1) (h2.aestronglyMeasurable.mul (continuous_pow k).aestronglyMeasurable)
        (Complex.ae_norm_lt_one_diskAreaMeasure.mono fun w hw ↦ by
          rw [norm_mul, norm_pow, one_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw.le))
    exact h1.integrable_mul (memLp_star_pow (n + 1))
  rw [inner_toeplitzStarMonomial_eq g n _ _ hint_g fun w hw ↦ by
    rw [Complex.DiskHarmonicBergmanSpace.monomial_apply_of_mem 2 k hw]
    simp only [star_mul', star_pow, star_star]; ring, inner_monomial_mulPow]
  split_ifs with h
  · rw [star_mul', star_inv₀, Complex.star_def,
      show (starRingEnd ℂ) ((n + 1 : ℕ) + 1 : ℂ) = ((n + 2 : ℕ) : ℂ) by
        rw [show ((n + 1 : ℕ) + 1 : ℂ) = ((n + 2 : ℕ) : ℂ) by push_cast; ring,
          Complex.conj_natCast]]
    push_cast; rfl
  · simp

private lemma inner_conjMonomial_toeplitzStarMonomial (g : Complex.DiskBergmanSpace 2) (n k : ℕ) :
    ⟪Complex.DiskHarmonicBergmanSpace.conjMonomial 2 (k + 1), toeplitzStarMonomial g n⟫_ℂ =
      ((n + k + 3 : ℂ))⁻¹ * star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + k + 2) g) := by
  have hint_g : Integrable (fun w ↦ g w * w ^ 0 * star w ^ (n + k + 2))
      Complex.diskAreaMeasure :=
    ((Complex.DiskBergmanSpace.memLp_two g).integrable_mul (memLp_star_pow (n + k + 2))).congr
      (Eventually.of_forall fun _ ↦ by simp)
  rw [inner_toeplitzStarMonomial_eq g n _ _ hint_g fun w hw ↦ by
    rw [Complex.DiskHarmonicBergmanSpace.conjMonomial_apply_of_mem 2 (k + 1) hw, pow_zero, mul_one]
    simp only [star_mul', star_pow, star_star]
    rw [show n + k + 2 = (k + 1) + (n + 1) by omega, pow_add]; ring,
    inner_monomial_mulPow (n + k + 2) 0 g]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, star_mul', star_inv₀]
  rw [show star ((n + k + 2 : ℕ) + 1 : ℂ) = ((n + k + 3 : ℕ) : ℂ) by
    rw [show ((n + k + 2 : ℕ) + 1 : ℂ) = ((n + k + 3 : ℕ) : ℂ) by push_cast; ring,
      Complex.star_def, Complex.conj_natCast]]
  push_cast; rfl

private lemma inner_lhsProj_monomial (f : Complex.DiskBergmanSpace 2) (m k : ℕ) :
    ⟪lhsProj f m, Complex.DiskHarmonicBergmanSpace.monomial 2 k⟫_ℂ =
      if k ≤ m then ((m + 1 : ℂ))⁻¹ * Complex.DiskBergmanSpace.taylorCoeffCLM 2 (m - k) f
      else 0 := by
  rw [lhsProj, inner_harmonicProj_eq_left (memLp_star_mul_pow f m)]
  have heq : ∫ w, star (star (f w) * w ^ m) *
      Complex.DiskHarmonicBergmanSpace.monomial 2 k w ∂Complex.diskAreaMeasure =
      ∫ w, f w * w ^ k * star w ^ m ∂Complex.diskAreaMeasure :=
    integral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ by
      dsimp only; rw [Complex.DiskHarmonicBergmanSpace.monomial_apply_of_mem 2 k hw,
        star_mul', star_star, star_pow]; ring)
  rw [heq, inner_monomial_mulPow]

private lemma inner_lhsProj_conjMonomial (f : Complex.DiskBergmanSpace 2) (m k : ℕ) :
    ⟪lhsProj f m, Complex.DiskHarmonicBergmanSpace.conjMonomial 2 (k + 1)⟫_ℂ =
      ((m + k + 2 : ℂ))⁻¹ * Complex.DiskBergmanSpace.taylorCoeffCLM 2 (m + k + 1) f := by
  rw [lhsProj, inner_harmonicProj_eq_left (memLp_star_mul_pow f m)]
  have heq : ∫ w, star (star (f w) * w ^ m) *
      Complex.DiskHarmonicBergmanSpace.conjMonomial 2 (k + 1) w ∂Complex.diskAreaMeasure =
      ∫ w, f w * w ^ 0 * star w ^ (m + k + 1) ∂Complex.diskAreaMeasure :=
    integral_congr_ae (Complex.ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ by
      dsimp only; rw [Complex.DiskHarmonicBergmanSpace.conjMonomial_apply_of_mem 2 (k + 1) hw,
        star_mul', star_star, star_pow, pow_zero, mul_one,
        show m + k + 1 = m + (k + 1) by omega, pow_add]; ring)
  rw [heq, inner_monomial_mulPow (m + k + 1) 0 f]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; push_cast; ring

private lemma lhs_pos_term (f g : Complex.DiskBergmanSpace 2) (hg0 : g 0 = 0) (n s k : ℕ) :
    ((n + 1 + s + 1 : ℕ) : ℂ) *
      (⟪lhsProj f (n + 1 + s),
          Complex.DiskHarmonicBergmanSpace.orthonormalBasis (k : ℤ)⟫_ℂ *
        ⟪Complex.DiskHarmonicBergmanSpace.orthonormalBasis (k : ℤ),
          toeplitzStarMonomial g n⟫_ℂ) =
      if k < n + 1 then
        (((k + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) *
          (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + 1 - k + s) f *
            star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + 1 - k) g))
      else 0 := by
  rw [Complex.DiskHarmonicBergmanSpace.orthonormalBasis_apply_nonneg (Int.natCast_nonneg k),
    Int.toNat_natCast, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
    inner_lhsProj_monomial, inner_monomial_toeplitzStarMonomial]
  by_cases hkn : k < n + 1
  · simp only [hkn, ↓reduceIte, show k ≤ n + 1 + s by omega, hkn.le]
    set r : ℂ := ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ)
    set a := Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + 1 - k + s) f
    set b := star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + 1 - k) g)
    have hsqrt : r * r = ((k + 1 : ℕ) : ℂ) := by
      dsimp only [r]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
    have hm_ne : ((n + 1 + s + 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (n + 1 + s)
    rw [show n + 1 + s - k = n + 1 - k + s by omega,
      show ((n + 1 + s : ℕ) : ℂ) + 1 = ((n + 1 + s + 1 : ℕ) : ℂ) by push_cast; ring,
      show ((n : ℂ) + 2) = ((n + 2 : ℕ) : ℂ) by push_cast; ring]
    calc
      ((n + 1 + s + 1 : ℕ) : ℂ) * (r * (((n + 1 + s + 1 : ℕ) : ℂ)⁻¹ * a) *
          (r * (((n + 2 : ℕ) : ℂ)⁻¹ * b)))
          = (((n + 1 + s + 1 : ℕ) : ℂ) * ((n + 1 + s + 1 : ℕ) : ℂ)⁻¹) * (r * r) *
            ((n + 2 : ℕ) : ℂ)⁻¹ * (a * b) := by ring
      _ = (((k + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) * (a * b) := by
          rw [mul_inv_cancel₀ hm_ne, hsqrt, one_mul, div_eq_mul_inv]
  · rcases (not_lt.mp hkn).eq_or_lt with rfl | hlt
    · have hg0' : Complex.DiskBergmanSpace.taylorCoeffCLM 2 0 g = 0 := by
        rw [Complex.DiskBergmanSpace.taylorCoeffCLM_apply]; simp [hg0]
      simp [hg0']
    · simp [hkn, not_le.mpr hlt]

private lemma lhs_neg_term (f g : Complex.DiskBergmanSpace 2) (n s j : ℕ) :
    ((n + 1 + s + 1 : ℕ) : ℂ) *
      (⟪lhsProj f (n + 1 + s),
          Complex.DiskHarmonicBergmanSpace.orthonormalBasis (-((j + 1 : ℕ) : ℤ))⟫_ℂ *
        ⟪Complex.DiskHarmonicBergmanSpace.orthonormalBasis (-((j + 1 : ℕ) : ℤ)),
          toeplitzStarMonomial g n⟫_ℂ) =
      (((n + 1 + s + 1 : ℕ) : ℂ) * ((j + 2 : ℕ) : ℂ) /
        (((n + j + 3 : ℕ) : ℂ) * ((n + j + s + 3 : ℕ) : ℂ))) *
        (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + j + 2 + s) f *
          star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + j + 2) g)) := by
  have hneg : (-((j + 1 : ℕ) : ℤ)) < 0 := by omega
  rw [Complex.DiskHarmonicBergmanSpace.orthonormalBasis_apply_neg hneg, neg_neg, Int.toNat_natCast,
    inner_smul_right, inner_smul_left, Complex.conj_ofReal,
    inner_lhsProj_conjMonomial, inner_conjMonomial_toeplitzStarMonomial]
  set r : ℂ := ((Real.sqrt (((j + 1 : ℕ) : ℝ) + 1) : ℝ) : ℂ)
  have hsqrt : r * r = ((j + 2 : ℕ) : ℂ) := by
    dsimp only [r]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  rw [show n + 1 + s + j + 1 = n + j + 2 + s by omega,
    show ((n + 1 + s : ℕ) : ℂ) + j + 2 = ((n + j + s + 3 : ℕ) : ℂ) by push_cast; ring,
    show ((n : ℂ) + j + 3) = ((n + j + 3 : ℕ) : ℂ) by push_cast; ring]
  set a := Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + j + 2 + s) f
  set b := star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + j + 2) g)
  calc
    ((n + 1 + s + 1 : ℕ) : ℂ) * (r * (((n + j + s + 3 : ℕ) : ℂ)⁻¹ * a) *
        (r * (((n + j + 3 : ℕ) : ℂ)⁻¹ * b)))
        = (((n + 1 + s + 1 : ℕ) : ℂ) * (r * r) /
          (((n + j + 3 : ℕ) : ℂ) * ((n + j + s + 3 : ℕ) : ℂ))) * (a * b) := by ring
    _ = _ := by rw [hsqrt]

/-- Taylor-coefficient computation (`A_{n+1+s} = A₁ + A₂`) for the left-hand side
`T_f T_{\bar{g}} z^{n+1}`. -/
theorem taylorCoeff_toeplitz_monomial_lhs {f g : Complex.DiskBergmanSpace 2}
    (hg0 : g 0 = 0) (n s : ℕ) :
    ((n + 1 + s + 1 : ℕ) : ℂ) *
        (∫ w, (f w *
          harmonicToeplitzPoly (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp)
            ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
              mem_harmonicPolySubmodule_monomial (n + 1)⟩ w) *
          star w ^ (n + 1 + s) ∂Complex.diskAreaMeasure) =
      (∑ k ∈ Finset.range (n + 1),
        (((n - k + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) *
          (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f *
            star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g))) +
      ∑' m : ℕ,
        (((n + 1 + s + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) /
          (((n + m + 3 : ℕ) : ℂ) * ((n + m + s + 3 : ℕ) : ℂ))) *
          (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + m + 2 + s) f *
            star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + m + 2) g)) := by
  have hint_eq : ∫ w, (f w * toeplitzStarMonomial g n w) * star w ^ (n + 1 + s)
      ∂Complex.diskAreaMeasure = ⟪lhsProj f (n + 1 + s), toeplitzStarMonomial g n⟫_ℂ := by
    rw [lhsProj, inner_harmonicProj_eq_left (memLp_star_mul_pow f (n + 1 + s))]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by
      dsimp only; rw [star_mul', star_star, star_pow]; ring)
  have hparseval_m :=
    (Complex.DiskHarmonicBergmanSpace.orthonormalBasis.hasSum_inner_mul_inner
      (lhsProj f (n + 1 + s)) (toeplitzStarMonomial g n)).mul_left ((n + 1 + s + 1 : ℕ) : ℂ)
  let posTerm : ℕ → ℂ := fun k ↦ ((n + 1 + s + 1 : ℕ) : ℂ) *
    (⟪lhsProj f (n + 1 + s), Complex.DiskHarmonicBergmanSpace.orthonormalBasis (k : ℤ)⟫_ℂ *
      ⟪Complex.DiskHarmonicBergmanSpace.orthonormalBasis (k : ℤ), toeplitzStarMonomial g n⟫_ℂ)
  have hfin : HasSum posTerm (∑ k ∈ Finset.range (n + 1), posTerm k) := by
    refine (hasSum_nat_add_iff' (n + 1)).mp ?_
    rw [sub_self]; refine hasSum_zero.congr_fun fun k ↦ ?_
    dsimp only [posTerm]; rw [lhs_pos_term f g hg0 n s (k + (n + 1))]
    simp [show ¬ k + (n + 1) < n + 1 by omega]
  have hsum_eq : ∑ k ∈ Finset.range (n + 1), posTerm k =
      ∑ k ∈ Finset.range (n + 1),
        (((n - k + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) *
          (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f *
            star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g)) := by
    have hcongr : ∑ k ∈ Finset.range (n + 1), posTerm k =
        ∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) *
          (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + 1 - k + s) f *
            star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + 1 - k) g)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        dsimp only [posTerm]
        rw [lhs_pos_term f g hg0 n s k,
          ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hk) h)]
    rw [hcongr, ← Finset.sum_range_reflect (fun k ↦
      (((k + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) *
        (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + 1 - k + s) f *
          star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + 1 - k) g))) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - 1 - k + 1 = n - k + 1 by omega,
      show n + 1 - (n + 1 - 1 - k) = k + 1 by omega]
  have h1_sum : HasSum posTerm _ := hsum_eq ▸ hfin
  have h2_sum := (summable_A2_term f g n s).hasSum.congr_fun fun j ↦ lhs_neg_term f g n s j
  change ((n + 1 + s + 1 : ℕ) : ℂ) * (∫ w, (f w * toeplitzStarMonomial g n w) *
    star w ^ (n + 1 + s) ∂Complex.diskAreaMeasure) = _
  rw [hint_eq]
  exact (intEquivNatSumNat.hasSum_iff.mpr hparseval_m).unique (HasSum.sum h1_sum h2_sum)

private lemma rhs_basis_term (f g : Complex.DiskBergmanSpace 2) (hg0 : g 0 = 0) (n s j : ℕ) :
    ((n + 1 + s + 1 : ℕ) : ℂ) *
      (⟪mulPow (n + 1 + s) g, Complex.DiskBergmanSpace.orthonormalBasis j⟫_ℂ *
        ⟪Complex.DiskBergmanSpace.orthonormalBasis j,
          mulPow (n + 2) (Complex.DiskBergmanSpace.backwardShift 2 f)⟫_ℂ) =
      if j < n + 1 + s + 1 then 0
      else
        (((n + 1 + s + 1 : ℕ) : ℂ) / ((j + 1 : ℕ) : ℂ)) *
          (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (j - (n + 1)) f *
            star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (j - (n + 1 + s)) g)) := by
  rw [Complex.DiskBergmanSpace.orthonormalBasis_apply, inner_smul_right, inner_smul_left,
    Complex.conj_ofReal, Complex.DiskBergmanSpace.inner_monomial_eq_taylorCoeffCLM,
    ← inner_conj_symm (𝕜 := ℂ), Complex.DiskBergmanSpace.inner_monomial_eq_taylorCoeffCLM,
    taylorCoeffCLM_mulPow, taylorCoeffCLM_mulPow]
  by_cases hjm : j < n + 1 + s + 1
  · simp only [hjm, ↓reduceIte]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjm) with hlt | rfl
    · simp [not_le.mpr hlt]
    · have hg0' : Complex.DiskBergmanSpace.taylorCoeffCLM 2 0 g = 0 := by
        rw [Complex.DiskBergmanSpace.taylorCoeffCLM_apply]; simp [hg0]
      simp [hg0']
  · simp only [hjm, ↓reduceIte, show n + 1 + s ≤ j by omega, show n + 2 ≤ j by omega]
    rw [taylorCoeffCLM_backwardShift, show j - (n + 2) + 1 = j - (n + 1) by omega]
    set r : ℂ := ((Real.sqrt ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ)
    set a := Complex.DiskBergmanSpace.taylorCoeffCLM 2 (j - (n + 1)) f
    set b := star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (j - (n + 1 + s)) g)
    have hsqrt : r * r = ((j + 1 : ℕ) : ℂ) := by
      dsimp only [r]; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [show ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) by push_cast; ring,
      show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
      map_mul, map_inv₀, Complex.conj_natCast, ← Complex.star_def,
      show ((n + 1 + s + 1 : ℕ) : ℂ) * (r * (((j + 1 : ℕ) : ℂ)⁻¹ * b) *
          (r * (((j + 1 : ℕ) : ℂ)⁻¹ * a))) =
        ((n + 1 + s + 1 : ℕ) : ℂ) * ((r * r) * ((j + 1 : ℕ) : ℂ)⁻¹) *
          ((j + 1 : ℕ) : ℂ)⁻¹ * (a * b) by ring,
      hsqrt, mul_inv_cancel₀ hne, mul_one, div_eq_mul_inv]

/-- Taylor-coefficient computation (`B_{n+1+s}`) for the right-hand side
`T_{\bar{g}} T_f z^{n+1}`. -/
theorem taylorCoeff_toeplitz_monomial_rhs {f g : Complex.DiskBergmanSpace 2}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (n s : ℕ) :
    ((n + 1 + s + 1 : ℕ) : ℂ) *
        (∫ w, (star (g w) *
          harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp
            ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
              mem_harmonicPolySubmodule_monomial (n + 1)⟩ w) *
          star w ^ (n + 1 + s) ∂Complex.diskAreaMeasure) =
      ∑' k : ℕ,
        (((n + 1 + s + 1 : ℕ) : ℂ) / ((n + 1 + (k + 1) + s + 1 : ℕ) : ℂ)) *
          (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f *
            star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g)) := by
  have hmuleq : mulPow (n + 1) f = mulPow (n + 2) (Complex.DiskBergmanSpace.backwardShift 2 f) := by
    conv_lhs => rw [eq_mulPow_one_backwardShift hf0]
    ext z hz; rw [mulPow_apply_eq, mulPow_apply_eq, mulPow_apply_eq]; ring
  have hint_eq : ∫ w, (star (g w) *
      Complex.DiskHarmonicBergmanSpace.ofBergman 2 (mulPow (n + 1) f) w) *
      star w ^ (n + 1 + s) ∂Complex.diskAreaMeasure =
      ⟪mulPow (n + 1 + s) g, mulPow (n + 2) (Complex.DiskBergmanSpace.backwardShift 2 f)⟫_ℂ := by
    rw [← hmuleq, Complex.DiskBergmanSpace.inner_eq_integral]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by
      dsimp only; rw [Complex.DiskHarmonicBergmanSpace.ofBergman_apply, mulPow_apply_eq,
        mulPow_apply_eq, star_mul', star_pow]; ring)
  rw [harmonicToeplitzPoly_of_bergman f (n + 1), hint_eq]
  have htail := (hasSum_nat_add_iff' (n + 1 + s + 1)).mpr
    ((Complex.DiskBergmanSpace.orthonormalBasis.hasSum_inner_mul_inner (mulPow (n + 1 + s) g)
      (mulPow (n + 2) (Complex.DiskBergmanSpace.backwardShift 2 f))).mul_left
      ((n + 1 + s + 1 : ℕ) : ℂ))
  rw [Finset.sum_eq_zero fun j hj ↦ by
      rw [rhs_basis_term f g hg0 n s j]; simp [Finset.mem_range.mp hj], sub_zero] at htail
  exact (htail.congr_fun fun k ↦ by
    rw [rhs_basis_term f g hg0 n s (k + (n + 1 + s + 1))]
    simp only [show ¬ k + (n + 1 + s + 1) < n + 1 + s + 1 by omega, ↓reduceIte,
      show k + (n + 1 + s + 1) + 1 = n + 1 + (k + 1) + s + 1 by omega,
      show k + (n + 1 + s + 1) - (n + 1) = k + 1 + s by omega,
      show k + (n + 1 + s + 1) - (n + 1 + s) = k + 1 by omega]).tsum_eq.symm

private lemma hasSum_bergmanProjL1Fun_sub_zero {h : ℂ → ℂ}
    (hh : Integrable h Complex.diskAreaMeasure) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      (if k = 0 then 0
       else ((k + 1 : ℕ) : ℂ) * ∫ w, h w * star w ^ k ∂Complex.diskAreaMeasure) * z ^ k)
      (Complex.bergmanProjL1Fun h z - Complex.bergmanProjL1Fun h 0) := by
  have hs := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_bergmanProjL1Fun hh hz)
  rw [show ∑ i ∈ Finset.range 1, (((i : ℂ) + 1) *
      ∫ w, h w * star w ^ i ∂Complex.diskAreaMeasure) * z ^ i = Complex.bergmanProjL1Fun h 0 by
    rw [Finset.sum_range_one, Complex.bergmanProjL1Fun_zero]; simp] at hs
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
  exact hs.congr_fun fun k ↦ by simp

/-- Equality of the `(n + 1 + s)`-th holomorphic Taylor coefficients `A_{n+1+s} = B_{n+1+s}`
when $T_f T_{\bar{g}} z^{n+1} = T_{\bar{g}} T_f z^{n+1}$. -/
theorem coeff_toeplitz_monomial_eq {f g : Complex.DiskBergmanSpace 2}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) {n : ℕ}
    (hcomm : ∀ z ∈ ball (0 : ℂ) 1,
      harmonicToeplitzL1 (f : ℂ → ℂ)
        (harmonicToeplitzPoly (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp)
          ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
            mem_harmonicPolySubmodule_monomial (n + 1)⟩) z =
      harmonicToeplitzL1 (fun w ↦ star (g w))
        (harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp
          ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
            mem_harmonicPolySubmodule_monomial (n + 1)⟩) z)
    (s : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (((n - k + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) *
        (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f *
          star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g))) +
      ∑' m : ℕ,
        (((n + 1 + s + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) /
          (((n + m + 3 : ℕ) : ℂ) * ((n + m + s + 3 : ℕ) : ℂ))) *
          (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + m + 2 + s) f *
            star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + m + 2) g)) =
    ∑' k : ℕ,
      (((n + 1 + s + 1 : ℕ) : ℂ) / ((n + 1 + (k + 1) + s + 1 : ℕ) : ℂ)) *
        (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f *
          star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g)) := by
  let p_n : harmonicPolySubmodule :=
    ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
      mem_harmonicPolySubmodule_monomial (n + 1)⟩
  let u₁ := harmonicToeplitzPoly (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp) p_n
  let u₂ := harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp p_n
  let h₁ : ℂ → ℂ := fun w ↦ f w * u₁ w; let h₂ : ℂ → ℂ := fun w ↦ star (g w) * u₂ w
  have hh₁ := integrable_mul_of_memLp f.memLp u₁
  have hh₂ := integrable_mul_of_memLp (memLp_star_of_memLp g.memLp) u₂
  let F : ℂ → ℂ := fun z ↦ (Complex.bergmanProjL1Fun h₁ z - Complex.bergmanProjL1Fun h₁ 0) -
    (Complex.bergmanProjL1Fun h₂ z - Complex.bergmanProjL1Fun h₂ 0)
  let G : ℂ → ℂ := fun z ↦ Complex.bergmanProjL1Fun (fun w ↦ star (h₁ w)) z -
    Complex.bergmanProjL1Fun (fun w ↦ star (h₂ w)) z
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    ((Complex.differentiableOn_bergmanProjL1Fun hh₁).sub (differentiableOn_const _)).sub
      ((Complex.differentiableOn_bergmanProjL1Fun hh₂).sub (differentiableOn_const _))
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_bergmanProjL1Fun
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp hh₁)).sub
      (Complex.differentiableOn_bergmanProjL1Fun
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp hh₂))
  have hF_zero := (Complex.eq_zero_of_holomorphic_add_conj_eq_zero hF_diff hG_diff (by simp [F])
    fun z hz ↦ by
      have hcz := hcomm z hz
      rw [harmonicToeplitzL1_apply_of_mem _ _ hz, harmonicToeplitzL1_apply_of_mem _ _ hz,
        Complex.harmonicBergmanProjL1Fun_def, Complex.harmonicBergmanProjL1Fun_def] at hcz
      dsimp only [F, G]; rw [star_sub]; linear_combination hcz).1
  have hcoeff_eq := eq_of_hasSum_pow_on_ball (fun _ hz ↦ hasSum_bergmanProjL1Fun_sub_zero hh₁ hz)
    (fun _ hz ↦ hasSum_bergmanProjL1Fun_sub_zero hh₂ hz)
    (fun z hz ↦ sub_eq_zero.mp (hF_zero z hz)) (n + 1 + s)
  simp only [show n + 1 + s ≠ 0 by omega, ↓reduceIte] at hcoeff_eq
  rw [← taylorCoeff_toeplitz_monomial_lhs hg0 n s, ← taylorCoeff_toeplitz_monomial_rhs hf0 hg0 n s]
  exact hcoeff_eq

private lemma summable_toeplitzKernel_mul_taylorPair (f g : Complex.DiskBergmanSpace 2)
    (n s : ℕ) :
    Summable fun k : ℕ ↦
      (toeplitzKernel s (n + 1) (k + 1) : ℂ) *
        (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f *
          star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g)) := by
  have hq_pos : 0 < kernelQ s (n + 1) := kernelQ_pos (Nat.succ_pos n)
  refine Summable.of_norm_bounded ((summable_kernelV_mul_taylorPair f g s).mul_left
    (kernelQ s (n + 1) * kernelV s (n + 1))) fun k ↦ ?_
  have hle : toeplitzKernel s (n + 1) (k + 1) ≤
      (kernelQ s (n + 1) * kernelV s (n + 1)) * kernelV s (k + 1) := by
    have hmul := mul_le_mul_of_nonneg_left
      (toeplitzKernel_div_kernelQ_le s (n + 1) (k + 1) (Nat.succ_pos n)) hq_pos.le
    rw [mul_div_cancel₀ _ hq_pos.ne'] at hmul; linarith
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (toeplitzKernel_nonneg _ _ _),
    Real.norm_of_nonneg (kernelV_pos _ _).le]
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)

/-- Kernel row system `\label{eq:rowsystem}`:
`∑' k, toeplitzKernel s (n + 1) (k + 1) * (a_{k+1+s} * star b_{k+1}) = 0`. -/
theorem tsum_toeplitzKernel_mul_eq_zero {f g : Complex.DiskBergmanSpace 2}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) {n : ℕ}
    (hcomm : ∀ z ∈ ball (0 : ℂ) 1,
      harmonicToeplitzL1 (f : ℂ → ℂ)
        (harmonicToeplitzPoly (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp)
          ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
            mem_harmonicPolySubmodule_monomial (n + 1)⟩) z =
      harmonicToeplitzL1 (fun w ↦ star (g w))
        (harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp
          ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
            mem_harmonicPolySubmodule_monomial (n + 1)⟩) z)
    (s : ℕ) :
    ∑' k : ℕ,
      (toeplitzKernel s (n + 1) (k + 1) : ℂ) *
        (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f *
          star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g)) = 0 := by
  let c : ℕ → ℂ := fun k ↦ Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1 + s) f *
    star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + 1) g)
  have hB_sum : Summable fun k : ℕ ↦
      (((n + 1 + s + 1 : ℕ) : ℂ) / ((n + 1 + (k + 1) + s + 1 : ℕ) : ℂ)) * c k :=
    (summable_taylorPair_div_succ f g n s).of_norm
  have hA2_sum : Summable fun m : ℕ ↦ (((n + 1 + s + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) /
      (((n + m + 3 : ℕ) : ℂ) * ((n + m + s + 3 : ℕ) : ℂ))) * c (m + (n + 1)) := by
    simpa [c, show ∀ m : ℕ, m + (n + 1) + 1 = n + m + 2 by intro m; omega] using
      summable_A2_term f g n s
  have hzero : -((n + 1 + s + 1 : ℕ) : ℂ) *
      ∑' k : ℕ, (toeplitzKernel s (n + 1) (k + 1) : ℂ) * c k = 0 := by
    rw [((summable_toeplitzKernel_mul_taylorPair f g n s).sum_add_tsum_nat_add (n + 1)).symm,
      mul_add, Finset.mul_sum, ← tsum_mul_left]
    have hs1 : ∑ k ∈ Finset.range (n + 1),
        -((n + 1 + s + 1 : ℕ) : ℂ) * ((toeplitzKernel s (n + 1) (k + 1) : ℂ) * c k) =
        ∑ k ∈ Finset.range (n + 1), (((n - k + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) * c k -
        ∑ k ∈ Finset.range (n + 1),
          (((n + 1 + s + 1 : ℕ) : ℂ) / ((n + 1 + (k + 1) + s + 1 : ℕ) : ℂ)) * c k := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      simpa [sub_mul, mul_assoc] using (congrArg (fun r : ℝ ↦ (r : ℂ) * c k)
        (kernel_diff_le s n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).symm
    have hs2 : ∑' m : ℕ, -((n + 1 + s + 1 : ℕ) : ℂ) *
          ((toeplitzKernel s (n + 1) (m + (n + 1) + 1) : ℂ) * c (m + (n + 1))) =
        (∑' m : ℕ, (((n + 1 + s + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) /
            (((n + m + 3 : ℕ) : ℂ) * ((n + m + s + 3 : ℕ) : ℂ))) * c (m + (n + 1))) -
        ∑' m : ℕ, (((n + 1 + s + 1 : ℕ) : ℂ) /
            ((n + 1 + (m + (n + 1) + 1) + s + 1 : ℕ) : ℂ)) * c (m + (n + 1)) := by
      rw [← hA2_sum.tsum_sub ((summable_nat_add_iff (n + 1)).mpr hB_sum)]
      exact tsum_congr fun m ↦ by simpa [sub_mul, mul_assoc] using
        (congrArg (fun r : ℝ ↦ (r : ℂ) * c (m + (n + 1))) (kernel_diff_gt s n m)).symm
    have hA2_eq : (∑' m : ℕ, (((n + 1 + s + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) /
            (((n + m + 3 : ℕ) : ℂ) * ((n + m + s + 3 : ℕ) : ℂ))) * c (m + (n + 1))) =
        ∑' m : ℕ, (((n + 1 + s + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) /
            (((n + m + 3 : ℕ) : ℂ) * ((n + m + s + 3 : ℕ) : ℂ))) *
            (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + m + 2 + s) f *
              star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 (n + m + 2) g)) :=
      tsum_congr fun m ↦ by simp [c, show m + (n + 1) + 1 = n + m + 2 by omega]
    rw [hs1, hs2, hA2_eq]
    have hAB := coeff_toeplitz_monomial_eq hf0 hg0 hcomm s
    rw [← hB_sum.sum_add_tsum_nat_add (n + 1)] at hAB
    linear_combination hAB
  exact (mul_eq_zero.mp hzero).resolve_left
    (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero (n + 1 + s)))

/-- Symmetrized quadratic form vanishing (`\label{eq:fullquadraticzero2}`) via absolute Fubini
and kernel symmetry. -/
theorem tsum_symm_quadratic_eq_zero {f g : Complex.DiskBergmanSpace 2}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hcomm : ∀ n : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      harmonicToeplitzL1 (f : ℂ → ℂ)
        (harmonicToeplitzPoly (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp)
          ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
            mem_harmonicPolySubmodule_monomial (n + 1)⟩) z =
      harmonicToeplitzL1 (fun w ↦ star (g w))
        (harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp
          ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
            mem_harmonicPolySubmodule_monomial (n + 1)⟩) z)
    (s : ℕ) :
    let c : ℕ → ℂ := fun k ↦
      Complex.DiskBergmanSpace.taylorCoeffCLM 2 (k + s) f *
        star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 k g)
    ∑' p : ℕ × ℕ,
      ((kernelV s (p.2 + 1) * kernelV s (p.1 + 1) /
          (((p.1 + 1 + (p.2 + 1) + s + 1 : ℕ) : ℝ)) *
        (1 + kernelQ s (min (p.1 + 1) (p.2 + 1)) /
          kernelQ s (max (p.1 + 1) (p.2 + 1))) : ℝ) : ℂ) *
        (c (p.2 + 1) * star (c (p.1 + 1))) = 0 := by
  intro c
  let F : ℕ × ℕ → ℂ := fun p ↦ ((toeplitzKernel s (p.1 + 1) (p.2 + 1) /
    kernelQ s (p.1 + 1) : ℝ) : ℂ) * (c (p.2 + 1) * star (c (p.1 + 1)))
  have hF_sum : Summable F := by
    have hv := summable_kernelV_mul_taylorPair f g s
    refine Summable.of_norm_bounded (hv.mul_of_nonneg hv (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)) fun p ↦ ?_
    have hdiv := toeplitzKernel_div_kernelQ_le s (p.1 + 1) (p.2 + 1) (Nat.succ_pos p.1)
    have hnn : 0 ≤ toeplitzKernel s (p.1 + 1) (p.2 + 1) / kernelQ s (p.1 + 1) :=
      div_nonneg (toeplitzKernel_nonneg _ _ _) (kernelQ_pos (Nat.succ_pos p.1)).le
    dsimp only [F]; rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq (by
      dsimp only [c]; simp only [norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (kernelV_pos _ _).le]; ring)
  have htsum_F : ∑' p : ℕ × ℕ, F p = 0 := by
    rw [hF_sum.tsum_prod]
    have hrow : ∀ n : ℕ, ∑' k : ℕ, F (n, k) = 0 := fun n ↦ by
      rw [show (fun k : ℕ ↦ F (n, k)) = fun k : ℕ ↦ (star (c (n + 1)) /
          (kernelQ s (n + 1) : ℂ)) * ((toeplitzKernel s (n + 1) (k + 1) : ℂ) * c (k + 1)) from by
          ext k; dsimp only [F]; push_cast; ring,
        tsum_mul_left, tsum_toeplitzKernel_mul_eq_zero hf0 hg0 (hcomm n) s, mul_zero]
    simp [hrow]
  let G : ℕ × ℕ → ℂ := fun p ↦ ((toeplitzKernel s (p.1 + 1) (p.2 + 1) /
    kernelQ s (p.2 + 1) : ℝ) : ℂ) * (c (p.2 + 1) * star (c (p.1 + 1)))
  have hG_eq : G = fun p : ℕ × ℕ ↦ star (F (p.2, p.1)) := by
    ext p; dsimp only [G, F]; rw [toeplitzKernel_symm s (p.1 + 1) (p.2 + 1)]
    simp only [star_mul', star_star]; rw [Complex.star_def, Complex.conj_ofReal]; ring
  have hG_sum : Summable G := hG_eq ▸ ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hF_sum).star
  have htsum_G : ∑' p : ℕ × ℕ, G p = 0 := by
    have hswap : ∑' p : ℕ × ℕ, F (p.2, p.1) = ∑' p : ℕ × ℕ, F p :=
      (Equiv.prodComm ℕ ℕ).tsum_eq F
    rw [hG_eq, ← tsum_star, hswap, htsum_F, star_zero]
  have h_id : (fun p : ℕ × ℕ ↦ F p + G p) = fun p : ℕ × ℕ ↦
      ((kernelV s (p.2 + 1) * kernelV s (p.1 + 1) /
          (((p.1 + 1 + (p.2 + 1) + s + 1 : ℕ) : ℝ)) *
        (1 + kernelQ s (min (p.1 + 1) (p.2 + 1)) /
          kernelQ s (max (p.1 + 1) (p.2 + 1))) : ℝ) : ℂ) *
        (c (p.2 + 1) * star (c (p.1 + 1))) := by
    ext p; dsimp only [F, G]
    have hmul := toeplitzKernel_mul_inv_add_inv s (p.1 + 1) (p.2 + 1)
      (Nat.succ_pos p.1) (Nat.succ_pos p.2)
    rw [← add_mul, ← Complex.ofReal_add, show toeplitzKernel s (p.1 + 1) (p.2 + 1) /
        kernelQ s (p.1 + 1) + toeplitzKernel s (p.1 + 1) (p.2 + 1) / kernelQ s (p.2 + 1) =
        kernelV s (p.2 + 1) * kernelV s (p.1 + 1) / ((p.1 + 1 + (p.2 + 1) + s + 1 : ℕ) : ℝ) *
          (1 + kernelQ s (min (p.1 + 1) (p.2 + 1)) / kernelQ s (max (p.1 + 1) (p.2 + 1))) by
      rw [← hmul]; ring]
  rw [← h_id, hF_sum.tsum_add hG_sum, htsum_F, htsum_G, add_zero]

end SummabilityAndTaylorCoeffs

end Papers.arxiv_2609_14635.HarmonicBergmanToeplitz

end
