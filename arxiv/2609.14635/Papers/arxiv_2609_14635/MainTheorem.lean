/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2609_14635.QuadraticForm
public import Papers.arxiv_2609_14635.Toeplitz

/-!
# Commuting Analytic and Co-Analytic Toeplitz Operators on $L_h^2(\mathbb{D})$: Main Theorem

Completes the proof of the characterization of commuting analytic and co-analytic Toeplitz operators
on the harmonic Bergman space `Complex.DiskHarmonicBergmanSpace 2` from Xianchi Tian, Jiawei Wang,
and Xianfeng Zhao, *Commuting analytic and co-analytic Toeplitz operators on the harmonic Bergman
space* (`arXiv:2609.14635`), resolving the open question posed by Choe and Lee (1999).

## Main declarations

* `HarmonicBergmanToeplitz.taylorCoeff_mul_conj_eq_zero_of_commute_monomial`:
  vanishing of `taylorCoeffCLM 2 p f * star (taylorCoeffCLM 2 q g)` for `1 ≤ q ≤ p` when $T_f$
  and $T_{\bar{g}}$ commute on holomorphic monomials `z ^ (n + 1)` and `f 0 = g 0 = 0`.
* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.commute_monomial_swap_of_commute_conjMonomial`:
  conjugation equivariance passing from commutation of $(f, g)$ on anti-holomorphic monomials
  $\bar{z}^{n+1}$ to commutation of $(g, f)$ on holomorphic monomials $z^{n+1}$.
* `HarmonicBergmanToeplitz.taylorCoeff_mul_conj_eq_zero_of_toeplitzCommutes`:
  full vanishing `taylorCoeffCLM 2 p f * star (taylorCoeffCLM 2 q g) = 0` for all `1 ≤ p, q` under
  `f 0 = g 0 = 0` and `ToeplitzCommutes f g`.
* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.eq_zero_or_eq_zero_of_toeplitzCommutes`:
  Case 1 / Case 2 deduction `f = 0 ∨ g = 0` for normalized commuting symbols (`f 0 = g 0 = 0`).
* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.theorem_main`:
  main characterization `ToeplitzCommutes f g ↔ (f constant on 𝔻) ∨ (g constant on 𝔻)` for
  arbitrary `f, g : Complex.DiskBergmanSpace 2`.
* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.theorem_main_iff_smul_one`:
  equivalent characterization `ToeplitzCommutes f g ↔ (∃ c, f = c • 1) ∨ (∃ c, g = c • 1)`.
* `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.witness_commutes_unbounded_with_const`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.exists_gt_norm_powerSubOne_half`,
  `Papers.arxiv_2609_14635.HarmonicBergmanToeplitz.witness_not_commutes_monomial_one`:
  non-vacuity and sharpness witnesses on genuine `Complex.DiskBergmanSpace 2` symbols, including an
  unbounded $A^2(\mathbb{D})$ symbol commuting with a constant and non-commuting coordinate
  symbols $T_z$ and $T_{\bar{z}}$.

## Source correspondence

* `arXiv:2609.14635`
  `Commuting-analytic-and-coanalytic-Toeplitz-operators-on-the-harmonic-Bergman-space-v11.tex`
  (`arXiv:2609.14635`):
  - Section 1 (`\label{S1}`, lines 147–172): `\label{Q}` and `\label{thm:main}`
    (`theorem_main`, `theorem_main_iff_smul_one`).
  - Section 3 (`\label{S3}`, lines 535–615): completion of `\label{thm:main}` via quadratic-form
    vanishing (`taylorCoeff_mul_conj_eq_zero_of_commute_monomial`), conjugation step
    (`commute_monomial_swap_of_commute_conjMonomial`), coefficient vanishing
    (`taylorCoeff_mul_conj_eq_zero_of_toeplitzCommutes`), and Case 1 / Case 2 conclusion
    (`eq_zero_or_eq_zero_of_toeplitzCommutes`, `theorem_main`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal

namespace Papers.arxiv_2609_14635.HarmonicBergmanToeplitz

section MainTheoremProof

/-- For normalized symbols `f, g : Complex.DiskBergmanSpace 2` (`f 0 = g 0 = 0`) whose Toeplitz
operators $T_f$ and $T_{\bar{g}}$ commute on all holomorphic monomials `z ^ (n + 1)`, every
upper-triangular Taylor product `a_p * star b_q` (`1 ≤ q ≤ p`) vanishes. -/
theorem taylorCoeff_mul_conj_eq_zero_of_commute_monomial
    {f g : Complex.DiskBergmanSpace 2} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hcomm : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) 1,
      harmonicToeplitzL1 (f : ℂ → ℂ)
        (harmonicToeplitzPoly (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp)
          ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
            mem_harmonicPolySubmodule_monomial (n + 1)⟩) z =
      harmonicToeplitzL1 (fun w ↦ star (g w))
        (harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp
          ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
            mem_harmonicPolySubmodule_monomial (n + 1)⟩) z)
    {p q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    Complex.DiskBergmanSpace.taylorCoeffCLM 2 p f *
      star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 q g) = 0 := by
  let s : ℕ := p - q
  let k : ℕ := q - 1
  let c : ℕ → ℂ := fun j ↦
    Complex.DiskBergmanSpace.taylorCoeffCLM 2 (j + s) f *
      star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 j g)
  have hV : ∀ j : ℕ, kernelV s j = quadWeightV s j := fun j ↦ by
    rw [kernelV_def, quadWeightV_def]
  have hQ : ∀ j : ℕ, kernelQ s j = quadWeightQ s j := fun j ↦ by
    rw [kernelQ_def, quadWeightQ_def]
  have hsumm_k : Summable fun j : ℕ ↦ ‖(kernelV s (j + 1) : ℂ) * c (j + 1)‖ :=
    summable_kernelV_mul_taylorPair f g s
  have hsumm_q : Summable fun j : ℕ ↦ ‖(quadWeightV s (j + 1) : ℂ) * c (j + 1)‖ := by
    simpa only [hV] using hsumm_k
  have hzero_k := tsum_symm_quadratic_eq_zero hf0 hg0 hcomm s
  dsimp only at hzero_k
  have hzero_q :
      ∑' r : ℕ × ℕ,
        ((quadWeightV s (r.2 + 1) * quadWeightV s (r.1 + 1) /
            (((r.1 + 1 + (r.2 + 1) + s + 1 : ℕ) : ℝ)) *
            (1 + quadWeightQ s (min (r.1 + 1) (r.2 + 1)) /
              quadWeightQ s (max (r.1 + 1) (r.2 + 1))) : ℝ) : ℂ) *
          (c (r.2 + 1) * star (c (r.1 + 1))) = 0 := by
    simpa only [hV, hQ] using hzero_k
  have hck : c (k + 1) = 0 := eq_zero_of_symm_quadratic_tsum_eq_zero s c hsumm_q hzero_q k
  have hk_eq : k + 1 = q := Nat.sub_add_cancel hq
  have hks_eq : k + 1 + s = p := by dsimp only [k, s]; omega
  dsimp only [c] at hck
  rw [hks_eq, hk_eq] at hck
  exact hck

private lemma harmonicToeplitzPoly_congr {φ₁ φ₂ : ℂ → ℂ}
    (h₁ : MemLp φ₁ (ENNReal.ofReal 2) Complex.diskAreaMeasure)
    (h₂ : MemLp φ₂ (ENNReal.ofReal 2) Complex.diskAreaMeasure)
    (heq : ∀ w : ℂ, φ₁ w = φ₂ w) (p : harmonicPolySubmodule) :
    harmonicToeplitzPoly φ₁ h₁ p = harmonicToeplitzPoly φ₂ h₂ p := by
  have hfun : φ₁ = φ₂ := funext heq
  subst hfun
  rfl

private lemma harmonicToeplitzPoly_star_monomial (φ : ℂ → ℂ)
    (hφ : MemLp φ (ENNReal.ofReal 2) Complex.diskAreaMeasure) (n : ℕ) :
    harmonicToeplitzPoly (fun w ↦ star (φ w)) (memLp_star_of_memLp hφ)
        ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 n, mem_harmonicPolySubmodule_monomial n⟩ =
      Complex.DiskHarmonicBergmanSpace.conjMap 2
        (harmonicToeplitzPoly φ hφ
          ⟨Complex.DiskHarmonicBergmanSpace.conjMonomial 2 n,
            mem_harmonicPolySubmodule_conjMonomial n⟩) := by
  let pm : harmonicPolySubmodule :=
    ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 n, mem_harmonicPolySubmodule_monomial n⟩
  let pc : harmonicPolySubmodule :=
    ⟨Complex.DiskHarmonicBergmanSpace.conjMonomial 2 n, mem_harmonicPolySubmodule_conjMonomial n⟩
  have hlp :
      (memLp_mul_of_mem_harmonicPolySubmodule (memLp_star_of_memLp hφ) pm).toLp
          (fun w ↦ star (φ w) * (pm : Complex.DiskHarmonicBergmanSpace 2) w) =
        star ((memLp_mul_of_mem_harmonicPolySubmodule hφ pc).toLp
          (fun w ↦ φ w * (pc : Complex.DiskHarmonicBergmanSpace 2) w)) := by
    apply Lp.ext
    filter_upwards
      [MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule (memLp_star_of_memLp hφ) pm),
       Lp.coeFn_star ((memLp_mul_of_mem_harmonicPolySubmodule hφ pc).toLp
         (fun w ↦ φ w * (pc : Complex.DiskHarmonicBergmanSpace 2) w)),
       MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule hφ pc),
       Complex.ae_mem_ball_diskAreaMeasure] with w h1 hstar h2 hw
    rw [h1, hstar, Pi.star_apply, h2]
    change star (φ w) * Complex.DiskHarmonicBergmanSpace.monomial 2 n w =
      star (φ w * Complex.DiskHarmonicBergmanSpace.conjMonomial 2 n w)
    rw [Complex.DiskHarmonicBergmanSpace.monomial_apply_of_mem 2 n hw,
      Complex.DiskHarmonicBergmanSpace.conjMonomial_apply_of_mem 2 n hw,
      star_mul', star_pow, star_star, mul_comm]
  rw [harmonicToeplitzPoly_apply, harmonicToeplitzPoly_apply, hlp,
    Complex.harmonicBergmanProjSpace_star]

/-- Conjugation equivariance step: if $T_f$ and $T_{\bar{g}}$ commute on all anti-holomorphic
monomials `conjMonomial 2 (n + 1)`, then $T_g$ and $T_{\bar{f}}$ commute on all holomorphic
monomials `monomial 2 (n + 1)`. -/
theorem commute_monomial_swap_of_commute_conjMonomial
    {f g : Complex.DiskBergmanSpace 2}
    (hcomm : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) 1,
      harmonicToeplitzL1 (f : ℂ → ℂ)
        (harmonicToeplitzPoly (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp)
          ⟨Complex.DiskHarmonicBergmanSpace.conjMonomial 2 (n + 1),
            mem_harmonicPolySubmodule_conjMonomial (n + 1)⟩) z =
      harmonicToeplitzL1 (fun w ↦ star (g w))
        (harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp
          ⟨Complex.DiskHarmonicBergmanSpace.conjMonomial 2 (n + 1),
            mem_harmonicPolySubmodule_conjMonomial (n + 1)⟩) z) :
    ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) 1,
      harmonicToeplitzL1 (g : ℂ → ℂ)
        (harmonicToeplitzPoly (fun w ↦ star (f w)) (memLp_star_of_memLp f.memLp)
          ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
            mem_harmonicPolySubmodule_monomial (n + 1)⟩) z =
      harmonicToeplitzL1 (fun w ↦ star (f w))
        (harmonicToeplitzPoly (g : ℂ → ℂ) g.memLp
          ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
            mem_harmonicPolySubmodule_monomial (n + 1)⟩) z := by
  intro n z hz
  let pm : harmonicPolySubmodule :=
    ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
      mem_harmonicPolySubmodule_monomial (n + 1)⟩
  let pc : harmonicPolySubmodule :=
    ⟨Complex.DiskHarmonicBergmanSpace.conjMonomial 2 (n + 1),
      mem_harmonicPolySubmodule_conjMonomial (n + 1)⟩
  let u₁ := harmonicToeplitzPoly (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp) pc
  let u₂ := harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp pc
  have hu₂_eq :
      harmonicToeplitzPoly (fun w ↦ star (f w)) (memLp_star_of_memLp f.memLp) pm =
        Complex.DiskHarmonicBergmanSpace.conjMap 2 u₂ :=
    harmonicToeplitzPoly_star_monomial (f : ℂ → ℂ) f.memLp (n + 1)
  have hu₁_eq :
      harmonicToeplitzPoly (g : ℂ → ℂ) g.memLp pm =
        Complex.DiskHarmonicBergmanSpace.conjMap 2 u₁ := by
    rw [harmonicToeplitzPoly_congr g.memLp
      (memLp_star_of_memLp (memLp_star_of_memLp g.memLp))
      (fun w ↦ (star_star (g w)).symm) pm]
    exact harmonicToeplitzPoly_star_monomial (fun w ↦ star (g w)) (memLp_star_of_memLp g.memLp)
      (n + 1)
  have hfun₁ :
      (fun w ↦ g w * Complex.DiskHarmonicBergmanSpace.conjMap 2 u₂ w) =
        fun w ↦ star (star (g w) * u₂ w) := by
    ext w
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · rw [Complex.DiskHarmonicBergmanSpace.conjMap_apply_of_mem u₂ hw, star_mul', star_star,
        mul_comm]
    · rw [Complex.DiskHarmonicBergmanSpace.conjMap_apply_of_notMem u₂ hw,
        u₂.eq_zero_of_notMem hw, mul_zero, mul_zero, star_zero]
  have hfun₂ :
      (fun w ↦ star (f w) * Complex.DiskHarmonicBergmanSpace.conjMap 2 u₁ w) =
        fun w ↦ star (f w * u₁ w) := by
    ext w
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · rw [Complex.DiskHarmonicBergmanSpace.conjMap_apply_of_mem u₁ hw, star_mul', mul_comm]
    · rw [Complex.DiskHarmonicBergmanSpace.conjMap_apply_of_notMem u₁ hw,
        u₁.eq_zero_of_notMem hw, mul_zero, mul_zero, star_zero]
  change harmonicToeplitzL1 (g : ℂ → ℂ)
      (harmonicToeplitzPoly (fun w ↦ star (f w)) (memLp_star_of_memLp f.memLp) pm) z =
    harmonicToeplitzL1 (fun w ↦ star (f w)) (harmonicToeplitzPoly (g : ℂ → ℂ) g.memLp pm) z
  rw [hu₂_eq, hu₁_eq, harmonicToeplitzL1_apply_of_mem _ _ hz,
    harmonicToeplitzL1_apply_of_mem _ _ hz, hfun₁, hfun₂,
    Complex.harmonicBergmanProjL1Fun_star, Complex.harmonicBergmanProjL1Fun_star]
  have hcz := (hcomm n z hz).symm
  change harmonicToeplitzL1 (fun w ↦ star (g w)) u₂ z = harmonicToeplitzL1 (f : ℂ → ℂ) u₁ z at hcz
  rw [harmonicToeplitzL1_apply_of_mem _ _ hz, harmonicToeplitzL1_apply_of_mem _ _ hz] at hcz
  exact congrArg star hcz

/-- For normalized commuting symbols `f, g : Complex.DiskBergmanSpace 2` (`f 0 = g 0 = 0`),
every pair of positive-index Taylor coefficients satisfies `a_p * star b_q = 0` (`1 ≤ p`, `1 ≤ q`).
-/
theorem taylorCoeff_mul_conj_eq_zero_of_toeplitzCommutes
    {f g : Complex.DiskBergmanSpace 2} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hcomm : ToeplitzCommutes f g) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Complex.DiskBergmanSpace.taylorCoeffCLM 2 p f *
      star (Complex.DiskBergmanSpace.taylorCoeffCLM 2 q g) = 0 := by
  have hcomm_fn := (toeplitzCommutes_iff f g).mp hcomm
  rcases le_total q p with hqp | hpq
  · refine taylorCoeff_mul_conj_eq_zero_of_commute_monomial hf0 hg0 (fun n z hz ↦ ?_) hq hqp
    exact hcomm_fn ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 (n + 1),
      mem_harmonicPolySubmodule_monomial (n + 1)⟩ z hz
  · have hswap := commute_monomial_swap_of_commute_conjMonomial (f := f) (g := g) fun n z hz ↦
      hcomm_fn ⟨Complex.DiskHarmonicBergmanSpace.conjMonomial 2 (n + 1),
        mem_harmonicPolySubmodule_conjMonomial (n + 1)⟩ z hz
    have hprod := taylorCoeff_mul_conj_eq_zero_of_commute_monomial hg0 hf0 hswap hp hpq
    have hstar := congrArg star hprod
    simpa only [star_mul', star_star, star_zero, mul_comm] using hstar

private lemma taylorCoeffCLM_zero_eq_zero {h : Complex.DiskBergmanSpace 2} (hh0 : h 0 = 0) :
    Complex.DiskBergmanSpace.taylorCoeffCLM 2 0 h = 0 := by
  rw [Complex.DiskBergmanSpace.taylorCoeffCLM_apply]
  simp [hh0]

/-- If normalized symbols `f, g : Complex.DiskBergmanSpace 2` (`f 0 = g 0 = 0`) satisfy
`ToeplitzCommutes f g`, then `f = 0 ∨ g = 0`. -/
theorem eq_zero_or_eq_zero_of_toeplitzCommutes
    {f g : Complex.DiskBergmanSpace 2} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hcomm : ToeplitzCommutes f g) : f = 0 ∨ g = 0 := by
  by_cases hf : ∃ p : ℕ, 1 ≤ p ∧ Complex.DiskBergmanSpace.taylorCoeffCLM 2 p f ≠ 0
  · obtain ⟨p, hp, hfp⟩ := hf
    right
    refine Complex.DiskBergmanSpace.ext_of_taylorCoeffCLM_eq fun q ↦ ?_
    rw [map_zero]
    rcases q with _ | m
    · exact taylorCoeffCLM_zero_eq_zero hg0
    · have hprod := taylorCoeff_mul_conj_eq_zero_of_toeplitzCommutes hf0 hg0 hcomm hp
        (Nat.succ_pos m)
      exact star_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hfp)
  · push Not at hf
    left
    refine Complex.DiskBergmanSpace.ext_of_taylorCoeffCLM_eq fun p ↦ ?_
    rw [map_zero]
    rcases p with _ | m
    · exact taylorCoeffCLM_zero_eq_zero hf0
    · exact hf (m + 1) (Nat.succ_pos m)

/-- **Main Theorem** (resolving the Choe–Lee commutativity problem): for `f, g` in the Bergman space
`Complex.DiskBergmanSpace 2`, the analytic Toeplitz operator $T_f$ and co-analytic Toeplitz
operator $T_{\bar{g}}$ commute on harmonic polynomials in `Complex.DiskHarmonicBergmanSpace 2` if
and only if at least one of `f` or `g` is constant on `Metric.ball (0 : ℂ) 1`. -/
theorem theorem_main (f g : Complex.DiskBergmanSpace 2) :
    ToeplitzCommutes f g ↔
      (∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = c) ∨
        (∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, g z = c) := by
  constructor
  · intro hcomm
    have hsub := (toeplitzCommutes_sub_const_iff f g).mp hcomm
    let f₀ := f - f 0 • Complex.DiskBergmanSpace.monomial 2 0
    let g₀ := g - g 0 • Complex.DiskBergmanSpace.monomial 2 0
    have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hf₀0 : f₀ 0 = 0 := by
      change f 0 - f 0 * Complex.DiskBergmanSpace.monomial 2 0 0 = 0
      rw [Complex.DiskBergmanSpace.monomial_apply_of_mem 2 0 hz0, pow_zero, mul_one, sub_self]
    have hg₀0 : g₀ 0 = 0 := by
      change g 0 - g 0 * Complex.DiskBergmanSpace.monomial 2 0 0 = 0
      rw [Complex.DiskBergmanSpace.monomial_apply_of_mem 2 0 hz0, pow_zero, mul_one, sub_self]
    rcases eq_zero_or_eq_zero_of_toeplitzCommutes hf₀0 hg₀0 hsub with hf_eq | hg_eq
    · left
      refine ⟨f 0, fun z hz ↦ ?_⟩
      have hz_eq := congrArg (fun u : Complex.DiskBergmanSpace 2 ↦ u z) hf_eq
      change f z - f 0 * Complex.DiskBergmanSpace.monomial 2 0 z = 0 at hz_eq
      rw [Complex.DiskBergmanSpace.monomial_apply_of_mem 2 0 hz, pow_zero, mul_one,
        sub_eq_zero] at hz_eq
      exact hz_eq
    · right
      refine ⟨g 0, fun z hz ↦ ?_⟩
      have hz_eq := congrArg (fun u : Complex.DiskBergmanSpace 2 ↦ u z) hg_eq
      change g z - g 0 * Complex.DiskBergmanSpace.monomial 2 0 z = 0 at hz_eq
      rw [Complex.DiskBergmanSpace.monomial_apply_of_mem 2 0 hz, pow_zero, mul_one,
        sub_eq_zero] at hz_eq
      exact hz_eq
  · rintro (hf | hg)
    · exact toeplitzCommutes_of_const_left hf
    · exact toeplitzCommutes_of_const_right hg

private lemma const_on_ball_iff_eq_smul_monomial_zero (h : Complex.DiskBergmanSpace 2) :
    (∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, h z = c) ↔
      ∃ c : ℂ, h = c • Complex.DiskBergmanSpace.monomial 2 0 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, Complex.DiskBergmanSpace.ext fun z hz ↦ ?_⟩
    rw [Complex.DiskBergmanSpace.smul_apply,
      Complex.DiskBergmanSpace.monomial_apply_of_mem 2 0 hz, pow_zero, mul_one, hc z hz]
  · rintro ⟨c, rfl⟩
    refine ⟨c, fun z hz ↦ ?_⟩
    rw [Complex.DiskBergmanSpace.smul_apply,
      Complex.DiskBergmanSpace.monomial_apply_of_mem 2 0 hz, pow_zero, mul_one]

/-- Equivalent form of `theorem_main` expressing constant symbols as scalar multiples
`c • DiskBergmanSpace.monomial 2 0`. -/
theorem theorem_main_iff_smul_one (f g : Complex.DiskBergmanSpace 2) :
    ToeplitzCommutes f g ↔
      (∃ c : ℂ, f = c • Complex.DiskBergmanSpace.monomial 2 0) ∨
        (∃ c : ℂ, g = c • Complex.DiskBergmanSpace.monomial 2 0) := by
  rw [theorem_main, const_on_ball_iff_eq_smul_monomial_zero f,
    const_on_ball_iff_eq_smul_monomial_zero g]

end MainTheoremProof

section Witnesses

private lemma harmonicBergmanProjL1Fun_congr_ae {f₁ f₂ : ℂ → ℂ}
    (hae : f₁ =ᵐ[Complex.diskAreaMeasure] f₂) (z : ℂ) :
    Complex.harmonicBergmanProjL1Fun f₁ z = Complex.harmonicBergmanProjL1Fun f₂ z := by
  have hb : ∀ g₁ g₂ : ℂ → ℂ, g₁ =ᵐ[Complex.diskAreaMeasure] g₂ → ∀ x : ℂ,
      Complex.bergmanProjL1Fun g₁ x = Complex.bergmanProjL1Fun g₂ x := fun g₁ g₂ hg x ↦ by
    rw [Complex.bergmanProjL1Fun_def, Complex.bergmanProjL1Fun_def]
    exact integral_congr_ae (hg.mono fun w hw ↦ by dsimp only; rw [hw])
  rw [Complex.harmonicBergmanProjL1Fun_def, Complex.harmonicBergmanProjL1Fun_def,
    hb f₁ f₂ hae z, hb f₁ f₂ hae 0, hb _ _ (hae.mono fun _ hw ↦ congrArg star hw) z]

/-- Non-vacuity witness: an unbounded Bergman symbol `z ↦ (1 - z) ^ (-1 / 2)` in
`Complex.DiskBergmanSpace 2` commutes with the constant symbol `DiskBergmanSpace.monomial 2 0`. -/
theorem witness_commutes_unbounded_with_const :
    ToeplitzCommutes
      (Complex.DiskBergmanSpace.powerSubOne 2 (1 / 2) (by norm_num))
      (Complex.DiskBergmanSpace.monomial 2 0) :=
  toeplitzCommutes_of_const_right
    ⟨1, fun z hz ↦ by
      rw [Complex.DiskBergmanSpace.monomial_apply_of_mem 2 0 hz, pow_zero]⟩

/-- The Bergman symbol `DiskBergmanSpace.powerSubOne 2 (1 / 2)` is genuinely unbounded on
`Metric.ball (0 : ℂ) 1`. -/
theorem exists_gt_norm_powerSubOne_half (C : ℝ) :
    ∃ z ∈ ball (0 : ℂ) 1,
      C < ‖Complex.DiskBergmanSpace.powerSubOne 2 (1 / 2) (by norm_num) z‖ := by
  let M : ℝ := max C 1 + 1
  have hM1 : 1 < M := by dsimp only [M]; linarith [le_max_right C 1]
  have hMC : C < M := by dsimp only [M]; linarith [le_max_left C 1]
  let δ : ℝ := M⁻¹ ^ 2
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by
    dsimp only [δ]
    rw [sq_lt_one_iff₀ (inv_nonneg.mpr (by linarith))]
    exact inv_lt_one_of_one_lt₀ hM1
  let z : ℂ := ((1 - δ : ℝ) : ℂ)
  have hz : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine ⟨z, hz, ?_⟩
  rw [Complex.DiskBergmanSpace.powerSubOne_apply_of_mem (1 / 2) _ hz]
  have h1z : (1 : ℂ) - z = ((δ : ℝ) : ℂ) := by
    dsimp only [z]
    push_cast
    ring
  rw [h1z, show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hδ0.le, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hδ0.le _)]
  have hrpow : δ ^ (-(1 / 2 : ℝ)) = M := by
    dsimp only [δ]
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast M⁻¹ 2,
      ← Real.rpow_mul (by positivity), show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      Real.rpow_one, inv_inv]
  linarith

/-- Sharpness counterexample: the coordinate Toeplitz operators $T_z$ and $T_{\bar{z}}$ do not
commute on `Complex.DiskHarmonicBergmanSpace 2`, verified by evaluating on `z` at `1 / 2`
(`1 / 4 ≠ 1 / 3`). -/
theorem witness_not_commutes_monomial_one :
    ¬ ToeplitzCommutes
      (Complex.DiskBergmanSpace.monomial 2 1)
      (Complex.DiskBergmanSpace.monomial 2 1) := by
  intro hcomm
  let f := Complex.DiskBergmanSpace.monomial 2 1
  let p₁ : harmonicPolySubmodule :=
    ⟨Complex.DiskHarmonicBergmanSpace.monomial 2 1, mem_harmonicPolySubmodule_monomial 1⟩
  have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hfz := (toeplitzCommutes_iff f f).mp hcomm p₁ (1 / 2) hz
  have hu₁ :
      harmonicToeplitzPoly (fun w ↦ star (f w)) (memLp_star_of_memLp f.memLp) p₁ =
        (1 / 2 : ℂ) • Complex.DiskHarmonicBergmanSpace.monomial 2 0 := by
    have hlp :
        (memLp_mul_of_mem_harmonicPolySubmodule (memLp_star_of_memLp f.memLp) p₁).toLp
            (fun w ↦ star (f w) * (p₁ : Complex.DiskHarmonicBergmanSpace 2) w) =
          (Complex.memLp_pow_mul_star_pow 1 1).toLp (fun w : ℂ ↦ w ^ 1 * star w ^ 1) := by
      apply Lp.ext
      filter_upwards
        [MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule (memLp_star_of_memLp f.memLp) p₁),
         MemLp.coeFn_toLp (Complex.memLp_pow_mul_star_pow 1 1),
         Complex.ae_mem_ball_diskAreaMeasure] with w h1 h2 hw
      rw [h1, h2]
      dsimp only [f, p₁]
      rw [Complex.DiskBergmanSpace.monomial_apply_of_mem 2 1 hw,
        Complex.DiskHarmonicBergmanSpace.monomial_apply_of_mem 2 1 hw, pow_one]
      ring
    rw [harmonicToeplitzPoly_apply, hlp, Complex.harmonicBergmanProjSpace_pow_mul_star_pow 1 1]
    simp only [le_refl, ↓reduceIte, Nat.sub_self]
    norm_num
  have hu₂ :
      harmonicToeplitzPoly (f : ℂ → ℂ) f.memLp p₁ =
        Complex.DiskHarmonicBergmanSpace.monomial 2 2 := by
    have hlp :
        (memLp_mul_of_mem_harmonicPolySubmodule f.memLp p₁).toLp
            (fun w ↦ f w * (p₁ : Complex.DiskHarmonicBergmanSpace 2) w) =
          (Complex.memLp_pow_mul_star_pow 2 0).toLp (fun w : ℂ ↦ w ^ 2 * star w ^ 0) := by
      apply Lp.ext
      filter_upwards
        [MemLp.coeFn_toLp (memLp_mul_of_mem_harmonicPolySubmodule f.memLp p₁),
         MemLp.coeFn_toLp (Complex.memLp_pow_mul_star_pow 2 0),
         Complex.ae_mem_ball_diskAreaMeasure] with w h1 h2 hw
      rw [h1, h2]
      dsimp only [f, p₁]
      rw [Complex.DiskBergmanSpace.monomial_apply_of_mem 2 1 hw,
        Complex.DiskHarmonicBergmanSpace.monomial_apply_of_mem 2 1 hw]
      ring
    rw [harmonicToeplitzPoly_apply, hlp, Complex.harmonicBergmanProjSpace_pow_mul_star_pow 2 0]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    norm_num
  rw [hu₁, hu₂, harmonicToeplitzL1_apply_of_mem _ _ hz,
    harmonicToeplitzL1_apply_of_mem _ _ hz] at hfz
  have hae₁ :
      (fun w ↦ f w * ((1 / 2 : ℂ) • Complex.DiskHarmonicBergmanSpace.monomial 2 0) w) =ᵐ[
        Complex.diskAreaMeasure]
        fun w ↦ (1 / 2 : ℂ) * (w ^ 1 * star w ^ 0) := by
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with w hw
    dsimp only [f]
    rw [Complex.DiskHarmonicBergmanSpace.smul_apply,
      Complex.DiskBergmanSpace.monomial_apply_of_mem 2 1 hw,
      Complex.DiskHarmonicBergmanSpace.monomial_apply_of_mem 2 0 hw]
    ring
  have hae₂ :
      (fun w ↦ star (f w) * Complex.DiskHarmonicBergmanSpace.monomial 2 2 w) =ᵐ[
        Complex.diskAreaMeasure]
        fun w ↦ w ^ 2 * star w ^ 1 := by
    filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with w hw
    dsimp only [f]
    rw [Complex.DiskBergmanSpace.monomial_apply_of_mem 2 1 hw,
      Complex.DiskHarmonicBergmanSpace.monomial_apply_of_mem 2 2 hw, pow_one]
    ring
  rw [harmonicBergmanProjL1Fun_congr_ae hae₁, harmonicBergmanProjL1Fun_congr_ae hae₂,
    Complex.harmonicBergmanProjL1Fun_const_mul,
    Complex.harmonicBergmanProjL1Fun_pow_mul_star_pow 1 0 hz,
    Complex.harmonicBergmanProjL1Fun_pow_mul_star_pow 2 1 hz] at hfz
  norm_num at hfz

end Witnesses

end Papers.arxiv_2609_14635.HarmonicBergmanToeplitz

end
