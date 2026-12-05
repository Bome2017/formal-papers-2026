module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma, "Commutants of complex
   symmetric weighted composition operators on Fock space", arXiv:2606.25544,
   https://arxiv.org/abs/2606.25544. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25544.Basic

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Self-Adjointness and Normality of Commuting Weighted Composition Operators

Formalizes Section 4 of Aakriti Sharma, *Commutants of complex symmetric weighted composition
operators on Fock space* (`arXiv:2606.25544`, 2026) on the classical planar Bargmann–Fock Hilbert
space `FockSpace = Complex.BargmannFockSpace 1`.

## Main declarations

- `Papers.arxiv_2606_25544.lemma4_a_weightedComp_fockKernel`,
  `Papers.arxiv_2606_25544.lemma4_a_adjoint_fockKernel`,
  `Papers.arxiv_2606_25544.lemma4_b_mul_adjoint_fockKernel`,
  `Papers.arxiv_2606_25544.lemma4_c_adjoint_mul_fockKernel`,
  `Papers.arxiv_2606_25544.lemma4_kernel_formulas`: reproducing-kernel formulas for
  $W_{f,g}$, $W_{f,g}^*$, $W_{f,g} W_{f,g}^*$, and $W_{f,g}^* W_{f,g}$.
- `Papers.arxiv_2606_25544.theorem4_selfAdjoint_iff`,
  `Papers.arxiv_2606_25544.theorem4_normal_iff`,
  `Papers.arxiv_2606_25544.theorem4_selfAdjoint_iff_of_nondegenerate`,
  `Papers.arxiv_2606_25544.theorem4_normal_iff_of_nondegenerate`,
  `Papers.arxiv_2606_25544.mem_commutant_of_affine_exp`,
  `Papers.arxiv_2606_25544.theorem4_commuting_selfAdjoint_normal`: sharp repaired
  characterizations of self-adjointness and normality for commuting affine-exponential weighted
  composition operators.
- `Papers.arxiv_2606_25544.example1_repaired`: repaired non-self-adjoint, non-normal example
  with valid conjugation parameters and bounded commuting symbols.
- `Papers.arxiv_2606_25544.theorem4_part1_counterexample`,
  `Papers.arxiv_2606_25544.theorem4_part2_counterexample`,
  `Papers.arxiv_2606_25544.example1_source_discrepancies`: Lean counterexamples demonstrating
  the Section 4 errata noted below.

## Source correspondence

From `main.tex` (`arXiv:2606.25544`):

- Section 4, Lemma 4: `lemma4_a_weightedComp_fockKernel`,
  `lemma4_a_adjoint_fockKernel`, `lemma4_b_mul_adjoint_fockKernel`,
  `lemma4_c_adjoint_mul_fockKernel`, `lemma4_kernel_formulas` (using the commuting exponent
  parameter $\eta = \alpha_0(1 - \beta)$ from Section 3 rather than the sign-flipped
  $\alpha_0(\beta - 1)$ written in the proof line).
- Section 4, Theorem 4, repaired: `theorem4_selfAdjoint_iff`,
  `theorem4_normal_iff`, `theorem4_selfAdjoint_iff_of_nondegenerate`,
  `theorem4_normal_iff_of_nondegenerate`, `theorem4_commuting_selfAdjoint_normal`.
- Section 4, Example 1, repaired: `example1_repaired`.

## Formalization Notes

- Section 4, proof of Lemma 4 (`\label{l3}`, `arXiv:2606.25544`): writes
  $\eta = \alpha(\beta - 1)$ instead of $\eta = \alpha(1 - \beta)$ (compare Section 3, Lemma 3
  and the proof of Theorem 3).
- Section 4, Theorem 4(1) (`\label{t4}`, `arXiv:2606.25544`): states that $W_{f,g}$ is
  self-adjoint if and only if $d = \alpha$ and $f(d), \beta, d, \alpha \in \mathbb{R}$. First,
  both degenerate branches $f(d) = 0$ and $\beta = 1$ (where $W_{f,g} = f(d) I$) are missing.
  Second, even when $f(d) \neq 0$ and $\beta \neq 1$, the proof step inferring
  $\eta, d \in \mathbb{R}$ from $\eta d = \overline{\eta}\overline{d}$ and $d = \alpha$ from
  $(1 - \beta) d = \overline{\eta}$ is invalid: the exact condition is
  $\alpha = \overline{d}$ (along with $f(d), \beta \in \mathbb{R}$), under which
  $\eta d = (1 - \beta) |d|^2 \in \mathbb{R}$ holds even when $d, \alpha \notin \mathbb{R}$.
  See `theorem4_part1_counterexample` for a self-adjoint commuting operator with $d = i$,
  $\alpha = -i \notin \mathbb{R}$, and `theorem4_selfAdjoint_iff` for the sharp characterization.
- Section 4, Theorem 4(2) (`\label{t4}`, `arXiv:2606.25544`): states that $W_{f,g}$ is
  normal if and only if $\alpha = \overline{d}$, omitting the degenerate normal branches
  $f(d) = 0$ and $\beta = 1$ (see `theorem4_part2_counterexample` and `theorem4_normal_iff`).
- Section 4, Example 1 (`arXiv:2606.25544`): chooses $(a, b, c) = (0, i, 1/2)$, which violates
  $|a| = 1$ and $|c|^2 e^{|b|^2} = 1$, and chooses $\beta = i$ with $f(z) = 2 e^{(-1-i)(z-2)}$,
  which fails boundedness on $\mathcal{F}^2(\mathbb{C})$ since $|\beta| = 1$ and
  $(-1 - i) + i \overline{(1 - i) \cdot 2} = -3 + i \neq 0$ (see
  `example1_source_discrepancies`). `example1_repaired` repairs the example with valid conjugation
  parameters and bounded commuting symbols.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2606_25544

open scoped ComplexConjugate

/-! ### 1. Kernel Calculus Helpers -/

private lemma clm_eq_of_apply_fockKernel {S T : FockSpace →L[ℂ] FockSpace}
    (h : ∀ w : ℂ, S (fockKernel w) = T (fockKernel w)) : S = T := by
  have hadj : S.adjoint = T.adjoint := by
    ext x w
    rw [← Complex.inner_fockKernel_left w (S.adjoint x),
      ← Complex.inner_fockKernel_left w (T.adjoint x),
      ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, h w]
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    congrArg ContinuousLinearMap.adjoint hadj

private lemma conj_mul_self (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow]

private lemma mul_conj_self (z : ℂ) : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj', ← Complex.ofReal_pow]

private lemma eq_of_const_mul_exp_eq {c₁ c₂ p₁ p₂ : ℂ} (hc₁ : c₁ ≠ 0)
    (h : ∀ z : ℂ, c₁ * Complex.exp (p₁ * z) = c₂ * Complex.exp (p₂ * z)) :
    c₁ = c₂ ∧ p₁ = p₂ := by
  have hc : c₁ = c₂ := by simpa using h 0
  have hd := congrArg (fun φ : ℂ → ℂ ↦ deriv φ 0) (funext h)
  have harg₁ : DifferentiableAt ℂ (fun z : ℂ ↦ p₁ * z) 0 := by fun_prop
  have harg₂ : DifferentiableAt ℂ (fun z : ℂ ↦ p₂ * z) 0 := by fun_prop
  have hd₁ : deriv (fun z : ℂ ↦ c₁ * Complex.exp (p₁ * z)) 0 = c₁ * p₁ := by
    rw [deriv_const_mul _ harg₁.cexp, deriv_cexp harg₁,
      deriv_const_mul _ differentiableAt_id, deriv_id'']
    simp
  have hd₂ : deriv (fun z : ℂ ↦ c₂ * Complex.exp (p₂ * z)) 0 = c₂ * p₂ := by
    rw [deriv_const_mul _ harg₂.cexp, deriv_cexp harg₂,
      deriv_const_mul _ differentiableAt_id, deriv_id'']
    simp
  rw [hd₁, hd₂, ← hc] at hd
  exact ⟨hc, mul_left_cancel₀ hc₁ hd⟩

/-! ### 2. Reproducing-Kernel Formulas for $W_{f,g}$ and $W_{f,g}^*$ -/

/-- Action of an affine-exponential weighted composition operator `W_{f, g}` on a reproducing
kernel `fockKernel w`. -/
theorem lemma4_a_weightedComp_fockKernel {f g : ℂ → ℂ} (hfg : IsWeightedCompSymbol f g)
    {fd β d η : ℂ} (hg : ∀ z, g z = β * z + (1 - β) * d)
    (hf : ∀ z, f z = fd * Complex.exp (η * (z - d))) (w z : ℂ) :
    weightedComp f g hfg (fockKernel w) z =
      fd * Complex.exp (β * starRingEnd ℂ w * z + η * z + (1 - β) * d * starRingEnd ℂ w -
        η * d) := by
  rw [Complex.fockWeightedComp_apply, Complex.fockKernel_apply, hf z, hg z]
  simp only [Complex.ofReal_one, one_mul]
  rw [mul_assoc fd, ← Complex.exp_add]
  congr 2
  ring

/-- Action of the adjoint `W_{f, g}^*` of an affine-exponential weighted composition operator on
a reproducing kernel `fockKernel w`. -/
theorem lemma4_a_adjoint_fockKernel {f g : ℂ → ℂ} (hfg : IsWeightedCompSymbol f g)
    {fd β d η : ℂ} (hg : ∀ z, g z = β * z + (1 - β) * d)
    (hf : ∀ z, f z = fd * Complex.exp (η * (z - d))) (w z : ℂ) :
    (weightedComp f g hfg).adjoint (fockKernel w) z =
      starRingEnd ℂ fd * Complex.exp (starRingEnd ℂ β * starRingEnd ℂ w * z +
        starRingEnd ℂ η * starRingEnd ℂ w +
        (1 - starRingEnd ℂ β) * starRingEnd ℂ d * z -
        starRingEnd ℂ η * starRingEnd ℂ d) := by
  rw [eq1_adjoint_fockKernel, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    Complex.fockKernel_apply, hf w, hg w]
  simp only [Complex.ofReal_one, one_mul, map_mul, map_add, map_sub, map_one, ← Complex.exp_conj]
  rw [mul_assoc (starRingEnd ℂ fd), ← Complex.exp_add]
  congr 2
  ring

/-- Action of `W_{f, g} * W_{f, g}^*` on a reproducing kernel `fockKernel w`. -/
theorem lemma4_b_mul_adjoint_fockKernel {f g : ℂ → ℂ} (hfg : IsWeightedCompSymbol f g)
    {fd β d η : ℂ} (hg : ∀ z, g z = β * z + (1 - β) * d)
    (hf : ∀ z, f z = fd * Complex.exp (η * (z - d))) (w z : ℂ) :
    (weightedComp f g hfg * (weightedComp f g hfg).adjoint) (fockKernel w) z =
      ((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-starRingEnd ℂ η * starRingEnd ℂ d - η * d +
        ((‖1 - β‖ ^ 2 * ‖d‖ ^ 2 : ℝ) : ℂ) +
        ((‖β‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ w * z +
        (starRingEnd ℂ η + starRingEnd ℂ β * (1 - β) * d) * starRingEnd ℂ w +
        (η + β * (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) := by
  change weightedComp f g hfg ((weightedComp f g hfg).adjoint (fockKernel w)) z = _
  rw [eq1_adjoint_fockKernel, map_smul, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    Complex.fockWeightedComp_apply, Complex.fockKernel_apply, hf w, hf z, hg w, hg z]
  simp only [Complex.ofReal_one, one_mul, map_mul, map_add, map_sub, map_one, ← Complex.exp_conj]
  have hfd : starRingEnd ℂ fd * fd = ((‖fd‖ ^ 2 : ℝ) : ℂ) := conj_mul_self fd
  have hβ : starRingEnd ℂ β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := conj_mul_self β
  have h1β : starRingEnd ℂ (1 - β) * (1 - β) = ((‖1 - β‖ ^ 2 : ℝ) : ℂ) := conj_mul_self (1 - β)
  have hd : starRingEnd ℂ d * d = ((‖d‖ ^ 2 : ℝ) : ℂ) := conj_mul_self d
  simp only [map_sub, map_one] at h1β
  calc starRingEnd ℂ fd * Complex.exp (starRingEnd ℂ η * (starRingEnd ℂ w - starRingEnd ℂ d)) *
        (fd * Complex.exp (η * (z - d)) *
          Complex.exp ((starRingEnd ℂ β * starRingEnd ℂ w +
            (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * (β * z + (1 - β) * d)))
      = (starRingEnd ℂ fd * fd) *
          (Complex.exp (starRingEnd ℂ η * (starRingEnd ℂ w - starRingEnd ℂ d)) *
            Complex.exp (η * (z - d)) *
            Complex.exp ((starRingEnd ℂ β * starRingEnd ℂ w +
              (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * (β * z + (1 - β) * d))) := by ring
    _ = ((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp
          (starRingEnd ℂ η * (starRingEnd ℂ w - starRingEnd ℂ d) + η * (z - d) +
            (starRingEnd ℂ β * starRingEnd ℂ w +
              (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * (β * z + (1 - β) * d)) := by
        rw [hfd, ← Complex.exp_add, ← Complex.exp_add]
    _ = ((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-starRingEnd ℂ η * starRingEnd ℂ d - η * d +
          ((‖1 - β‖ ^ 2 * ‖d‖ ^ 2 : ℝ) : ℂ) +
          ((‖β‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ w * z +
          (starRingEnd ℂ η + starRingEnd ℂ β * (1 - β) * d) * starRingEnd ℂ w +
          (η + β * (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) := by
        congr 2
        rw [Complex.ofReal_mul, ← h1β, ← hd, ← hβ]
        ring

/-- Action of `W_{f, g}^* * W_{f, g}` on a reproducing kernel `fockKernel w`. -/
theorem lemma4_c_adjoint_mul_fockKernel {f g : ℂ → ℂ} (hfg : IsWeightedCompSymbol f g)
    {fd β d η : ℂ} (hg : ∀ z, g z = β * z + (1 - β) * d)
    (hf : ∀ z, f z = fd * Complex.exp (η * (z - d))) (w z : ℂ) :
    ((weightedComp f g hfg).adjoint * weightedComp f g hfg) (fockKernel w) z =
      ((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((‖η‖ ^ 2 : ℝ) : ℂ) - η * d -
        starRingEnd ℂ η * starRingEnd ℂ d +
        ((‖β‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ w * z +
        ((1 - β) * d + starRingEnd ℂ η * β) * starRingEnd ℂ w +
        (starRingEnd ℂ β * η + (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) := by
  have hWk : weightedComp f g hfg (fockKernel w) =
      (fd * Complex.exp ((1 - β) * d * starRingEnd ℂ w - η * d)) •
        fockKernel (starRingEnd ℂ β * w + starRingEnd ℂ η) := by
    ext u
    rw [lemma4_a_weightedComp_fockKernel hfg hg hf w u, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      Complex.fockKernel_apply]
    simp only [Complex.ofReal_one, one_mul, map_add, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    rw [mul_assoc fd, ← Complex.exp_add]
    congr 2
    ring
  change (weightedComp f g hfg).adjoint (weightedComp f g hfg (fockKernel w)) z = _
  rw [hWk, map_smul, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    lemma4_a_adjoint_fockKernel hfg hg hf]
  simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hfd : fd * starRingEnd ℂ fd = ((‖fd‖ ^ 2 : ℝ) : ℂ) := mul_conj_self fd
  have hβ : starRingEnd ℂ β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := conj_mul_self β
  have hη : starRingEnd ℂ η * η = ((‖η‖ ^ 2 : ℝ) : ℂ) := conj_mul_self η
  calc fd * Complex.exp ((1 - β) * d * starRingEnd ℂ w - η * d) *
        (starRingEnd ℂ fd * Complex.exp
          (starRingEnd ℂ β * (β * starRingEnd ℂ w + η) * z +
            starRingEnd ℂ η * (β * starRingEnd ℂ w + η) +
            (1 - starRingEnd ℂ β) * starRingEnd ℂ d * z -
            starRingEnd ℂ η * starRingEnd ℂ d))
      = (fd * starRingEnd ℂ fd) *
          (Complex.exp ((1 - β) * d * starRingEnd ℂ w - η * d) *
            Complex.exp (starRingEnd ℂ β * (β * starRingEnd ℂ w + η) * z +
              starRingEnd ℂ η * (β * starRingEnd ℂ w + η) +
              (1 - starRingEnd ℂ β) * starRingEnd ℂ d * z -
              starRingEnd ℂ η * starRingEnd ℂ d)) := by ring
    _ = ((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((‖η‖ ^ 2 : ℝ) : ℂ) - η * d -
          starRingEnd ℂ η * starRingEnd ℂ d +
          ((‖β‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ w * z +
          ((1 - β) * d + starRingEnd ℂ η * β) * starRingEnd ℂ w +
          (starRingEnd ℂ β * η + (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) := by
        rw [hfd, ← Complex.exp_add]
        congr 2
        rw [← hη, ← hβ]
        ring

/-- Combined reproducing-kernel formulas for `W_{f, g}`, `W_{f, g}^*`, `W_{f, g} * W_{f, g}^*`,
and `W_{f, g}^* * W_{f, g}`. -/
theorem lemma4_kernel_formulas {f g : ℂ → ℂ} (hfg : IsWeightedCompSymbol f g)
    {fd β d η : ℂ} (hg : ∀ z, g z = β * z + (1 - β) * d)
    (hf : ∀ z, f z = fd * Complex.exp (η * (z - d))) (w z : ℂ) :
    weightedComp f g hfg (fockKernel w) z =
        fd * Complex.exp (β * starRingEnd ℂ w * z + η * z + (1 - β) * d * starRingEnd ℂ w -
          η * d) ∧
      (weightedComp f g hfg).adjoint (fockKernel w) z =
        starRingEnd ℂ fd * Complex.exp (starRingEnd ℂ β * starRingEnd ℂ w * z +
          starRingEnd ℂ η * starRingEnd ℂ w +
          (1 - starRingEnd ℂ β) * starRingEnd ℂ d * z -
          starRingEnd ℂ η * starRingEnd ℂ d) ∧
      (weightedComp f g hfg * (weightedComp f g hfg).adjoint) (fockKernel w) z =
        ((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-starRingEnd ℂ η * starRingEnd ℂ d - η * d +
          ((‖1 - β‖ ^ 2 * ‖d‖ ^ 2 : ℝ) : ℂ) +
          ((‖β‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ w * z +
          (starRingEnd ℂ η + starRingEnd ℂ β * (1 - β) * d) * starRingEnd ℂ w +
          (η + β * (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) ∧
      ((weightedComp f g hfg).adjoint * weightedComp f g hfg) (fockKernel w) z =
        ((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((‖η‖ ^ 2 : ℝ) : ℂ) - η * d -
          starRingEnd ℂ η * starRingEnd ℂ d +
          ((‖β‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ w * z +
          ((1 - β) * d + starRingEnd ℂ η * β) * starRingEnd ℂ w +
          (starRingEnd ℂ β * η + (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) :=
  ⟨lemma4_a_weightedComp_fockKernel hfg hg hf w z,
    lemma4_a_adjoint_fockKernel hfg hg hf w z,
    lemma4_b_mul_adjoint_fockKernel hfg hg hf w z,
    lemma4_c_adjoint_mul_fockKernel hfg hg hf w z⟩

/-! ### 3. Self-Adjointness and Normality Characterizations -/

/-- Exact self-adjointness characterization for affine-exponential weighted composition operators
of commuting form: `W_{f, g}` is self-adjoint if and only if either `f(d) = 0`, or `f(d), β ∈ ℝ`
and (`β = 1` or `α₀ = conj d`). -/
theorem theorem4_selfAdjoint_iff {f g : ℂ → ℂ} (hfg : IsWeightedCompSymbol f g)
    {fd β d α₀ : ℂ} (hg : ∀ z, g z = β * z + (1 - β) * d)
    (hf : ∀ z, f z = fd * Complex.exp ((α₀ * (1 - β)) * (z - d))) :
    IsSelfAdjointOp (weightedComp f g hfg) ↔
      fd = 0 ∨ (fd.im = 0 ∧ β.im = 0 ∧ (β = 1 ∨ α₀ = starRingEnd ℂ d)) := by
  let η : ℂ := α₀ * (1 - β)
  have hf' : ∀ z, f z = fd * Complex.exp (η * (z - d)) := hf
  constructor
  · intro hsa
    by_cases hfd : fd = 0
    · exact Or.inl hfd
    · refine Or.inr ?_
      have heq := (isSelfAdjointOp_iff _).mp hsa
      have hkern : ∀ w z : ℂ,
          (fd * Complex.exp ((1 - β) * d * starRingEnd ℂ w - η * d)) *
            Complex.exp ((β * starRingEnd ℂ w + η) * z) =
          (starRingEnd ℂ fd *
            Complex.exp (starRingEnd ℂ η * starRingEnd ℂ w -
              starRingEnd ℂ η * starRingEnd ℂ d)) *
            Complex.exp ((starRingEnd ℂ β * starRingEnd ℂ w +
              (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) := by
        intro w z
        have hpt := congrArg (fun T : FockSpace →L[ℂ] FockSpace ↦ T (fockKernel w) z) heq
        rw [lemma4_a_weightedComp_fockKernel hfg hg hf' w z,
          lemma4_a_adjoint_fockKernel hfg hg hf' w z] at hpt
        calc (fd * Complex.exp ((1 - β) * d * starRingEnd ℂ w - η * d)) *
              Complex.exp ((β * starRingEnd ℂ w + η) * z)
            = fd * Complex.exp (β * starRingEnd ℂ w * z + η * z +
                (1 - β) * d * starRingEnd ℂ w - η * d) := by
              rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
          _ = starRingEnd ℂ fd * Complex.exp (starRingEnd ℂ β * starRingEnd ℂ w * z +
                starRingEnd ℂ η * starRingEnd ℂ w +
                (1 - starRingEnd ℂ β) * starRingEnd ℂ d * z -
                starRingEnd ℂ η * starRingEnd ℂ d) := hpt
          _ = (starRingEnd ℂ fd * Complex.exp (starRingEnd ℂ η * starRingEnd ℂ w -
                starRingEnd ℂ η * starRingEnd ℂ d)) *
                Complex.exp ((starRingEnd ℂ β * starRingEnd ℂ w +
                  (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) := by
              rw [mul_assoc (starRingEnd ℂ fd), ← Complex.exp_add]; congr 2; ring
      have hc0 : ∀ w : ℂ,
          fd * Complex.exp ((1 - β) * d * starRingEnd ℂ w - η * d) ≠ 0 := fun w ↦
        mul_ne_zero hfd (Complex.exp_ne_zero _)
      have hp0 := (eq_of_const_mul_exp_eq (hc0 0) (hkern 0)).2
      have hp1 := (eq_of_const_mul_exp_eq (hc0 1) (hkern 1)).2
      simp only [map_zero, mul_zero, zero_add, map_one, mul_one] at hp0 hp1
      have hβ_conj : β = starRingEnd ℂ β := by linear_combination hp1 - hp0
      have hβ_im : β.im = 0 := Complex.conj_eq_iff_im.mp hβ_conj.symm
      have hη_eq : η = (1 - β) * starRingEnd ℂ d := by
        simpa only [← hβ_conj] using hp0
      have hηd_conj : starRingEnd ℂ (η * d) = η * d := by
        rw [hη_eq]
        simp only [map_mul, map_sub, map_one, ← hβ_conj, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
        ring
      have hc_at_0 := (eq_of_const_mul_exp_eq (hc0 0) (hkern 0)).1
      simp only [map_zero, mul_zero, zero_sub] at hc_at_0
      have hexp_eq : Complex.exp (-(η * d)) =
          Complex.exp (-(starRingEnd ℂ η * starRingEnd ℂ d)) := by
        congr 1
        rw [← neg_inj, neg_neg, neg_neg, ← map_mul, hηd_conj]
      rw [← hexp_eq] at hc_at_0
      have hfd_conj : starRingEnd ℂ fd = fd :=
        (mul_right_cancel₀ (Complex.exp_ne_zero _) hc_at_0).symm
      have hfd_im : fd.im = 0 := Complex.conj_eq_iff_im.mp hfd_conj
      have hsplit : (1 - β) * (α₀ - starRingEnd ℂ d) = 0 := by
        calc (1 - β) * (α₀ - starRingEnd ℂ d)
            = α₀ * (1 - β) - (1 - β) * starRingEnd ℂ d := by ring
          _ = η - η := by rw [← hη_eq]
          _ = 0 := sub_self η
      rcases mul_eq_zero.mp hsplit with h1β | hαd
      · exact ⟨hfd_im, hβ_im, Or.inl (eq_of_sub_eq_zero h1β).symm⟩
      · exact ⟨hfd_im, hβ_im, Or.inr (sub_eq_zero.mp hαd)⟩
  · rintro (rfl | ⟨hfd_im, hβ_im, hbranch⟩)
    · have hf0 : ∀ z, f z = 0 := fun z ↦ by simp [hf z]
      have hW0 : weightedComp f g hfg = 0 := by
        ext h z
        simp [hf0 z]
      rw [isSelfAdjointOp_iff, hW0, map_zero]
    · have hfd_conj : starRingEnd ℂ fd = fd := Complex.conj_eq_iff_im.mpr hfd_im
      have hβ_conj : starRingEnd ℂ β = β := Complex.conj_eq_iff_im.mpr hβ_im
      have hη_eq : η = (1 - β) * starRingEnd ℂ d := by
        rcases hbranch with rfl | rfl
        · simp [η]
        · dsimp only [η]; ring
      have hη_conj : starRingEnd ℂ η = (1 - β) * d := by
        rw [hη_eq]
        simp [hβ_conj]
      rw [isSelfAdjointOp_iff]
      refine clm_eq_of_apply_fockKernel fun w ↦ ?_
      ext z
      rw [lemma4_a_weightedComp_fockKernel hfg hg hf' w z,
        lemma4_a_adjoint_fockKernel hfg hg hf' w z,
        hfd_conj, hβ_conj, hη_conj, hη_eq]
      congr 2
      ring

/-- Exact normality characterization for affine-exponential weighted composition operators of
commuting form: `W_{f, g}` is normal if and only if `f(d) = 0`, `β = 1`, or `α₀ = conj d`. -/
theorem theorem4_normal_iff {f g : ℂ → ℂ} (hfg : IsWeightedCompSymbol f g)
    {fd β d α₀ : ℂ} (hg : ∀ z, g z = β * z + (1 - β) * d)
    (hf : ∀ z, f z = fd * Complex.exp ((α₀ * (1 - β)) * (z - d))) :
    IsNormalOp (weightedComp f g hfg) ↔ fd = 0 ∨ β = 1 ∨ α₀ = starRingEnd ℂ d := by
  let η : ℂ := α₀ * (1 - β)
  have hf' : ∀ z, f z = fd * Complex.exp (η * (z - d)) := hf
  constructor
  · intro hnorm
    by_cases hfd : fd = 0
    · exact Or.inl hfd
    · refine Or.inr ?_
      by_cases hβ : β = 1
      · exact Or.inl hβ
      · refine Or.inr ?_
        have heq := (isNormalOp_iff _).mp hnorm
        have hkern0 : ∀ z : ℂ,
            (((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-starRingEnd ℂ η * starRingEnd ℂ d - η * d +
              ((‖1 - β‖ ^ 2 * ‖d‖ ^ 2 : ℝ) : ℂ))) *
              Complex.exp ((η + β * (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) =
            (((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((‖η‖ ^ 2 : ℝ) : ℂ) - η * d -
              starRingEnd ℂ η * starRingEnd ℂ d)) *
              Complex.exp ((starRingEnd ℂ β * η +
                (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) := by
          intro z
          have hpt := congrArg (fun T : FockSpace →L[ℂ] FockSpace ↦ T (fockKernel 0) z) heq
          rw [lemma4_b_mul_adjoint_fockKernel hfg hg hf' 0 z,
            lemma4_c_adjoint_mul_fockKernel hfg hg hf' 0 z] at hpt
          simp only [map_zero, mul_zero, zero_mul, add_zero] at hpt
          calc (((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-starRingEnd ℂ η * starRingEnd ℂ d -
                  η * d + ((‖1 - β‖ ^ 2 * ‖d‖ ^ 2 : ℝ) : ℂ))) *
                Complex.exp ((η + β * (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z)
              = ((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-starRingEnd ℂ η * starRingEnd ℂ d -
                  η * d + ((‖1 - β‖ ^ 2 * ‖d‖ ^ 2 : ℝ) : ℂ) +
                  (η + β * (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) := by
                rw [mul_assoc, ← Complex.exp_add]
            _ = ((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((‖η‖ ^ 2 : ℝ) : ℂ) - η * d -
                  starRingEnd ℂ η * starRingEnd ℂ d +
                  (starRingEnd ℂ β * η + (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) := hpt
            _ = (((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (((‖η‖ ^ 2 : ℝ) : ℂ) - η * d -
                  starRingEnd ℂ η * starRingEnd ℂ d)) *
                Complex.exp ((starRingEnd ℂ β * η +
                  (1 - starRingEnd ℂ β) * starRingEnd ℂ d) * z) := by
                rw [mul_assoc, Complex.exp_add, ← mul_assoc]
        have hfd2 : ((‖fd‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
          simp [hfd]
        have hc0 : ((‖fd‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-starRingEnd ℂ η * starRingEnd ℂ d -
            η * d + ((‖1 - β‖ ^ 2 * ‖d‖ ^ 2 : ℝ) : ℂ)) ≠ 0 :=
          mul_ne_zero hfd2 (Complex.exp_ne_zero _)
        have hp := (eq_of_const_mul_exp_eq hc0 hkern0).2
        have hfac : (1 - starRingEnd ℂ β) * (1 - β) * (α₀ - starRingEnd ℂ d) = 0 := by
          calc (1 - starRingEnd ℂ β) * (1 - β) * (α₀ - starRingEnd ℂ d)
              = (η + β * (1 - starRingEnd ℂ β) * starRingEnd ℂ d) -
                  (starRingEnd ℂ β * η + (1 - starRingEnd ℂ β) * starRingEnd ℂ d) := by
                dsimp only [η]; ring
            _ = 0 := sub_eq_zero.mpr hp
        have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
        have h1βc : 1 - starRingEnd ℂ β ≠ 0 := by
          have hconj : starRingEnd ℂ (1 - β) ≠ 0 := (map_ne_zero _).mpr h1β
          simpa only [map_sub, map_one] using hconj
        exact sub_eq_zero.mp (mul_left_cancel₀ (mul_ne_zero h1βc h1β)
          (by simpa only [mul_zero] using hfac))
  · rintro (rfl | rfl | rfl)
    · have hf0 : ∀ z, f z = 0 := fun z ↦ by simp [hf z]
      have hW0 : weightedComp f g hfg = 0 := by
        ext h z
        simp [hf0 z]
      rw [isNormalOp_iff, hW0, map_zero, mul_zero]
    · have hf_const : ∀ z, f z = fd := fun z ↦ by simp [hf z]
      have hg_id : ∀ z, g z = z := fun z ↦ by simp [hg z]
      have hW : weightedComp f g hfg = fd • ContinuousLinearMap.id ℂ FockSpace := by
        ext h z
        simp [hf_const z, hg_id z]
      rw [isNormalOp_iff, hW, map_smulₛₗ, ContinuousLinearMap.adjoint_id]
      ext h z
      simp [mul_left_comm]
    · rw [isNormalOp_iff]
      refine clm_eq_of_apply_fockKernel fun w ↦ ?_
      ext z
      rw [lemma4_b_mul_adjoint_fockKernel hfg hg hf' w z,
        lemma4_c_adjoint_mul_fockKernel hfg hg hf' w z]
      congr 2
      have hη : η = starRingEnd ℂ d * (1 - β) := by
        dsimp only [η]
      have hη_conj : starRingEnd ℂ η = d * (1 - starRingEnd ℂ β) := by
        rw [hη]
        simp
      have hη_norm : ((‖η‖ ^ 2 : ℝ) : ℂ) = ((‖1 - β‖ ^ 2 * ‖d‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← conj_mul_self η, ← conj_mul_self (1 - β), ← conj_mul_self d,
          hη, hη_conj]
        simp only [map_sub, map_one]
        ring
      rw [hη_norm, hη, hη_conj]
      ring

/-- Nondegenerate (`fd ≠ 0` and `β ≠ 1`) self-adjointness characterization for commuting
affine-exponential weighted composition operators. -/
theorem theorem4_selfAdjoint_iff_of_nondegenerate {f g : ℂ → ℂ} (hfg : IsWeightedCompSymbol f g)
    {fd β d α₀ : ℂ} (hfd : fd ≠ 0) (hβ : β ≠ 1) (hg : ∀ z, g z = β * z + (1 - β) * d)
    (hf : ∀ z, f z = fd * Complex.exp ((α₀ * (1 - β)) * (z - d))) :
    IsSelfAdjointOp (weightedComp f g hfg) ↔
      fd.im = 0 ∧ β.im = 0 ∧ α₀ = starRingEnd ℂ d := by
  rw [theorem4_selfAdjoint_iff hfg hg hf]
  simp [hfd, hβ]

/-- Nondegenerate (`fd ≠ 0` and `β ≠ 1`) normality characterization for commuting
affine-exponential weighted composition operators. -/
theorem theorem4_normal_iff_of_nondegenerate {f g : ℂ → ℂ} (hfg : IsWeightedCompSymbol f g)
    {fd β d α₀ : ℂ} (hfd : fd ≠ 0) (hβ : β ≠ 1) (hg : ∀ z, g z = β * z + (1 - β) * d)
    (hf : ∀ z, f z = fd * Complex.exp ((α₀ * (1 - β)) * (z - d))) :
    IsNormalOp (weightedComp f g hfg) ↔ α₀ = starRingEnd ℂ d := by
  rw [theorem4_normal_iff hfg hg hf]
  simp [hfd, hβ]

/-- Any bounded weighted composition operator `W_{f, g}` of the commuting affine-exponential form
commutes with `W_{ψ, φ}`. -/
theorem mem_commutant_of_affine_exp {ψ φ f g : ℂ → ℂ}
    (hψφ : IsWeightedCompSymbol ψ φ) (hfg : IsWeightedCompSymbol f g)
    {A B C D d α₀ fd β : ℂ} (hφ : ∀ z, φ z = A * z + B)
    (hψ : ∀ z, ψ z = C * Complex.exp (D * z)) (hA1 : A ≠ 1)
    (hd : d = B / (1 - A)) (hα₀ : α₀ = D / (1 - A))
    (hg : ∀ z, g z = β * z + (1 - β) * d)
    (hf : ∀ z, f z = fd * Complex.exp ((α₀ * (1 - β)) * (z - d))) :
    weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) := by
  rw [mem_commutant_iff]
  ext h z
  change weightedComp f g hfg (weightedComp ψ φ hψφ h) z =
    weightedComp ψ φ hψφ (weightedComp f g hfg h) z
  rw [Complex.fockWeightedComp_apply, Complex.fockWeightedComp_apply,
    Complex.fockWeightedComp_apply, Complex.fockWeightedComp_apply]
  have h1A : 1 - A ≠ 0 := sub_ne_zero.mpr hA1.symm
  have hcomp : φ (g z) = g (φ z) := by
    rw [hφ (g z), hg z, hg (φ z), hφ z, hd]
    field_simp [h1A]
    ring
  have hweight : f z * ψ (g z) = ψ z * f (φ z) := by
    rw [hf z, hψ (g z), hψ z, hf (φ z), hφ z, hg z, hd, hα₀]
    calc fd * Complex.exp (D / (1 - A) * (1 - β) * (z - B / (1 - A))) *
          (C * Complex.exp (D * (β * z + (1 - β) * (B / (1 - A)))))
        = (fd * C) *
            (Complex.exp (D / (1 - A) * (1 - β) * (z - B / (1 - A))) *
              Complex.exp (D * (β * z + (1 - β) * (B / (1 - A))))) := by ring
      _ = (C * fd) *
            Complex.exp (D / (1 - A) * (1 - β) * (z - B / (1 - A)) +
              D * (β * z + (1 - β) * (B / (1 - A)))) := by
            rw [mul_comm fd C, ← Complex.exp_add]
      _ = (C * fd) *
            Complex.exp (D * z + D / (1 - A) * (1 - β) * (A * z + B - B / (1 - A))) := by
            congr 2
            field_simp [h1A]
            ring
      _ = C * Complex.exp (D * z) *
            (fd * Complex.exp (D / (1 - A) * (1 - β) * (A * z + B - B / (1 - A)))) := by
            rw [Complex.exp_add]; ring
  rw [← mul_assoc, hweight, mul_assoc, hcomp]

/-- Commutation, self-adjointness, and normality characterization for a bounded weighted
composition operator `W_{f, g}` of affine-exponential form relative to an affine-exponential
operator `W_{ψ, φ}` whose composition symbol `φ(z) = A z + B` has unique fixed point
`d = B / (1 - A)`. -/
theorem theorem4_commuting_selfAdjoint_normal {ψ φ f g : ℂ → ℂ}
    (hψφ : IsWeightedCompSymbol ψ φ) {A B C D d α₀ fd β : ℂ}
    (hφ : ∀ z, φ z = A * z + B) (hψ : ∀ z, ψ z = C * Complex.exp (D * z)) (hA1 : A ≠ 1)
    (hd : d = B / (1 - A)) (hα₀ : α₀ = D / (1 - A))
    (hfg : IsWeightedCompSymbol f g) (hg : ∀ z, g z = β * z + (1 - β) * d)
    (hf : ∀ z, f z = fd * Complex.exp ((α₀ * (1 - β)) * (z - d))) :
    weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ∧
      (IsSelfAdjointOp (weightedComp f g hfg) ↔
        fd = 0 ∨ (fd.im = 0 ∧ β.im = 0 ∧ (β = 1 ∨ α₀ = starRingEnd ℂ d))) ∧
      (IsNormalOp (weightedComp f g hfg) ↔ fd = 0 ∨ β = 1 ∨ α₀ = starRingEnd ℂ d) :=
  ⟨mem_commutant_of_affine_exp hψφ hfg hφ hψ hA1 hd hα₀ hg hf,
    theorem4_selfAdjoint_iff hfg hg hf, theorem4_normal_iff hfg hg hf⟩

/-! ### 4. Repaired Example and Counterexamples for Source Discrepancies -/

/-- Repaired example of a non-self-adjoint, non-normal bounded weighted composition operator
`W_{f, g}` commuting with a $J_{a,b,c}$-complex symmetric weighted composition operator `W_{ψ, φ}`
on `FockSpace`. -/
theorem example1_repaired :
    let φ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z + 1
    let ψ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.exp ((Complex.I / 2) * z)
    let a : ℂ := (-3 + 4 * Complex.I) / 5
    let b : ℂ := (6 - 3 * Complex.I) / 5
    let c : ℂ := (Real.exp (-9 / 10 : ℝ) : ℂ)
    let g : ℂ → ℂ := fun z ↦ (Complex.I / 2) * z + (2 - Complex.I)
    let f : ℂ → ℂ := fun z ↦ 2 * Complex.exp ((1 / 2 + Complex.I) * (z - 2))
    ∃ (hp : IsConjParams a b c) (hψφ : IsWeightedCompSymbol ψ φ)
      (hfg : IsWeightedCompSymbol f g),
      IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ) ∧
      weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ∧
      ¬ IsSelfAdjointOp (weightedComp f g hfg) ∧
      ¬ IsNormalOp (weightedComp f g hfg) := by
  intro φ ψ a b c g f
  have ha_sq : ‖a‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [a]
    simp
    norm_num
  have ha_norm : ‖a‖ = 1 := by
    nlinarith [norm_nonneg a]
  have ha_conj : starRingEnd ℂ a = (-3 - 4 * Complex.I) / 5 := by
    dsimp [a]
    simp [map_ofNat]
    ring
  have hb_conj : starRingEnd ℂ b = (6 + 3 * Complex.I) / 5 := by
    dsimp [b]
    simp [map_ofNat]
  have hab : starRingEnd ℂ a * b + starRingEnd ℂ b = 0 := by
    rw [ha_conj, hb_conj]
    apply Complex.ext <;> dsimp [b] <;> simp <;> norm_num
  have hb_sq : ‖b‖ ^ 2 = 9 / 5 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [b]
    simp
    norm_num
  have hc_eq : ‖c‖ ^ 2 * Real.exp (1 * ‖b‖ ^ 2) = 1 := by
    have hc_norm : ‖c‖ = Real.exp (-9 / 10 : ℝ) := by
      dsimp [c]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hc_norm, hb_sq, ← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_add]
    norm_num
  have hp : IsConjParams a b c := ⟨ha_norm, hab, hc_eq⟩
  have hA : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hψφ : IsWeightedCompSymbol ψ φ :=
    Complex.isFockWeightedCompSymbol_affine_exp 1 (1 / 2) 1 (1 / 2) (Complex.I / 2) (Or.inl hA)
  have hβ_norm : ‖Complex.I / 2‖ < 1 := by
    rw [norm_div, Complex.norm_I]
    norm_num
  have hfg0 : IsWeightedCompSymbol
      (fun z ↦ (2 * Complex.exp (-2 * (1 / 2 + Complex.I))) *
        Complex.exp ((1 / 2 + Complex.I) * z)) g :=
    Complex.isFockWeightedCompSymbol_affine_exp 1 (Complex.I / 2) (2 - Complex.I)
      (2 * Complex.exp (-2 * (1 / 2 + Complex.I))) (1 / 2 + Complex.I) (Or.inl hβ_norm)
  have hfg : IsWeightedCompSymbol f g :=
    Complex.isFockWeightedCompSymbol_congr (fun z ↦ by
      dsimp [f]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      ring) (fun _ ↦ rfl) hfg0
  have hsymm : IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ) := by
    rw [theorem1_complexSymmetric_iff ⟨0, by simp [ψ]⟩ hψφ hp]
    refine ⟨1 / 2, 1, 1 / 2, Complex.I / 2, by norm_num, fun _ ↦ rfl, fun _ ↦ rfl, ?_, Or.inl hA⟩
    apply Complex.ext
    · dsimp [a, b]; simp; norm_num
    · dsimp [a, b]; simp; norm_num
  have hg_form : ∀ z, g z = (Complex.I / 2) * z + (1 - Complex.I / 2) * 2 := fun z ↦ by
    dsimp [g]; ring
  have hf_form : ∀ z, f z = 2 * Complex.exp ((Complex.I * (1 - Complex.I / 2)) * (z - 2)) :=
    fun z ↦ by
      dsimp [f]
      congr 2
      have hη_eq : Complex.I * (1 - Complex.I / 2) = 1 / 2 + Complex.I := by
        apply Complex.ext <;> simp
      rw [hη_eq]
  have hcomm : weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) :=
    mem_commutant_of_affine_exp hψφ hfg (fun _ ↦ rfl) (fun _ ↦ rfl) (by norm_num)
      (by norm_num) (by ring) hg_form hf_form
  have hαd : Complex.I ≠ starRingEnd ℂ (2 : ℂ) := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hnsa : ¬ IsSelfAdjointOp (weightedComp f g hfg) := by
    rw [theorem4_selfAdjoint_iff_of_nondegenerate hfg (by norm_num)
      (by intro h; have him := congrArg Complex.im h; simp at him) hg_form hf_form]
    rintro ⟨_, _, hbad⟩
    exact hαd hbad
  have hnn : ¬ IsNormalOp (weightedComp f g hfg) := by
    rw [theorem4_normal_iff_of_nondegenerate hfg (by norm_num)
      (by intro h; have him := congrArg Complex.im h; simp at him) hg_form hf_form]
    exact hαd
  exact ⟨hp, hψφ, hfg, hsymm, hcomm, hnsa, hnn⟩

/-- Counterexample showing that a nondegenerate commuting self-adjoint operator `W_{f, g}` need
not satisfy `d ∈ ℝ`, `α₀ ∈ ℝ`, or `d = α₀`: taking `d = I` and `α₀ = -I` yields a self-adjoint
commuting operator with `α₀ = conj d`. -/
theorem theorem4_part1_counterexample :
    ∃ (a b c : ℂ) (hp : IsConjParams a b c) (ψ φ f g : ℂ → ℂ)
      (hψφ : IsWeightedCompSymbol ψ φ) (hfg : IsWeightedCompSymbol f g)
      (A B C D d α₀ fd β : ℂ),
      (∀ z, φ z = A * z + B) ∧ (∀ z, ψ z = C * Complex.exp (D * z)) ∧ A ≠ 1 ∧
      d = B / (1 - A) ∧ α₀ = D / (1 - A) ∧
      fd ≠ 0 ∧ β ≠ 1 ∧
      (∀ z, g z = β * z + (1 - β) * d) ∧
      (∀ z, f z = fd * Complex.exp ((α₀ * (1 - β)) * (z - d))) ∧
      IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ) ∧
      weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ∧
      IsSelfAdjointOp (weightedComp f g hfg) ∧
      d.im ≠ 0 ∧ α₀.im ≠ 0 ∧ d ≠ α₀ := by
  have hp : IsConjParams (-1) 0 1 := ⟨by simp, by simp, by simp⟩
  let A : ℂ := 1 / 2
  let B : ℂ := Complex.I / 2
  let C : ℂ := 1
  let D : ℂ := -Complex.I / 2
  let d : ℂ := Complex.I
  let α₀ : ℂ := -Complex.I
  let fd : ℂ := 1
  let β : ℂ := 1 / 2
  let φ : ℂ → ℂ := fun z ↦ A * z + B
  let ψ : ℂ → ℂ := fun z ↦ C * Complex.exp (D * z)
  let g : ℂ → ℂ := fun z ↦ β * z + (1 - β) * d
  let f : ℂ → ℂ := fun z ↦ fd * Complex.exp ((α₀ * (1 - β)) * (z - d))
  have hA : ‖A‖ < 1 := by dsimp [A]; norm_num
  have hβ : ‖β‖ < 1 := by dsimp [β]; norm_num
  have hψφ : IsWeightedCompSymbol ψ φ :=
    Complex.isFockWeightedCompSymbol_affine_exp 1 A B C D (Or.inl hA)
  have hfg0 : IsWeightedCompSymbol
      (fun z ↦ (fd * Complex.exp (-(α₀ * (1 - β) * d))) *
        Complex.exp ((α₀ * (1 - β)) * z)) g :=
    Complex.isFockWeightedCompSymbol_affine_exp 1 β ((1 - β) * d)
      (fd * Complex.exp (-(α₀ * (1 - β) * d))) (α₀ * (1 - β)) (Or.inl hβ)
  have hfg : IsWeightedCompSymbol f g :=
    Complex.isFockWeightedCompSymbol_congr (fun z ↦ by
      dsimp [f]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      ring) (fun _ ↦ rfl) hfg0
  have hA1 : A ≠ 1 := by dsimp [A]; norm_num
  have hd : d = B / (1 - A) := by dsimp [d, B, A]; ring
  have hα₀ : α₀ = D / (1 - A) := by dsimp [α₀, D, A]; ring
  have hsymm : IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ) := by
    rw [theorem1_complexSymmetric_iff ⟨0, by simp [ψ, C]⟩ hψφ hp]
    refine ⟨A, B, C, D, by dsimp [C]; norm_num, fun _ ↦ rfl, fun _ ↦ rfl, ?_, Or.inl hA⟩
    dsimp [D, B, A]
    ring
  have hcomm : weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) :=
    mem_commutant_of_affine_exp hψφ hfg (fun _ ↦ rfl) (fun _ ↦ rfl) hA1 hd hα₀
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hsa : IsSelfAdjointOp (weightedComp f g hfg) := by
    rw [theorem4_selfAdjoint_iff hfg (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact Or.inr ⟨by simp [fd], by simp [β], Or.inr (by simp [α₀, d])⟩
  refine ⟨-1, 0, 1, hp, ψ, φ, f, g, hψφ, hfg, A, B, C, D, d, α₀, fd, β,
    fun _ ↦ rfl, fun _ ↦ rfl, hA1, hd, hα₀, by dsimp [fd]; norm_num, by dsimp [β]; norm_num,
    fun _ ↦ rfl, fun _ ↦ rfl, hsymm, hcomm, hsa, ?_, ?_, ?_⟩
  · simp [d]
  · simp [α₀]
  · intro h
    have him := congrArg Complex.im h
    simp [d, α₀] at him
    norm_num at him

/-- Counterexample showing that the degenerate branch `β = 1` produces a self-adjoint and normal
commuting operator `W_{f, g}` even when `α₀ ≠ conj d`. -/
theorem theorem4_part2_counterexample :
    ∃ (a b c : ℂ) (hp : IsConjParams a b c) (ψ φ f g : ℂ → ℂ)
      (hψφ : IsWeightedCompSymbol ψ φ) (hfg : IsWeightedCompSymbol f g)
      (A B C D d α₀ fd β : ℂ),
      (∀ z, φ z = A * z + B) ∧ (∀ z, ψ z = C * Complex.exp (D * z)) ∧ A ≠ 1 ∧
      d = B / (1 - A) ∧ α₀ = D / (1 - A) ∧
      fd ≠ 0 ∧ β = 1 ∧
      (∀ z, g z = β * z + (1 - β) * d) ∧
      (∀ z, f z = fd * Complex.exp ((α₀ * (1 - β)) * (z - d))) ∧
      IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ) ∧
      weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ∧
      IsSelfAdjointOp (weightedComp f g hfg) ∧
      IsNormalOp (weightedComp f g hfg) ∧
      α₀ ≠ starRingEnd ℂ d := by
  have hp : IsConjParams (-1) 0 1 := ⟨by simp, by simp, by simp⟩
  let A : ℂ := 1 / 2
  let B : ℂ := 1
  let C : ℂ := 1
  let D : ℂ := -1
  let d : ℂ := 2
  let α₀ : ℂ := -2
  let fd : ℂ := 1
  let β : ℂ := 1
  let φ : ℂ → ℂ := fun z ↦ A * z + B
  let ψ : ℂ → ℂ := fun z ↦ C * Complex.exp (D * z)
  let g : ℂ → ℂ := fun z ↦ β * z + (1 - β) * d
  let f : ℂ → ℂ := fun z ↦ fd * Complex.exp ((α₀ * (1 - β)) * (z - d))
  have hA : ‖A‖ < 1 := by dsimp [A]; norm_num
  have hψφ : IsWeightedCompSymbol ψ φ :=
    Complex.isFockWeightedCompSymbol_affine_exp 1 A B C D (Or.inl hA)
  have hfg0 : IsWeightedCompSymbol (fun _ ↦ (1 : ℂ)) id :=
    Complex.isFockWeightedCompSymbol_id 1
  have hfg : IsWeightedCompSymbol f g :=
    Complex.isFockWeightedCompSymbol_congr (fun z ↦ by simp [f, fd, β])
      (fun z ↦ by simp [g, β]) hfg0
  have hA1 : A ≠ 1 := by dsimp [A]; norm_num
  have hd : d = B / (1 - A) := by dsimp [d, B, A]; norm_num
  have hα₀ : α₀ = D / (1 - A) := by dsimp [α₀, D, A]; norm_num
  have hsymm : IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ) := by
    rw [theorem1_complexSymmetric_iff ⟨0, by simp [ψ, C]⟩ hψφ hp]
    refine ⟨A, B, C, D, by dsimp [C]; norm_num, fun _ ↦ rfl, fun _ ↦ rfl, ?_, Or.inl hA⟩
    dsimp [D, B, A]; ring
  have hcomm : weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) :=
    mem_commutant_of_affine_exp hψφ hfg (fun _ ↦ rfl) (fun _ ↦ rfl) hA1 hd hα₀
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hsa : IsSelfAdjointOp (weightedComp f g hfg) := by
    rw [theorem4_selfAdjoint_iff hfg (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact Or.inr ⟨by simp [fd], by simp [β], Or.inl rfl⟩
  have hnorm : IsNormalOp (weightedComp f g hfg) := by
    rw [theorem4_normal_iff hfg (fun _ ↦ rfl) (fun _ ↦ rfl)]
    exact Or.inr (Or.inl rfl)
  refine ⟨-1, 0, 1, hp, ψ, φ, f, g, hψφ, hfg, A, B, C, D, d, α₀, fd, β,
    fun _ ↦ rfl, fun _ ↦ rfl, hA1, hd, hα₀, by dsimp [fd]; norm_num, rfl,
    fun _ ↦ rfl, fun _ ↦ rfl, hsymm, hcomm, hsa, hnorm, ?_⟩
  intro h
  have hre := congrArg Complex.re h
  simp [α₀, d] at hre
  norm_num at hre

/-- Verification of the parameter discrepancies in the original example: `(a, b, c) = (0, I, 1/2)`
is not an admissible conjugation tuple, and `g(z) = I z + (1 - I) * 2`,
`f(z) = 2 exp ((-1 - I) (z - 2))` does not induce a bounded weighted composition operator on
`FockSpace`. -/
theorem example1_source_discrepancies :
    ¬ IsConjParams 0 Complex.I (1 / 2) ∧
      ¬ IsWeightedCompSymbol
        (fun z ↦ 2 * Complex.exp ((-1 - Complex.I) * (z - 2)))
        (fun z ↦ Complex.I * z + (1 - Complex.I) * 2) := by
  constructor
  · intro h
    have h0 := h.1
    norm_num at h0
  · intro hbad
    let C' : ℂ := 2 * Complex.exp (-2 * (-1 - Complex.I))
    have hC' : C' ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    have hbad' : IsWeightedCompSymbol
        (fun z ↦ C' * Complex.exp ((-1 - Complex.I) * z))
        (fun z ↦ Complex.I * z + (1 - Complex.I) * 2) :=
      Complex.isFockWeightedCompSymbol_congr (fun z ↦ by
        dsimp [C']
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        ring) (fun _ ↦ rfl) hbad
    have hc := (Complex.isFockWeightedCompSymbol_affine_exp_iff (α := 1) hC').mp hbad'
    rcases hc with hlt | ⟨_, hE⟩
    · simp at hlt
    · simp only [Complex.ofReal_one, one_mul, map_mul, map_sub, map_one, Complex.conj_I,
        Complex.conj_ofNat] at hE
      have hre := congrArg Complex.re hE
      simp [Complex.mul_re] at hre
      norm_num at hre

end Papers.arxiv_2606_25544
