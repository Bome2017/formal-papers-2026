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

/-!
# Counterexamples to Source Discrepancies on Bargmann–Fock Weighted Composition Operators

Formalizes compiling counterexamples on genuine `FockSpace` (`Complex.BargmannFockSpace 1`)
weighted composition operators for the mathematical discrepancies in Aakriti Sharma,
*Commutants of complex symmetric weighted composition operators on Fock space*
(`arXiv:2606.25544`, 2026), strictly before `\end{document}` in
`main.tex`. (See also `def2_norm_adjoint_not_normal` in
`Papers.arxiv_2606_25544.Basic`.)

## Main declarations

- `Papers.arxiv_2606_25544.erratum_lemma1_commutant_without_composition`: commuting bounded
  operators `W_{f,g}` and `W_{ψ,φ}` with nonzero weights whose composition symbols satisfy
  `φ ∘ g ≠ g ∘ φ`.
- `Papers.arxiv_2606_25544.erratum_theorem3_sign_forward`,
  `Papers.arxiv_2606_25544.erratum_theorem3_sign_backward`: forward and backward counterexamples
  to the printed exponent sign $\eta = \alpha(\beta - 1)$ versus the correct sign
  $\eta = \alpha(1 - \beta)$.
- `Papers.arxiv_2606_25544.erratum_theorem3_unbounded`: affine-exponential symbols of the
  commuting form with $|\beta| > 1$ failing boundedness on `FockSpace`.
- `Papers.arxiv_2606_25544.erratum_theorem3_root_of_unity`: bounded commuting weighted
  composition operator `W_{f,g}` for the root-of-unity symbol $\varphi(z) = -z + 2$ ($A = -1$)
  whose weight fails to have exponential-affine form.
- `Papers.arxiv_2606_25544.erratum_theorem4_selfAdjoint_nonreal`: commuting self-adjoint
  `W_{f,g}` with non-real $d = i \neq \alpha_0 = -i$.
- `Papers.arxiv_2606_25544.erratum_theorem4_normal_degenerate`,
  `Papers.arxiv_2606_25544.erratum_theorem4_normal_unbounded`: commuting normal `W_{f,g}` with
  $\beta = 1$ and $\alpha_0 \neq \overline{d}$, and unbounded symbols with $\alpha_0 = \overline{d}$
  and $|\beta| > 1$.
- `Papers.arxiv_2606_25544.erratum_example1_invalid_params`,
  `Papers.arxiv_2606_25544.erratum_example1_unbounded_not_commuting`: invalid conjugation
  parameters `(0, i, 1/2)` and unbounded, non-commuting symbols.

## Source correspondence

From `main.tex` (`arXiv:2606.25544`, before `\end{document}`):

- Section 3, Lemma 1: `erratum_lemma1_commutant_without_composition`.
- Section 3, Theorem 3 and equation `(3.1)`:
  `erratum_theorem3_sign_forward`, `erratum_theorem3_sign_backward`,
  `erratum_theorem3_unbounded`, `erratum_theorem3_root_of_unity`.
- Section 4, Theorem 4: `erratum_theorem4_selfAdjoint_nonreal`,
  `erratum_theorem4_normal_degenerate`, `erratum_theorem4_normal_unbounded`.
- Section 4, Example 1: `erratum_example1_invalid_params`,
  `erratum_example1_unbounded_not_commuting`.

## Formalization Notes

All declarations in this module witness mathematical discrepancies in `arXiv:2606.25544` on
genuine `FockSpace` symbols and operators satisfying every standing and local assumption of the
corresponding source statement.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2606_25544

open MeasureTheory InnerProductSpace
open scoped ComplexConjugate

private local instance instFactZeroLtOneErrata : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### Private Helpers -/

private lemma isWeightedCompSymbol_sub_const (d c : ℂ) :
    IsWeightedCompSymbol (fun z : ℂ ↦ z - d) (fun _ : ℂ ↦ c) := by
  refine ⟨by fun_prop, by fun_prop, fun h ↦ ?_⟩
  have hu : MemLp (fun z : ℂ ↦ (z - d) ^ 1 * Complex.exp ((1 : ℂ) * 0 * z)) 2
      (Complex.gaussianPlanarMeasure 1) :=
    (Complex.isExponentialType1_sub_pow_mul_exp 1 d 0 1).memLp_gaussianPlanarMeasure zero_lt_one
  have heq : (fun z : ℂ ↦ (z - d) * h c) =
      fun z : ℂ ↦ h c * ((z - d) ^ 1 * Complex.exp ((1 : ℂ) * 0 * z)) := by
    ext z
    simp [mul_comm]
  rw [heq]
  exact hu.const_mul (h c)

private lemma isWeightedCompSymbol_and_isCSymmetric_affine_exp
    {a b c A B C D : ℂ} (hp : IsConjParams a b c) (hC : C ≠ 0)
    (hD : D = a * B - b * A + b)
    (hA : ‖A‖ < 1 ∨ (‖A‖ = 1 ∧ D + A * starRingEnd ℂ B = 0))
    (ψ φ : ℂ → ℂ) (hφ : ∀ z, φ z = A * z + B)
    (hψ : ∀ z, ψ z = C * Complex.exp (D * z)) :
    ∃ hψφ : IsWeightedCompSymbol ψ φ,
      (∃ z₀, ψ z₀ ≠ 0) ∧ IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ) := by
  have hAff : ‖A‖ < 1 ∨ (‖A‖ = 1 ∧ D + ((1 : ℝ) : ℂ) * A * conj B = 0) := by
    simpa only [Complex.ofReal_one, one_mul] using hA
  have hψφ0 := Complex.isFockWeightedCompSymbol_affine_exp 1 A B C D hAff
  have hψφ : IsWeightedCompSymbol ψ φ :=
    Complex.isFockWeightedCompSymbol_congr (fun z ↦ (hψ z).symm) (fun z ↦ (hφ z).symm) hψφ0
  have hψne : ∃ z₀, ψ z₀ ≠ 0 := ⟨0, by rw [hψ]; exact mul_ne_zero hC (Complex.exp_ne_zero _)⟩
  have hsymm : IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ) :=
    (theorem1_complexSymmetric_iff hψne hψφ hp).mpr ⟨A, B, C, D, hC, hφ, hψ, hD, hA⟩
  exact ⟨hψφ, hψne, hsymm⟩

private lemma mem_commutant_weightedComp_of_symbol_eq {ψ φ f g : ℂ → ℂ}
    (hψφ : IsWeightedCompSymbol ψ φ) (hfg : IsWeightedCompSymbol f g)
    (h1 : ∀ z, f z * ψ (g z) = ψ z * f (φ z)) (h2 : ∀ z, φ (g z) = g (φ z)) :
    weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) := by
  rw [mem_commutant_iff]
  ext h z
  change Complex.fockWeightedComp 1 f g hfg (Complex.fockWeightedComp 1 ψ φ hψφ h) z =
    Complex.fockWeightedComp 1 ψ φ hψφ (Complex.fockWeightedComp 1 f g hfg h) z
  simp only [Complex.fockWeightedComp_apply]
  rw [← mul_assoc, h1 z, h2 z, mul_assoc]

private lemma existsUnique_fixedPoint_affine {φ : ℂ → ℂ} (A B : ℂ)
    (hφ : ∀ z, φ z = A * z + B) (hA : A ≠ 1) :
    ∃! d : ℂ, φ d = d := by
  have h1A : 1 - A ≠ 0 := sub_ne_zero.mpr hA.symm
  refine ⟨B / (1 - A), ?_, fun w hw ↦ ?_⟩
  · dsimp only
    rw [hφ]
    field_simp [h1A]
    ring
  · dsimp only at hw
    rw [hφ] at hw
    have hmul : (1 - A) * w = B := by linear_combination -hw
    calc w = ((1 - A) * w) / (1 - A) := (mul_div_cancel_left₀ w h1A).symm
      _ = B / (1 - A) := by rw [hmul]

private lemma isSelfAdjointOp_of_adjoint_fockKernel_eq {T : FockSpace →L[ℂ] FockSpace}
    (hkern : ∀ w : ℂ, T.adjoint (fockKernel w) = T (fockKernel w)) :
    IsSelfAdjointOp T := by
  rw [isSelfAdjointOp_iff]
  ext h z
  calc T h z = ⟪fockKernel z, T h⟫_ℂ := (Complex.inner_fockKernel_left z (T h)).symm
    _ = ⟪T.adjoint (fockKernel z), h⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left T _ _).symm
    _ = ⟪T (fockKernel z), h⟫_ℂ := by rw [hkern z]
    _ = ⟪fockKernel z, T.adjoint h⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right T _ _).symm
    _ = T.adjoint h z := Complex.inner_fockKernel_left z (T.adjoint h)

/-! ### 1. Commutant Without Commuting Composition Symbols -/

/-- Counterexample showing that two bounded weighted composition operators `W_{f,g}` and
`W_{ψ,φ}` with nonzero weights `f` and `ψ` can commute while `φ ∘ g ≠ g ∘ φ`. -/
theorem erratum_lemma1_commutant_without_composition :
    let ψ : ℂ → ℂ := fun z ↦ z - 1
    let φ : ℂ → ℂ := fun _ ↦ 0
    let f : ℂ → ℂ := fun z ↦ z
    let g : ℂ → ℂ := fun _ ↦ 1
    ∃ (hψφ : IsWeightedCompSymbol ψ φ) (hfg : IsWeightedCompSymbol f g),
      (∃ z₀, f z₀ ≠ 0) ∧ (∃ z₁, ψ z₁ ≠ 0) ∧
        weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ∧
        ¬ (∀ z, φ (g z) = g (φ z)) := by
  intro ψ φ f g
  have hψφ : IsWeightedCompSymbol ψ φ := isWeightedCompSymbol_sub_const 1 0
  have hfg0 : IsWeightedCompSymbol (fun z ↦ z - 0) g := isWeightedCompSymbol_sub_const 0 1
  have hfg : IsWeightedCompSymbol f g :=
    Complex.isFockWeightedCompSymbol_congr (fun z ↦ by simp [f]) (fun _ ↦ rfl) hfg0
  refine ⟨hψφ, hfg, ⟨1, one_ne_zero⟩, ⟨0, by simp [ψ]⟩, ?_, fun hcomp ↦ ?_⟩
  · rw [mem_commutant_iff]
    ext h z
    change Complex.fockWeightedComp 1 f g hfg (Complex.fockWeightedComp 1 ψ φ hψφ h) z =
      Complex.fockWeightedComp 1 ψ φ hψφ (Complex.fockWeightedComp 1 f g hfg h) z
    simp [Complex.fockWeightedComp_apply, ψ, φ, f, g]
  · have h0 := hcomp 0
    simp [φ, g] at h0

/-! ### 2. Commutant Characterization: Sign, Unboundedness, and Root-of-Unity Counterexamples -/

/-- Forward counterexample to the exponent sign `η = α₀ * (β - 1)`: with `a = 1, b = 0, c = 1`,
`φ(z) = (1/2) * z + 1`, `ψ(z) = exp z`, `g(z) = 2`, and `f(z) = exp (2 * (z - 2))`, `W_{f,g}`
is bounded and commutes with the `J_{1,0,1}`-symmetric operator `W_{ψ,φ}`, yet `f` fails the
formula `f(z) = f(d) * exp ((α₀ * (β - 1)) * (z - d))`. -/
theorem erratum_theorem3_sign_forward :
    let φ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z + 1
    let ψ : ℂ → ℂ := fun z ↦ Complex.exp z
    let d : ℂ := 2
    let α₀ : ℂ := 2
    let β : ℂ := 0
    let g : ℂ → ℂ := fun _ ↦ 2
    let f : ℂ → ℂ := fun z ↦ Complex.exp (2 * (z - 2))
    ∃ (hψφ : IsWeightedCompSymbol ψ φ) (hfg : IsWeightedCompSymbol f g),
      (∃ z₀, ψ z₀ ≠ 0) ∧ (∃ z₁, f z₁ ≠ 0) ∧
        IsCSymmetric (conjJ isConjParams_std) (weightedComp ψ φ hψφ) ∧
        (∃! w, φ w = w) ∧ φ d = d ∧
        d = 1 / (1 - (1 / 2 : ℂ)) ∧ α₀ = 1 / (1 - (1 / 2 : ℂ)) ∧
        weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ∧
        (∀ z, g z = β * z + (1 - β) * d) ∧
        f 3 ≠ f d * Complex.exp ((α₀ * (β - 1)) * (3 - d)) ∧
        ¬ ∃ β' : ℂ, (∀ z, g z = β' * z + (1 - β') * d) ∧
          (∀ z, f z = f d * Complex.exp ((α₀ * (β' - 1)) * (z - d))) := by
  intro φ ψ d α₀ β g f
  obtain ⟨hψφ, hψne, hsymm⟩ := isWeightedCompSymbol_and_isCSymmetric_affine_exp
    (A := 1 / 2) (B := 1) (C := 1) (D := 1) isConjParams_std one_ne_zero (by norm_num)
    (Or.inl (by norm_num)) ψ φ (fun _ ↦ rfl) (fun z ↦ by simp [ψ])
  have h0 : ‖(0 : ℂ)‖ < 1 := by norm_num
  have hfg0 : IsWeightedCompSymbol (fun z ↦ Complex.exp (-4) * Complex.exp (2 * z))
      (fun z ↦ (0 : ℂ) * z + 2) :=
    Complex.isFockWeightedCompSymbol_affine_exp 1 0 2 (Complex.exp (-4)) 2 (Or.inl h0)
  have hfg : IsWeightedCompSymbol f g :=
    Complex.isFockWeightedCompSymbol_congr
      (fun z ↦ by dsimp only [f]; rw [← Complex.exp_add]; congr 1; ring)
      (fun z ↦ by simp [g]) hfg0
  have hcomm : weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) := by
    refine mem_commutant_weightedComp_of_symbol_eq hψφ hfg (fun z ↦ ?_) (fun z ↦ ?_)
    · dsimp only [f, ψ, g, φ]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    · dsimp only [φ, g]
      norm_num
  have hlit : f 3 ≠ f d * Complex.exp ((α₀ * (β - 1)) * (3 - d)) := by
    intro heq
    have hre := Real.exp_injective (by
      simpa [f, d, α₀, β, Complex.norm_exp] using congrArg norm heq)
    norm_num at hre
  have hno : ¬ ∃ β' : ℂ, (∀ z, g z = β' * z + (1 - β') * d) ∧
      (∀ z, f z = f d * Complex.exp ((α₀ * (β' - 1)) * (z - d))) := by
    rintro ⟨β', hg', hf'⟩
    have hg3 := hg' 3
    have hβ0 : β' = 0 := by
      dsimp only [g, d] at hg3
      linear_combination -hg3
    have hf3 := hf' 3
    rw [hβ0] at hf3
    exact hlit hf3
  refine ⟨hψφ, hfg, hψne, ⟨0, Complex.exp_ne_zero _⟩, hsymm,
    existsUnique_fixedPoint_affine (1 / 2) 1 (fun _ ↦ rfl) (by norm_num),
    by dsimp [φ, d]; norm_num, by dsimp [d]; norm_num, by dsimp [α₀]; norm_num, hcomm,
    fun _ ↦ by dsimp [g, β, d]; ring, hlit, hno⟩

/-- Backward counterexample to the exponent sign `η = α₀ * (β - 1)`: with `a = 1, b = 0, c = 1`,
`φ(z) = (1/2) * z + 1`, `ψ(z) = exp z`, `g(z) = 2`, and `f'(z) = exp (-2 * (z - 2))`, the pair
`(f', g)` satisfies the literal exponential-affine formula with `η = α₀ * (β - 1) = -2`, yet
`W_{f',g}` does not commute with `W_{ψ,φ}`. -/
theorem erratum_theorem3_sign_backward :
    let φ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z + 1
    let ψ : ℂ → ℂ := fun z ↦ Complex.exp z
    let d : ℂ := 2
    let α₀ : ℂ := 2
    let β : ℂ := 0
    let η : ℂ := α₀ * (β - 1)
    let g : ℂ → ℂ := fun _ ↦ 2
    let f' : ℂ → ℂ := fun z ↦ Complex.exp (η * (z - d))
    ∃ (hψφ : IsWeightedCompSymbol ψ φ) (hf'g : IsWeightedCompSymbol f' g),
      (∃ z₀, ψ z₀ ≠ 0) ∧ (∃ z₁, f' z₁ ≠ 0) ∧
        IsCSymmetric (conjJ isConjParams_std) (weightedComp ψ φ hψφ) ∧
        (∃! w, φ w = w) ∧ φ d = d ∧
        d = 1 / (1 - (1 / 2 : ℂ)) ∧ α₀ = 1 / (1 - (1 / 2 : ℂ)) ∧
        (∀ z, g z = β * z + (1 - β) * d) ∧
        (∀ z, f' z = f' d * Complex.exp (η * (z - d))) ∧
        weightedComp f' g hf'g ∉ commutant (weightedComp ψ φ hψφ) := by
  intro φ ψ d α₀ β η g f'
  obtain ⟨hψφ, hψne, hsymm⟩ := isWeightedCompSymbol_and_isCSymmetric_affine_exp
    (A := 1 / 2) (B := 1) (C := 1) (D := 1) isConjParams_std one_ne_zero (by norm_num)
    (Or.inl (by norm_num)) ψ φ (fun _ ↦ rfl) (fun z ↦ by simp [ψ])
  have h0 : ‖(0 : ℂ)‖ < 1 := by norm_num
  have hf'g0 : IsWeightedCompSymbol (fun z ↦ Complex.exp (-(η * d)) * Complex.exp (η * z))
      (fun z ↦ (0 : ℂ) * z + 2) :=
    Complex.isFockWeightedCompSymbol_affine_exp 1 0 2 (Complex.exp (-(η * d))) η (Or.inl h0)
  have hf'g : IsWeightedCompSymbol f' g :=
    Complex.isFockWeightedCompSymbol_congr
      (fun z ↦ by dsimp only [f']; rw [← Complex.exp_add]; congr 1; ring)
      (fun z ↦ by simp [g]) hf'g0
  have hnot : weightedComp f' g hf'g ∉ commutant (weightedComp ψ φ hψφ) := by
    intro hmem
    rw [mem_commutant_iff] at hmem
    have h00 := congrArg (fun T : FockSpace →L[ℂ] FockSpace ↦ T (fockKernel 0) 0) hmem
    change Complex.fockWeightedComp 1 f' g hf'g
        (Complex.fockWeightedComp 1 ψ φ hψφ (Complex.fockKernel 1 0)) 0 =
      Complex.fockWeightedComp 1 ψ φ hψφ
        (Complex.fockWeightedComp 1 f' g hf'g (Complex.fockKernel 1 0)) 0 at h00
    simp only [Complex.fockWeightedComp_apply, Complex.fockKernel_apply,
      map_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h00
    have hre := Real.exp_injective (by
      simpa [f', ψ, g, φ, d, α₀, β, η, Complex.norm_exp, ← Complex.exp_add] using
        congrArg norm h00)
    norm_num at hre
  refine ⟨hψφ, hf'g, hψne, ⟨0, Complex.exp_ne_zero _⟩, hsymm,
    existsUnique_fixedPoint_affine (1 / 2) 1 (fun _ ↦ rfl) (by norm_num),
    by dsimp [φ, d]; norm_num, by dsimp [d]; norm_num, by dsimp [α₀]; norm_num,
    fun _ ↦ by dsimp [g, β, d]; ring, fun z ↦ by dsimp only [f', d]; simp, hnot⟩

/-- Converse counterexample showing that symbols `f, g` of the exponential-affine form with
`|β| > 1` need not induce a bounded weighted composition operator on `FockSpace`, even when
`α₀ = 0` so both exponent conventions agree. -/
theorem erratum_theorem3_unbounded :
    let φ : ℂ → ℂ := fun _ ↦ 0
    let ψ : ℂ → ℂ := fun _ ↦ 1
    let d : ℂ := 0
    let α₀ : ℂ := 0
    let β : ℂ := 2
    let g : ℂ → ℂ := fun z ↦ 2 * z
    let f : ℂ → ℂ := fun _ ↦ 1
    ∃ hψφ : IsWeightedCompSymbol ψ φ,
      (∃ z₀, ψ z₀ ≠ 0) ∧ (∃ z₁, f z₁ ≠ 0) ∧
        Differentiable ℂ f ∧ Differentiable ℂ g ∧
        IsCSymmetric (conjJ isConjParams_std) (weightedComp ψ φ hψφ) ∧
        (∃! w, φ w = w) ∧ φ d = d ∧
        d = 0 / (1 - (0 : ℂ)) ∧ α₀ = 0 / (1 - (0 : ℂ)) ∧
        (∀ z, g z = β * z + (1 - β) * d) ∧
        (∀ z, f z = f d * Complex.exp ((α₀ * (β - 1)) * (z - d))) ∧
        (∀ z, f z = f d * Complex.exp ((α₀ * (1 - β)) * (z - d))) ∧
        ¬ IsWeightedCompSymbol f g := by
  intro φ ψ d α₀ β g f
  obtain ⟨hψφ, hψne, hsymm⟩ := isWeightedCompSymbol_and_isCSymmetric_affine_exp
    (A := 0) (B := 0) (C := 1) (D := 0) isConjParams_std one_ne_zero (by norm_num)
    (Or.inl (by norm_num)) ψ φ (fun z ↦ by simp [φ]) (fun z ↦ by simp [ψ])
  have hnot : ¬ IsWeightedCompSymbol f g := by
    intro hfg
    have hfg' : IsWeightedCompSymbol (fun z ↦ 1 * Complex.exp (0 * z))
        (fun z ↦ (2 : ℂ) * z + 0) :=
      Complex.isFockWeightedCompSymbol_congr (fun z ↦ by simp [f]) (fun z ↦ by simp [g]) hfg
    have hc := (Complex.isFockWeightedCompSymbol_affine_exp_iff (α := 1) one_ne_zero).mp hfg'
    norm_num at hc
  refine ⟨hψφ, hψne, ⟨0, one_ne_zero⟩, by fun_prop, by fun_prop, hsymm,
    existsUnique_fixedPoint_affine 0 0 (fun z ↦ by simp [φ]) zero_ne_one, by simp [φ, d],
    by simp [d], by simp [α₀], fun _ ↦ by dsimp [g, β, d]; ring,
    fun _ ↦ by simp [f, α₀], fun _ ↦ by simp [f, α₀], hnot⟩

/-- Forward counterexample in the root-of-unity case: for `a = 1, b = 0, c = 1`, `φ(z) = -z + 2`,
and `ψ(z) = exp (2 * z)` (so `A = -1`, `φ` has unique fixed point `d = 1`, and `W_{ψ,φ}` is
`J_{1,0,1}`-symmetric), the bounded operator `W_{f,g}` with `g(z) = (1/2) * z + 1/2` and
`f(z) = (1 + (z - 1) ^ 2) * exp ((1/2) * (z - 1))` commutes with `W_{ψ,φ}`, yet `f` is not of
exponential-affine form `f(d) * exp (η * (z - d))` for any `β, η : ℂ`. -/
theorem erratum_theorem3_root_of_unity :
    let φ : ℂ → ℂ := fun z ↦ -z + 2
    let ψ : ℂ → ℂ := fun z ↦ Complex.exp (2 * z)
    let d : ℂ := 1
    let α₀ : ℂ := 1
    let g : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z + 1 / 2
    let f : ℂ → ℂ := fun z ↦ (1 + (z - 1) ^ 2) * Complex.exp ((1 / 2 : ℂ) * (z - 1))
    ∃ (hψφ : IsWeightedCompSymbol ψ φ) (hfg : IsWeightedCompSymbol f g),
      (∃ z₀, ψ z₀ ≠ 0) ∧ (∃ z₁, f z₁ ≠ 0) ∧
        IsCSymmetric (conjJ isConjParams_std) (weightedComp ψ φ hψφ) ∧
        (∃! w, φ w = w) ∧ φ d = d ∧
        d = 2 / (1 - (-1 : ℂ)) ∧ α₀ = 2 / (1 - (-1 : ℂ)) ∧
        weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ∧
        ¬ ∃ β η : ℂ, (∀ z, g z = β * z + (1 - β) * d) ∧
          (∀ z, f z = f d * Complex.exp (η * (z - d))) := by
  intro φ ψ d α₀ g f
  have hcond : ‖(-1 : ℂ)‖ = 1 ∧ (2 : ℂ) + (-1) * starRingEnd ℂ 2 = 0 := by
    refine ⟨by norm_num, ?_⟩
    simp only [Complex.conj_ofNat]
    norm_num
  obtain ⟨hψφ, hψne, hsymm⟩ := isWeightedCompSymbol_and_isCSymmetric_affine_exp
    (A := -1) (B := 2) (C := 1) (D := 2) isConjParams_std one_ne_zero (by norm_num)
    (Or.inr hcond) ψ φ (fun z ↦ by dsimp only [φ]; ring) (fun z ↦ by simp [ψ])
  have hfg : IsWeightedCompSymbol f g := by
    refine ⟨by fun_prop, by fun_prop, fun h ↦ ?_⟩
    have hsym0 : Complex.IsFockSymbol
        (fun z : ℂ ↦ (z - 1) ^ 0 * Complex.exp ((1 : ℂ) * (1 / 2 : ℂ) * z)) :=
      (Complex.isExponentialType1_sub_pow_mul_exp 1 1 (1 / 2) 0).isFockSymbol
    have hsym2 : Complex.IsFockSymbol
        (fun z : ℂ ↦ (z - 1) ^ 2 * Complex.exp ((1 : ℂ) * (1 / 2 : ℂ) * z)) :=
      (Complex.isExponentialType1_sub_pow_mul_exp 1 1 (1 / 2) 2).isFockSymbol
    have hsymf : Complex.IsFockSymbol f := by
      have heq : f = Complex.exp (-(1 / 2 : ℂ)) •
          ((fun z : ℂ ↦ (z - 1) ^ 0 * Complex.exp ((1 : ℂ) * (1 / 2 : ℂ) * z)) +
            fun z : ℂ ↦ (z - 1) ^ 2 * Complex.exp ((1 : ℂ) * (1 / 2 : ℂ) * z)) := by
        ext z
        dsimp only [f, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        calc (1 + (z - 1) ^ 2) * Complex.exp ((1 / 2 : ℂ) * (z - 1))
            = (1 + (z - 1) ^ 2) *
                (Complex.exp (-(1 / 2 : ℂ)) * Complex.exp ((1 : ℂ) * (1 / 2 : ℂ) * z)) := by
              congr 1
              rw [← Complex.exp_add]
              congr 1
              ring
          _ = Complex.exp (-(1 / 2 : ℂ)) *
                ((z - 1) ^ 0 * Complex.exp ((1 : ℂ) * (1 / 2 : ℂ) * z) +
                  (z - 1) ^ 2 * Complex.exp ((1 : ℂ) * (1 / 2 : ℂ) * z)) := by
              rw [pow_zero, one_mul]
              ring
      rw [heq]
      exact (hsym0.add hsym2).smul _
    have hf_growth : Complex.MemFockGrowth (1 / 8 : ℝ) f := hsymf (1 / 8) (by norm_num)
    have hg_growth : Complex.MemFockGrowth (1 / 4 : ℝ) (fun z ↦ h (g z)) := by
      have hcont : Continuous (fun z : ℂ ↦ h (g z)) := h.continuous.comp (by fun_prop)
      rw [Complex.memFockGrowth_iff_forall_bound hcont]
      refine ⟨‖h‖ * Real.exp (1 / 8 + 1 / 8), by positivity, fun z ↦ ?_⟩
      have hgz : ‖g z‖ ≤ (1 / 2 : ℝ) * ‖z‖ + 1 / 2 := by
        calc ‖(1 / 2 : ℂ) * z + 1 / 2‖
            ≤ ‖(1 / 2 : ℂ) * z‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
          _ = (1 / 2 : ℝ) * ‖z‖ + 1 / 2 := by
              rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      have hgz_sq : (1 / 2 : ℝ) * ‖g z‖ ^ 2 ≤
          (1 / 8 : ℝ) * ‖z‖ ^ 2 + (1 / 4 : ℝ) * ‖z‖ + 1 / 8 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hgz 2
        nlinarith
      have hyoung := Complex.exp_mul_norm_le_exp_sq (by norm_num : (0 : ℝ) < 1 / 8) (1 / 4) z
      calc ‖h (g z)‖ ≤ Real.exp ((1 / 2 : ℝ) * ‖g z‖ ^ 2) * ‖h‖ := h.norm_apply_le (g z)
        _ ≤ Real.exp ((1 / 8 : ℝ) * ‖z‖ ^ 2 + (1 / 4 : ℝ) * ‖z‖ + 1 / 8) * ‖h‖ := by
            gcongr
        _ = ‖h‖ * Real.exp (1 / 8) * (Real.exp ((1 / 4 : ℝ) * ‖z‖) *
              Real.exp ((1 / 8 : ℝ) * ‖z‖ ^ 2)) := by
            rw [Real.exp_add, Real.exp_add]
            ring
        _ ≤ ‖h‖ * Real.exp (1 / 8) *
              ((Real.exp ((1 / 4 : ℝ) ^ 2 / (4 * (1 / 8 : ℝ))) *
                Real.exp ((1 / 8 : ℝ) * ‖z‖ ^ 2)) * Real.exp ((1 / 8 : ℝ) * ‖z‖ ^ 2)) := by
            gcongr
        _ = (‖h‖ * (Real.exp (1 / 8) * Real.exp ((1 / 4 : ℝ) ^ 2 / (4 * (1 / 8 : ℝ))))) *
              (Real.exp ((1 / 8 : ℝ) * ‖z‖ ^ 2) * Real.exp ((1 / 8 : ℝ) * ‖z‖ ^ 2)) := by ring
        _ = (‖h‖ * Real.exp (1 / 8 + 1 / 8)) * Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2 <;> [norm_num; ring]
    exact (hf_growth.mul hg_growth).memLp_gaussianPlanarMeasure (by norm_num)
  have hcomm : weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) := by
    refine mem_commutant_weightedComp_of_symbol_eq hψφ hfg (fun z ↦ ?_) (fun z ↦ ?_)
    · dsimp only [f, ψ, g, φ]
      have hsq : (-z + 2 - 1) ^ 2 = (z - 1) ^ 2 := by ring
      rw [hsq, mul_assoc, ← Complex.exp_add, mul_left_comm (Complex.exp (2 * z)), ← Complex.exp_add]
      congr 2
      ring
    · dsimp only [φ, g]
      ring
  have hno : ¬ ∃ β η : ℂ, (∀ z, g z = β * z + (1 - β) * d) ∧
      (∀ z, f z = f d * Complex.exp (η * (z - d))) := by
    rintro ⟨β, η, _, hf'⟩
    have hval := hf' (1 + Complex.I)
    have hlhs : f (1 + Complex.I) = 0 := by
      dsimp only [f]
      have hI : 1 + (1 + Complex.I - 1) ^ 2 = 0 := by
        rw [add_sub_cancel_left, Complex.I_sq]
        norm_num
      rw [hI, zero_mul]
    rw [hlhs] at hval
    have hfd : f d = 1 := by simp [f, d]
    rw [hfd, one_mul] at hval
    exact Complex.exp_ne_zero _ hval.symm
  refine ⟨hψφ, hfg, hψne, ⟨1, by simp [f]⟩, hsymm,
    existsUnique_fixedPoint_affine (-1) 2 (fun z ↦ by dsimp only [φ]; ring) (by norm_num),
    by dsimp [φ, d]; norm_num, by dsimp [d]; norm_num, by dsimp [α₀]; norm_num, hcomm, hno⟩

/-! ### 3. Self-Adjointness and Normality Counterexamples -/

/-- Counterexample showing that a commuting bounded self-adjoint weighted composition operator
`W_{f,g}` need not satisfy `d = α₀` or `d, α₀ ∈ ℝ`: with `a = -1, b = 0, c = 1`, `φ(z) = i`,
`ψ(z) = exp (-i * z)`, `g(z) = i`, and `f(z) = exp (-i * (z - i))`, `W_{f,g}` is self-adjoint
and commutes with the `J_{-1,0,1}`-symmetric operator `W_{ψ,φ}`, yet `d = i ≠ -i = α₀` and both
`d, α₀` are non-real. -/
theorem erratum_theorem4_selfAdjoint_nonreal :
    let a : ℂ := -1
    let b : ℂ := 0
    let c : ℂ := 1
    let φ : ℂ → ℂ := fun _ ↦ Complex.I
    let ψ : ℂ → ℂ := fun z ↦ Complex.exp (-Complex.I * z)
    let d : ℂ := Complex.I
    let α₀ : ℂ := -Complex.I
    let β : ℂ := 0
    let g : ℂ → ℂ := fun _ ↦ Complex.I
    let f : ℂ → ℂ := fun z ↦ Complex.exp (-Complex.I * (z - Complex.I))
    ∃ (hp : IsConjParams a b c) (hψφ : IsWeightedCompSymbol ψ φ)
      (hfg : IsWeightedCompSymbol f g),
      (∃ z₀, ψ z₀ ≠ 0) ∧ (∃ z₁, f z₁ ≠ 0) ∧
        IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ) ∧
        (∃! w, φ w = w) ∧ φ d = d ∧
        d = Complex.I / (1 - (0 : ℂ)) ∧ α₀ = -Complex.I / (1 - (0 : ℂ)) ∧
        (∀ z, g z = β * z + (1 - β) * d) ∧
        (∀ z, f z = f d * Complex.exp ((α₀ * (1 - β)) * (z - d))) ∧
        weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ∧
        IsSelfAdjointOp (weightedComp f g hfg) ∧
        (d ≠ α₀ ∧ d.im ≠ 0 ∧ α₀.im ≠ 0) := by
  intro a b c φ ψ d α₀ β g f
  have hp : IsConjParams a b c := by
    change Complex.IsFockConjParams 1 a b c
    rw [Complex.isFockConjParams_iff]
    dsimp only [a, b, c]
    simp
  have h0 : ‖(0 : ℂ)‖ < 1 := by norm_num
  obtain ⟨hψφ, hψne, hsymm⟩ := isWeightedCompSymbol_and_isCSymmetric_affine_exp
    (A := 0) (B := Complex.I) (C := 1) (D := -Complex.I) hp one_ne_zero
    (by dsimp only [a, b]; ring) (Or.inl h0) ψ φ (fun z ↦ by simp [φ]) (fun z ↦ by simp [ψ])
  have hfg0 : IsWeightedCompSymbol (fun z ↦ Complex.exp (-1) * Complex.exp (-Complex.I * z))
      (fun z ↦ (0 : ℂ) * z + Complex.I) :=
    Complex.isFockWeightedCompSymbol_affine_exp 1 0 Complex.I (Complex.exp (-1)) (-Complex.I)
      (Or.inl h0)
  have hfg : IsWeightedCompSymbol f g :=
    Complex.isFockWeightedCompSymbol_congr
      (fun z ↦ by
        dsimp only [f]
        rw [← Complex.exp_add]
        congr 1
        calc -1 + -Complex.I * z = -Complex.I * z + Complex.I ^ 2 := by rw [Complex.I_sq]; ring
          _ = -Complex.I * (z - Complex.I) := by ring)
      (fun z ↦ by simp [g]) hfg0
  have hcomm : weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) := by
    refine mem_commutant_weightedComp_of_symbol_eq hψφ hfg (fun z ↦ ?_) (fun _ ↦ rfl)
    dsimp only [f, ψ, g, φ]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hsa : IsSelfAdjointOp (weightedComp f g hfg) := by
    refine isSelfAdjointOp_of_adjoint_fockKernel_eq fun w ↦ ?_
    ext z
    rw [eq1_adjoint_fockKernel, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      Complex.fockKernel_apply]
    change starRingEnd ℂ (f w) * Complex.exp ((1 : ℝ) * starRingEnd ℂ (g w) * z) =
      Complex.fockWeightedComp 1 f g hfg (Complex.fockKernel 1 w) z
    rw [Complex.fockWeightedComp_apply, Complex.fockKernel_apply]
    dsimp only [f, g]
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    simp only [Complex.ofReal_one, one_mul, map_mul, map_neg, map_sub, Complex.conj_I, neg_neg]
    congr 1
    calc Complex.I * (starRingEnd ℂ w - -Complex.I) + -Complex.I * z
        = -Complex.I * z + Complex.I * starRingEnd ℂ w + Complex.I ^ 2 := by ring
      _ = -Complex.I * z + Complex.I * starRingEnd ℂ w - 1 := by rw [Complex.I_sq]; ring
      _ = -Complex.I * (z - Complex.I) + starRingEnd ℂ w * Complex.I := by
          calc -Complex.I * z + Complex.I * starRingEnd ℂ w - 1
              = -Complex.I * z + Complex.I * starRingEnd ℂ w + Complex.I ^ 2 := by
                rw [Complex.I_sq]; ring
            _ = -Complex.I * (z - Complex.I) + starRingEnd ℂ w * Complex.I := by ring
  have hne : d ≠ α₀ ∧ d.im ≠ 0 ∧ α₀.im ≠ 0 := by
    refine ⟨?_, by simp [d], by simp [α₀]⟩
    intro heq
    have him := congrArg Complex.im heq
    norm_num [d, α₀] at him
  refine ⟨hp, hψφ, hfg, hψne, ⟨0, Complex.exp_ne_zero _⟩, hsymm,
    existsUnique_fixedPoint_affine 0 Complex.I (fun z ↦ by simp [φ]) zero_ne_one, by simp [φ, d],
    by simp [d], by simp [α₀], fun _ ↦ by dsimp [g, β, d]; ring,
    fun z ↦ by dsimp only [f, d, α₀, β]; simp, hcomm, hsa, hne⟩

/-- Counterexample in the degenerate `β = 1` case: with valid conjugation parameters
`a = (-3 + 4 * i) / 5`, `b = (6 - 3 * i) / 5`, `c = exp (-9 / 10)`, `φ(z) = (1/2) * z + 1`,
`ψ(z) = (1/2) * exp ((i/2) * z)`, `β = 1`, `g(z) = z`, and `f(z) = 1`, the identity operator
`W_{1, z}` is bounded, normal, and commutes with the `J_{a,b,c}`-symmetric operator `W_{ψ,φ}`,
yet `α₀ = i ≠ 2 = conj d`. -/
theorem erratum_theorem4_normal_degenerate :
    let a : ℂ := (-3 + 4 * Complex.I) / 5
    let b : ℂ := (6 - 3 * Complex.I) / 5
    let c : ℂ := ((Real.exp (-(9 / 10 : ℝ)) : ℝ) : ℂ)
    let φ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z + 1
    let ψ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.exp ((Complex.I / 2) * z)
    let d : ℂ := 2
    let α₀ : ℂ := Complex.I
    let β : ℂ := 1
    let g : ℂ → ℂ := fun z ↦ z
    let f : ℂ → ℂ := fun _ ↦ 1
    ∃ (hp : IsConjParams a b c) (hψφ : IsWeightedCompSymbol ψ φ)
      (hfg : IsWeightedCompSymbol f g),
      IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ) ∧
        (∃ z₀, ψ z₀ ≠ 0) ∧ (∃ z₁, f z₁ ≠ 0) ∧
        (∃! w, φ w = w) ∧ φ d = d ∧
        d = 1 / (1 - (1 / 2 : ℂ)) ∧ α₀ = (Complex.I / 2) / (1 - (1 / 2 : ℂ)) ∧
        (∀ z, g z = β * z + (1 - β) * d) ∧
        (∀ z, f z = f d * Complex.exp ((α₀ * (β - 1)) * (z - d))) ∧
        (∀ z, f z = f d * Complex.exp ((α₀ * (1 - β)) * (z - d))) ∧
        weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) ∧
        IsNormalOp (weightedComp f g hfg) ∧
        α₀ ≠ starRingEnd ℂ d := by
  intro a b c φ ψ d α₀ β g f
  have hp : IsConjParams a b c := by
    change Complex.IsFockConjParams 1 a b c
    rw [Complex.isFockConjParams_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hsq : ‖a‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [a]
        norm_num
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg a])
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.zero_re]
        dsimp only [a, b]
        norm_num
      · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.zero_im]
        dsimp only [a, b]
        norm_num
    · have hbnorm : ‖b‖ ^ 2 = (9 / 5 : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [b]
        norm_num
      have hcnorm : ‖c‖ = Real.exp (-(9 / 10 : ℝ)) := by
        dsimp only [c]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [hbnorm, hcnorm, one_mul, ← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_add]
      norm_num
  have hD : Complex.I / 2 = a * 1 - b * (1 / 2) + b := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.div_ofNat_re,
        Complex.I_re, zero_div]
      dsimp only [a, b]
      norm_num
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.div_ofNat_im,
        Complex.I_im]
      dsimp only [a, b]
      norm_num
  obtain ⟨hψφ, hψne, hsymm⟩ := isWeightedCompSymbol_and_isCSymmetric_affine_exp
    (A := 1 / 2) (B := 1) (C := 1 / 2) (D := Complex.I / 2) hp (by norm_num) hD
    (Or.inl (by norm_num)) ψ φ (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hfg : IsWeightedCompSymbol f g := Complex.isFockWeightedCompSymbol_id 1
  have hid : weightedComp f g hfg = ContinuousLinearMap.id ℂ FockSpace :=
    Complex.fockWeightedComp_id (α := 1) hfg
  have hcomm : weightedComp f g hfg ∈ commutant (weightedComp ψ φ hψφ) :=
    mem_commutant_weightedComp_of_symbol_eq hψφ hfg (fun z ↦ by simp [f, g]) (fun _ ↦ rfl)
  have hnorm : IsNormalOp (weightedComp f g hfg) := by
    rw [isNormalOp_iff, hid, ContinuousLinearMap.adjoint_id]
  have hneq : α₀ ≠ starRingEnd ℂ d := by
    intro heq
    have him := congrArg Complex.im heq
    norm_num [α₀, d] at him
  refine ⟨hp, hψφ, hfg, hsymm, hψne, ⟨0, one_ne_zero⟩,
    existsUnique_fixedPoint_affine (1 / 2) 1 (fun _ ↦ rfl) (by norm_num),
    by dsimp [φ, d]; norm_num, by dsimp [d]; norm_num, by dsimp [α₀]; ring,
    fun _ ↦ by dsimp [g, β, d]; ring, fun _ ↦ by simp [f, β], fun _ ↦ by simp [f, β],
    hcomm, hnorm, hneq⟩

/-- Counterexample showing that `α₀ = conj d` together with the exponential-affine symbol form
does not guarantee boundedness (hence not normality) when `|β| > 1`. -/
theorem erratum_theorem4_normal_unbounded :
    let φ : ℂ → ℂ := fun _ ↦ 0
    let ψ : ℂ → ℂ := fun _ ↦ 1
    let d : ℂ := 0
    let α₀ : ℂ := 0
    let β : ℂ := 2
    let g : ℂ → ℂ := fun z ↦ 2 * z
    let f : ℂ → ℂ := fun _ ↦ 1
    ∃ hψφ : IsWeightedCompSymbol ψ φ,
      (∃ z₀, ψ z₀ ≠ 0) ∧ (∃ z₁, f z₁ ≠ 0) ∧
        Differentiable ℂ f ∧ Differentiable ℂ g ∧
        IsCSymmetric (conjJ isConjParams_std) (weightedComp ψ φ hψφ) ∧
        (∃! w, φ w = w) ∧ φ d = d ∧
        d = 0 / (1 - (0 : ℂ)) ∧ α₀ = 0 / (1 - (0 : ℂ)) ∧
        α₀ = starRingEnd ℂ d ∧
        (∀ z, g z = β * z + (1 - β) * d) ∧
        (∀ z, f z = f d * Complex.exp ((α₀ * (β - 1)) * (z - d))) ∧
        (∀ z, f z = f d * Complex.exp ((α₀ * (1 - β)) * (z - d))) ∧
        (∀ z, f z * ψ (g z) = ψ z * f (φ z)) ∧ (∀ z, φ (g z) = g (φ z)) ∧
        ¬ IsWeightedCompSymbol f g := by
  intro φ ψ d α₀ β g f
  obtain ⟨hψφ, hψne, hfne, hdf, hdg, hsymm, huniq, hfix, hd, hα₀, hg, hf1, hf2, hnot⟩ :=
    erratum_theorem3_unbounded
  refine ⟨hψφ, hψne, hfne, hdf, hdg, hsymm, huniq, hfix, hd, hα₀, by simp [α₀, d],
    hg, hf1, hf2, fun _ ↦ by simp [f, ψ], fun _ ↦ by simp [φ, g], hnot⟩

/-! ### 4. Invalid Conjugation Parameters and Unbounded Non-Commuting Example Symbols -/

/-- Counterexample showing that the conjugation parameter triple `(0, i, 1/2)` fails the
admissibility condition `IsConjParams`. -/
theorem erratum_example1_invalid_params : ¬ IsConjParams 0 Complex.I (1 / 2) := by
  intro hp
  have h0 : ‖(0 : ℂ)‖ = 1 := hp.1
  norm_num at h0

/-- Counterexample showing that for `φ(z) = (1/2) * z + 1`, `ψ(z) = (1/2) * exp ((i/2) * z)`,
`g(z) = i * z + (1 - i) * 2`, and `f(z) = 2 * exp ((-1 - i) * (z - 2))`, the pair `(f, g)` does
not induce a bounded weighted composition operator on `FockSpace`, and the pointwise commuting
functional equation `f * (ψ ∘ g) = ψ * (f ∘ φ)` fails. -/
theorem erratum_example1_unbounded_not_commuting :
    let φ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z + 1
    let ψ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.exp ((Complex.I / 2) * z)
    let g : ℂ → ℂ := fun z ↦ Complex.I * z + (1 - Complex.I) * 2
    let f : ℂ → ℂ := fun z ↦ 2 * Complex.exp ((-1 - Complex.I) * (z - 2))
    ¬ IsWeightedCompSymbol f g ∧ ∃ z, f z * ψ (g z) ≠ ψ z * f (φ z) := by
  intro φ ψ g f
  refine ⟨fun hfg ↦ ?_, ⟨0, fun heq ↦ ?_⟩⟩
  · let C : ℂ := 2 * Complex.exp (2 + 2 * Complex.I)
    have hC : C ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
    have hfg' : IsWeightedCompSymbol (fun z ↦ C * Complex.exp ((-1 - Complex.I) * z))
        (fun z ↦ Complex.I * z + (1 - Complex.I) * 2) :=
      Complex.isFockWeightedCompSymbol_congr
        (fun z ↦ by
          dsimp only [f, C]
          rw [mul_assoc, ← Complex.exp_add]
          congr 2
          ring)
        (fun _ ↦ rfl) hfg
    have hc := (Complex.isFockWeightedCompSymbol_affine_exp_iff (α := 1) hC).mp hfg'
    rcases hc with hlt | ⟨_, hE⟩
    · norm_num at hlt
    · have hre := congrArg Complex.re hE
      simp only [Complex.ofReal_one, one_mul, Complex.add_re, Complex.sub_re, Complex.neg_re,
        Complex.one_re, Complex.I_re, Complex.mul_re, Complex.I_im, Complex.conj_re,
        Complex.conj_im, Complex.zero_re] at hre
      norm_num at hre
  · have heq' : Complex.exp (3 + 3 * Complex.I) = Complex.exp (1 + Complex.I) := by
      dsimp only [f, ψ, g, φ] at heq
      calc Complex.exp (3 + 3 * Complex.I)
          = (2 * Complex.exp ((-1 - Complex.I) * (0 - 2))) *
              ((1 / 2 : ℂ) *
                Complex.exp ((Complex.I / 2) * (Complex.I * 0 + (1 - Complex.I) * 2))) := by
            rw [mul_mul_mul_comm, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_mul,
              ← Complex.exp_add]
            congr 1
            ring_nf
            rw [Complex.I_sq]
            ring
        _ = ((1 / 2 : ℂ) * Complex.exp ((Complex.I / 2) * 0)) *
              (2 * Complex.exp ((-1 - Complex.I) * ((1 / 2 : ℂ) * 0 + 1 - 2))) := heq
        _ = Complex.exp (1 + Complex.I) := by
            rw [mul_mul_mul_comm, show (1 / 2 : ℂ) * (2 : ℂ) = 1 by norm_num, one_mul,
              ← Complex.exp_add]
            congr 1
            ring
    have hre : (3 : ℝ) = 1 := by
      simpa [Complex.norm_exp] using congrArg norm heq'
    norm_num at hre

end Papers.arxiv_2606_25544
