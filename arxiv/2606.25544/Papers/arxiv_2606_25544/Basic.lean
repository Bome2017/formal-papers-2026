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

public import PaperLib.Analysis.FockSpace.WeightedComposition

/-!
# Foundations, Conjugations, and Complex Symmetric Weighted Composition Operators

Formalizes Sections 1–2 of Aakriti Sharma, *Commutants of complex symmetric weighted composition
operators on Fock space* (`arXiv:2606.25544v1`, 2026) on the classical planar Bargmann–Fock Hilbert
space `Complex.BargmannFockSpace 1` (`FockSpace`).

## Main declarations

- `Papers.arxiv_2606_25544.FockSpace`, `Papers.arxiv_2606_25544.fockKernel`,
  `Papers.arxiv_2606_25544.IsWeightedCompSymbol`, `Papers.arxiv_2606_25544.weightedComp`,
  `Papers.arxiv_2606_25544.eq1_adjoint_fockKernel`: Fock space $\mathcal{F}^2(\mathbb{C})$,
  reproducing kernels $K_w$, bounded weighted composition operators $W_{\psi, \varphi}$, and the
  reproducing-kernel adjoint formula.
- `Papers.arxiv_2606_25544.IsConjugation`, `Papers.arxiv_2606_25544.IsConjParams`,
  `Papers.arxiv_2606_25544.conjJ`, `Papers.arxiv_2606_25544.isConjugation_conjJ`,
  `Papers.arxiv_2606_25544.isConjParams_std`, `Papers.arxiv_2606_25544.conjJ_std_apply`:
  Hilbert-space conjugations and the affine-exponential conjugations $J_{a,b,c}$.
- `Papers.arxiv_2606_25544.IsCSymmetric`, `Papers.arxiv_2606_25544.IsSelfAdjointOp`,
  `Papers.arxiv_2606_25544.isSelfAdjointOp_iff`, `Papers.arxiv_2606_25544.IsNormalOp`,
  `Papers.arxiv_2606_25544.isNormalOp_iff`, `Papers.arxiv_2606_25544.commutant`,
  `Papers.arxiv_2606_25544.commutant_def`, `Papers.arxiv_2606_25544.mem_commutant_iff`:
  $C$-symmetric, self-adjoint, and normal operators and operator commutants.
- `Papers.arxiv_2606_25544.theorem1_complexSymmetric_iff`,
  `Papers.arxiv_2606_25544.eigenvecOmega`, `Papers.arxiv_2606_25544.theorem2_eigenvectors`,
  `Papers.arxiv_2606_25544.theorem2_eigenvectors_of_isCSymmetric`: Hai–Khoi characterization
  of $J_{a,b,c}$-symmetric weighted composition operators and their polynomial-exponential
  eigenvectors.

## Source correspondence

From `main.tex` (`arXiv:2606.25544v1`):

- Section 1, Eq. (1.1): `FockSpace`, `fockKernel`,
  `IsWeightedCompSymbol`, `weightedComp`, and `eq1_adjoint_fockKernel` (making explicit the
  pointwise evaluation $\overline{\psi(w)}$ on the scalar coefficient, matching Section 4).
- Section 2, Definition 1 and Eq. (2.1): `IsConjugation`, `IsConjParams`, `conjJ`,
  `isConjugation_conjJ`, `isConjParams_std`, `conjJ_std_apply`.
- Section 2, Definition 2: `IsCSymmetric`, `IsSelfAdjointOp`, `isSelfAdjointOp_iff`,
  `IsNormalOp`, `isNormalOp_iff` (see `README.md` Formalization Notes regarding Definition 2(iii)
  and `def2_norm_adjoint_not_normal`).
- Section 2, Definition 3: `commutant`, `commutant_def`, `mem_commutant_iff`.
- Section 2, Theorem 1: `theorem1_complexSymmetric_iff`.
- Section 2, Theorem 2: `eigenvecOmega`, `theorem2_eigenvectors`,
  `theorem2_eigenvectors_of_isCSymmetric` (making explicit the non-unit slope hypothesis $A \neq 1$,
  equivalently unique fixed point, presupposed by the denominators $1 - A$).
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2606_25544

open scoped ComplexConjugate

/-! ### 1. Bargmann–Fock Space, Reproducing Kernels, and Weighted Composition Operators -/

/-- Scoped positivity witness `(0 : ℝ) < 1` for the classical Bargmann–Fock weight `α = 1`. -/
scoped instance instFactZeroLtOnePaper : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The classical planar Bargmann–Fock Hilbert space $\mathcal{F}^2(\mathbb{C})$ with Gaussian
weight $\frac{1}{\pi} e^{-|z|^2}\,dA(z)$. -/
abbrev FockSpace : Type := Complex.BargmannFockSpace 1

/-- The reproducing kernel $K_w(z) = e^{\overline{w} z}$ on `FockSpace`. -/
abbrev fockKernel (w : ℂ) : FockSpace := Complex.fockKernel 1 w

/-- Admissibility of a pair `(ψ, φ)` of entire functions inducing a bounded weighted composition
operator on `FockSpace`. -/
abbrev IsWeightedCompSymbol (ψ φ : ℂ → ℂ) : Prop :=
  Complex.IsFockWeightedCompSymbol 1 ψ φ

/-- The bounded weighted composition operator $W_{\psi, \varphi} h = \psi \cdot (h \circ \varphi)$
on `FockSpace`. -/
abbrev weightedComp (ψ φ : ℂ → ℂ) (hψφ : IsWeightedCompSymbol ψ φ) :
    FockSpace →L[ℂ] FockSpace :=
  Complex.fockWeightedComp 1 ψ φ hψφ

/-- Reproducing-kernel adjoint formula:
$W_{\psi, \varphi}^* K_w = \overline{\psi(w)} K_{\varphi(w)}$ for all $w \in \mathbb{C}$. -/
theorem eq1_adjoint_fockKernel (ψ φ : ℂ → ℂ) (hψφ : IsWeightedCompSymbol ψ φ) (w : ℂ) :
    (weightedComp ψ φ hψφ).adjoint (fockKernel w) =
      starRingEnd ℂ (ψ w) • fockKernel (φ w) :=
  Complex.adjoint_fockWeightedComp_fockKernel hψφ w

/-! ### 2. Conjugations and Operator Classes -/

/-- A conjugation on a complex Hilbert space `H` is an involutive conjugate-linear isometric
equivalence $C : H \simeq_{\overline{\mathbb{C}}} H$. -/
abbrev IsConjugation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : H ≃ₗᵢ⋆[ℂ] H) : Prop :=
  PaperLib.InnerProductSpace.IsConjugation C

/-- Parameter condition for the affine-exponential conjugation $J_{a,b,c}$ on `FockSpace`:
$|a| = 1$, $\overline{a} b + \overline{b} = 0$, and $|c|^2 e^{|b|^2} = 1$. -/
abbrev IsConjParams (a b c : ℂ) : Prop :=
  Complex.IsFockConjParams 1 a b c

/-- The antiunitary involution $(J_{a,b,c} h)(z) = c e^{b z} \overline{h(\overline{a z + b})}$
on `FockSpace`. -/
abbrev conjJ {a b c : ℂ} (hp : IsConjParams a b c) : FockSpace ≃ₗᵢ⋆[ℂ] FockSpace :=
  Complex.fockConj 1 hp

/-- `conjJ hp` is a conjugation on `FockSpace`. -/
theorem isConjugation_conjJ {a b c : ℂ} (hp : IsConjParams a b c) :
    IsConjugation (conjJ hp) :=
  Complex.isConjugation_fockConj hp

/-- The standard conjugation parameters `(a, b, c) = (1, 0, 1)` are admissible. -/
theorem isConjParams_std : IsConjParams 1 0 1 := by
  simp [IsConjParams]

/-- Pointwise evaluation of the standard conjugation `J_{1,0,1} h(z) = \overline{h(\overline{z})}`
on `FockSpace`. -/
theorem conjJ_std_apply (h : FockSpace) (z : ℂ) :
    conjJ isConjParams_std h z = starRingEnd ℂ (h (starRingEnd ℂ z)) := by
  simp [conjJ]

/-- A bounded linear operator `T` on a complex Hilbert space `H` is `$C$-complex symmetric` with
respect to `C` if $T = C T^* C$. -/
abbrev IsCSymmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) : Prop :=
  PaperLib.ContinuousLinearMap.IsCSymmetric C T

/-- A bounded linear operator `T` on a complex Hilbert space `H` is *self-adjoint* if
$T^* = T$. -/
abbrev IsSelfAdjointOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint T

/-- Characterization of self-adjointness on `H →L[ℂ] H` as `T = T.adjoint`. -/
theorem isSelfAdjointOp_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    IsSelfAdjointOp T ↔ T = T.adjoint := by
  rw [IsSelfAdjointOp, isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, eq_comm]

/-- A bounded linear operator `T` on a complex Hilbert space `H` is *normal* if
$T T^* = T^* T$. -/
abbrev IsNormalOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) : Prop :=
  IsStarNormal T

/-- Characterization of normality on `H →L[ℂ] H` as `T * T.adjoint = T.adjoint * T`. -/
theorem isNormalOp_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    IsNormalOp T ↔ T * T.adjoint = T.adjoint * T := by
  rw [IsNormalOp, isStarNormal_iff, Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint,
    eq_comm]

/-- Counterexample showing that `‖T‖ = ‖T.adjoint‖` holds even for a non-normal weighted
composition operator `W_{1, z/2 + 1}` on `FockSpace`. -/
theorem def2_norm_adjoint_not_normal :
    ∃ T : FockSpace →L[ℂ] FockSpace, ‖T‖ = ‖T.adjoint‖ ∧ ¬ IsNormalOp T := by
  let ψ : ℂ → ℂ := fun _ ↦ 1
  let φ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z + 1
  have hA : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hψφ0 : IsWeightedCompSymbol (fun z ↦ 1 * Complex.exp (0 * z)) φ :=
    Complex.isFockWeightedCompSymbol_affine_exp 1 (1 / 2) 1 1 0 (Or.inl hA)
  have hψφ : IsWeightedCompSymbol ψ φ :=
    Complex.isFockWeightedCompSymbol_congr (fun z ↦ by simp [ψ]) (fun _ ↦ rfl) hψφ0
  refine ⟨weightedComp ψ φ hψφ, (ContinuousLinearMap.adjoint.norm_map _).symm, fun hnorm ↦ ?_⟩
  have hcomm : (weightedComp ψ φ hψφ * (weightedComp ψ φ hψφ).adjoint) (fockKernel 0) 0 =
      ((weightedComp ψ φ hψφ).adjoint * weightedComp ψ φ hψφ) (fockKernel 0) 0 := by
    rw [(isNormalOp_iff _).mp hnorm]
  have hT0 : weightedComp ψ φ hψφ (fockKernel 0) = fockKernel 0 := by
    ext z
    simp [ψ]
  have hTadj0 : (weightedComp ψ φ hψφ).adjoint (fockKernel 0) = fockKernel 1 := by
    rw [eq1_adjoint_fockKernel]
    simp [ψ, φ]
  have hLHS : (weightedComp ψ φ hψφ * (weightedComp ψ φ hψφ).adjoint) (fockKernel 0) 0 =
      Complex.exp 1 := by
    change weightedComp ψ φ hψφ ((weightedComp ψ φ hψφ).adjoint (fockKernel 0)) 0 = Complex.exp 1
    rw [hTadj0]
    simp [ψ, φ]
  have hRHS : ((weightedComp ψ φ hψφ).adjoint * weightedComp ψ φ hψφ) (fockKernel 0) 0 = 1 := by
    change (weightedComp ψ φ hψφ).adjoint (weightedComp ψ φ hψφ (fockKernel 0)) 0 = 1
    rw [hT0, hTadj0]
    simp
  rw [hLHS, hRHS] at hcomm
  have hre : Real.exp 1 = 1 := by
    have hc := congrArg Complex.re hcomm
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_re] at hc
    exact hc
  exact (Real.one_lt_exp_iff.mpr one_pos).ne' hre

/-- The commutant $\{T\}' = \{A \in \mathcal{B}(H) : A T = T A\}$ of a bounded linear operator
`T` on a complex normed space `H`. -/
def commutant {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  {A | A * T = T * A}

/-- Definitional unfolding of `commutant`. -/
theorem commutant_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) :
    commutant T = {A | A * T = T * A} :=
  rfl

/-- Membership characterization for `commutant`. -/
@[simp, grind =]
theorem mem_commutant_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T A : H →L[ℂ] H} :
    A ∈ commutant T ↔ A * T = T * A :=
  Iff.rfl

/-- Composition-operator characterization of membership in `commutant`. -/
theorem mem_commutant_iff_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T A : H →L[ℂ] H} :
    A ∈ commutant T ↔ A.comp T = T.comp A :=
  Iff.rfl

/-! ### 3. Hai–Khoi Complex-Symmetry Characterization and Eigenvectors -/

/-- Characterization of $J_{a,b,c}$-complex symmetric weighted composition operators on
`FockSpace` (Hai–Khoi): for entire symbols `(ψ, φ)` with `ψ ≢ 0`, `W_{ψ, φ}` is
`J_{a,b,c}`-symmetric if and only if `φ(z) = A z + B` and `ψ(z) = C e^{D z}` with `C ≠ 0`,
`D = a B - b A + b`, and either `‖A‖ < 1` or (`‖A‖ = 1` and `D + A * conj B = 0`). -/
theorem theorem1_complexSymmetric_iff {ψ φ : ℂ → ℂ} (hψne : ∃ z₀ : ℂ, ψ z₀ ≠ 0)
    (hψφ : IsWeightedCompSymbol ψ φ) {a b c : ℂ} (hp : IsConjParams a b c) :
    IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ) ↔
      ∃ A B C D : ℂ, C ≠ 0 ∧ (∀ z, φ z = A * z + B) ∧
        (∀ z, ψ z = C * Complex.exp (D * z)) ∧
        D = a * B - b * A + b ∧
        (‖A‖ < 1 ∨ (‖A‖ = 1 ∧ D + A * starRingEnd ℂ B = 0)) := by
  simpa only [Complex.ofReal_one, one_mul] using
    Complex.isCSymmetric_fockConj_fockWeightedComp_iff (α := 1) hψne hψφ hp

/-- The polynomial-exponential eigenfunction $\Omega_k(z) = (z - d)^k K_{\overline{\alpha_0}}(z)$
in `FockSpace`. -/
abbrev eigenvecOmega (d α₀ : ℂ) (k : ℕ) : FockSpace :=
  Complex.fockAffineEigenvec 1 d α₀ k

/-- Pointwise evaluation of `eigenvecOmega`:
`eigenvecOmega d α₀ k z = (z - d) ^ k * Complex.exp (α₀ * z)`. -/
theorem eigenvecOmega_apply (d α₀ : ℂ) (k : ℕ) (z : ℂ) :
    eigenvecOmega d α₀ k z = (z - d) ^ k * Complex.exp (α₀ * z) := by
  simp [Complex.fockAffineEigenvec_apply]

/-- Reproducing-kernel representation of `eigenvecOmega`:
$\Omega_k(z) = (z - d)^k K_{\overline{\alpha_0}}(z)$. -/
theorem eigenvecOmega_eq_sub_pow_mul_fockKernel (d α₀ : ℂ) (k : ℕ) (z : ℂ) :
    eigenvecOmega d α₀ k z = (z - d) ^ k * fockKernel (starRingEnd ℂ α₀) z := by
  simp

/-- Eigenstructure for affine-exponential weighted composition operators with `A ≠ 1`:
setting `d = B / (1 - A)` and `α₀ = D / (1 - A)`, each `eigenvecOmega d α₀ k` is a nonzero
eigenvector of `W_{ψ, φ}` with eigenvalue `A ^ k * ψ d`. -/
theorem theorem2_eigenvectors {ψ φ : ℂ → ℂ} (hψφ : IsWeightedCompSymbol ψ φ) {A B C D : ℂ}
    (hφ : ∀ z, φ z = A * z + B) (hψ : ∀ z, ψ z = C * Complex.exp (D * z)) (hA1 : A ≠ 1)
    (k : ℕ) :
    let d : ℂ := B / (1 - A)
    let α₀ : ℂ := D / (1 - A)
    eigenvecOmega d α₀ k ≠ 0 ∧
      weightedComp ψ φ hψφ (eigenvecOmega d α₀ k) = (A ^ k * ψ d) • eigenvecOmega d α₀ k := by
  dsimp only
  refine ⟨Complex.fockAffineEigenvec_ne_zero 1 _ _ k, ?_⟩
  simpa only [Complex.ofReal_one, one_mul] using
    Complex.fockWeightedComp_fockAffineEigenvec_of_ne_one (α := 1) hψφ hψ hφ hA1 k

/-- Eigenstructure for a $J_{a,b,c}$-symmetric weighted composition operator `W_{ψ, φ}` whose
composition symbol `φ` has a unique fixed point: combining `theorem1_complexSymmetric_iff` and
`theorem2_eigenvectors` yields `A, B, C, D` with `A ≠ 1` and the sequence of eigenvectors
`eigenvecOmega (B / (1 - A)) (D / (1 - A)) k`. -/
theorem theorem2_eigenvectors_of_isCSymmetric {ψ φ : ℂ → ℂ} (hψne : ∃ z₀ : ℂ, ψ z₀ ≠ 0)
    (hψφ : IsWeightedCompSymbol ψ φ) {a b c : ℂ} (hp : IsConjParams a b c)
    (hsymm : IsCSymmetric (conjJ hp) (weightedComp ψ φ hψφ))
    (huniq : ∃! d : ℂ, φ d = d) :
    ∃ A B C D : ℂ,
      C ≠ 0 ∧ (∀ z, φ z = A * z + B) ∧ (∀ z, ψ z = C * Complex.exp (D * z)) ∧
        D = a * B - b * A + b ∧
        (‖A‖ < 1 ∨ (‖A‖ = 1 ∧ D + A * starRingEnd ℂ B = 0)) ∧
        A ≠ 1 ∧
        let d : ℂ := B / (1 - A)
        let α₀ : ℂ := D / (1 - A)
        ∀ k : ℕ, eigenvecOmega d α₀ k ≠ 0 ∧
          weightedComp ψ φ hψφ (eigenvecOmega d α₀ k) = (A ^ k * ψ d) • eigenvecOmega d α₀ k := by
  obtain ⟨A, B, C, D, hC, hφ, hψ, hD, hAcond⟩ :=
    (theorem1_complexSymmetric_iff hψne hψφ hp).mp hsymm
  have hA1 : A ≠ 1 := by
    intro h1
    obtain ⟨d₀, hd₀, hd₀_uniq⟩ := huniq
    have hB0 : B = 0 := by
      have hfd := hφ d₀
      rw [hd₀, h1, one_mul] at hfd
      exact add_eq_left.mp hfd.symm
    have hfix1 : φ (d₀ + 1) = d₀ + 1 := by
      rw [hφ, h1, hB0, one_mul, add_zero]
    have hcontr : d₀ + 1 = d₀ := hd₀_uniq (d₀ + 1) hfix1
    exact one_ne_zero (add_eq_left.mp hcontr)
  exact ⟨A, B, C, D, hC, hφ, hψ, hD, hAcond, hA1,
    fun k ↦ theorem2_eigenvectors hψφ hφ hψ hA1 k⟩

end Papers.arxiv_2606_25544
