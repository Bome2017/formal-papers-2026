module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo A. Pachon, Andres D. Gomez, "Path
   integral formulation of finite-dimensional quantum mechanics in discrete phase space",
   arXiv:2604.20776 (v1), https://arxiv.org/abs/2604.20776. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20776.DiscreteWeyl

/-!
# Discrete Moyal Twisted Convolution and Wigner Evolution Kernel

Discrete twisted convolution (Moyal star product), Weyl-space evolution kernel, and closed-form
direct phase-space Wigner propagator $G_{\mathtt{W}}(m', n'; m, n)$ for finite-dimensional quantum
systems of odd dimension $d$ (in particular any odd prime $d$).

## Main declarations

- `Papers.arxiv_2604_20776.twistedConv`, `Papers.arxiv_2604_20776.twistedConv_weylSymbol_mul`:
  discrete twisted convolution on reciprocal phase space `ZMod d × ZMod d` reproducing the Weyl
  symbol of an operator product $\hat{A}_g \hat{A}_h$.
- `Papers.arxiv_2604_20776.moyalStar`, `Papers.arxiv_2604_20776.moyalStar_phaseSpaceFn_mul`:
  direct phase-space discrete Moyal star product $g \star h$.
- `Papers.arxiv_2604_20776.weylSpaceKernel`,
  `Papers.arxiv_2604_20776.weylSymbol_conj_conjTranspose_eq_sum_weylSpaceKernel`: reciprocal-space
  evolution kernel $\tilde{G}_{\mathtt{W}}(k', j'; k, j)$.
- `Papers.arxiv_2604_20776.symplecticProd`: discrete symplectic form
  $\mu \wedge \tilde{\mu} = m\tilde{n} - n\tilde{m}$ on `ZMod d × ZMod d`.
- `Papers.arxiv_2604_20776.wignerPropagator`,
  `Papers.arxiv_2604_20776.wignerPropagator_eq_symplectic`,
  `Papers.arxiv_2604_20776.wignerPropagator_eq_trace_phasePointOp`,
  `Papers.arxiv_2604_20776.wignerPropagator_im_eq_zero`,
  `Papers.arxiv_2604_20776.wignerFn_conj_conjTranspose_eq_sum_wignerPropagator`: direct
  discrete Wigner propagator $G_{\mathtt{W}}(m', n'; m, n)$, symplectic form equivalence,
  operational phase-point trace formula, reality, and Wigner-function evolution law.

## Source correspondence

Corresponds to Section 4 of `fdHspd.tex`
(`arXiv:2604.20776v1`):
- `\label{prop:twistedconv}`, `\label{eq:twistedconv}`: `twistedConv`,
  `twistedConv_weylSymbol_mul`, `moyalStar`, `moyalStar_phaseSpaceFn_mul`.
- `\label{eq:Khat}`: `weylSpaceKernel`, `weylSymbol_conj_conjTranspose_eq_sum_weylSpaceKernel`.
- `\label{thm:propagator}`, `\label{eq:Wevolve}`: `symplecticProd`,
  `wignerPropagator`, `wignerPropagator_eq_symplectic`,
  `wignerFnComplex_conj_conjTranspose_eq_sum_wignerPropagator`,
  `wignerFn_conj_conjTranspose_eq_sum_wignerPropagator`,
  `wignerPropagator_eq_trace_phasePointOp`, `wignerPropagator_im_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_20776

open Complex Matrix WeylHeisenberg

private lemma sum_pair_comm' {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (f : α → β → γ → δ → M) :
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ e : δ, f a b c e =
      ∑ c : γ, ∑ e : δ, ∑ a : α, ∑ b : β, f a b c e := by
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma star_inv_natCast' (d : ℕ) :
    star ((d : ℂ)⁻¹) = ((d : ℂ)⁻¹) := by
  rw [RCLike.star_def, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.conj_ofReal]

/-! ### 1. Discrete twisted convolution and Moyal star product -/

section TwistedConvolution

variable {d : ℕ}

/-- Discrete twisted convolution on reciprocal phase space `ZMod d × ZMod d`:
`(g̃ ⋆_tw h̃)(k, j) = (1 / d) ∑_{k', j'} ω^{2⁻¹ (k' j - k j')} g̃(k + k', j + j') h̃(-k', -j')`. -/
def twistedConv [NeZero d] (g h : ZMod d → ZMod d → ℂ) (k j : ZMod d) : ℂ :=
  ((d : ℂ)⁻¹) * ∑ k' : ZMod d, ∑ j' : ZMod d,
    rootOfUnity ((2 : ZMod d)⁻¹ * (k' * j - k * j')) * g (k + k') (j + j') * h (-k') (-j')

/-- Definitional expansion of `twistedConv`. -/
theorem twistedConv_def [NeZero d] (g h : ZMod d → ZMod d → ℂ) (k j : ZMod d) :
    twistedConv g h k j =
      ((d : ℂ)⁻¹) * ∑ k' : ZMod d, ∑ j' : ZMod d,
        rootOfUnity ((2 : ZMod d)⁻¹ * (k' * j - k * j')) * g (k + k') (j + j') * h (-k') (-j') :=
  rfl

/-- Discrete twisted convolution of Weyl symbols equals the Weyl symbol of the operator product
`Ag * Ah` for odd `d`. -/
theorem twistedConv_weylSymbol_mul [NeZero d] (hd : Odd d)
    (Ag Ah : Matrix (ZMod d) (ZMod d) ℂ) (k j : ZMod d) :
    weylSymbol (Ag * Ah) k j = twistedConv (weylSymbol Ag) (weylSymbol Ah) k j := by
  rw [weylSymbol_def]
  conv_lhs => rw [weylInversion hd Ag]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, twistedConv_def]
  congr 1
  rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
  have hk_shift : (∑ k'' : ZMod d,
      ((∑ j'' : ZMod d, weylSymbol Ag k'' j'' • (dispOp k'' j'')ᴴ) * Ah * dispOp k j).trace) =
      ∑ k' : ZMod d,
        ((∑ j'' : ZMod d, weylSymbol Ag (k + k') j'' • (dispOp (k + k') j'')ᴴ) *
          Ah * dispOp k j).trace :=
    (Fintype.sum_equiv (Equiv.addLeft k) _ _ fun _ ↦ rfl).symm
  rw [hk_shift]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
  have hj_shift : (∑ j'' : ZMod d,
      (weylSymbol Ag (k + k') j'' • (dispOp (k + k') j'')ᴴ * Ah * dispOp k j).trace) =
      ∑ j' : ZMod d,
        (weylSymbol Ag (k + k') (j + j') • (dispOp (k + k') (j + j'))ᴴ * Ah * dispOp k j).trace :=
    (Fintype.sum_equiv (Equiv.addLeft j) _ _ fun _ ↦ rfl).symm
  rw [hj_shift]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle,
    dispOp_conjTranspose hd, dispOp_mul hd, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, ← weylSymbol_def]
  have hk_eq : k + -(k + k') = -k' := by ring
  have hj_eq : j + -(j + j') = -j' := by ring
  have hexp : (2 : ZMod d)⁻¹ * (k * -(j + j') - -(k + k') * j) =
      (2 : ZMod d)⁻¹ * (k' * j - k * j') := by
    congr 1; ring
  rw [hk_eq, hj_eq, hexp]
  ring

/-- Direct discrete Moyal star product `(g ⋆ h)(m, n)` on `ZMod d × ZMod d`, defined by
transforming to reciprocal space, applying `twistedConv`, and inverting the 2D DFT. -/
def moyalStar [NeZero d] (g h : ZMod d → ZMod d → ℂ) (m n : ZMod d) : ℂ :=
  ((d : ℂ)⁻¹) * ∑ k : ZMod d, ∑ j : ZMod d,
    twistedConv
      (fun k' j' ↦ ((d : ℂ)⁻¹) * ∑ m' : ZMod d, ∑ n' : ZMod d,
        g m' n' * rootOfUnity (k' * m' - j' * n'))
      (fun k' j' ↦ ((d : ℂ)⁻¹) * ∑ m' : ZMod d, ∑ n' : ZMod d,
        h m' n' * rootOfUnity (k' * m' - j' * n'))
      k j * rootOfUnity (j * n - k * m)

/-- The phase-space function of a matrix product `Ag * Ah` equals the discrete Moyal star
product `moyalStar (phaseSpaceFn Ag) (phaseSpaceFn Ah)` for odd `d`. -/
theorem moyalStar_phaseSpaceFn_mul [NeZero d] (hd : Odd d)
    (Ag Ah : Matrix (ZMod d) (ZMod d) ℂ) (m n : ZMod d) :
    phaseSpaceFn (Ag * Ah) m n = moyalStar (phaseSpaceFn Ag) (phaseSpaceFn Ah) m n := by
  rw [phaseSpaceFn_def, moyalStar]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [twistedConv_weylSymbol_mul hd]
  have hg : (fun k' j' ↦ ((d : ℂ)⁻¹) * ∑ m' : ZMod d, ∑ n' : ZMod d,
      phaseSpaceFn Ag m' n' * rootOfUnity (k' * m' - j' * n')) = weylSymbol Ag := by
    ext k' j'; exact (weylSymbol_eq_sum_phaseSpaceFn Ag k' j').symm
  have hh : (fun k' j' ↦ ((d : ℂ)⁻¹) * ∑ m' : ZMod d, ∑ n' : ZMod d,
      phaseSpaceFn Ah m' n' * rootOfUnity (k' * m' - j' * n')) = weylSymbol Ah := by
    ext k' j'; exact (weylSymbol_eq_sum_phaseSpaceFn Ah k' j').symm
  rw [hg, hh]

end TwistedConvolution

/-! ### 2. Weyl-space evolution kernel and direct Wigner propagator -/

section WignerPropagator

variable {d : ℕ}

/-- Weyl-space evolution kernel `G̃_W(k', j'; k, j)` propagating Weyl symbols under
`ρ(t) = U ρ(0) U†`. -/
def weylSpaceKernel [NeZero d] (U : Matrix (ZMod d) (ZMod d) ℂ) (k' j' k j : ZMod d) : ℂ :=
  ((d : ℂ)⁻¹) ^ 2 * ∑ k'' : ZMod d, ∑ j'' : ZMod d,
    rootOfUnity ((2 : ZMod d)⁻¹ * (k'' * (j' + j) - j'' * (k' + k))) *
      weylSymbol U (k' + k'') (j' + j'') * star (weylSymbol U (k'' + k) (j'' + j))

/-- Definitional expansion of `weylSpaceKernel`. -/
theorem weylSpaceKernel_def [NeZero d] (U : Matrix (ZMod d) (ZMod d) ℂ) (k' j' k j : ZMod d) :
    weylSpaceKernel U k' j' k j =
      ((d : ℂ)⁻¹) ^ 2 * ∑ k'' : ZMod d, ∑ j'' : ZMod d,
        rootOfUnity ((2 : ZMod d)⁻¹ * (k'' * (j' + j) - j'' * (k' + k))) *
          weylSymbol U (k' + k'') (j' + j'') * star (weylSymbol U (k'' + k) (j'' + j)) :=
  rfl

/-- Evolution of Weyl symbols under conjugation `U * ρ * Uᴴ` via `weylSpaceKernel` for odd `d`. -/
theorem weylSymbol_conj_conjTranspose_eq_sum_weylSpaceKernel [NeZero d] (hd : Odd d)
    (U ρ : Matrix (ZMod d) (ZMod d) ℂ) (k' j' : ZMod d) :
    weylSymbol (U * ρ * Uᴴ) k' j' =
      ∑ k : ZMod d, ∑ j : ZMod d, weylSpaceKernel U k' j' k j * weylSymbol ρ k j := by
  rw [twistedConv_weylSymbol_mul hd (U * ρ) Uᴴ k' j', twistedConv_def]
  simp_rw [twistedConv_weylSymbol_mul hd U ρ, twistedConv_def, weylSymbol_conjTranspose_neg hd U]
  unfold weylSpaceKernel
  have hinner : ∀ c e : ZMod d,
      (∑ a : ZMod d, ∑ b : ZMod d,
        rootOfUnity ((2 : ZMod d)⁻¹ * (a * (j' + e) - (k' + c) * b)) *
          weylSymbol U (k' + c + a) (j' + e + b) * weylSymbol ρ (-a) (-b)) =
      ∑ k : ZMod d, ∑ j : ZMod d,
        rootOfUnity ((2 : ZMod d)⁻¹ * ((-k) * (j' + e) - (k' + c) * (-j))) *
          weylSymbol U (k' + c + -k) (j' + e + -j) * weylSymbol ρ k j := fun c e ↦ by
    refine (Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun k ↦ ?_).symm
    refine (Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ fun j ↦ ?_).symm
    simp
  simp_rw [hinner, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext x; arg 2; ext x_1
    rw [Finset.mul_sum]
    arg 2; ext i
    rw [Finset.mul_sum]
  conv_lhs => rw [sum_pair_comm']
  refine Finset.sum_congr rfl fun k'' _ ↦ Finset.sum_congr rfl fun j'' _ ↦ ?_
  refine (Fintype.sum_equiv (Equiv.addRight k'') _ _ fun k ↦ ?_).symm
  dsimp only [Equiv.coe_addRight]
  have hshift_j :
      (∑ j : ZMod d,
        (↑d)⁻¹ *
          (rootOfUnity ((2 : ZMod d)⁻¹ * ((k + k'') * j' - k' * j)) *
            ((↑d)⁻¹ *
              (rootOfUnity ((2 : ZMod d)⁻¹ * ((-k'') * (j' + j) - (k' + (k + k'')) * (-j''))) *
                weylSymbol U (k' + (k + k'') + -k'') (j' + j + -j'') * weylSymbol ρ k'' j'')) *
            star (weylSymbol U (k + k'') j))) =
      ∑ j : ZMod d,
        (↑d)⁻¹ *
          (rootOfUnity ((2 : ZMod d)⁻¹ * ((k + k'') * j' - k' * (j + j''))) *
            ((↑d)⁻¹ *
              (rootOfUnity
                  ((2 : ZMod d)⁻¹ * ((-k'') * (j' + (j + j'')) - (k' + (k + k'')) * (-j''))) *
                weylSymbol U (k' + (k + k'') + -k'') (j' + (j + j'') + -j'') *
                weylSymbol ρ k'' j'')) *
            star (weylSymbol U (k + k'') (j + j''))) :=
    (Fintype.sum_equiv (Equiv.addRight j'') _ _ fun j ↦ by simp).symm
  rw [hshift_j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  symm
  have hk_eq : k' + (k + k'') + -k'' = k' + k := by ring
  have hj_eq : j' + (j + j'') + -j'' = j' + j := by ring
  have hexp : rootOfUnity ((2 : ZMod d)⁻¹ * ((k + k'') * j' - k' * (j + j''))) *
      rootOfUnity ((2 : ZMod d)⁻¹ * ((-k'') * (j' + (j + j'')) - (k' + (k + k'')) * (-j''))) =
      rootOfUnity ((2 : ZMod d)⁻¹ * (k * (j' + j'') - j * (k' + k''))) := by
    rw [← rootOfUnity_add]
    congr 2; ring
  rw [hk_eq, hj_eq]
  calc ((d : ℂ)⁻¹) * (rootOfUnity ((2 : ZMod d)⁻¹ * ((k + k'') * j' - k' * (j + j''))) *
        (((d : ℂ)⁻¹) *
          (rootOfUnity ((2 : ZMod d)⁻¹ * ((-k'') * (j' + (j + j'')) - (k' + (k + k'')) * (-j''))) *
            weylSymbol U (k' + k) (j' + j) * weylSymbol ρ k'' j'')) *
        star (weylSymbol U (k + k'') (j + j'')))
      = ((d : ℂ)⁻¹) ^ 2 *
          ((rootOfUnity ((2 : ZMod d)⁻¹ * ((k + k'') * j' - k' * (j + j''))) *
            rootOfUnity
              ((2 : ZMod d)⁻¹ * ((-k'') * (j' + (j + j'')) - (k' + (k + k'')) * (-j'')))) *
            weylSymbol U (k' + k) (j' + j) * star (weylSymbol U (k + k'') (j + j''))) *
          weylSymbol ρ k'' j'' := by ring
    _ = ((d : ℂ)⁻¹) ^ 2 *
          (rootOfUnity ((2 : ZMod d)⁻¹ * (k * (j' + j'') - j * (k' + k''))) *
            weylSymbol U (k' + k) (j' + j) * star (weylSymbol U (k + k'') (j + j''))) *
          weylSymbol ρ k'' j'' := by rw [hexp]

/-- Discrete symplectic form `μ ∧ ν = m ν₂ - n ν₁` on `ZMod d × ZMod d`. -/
def symplecticProd (μ ν : ZMod d × ZMod d) : ZMod d :=
  μ.1 * ν.2 - μ.2 * ν.1

/-- Evaluation of `symplecticProd`. -/
@[simp, grind =]
theorem symplecticProd_apply (m₁ n₁ m₂ n₂ : ZMod d) :
    symplecticProd (m₁, n₁) (m₂, n₂) = m₁ * n₂ - n₁ * m₂ := rfl

/-- Self-annihilation `μ ∧ μ = 0` of the discrete symplectic form. -/
@[simp]
theorem symplecticProd_self (μ : ZMod d × ZMod d) :
    symplecticProd μ μ = 0 := by
  simp [symplecticProd, mul_comm]

/-- Skew-symmetry `μ ∧ ν = -(ν ∧ μ)` of the discrete symplectic form. -/
theorem symplecticProd_skew (μ ν : ZMod d × ZMod d) :
    symplecticProd μ ν = -symplecticProd ν μ := by
  simp only [symplecticProd]; ring

/-- Direct discrete Wigner propagator `G_W(m', n'; m, n)` on `ZMod d × ZMod d`, given by
`(1 / d²) ∑_{m̃, ñ} ω^{-2[m̃(n' - n) - ñ(m' - m)]} U_W(m̃ + m, ñ + n)` times
`conj(U_W(m' - m̃, n' - ñ))`. -/
def wignerPropagator [NeZero d] (U : Matrix (ZMod d) (ZMod d) ℂ) (m' n' m n : ZMod d) : ℂ :=
  ((d : ℂ)⁻¹) ^ 2 * ∑ mt : ZMod d, ∑ nt : ZMod d,
    rootOfUnity (-(2 : ZMod d) * (mt * (n' - n) - nt * (m' - m))) *
      phaseSpaceFn U (mt + m) (nt + n) * star (phaseSpaceFn U (m' - mt) (n' - nt))

/-- Definitional expansion of `wignerPropagator`. -/
theorem wignerPropagator_def [NeZero d] (U : Matrix (ZMod d) (ZMod d) ℂ) (m' n' m n : ZMod d) :
    wignerPropagator U m' n' m n =
      ((d : ℂ)⁻¹) ^ 2 * ∑ mt : ZMod d, ∑ nt : ZMod d,
        rootOfUnity (-(2 : ZMod d) * (mt * (n' - n) - nt * (m' - m))) *
          phaseSpaceFn U (mt + m) (nt + n) * star (phaseSpaceFn U (m' - mt) (n' - nt)) :=
  rfl

/-- Symplectic form of the discrete Wigner propagator:
`G_W(μ', μ) = (1 / d²) ∑_{μ̃} ω^{2 (μ' - μ) ∧ μ̃} U_W(μ + μ̃) conj(U_W(μ' - μ̃))`. -/
theorem wignerPropagator_eq_symplectic [NeZero d]
    (U : Matrix (ZMod d) (ZMod d) ℂ) (m' n' m n : ZMod d) :
    wignerPropagator U m' n' m n =
      ((d : ℂ)⁻¹) ^ 2 * ∑ μt : ZMod d × ZMod d,
        rootOfUnity ((2 : ZMod d) * symplecticProd (m' - m, n' - n) μt) *
          phaseSpaceFn U (m + μt.1) (n + μt.2) * star (phaseSpaceFn U (m' - μt.1) (n' - μt.2)) := by
  rw [wignerPropagator_def, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun mt _ ↦ ?_
  refine Finset.sum_congr rfl fun nt _ ↦ ?_
  have hexp : -(2 : ZMod d) * (mt * (n' - n) - nt * (m' - m)) =
      (2 : ZMod d) * symplecticProd (m' - m, n' - n) (mt, nt) := by
    simp only [symplecticProd_apply]; ring
  rw [hexp, add_comm mt m, add_comm nt n]

/-- Fourier-inversion identity relating `wignerPropagator` to `weylSpaceKernel` for odd `d`. -/
theorem wignerPropagator_eq_fourier_weylSpaceKernel [NeZero d] (hd : Odd d)
    (U : Matrix (ZMod d) (ZMod d) ℂ) (m' n' m n : ZMod d) :
    wignerPropagator U m' n' m n =
      ((d : ℂ)⁻¹) ^ 2 * ∑ k' : ZMod d, ∑ j' : ZMod d, ∑ k : ZMod d, ∑ j : ZMod d,
        weylSpaceKernel U k' j' k j * rootOfUnity (j' * n' - k' * m' + k * m - j * n) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  set inv2 : ZMod d := (2 : ZMod d)⁻¹
  have h2 : (2 : ZMod d) * inv2 = 1 := two_mul_two_inv_zmod hd
  have h2' : inv2 * (2 : ZMod d) = 1 := two_inv_mul_two_zmod hd
  unfold weylSpaceKernel
  simp_rw [weylSymbol_eq_sum_phaseSpaceFn U]
  simp only [star_mul', star_inv₀, star_natCast, star_sum,
    rootOfUnity_star, Finset.mul_sum, Finset.sum_mul]
  -- Move `(k'', j'')` to the outside of `(k', j', k, j)`
  have hstep1 : (∑ k' : ZMod d, ∑ j' : ZMod d, ∑ k : ZMod d, ∑ j : ZMod d,
      ∑ k'' : ZMod d, ∑ j'' : ZMod d, ∑ x' : ZMod d, ∑ y' : ZMod d, ∑ x : ZMod d, ∑ y : ZMod d,
        ((d : ℂ)⁻¹) ^ 2 * (((d : ℂ)⁻¹) ^ 2 *
          (rootOfUnity (inv2 * (k'' * (j' + j) - j'' * (k' + k))) *
            (((d : ℂ)⁻¹) * (phaseSpaceFn U x y * rootOfUnity ((k' + k'') * x - (j' + j'') * y))) *
            (((d : ℂ)⁻¹) * (star (phaseSpaceFn U x' y') *
              rootOfUnity (-((k'' + k) * x' - (j'' + j) * y'))))) *
          rootOfUnity (j' * n' - k' * m' + k * m - j * n))) =
      ((d : ℂ)⁻¹) ^ 6 * ∑ k'' : ZMod d, ∑ j'' : ZMod d,
        ∑ x : ZMod d, ∑ y : ZMod d, ∑ x' : ZMod d, ∑ y' : ZMod d,
          phaseSpaceFn U x y * star (phaseSpaceFn U x' y') *
            rootOfUnity (k'' * (x - x') - j'' * (y - y')) *
            ((∑ k' : ZMod d, rootOfUnity ((x - m' - inv2 * j'') * k')) *
             (∑ j' : ZMod d, rootOfUnity ((n' - y + inv2 * k'') * j')) *
             (∑ k : ZMod d, rootOfUnity ((m - x' - inv2 * j'') * k)) *
             (∑ j : ZMod d, rootOfUnity ((y' - n + inv2 * k'') * j))) := by
    -- Swap `(k, j)` with `(k'', j'')`
    conv_lhs =>
      arg 2; ext k'
      arg 2; ext j'
      rw [sum_pair_comm']
    -- Swap `(k', j')` with `(k'', j'')`
    rw [sum_pair_comm']
    conv_rhs =>
      rw [Finset.mul_sum]
      arg 2; ext k''
      rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k'' _ ↦ Finset.sum_congr rfl fun j'' _ ↦ ?_
    -- Inside `(k'', j'')`, swap `(k', j')` with `(x', y')` and `(x, y)`
    conv_lhs =>
      arg 2; ext k'
      arg 2; ext j'
      rw [sum_pair_comm']
      arg 2; ext x'
      arg 2; ext y'
      rw [sum_pair_comm']
    rw [sum_pair_comm']
    conv_lhs =>
      arg 2; ext x'
      arg 2; ext y'
      rw [sum_pair_comm']
    -- Swap `(x', y')` and `(x, y)` so `(x, y)` is outside `(x', y')`
    rw [sum_pair_comm']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    have hterm : ∀ k' j' k j : ZMod d,
        ((d : ℂ)⁻¹) ^ 2 * (((d : ℂ)⁻¹) ^ 2 *
          (rootOfUnity (inv2 * (k'' * (j' + j) - j'' * (k' + k))) *
            (((d : ℂ)⁻¹) * (phaseSpaceFn U x y * rootOfUnity ((k' + k'') * x - (j' + j'') * y))) *
            (((d : ℂ)⁻¹) * (star (phaseSpaceFn U x' y') *
              rootOfUnity (-((k'' + k) * x' - (j'' + j) * y'))))) *
          rootOfUnity (j' * n' - k' * m' + k * m - j * n)) =
        ((d : ℂ)⁻¹) ^ 6 *
          (phaseSpaceFn U x y * star (phaseSpaceFn U x' y') *
            rootOfUnity (k'' * (x - x') - j'' * (y - y')) *
            (rootOfUnity ((x - m' - inv2 * j'') * k') *
             rootOfUnity ((n' - y + inv2 * k'') * j') *
             rootOfUnity ((m - x' - inv2 * j'') * k) *
             rootOfUnity ((y' - n + inv2 * k'') * j))) := fun k' j' k j ↦ by
      have hexp :
          rootOfUnity (inv2 * (k'' * (j' + j) - j'' * (k' + k))) *
            rootOfUnity ((k' + k'') * x - (j' + j'') * y) *
            rootOfUnity (-((k'' + k) * x' - (j'' + j) * y')) *
            rootOfUnity (j' * n' - k' * m' + k * m - j * n) =
          rootOfUnity (k'' * (x - x') - j'' * (y - y')) *
            (rootOfUnity ((x - m' - inv2 * j'') * k') *
             rootOfUnity ((n' - y + inv2 * k'') * j') *
             rootOfUnity ((m - x' - inv2 * j'') * k) *
             rootOfUnity ((y' - n + inv2 * k'') * j)) := by
        rw [← rootOfUnity_add, ← rootOfUnity_add, ← rootOfUnity_add,
          ← rootOfUnity_add, ← rootOfUnity_add, ← rootOfUnity_add, ← rootOfUnity_add]
        congr 1; ring
      calc ((d : ℂ)⁻¹) ^ 2 * (((d : ℂ)⁻¹) ^ 2 *
            (rootOfUnity (inv2 * (k'' * (j' + j) - j'' * (k' + k))) *
              (((d : ℂ)⁻¹) * (phaseSpaceFn U x y * rootOfUnity ((k' + k'') * x - (j' + j'') * y))) *
              (((d : ℂ)⁻¹) * (star (phaseSpaceFn U x' y') *
                rootOfUnity (-((k'' + k) * x' - (j'' + j) * y'))))) *
            rootOfUnity (j' * n' - k' * m' + k * m - j * n))
          = ((d : ℂ)⁻¹) ^ 6 *
              (phaseSpaceFn U x y * star (phaseSpaceFn U x' y') *
                (rootOfUnity (inv2 * (k'' * (j' + j) - j'' * (k' + k))) *
                  rootOfUnity ((k' + k'') * x - (j' + j'') * y) *
                  rootOfUnity (-((k'' + k) * x' - (j'' + j) * y')) *
                  rootOfUnity (j' * n' - k' * m' + k * m - j * n))) := by ring
        _ = ((d : ℂ)⁻¹) ^ 6 *
              (phaseSpaceFn U x y * star (phaseSpaceFn U x' y') *
                rootOfUnity (k'' * (x - x') - j'' * (y - y')) *
                (rootOfUnity ((x - m' - inv2 * j'') * k') *
                 rootOfUnity ((n' - y + inv2 * k'') * j') *
                 rootOfUnity ((m - x' - inv2 * j'') * k) *
                 rootOfUnity ((y' - n + inv2 * k'') * j))) := by
            rw [hexp]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [show (2 : ZMod d)⁻¹ = inv2 from rfl, hstep1]
  simp_rw [sum_rootOfUnity_mul]
  have hcollapse : ∀ k'' j'' : ZMod d,
      (∑ x : ZMod d, ∑ y : ZMod d, ∑ x' : ZMod d, ∑ y' : ZMod d,
        phaseSpaceFn U x y * star (phaseSpaceFn U x' y') *
          rootOfUnity (k'' * (x - x') - j'' * (y - y')) *
          ((if x - m' - inv2 * j'' = 0 then (d : ℂ) else 0) *
           (if n' - y + inv2 * k'' = 0 then (d : ℂ) else 0) *
           (if m - x' - inv2 * j'' = 0 then (d : ℂ) else 0) *
           (if y' - n + inv2 * k'' = 0 then (d : ℂ) else 0))) =
      (d : ℂ) ^ 4 *
        (rootOfUnity (k'' * (m' - m) - j'' * (n' - n)) *
          phaseSpaceFn U (m' + inv2 * j'') (n' + inv2 * k'') *
          star (phaseSpaceFn U (m - inv2 * j'') (n - inv2 * k''))) := by
    intro k'' j''
    rw [Finset.sum_eq_single (m' + inv2 * j'')]
    · rw [Finset.sum_eq_single (n' + inv2 * k'')]
      · rw [Finset.sum_eq_single (m - inv2 * j'')]
        · rw [Finset.sum_eq_single (n - inv2 * k'')]
          · have h1 : m' + inv2 * j'' - m' - inv2 * j'' = 0 := by ring
            have h2a : n' - (n' + inv2 * k'') + inv2 * k'' = 0 := by ring
            have h3 : m - (m - inv2 * j'') - inv2 * j'' = 0 := by ring
            have h4 : n - inv2 * k'' - n + inv2 * k'' = 0 := by ring
            simp only [h1, h2a, h3, h4, ite_true]
            have hexp : k'' * (m' + inv2 * j'' - (m - inv2 * j'')) -
                j'' * (n' + inv2 * k'' - (n - inv2 * k'')) =
                k'' * (m' - m) - j'' * (n' - n) := by ring
            rw [hexp]; ring
          · intro y' _ hy'
            have hne : y' - n + inv2 * k'' ≠ 0 := fun h ↦ hy' (by linear_combination h)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro x' _ hx'
          have hne : m - x' - inv2 * j'' ≠ 0 := fun h ↦ hx' (by linear_combination -h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy
        have hne : n' - y + inv2 * k'' ≠ 0 := fun h ↦ hy (by linear_combination -h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx
      have hne : x - m' - inv2 * j'' ≠ 0 := fun h ↦ hx (by linear_combination h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hcollapse]
  rw [wignerPropagator_def]
  let heq_m : Equiv.Perm (ZMod d) :=
    { toFun := fun mt ↦ (2 : ZMod d) * (mt + (m - m'))
      invFun := fun j'' ↦ inv2 * j'' - (m - m')
      left_inv := fun mt ↦ by
        calc inv2 * ((2 : ZMod d) * (mt + (m - m'))) - (m - m')
            = (inv2 * (2 : ZMod d)) * (mt + (m - m')) - (m - m') := by ring
          _ = mt := by rw [h2']; ring
      right_inv := fun j'' ↦ by
        calc (2 : ZMod d) * (inv2 * j'' - (m - m') + (m - m'))
            = ((2 : ZMod d) * inv2) * j'' := by ring
          _ = j'' := by rw [h2]; ring }
  let heq_n : Equiv.Perm (ZMod d) :=
    { toFun := fun nt ↦ (2 : ZMod d) * (nt + (n - n'))
      invFun := fun k'' ↦ inv2 * k'' - (n - n')
      left_inv := fun nt ↦ by
        calc inv2 * ((2 : ZMod d) * (nt + (n - n'))) - (n - n')
            = (inv2 * (2 : ZMod d)) * (nt + (n - n')) - (n - n') := by ring
          _ = nt := by rw [h2']; ring
      right_inv := fun k'' ↦ by
        calc (2 : ZMod d) * (inv2 * k'' - (n - n') + (n - n'))
            = ((2 : ZMod d) * inv2) * k'' := by ring
          _ = k'' := by rw [h2]; ring }
  rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext mt
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.mul_sum]
    arg 2; ext k''
    rw [Finset.mul_sum]
  refine Fintype.sum_equiv heq_n _ _ fun nt ↦ ?_
  refine Fintype.sum_equiv heq_m _ _ fun mt ↦ ?_
  simp only [heq_m, heq_n, Equiv.coe_fn_mk]
  have hm1 : m' + inv2 * ((2 : ZMod d) * (mt + (m - m'))) = mt + m := by
    calc m' + inv2 * ((2 : ZMod d) * (mt + (m - m')))
        = m' + (inv2 * (2 : ZMod d)) * (mt + (m - m')) := by ring
      _ = mt + m := by rw [h2']; ring
  have hn1 : n' + inv2 * ((2 : ZMod d) * (nt + (n - n'))) = nt + n := by
    calc n' + inv2 * ((2 : ZMod d) * (nt + (n - n')))
        = n' + (inv2 * (2 : ZMod d)) * (nt + (n - n')) := by ring
      _ = nt + n := by rw [h2']; ring
  have hm2 : m - inv2 * ((2 : ZMod d) * (mt + (m - m'))) = m' - mt := by
    calc m - inv2 * ((2 : ZMod d) * (mt + (m - m')))
        = m - (inv2 * (2 : ZMod d)) * (mt + (m - m')) := by ring
      _ = m' - mt := by rw [h2']; ring
  have hn2 : n - inv2 * ((2 : ZMod d) * (nt + (n - n'))) = n' - nt := by
    calc n - inv2 * ((2 : ZMod d) * (nt + (n - n')))
        = n - (inv2 * (2 : ZMod d)) * (nt + (n - n')) := by ring
      _ = n' - nt := by rw [h2']; ring
  have hexp : (2 : ZMod d) * (nt + (n - n')) * (m' - m) -
      (2 : ZMod d) * (mt + (m - m')) * (n' - n) =
      -(2 : ZMod d) * (mt * (n' - n) - nt * (m' - m)) := by ring
  rw [hm1, hn1, hm2, hn2, hexp]
  field_simp [hd_ne]

/-- Propagation of the discrete Wigner function under conjugation `U * ρ * Uᴴ` via
`wignerPropagator` for odd `d`. -/
theorem wignerFnComplex_conj_conjTranspose_eq_sum_wignerPropagator [NeZero d] (hd : Odd d)
    (U ρ : Matrix (ZMod d) (ZMod d) ℂ) (m' n' : ZMod d) :
    wignerFnComplex (U * ρ * Uᴴ) m' n' =
      ∑ m : ZMod d, ∑ n : ZMod d, wignerPropagator U m' n' m n * wignerFnComplex ρ m n := by
  rw [wignerFnComplex_def]
  simp_rw [weylSymbol_conj_conjTranspose_eq_sum_weylSpaceKernel hd U ρ,
    weylSymbol_eq_sum_phaseSpaceFn ρ, Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ k' j' k j m n : ZMod d,
      ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) * (weylSpaceKernel U k' j' k j *
        (((d : ℂ)⁻¹) * (phaseSpaceFn ρ m n * rootOfUnity (k * m - j * n))) *
        rootOfUnity (j' * n' - k' * m'))) =
      (((d : ℂ)⁻¹) ^ 2 * (weylSpaceKernel U k' j' k j *
        rootOfUnity (j' * n' - k' * m' + k * m - j * n))) *
      (((d : ℂ)⁻¹) * phaseSpaceFn ρ m n) := fun k' j' k j m n ↦ by
    have hexp : rootOfUnity (k * m - j * n) * rootOfUnity (j' * n' - k' * m') =
        rootOfUnity (j' * n' - k' * m' + k * m - j * n) := by
      rw [← rootOfUnity_add]; congr 1; ring
    calc ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) * (weylSpaceKernel U k' j' k j *
          (((d : ℂ)⁻¹) * (phaseSpaceFn ρ m n * rootOfUnity (k * m - j * n))) *
          rootOfUnity (j' * n' - k' * m')))
        = (((d : ℂ)⁻¹) ^ 2 * (weylSpaceKernel U k' j' k j *
            (rootOfUnity (k * m - j * n) * rootOfUnity (j' * n' - k' * m')))) *
          (((d : ℂ)⁻¹) * phaseSpaceFn ρ m n) := by ring
      _ = (((d : ℂ)⁻¹) ^ 2 * (weylSpaceKernel U k' j' k j *
            rootOfUnity (j' * n' - k' * m' + k * m - j * n))) *
          (((d : ℂ)⁻¹) * phaseSpaceFn ρ m n) := by rw [hexp]
  have hrewrite :
      (∑ k' : ZMod d, ∑ j' : ZMod d, ∑ k : ZMod d, ∑ j : ZMod d, ∑ m : ZMod d, ∑ n : ZMod d,
        ((d : ℂ)⁻¹) * (((d : ℂ)⁻¹) * (weylSpaceKernel U k' j' k j *
          (((d : ℂ)⁻¹) * (phaseSpaceFn ρ m n * rootOfUnity (k * m - j * n))) *
          rootOfUnity (j' * n' - k' * m')))) =
      ∑ k' : ZMod d, ∑ j' : ZMod d, ∑ k : ZMod d, ∑ j : ZMod d, ∑ m : ZMod d, ∑ n : ZMod d,
        (((d : ℂ)⁻¹) ^ 2 * (weylSpaceKernel U k' j' k j *
          rootOfUnity (j' * n' - k' * m' + k * m - j * n))) *
        (((d : ℂ)⁻¹) * phaseSpaceFn ρ m n) :=
    Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun j' _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
          hterm k' j' k j m n
  simp only [Finset.mul_sum]
  rw [hrewrite]
  conv_lhs =>
    arg 2; ext k'
    arg 2; ext j'
    rw [sum_pair_comm']
  rw [sum_pair_comm']
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [← wignerPropagator_eq_fourier_weylSpaceKernel hd, wignerFnComplex_def, phaseSpaceFn_def]

/-- Operational trace representation of the discrete Wigner propagator:
`G_W(m', n'; m, n) = (1 / d) Tr[Â(m', n') U Â(m, n) U†]` for odd `d`. -/
theorem wignerPropagator_eq_trace_phasePointOp [NeZero d] (hd : Odd d)
    (U : Matrix (ZMod d) (ZMod d) ℂ) (m' n' m n : ZMod d) :
    wignerPropagator U m' n' m n =
      ((d : ℂ)⁻¹) * (phasePointOp m' n' * U * phasePointOp m n * Uᴴ).trace := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have h := wignerFnComplex_conj_conjTranspose_eq_sum_wignerPropagator hd U (phasePointOp m n) m' n'
  have hpoint : ∀ a b : ZMod d,
      wignerFnComplex (phasePointOp (d := d) m n) a b =
        if a = m ∧ b = n then 1 else 0 := fun a b ↦ by
    rw [wignerFnComplex_eq_inv_card_mul_trace_phasePointOp hd, Matrix.trace_mul_comm,
      trace_phasePointOp_mul hd]
    by_cases hab : a = m ∧ b = n
    · simp [hab, inv_mul_cancel₀ hd_ne]
    · simp [hab]
  simp_rw [hpoint] at h
  rw [Finset.sum_eq_single m] at h
  · rw [Finset.sum_eq_single n] at h
    · simp only [and_self, ite_true, mul_one] at h
      rw [← h, wignerFnComplex_eq_inv_card_mul_trace_phasePointOp hd]
      congr 1
      calc (U * phasePointOp m n * Uᴴ * phasePointOp m' n').trace
          = (phasePointOp m' n' * (U * phasePointOp m n * Uᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = (phasePointOp m' n' * U * phasePointOp m n * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
    · intro b _ hb; simp [hb]
    · intro h0; exact (h0 (Finset.mem_univ n)).elim
  · intro a _ ha; simp [ha]
  · intro h0; exact (h0 (Finset.mem_univ m)).elim

/-- The discrete Wigner propagator `G_W(m', n'; m, n)` is real-valued for every matrix `U`
and odd `d`. -/
theorem wignerPropagator_im_eq_zero [NeZero d] (hd : Odd d)
    (U : Matrix (ZMod d) (ZMod d) ℂ) (m' n' m n : ZMod d) :
    (wignerPropagator U m' n' m n).im = 0 := by
  rw [wignerPropagator_eq_trace_phasePointOp hd]
  have htr_conj : star (phasePointOp m' n' * U * phasePointOp m n * Uᴴ).trace =
      (phasePointOp m' n' * U * phasePointOp m n * Uᴴ).trace := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (isHermitian_phasePointOp hd m' n').eq, (isHermitian_phasePointOp hd m n).eq]
    calc (U * (phasePointOp m n * (Uᴴ * phasePointOp m' n'))).trace
        = ((U * phasePointOp m n * Uᴴ) * phasePointOp m' n').trace := by
            simp only [Matrix.mul_assoc]
      _ = (phasePointOp m' n' * (U * phasePointOp m n * Uᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = (phasePointOp m' n' * U * phasePointOp m n * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
  have him : (phasePointOp m' n' * U * phasePointOp m n * Uᴴ).trace.im = 0 :=
    Complex.conj_eq_iff_im.mp htr_conj
  have hd_im : ((d : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  simp [Complex.mul_im, hd_im, him]

/-- Real-valued evolution equation `ρ_W(m', n'; t) = ∑_{m, n} G_W(m', n'; m, n) ρ_W(m, n; 0)`
for any Hermitian matrix `ρ` and odd `d`. -/
theorem wignerFn_conj_conjTranspose_eq_sum_wignerPropagator [NeZero d] (hd : Odd d)
    (U : Matrix (ZMod d) (ZMod d) ℂ) {ρ : Matrix (ZMod d) (ZMod d) ℂ} (hρ : ρ.IsHermitian)
    (m' n' : ZMod d) :
    wignerFn (U * ρ * Uᴴ) m' n' =
      ∑ m : ZMod d, ∑ n : ZMod d, (wignerPropagator U m' n' m n).re * wignerFn ρ m n := by
  have h := congrArg Complex.re
    (wignerFnComplex_conj_conjTranspose_eq_sum_wignerPropagator hd U ρ m' n')
  simpa [wignerFn_def, Complex.mul_re, wignerPropagator_im_eq_zero hd,
    wignerFnComplex_im_eq_zero_of_isHermitian hd hρ] using h

end WignerPropagator

end Papers.arxiv_2604_20776
