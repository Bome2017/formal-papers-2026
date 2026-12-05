module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonel Bixano, Victor Alberto
   Cruz-Barriguete, Guillermo López-Alvarez, V. G. Ibarra-Sierra, José Luis Cardoso, Juan Carlos
   Sandoval-Santana, Alejandro Kunold, "A Lie-Jordan Geometric Formulation of Lindblad Dynamics",
   arXiv:2607.04052 (v1), https://arxiv.org/abs/2607.04052. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04052.InternalTransports

/-!
# Superoperator-Block Derivation of the Dissipative Sandwich Term

This module formalizes Appendix A of *A Lie-Jordan Geometric Formulation of Lindblad Dynamics*
(`arXiv:2607.04052v1`), providing an independent Lie–Jordan superoperator-block derivation of the
first GKLS dissipative term $L_\alpha \rho L_\beta^\dagger$. It expresses left multiplication by
$L_\alpha$ and right multiplication by $L_\beta^\dagger$ via the operator-indexed Jordan and Lie
superoperators $\widetilde{e}_A$ and $e_A$, expands the composed sandwich superoperator into four
superoperator anticommutator blocks and four superoperator commutator blocks, evaluates all eight
blocks explicitly on Hilbert–Schmidt basis elements using the Lie–Jordan closure identities and
the mixed tensor $D_{\mu\nu\sigma}{}^\delta$, proves pairwise cancellation of the four commutator
blocks, combines the four anticommutator blocks into the sum of two ordered structure-constant
products, and applies associative compatibility to recover the ordered-product formula and the
Lindblad-resolved dissipative kernel expansion.

## Main declarations

- `Papers.«arxiv-2607.04052».mul_conjTranspose_eq_half_sub_superOpOf`,
  `Papers.«arxiv-2607.04052».mul_left_eq_half_add_superOpOf`,
  `Papers.«arxiv-2607.04052».sandwich_eq_factorized_superOp`: representation of
  $\rho L_\beta^\dagger$, $L_\alpha X$, and $L_\alpha \rho L_\beta^\dagger$ as factorized
  Lie–Jordan superoperators.
- `Papers.«arxiv-2607.04052».comp_eq_half_superOpAnticomm_add_superOpComm`,
  `Papers.«arxiv-2607.04052».sandwich_eq_eight_superOp_blocks`: decomposition of superoperator
  composition and complete eight-block Lie–Jordan expansion of $L_\alpha \rho L_\beta^\dagger$.
- `Papers.«arxiv-2607.04052».superOpAnticomm_jordan_jordan_basis`,
  `Papers.«arxiv-2607.04052».superOpAnticomm_jordan_lie_basis`,
  `Papers.«arxiv-2607.04052».superOpAnticomm_lie_jordan_basis`,
  `Papers.«arxiv-2607.04052».superOpAnticomm_lie_lie_basis`: explicit evaluation of the four
  anticommutator blocks on $h_\sigma$.
- `Papers.«arxiv-2607.04052».superOpComm_jordan_jordan_basis`,
  `Papers.«arxiv-2607.04052».superOpComm_jordan_lie_basis`,
  `Papers.«arxiv-2607.04052».superOpComm_lie_jordan_basis`,
  `Papers.«arxiv-2607.04052».superOpComm_lie_lie_basis`,
  `Papers.«arxiv-2607.04052».commutator_blocks_cancel`: explicit evaluation of the four commutator
  blocks via closure identities and their pairwise operator-level cancellation.
- `Papers.«arxiv-2607.04052».sandwich_eq_two_orderings`,
  `Papers.«arxiv-2607.04052».sandwich_eq_BC_expanded_via_blocks`,
  `Papers.«arxiv-2607.04052».physicalDissipatorBlock_eq_sum_kernel`: two-ordering anticommutator
  formula, associative reduction to the single ordered-product expansion, and physical block
  kernel representation.

## Source correspondence

- `paper-arxiv.tex` (`\label{App:SuperoperatorBlocks}`):
  - Factorized superoperator representation (`\eqref{eq:App-LrhoL-factorized}`):
    `mul_conjTranspose_eq_half_sub_superOpOf`, `mul_left_eq_half_add_superOpOf`,
    `coframe_conjTranspose_eq_starRingEnd`, `lieSuperOpOf_conjTranspose_eq_sum`,
    `jordanSuperOpOf_conjTranspose_eq_sum`, `sandwich_eq_factorized_superOp`.
  - Eight-block superoperator expansion (`\eqref{eq:LrhoL-super-expanded}`):
    `comp_eq_half_superOpAnticomm_add_superOpComm`, `sandwich_eq_eight_superOp_blocks`.
  - Basis evaluation of the eight blocks and commutator cancellation:
    `superOpAnticomm_jordan_jordan_basis`, `superOpAnticomm_jordan_lie_basis_BC`,
    `superOpAnticomm_jordan_lie_basis`, `superOpAnticomm_lie_jordan_basis_BC`,
    `superOpAnticomm_lie_jordan_basis`, `superOpAnticomm_lie_lie_basis`,
    `superOpComm_jordan_jordan_basis`, `superOpComm_jordan_lie_basis`,
    `superOpComm_lie_jordan_basis`, `superOpComm_lie_lie_basis`,
    `commutator_blocks_scalar_cancel`, `commutator_blocks_cancel`.
  - Two-ordering formula, associative collapse, and kernel contraction
    (`\eqref{eq:App-LrhoL-two-orderings}`, `\eqref{eq:App-LrhoL-BC-expanded}`):
    `sandwich_eq_two_orderings`, `sandwich_eq_BC_expanded_via_blocks`,
    `physicalDissipatorBlock_eq_sum_kernel`.
-/

public section

namespace Papers.arxiv_2607_04052

open scoped Matrix ComplexConjugate

section FactorizedAndEightBlock

/-- Decomposition of the composition of two superoperators into half their anticommutator plus
half their commutator: $A \circ B = \frac{1}{2}(\{A, B\} + [A, B])$. -/
theorem comp_eq_half_superOpAnticomm_add_superOpComm {ι : Type*}
    (A B : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    A.comp B = (1 / 2 : ℂ) • (superOpAnticomm A B + superOpComm A B) := by
  refine LinearMap.ext fun X => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    superOpAnticomm_apply, superOpComm_apply]
  have hsum : A (B X) + B (A X) + (A (B X) - B (A X)) = (2 : ℂ) • A (B X) := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Right multiplication by $L_\beta^\dagger$ expressed through the Jordan and Lie superoperators
of $L_\beta^\dagger$:
$\rho L_\beta^\dagger = \frac{1}{2}(\widetilde{e}_{L_\beta^\dagger} -
e_{L_\beta^\dagger})(\rho)$. -/
theorem mul_conjTranspose_eq_half_sub_superOpOf {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (L : α → Matrix ι ι ℂ) (b : α) (ρ : Matrix ι ι ℂ) :
    ρ * (L b)ᴴ = (1 / 2 : ℂ) • (jordanSuperOpOf h (L b)ᴴ - lieSuperOpOf h (L b)ᴴ) ρ := by
  rw [mul_eq_half_opAnticomm_add_opComm ρ (L b)ᴴ, opAnticomm_comm ρ (L b)ᴴ, opComm_skew ρ (L b)ᴴ,
    ← sub_eq_add_neg, LinearMap.sub_apply, jordanSuperOpOf_apply hh, lieSuperOpOf_apply hh]

/-- Left multiplication by $L_\alpha$ expressed through the Jordan and Lie superoperators of
$L_\alpha$: $L_\alpha X = \frac{1}{2}(\widetilde{e}_{L_\alpha} + e_{L_\alpha})(X)$. -/
theorem mul_left_eq_half_add_superOpOf {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (L : α → Matrix ι ι ℂ) (a : α) (X : Matrix ι ι ℂ) :
    L a * X = (1 / 2 : ℂ) • (jordanSuperOpOf h (L a) + lieSuperOpOf h (L a)) X := by
  rw [mul_eq_half_opAnticomm_add_opComm (L a) X, LinearMap.add_apply, jordanSuperOpOf_apply hh,
    lieSuperOpOf_apply hh]

/-- Coframe coordinates of the Hermitian adjoint $X^\dagger$ in a Hermitian Hilbert–Schmidt
orthonormal basis: $\theta^\nu(X^\dagger) = \overline{\theta^\nu(X)}$. -/
theorem coframe_conjTranspose_eq_starRingEnd {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (X : Matrix ι ι ℂ) (ν : κ) :
    coframe h ν (Xᴴ) = starRingEnd ℂ (coframe h ν X) := by
  exact ((eq_sum_iff_eq_coframe hh.isHSOrthonormalBasis (Xᴴ)
    (fun μ => starRingEnd ℂ (coframe h μ X))).mp (conjTranspose_eq_sum_coframe hh X) ν).symm

/-- Basis expansion of the adjoint Lie superoperator $e_{L_\beta^\dagger} =
\sum_\nu \overline{\ell_\beta{}^\nu} e_\nu$ in a Hermitian Hilbert–Schmidt basis. -/
theorem lieSuperOpOf_conjTranspose_eq_sum {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (b : α) :
    lieSuperOpOf h (L b)ᴴ = ∑ ν : κ, starRingEnd ℂ (coframe h ν (L b)) • lieSuperOp h ν := by
  rw [lieSuperOpOf_def]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [coframe_conjTranspose_eq_starRingEnd hh]

/-- Basis expansion of the adjoint Jordan superoperator $\widetilde{e}_{L_\beta^\dagger} =
\sum_\nu \overline{\ell_\beta{}^\nu} \widetilde{e}_\nu$ in a Hermitian Hilbert–Schmidt basis. -/
theorem jordanSuperOpOf_conjTranspose_eq_sum {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (b : α) :
    jordanSuperOpOf h (L b)ᴴ =
      ∑ ν : κ, starRingEnd ℂ (coframe h ν (L b)) • jordanSuperOp h ν := by
  rw [jordanSuperOpOf_def]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [coframe_conjTranspose_eq_starRingEnd hh]

/-- Factorized superoperator product representation of the dissipative sandwich term:
$L_\alpha \rho L_\beta^\dagger = \frac{1}{4}((\widetilde{e}_{L_\alpha} + e_{L_\alpha}) \circ
(\widetilde{e}_{L_\beta^\dagger} - e_{L_\beta^\dagger}))(\rho)$. -/
theorem sandwich_eq_factorized_superOp {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (ρ : Matrix ι ι ℂ) :
    L a * ρ * (L b)ᴴ =
      (1 / 4 : ℂ) •
        ((jordanSuperOpOf h (L a) + lieSuperOpOf h (L a)).comp
          (jordanSuperOpOf h (L b)ᴴ - lieSuperOpOf h (L b)ᴴ)) ρ := by
  rw [Matrix.mul_assoc, mul_conjTranspose_eq_half_sub_superOpOf hh L b ρ, Matrix.mul_smul,
    mul_left_eq_half_add_superOpOf hh L a, LinearMap.comp_apply, smul_smul]
  norm_num

/-- Complete eight-block Lie–Jordan superoperator decomposition of $L_\alpha \rho L_\beta^\dagger$
into four anticommutator blocks and four commutator blocks. -/
theorem sandwich_eq_eight_superOp_blocks {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (ρ : Matrix ι ι ℂ) :
    L a * ρ * (L b)ᴴ =
      (1 / 8 : ℂ) •
        (superOpAnticomm (jordanSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
          superOpAnticomm (jordanSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) +
          superOpAnticomm (lieSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
          superOpAnticomm (lieSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) +
          superOpComm (jordanSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
          superOpComm (jordanSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) +
          superOpComm (lieSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
          superOpComm (lieSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ)) ρ := by
  rw [sandwich_eq_factorized_superOp hh L a b ρ]
  set JA := jordanSuperOpOf h (L a)
  set EA := lieSuperOpOf h (L a)
  set JB := jordanSuperOpOf h (L b)ᴴ
  set EB := lieSuperOpOf h (L b)ᴴ
  have hexp : (JA + EA).comp (JB - EB) =
      JA.comp JB - JA.comp EB + EA.comp JB - EA.comp EB := by
    refine LinearMap.ext fun X => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, map_sub]
    abel
  rw [hexp, comp_eq_half_superOpAnticomm_add_superOpComm JA JB,
    comp_eq_half_superOpAnticomm_add_superOpComm JA EB,
    comp_eq_half_superOpAnticomm_add_superOpComm EA JB,
    comp_eq_half_superOpAnticomm_add_superOpComm EA EB]
  have hlin : (1 / 2 : ℂ) • (superOpAnticomm JA JB + superOpComm JA JB) -
        (1 / 2 : ℂ) • (superOpAnticomm JA EB + superOpComm JA EB) +
        (1 / 2 : ℂ) • (superOpAnticomm EA JB + superOpComm EA JB) -
        (1 / 2 : ℂ) • (superOpAnticomm EA EB + superOpComm EA EB) =
      (1 / 2 : ℂ) • (superOpAnticomm JA JB - superOpAnticomm JA EB + superOpAnticomm EA JB -
        superOpAnticomm EA EB + superOpComm JA JB - superOpComm JA EB + superOpComm EA JB -
        superOpComm EA EB) := by
    simp only [smul_add, smul_sub]
    abel
  rw [hlin, LinearMap.smul_apply, smul_smul]
  norm_num

end FactorizedAndEightBlock

section EightBlocksOnBasis

private lemma superOpAnticomm_sum_sum_apply {ι κ : Type*} [Fintype κ] (c d : κ → ℂ)
    (S T : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    superOpAnticomm (∑ μ : κ, c μ • S μ) (∑ ν : κ, d ν • T ν) X =
      ∑ μ : κ, ∑ ν : κ, (c μ * d ν) • superOpAnticomm (S μ) (T ν) X := by
  rw [superOpAnticomm_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum,
    smul_smul]
  conv_lhs =>
    arg 1
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [mul_comm (d ν) (c μ), ← smul_add, ← superOpAnticomm_apply]

private lemma superOpComm_sum_sum_apply {ι κ : Type*} [Fintype κ] (c d : κ → ℂ)
    (S T : κ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    superOpComm (∑ μ : κ, c μ • S μ) (∑ ν : κ, d ν • T ν) X =
      ∑ μ : κ, ∑ ν : κ, (c μ * d ν) • superOpComm (S μ) (T ν) X := by
  rw [superOpComm_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum,
    smul_smul]
  conv_lhs =>
    arg 1
    rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [mul_comm (d ν) (c μ), ← smul_sub, ← superOpComm_apply]

variable {ι κ α : Type*} [Fintype ι] [Fintype κ]

/-- Pairwise scalar cancellation of the four commutator structure-tensor contributions:
$C_{\mu\nu}{}^p C_{p\sigma}{}^\delta - C_{\mu\nu}{}^p B_{p\sigma}{}^\delta +
C_{\mu\nu}{}^p B_{p\sigma}{}^\delta - C_{\mu\nu}{}^p C_{p\sigma}{}^\delta = 0$. -/
theorem commutator_blocks_scalar_cancel (h : κ → Matrix ι ι ℂ) (μ ν σ δ : κ) :
    (∑ p : κ, lieStructConst h μ ν p * lieStructConst h p σ δ) -
        (∑ p : κ, lieStructConst h μ ν p * jordanStructConst h p σ δ) +
        (∑ p : κ, lieStructConst h μ ν p * jordanStructConst h p σ δ) -
        (∑ p : κ, lieStructConst h μ ν p * lieStructConst h p σ δ) = 0 := by
  ring

variable [DecidableEq κ]

private lemma jordanSuperOp_comp_jordanSuperOp_basis {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν σ : κ) :
    jordanSuperOp h μ (jordanSuperOp h ν (h σ)) =
      ∑ δ : κ, (∑ p : κ, jordanStructConst h ν σ p * jordanStructConst h μ p δ) • h δ := by
  rw [jordanSuperOp_apply h ν (h σ), opAnticomm_basis_eq_sum hh ν σ, map_sum]
  have h1 : (∑ p : κ, jordanSuperOp h μ (jordanStructConst h ν σ p • h p)) =
      ∑ p : κ, ∑ δ : κ, (jordanStructConst h ν σ p * jordanStructConst h μ p δ) • h δ := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, jordanSuperOp_apply, opAnticomm_basis_eq_sum hh μ p, Finset.smul_sum]
    refine Finset.sum_congr rfl fun δ _ => by rw [smul_smul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => by rw [Finset.sum_smul]

private lemma lieSuperOp_comp_lieSuperOp_basis {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (μ ν σ : κ) :
    lieSuperOp h μ (lieSuperOp h ν (h σ)) =
      ∑ δ : κ, (∑ p : κ, lieStructConst h ν σ p * lieStructConst h μ p δ) • h δ := by
  rw [lieSuperOp_apply h ν (h σ), opComm_basis_eq_sum hh ν σ, map_sum]
  have h1 : (∑ p : κ, lieSuperOp h μ (lieStructConst h ν σ p • h p)) =
      ∑ p : κ, ∑ δ : κ, (lieStructConst h ν σ p * lieStructConst h μ p δ) • h δ := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, lieSuperOp_apply, opComm_basis_eq_sum hh μ p, Finset.smul_sum]
    refine Finset.sum_congr rfl fun δ _ => by rw [smul_smul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => by rw [Finset.sum_smul]

/-- Pure Jordan anticommutator block evaluated on a basis element $h_\sigma$:
$\{\widetilde{e}_{L_\alpha}, \widetilde{e}_{L_\beta^\dagger}\}(h_\sigma) =
\sum_{\mu,\nu} \ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \sum_\delta \left(\sum_p
(B_{\nu\sigma}{}^p B_{\mu p}{}^\delta + B_{\mu\sigma}{}^p B_{\nu p}{}^\delta)\right) h_\delta$. -/
theorem superOpAnticomm_jordan_jordan_basis {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (σ : κ) :
    superOpAnticomm (jordanSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) (h σ) =
      ∑ μ : κ, ∑ ν : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) •
          ∑ δ : κ, (∑ p : κ,
            (jordanStructConst h ν σ p * jordanStructConst h μ p δ +
              jordanStructConst h μ σ p * jordanStructConst h ν p δ)) • h δ := by
  rw [jordanSuperOpOf_def h (L a), jordanSuperOpOf_conjTranspose_eq_sum hh L b,
    superOpAnticomm_sum_sum_apply]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  rw [superOpAnticomm_apply, jordanSuperOp_comp_jordanSuperOp_basis hh.isHSOrthonormalBasis μ ν σ,
    jordanSuperOp_comp_jordanSuperOp_basis hh.isHSOrthonormalBasis ν μ σ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [← add_smul, ← Finset.sum_add_distrib]

/-- First mixed Jordan–Lie anticommutator block evaluated on $h_\sigma$ in terms of the mixed
tensor $D_{\mu\nu\sigma}{}^\delta$:
$\{\widetilde{e}_{L_\alpha}, e_{L_\beta^\dagger}\}(h_\sigma) =
\sum_{\mu,\nu} \ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \sum_\delta
D_{\mu\nu\sigma}{}^\delta h_\delta$. -/
theorem superOpAnticomm_jordan_lie_basis {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (σ : κ) :
    superOpAnticomm (jordanSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) (h σ) =
      ∑ μ : κ, ∑ ν : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) •
          ∑ δ : κ, mixtureTensor h μ ν σ δ • h δ := by
  rw [jordanSuperOpOf_def h (L a), lieSuperOpOf_conjTranspose_eq_sum hh L b,
    superOpAnticomm_sum_sum_apply]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [superOpAnticomm_jordanSuperOp_lieSuperOp_basis hh.isHSOrthonormalBasis μ ν σ]

/-- First mixed Jordan–Lie anticommutator block expanded in terms of $B$ and $C$:
$\{\widetilde{e}_{L_\alpha}, e_{L_\beta^\dagger}\}(h_\sigma) =
\sum_{\mu,\nu} \ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \sum_\delta \left(\sum_p
(C_{\nu\sigma}{}^p B_{\mu p}{}^\delta + B_{\mu\sigma}{}^p C_{\nu p}{}^\delta)\right) h_\delta$. -/
theorem superOpAnticomm_jordan_lie_basis_BC {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (σ : κ) :
    superOpAnticomm (jordanSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) (h σ) =
      ∑ μ : κ, ∑ ν : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) •
          ∑ δ : κ, (∑ p : κ,
            (lieStructConst h ν σ p * jordanStructConst h μ p δ +
              jordanStructConst h μ σ p * lieStructConst h ν p δ)) • h δ := by
  rw [superOpAnticomm_jordan_lie_basis hh L a b σ]
  simp_rw [mixtureTensor_def]

/-- Second mixed Lie–Jordan anticommutator block evaluated on $h_\sigma$ in terms of the swapped
mixed tensor $D_{\nu\mu\sigma}{}^\delta$:
$\{e_{L_\alpha}, \widetilde{e}_{L_\beta^\dagger}\}(h_\sigma) =
\sum_{\mu,\nu} \ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \sum_\delta
D_{\nu\mu\sigma}{}^\delta h_\delta$. -/
theorem superOpAnticomm_lie_jordan_basis {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (σ : κ) :
    superOpAnticomm (lieSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) (h σ) =
      ∑ μ : κ, ∑ ν : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) •
          ∑ δ : κ, mixtureTensor h ν μ σ δ • h δ := by
  rw [lieSuperOpOf_def h (L a), jordanSuperOpOf_conjTranspose_eq_sum hh L b,
    superOpAnticomm_sum_sum_apply]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  have hcomm : superOpAnticomm (lieSuperOp h μ) (jordanSuperOp h ν) (h σ) =
      superOpAnticomm (jordanSuperOp h ν) (lieSuperOp h μ) (h σ) := by
    rw [superOpAnticomm_apply, superOpAnticomm_apply, add_comm]
  rw [hcomm, superOpAnticomm_jordanSuperOp_lieSuperOp_basis hh.isHSOrthonormalBasis ν μ σ]

/-- Second mixed Lie–Jordan anticommutator block expanded in terms of $B$ and $C$:
$\{e_{L_\alpha}, \widetilde{e}_{L_\beta^\dagger}\}(h_\sigma) =
\sum_{\mu,\nu} \ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \sum_\delta \left(\sum_p
(B_{\nu\sigma}{}^p C_{\mu p}{}^\delta + C_{\mu\sigma}{}^p B_{\nu p}{}^\delta)\right) h_\delta$. -/
theorem superOpAnticomm_lie_jordan_basis_BC {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (σ : κ) :
    superOpAnticomm (lieSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) (h σ) =
      ∑ μ : κ, ∑ ν : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) •
          ∑ δ : κ, (∑ p : κ,
            (jordanStructConst h ν σ p * lieStructConst h μ p δ +
              lieStructConst h μ σ p * jordanStructConst h ν p δ)) • h δ := by
  rw [superOpAnticomm_lie_jordan_basis hh L a b σ]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  refine congrArg (fun M : Matrix ι ι ℂ =>
    (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) • M)
    (Finset.sum_congr rfl fun δ _ => ?_)
  congr 1
  rw [mixtureTensor_def]
  exact Finset.sum_congr rfl fun p _ => add_comm _ _

/-- Pure Lie anticommutator block evaluated on a basis element $h_\sigma$:
$\{e_{L_\alpha}, e_{L_\beta^\dagger}\}(h_\sigma) =
\sum_{\mu,\nu} \ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \sum_\delta \left(\sum_p
(C_{\nu\sigma}{}^p C_{\mu p}{}^\delta + C_{\mu\sigma}{}^p C_{\nu p}{}^\delta)\right) h_\delta$. -/
theorem superOpAnticomm_lie_lie_basis {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (σ : κ) :
    superOpAnticomm (lieSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) (h σ) =
      ∑ μ : κ, ∑ ν : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) •
          ∑ δ : κ, (∑ p : κ,
            (lieStructConst h ν σ p * lieStructConst h μ p δ +
              lieStructConst h μ σ p * lieStructConst h ν p δ)) • h δ := by
  rw [lieSuperOpOf_def h (L a), lieSuperOpOf_conjTranspose_eq_sum hh L b,
    superOpAnticomm_sum_sum_apply]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  rw [superOpAnticomm_apply, lieSuperOp_comp_lieSuperOp_basis hh.isHSOrthonormalBasis μ ν σ,
    lieSuperOp_comp_lieSuperOp_basis hh.isHSOrthonormalBasis ν μ σ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [← add_smul, ← Finset.sum_add_distrib]

private lemma sum_smul_lieSuperOp_basis {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ ν σ : κ) :
    (∑ p : κ, lieStructConst h μ ν p • lieSuperOp h p) (h σ) =
      ∑ δ : κ, (∑ p : κ, lieStructConst h μ ν p * lieStructConst h p σ δ) • h δ := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lieSuperOp_apply,
    opComm_basis_eq_sum hh, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => by rw [Finset.sum_smul]

private lemma sum_smul_jordanSuperOp_basis {h : κ → Matrix ι ι ℂ} (hh : IsHSOrthonormalBasis h)
    (μ ν σ : κ) :
    (∑ p : κ, lieStructConst h μ ν p • jordanSuperOp h p) (h σ) =
      ∑ δ : κ, (∑ p : κ, lieStructConst h μ ν p * jordanStructConst h p σ δ) • h δ := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, jordanSuperOp_apply,
    opAnticomm_basis_eq_sum hh, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => by rw [Finset.sum_smul]

/-- Pure Jordan commutator block evaluated on $h_\sigma$ via `jordanSuperOp_comm_closure`:
$[\widetilde{e}_{L_\alpha}, \widetilde{e}_{L_\beta^\dagger}](h_\sigma) =
\sum_{\mu,\nu} \ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \sum_\delta \left(\sum_p
C_{\mu\nu}{}^p C_{p\sigma}{}^\delta\right) h_\delta$. -/
theorem superOpComm_jordan_jordan_basis {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (σ : κ) :
    superOpComm (jordanSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) (h σ) =
      ∑ μ : κ, ∑ ν : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) •
          ∑ δ : κ, (∑ p : κ, lieStructConst h μ ν p * lieStructConst h p σ δ) • h δ := by
  rw [jordanSuperOpOf_def h (L a), jordanSuperOpOf_conjTranspose_eq_sum hh L b,
    superOpComm_sum_sum_apply]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [jordanSuperOp_comm_closure hh.isHSOrthonormalBasis μ ν,
    sum_smul_lieSuperOp_basis hh.isHSOrthonormalBasis μ ν σ]

/-- First mixed Jordan–Lie commutator block evaluated on $h_\sigma$ via
`jordanSuperOp_lieSuperOp_comm_closure`:
$[\widetilde{e}_{L_\alpha}, e_{L_\beta^\dagger}](h_\sigma) =
\sum_{\mu,\nu} \ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \sum_\delta \left(\sum_p
C_{\mu\nu}{}^p B_{p\sigma}{}^\delta\right) h_\delta$. -/
theorem superOpComm_jordan_lie_basis {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (σ : κ) :
    superOpComm (jordanSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) (h σ) =
      ∑ μ : κ, ∑ ν : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) •
          ∑ δ : κ, (∑ p : κ, lieStructConst h μ ν p * jordanStructConst h p σ δ) • h δ := by
  rw [jordanSuperOpOf_def h (L a), lieSuperOpOf_conjTranspose_eq_sum hh L b,
    superOpComm_sum_sum_apply]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [jordanSuperOp_lieSuperOp_comm_closure hh.isHSOrthonormalBasis μ ν,
    sum_smul_jordanSuperOp_basis hh.isHSOrthonormalBasis μ ν σ]

/-- Second mixed Lie–Jordan commutator block evaluated on $h_\sigma$ via
`lieSuperOp_jordanSuperOp_comm_closure`:
$[e_{L_\alpha}, \widetilde{e}_{L_\beta^\dagger}](h_\sigma) =
\sum_{\mu,\nu} \ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \sum_\delta \left(\sum_p
C_{\mu\nu}{}^p B_{p\sigma}{}^\delta\right) h_\delta$. -/
theorem superOpComm_lie_jordan_basis {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (σ : κ) :
    superOpComm (lieSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) (h σ) =
      ∑ μ : κ, ∑ ν : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) •
          ∑ δ : κ, (∑ p : κ, lieStructConst h μ ν p * jordanStructConst h p σ δ) • h δ := by
  rw [lieSuperOpOf_def h (L a), jordanSuperOpOf_conjTranspose_eq_sum hh L b,
    superOpComm_sum_sum_apply]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [lieSuperOp_jordanSuperOp_comm_closure hh.isHSOrthonormalBasis ν μ,
    sum_smul_jordanSuperOp_basis hh.isHSOrthonormalBasis μ ν σ]

/-- Pure Lie commutator block evaluated on $h_\sigma$ via `lieSuperOp_comm_closure`:
$[e_{L_\alpha}, e_{L_\beta^\dagger}](h_\sigma) =
\sum_{\mu,\nu} \ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \sum_\delta \left(\sum_p
C_{\mu\nu}{}^p C_{p\sigma}{}^\delta\right) h_\delta$. -/
theorem superOpComm_lie_lie_basis {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (σ : κ) :
    superOpComm (lieSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) (h σ) =
      ∑ μ : κ, ∑ ν : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b))) •
          ∑ δ : κ, (∑ p : κ, lieStructConst h μ ν p * lieStructConst h p σ δ) • h δ := by
  rw [lieSuperOpOf_def h (L a), lieSuperOpOf_conjTranspose_eq_sum hh L b,
    superOpComm_sum_sum_apply]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [lieSuperOp_comm_closure hh.isHSOrthonormalBasis μ ν,
    sum_smul_lieSuperOp_basis hh.isHSOrthonormalBasis μ ν σ]

/-- Operator-level cancellation of the four superoperator commutator blocks on every operator
$\rho \in M_d(\mathbb{C})$. -/
theorem commutator_blocks_cancel {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (ρ : Matrix ι ι ℂ) :
    (superOpComm (jordanSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
        superOpComm (jordanSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) +
        superOpComm (lieSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
        superOpComm (lieSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ)) ρ = 0 := by
  conv_lhs =>
    arg 2
    rw [eq_sum_coframe_smul hh.isHSOrthonormalBasis ρ]
  rw [map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [map_smul]
  have hσ : (superOpComm (jordanSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
        superOpComm (jordanSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) +
        superOpComm (lieSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
        superOpComm (lieSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ)) (h σ) = 0 := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply,
      superOpComm_jordan_jordan_basis hh L a b σ,
      superOpComm_jordan_lie_basis hh L a b σ,
      superOpComm_lie_jordan_basis hh L a b σ,
      superOpComm_lie_lie_basis hh L a b σ]
    abel
  rw [hσ, smul_zero]

end EightBlocksOnBasis

section TwoOrderingsAndKernel

variable {ι κ α : Type*} [Fintype ι] [Fintype κ]

private lemma anticomm_blocks_eq_two_orderings_scalar (h : κ → Matrix ι ι ℂ) (μ ν σ δ : κ) :
    (∑ p : κ, (jordanStructConst h ν σ p * jordanStructConst h μ p δ +
        jordanStructConst h μ σ p * jordanStructConst h ν p δ)) -
      (∑ p : κ, (lieStructConst h ν σ p * jordanStructConst h μ p δ +
        jordanStructConst h μ σ p * lieStructConst h ν p δ)) +
      (∑ p : κ, (jordanStructConst h ν σ p * lieStructConst h μ p δ +
        lieStructConst h μ σ p * jordanStructConst h ν p δ)) -
      (∑ p : κ, (lieStructConst h ν σ p * lieStructConst h μ p δ +
        lieStructConst h μ σ p * lieStructConst h ν p δ)) =
    (∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
        (jordanStructConst h ν p δ - lieStructConst h ν p δ)) +
      ∑ p : κ, (jordanStructConst h ν σ p - lieStructConst h ν σ p) *
        (jordanStructConst h μ p δ + lieStructConst h μ p δ) := by
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

variable [DecidableEq κ]

/-- Anticommutator-block expansion of $L_\alpha \rho L_\beta^\dagger$ as the sum of two ordered
structure-constant products:
$L_\alpha \rho L_\beta^\dagger = \frac{1}{8}\sum_{\mu,\nu,\sigma,\delta}
\ell_\alpha{}^\mu \overline{\ell_\beta{}^\nu} \rho^\sigma \big[(B_{\mu\sigma}{}^p +
C_{\mu\sigma}{}^p)(B_{\nu p}{}^\delta - C_{\nu p}{}^\delta) + (B_{\nu\sigma}{}^p -
C_{\nu\sigma}{}^p)(B_{\mu p}{}^\delta + C_{\mu p}{}^\delta)\big] h_\delta$. -/
theorem sandwich_eq_two_orderings {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (ρ : Matrix ι ι ℂ) :
    L a * ρ * (L b)ᴴ =
      (1 / 8 : ℂ) • ∑ μ : κ, ∑ ν : κ, ∑ σ : κ, ∑ δ : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b)) * coframe h σ ρ *
          ((∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
              (jordanStructConst h ν p δ - lieStructConst h ν p δ)) +
            ∑ p : κ, (jordanStructConst h ν σ p - lieStructConst h ν σ p) *
              (jordanStructConst h μ p δ + lieStructConst h μ p δ))) • h δ := by
  rw [sandwich_eq_eight_superOp_blocks hh.isHSOrthonormalBasis L a b ρ]
  congr 1
  set Aop := superOpAnticomm (jordanSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
      superOpAnticomm (jordanSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) +
      superOpAnticomm (lieSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
      superOpAnticomm (lieSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ)
  set Cop := superOpComm (jordanSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
      superOpComm (jordanSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) +
      superOpComm (lieSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
      superOpComm (lieSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ)
  have hsplit : (superOpAnticomm (jordanSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
        superOpAnticomm (jordanSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) +
        superOpAnticomm (lieSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
        superOpAnticomm (lieSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) +
        superOpComm (jordanSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
        superOpComm (jordanSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ) +
        superOpComm (lieSuperOpOf h (L a)) (jordanSuperOpOf h (L b)ᴴ) -
        superOpComm (lieSuperOpOf h (L a)) (lieSuperOpOf h (L b)ᴴ)) ρ = Aop ρ + Cop ρ := by
    dsimp [Aop, Cop]
    abel
  rw [hsplit, commutator_blocks_cancel hh L a b ρ, add_zero]
  have hbasis : ∀ σ : κ, Aop (h σ) =
      ∑ μ : κ, ∑ ν : κ, ∑ δ : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b)) *
          ((∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
              (jordanStructConst h ν p δ - lieStructConst h ν p δ)) +
            ∑ p : κ, (jordanStructConst h ν σ p - lieStructConst h ν σ p) *
              (jordanStructConst h μ p δ + lieStructConst h μ p δ))) • h δ := fun σ => by
    dsimp [Aop]
    rw [superOpAnticomm_jordan_jordan_basis hh L a b σ,
      superOpAnticomm_jordan_lie_basis_BC hh L a b σ,
      superOpAnticomm_lie_jordan_basis_BC hh L a b σ,
      superOpAnticomm_lie_lie_basis hh L a b σ,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← smul_sub, ← smul_add, ← smul_sub, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [← sub_smul, ← add_smul, ← sub_smul, anticomm_blocks_eq_two_orderings_scalar h μ ν σ δ,
      smul_smul]
  conv_lhs =>
    arg 2
    rw [eq_sum_coframe_smul hh.isHSOrthonormalBasis ρ]
  rw [map_sum]
  simp_rw [map_smul, hbasis, Finset.smul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext μ
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun δ _ => ?_
  rw [smul_smul]
  ring_nf

/-- Associative collapse of the two-ordering anticommutator formula via `sum_BC_associativity`,
reproducing the single ordered-product expansion of $L_\alpha \rho L_\beta^\dagger$. -/
theorem sandwich_eq_BC_expanded_via_blocks {h : κ → Matrix ι ι ℂ} (hh : IsHermitianHSBasis h)
    (L : α → Matrix ι ι ℂ) (a b : α) (ρ : Matrix ι ι ℂ) :
    L a * ρ * (L b)ᴴ =
      (1 / 4 : ℂ) • ∑ μ : κ, ∑ ν : κ, ∑ σ : κ, ∑ δ : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b)) * coframe h σ ρ *
          ∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
            (jordanStructConst h ν p δ - lieStructConst h ν p δ)) • h δ := by
  rw [sandwich_eq_two_orderings hh L a b ρ]
  have htwo : (∑ μ : κ, ∑ ν : κ, ∑ σ : κ, ∑ δ : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b)) * coframe h σ ρ *
          ((∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
              (jordanStructConst h ν p δ - lieStructConst h ν p δ)) +
            ∑ p : κ, (jordanStructConst h ν σ p - lieStructConst h ν σ p) *
              (jordanStructConst h μ p δ + lieStructConst h μ p δ))) • h δ) =
      (2 : ℂ) • ∑ μ : κ, ∑ ν : κ, ∑ σ : κ, ∑ δ : κ,
        (coframe h μ (L a) * starRingEnd ℂ (coframe h ν (L b)) * coframe h σ ρ *
          ∑ p : κ, (jordanStructConst h μ σ p + lieStructConst h μ σ p) *
            (jordanStructConst h ν p δ - lieStructConst h ν p δ)) • h δ := by
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [← sum_BC_associativity hh.isHSOrthonormalBasis μ ν σ δ, smul_smul]
    congr 1
    ring
  rw [htwo, smul_smul]
  norm_num

/-- Expansion of the physical dissipative block $\mathfrak{D}_{\alpha\beta}(\rho)$ in terms of the
Lindblad-resolved dissipative kernel $\mathfrak{D}_{\alpha\beta\,\sigma}{}^\delta$:
$\mathfrak{D}_{\alpha\beta}(\rho) = \sum_{\sigma,\delta} \rho^\sigma
\mathfrak{D}_{\alpha\beta\,\sigma}{}^\delta h_\delta$. -/
theorem physicalDissipatorBlock_eq_sum_kernel {h : κ → Matrix ι ι ℂ}
    (hh : IsHSOrthonormalBasis h) (L : α → Matrix ι ι ℂ) (a b : α) (ρ : Matrix ι ι ℂ) :
    physicalDissipatorBlock L a b ρ =
      ∑ σ : κ, ∑ δ : κ, (coframe h σ ρ * physicalDissipatorKernel h L a b σ δ) • h δ := by
  conv_lhs =>
    arg 2
    rw [eq_sum_coframe_smul hh ρ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, eq_sum_coframe_smul hh (physicalDissipatorBlock L a b (h σ)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [smul_smul, physicalDissipatorKernel_def]

end TwoOrderingsAndKernel

end Papers.arxiv_2607_04052
