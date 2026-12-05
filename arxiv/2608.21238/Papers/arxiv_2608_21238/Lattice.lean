module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas P. Braun, Oscar Lewis, Matteo
   Sacchi, Sakura Schafer-Nameki, "$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers",
   arXiv:2608.21238 (v1), https://arxiv.org/abs/2608.21238v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling

/-!
# The $\mathrm{dP}_9$ Lattice $I_{1,9}$ and Root Sublattices

Formalizes the lattice-theoretic foundations of Braun, Lewis, Sacchi, and Schäfer-Nameki,
*$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers* (`arXiv:2608.21238v1`), Sections 3.2–3.3:

- The odd unimodular lattice $I_{1,9} \simeq H_2(S, \mathbb{Z}) \simeq H^2(S, \mathbb{Z})$ built
  as a `TauCeti.IntegralLattice` on `Fin 10 → ℚ` (`dp9Lattice`) with ruling fiber $F$, section
  $\Sigma$, blowup classes $M_1, \dots, M_8$, canonical elliptic fiber $E$, and zero section
  $\sigma_0 = M_1$.
- The affine $E_8$ simple roots $\alpha_0, \alpha_1, \dots, \alpha_8$ and box-graph simple roots
  $\beta_0, \beta_1, \dots, \beta_8$, together with the null-root identity
  $E = 2\alpha_1 + 4\alpha_3 + 6\alpha_4 + 3\alpha_2 + 5\alpha_5 + 4\alpha_6 + 3\alpha_7
  + 2\alpha_8 + \alpha_0$.
- Orthogonal-complement characterizations of $\Lambda_{E_8}, E^\perp, \Lambda_{D_8}, \Lambda_{A_7}$
  and `TauCeti.IntegralLattice.Isometry` equivalences identifying $-(\Lambda_{E_8})$,
  $-(\Lambda_{D_8})$, $-(\Lambda_{A_7})$, and $I_{1,9} \simeq \langle E, \sigma_0 \rangle \oplus
  (-E_8)$ with canonical upstream root lattices under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_21238.dp9Lattice`: the odd unimodular lattice $I_{1,9}$
- `Papers.arxiv_2608_21238.e8Submodule`, `affineE8Submodule`, `d8Submodule`, `a7Submodule`
- `Papers.arxiv_2608_21238.e8RootLatticeIsometry`, `d8RootLatticeIsometry`,
  `a7RootLatticeIsometry`, `dp9DecompositionIsometry`

## Source correspondence

- `G2-SCFT.tex` `\label{eq:I19viaIIstarfib}`, `\label{eq: C vs alpha}`
  (Section 3.2)
- `G2-SCFT.tex` `\label{eq:Eso16roots_so16weights}`,
  `\label{eq:E8roots_so16weights}` (Section 3.3)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_21238

open scoped BigOperators
open TauCeti

/-! ### 1. The Odd Unimodular Lattice $I_{1,9}$ -/

/-- The $10 \times 10$ intersection Gram matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}
\oplus (-1)^8$ of $I_{1,9}$ in the ruling/blowup basis $(F, \Sigma, M_1, \dots, M_8)$. -/
def dp9GramMatrix : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j ↦
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1
    else if 2 ≤ i.val ∧ i = j then -1
    else 0

theorem dp9GramMatrix_apply (i j : Fin 10) :
    dp9GramMatrix i j =
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1
      else if 2 ≤ i.val ∧ i = j then -1
      else 0 := by
  rfl

/-- Symmetry of the $I_{1,9}$ intersection Gram matrix. -/
theorem dp9GramMatrix_isSymm : dp9GramMatrix.IsSymm := by
  change dp9GramMatrix.transpose = dp9GramMatrix
  decide

/-- The $\mathrm{dP}_9$ homology lattice $I_{1,9} \simeq H_2(S, \mathbb{Z})$ realized as a
canonical `TauCeti.IntegralLattice` on `Fin 10 → ℚ`. -/
@[expose]
noncomputable def dp9Lattice : IntegralLattice (Fin 10 → ℚ) :=
  IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 10)) dp9GramMatrix dp9GramMatrix_isSymm

theorem dp9Lattice_def :
    dp9Lattice =
      IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 10)) dp9GramMatrix dp9GramMatrix_isSymm := by
  rfl

/-- Coordinate equivalence `dp9Lattice ≃ₗ[ℤ] (Fin 10 → ℤ)` in the basis $(F, \Sigma, M_1..M_8)$. -/
noncomputable def dp9Coord : dp9Lattice ≃ₗ[ℤ] (Fin 10 → ℤ) :=
  (IntegralLattice.ofGramMatrixBasisFunEquiv dp9GramMatrix dp9GramMatrix_isSymm).symm

theorem dp9Coord_def :
    dp9Coord =
      (IntegralLattice.ofGramMatrixBasisFunEquiv dp9GramMatrix dp9GramMatrix_isSymm).symm := by
  rfl

@[simp]
theorem coe_dp9Coord_symm (v : Fin 10 → ℤ) :
    ((dp9Coord.symm v : dp9Lattice) : Fin 10 → ℚ) = fun j ↦ (v j : ℚ) := by
  change ((IntegralLattice.ofGramMatrixBasisFunEquiv dp9GramMatrix dp9GramMatrix_isSymm v :
    IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 10)) dp9GramMatrix dp9GramMatrix_isSymm) :
      Fin 10 → ℚ) = fun j ↦ (v j : ℚ)
  exact IntegralLattice.coe_ofGramMatrixBasisFunEquiv_apply dp9GramMatrix dp9GramMatrix_isSymm v

@[simp]
theorem coe_dp9Lattice_apply (x : dp9Lattice) (j : Fin 10) :
    (x : Fin 10 → ℚ) j = (dp9Coord x j : ℚ) := by
  obtain ⟨v, rfl⟩ := dp9Coord.symm.surjective x
  simp

/-- Explicit formula for the rational bilinear intersection form on `Fin 10 → ℚ`. -/
theorem dp9Lattice_form_apply (x y : Fin 10 → ℚ) :
    dp9Lattice.form x y =
      x 0 * y 1 + x 1 * y 0 - ∑ i : Fin 8, x (Fin.natAdd 2 i) * y (Fin.natAdd 2 i) := by
  rw [dp9Lattice_def, IntegralLattice.form_ofGramMatrix_basisFun_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, dp9GramMatrix_apply, Fin.val_zero,
    Fin.val_succ, Fin.natAdd]
  norm_num
  ring

/-- Explicit formula for the integral intersection pairing on `dp9Lattice`. -/
theorem dp9Lattice_integralForm_apply (x y : dp9Lattice) :
    dp9Lattice.integralForm x y =
      dp9Coord x 0 * dp9Coord y 1 + dp9Coord x 1 * dp9Coord y 0 -
        ∑ i : Fin 8, dp9Coord x (Fin.natAdd 2 i) * dp9Coord y (Fin.natAdd 2 i) := by
  apply Int.cast_injective (α := ℚ)
  rw [IntegralLattice.integralForm_cast, dp9Lattice_form_apply]
  push_cast
  simp

/-- Explicit formula for the integral self-intersection $x \cdot x$ on `dp9Lattice`. -/
theorem dp9Lattice_integralNorm_apply (x : dp9Lattice) :
    dp9Lattice.integralNorm x =
      2 * dp9Coord x 0 * dp9Coord x 1 - ∑ i : Fin 8, dp9Coord x (Fin.natAdd 2 i) ^ 2 := by
  rw [IntegralLattice.integralNorm_apply, dp9Lattice_integralForm_apply]
  ring_nf

/-- The ruling fiber class $F \in I_{1,9}$. -/
noncomputable def rulingFiber : dp9Lattice :=
  dp9Coord.symm (Pi.single 0 1)

/-- The ruling section class $\Sigma \in I_{1,9}$. -/
noncomputable def rulingSection : dp9Lattice :=
  dp9Coord.symm (Pi.single 1 1)

/-- The eight blowup exceptional curve classes $M_1, \dots, M_8 \in I_{1,9}$ (0-indexed). -/
noncomputable def matterCurve (i : Fin 8) : dp9Lattice :=
  dp9Coord.symm (Pi.single (Fin.natAdd 2 i) 1)

/-- The anti-canonical elliptic fiber class $E = 2F + 2\Sigma - \sum_{i=1}^8 M_i \in I_{1,9}$. -/
noncomputable def ellipticFiber : dp9Lattice :=
  2 • rulingFiber + 2 • rulingSection - ∑ i : Fin 8, matterCurve i

/-- The distinguished zero section $\sigma_0 = M_1 \in I_{1,9}$. -/
noncomputable def zeroSection : dp9Lattice :=
  matterCurve 0

@[simp]
theorem dp9Coord_rulingFiber : dp9Coord rulingFiber = Pi.single 0 1 := by
  rw [rulingFiber, dp9Coord.apply_symm_apply]

@[simp]
theorem dp9Coord_rulingSection : dp9Coord rulingSection = Pi.single 1 1 := by
  rw [rulingSection, dp9Coord.apply_symm_apply]

@[simp]
theorem dp9Coord_matterCurve (i : Fin 8) :
    dp9Coord (matterCurve i) = Pi.single (Fin.natAdd 2 i) 1 := by
  rw [matterCurve, dp9Coord.apply_symm_apply]

theorem ellipticFiber_def :
    ellipticFiber = 2 • rulingFiber + 2 • rulingSection - ∑ i : Fin 8, matterCurve i := by
  rfl

theorem zeroSection_def : zeroSection = matterCurve 0 := by
  rfl

@[simp]
theorem dp9Coord_ellipticFiber (j : Fin 10) :
    dp9Coord ellipticFiber j = if j.val < 2 then 2 else -1 := by
  rw [ellipticFiber_def]
  simp only [map_sub, map_add, map_nsmul, dp9Coord_rulingFiber, dp9Coord_rulingSection,
    dp9Coord_matterCurve, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Fin.sum_univ_eight]
  fin_cases j <;> decide

@[simp]
theorem dp9Coord_zeroSection : dp9Coord zeroSection = Pi.single 2 1 := by
  rw [zeroSection_def]
  exact dp9Coord_matterCurve 0

private theorem fin_natAdd_two_ne_zero (i : Fin 8) : Fin.natAdd 2 i ≠ 0 :=
  Fin.ne_of_val_ne (by simp [Fin.natAdd])

private theorem fin_natAdd_two_ne_one (i : Fin 8) : Fin.natAdd 2 i ≠ 1 :=
  Fin.ne_of_val_ne (by simp [Fin.natAdd]; omega)

private theorem fin_natAdd_two_inj {i j : Fin 8} (h : Fin.natAdd 2 i = Fin.natAdd 2 j) :
    i = j := by
  ext; have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega

private theorem integralForm_rulingFiber_left (x : dp9Lattice) :
    dp9Lattice.integralForm rulingFiber x = dp9Coord x 1 := by
  rw [dp9Lattice_integralForm_apply, dp9Coord_rulingFiber]
  have hsum : ∑ k : Fin 8, (Pi.single 0 (1 : ℤ) : Fin 10 → ℤ) (Fin.natAdd 2 k) *
      dp9Coord x (Fin.natAdd 2 k) = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [Pi.single_eq_of_ne (fin_natAdd_two_ne_zero k), zero_mul]
  simp [hsum]

private theorem integralForm_rulingSection_left (x : dp9Lattice) :
    dp9Lattice.integralForm rulingSection x = dp9Coord x 0 := by
  rw [dp9Lattice_integralForm_apply, dp9Coord_rulingSection]
  have hsum : ∑ k : Fin 8, (Pi.single 1 (1 : ℤ) : Fin 10 → ℤ) (Fin.natAdd 2 k) *
      dp9Coord x (Fin.natAdd 2 k) = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [Pi.single_eq_of_ne (fin_natAdd_two_ne_one k), zero_mul]
  simp [hsum]

private theorem integralForm_matterCurve_left (i : Fin 8) (x : dp9Lattice) :
    dp9Lattice.integralForm (matterCurve i) x = -dp9Coord x (Fin.natAdd 2 i) := by
  rw [dp9Lattice_integralForm_apply, dp9Coord_matterCurve,
    Pi.single_eq_of_ne (fin_natAdd_two_ne_zero i).symm,
    Pi.single_eq_of_ne (fin_natAdd_two_ne_one i).symm]
  have hsum : ∑ k : Fin 8, (Pi.single (Fin.natAdd 2 i) (1 : ℤ) : Fin 10 → ℤ) (Fin.natAdd 2 k) *
      dp9Coord x (Fin.natAdd 2 k) = dp9Coord x (Fin.natAdd 2 i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      rw [Pi.single_eq_of_ne (fun h ↦ hki (fin_natAdd_two_inj h)), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp [hsum]

/-- Expansion of any class in $I_{1,9}$ in the ruling/blowup basis
$(F, \Sigma, M_1, \dots, M_8)$. -/
theorem eq_ruling_matter_comb (x : dp9Lattice) :
    x = dp9Coord x 0 • rulingFiber + dp9Coord x 1 • rulingSection +
      ∑ i : Fin 8, dp9Coord x (Fin.natAdd 2 i) • matterCurve i := by
  apply dp9Coord.injective
  ext j
  simp only [map_add, map_zsmul, dp9Coord_rulingFiber, dp9Coord_rulingSection,
    dp9Coord_matterCurve, Pi.add_apply, zsmul_eq_mul, Fin.sum_univ_eight]
  fin_cases j <;> simp

@[simp]
theorem integralForm_rulingFiber_self : dp9Lattice.integralForm rulingFiber rulingFiber = 0 := by
  rw [integralForm_rulingFiber_left, dp9Coord_rulingFiber]; decide

@[simp]
theorem integralForm_rulingSection_self :
    dp9Lattice.integralForm rulingSection rulingSection = 0 := by
  rw [integralForm_rulingSection_left, dp9Coord_rulingSection]; decide

@[simp]
theorem integralForm_rulingFiber_rulingSection :
    dp9Lattice.integralForm rulingFiber rulingSection = 1 := by
  rw [integralForm_rulingFiber_left, dp9Coord_rulingSection]; decide

@[simp]
theorem integralForm_rulingSection_rulingFiber :
    dp9Lattice.integralForm rulingSection rulingFiber = 1 := by
  rw [integralForm_rulingSection_left, dp9Coord_rulingFiber]; decide

@[simp]
theorem integralForm_rulingFiber_matterCurve (i : Fin 8) :
    dp9Lattice.integralForm rulingFiber (matterCurve i) = 0 := by
  rw [integralForm_rulingFiber_left, dp9Coord_matterCurve,
    Pi.single_eq_of_ne (fin_natAdd_two_ne_one i).symm]

@[simp]
theorem integralForm_matterCurve_rulingFiber (i : Fin 8) :
    dp9Lattice.integralForm (matterCurve i) rulingFiber = 0 := by
  rw [dp9Lattice.isSymm_integralForm.eq, integralForm_rulingFiber_matterCurve]

@[simp]
theorem integralForm_rulingSection_matterCurve (i : Fin 8) :
    dp9Lattice.integralForm rulingSection (matterCurve i) = 0 := by
  rw [integralForm_rulingSection_left, dp9Coord_matterCurve,
    Pi.single_eq_of_ne (fin_natAdd_two_ne_zero i).symm]

@[simp]
theorem integralForm_matterCurve_rulingSection (i : Fin 8) :
    dp9Lattice.integralForm (matterCurve i) rulingSection = 0 := by
  rw [dp9Lattice.isSymm_integralForm.eq, integralForm_rulingSection_matterCurve]

@[simp]
theorem integralForm_matterCurve_matterCurve (i j : Fin 8) :
    dp9Lattice.integralForm (matterCurve i) (matterCurve j) = if i = j then -1 else 0 := by
  rw [integralForm_matterCurve_left, dp9Coord_matterCurve]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Pi.single_eq_of_ne (fun h ↦ hij (fin_natAdd_two_inj h))]

@[simp]
theorem integralNorm_ellipticFiber : dp9Lattice.integralNorm ellipticFiber = 0 := by
  simp [dp9Lattice_integralNorm_apply, Fin.sum_univ_eight]

@[simp]
theorem integralForm_ellipticFiber_self :
    dp9Lattice.integralForm ellipticFiber ellipticFiber = 0 := by
  rw [← IntegralLattice.integralNorm_apply, integralNorm_ellipticFiber]

@[simp]
theorem integralNorm_zeroSection : dp9Lattice.integralNorm zeroSection = -1 := by
  rw [IntegralLattice.integralNorm_apply, zeroSection_def, integralForm_matterCurve_matterCurve]
  decide

@[simp]
theorem integralForm_zeroSection_self :
    dp9Lattice.integralForm zeroSection zeroSection = -1 := by
  rw [← IntegralLattice.integralNorm_apply, integralNorm_zeroSection]

@[simp]
theorem integralForm_zeroSection_ellipticFiber :
    dp9Lattice.integralForm zeroSection ellipticFiber = 1 := by
  rw [zeroSection_def, integralForm_matterCurve_left, dp9Coord_ellipticFiber]; decide

@[simp]
theorem integralForm_ellipticFiber_zeroSection :
    dp9Lattice.integralForm ellipticFiber zeroSection = 1 := by
  rw [dp9Lattice.isSymm_integralForm.eq, integralForm_zeroSection_ellipticFiber]

@[simp]
theorem integralForm_rulingFiber_ellipticFiber :
    dp9Lattice.integralForm rulingFiber ellipticFiber = 2 := by
  rw [integralForm_rulingFiber_left, dp9Coord_ellipticFiber]; decide

@[simp]
theorem integralForm_rulingSection_ellipticFiber :
    dp9Lattice.integralForm rulingSection ellipticFiber = 2 := by
  rw [integralForm_rulingSection_left, dp9Coord_ellipticFiber]; decide

@[simp]
theorem integralForm_matterCurve_ellipticFiber (i : Fin 8) :
    dp9Lattice.integralForm (matterCurve i) ellipticFiber = 1 := by
  rw [integralForm_matterCurve_left, dp9Coord_ellipticFiber]
  have hlt : ¬ (Fin.natAdd 2 i).val < 2 := by simp only [Fin.val_natAdd]; omega
  rw [ite_eq_right hlt]; decide

/-- Determinant of the Gram matrix of $I_{1,9}$ equals $-1$. -/
theorem dp9GramMatrix_det : dp9GramMatrix.det = -1 := by
  let e : Fin 10 ≃ Fin 2 ⊕ Fin 8 := (finSumFinEquiv (m := 2) (n := 8)).symm
  have hd := Matrix.det_reindex_self e dp9GramMatrix
  rw [← hd]
  have hblk :
      Matrix.reindex e e dp9GramMatrix =
        Matrix.fromBlocks
          (Matrix.of ![![(0 : ℤ), 1], ![1, 0]]) 0 0
          (-(1 : Matrix (Fin 8) (Fin 8) ℤ)) := by
    decide
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two_of, Matrix.det_neg, Matrix.det_one]
  norm_num

instance instIsNondegenerateDp9Lattice : dp9Lattice.IsNondegenerate :=
  ⟨dp9Lattice.determinant_ne_zero_iff.mp
    (by rw [dp9Lattice_def, IntegralLattice.determinant_ofGramMatrix, dp9GramMatrix_det]; norm_num)⟩

/-- The lattice $I_{1,9}$ has determinant $-1$ and discriminant $1$ (unimodular), is odd, and is
indefinite. -/
theorem dp9Lattice_unimodular_and_odd :
    dp9Lattice.determinant = -1 ∧ dp9Lattice.discriminant = 1 ∧
      ¬ dp9Lattice.IsEven ∧ dp9Lattice.IsIndefinite := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dp9Lattice_def, IntegralLattice.determinant_ofGramMatrix, dp9GramMatrix_det]
  · rw [dp9Lattice_def, IntegralLattice.discriminant_ofGramMatrix, dp9GramMatrix_det]
    rfl
  · rw [dp9Lattice_def, IntegralLattice.isEven_ofGramMatrix_iff]
    intro hev
    have h2 := hev 2
    rw [show dp9GramMatrix 2 2 = -1 by decide] at h2
    exact Int.not_even_iff_odd.mpr ⟨-1, by ring⟩ h2
  · rw [IntegralLattice.isIndefinite_iff_exists_pos_and_exists_neg]
    refine ⟨⟨((rulingFiber + rulingSection : dp9Lattice) : Fin 10 → ℚ), ?_⟩,
      ⟨(zeroSection : Fin 10 → ℚ), ?_⟩⟩
    · simp [dp9Lattice_form_apply, Fin.sum_univ_eight]
    · simp [dp9Lattice_form_apply, Fin.sum_univ_eight]

/-! ### 2. Affine $E_8$, $D_8$, and $A_7$ Root Sublattices -/

/-- The nine simple roots $\alpha_0, \alpha_1, \dots, \alpha_8 \in I_{1,9}$ of affine $E_8$ in
Bourbaki numbering. -/
@[expose]
noncomputable def affineE8SimpleRoot : Fin 9 → dp9Lattice
  | ⟨0, _⟩ => matterCurve 1 - matterCurve 0
  | ⟨1, _⟩ => rulingSection - rulingFiber
  | ⟨2, _⟩ => matterCurve 7 - matterCurve 6
  | ⟨3, _⟩ => rulingFiber - matterCurve 6 - matterCurve 7
  | ⟨4, _⟩ => matterCurve 6 - matterCurve 5
  | ⟨5, _⟩ => matterCurve 5 - matterCurve 4
  | ⟨6, _⟩ => matterCurve 4 - matterCurve 3
  | ⟨7, _⟩ => matterCurve 3 - matterCurve 2
  | ⟨8, _⟩ => matterCurve 2 - matterCurve 1

/-- The eight simple roots $\alpha_1, \dots, \alpha_8 \in I_{1,9}$ of $E_8$ (0-indexed:
`e8SimpleRoot i` corresponds to $\alpha_{i+1}$). -/
@[expose]
noncomputable def e8SimpleRoot (i : Fin 8) : dp9Lattice :=
  affineE8SimpleRoot i.succ

/-- The nine simple roots $\beta_0, \beta_1, \dots, \beta_8 \in I_{1,9}$ of $\mathfrak{su}(2)
\oplus \mathfrak{so}(16)$. -/
@[expose]
noncomputable def boxSimpleRoot : Fin 9 → dp9Lattice
  | ⟨0, _⟩ => rulingFiber
  | ⟨1, _⟩ => matterCurve 1 - matterCurve 0
  | ⟨2, _⟩ => matterCurve 2 - matterCurve 1
  | ⟨3, _⟩ => matterCurve 3 - matterCurve 2
  | ⟨4, _⟩ => matterCurve 4 - matterCurve 3
  | ⟨5, _⟩ => matterCurve 5 - matterCurve 4
  | ⟨6, _⟩ => matterCurve 6 - matterCurve 5
  | ⟨7, _⟩ => matterCurve 7 - matterCurve 6
  | ⟨8, _⟩ => rulingFiber - matterCurve 6 - matterCurve 7

/-- The eight simple roots $\beta_1, \dots, \beta_8 \in I_{1,9}$ of $\Lambda_{D_8}$. -/
@[expose]
noncomputable def d8SimpleRoot (i : Fin 8) : dp9Lattice :=
  boxSimpleRoot i.succ

/-- The seven simple roots $\beta_1, \dots, \beta_7 \in I_{1,9}$ of $\Lambda_{A_7}$. -/
@[expose]
noncomputable def a7SimpleRoot (i : Fin 7) : dp9Lattice :=
  boxSimpleRoot ⟨i.val + 1, by omega⟩

theorem affineE8SimpleRoot_def : affineE8SimpleRoot = fun
  | ⟨0, _⟩ => matterCurve 1 - matterCurve 0
  | ⟨1, _⟩ => rulingSection - rulingFiber
  | ⟨2, _⟩ => matterCurve 7 - matterCurve 6
  | ⟨3, _⟩ => rulingFiber - matterCurve 6 - matterCurve 7
  | ⟨4, _⟩ => matterCurve 6 - matterCurve 5
  | ⟨5, _⟩ => matterCurve 5 - matterCurve 4
  | ⟨6, _⟩ => matterCurve 4 - matterCurve 3
  | ⟨7, _⟩ => matterCurve 3 - matterCurve 2
  | ⟨8, _⟩ => matterCurve 2 - matterCurve 1 := by rfl

theorem e8SimpleRoot_apply (i : Fin 8) : e8SimpleRoot i = affineE8SimpleRoot i.succ := by rfl

theorem e8SimpleRoot_zero : e8SimpleRoot 0 = rulingSection - rulingFiber := by rfl

theorem boxSimpleRoot_def : boxSimpleRoot = fun
  | ⟨0, _⟩ => rulingFiber
  | ⟨1, _⟩ => matterCurve 1 - matterCurve 0
  | ⟨2, _⟩ => matterCurve 2 - matterCurve 1
  | ⟨3, _⟩ => matterCurve 3 - matterCurve 2
  | ⟨4, _⟩ => matterCurve 4 - matterCurve 3
  | ⟨5, _⟩ => matterCurve 5 - matterCurve 4
  | ⟨6, _⟩ => matterCurve 6 - matterCurve 5
  | ⟨7, _⟩ => matterCurve 7 - matterCurve 6
  | ⟨8, _⟩ => rulingFiber - matterCurve 6 - matterCurve 7 := by rfl

theorem d8SimpleRoot_apply (i : Fin 8) : d8SimpleRoot i = boxSimpleRoot i.succ := by rfl

theorem a7SimpleRoot_apply (i : Fin 7) :
    a7SimpleRoot i = boxSimpleRoot ⟨i.val + 1, by omega⟩ := by rfl

/-- The affine $E_8$ null-root relation
$E = 2\alpha_1 + 4\alpha_3 + 6\alpha_4 + 3\alpha_2 + 5\alpha_5 + 4\alpha_6 + 3\alpha_7
+ 2\alpha_8 + \alpha_0$. -/
theorem ellipticFiber_eq_affineE8_comb :
    ellipticFiber =
      2 • affineE8SimpleRoot 1 + 4 • affineE8SimpleRoot 3 + 6 • affineE8SimpleRoot 4 +
        3 • affineE8SimpleRoot 2 + 5 • affineE8SimpleRoot 5 + 4 • affineE8SimpleRoot 6 +
        3 • affineE8SimpleRoot 7 + 2 • affineE8SimpleRoot 8 + affineE8SimpleRoot 0 := by
  apply dp9Coord.injective
  ext j
  fin_cases j <;> simp [affineE8SimpleRoot]

private def dp9CoordForm (u v : Fin 10 → ℤ) : ℤ :=
  u 0 * v 1 + u 1 * v 0 - ∑ i : Fin 8, u (Fin.natAdd 2 i) * v (Fin.natAdd 2 i)

private theorem dp9Lattice_integralForm_eq_dp9CoordForm (x y : dp9Lattice) :
    dp9Lattice.integralForm x y = dp9CoordForm (dp9Coord x) (dp9Coord y) :=
  dp9Lattice_integralForm_apply x y

private def affineE8RootVec : Fin 9 → Fin 10 → ℤ
  | ⟨0, _⟩ => ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1]
  | ⟨3, _⟩ => ![1, 0, 0, 0, 0, 0, 0, 0, -1, -1]
  | ⟨4, _⟩ => ![0, 0, 0, 0, 0, 0, 0, -1, 1, 0]
  | ⟨5, _⟩ => ![0, 0, 0, 0, 0, 0, -1, 1, 0, 0]
  | ⟨6, _⟩ => ![0, 0, 0, 0, 0, -1, 1, 0, 0, 0]
  | ⟨7, _⟩ => ![0, 0, 0, 0, -1, 1, 0, 0, 0, 0]
  | ⟨8, _⟩ => ![0, 0, 0, -1, 1, 0, 0, 0, 0, 0]

private def boxRootVec : Fin 9 → Fin 10 → ℤ
  | ⟨0, _⟩ => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0]
  | ⟨2, _⟩ => ![0, 0, 0, -1, 1, 0, 0, 0, 0, 0]
  | ⟨3, _⟩ => ![0, 0, 0, 0, -1, 1, 0, 0, 0, 0]
  | ⟨4, _⟩ => ![0, 0, 0, 0, 0, -1, 1, 0, 0, 0]
  | ⟨5, _⟩ => ![0, 0, 0, 0, 0, 0, -1, 1, 0, 0]
  | ⟨6, _⟩ => ![0, 0, 0, 0, 0, 0, 0, -1, 1, 0]
  | ⟨7, _⟩ => ![0, 0, 0, 0, 0, 0, 0, 0, -1, 1]
  | ⟨8, _⟩ => ![1, 0, 0, 0, 0, 0, 0, 0, -1, -1]

private theorem dp9Coord_affineE8SimpleRoot (i : Fin 9) :
    dp9Coord (affineE8SimpleRoot i) = affineE8RootVec i := by
  fin_cases i <;>
    (rw [affineE8SimpleRoot];
      simp only [map_sub, dp9Coord_rulingFiber, dp9Coord_rulingSection, dp9Coord_matterCurve];
      decide)

private theorem dp9Coord_boxSimpleRoot (i : Fin 9) :
    dp9Coord (boxSimpleRoot i) = boxRootVec i := by
  fin_cases i <;>
    (rw [boxSimpleRoot];
      simp only [map_sub, dp9Coord_rulingFiber, dp9Coord_matterCurve];
      decide)

private theorem e8GramMat_eq :
    Matrix.of (fun i j : Fin 8 ↦
      dp9CoordForm (affineE8RootVec i.succ) (affineE8RootVec j.succ)) = -CartanMatrix.E 8 := by
  decide

private theorem d8GramMat_eq :
    Matrix.of (fun i j : Fin 8 ↦
      dp9CoordForm (boxRootVec i.succ) (boxRootVec j.succ)) = -CartanMatrix.D 8 := by
  decide

private theorem a7GramMat_eq :
    Matrix.of (fun i j : Fin 7 ↦
      dp9CoordForm (boxRootVec ⟨i.val + 1, by omega⟩) (boxRootVec ⟨j.val + 1, by omega⟩)) =
      -CartanMatrix.A 7 := by
  decide

/-- Pairwise intersection pairings of the $E_8$ simple roots reproduce $-C_{E_8}$. -/
theorem integralForm_e8SimpleRoot (i j : Fin 8) :
    dp9Lattice.integralForm (e8SimpleRoot i) (e8SimpleRoot j) = -CartanMatrix.E 8 i j := by
  rw [dp9Lattice_integralForm_eq_dp9CoordForm, e8SimpleRoot_apply i, e8SimpleRoot_apply j,
    dp9Coord_affineE8SimpleRoot, dp9Coord_affineE8SimpleRoot]
  exact congrFun (congrFun e8GramMat_eq i) j

/-- Pairwise intersection pairings of the $D_8$ simple roots reproduce $-C_{D_8}$. -/
theorem integralForm_d8SimpleRoot (i j : Fin 8) :
    dp9Lattice.integralForm (d8SimpleRoot i) (d8SimpleRoot j) = -CartanMatrix.D 8 i j := by
  rw [dp9Lattice_integralForm_eq_dp9CoordForm, d8SimpleRoot_apply i, d8SimpleRoot_apply j,
    dp9Coord_boxSimpleRoot, dp9Coord_boxSimpleRoot]
  exact congrFun (congrFun d8GramMat_eq i) j

/-- Pairwise intersection pairings of the $A_7$ simple roots reproduce $-C_{A_7}$. -/
theorem integralForm_a7SimpleRoot (i j : Fin 7) :
    dp9Lattice.integralForm (a7SimpleRoot i) (a7SimpleRoot j) = -CartanMatrix.A 7 i j := by
  rw [dp9Lattice_integralForm_eq_dp9CoordForm, a7SimpleRoot_apply i, a7SimpleRoot_apply j,
    dp9Coord_boxSimpleRoot, dp9Coord_boxSimpleRoot]
  exact congrFun (congrFun a7GramMat_eq i) j

@[simp]
theorem integralForm_affineE8SimpleRoot_ellipticFiber (i : Fin 9) :
    dp9Lattice.integralForm (affineE8SimpleRoot i) ellipticFiber = 0 := by
  have hmat :
      Matrix.of (fun (k : Fin 9) (_ : Fin 1) ↦
        dp9CoordForm (affineE8RootVec k) (fun j ↦ if j.val < 2 then 2 else -1)) =
        (0 : Matrix (Fin 9) (Fin 1) ℤ) := by
    decide
  rw [dp9Lattice_integralForm_eq_dp9CoordForm, dp9Coord_affineE8SimpleRoot]
  have hE : dp9Coord ellipticFiber = fun j ↦ if j.val < 2 then 2 else -1 :=
    funext dp9Coord_ellipticFiber
  rw [hE]
  exact congrFun (congrFun hmat i) 0

@[simp]
theorem integralForm_e8SimpleRoot_ellipticFiber (i : Fin 8) :
    dp9Lattice.integralForm (e8SimpleRoot i) ellipticFiber = 0 :=
  integralForm_affineE8SimpleRoot_ellipticFiber i.succ

@[simp]
theorem integralForm_e8SimpleRoot_zeroSection (i : Fin 8) :
    dp9Lattice.integralForm (e8SimpleRoot i) zeroSection = 0 := by
  have hmat :
      Matrix.of (fun (k : Fin 8) (_ : Fin 1) ↦
        dp9CoordForm (affineE8RootVec k.succ) (Pi.single 2 1)) =
        (0 : Matrix (Fin 8) (Fin 1) ℤ) := by
    decide
  rw [dp9Lattice_integralForm_eq_dp9CoordForm, e8SimpleRoot_apply, dp9Coord_affineE8SimpleRoot,
    dp9Coord_zeroSection]
  exact congrFun (congrFun hmat i) 0

/-- The $E_8$ root sublattice $\Lambda_{E_8} = \langle \alpha_1, \dots, \alpha_8
\rangle_{\mathbb{Z}} \subset I_{1,9}$. -/
noncomputable def e8Submodule : Submodule ℤ dp9Lattice :=
  Submodule.span ℤ (Set.range e8SimpleRoot)

/-- The affine $E_8$ sublattice $E^\perp = \{ x \in I_{1,9} \mid x \cdot E = 0 \}$. -/
noncomputable def affineE8Submodule : Submodule ℤ dp9Lattice :=
  LinearMap.ker (dp9Lattice.integralForm.flip ellipticFiber)

/-- The $D_8$ root sublattice $\Lambda_{D_8} = \langle \beta_1, \dots, \beta_8 \rangle_{\mathbb{Z}}
\subset I_{1,9}$. -/
noncomputable def d8Submodule : Submodule ℤ dp9Lattice :=
  Submodule.span ℤ (Set.range d8SimpleRoot)

/-- The $A_7$ root sublattice $\Lambda_{A_7} = \langle \beta_1, \dots, \beta_7 \rangle_{\mathbb{Z}}
\subset I_{1,9}$. -/
noncomputable def a7Submodule : Submodule ℤ dp9Lattice :=
  Submodule.span ℤ (Set.range a7SimpleRoot)

@[simp]
theorem mem_affineE8Submodule_iff (x : dp9Lattice) :
    x ∈ affineE8Submodule ↔ dp9Lattice.integralForm x ellipticFiber = 0 := by
  rfl

theorem a7Submodule_le_d8Submodule : a7Submodule ≤ d8Submodule := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩

theorem d8Submodule_le_affineE8Submodule : d8Submodule ≤ affineE8Submodule := by
  have hmat :
      Matrix.of (fun (i : Fin 8) (_ : Fin 1) ↦
        dp9CoordForm (boxRootVec i.succ) (fun j ↦ if j.val < 2 then 2 else -1)) =
        (0 : Matrix (Fin 8) (Fin 1) ℤ) := by
    decide
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, mem_affineE8Submodule_iff, dp9Lattice_integralForm_eq_dp9CoordForm,
    d8SimpleRoot_apply, dp9Coord_boxSimpleRoot]
  have hE : dp9Coord ellipticFiber = fun j ↦ if j.val < 2 then 2 else -1 :=
    funext dp9Coord_ellipticFiber
  rw [hE]
  exact congrFun (congrFun hmat i) 0

theorem e8Submodule_le_affineE8Submodule : e8Submodule ≤ affineE8Submodule := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact integralForm_e8SimpleRoot_ellipticFiber i

private def e8CoeffVec (c : Fin 10 → ℤ) : Fin 8 → ℤ :=
  ![c 1, c 0 + c 1 + c 9, c 0 + c 1, -(c 3 + c 4 + c 5 + c 6 + c 7),
    -(c 3 + c 4 + c 5 + c 6), -(c 3 + c 4 + c 5), -(c 3 + c 4), -c 3]

private noncomputable def e8CoeffMap : dp9Lattice →ₗ[ℤ] (Fin 8 → ℤ) where
  toFun x := e8CoeffVec (dp9Coord x)
  map_add' x y := by ext k; fin_cases k <;> simp [e8CoeffVec] <;> ring
  map_smul' r x := by ext k; fin_cases k <;> simp [e8CoeffVec] <;> ring

private theorem e8CoeffMap_e8SimpleRoot (i : Fin 8) :
    e8CoeffMap (e8SimpleRoot i) = Pi.single i 1 := by
  have hmat : Matrix.of (fun k l : Fin 8 ↦ e8CoeffVec (affineE8RootVec k.succ) l) = 1 := by
    decide
  ext k
  change e8CoeffVec (dp9Coord (e8SimpleRoot i)) k = (Pi.single i (1 : ℤ) : Fin 8 → ℤ) k
  rw [e8SimpleRoot_apply, dp9Coord_affineE8SimpleRoot]
  have h := congrFun (congrFun hmat i) k
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h

private theorem eq_sum_e8CoeffMap_of_ortho {x : dp9Lattice}
    (hE : dp9Lattice.integralForm x ellipticFiber = 0)
    (hσ : dp9Lattice.integralForm x zeroSection = 0) :
    x = ∑ i : Fin 8, e8CoeffMap x i • e8SimpleRoot i := by
  rw [dp9Lattice_integralForm_apply] at hE hσ
  simp only [dp9Coord_ellipticFiber, dp9Coord_zeroSection, Fin.sum_univ_eight] at hE hσ
  apply dp9Coord.injective
  ext j
  simp only [Fin.sum_univ_eight, e8CoeffMap, e8CoeffVec, LinearMap.coe_mk, AddHom.coe_mk,
    e8SimpleRoot, affineE8SimpleRoot]
  fin_cases j <;> simp_all <;> linarith

/-- Characterization of $\Lambda_{E_8}$ as $\langle E, \sigma_0 \rangle^\perp \subset I_{1,9}$. -/
theorem mem_e8Submodule_iff (x : dp9Lattice) :
    x ∈ e8Submodule ↔
      dp9Lattice.integralForm x ellipticFiber = 0 ∧
        dp9Lattice.integralForm x zeroSection = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨integralForm_e8SimpleRoot_ellipticFiber i, integralForm_e8SimpleRoot_zeroSection i⟩
    | zero => simp
    | add _ _ _ _ hy hz => simp [hy.1, hy.2, hz.1, hz.2]
    | smul _ _ _ hy => simp [hy.1, hy.2]
  · rintro ⟨hE, hσ⟩
    rw [eq_sum_e8CoeffMap_of_ortho hE hσ]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Every class in $E^\perp$ lies in the span of $\alpha_0, \alpha_1, \dots, \alpha_8$. -/
theorem affineE8Submodule_eq_span :
    affineE8Submodule = Submodule.span ℤ (Set.range affineE8SimpleRoot) := by
  apply le_antisymm
  · intro x hx
    rw [mem_affineE8Submodule_iff] at hx
    set k := dp9Lattice.integralForm x zeroSection
    have hdiff : x - k • ellipticFiber ∈ e8Submodule := by
      rw [mem_e8Submodule_iff]; simp [hx, k]
    have hsub : e8Submodule ≤ Submodule.span ℤ (Set.range affineE8SimpleRoot) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.succ, rfl⟩
    have hE_mem : ellipticFiber ∈ Submodule.span ℤ (Set.range affineE8SimpleRoot) := by
      rw [ellipticFiber_eq_affineE8_comb]
      refine Submodule.add_mem _ ?_ (Submodule.subset_span ⟨0, rfl⟩)
      repeat'
        refine Submodule.add_mem _ ?_
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    simpa using Submodule.add_mem _ (hsub hdiff) (Submodule.smul_mem _ k hE_mem)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact integralForm_affineE8SimpleRoot_ellipticFiber i

/-! ### 3. Simple-Root Bases and Canonical Lattice Isometries -/

private noncomputable def e8CoordEquiv : e8Submodule ≃ₗ[ℤ] (Fin 8 → ℤ) where
  toFun x := e8CoeffMap x.1
  invFun f := ⟨∑ i : Fin 8, f i • e8SimpleRoot i,
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    ext1
    obtain ⟨hE, hσ⟩ := (mem_e8Submodule_iff x).mp hx
    exact (eq_sum_e8CoeffMap_of_ortho hE hσ).symm
  right_inv f := by
    ext i
    simp [map_sum, e8CoeffMap_e8SimpleRoot, Pi.single_apply]
  map_add' x y := map_add e8CoeffMap x.1 y.1
  map_smul' r x := map_smul e8CoeffMap r x.1

/-- The $\mathbb{Z}$-basis $(\alpha_1, \dots, \alpha_8)$ of `e8Submodule`. -/
noncomputable def e8SimpleRootBasis : Module.Basis (Fin 8) ℤ e8Submodule :=
  (Pi.basisFun ℤ (Fin 8)).map e8CoordEquiv.symm

@[simp]
theorem coe_e8SimpleRootBasis (i : Fin 8) :
    (e8SimpleRootBasis i : dp9Lattice) = e8SimpleRoot i := by
  simp [e8SimpleRootBasis, e8CoordEquiv]

/-- Canonical `TauCeti.IntegralLattice.Isometry` identifying $-(\Lambda_{E_8})$ inside $I_{1,9}$
with `TauCeti.IntegralLattice.typeE₈RootLattice`. -/
noncomputable def e8RootLatticeIsometry :
    IntegralLattice.Isometry (-(dp9Lattice.restrict e8Submodule))
      IntegralLattice.typeE₈RootLattice := by
  let b : Module.Basis (Fin 8) ℤ ↥(dp9Lattice.restrict e8Submodule) :=
    e8SimpleRootBasis.map (dp9Lattice.restrictCarrierEquiv e8Submodule)
  let b' : Module.Basis (Fin 8) ℤ IntegralLattice.typeE₈RootLattice :=
    (IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ (Fin 8)) (CartanMatrix.E 8)
      (CartanMatrix.E_isSymm 8)).map
      (LinearEquiv.ofEq _ _
        (congrArg IntegralLattice.carrier IntegralLattice.typeE₈RootLattice_def.symm))
  refine IntegralLattice.Isometry.ofGramMatrixEq
    (b : Module.Basis (Fin 8) ℤ ↥(-(dp9Lattice.restrict e8Submodule))) b' ?_
  rw [IntegralLattice.gramMatrix_neg]
  ext i j
  rw [Matrix.neg_apply, IntegralLattice.gramMatrix_apply, IntegralLattice.gramMatrix_apply]
  change -(dp9Lattice.restrict e8Submodule).integralForm
      (dp9Lattice.restrictCarrierEquiv e8Submodule (e8SimpleRootBasis i))
      (dp9Lattice.restrictCarrierEquiv e8Submodule (e8SimpleRootBasis j)) = _
  rw [IntegralLattice.integralForm_restrictCarrierEquiv, coe_e8SimpleRootBasis,
    coe_e8SimpleRootBasis, integralForm_e8SimpleRoot, neg_neg]
  apply Int.cast_injective (α := ℚ)
  rw [IntegralLattice.integralForm_cast]
  have hb' : ∀ k, (b' k : Fin 8 → ℚ) = IntegralLattice.typeE₈SimpleRoot k := fun k ↦ by
    simp [b', IntegralLattice.typeE₈SimpleRoot_eq_basisFun]
  rw [hb', hb', IntegralLattice.form_typeE₈SimpleRoot_typeE₈SimpleRoot]

/-- The rank-2 unimodular section-fiber lattice with Gram matrix
$\begin{pmatrix} 0 & 1 \\ 1 & -1 \end{pmatrix}$. -/
@[expose, reducible]
noncomputable def sectionFiberLattice : IntegralLattice (Fin 2 → ℚ) :=
  IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 2))
    (Matrix.of ![![(0 : ℤ), 1], ![1, -1]])
    (by decide)

private noncomputable def dp9DecompProj : dp9Lattice →ₗ[ℤ] dp9Lattice :=
  LinearMap.id -
    (dp9Lattice.integralForm.flip zeroSection +
      dp9Lattice.integralForm.flip ellipticFiber).smulRight ellipticFiber -
    (dp9Lattice.integralForm.flip ellipticFiber).smulRight zeroSection

private theorem dp9DecompProj_apply (x : dp9Lattice) :
    dp9DecompProj x =
      x - (dp9Lattice.integralForm x zeroSection + dp9Lattice.integralForm x ellipticFiber) •
          ellipticFiber - dp9Lattice.integralForm x ellipticFiber • zeroSection := by
  rfl

private noncomputable def dp9DecompCoordMap : dp9Lattice →ₗ[ℤ] (Fin 2 ⊕ Fin 8 → ℤ) where
  toFun x := Sum.elim
    ![dp9Lattice.integralForm x zeroSection + dp9Lattice.integralForm x ellipticFiber,
      dp9Lattice.integralForm x ellipticFiber]
    (e8CoeffMap (dp9DecompProj x))
  map_add' x y := by
    ext s; rcases s with a | k
    · fin_cases a
      · simp; ring
      · simp
    · simp only [Sum.elim_inr, Pi.add_apply]
      rw [map_add, map_add, Pi.add_apply]
  map_smul' r x := by
    ext s; rcases s with a | k
    · fin_cases a
      · simp; ring
      · simp
    · simp only [Sum.elim_inr, Pi.smul_apply, RingHom.id_apply]
      rw [map_zsmul, map_zsmul, Pi.smul_apply]

private noncomputable def dp9DecompCoordEquiv : dp9Lattice ≃ₗ[ℤ] (Fin 2 ⊕ Fin 8 → ℤ) where
  toLinearMap := dp9DecompCoordMap
  invFun f := f (Sum.inl 0) • ellipticFiber + f (Sum.inl 1) • zeroSection +
    ∑ k : Fin 8, f (Sum.inr k) • e8SimpleRoot k
  left_inv x := by
    set p := dp9Lattice.integralForm x zeroSection + dp9Lattice.integralForm x ellipticFiber
    set q := dp9Lattice.integralForm x ellipticFiber
    have hproj : dp9DecompProj x = x - p • ellipticFiber - q • zeroSection := rfl
    have hE : dp9Lattice.integralForm (dp9DecompProj x) ellipticFiber = 0 := by
      rw [hproj]; simp [p, q]
    have hσ : dp9Lattice.integralForm (dp9DecompProj x) zeroSection = 0 := by
      rw [hproj]; simp [p, q]
    have hrepr := (eq_sum_e8CoeffMap_of_ortho hE hσ).symm
    change p • ellipticFiber + q • zeroSection +
      ∑ k : Fin 8, e8CoeffMap (dp9DecompProj x) k • e8SimpleRoot k = x
    rw [hrepr, hproj]
    abel
  right_inv f := by
    ext s; rcases s with a | k
    · fin_cases a <;>
        simp [dp9DecompCoordMap, map_add, map_sum, integralForm_e8SimpleRoot_ellipticFiber,
          integralForm_e8SimpleRoot_zeroSection]
    · change e8CoeffMap (dp9DecompProj
          (f (Sum.inl 0) • ellipticFiber + f (Sum.inl 1) • zeroSection +
            ∑ j : Fin 8, f (Sum.inr j) • e8SimpleRoot j)) k = f (Sum.inr k)
      have hrem : dp9DecompProj
          (f (Sum.inl 0) • ellipticFiber + f (Sum.inl 1) • zeroSection +
            ∑ j : Fin 8, f (Sum.inr j) • e8SimpleRoot j) =
          ∑ j : Fin 8, f (Sum.inr j) • e8SimpleRoot j := by
        rw [dp9DecompProj_apply]
        simp [map_add, map_sum]
        abel
      rw [hrem]
      simp [map_sum, e8CoeffMap_e8SimpleRoot, Pi.single_apply]

/-- Explicit orthogonal decomposition $I_{1,9} \simeq \begin{pmatrix} 0 & 1 \\ 1 & -1 \end{pmatrix}
\oplus (-E_8)$ as a `TauCeti.IntegralLattice.Isometry`. -/
noncomputable def dp9DecompositionIsometry :
    IntegralLattice.Isometry dp9Lattice
      (sectionFiberLattice.orthogonalSum (-IntegralLattice.typeE₈RootLattice)) := by
  let bI : Module.Basis (Fin 2 ⊕ Fin 8) ℤ dp9Lattice :=
    (Pi.basisFun ℤ (Fin 2 ⊕ Fin 8)).map dp9DecompCoordEquiv.symm
  let bSF : Module.Basis (Fin 2) ℤ sectionFiberLattice :=
    IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ (Fin 2))
      (Matrix.of ![![(0 : ℤ), 1], ![1, -1]]) _
  let bE8 : Module.Basis (Fin 8) ℤ ↥IntegralLattice.typeE₈RootLattice :=
    (IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ (Fin 8)) (CartanMatrix.E 8)
      (CartanMatrix.E_isSymm 8)).map
      (LinearEquiv.ofEq _ _
        (congrArg IntegralLattice.carrier IntegralLattice.typeE₈RootLattice_def.symm))
  let bTarget := IntegralLattice.orthogonalSumBasis sectionFiberLattice
    (-IntegralLattice.typeE₈RootLattice) bSF
    (bE8 : Module.Basis (Fin 8) ℤ ↥(-IntegralLattice.typeE₈RootLattice))
  refine IntegralLattice.Isometry.ofGramMatrixEq bI bTarget ?_
  rw [IntegralLattice.gramMatrix_orthogonalSum, IntegralLattice.gramMatrix_ofGramMatrix,
    IntegralLattice.gramMatrix_neg]
  ext s t
  have hb0 : bI (Sum.inl 0) = ellipticFiber := by simp [bI, dp9DecompCoordEquiv]
  have hb1 : bI (Sum.inl 1) = zeroSection := by simp [bI, dp9DecompCoordEquiv]
  have hbr : ∀ k, bI (Sum.inr k) = e8SimpleRoot k := fun k ↦ by
    simp [bI, dp9DecompCoordEquiv, Pi.single_apply]
  rcases s with a | k <;> rcases t with b | l
  · fin_cases a <;> fin_cases b <;> simp [IntegralLattice.gramMatrix_apply, hb0, hb1]
  · fin_cases a <;>
      simp [IntegralLattice.gramMatrix_apply, hb0, hb1, hbr,
        show dp9Lattice.integralForm ellipticFiber (e8SimpleRoot l) = 0 by
          rw [dp9Lattice.isSymm_integralForm.eq, integralForm_e8SimpleRoot_ellipticFiber],
        show dp9Lattice.integralForm zeroSection (e8SimpleRoot l) = 0 by
          rw [dp9Lattice.isSymm_integralForm.eq, integralForm_e8SimpleRoot_zeroSection]]
  · fin_cases b <;> simp [IntegralLattice.gramMatrix_apply, hb0, hb1, hbr]
  · simp only [IntegralLattice.gramMatrix_apply, hbr, integralForm_e8SimpleRoot,
      Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, neg_inj]
    apply Int.cast_injective (α := ℚ)
    rw [IntegralLattice.integralForm_cast]
    have hbk : ∀ m, (bE8 m : Fin 8 → ℚ) = IntegralLattice.typeE₈SimpleRoot m := fun m ↦ by
      simp [bE8, IntegralLattice.typeE₈SimpleRoot_eq_basisFun]
    rw [hbk, hbk, IntegralLattice.form_typeE₈SimpleRoot_typeE₈SimpleRoot]

private def d8CoeffVec (c : Fin 10 → ℤ) : Fin 8 → ℤ :=
  ![-c 2, -(c 2 + c 3), -(c 2 + c 3 + c 4), -(c 2 + c 3 + c 4 + c 5),
    -(c 2 + c 3 + c 4 + c 5 + c 6), -(c 2 + c 3 + c 4 + c 5 + c 6 + c 7), c 0 + c 9, c 0]

private noncomputable def d8CoeffMap : dp9Lattice →ₗ[ℤ] (Fin 8 → ℤ) where
  toFun x := d8CoeffVec (dp9Coord x)
  map_add' x y := by ext k; fin_cases k <;> simp [d8CoeffVec] <;> ring
  map_smul' r x := by ext k; fin_cases k <;> simp [d8CoeffVec] <;> ring

private theorem d8CoeffMap_d8SimpleRoot (i : Fin 8) :
    d8CoeffMap (d8SimpleRoot i) = Pi.single i 1 := by
  have hmat : Matrix.of (fun k l : Fin 8 ↦ d8CoeffVec (boxRootVec k.succ) l) = 1 := by
    decide
  ext k
  change d8CoeffVec (dp9Coord (d8SimpleRoot i)) k = (Pi.single i (1 : ℤ) : Fin 8 → ℤ) k
  rw [d8SimpleRoot_apply, dp9Coord_boxSimpleRoot]
  have h := congrFun (congrFun hmat i) k
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h

private theorem eq_sum_d8CoeffMap_of_ortho {x : dp9Lattice}
    (hE : dp9Lattice.integralForm x ellipticFiber = 0)
    (hF : dp9Lattice.integralForm x rulingFiber = 0) :
    x = ∑ i : Fin 8, d8CoeffMap x i • d8SimpleRoot i := by
  rw [dp9Lattice_integralForm_apply] at hE hF
  simp only [dp9Coord_ellipticFiber, dp9Coord_rulingFiber, Fin.sum_univ_eight] at hE hF
  apply dp9Coord.injective; ext j
  simp only [Fin.sum_univ_eight, d8CoeffMap, d8CoeffVec, LinearMap.coe_mk, AddHom.coe_mk,
    d8SimpleRoot, boxSimpleRoot]
  fin_cases j <;> simp_all <;> linarith

/-- Characterization of $\Lambda_{D_8} = \{ x \in E^\perp \mid x \cdot F = 0 \}$. -/
theorem mem_d8Submodule_iff (x : dp9Lattice) :
    x ∈ d8Submodule ↔
      dp9Lattice.integralForm x ellipticFiber = 0 ∧
        dp9Lattice.integralForm x rulingFiber = 0 := by
  have hF0 : ∀ i : Fin 8, dp9Lattice.integralForm (d8SimpleRoot i) rulingFiber = 0 := fun i ↦ by
    have hmat :
        Matrix.of (fun (k : Fin 8) (_ : Fin 1) ↦
          dp9CoordForm (boxRootVec k.succ) (Pi.single 0 1)) =
          (0 : Matrix (Fin 8) (Fin 1) ℤ) := by
      decide
    rw [dp9Lattice_integralForm_eq_dp9CoordForm, d8SimpleRoot_apply, dp9Coord_boxSimpleRoot,
      dp9Coord_rulingFiber]
    exact congrFun (congrFun hmat i) 0
  constructor
  · intro hx
    refine ⟨d8Submodule_le_affineE8Submodule hx, ?_⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hF0 i
    | zero => simp
    | add _ _ _ _ hy hz => simp [hy, hz]
    | smul _ _ _ hy => simp [hy]
  · rintro ⟨hE, hF⟩
    rw [eq_sum_d8CoeffMap_of_ortho hE hF]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private noncomputable def d8CoordEquiv : d8Submodule ≃ₗ[ℤ] (Fin 8 → ℤ) where
  toFun x := d8CoeffMap x.1
  invFun f := ⟨∑ i : Fin 8, f i • d8SimpleRoot i,
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    ext1
    obtain ⟨hE, hF⟩ := (mem_d8Submodule_iff x).mp hx
    exact (eq_sum_d8CoeffMap_of_ortho hE hF).symm
  right_inv f := by ext i; simp [map_sum, d8CoeffMap_d8SimpleRoot, Pi.single_apply]
  map_add' x y := map_add d8CoeffMap x.1 y.1
  map_smul' r x := map_smul d8CoeffMap r x.1

/-- The $\mathbb{Z}$-basis $(\beta_1, \dots, \beta_8)$ of `d8Submodule`. -/
noncomputable def d8SimpleRootBasis : Module.Basis (Fin 8) ℤ d8Submodule :=
  (Pi.basisFun ℤ (Fin 8)).map d8CoordEquiv.symm

@[simp]
theorem coe_d8SimpleRootBasis (i : Fin 8) :
    (d8SimpleRootBasis i : dp9Lattice) = d8SimpleRoot i := by
  simp [d8SimpleRootBasis, d8CoordEquiv]

/-- Canonical `TauCeti.IntegralLattice.Isometry` identifying $-(\Lambda_{D_8})$ inside $I_{1,9}$
with `TauCeti.IntegralLattice.checkerboardLattice 8`. -/
noncomputable def d8RootLatticeIsometry :
    IntegralLattice.Isometry (-(dp9Lattice.restrict d8Submodule))
      (IntegralLattice.checkerboardLattice 8) := by
  let b : Module.Basis (Fin 8) ℤ ↥(dp9Lattice.restrict d8Submodule) :=
    d8SimpleRootBasis.map (dp9Lattice.restrictCarrierEquiv d8Submodule)
  refine IntegralLattice.Isometry.ofGramMatrixEq
    (b : Module.Basis (Fin 8) ℤ ↥(-(dp9Lattice.restrict d8Submodule)))
    (IntegralLattice.checkerboardSimpleRootBasis 8 (by omega)) ?_
  rw [IntegralLattice.gramMatrix_neg, IntegralLattice.gramMatrix_checkerboardSimpleRootBasis]
  ext i j
  rw [Matrix.neg_apply, IntegralLattice.gramMatrix_apply]
  change -(dp9Lattice.restrict d8Submodule).integralForm
      (dp9Lattice.restrictCarrierEquiv d8Submodule (d8SimpleRootBasis i))
      (dp9Lattice.restrictCarrierEquiv d8Submodule (d8SimpleRootBasis j)) = _
  rw [IntegralLattice.integralForm_restrictCarrierEquiv, coe_d8SimpleRootBasis,
    coe_d8SimpleRootBasis, integralForm_d8SimpleRoot, neg_neg]

private def a7CoeffVec (c : Fin 10 → ℤ) : Fin 7 → ℤ :=
  ![-c 2, -(c 2 + c 3), -(c 2 + c 3 + c 4), -(c 2 + c 3 + c 4 + c 5),
    -(c 2 + c 3 + c 4 + c 5 + c 6), -(c 2 + c 3 + c 4 + c 5 + c 6 + c 7),
    -(c 2 + c 3 + c 4 + c 5 + c 6 + c 7 + c 8)]

private noncomputable def a7CoeffMap : dp9Lattice →ₗ[ℤ] (Fin 7 → ℤ) where
  toFun x := a7CoeffVec (dp9Coord x)
  map_add' x y := by ext k; fin_cases k <;> simp [a7CoeffVec] <;> ring
  map_smul' r x := by ext k; fin_cases k <;> simp [a7CoeffVec] <;> ring

private theorem a7CoeffMap_a7SimpleRoot (i : Fin 7) :
    a7CoeffMap (a7SimpleRoot i) = Pi.single i 1 := by
  have hmat :
      Matrix.of (fun k l : Fin 7 ↦
        a7CoeffVec (boxRootVec ⟨k.val + 1, by omega⟩) l) = 1 := by
    decide
  ext k
  change a7CoeffVec (dp9Coord (a7SimpleRoot i)) k = (Pi.single i (1 : ℤ) : Fin 7 → ℤ) k
  rw [a7SimpleRoot_apply, dp9Coord_boxSimpleRoot]
  have h := congrFun (congrFun hmat i) k
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h

private theorem eq_sum_a7CoeffMap_of_ortho {x : dp9Lattice}
    (hE : dp9Lattice.integralForm x ellipticFiber = 0)
    (hF : dp9Lattice.integralForm x rulingFiber = 0)
    (hSec : dp9Lattice.integralForm x rulingSection = 0) :
    x = ∑ i : Fin 7, a7CoeffMap x i • a7SimpleRoot i := by
  rw [dp9Lattice_integralForm_apply] at hE hF hSec
  simp only [dp9Coord_ellipticFiber, dp9Coord_rulingFiber, dp9Coord_rulingSection,
    Fin.sum_univ_eight] at hE hF hSec
  apply dp9Coord.injective; ext j
  simp only [Fin.sum_univ_seven, a7CoeffMap, a7CoeffVec, LinearMap.coe_mk, AddHom.coe_mk,
    a7SimpleRoot, boxSimpleRoot]
  fin_cases j <;> simp_all <;> linarith

/-- Characterization of $\Lambda_{A_7} = \{ x \in E^\perp \mid x \cdot F = 0 \text{ and }
x \cdot \Sigma = 0 \}$. -/
theorem mem_a7Submodule_iff (x : dp9Lattice) :
    x ∈ a7Submodule ↔
      dp9Lattice.integralForm x ellipticFiber = 0 ∧
        dp9Lattice.integralForm x rulingFiber = 0 ∧
        dp9Lattice.integralForm x rulingSection = 0 := by
  have hS0 : ∀ i : Fin 7, dp9Lattice.integralForm (a7SimpleRoot i) rulingSection = 0 := fun i ↦ by
    have hmat :
        Matrix.of (fun (k : Fin 7) (_ : Fin 1) ↦
          dp9CoordForm (boxRootVec ⟨k.val + 1, by omega⟩) (Pi.single 1 1)) =
          (0 : Matrix (Fin 7) (Fin 1) ℤ) := by
      decide
    rw [dp9Lattice_integralForm_eq_dp9CoordForm, a7SimpleRoot_apply, dp9Coord_boxSimpleRoot,
      dp9Coord_rulingSection]
    exact congrFun (congrFun hmat i) 0
  constructor
  · intro hx
    refine ⟨d8Submodule_le_affineE8Submodule (a7Submodule_le_d8Submodule hx),
      ((mem_d8Submodule_iff x).mp (a7Submodule_le_d8Submodule hx)).2, ?_⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hS0 i
    | zero => simp
    | add _ _ _ _ hy hz => simp [hy, hz]
    | smul _ _ _ hy => simp [hy]
  · rintro ⟨hE, hF, hSec⟩
    rw [eq_sum_a7CoeffMap_of_ortho hE hF hSec]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private noncomputable def a7CoordEquiv : a7Submodule ≃ₗ[ℤ] (Fin 7 → ℤ) where
  toFun x := a7CoeffMap x.1
  invFun f := ⟨∑ i : Fin 7, f i • a7SimpleRoot i,
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  left_inv := fun ⟨x, hx⟩ ↦ by
    ext1
    obtain ⟨hE, hF, hSec⟩ := (mem_a7Submodule_iff x).mp hx
    exact (eq_sum_a7CoeffMap_of_ortho hE hF hSec).symm
  right_inv f := by ext i; simp [map_sum, a7CoeffMap_a7SimpleRoot, Pi.single_apply]
  map_add' x y := map_add a7CoeffMap x.1 y.1
  map_smul' r x := map_smul a7CoeffMap r x.1

/-- The $\mathbb{Z}$-basis $(\beta_1, \dots, \beta_7)$ of `a7Submodule`. -/
noncomputable def a7SimpleRootBasis : Module.Basis (Fin 7) ℤ a7Submodule :=
  (Pi.basisFun ℤ (Fin 7)).map a7CoordEquiv.symm

@[simp]
theorem coe_a7SimpleRootBasis (i : Fin 7) :
    (a7SimpleRootBasis i : dp9Lattice) = a7SimpleRoot i := by
  simp [a7SimpleRootBasis, a7CoordEquiv]

/-- Canonical `TauCeti.IntegralLattice.Isometry` identifying $-(\Lambda_{A_7})$ inside $I_{1,9}$
with `TauCeti.IntegralLattice.typeARootLattice 7`. -/
noncomputable def a7RootLatticeIsometry :
    IntegralLattice.Isometry (-(dp9Lattice.restrict a7Submodule))
      (IntegralLattice.typeARootLattice 7) := by
  let b : Module.Basis (Fin 7) ℤ ↥(dp9Lattice.restrict a7Submodule) :=
    a7SimpleRootBasis.map (dp9Lattice.restrictCarrierEquiv a7Submodule)
  refine IntegralLattice.Isometry.ofGramMatrixEq
    (b : Module.Basis (Fin 7) ℤ ↥(-(dp9Lattice.restrict a7Submodule)))
    (IntegralLattice.typeASimpleRootBasis 7) ?_
  rw [IntegralLattice.gramMatrix_neg, IntegralLattice.gramMatrix_typeASimpleRootBasis]
  ext i j
  rw [Matrix.neg_apply, IntegralLattice.gramMatrix_apply]
  change -(dp9Lattice.restrict a7Submodule).integralForm
      (dp9Lattice.restrictCarrierEquiv a7Submodule (a7SimpleRootBasis i))
      (dp9Lattice.restrictCarrierEquiv a7Submodule (a7SimpleRootBasis j)) = _
  rw [IntegralLattice.integralForm_restrictCarrierEquiv, coe_a7SimpleRootBasis,
    coe_a7SimpleRootBasis, integralForm_a7SimpleRoot, neg_neg]

end Papers.arxiv_2608_21238
