module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Wu, Tomás Arias, "Vacuum Wannier
   Functions for First-Principles Scattering and Photoemission", arXiv:2603.14105 (v1),
   https://arxiv.org/abs/2603.14105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2603_14105.CanonicalSinc1D
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Canonical Vacuum Wannier Functions on Bravais Lattices in Arbitrary Dimension

Formalizes the multidimensional canonical (un-disentangled) vacuum Wannier function theory of
Wu and Arias (`arXiv:2603.14105v1`, End Matter), extending `CanonicalSinc1D.lean`:

1. **Multidimensional multiband reconstruction**: Given a $d$-dimensional Bravais lattice
   $\{\bm{a}_1, \dots, \bm{a}_d\} \subset \mathbb{R}^d$ of supercell volume $V_0 > 0$ and
   reconstruction integers $N_1, \dots, N_d \ge 1$ ($N_{\mathrm{tot}} = \prod_{i=1}^d N_i$),
   projecting position eigenstates onto the reduced Brillouin zone $\mathcal{B}_{\mathrm{red}}$
   of the reduced cell $\tilde{\bm{a}}_i = \bm{a}_i / N_i$ yields
   $W_{\bm{\mathcal{R}}}(\bm{x}) = \sqrt{V_0 / N_{\mathrm{tot}}} (2\pi)^{-d}
   \int_{\mathcal{B}_{\mathrm{red}}} e^{i \langle \bm{k}, \bm{x} - \bm{\mathcal{R}}
   \rangle}\,d\bm{k} = V_{\mathrm{red}}^{-1/2} \prod_{i=1}^d \mathrm{sinc}(\pi (x^{(i)} - m_i))$.
   Specializing to $d = 1, N_1 = 1, m_1 = 0$ recovers `canonicalSincWannier1D` (Eq. `eq:sinc`).
2. **Orthonormality, boundary commutator vanishing, and zero off-diagonal spread**: Proves
   $L^2(\mathbb{R}^d)$ orthonormality across all reduced-lattice sites, proves the Brillouin-zone
   divergence theorem linking $\int_{\mathcal{B}_{\mathrm{red}}} \nabla_{\bm{k}} e^{i\langle
   \bm{k}, \bm{v} \rangle}\,d\bm{k}$ to the boundary surface integral
   $\int_{\partial\mathcal{B}_{\mathrm{red}}} \hat{\bm{n}}(\bm{k})\,e^{i\langle\bm{k},
   \bm{v}\rangle}\,d^{d-1}\bm{k}$, proves the boundary commutator integral vanishes for all
   $\bm{\mathcal{R}}' - \bm{\mathcal{R}}$, and proves
   $\langle W_{\bm{\mathcal{R}}} | \hat{\bm{r}} | W_{\bm{\mathcal{R}}'} \rangle =
   \bm{\mathcal{R}}' \delta_{\bm{\mathcal{R}}, \bm{\mathcal{R}}'}$, so $\tilde{\Omega} = 0$.

## Source correspondence

- `submission.tex:175-194` (Eqs. (5), `eq:WR` (6), and (7), multidimensional Bravais
  reconstruction, $d = 1$ Eq. `eq:sinc` reduction, boundary commutator vanishing,
  position-operator diagonalization, and $\tilde{\Omega} = 0$).
-/

public section

namespace Papers.arxiv_2603_14105

open scoped BigOperators Matrix
open MeasureTheory intervalIntegral Module

section MultidimensionalBravais

private lemma sincPi_intCast (k : ℤ) : Real.sinc (Real.pi * (k : ℝ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)),
      mul_comm Real.pi, Real.sin_int_mul_pi, zero_div]
    simp [hk]

private lemma integral_exp_two_pi_mul_I (a : ℝ) :
    ∫ t in (-(1 / 2 : ℝ))..(1 / 2), Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (t : ℂ)) =
      (Real.sinc (Real.pi * a) : ℂ) := by
  by_cases ha : a = 0
  · subst ha; simp; norm_num
  · have hc : 2 * Real.pi * Complex.I * (a : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.ofReal_ne_zero.mpr ha
    rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ha)]
    have hsin :
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((1 / 2 : ℝ) : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) =
          2 * Complex.I * Complex.sin ((Real.pi * a : ℝ) : ℂ) := by
      rw [Complex.sin]
      have h1 : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
          Complex.exp (((Real.pi * a : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      have h2 : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) =
          Complex.exp (-(((Real.pi * a : ℝ) : ℂ) * Complex.I)) := by push_cast; ring_nf
      rw [h1, h2]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      simp only [Complex.I_sq]; ring
    rw [hsin]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hpi, ha', hI]

/-- Total number of reconstructed vacuum Wannier bands $N_{\mathrm{tot}} = \prod_{i=1}^d N_i$
for an $\{N_1 \times \dots \times N_d\}$ supercell reconstruction. -/
def totalBands {d : ℕ} (N : Fin d → ℕ) : ℕ :=
  ∏ i : Fin d, N i

/-- Positivity of $N_{\mathrm{tot}}$ when each reconstruction factor $N_i$ is positive. -/
theorem totalBands_pos {d : ℕ} {N : Fin d → ℕ} (hN : ∀ i, 0 < N i) :
    0 < totalBands N :=
  Finset.prod_pos (fun i _ ↦ hN i)

/-- Reduced real-space Bravais lattice vector $\tilde{\bm{a}}_i = \bm{a}_i / N_i$. -/
noncomputable def reducedLatticeVec {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (N : Fin d → ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  ((N i : ℝ)⁻¹) • b i

/-- Reduced Bravais lattice basis $\{\tilde{\bm{a}}_1, \dots, \tilde{\bm{a}}_d\}$ obtained by
scaling each supercell vector $\bm{a}_i$ by $1 / N_i$. -/
noncomputable def reducedLatticeBasis {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i) :
    Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  b.unitsSMul fun i ↦ Units.mk0 ((N i : ℝ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.mpr (hN i).ne'))

@[simp]
theorem reducedLatticeBasis_apply {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (i : Fin d) :
    reducedLatticeBasis b hN i = reducedLatticeVec b N i := by
  unfold reducedLatticeBasis reducedLatticeVec
  rw [Basis.unitsSMul_apply]
  rfl

/-- Supercell unit volume $V_0 = |\det(\bm{a}_1, \dots, \bm{a}_d)| > 0$. -/
noncomputable def supercellVolume {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  |((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.toMatrix b).det|

/-- Positivity of the supercell volume $V_0 > 0$. -/
theorem supercellVolume_pos {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    0 < supercellVolume b := by
  unfold supercellVolume
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hmul : (e.toMatrix b) * (b.toMatrix e) = 1 := Basis.toMatrix_mul_toMatrix_flip e b
  have hdet : (e.toMatrix b).det * (b.toMatrix e).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact abs_pos.mpr (left_ne_zero_of_mul_eq_one hdet)

/-- Reduced real-space unit cell volume $V_{\mathrm{red}} = V_0 / N_{\mathrm{tot}}$. -/
noncomputable def reducedCellVolume {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (N : Fin d → ℕ) : ℝ :=
  supercellVolume b / (totalBands N : ℝ)

/-- Positivity of the reduced real-space cell volume $V_{\mathrm{red}} > 0$. -/
theorem reducedCellVolume_pos {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i) :
    0 < reducedCellVolume b N :=
  div_pos (supercellVolume_pos b) (Nat.cast_pos.mpr (totalBands_pos hN))

/-- Reduced Bravais lattice site $\bm{\mathcal{R}}(m) = \sum_{i=1}^d m_i (\bm{a}_i / N_i)$
indexed by integer coordinates $m \in \mathbb{Z}^d$. -/
noncomputable def reducedLatticeSite {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (N : Fin d → ℕ) (m : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, (m i : ℝ) • reducedLatticeVec b N i

/-- Symmetric reciprocal-basis primitive cell $\mathcal{B}_{\mathrm{red}} =
\{\bm{k} \in \mathbb{R}^d : \forall i,\, |\langle \bm{k}, \tilde{\bm{a}}_i \rangle| \le \pi\}$
of the reduced real-space cell; this coincides with the Wigner--Seitz first Brillouin zone for
orthogonal lattices `b` and remains invariant under general $\{N_1 \times \dots \times N_d\}$
folding, while differing from the Wigner--Seitz Voronoi cell on oblique lattices. -/
def reducedBrillouinZone {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (N : Fin d → ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {k | ∀ i : Fin d, |inner ℝ k (reducedLatticeVec b N i)| ≤ Real.pi}

/-- Canonical multidimensional vacuum Wannier function centered at $\bm{\mathcal{R}}(m)$:
$W_{b, N, m}(\bm{x}) = \sqrt{\frac{V_0}{N_{\mathrm{tot}}}} \frac{1}{(2\pi)^d}
\int_{\bm{k} \in \mathcal{B}_{\mathrm{red}}}
e^{i \langle \bm{k}, \bm{x} - \bm{\mathcal{R}}(m) \rangle}\,d\bm{k}$. -/
noncomputable def canonicalVacuumWannier {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (N : Fin d → ℕ) (m : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((Real.sqrt (reducedCellVolume b N) / (2 * Real.pi) ^ d : ℝ) : ℂ) *
    ∫ k in reducedBrillouinZone b N,
      Complex.exp (Complex.I * (inner ℝ k (x - reducedLatticeSite b N m) : ℂ))

/-- Reciprocal lattice vector $\tilde{\bm{b}}_i$ satisfying
$\langle \tilde{\bm{a}}_i, \tilde{\bm{b}}_j \rangle = 2\pi \delta_{ij}$. -/
private noncomputable def reducedRecipVec {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  (2 * Real.pi) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
    (((reducedLatticeBasis b hN).dualBasis i).toContinuousLinearMap)

private lemma inner_reducedLatticeVec_reducedRecipVec {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (i j : Fin d) :
    inner ℝ (reducedLatticeVec b N i) (reducedRecipVec b hN j) =
      if i = j then 2 * Real.pi else 0 := by
  unfold reducedRecipVec
  rw [inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply,
    LinearMap.coe_toContinuousLinearMap', ← reducedLatticeBasis_apply b hN i,
    Basis.dualBasis_apply_self]
  split_ifs <;> ring

private lemma linearIndependent_reducedRecipVec {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i) :
    LinearIndependent ℝ (reducedRecipVec b hN) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : inner ℝ (reducedLatticeVec b N i) (∑ j : Fin d, c j • reducedRecipVec b hN j) = 0 := by
    rw [hc, inner_zero_right]
  rw [inner_sum] at h0
  simp only [inner_smul_right, inner_reducedLatticeVec_reducedRecipVec b hN i, mul_ite, mul_zero]
    at h0
  rw [Finset.sum_ite_eq] at h0
  simp only [Finset.mem_univ, ↓reduceIte] at h0
  exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero)

private noncomputable def reducedRecipBasis {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i) :
    Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  if hd : 0 < d then
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_reducedRecipVec b hN)
      (by rw [finrank_euclideanSpace])
  else
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    hd0 ▸ (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis

private lemma reducedRecipBasis_apply {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (i : Fin d) :
    reducedRecipBasis b hN i = reducedRecipVec b hN i := by
  unfold reducedRecipBasis
  have hd : 0 < d := Fin.pos i
  simp only [hd, ↓reduceDIte, coe_basisOfLinearIndependentOfCardEqFinrank]

private noncomputable def reducedLatticeEndo {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equivFun.trans
    (reducedLatticeBasis b hN).equivFun.symm

private lemma det_reducedLatticeEndo {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i) :
    |(reducedLatticeEndo b hN :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det| =
      reducedCellVolume b N := by
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hmat : LinearMap.toMatrix e e
      (reducedLatticeEndo b hN : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      e.toMatrix (reducedLatticeBasis b hN) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Basis.toMatrix_apply, reducedLatticeEndo, e]
  rw [← LinearMap.det_toMatrix e, hmat]
  have hcol : e.toMatrix (reducedLatticeBasis b hN) =
      (e.toMatrix b) * Matrix.diagonal (fun j : Fin d ↦ ((N j : ℝ)⁻¹)) := by
    ext i j
    simp [Basis.toMatrix_apply, reducedLatticeBasis_apply, reducedLatticeVec, Matrix.mul_diagonal,
      mul_comm]
  rw [hcol, Matrix.det_mul, Matrix.det_diagonal, abs_mul, Finset.abs_prod,
    ← supercellVolume, reducedCellVolume, totalBands]
  have hprod : ∏ i : Fin d, |(N i : ℝ)⁻¹| = ((∏ i : Fin d, N i : ℕ) : ℝ)⁻¹ := by
    rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (hN i)))
  rw [hprod, div_eq_mul_inv]

private noncomputable def reducedRecipEndo {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equivFun.trans
    (reducedRecipBasis b hN).equivFun.symm

private lemma det_reducedRecipEndo {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i) :
    |(reducedRecipEndo b hN :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det| =
      (2 * Real.pi) ^ d / reducedCellVolume b N := by
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let L := (reducedLatticeEndo b hN : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  let R := (reducedRecipEndo b hN : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  let ML : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix e e L
  let MR : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix e e R
  have hgram : ∀ i j : Fin d,
      inner ℝ (L (e i)) (R (e j)) = if i = j then 2 * Real.pi else 0 := by
    intro i j
    have hLi : L (e i) = reducedLatticeVec b N i := by
      simp [L, reducedLatticeEndo, e]
    have hRj : R (e j) = reducedRecipVec b hN j := by
      simp [R, reducedRecipEndo, e, reducedRecipBasis_apply]
    rw [hLi, hRj]
    exact inner_reducedLatticeVec_reducedRecipVec b hN i j
  have hmul : MLᵀ * MR = Matrix.diagonal (fun _ : Fin d ↦ 2 * Real.pi) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hinner : ∑ k : Fin d, ML k i * MR k j = inner ℝ (L (e i)) (R (e j)) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [ML, MR, e, LinearMap.toMatrix_apply, RCLike.inner_apply, mul_comm]
    rw [hinner, hgram i j]
  have hdet_prod : |MR.det| * |ML.det| = (2 * Real.pi) ^ d := by
    rw [mul_comm, ← abs_mul, ← Matrix.det_transpose, ← Matrix.det_mul, hmul, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_of_pos (by positivity)]
  have hdetL : |ML.det| = reducedCellVolume b N := by
    rw [LinearMap.det_toMatrix]
    exact det_reducedLatticeEndo b hN
  have hdetR : |MR.det| = |R.det| := by
    rw [LinearMap.det_toMatrix]
  rw [← hdetR]
  have hvol_ne : reducedCellVolume b N ≠ 0 := (reducedCellVolume_pos b hN).ne'
  rw [hdetL] at hdet_prod
  exact eq_div_of_mul_eq hvol_ne hdet_prod

private lemma reducedRecipEndo_apply {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (reducedRecipEndo b hN).toContinuousLinearEquiv ξ =
      ∑ j : Fin d, ξ.ofLp j • reducedRecipVec b hN j := by
  change (reducedRecipBasis b hN).equivFun.symm
    ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equivFun ξ) = _
  rw [Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [reducedRecipBasis_apply]

private lemma reducedRecipEndo_image_unitCube {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i) :
    (reducedRecipEndo b hN).toContinuousLinearEquiv ''
      {ξ : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, ξ.ofLp i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} =
      reducedBrillouinZone b N := by
  ext k
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc, reducedBrillouinZone]
  have hsym : ∀ i j : Fin d, inner ℝ (reducedRecipVec b hN j) (reducedLatticeVec b N i) =
      if i = j then 2 * Real.pi else 0 := fun i j ↦ by
    rw [real_inner_comm]; exact inner_reducedLatticeVec_reducedRecipVec b hN i j
  constructor
  · rintro ⟨ξ, hξ, rfl⟩ i
    have hinner_k : inner ℝ ((reducedRecipEndo b hN).toContinuousLinearEquiv ξ)
        (reducedLatticeVec b N i) = 2 * Real.pi * ξ.ofLp i := by
      rw [reducedRecipEndo_apply, sum_inner]
      simp only [inner_smul_left, RCLike.conj_to_real, hsym, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hinner_k, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hξi := abs_le.mpr (hξ i)
    nlinarith [Real.pi_pos]
  · intro hk
    let ξ : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i ↦ inner ℝ k (reducedLatticeVec b N i) / (2 * Real.pi))
    refine ⟨ξ, fun i ↦ ?_, ext_inner_right ℝ fun v ↦ ?_⟩
    · have hpi2 : 0 < 2 * Real.pi := by positivity
      have hki := abs_le.mp (hk i)
      exact ⟨(le_div_iff₀ hpi2).mpr (by linarith), (div_le_iff₀ hpi2).mpr (by linarith)⟩
    · conv_lhs => rw [← (reducedLatticeBasis b hN).sum_repr v]
      conv_rhs => rw [← (reducedLatticeBasis b hN).sum_repr v]
      rw [inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, inner_smul_right]
      congr 1
      rw [reducedLatticeBasis_apply, reducedRecipEndo_apply, sum_inner]
      simp only [inner_smul_left, RCLike.conj_to_real, hsym, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ξ]
      have hpi2 : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi2]

/-- Exact product-of-`sinc` evaluation of the canonical multidimensional vacuum Wannier
function in reduced Bravais lattice coordinates $x^{(i)}$:
$W_{b, N, m}(\bm{x}) = V_{\mathrm{red}}^{-1/2}
\prod_{i=1}^d \mathrm{sinc}(\pi(x^{(i)} - m_i))$. -/
theorem canonicalVacuumWannier_eq_prod_sincPi {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (m : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    canonicalVacuumWannier b N m x =
      ((1 / Real.sqrt (reducedCellVolume b N) : ℝ) : ℂ) *
        ∏ i : Fin d,
          (Real.sinc (Real.pi * ((reducedLatticeBasis b hN).repr x i - m i)) : ℂ) := by
  unfold canonicalVacuumWannier
  let Rc : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (reducedRecipEndo b hN).toContinuousLinearEquiv
  let Q : Set (EuclideanSpace ℝ (Fin d)) :=
    {ξ | ∀ i : Fin d, ξ.ofLp i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}
  let eLp := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving eLp volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let Q_pi : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hpre : Q = eLp ⁻¹' Q_pi := by
    ext ξ; simp only [Q, Q_pi, eLp, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left]; rfl
  have hQ_meas : MeasurableSet Q := by
    rw [hpre]; exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage eLp.measurable
  have himage : Rc '' Q = reducedBrillouinZone b N := reducedRecipEndo_image_unitCube b hN
  have hjac : ∀ ξ ∈ Q, HasFDerivWithinAt Rc (Rc.toContinuousLinearMap) Q ξ :=
    fun ξ _ ↦ Rc.hasFDerivWithinAt
  have hchange := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hQ_meas hjac (Rc.injective.injOn : Set.InjOn Rc Q)
    (fun k : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (inner ℝ k (x - reducedLatticeSite b N m) : ℂ)))
  rw [← himage, hchange]
  have hdet : |(Rc.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det| =
      (2 * Real.pi) ^ d / reducedCellVolume b N := det_reducedRecipEndo b hN
  have hdet_fn :
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ |(Rc.toContinuousLinearMap :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det| •
        Complex.exp (Complex.I * (inner ℝ (Rc ξ) (x - reducedLatticeSite b N m) : ℂ))) =
      fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (((2 * Real.pi) ^ d / reducedCellVolume b N : ℝ) : ℂ) *
          ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I *
            (((reducedLatticeBasis b hN).repr x i - m i : ℝ) : ℂ) * (ξ.ofLp i : ℂ)) := by
    ext ξ
    rw [hdet, Complex.real_smul, ← Complex.exp_sum]
    congr 2
    have hx_expand : x - reducedLatticeSite b N m =
        ∑ i : Fin d, ((reducedLatticeBasis b hN).repr x i - m i) • reducedLatticeVec b N i := by
      conv_lhs => rw [← (reducedLatticeBasis b hN).sum_repr x]
      unfold reducedLatticeSite
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [reducedLatticeBasis_apply, sub_smul]
    rw [hx_expand, reducedRecipEndo_apply, sum_inner]
    have hterm : ∀ j : Fin d,
        inner ℝ (ξ.ofLp j • reducedRecipVec b hN j)
          (∑ i : Fin d, ((reducedLatticeBasis b hN).repr x i - m i) • reducedLatticeVec b N i) =
          2 * Real.pi * ((reducedLatticeBasis b hN).repr x j - m j) * ξ.ofLp j := fun j ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
      simp only [inner_smul_right]
      have hsym : ∀ i : Fin d, inner ℝ (reducedRecipVec b hN j) (reducedLatticeVec b N i) =
          if i = j then 2 * Real.pi else 0 := fun i ↦ by
        rw [real_inner_comm]; exact inner_reducedLatticeVec_reducedRecipVec b hN i j
      simp only [hsym, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp only [hterm]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hdet_fn, MeasureTheory.integral_const_mul, hpre]
  have hemb := hmp.setIntegral_preimage_emb eLp.measurableEmbedding
    (fun u : Fin d → ℝ ↦ ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I *
      (((reducedLatticeBasis b hN).repr x i - m i : ℝ) : ℂ) * (u i : ℂ))) Q_pi
  have hrewrite :
      (∫ ξ in eLp ⁻¹' Q_pi, ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I *
        (((reducedLatticeBasis b hN).repr x i - m i : ℝ) : ℂ) * (ξ.ofLp i : ℂ))) =
      ∫ y in Q_pi, ∏ i : Fin d, Complex.exp (2 * Real.pi * Complex.I *
        (((reducedLatticeBasis b hN).repr x i - m i : ℝ) : ℂ) * (y i : ℂ)) := hemb
  rw [hrewrite, show Q_pi = Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    from rfl, MeasureTheory.volume_pi, Measure.restrict_pi_pi,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun (i : Fin d) (t : ℝ) ↦
      Complex.exp (2 * Real.pi * Complex.I *
        (((reducedLatticeBasis b hN).repr x i - m i : ℝ) : ℂ) * (t : ℂ)))]
  have hprod_sinc :
      (∏ i : Fin d, ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Complex.exp (2 * Real.pi * Complex.I *
        (((reducedLatticeBasis b hN).repr x i - m i : ℝ) : ℂ) * (t : ℂ))) =
      ∏ i : Fin d, (Real.sinc (Real.pi * ((reducedLatticeBasis b hN).repr x i - m i)) : ℂ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2)]
    exact integral_exp_two_pi_mul_I ((reducedLatticeBasis b hN).repr x i - m i)
  rw [hprod_sinc, ← mul_assoc]
  push_cast
  have hv_pos : 0 < reducedCellVolume b N := reducedCellVolume_pos b hN
  have hsq : (Real.sqrt (reducedCellVolume b N) : ℂ) * (Real.sqrt (reducedCellVolume b N) : ℂ) =
      (reducedCellVolume b N : ℂ) := by exact_mod_cast Real.mul_self_sqrt hv_pos.le
  have hrt : (Real.sqrt (reducedCellVolume b N) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv_pos).ne'
  have hv' : (reducedCellVolume b N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
  have hpi2 : (2 * (Real.pi : ℂ)) ^ d ≠ 0 :=
    pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  congr 1
  calc
    ((Real.sqrt (reducedCellVolume b N) : ℂ) / (2 * (Real.pi : ℂ)) ^ d) *
        ((2 * (Real.pi : ℂ)) ^ d / (reducedCellVolume b N : ℂ))
      = (Real.sqrt (reducedCellVolume b N) : ℂ) / (reducedCellVolume b N : ℂ) := by
        field_simp [hpi2, hv']
    _ = 1 / (Real.sqrt (reducedCellVolume b N) : ℂ) := by rw [← hsq]; field_simp [hrt]

private lemma reducedLatticeBasis_repr_Lc {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (reducedLatticeBasis b hN).repr ((reducedLatticeEndo b hN).toContinuousLinearEquiv y) i =
      y.ofLp i := by
  change (reducedLatticeBasis b hN).repr ((reducedLatticeBasis b hN).equivFun.symm y.ofLp) i =
    y.ofLp i
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

private lemma reducedCellVolume_mul_wannier_Lc {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (m m' : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    (reducedCellVolume b N : ℂ) *
        (star (canonicalVacuumWannier b N m ((reducedLatticeEndo b hN).toContinuousLinearEquiv y)) *
          canonicalVacuumWannier b N m' ((reducedLatticeEndo b hN).toContinuousLinearEquiv y)) =
      ((∏ i : Fin d, Real.sinc (Real.pi * (y.ofLp i - m i)) *
        Real.sinc (Real.pi * (y.ofLp i - m' i)) : ℝ) : ℂ) := by
  rw [canonicalVacuumWannier_eq_prod_sincPi b hN m _,
    canonicalVacuumWannier_eq_prod_sincPi b hN m' _]
  simp only [reducedLatticeBasis_repr_Lc, Complex.star_def, map_mul, Complex.conj_ofReal,
    map_prod]
  have hv_pos : 0 < reducedCellVolume b N := reducedCellVolume_pos b hN
  have hsq : (1 / Real.sqrt (reducedCellVolume b N)) * (1 / Real.sqrt (reducedCellVolume b N)) =
      (reducedCellVolume b N)⁻¹ := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt hv_pos.le, one_div]
  have hc_eq : (reducedCellVolume b N : ℂ) *
      (((1 / Real.sqrt (reducedCellVolume b N) : ℝ) : ℂ) *
        ((1 / Real.sqrt (reducedCellVolume b N) : ℝ) : ℂ)) = 1 := by
    exact_mod_cast (by rw [hsq, mul_inv_cancel₀ hv_pos.ne'] :
      reducedCellVolume b N * ((1 / Real.sqrt (reducedCellVolume b N)) *
        (1 / Real.sqrt (reducedCellVolume b N))) = 1)
  have hmul_prod :
      (∏ i : Fin d, (Real.sinc (Real.pi * (y.ofLp i - m i)) : ℂ)) *
        (∏ i : Fin d, (Real.sinc (Real.pi * (y.ofLp i - m' i)) : ℂ)) =
      ((∏ i : Fin d, Real.sinc (Real.pi * (y.ofLp i - m i)) *
        Real.sinc (Real.pi * (y.ofLp i - m' i)) : ℝ) : ℂ) := by
    rw [← Finset.prod_mul_distrib]; push_cast; rfl
  calc
    (reducedCellVolume b N : ℂ) *
        ((((1 / Real.sqrt (reducedCellVolume b N) : ℝ) : ℂ) *
            ∏ i : Fin d, (Real.sinc (Real.pi * (y.ofLp i - m i)) : ℂ)) *
          (((1 / Real.sqrt (reducedCellVolume b N) : ℝ) : ℂ) *
            ∏ i : Fin d, (Real.sinc (Real.pi * (y.ofLp i - m' i)) : ℂ)))
      = ((reducedCellVolume b N : ℂ) *
          (((1 / Real.sqrt (reducedCellVolume b N) : ℝ) : ℂ) *
            ((1 / Real.sqrt (reducedCellVolume b N) : ℝ) : ℂ))) *
          ((∏ i : Fin d, (Real.sinc (Real.pi * (y.ofLp i - m i)) : ℂ)) *
            (∏ i : Fin d, (Real.sinc (Real.pi * (y.ofLp i - m' i)) : ℂ))) := by ring
    _ = _ := by rw [hc_eq, one_mul, hmul_prod]

/-- Multidimensional $L^2(\mathbb{R}^d)$ orthonormality of the canonical vacuum Wannier
functions across all reduced Bravais lattice sites $m, m' \in \mathbb{Z}^d$:
$\int_{\bm{x} \in \mathbb{R}^d} \overline{W_{b, N, m}(\bm{x})} W_{b, N, m'}(\bm{x})\,d\bm{x}
= \delta_{m, m'}$. -/
theorem canonicalVacuumWannier_orthonormal {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (m m' : Fin d → ℤ) :
    ∫ x : EuclideanSpace ℝ (Fin d),
      star (canonicalVacuumWannier b N m x) * canonicalVacuumWannier b N m' x =
      if m = m' then 1 else 0 := by
  let Lc : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (reducedLatticeEndo b hN).toContinuousLinearEquiv
  have hjac : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      HasFDerivWithinAt Lc Lc.toContinuousLinearMap Set.univ y := fun y _ ↦ Lc.hasFDerivWithinAt
  have hchange := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ hjac (Lc.injective.injOn : Set.InjOn Lc Set.univ)
    (fun x : EuclideanSpace ℝ (Fin d) ↦
      star (canonicalVacuumWannier b N m x) * canonicalVacuumWannier b N m' x)
  rw [Set.image_univ, Lc.surjective.range_eq] at hchange
  rw [← setIntegral_univ, hchange]
  have hdet : |(Lc.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det| =
      reducedCellVolume b N := det_reducedLatticeEndo b hN
  have hintegrand :
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        |(Lc.toContinuousLinearMap :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det| •
        (star (canonicalVacuumWannier b N m (Lc y)) * canonicalVacuumWannier b N m' (Lc y))) =
      fun y : EuclideanSpace ℝ (Fin d) ↦
        ((∏ i : Fin d, Real.sinc (Real.pi * (y.ofLp i - m i)) *
          Real.sinc (Real.pi * (y.ofLp i - m' i)) : ℝ) : ℂ) := by
    ext y; rw [hdet, Complex.real_smul]; exact reducedCellVolume_mul_wannier_Lc b hN m m' y
  have hofR :
      (∫ x : EuclideanSpace ℝ (Fin d),
        ((∏ i : Fin d, Real.sinc (Real.pi * (x.ofLp i - m i)) *
          Real.sinc (Real.pi * (x.ofLp i - m' i)) : ℝ) : ℂ)) =
      ((∫ x : EuclideanSpace ℝ (Fin d),
        ∏ i : Fin d, Real.sinc (Real.pi * (x.ofLp i - m i)) *
          Real.sinc (Real.pi * (x.ofLp i - m' i)) : ℝ) : ℂ) := _root_.integral_ofReal (𝕜 := ℂ)
  rw [hintegrand, setIntegral_univ, hofR]
  let eLp := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving eLp volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  change ((∫ x : EuclideanSpace ℝ (Fin d),
      ∏ i : Fin d, Real.sinc (Real.pi * (eLp x i - m i)) *
        Real.sinc (Real.pi * (eLp x i - m' i)) : ℝ) : ℂ) = _
  rw [hmp.integral_comp' (fun u : Fin d → ℝ ↦
      ∏ i : Fin d, Real.sinc (Real.pi * (u i - m i)) * Real.sinc (Real.pi * (u i - m' i))),
    MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (i : Fin d) (t : ℝ) ↦
      Real.sinc (Real.pi * (t - m i)) * Real.sinc (Real.pi * (t - m' i)))]
  simp only [sincPi_translate_orthonormal]
  norm_cast
  by_cases hmm : m = m'
  · subst hmm; simp
  · simp only [hmm, ↓reduceIte]
    congr 1
    rw [Finset.prod_eq_zero_iff]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hmm
    exact ⟨i, Finset.mem_univ i, by simp [hi]⟩

private lemma integrable_sincPi_sq :
    Integrable (fun t : ℝ ↦ Real.sinc (Real.pi * t) ^ 2) volume := by
  refine Integrable.mono (integrable_inv_one_add_sq.const_mul 2)
    ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  by_cases ht : |t| ≤ 1
  · have hs := abs_le.mp (Real.abs_sinc_le_one (Real.pi * t))
    have ht' := abs_le.mp ht
    calc
      Real.sinc (Real.pi * t) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
      _ ≤ 2 * (1 + t ^ 2)⁻¹ := (le_mul_inv_iff₀ hpos).mpr (by nlinarith [ht'.1, ht'.2])
  · have ht1 : 1 ≤ |t| := le_of_not_ge ht
    have ht0 : t ≠ 0 := fun h ↦ by subst h; norm_num at ht1
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht0), div_pow, mul_pow]
    have hsin := abs_le.mp (Real.abs_sin_le_one (Real.pi * t))
    have hpi2 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    calc
      Real.sin (Real.pi * t) ^ 2 / (Real.pi ^ 2 * t ^ 2)
        ≤ 1 / (Real.pi ^ 2 * t ^ 2) := div_le_div_of_nonneg_right (by nlinarith [hsin.1, hsin.2])
          (by positivity)
      _ ≤ 1 / t ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ ≤ 2 * (1 + t ^ 2)⁻¹ := by
          rw [← one_div (1 + t ^ 2), mul_one_div, div_le_div_iff₀ (by positivity) hpos]
          nlinarith

private lemma tendsto_sincPi_overlap_interval (m m' : ℤ) :
    Filter.Tendsto (fun L : ℝ ↦
        ∫ t in -L..L, Real.sinc (Real.pi * (t - m)) * Real.sinc (Real.pi * (t - m')))
      Filter.atTop (nhds (if m = m' then 1 else 0)) := by
  have hshift : ∀ k : ℤ, Integrable (fun t : ℝ ↦ Real.sinc (Real.pi * (t - k)) ^ 2) volume :=
    fun k ↦ by
      have hmp := (MeasureTheory.measurePreserving_sub_right volume (k : ℝ)).integrable_comp
        (g := fun u : ℝ ↦ Real.sinc (Real.pi * u) ^ 2)
        ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow
          2).aestronglyMeasurable
      simpa [Function.comp_def] using hmp.mpr integrable_sincPi_sq
  have hint : Integrable
      (fun t : ℝ ↦ Real.sinc (Real.pi * (t - m)) * Real.sinc (Real.pi * (t - m'))) volume := by
    refine Integrable.mono ((hshift m).add (hshift m')) ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
    · exact ((Real.continuous_sinc.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.mul (Real.continuous_sinc.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).aestronglyMeasurable
    · dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)), abs_mul]
      nlinarith [sq_nonneg (|Real.sinc (Real.pi * (t - m))| - |Real.sinc (Real.pi * (t - m'))|),
        sq_abs (Real.sinc (Real.pi * (t - m))), sq_abs (Real.sinc (Real.pi * (t - m')))]
  rw [← sincPi_translate_orthonormal m m']
  exact MeasureTheory.intervalIntegral_tendsto_integral hint
    Filter.tendsto_neg_atTop_atBot Filter.tendsto_id

private lemma tendsto_sincPi_pos_integral (m m' : ℤ) :
    Filter.Tendsto (fun L : ℝ ↦
        ∫ t in -L..L, t * Real.sinc (Real.pi * (t - m)) * Real.sinc (Real.pi * (t - m')))
      Filter.atTop (nhds (if m = m' then (m' : ℝ) else 0)) := by
  let g : ℝ → ℝ := fun u ↦ Real.sin (Real.pi * u) * Real.sinc (Real.pi * u)
  have hg_cont : Continuous g :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_sinc.comp (continuous_const.mul continuous_id))
  have hg_odd : ∀ u : ℝ, g (-u) = -g u := fun u ↦ by
    dsimp [g]; rw [mul_neg, Real.sin_neg, Real.sinc_neg, neg_mul]
  have hg_symm : ∀ A : ℝ, ∫ u in -A..A, g u = 0 := fun A ↦ by
    have h1 : ∫ u in -A..A, g (-u) = ∫ u in -A..A, g u := by
      rw [intervalIntegral.integral_comp_neg g (a := -A) (b := A), neg_neg]
    have h2 : ∫ u in -A..A, g (-u) = -(∫ u in -A..A, g u) := by
      simp_rw [hg_odd]; exact intervalIntegral.integral_neg
    linarith
  have htend_g : Filter.Tendsto (fun L : ℝ ↦ ∫ t in -L..L, g (t - m)) Filter.atTop (nhds 0) := by
    let M : ℝ := |(m : ℝ)|
    have hM0 : 0 ≤ M := abs_nonneg _
    have htend_bd : Filter.Tendsto (fun L : ℝ ↦ (2 * M) * (Real.pi * (L + (-M)))⁻¹)
        Filter.atTop (nhds 0) := by
      have h := (((Filter.tendsto_atTop_add_const_right Filter.atTop (-M)
        Filter.tendsto_id).const_mul_atTop Real.pi_pos).inv_tendsto_atTop).const_mul (2 * M)
      rw [mul_zero] at h
      exact h
    refine squeeze_zero_norm' ((Filter.eventually_ge_atTop (M + 1)).mono fun L hL ↦ ?_) htend_bd
    have hLM : 0 < L - M := by linarith
    have hs1 : ∫ u in (-L - m)..(L - M), g u =
        (∫ u in (-L - m)..(-(L - M)), g u) + ∫ u in (-(L - M))..(L - M), g u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have hs2 : ∫ u in (-L - m)..(L - m), g u =
        (∫ u in (-L - m)..(L - M), g u) + ∫ u in (L - M)..(L - m), g u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have hsplit : ∫ t in -L..L, g (t - m) =
        (∫ u in (-L - m)..(-(L - M)), g u) + ∫ u in (L - M)..(L - m), g u := by
      rw [intervalIntegral.integral_comp_sub_right g (m : ℝ), hs2, hs1, hg_symm (L - M), add_zero]
    have hg_bd : ∀ u : ℝ, L - M ≤ |u| → ‖g u‖ ≤ (Real.pi * (L - M))⁻¹ := fun u hu ↦ by
      have hu0 : u ≠ 0 := fun h ↦ by subst h; simp at hu; linarith
      rw [Real.norm_eq_abs]; dsimp [g]
      rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hu0),
        abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos]
      have hsin1 := Real.abs_sin_le_one (Real.pi * u)
      have hsin2 : |Real.sin (Real.pi * u)| * |Real.sin (Real.pi * u)| ≤ 1 := by
        nlinarith [abs_nonneg (Real.sin (Real.pi * u))]
      calc
        |Real.sin (Real.pi * u)| * (|Real.sin (Real.pi * u)| / (Real.pi * |u|))
          = (|Real.sin (Real.pi * u)| * |Real.sin (Real.pi * u)|) / (Real.pi * |u|) := by ring
        _ ≤ 1 / (Real.pi * |u|) := div_le_div_of_nonneg_right hsin2 (by positivity)
        _ ≤ (Real.pi * (L - M))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hu Real.pi_pos.le)
    have hm1 : -(m : ℝ) ≤ M := neg_le_abs _
    have hm2 : (m : ℝ) ≤ M := le_abs_self _
    have hbL : ‖∫ u in (-L - m)..(-(L - M)), g u‖ ≤ (Real.pi * (L - M))⁻¹ * (M + m) := by
      have hlen : |-(L - M) - (-L - (m : ℝ))| = M + m := by
        rw [abs_of_nonneg (by linarith)]; ring
      rw [← hlen]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at hu
      exact hg_bd u (by linarith [hu.2, neg_le_abs u])
    have hbR : ‖∫ u in (L - M)..(L - m), g u‖ ≤ (Real.pi * (L - M))⁻¹ * (M - m) := by
      have hlen : |(L - (m : ℝ)) - (L - M)| = M - m := by
        rw [abs_of_nonneg (by linarith)]; ring
      rw [← hlen]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at hu
      exact hg_bd u (by linarith [hu.1, le_abs_self u])
    rw [hsplit]
    calc
      ‖(∫ u in (-L - m)..(-(L - M)), g u) + ∫ u in (L - M)..(L - m), g u‖
        ≤ ‖∫ u in (-L - m)..(-(L - M)), g u‖ + ‖∫ u in (L - M)..(L - m), g u‖ :=
          norm_add_le _ _
      _ ≤ (Real.pi * (L - M))⁻¹ * (M + m) + (Real.pi * (L - M))⁻¹ * (M - m) := add_le_add hbL hbR
      _ = (2 * M) * (Real.pi * (L + (-M)))⁻¹ := by ring
  have hid : ∀ t : ℝ, t * Real.sinc (Real.pi * (t - m)) * Real.sinc (Real.pi * (t - m')) =
      ((-1 : ℝ) ^ (m - m') / Real.pi) * g (t - m) +
        (m' : ℝ) * (Real.sinc (Real.pi * (t - m)) * Real.sinc (Real.pi * (t - m'))) := fun t ↦ by
    have htm : (t - m') * Real.sinc (Real.pi * (t - m')) =
        Real.sin (Real.pi * (t - m')) / Real.pi := by
      by_cases h : t - (m' : ℝ) = 0
      · simp [h]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h)]; field_simp [Real.pi_ne_zero, h]
    have hsin_shift : Real.sin (Real.pi * (t - m')) =
        (-1 : ℝ) ^ (m - m') * Real.sin (Real.pi * (t - m)) := by
      rw [show Real.pi * (t - m') = Real.pi * (t - m) + ((m - m' : ℤ) : ℝ) * Real.pi by
        push_cast; ring, Real.sin_add_int_mul_pi]
    calc
      t * Real.sinc (Real.pi * (t - m)) * Real.sinc (Real.pi * (t - m'))
        = ((t - m') * Real.sinc (Real.pi * (t - m'))) * Real.sinc (Real.pi * (t - m)) +
            (m' : ℝ) * (Real.sinc (Real.pi * (t - m)) * Real.sinc (Real.pi * (t - m'))) := by ring
      _ = _ := by rw [htm, hsin_shift]; dsimp [g]; ring
  have hsinc_cont : ∀ k : ℤ, Continuous (fun t : ℝ ↦ Real.sinc (Real.pi * (t - k))) := fun k ↦
    Real.continuous_sinc.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hint_eq : ∀ L : ℝ,
      ∫ t in -L..L, t * Real.sinc (Real.pi * (t - m)) * Real.sinc (Real.pi * (t - m')) =
        ((-1 : ℝ) ^ (m - m') / Real.pi) * (∫ t in -L..L, g (t - m)) +
          (m' : ℝ) * (∫ t in -L..L, Real.sinc (Real.pi * (t - m)) *
            Real.sinc (Real.pi * (t - m'))) := fun L ↦ by
    simp_rw [hid]
    have hI1 : IntervalIntegrable (fun t : ℝ ↦ ((-1 : ℝ) ^ (m - m') / Real.pi) * g (t - m))
        volume (-L) L :=
      (continuous_const.mul (hg_cont.comp (continuous_id.sub continuous_const))).intervalIntegrable
        (-L) L
    have hI2 : IntervalIntegrable (fun t : ℝ ↦
        (m' : ℝ) * (Real.sinc (Real.pi * (t - m)) * Real.sinc (Real.pi * (t - m'))))
        volume (-L) L :=
      (continuous_const.mul ((hsinc_cont m).mul (hsinc_cont m'))).intervalIntegrable (-L) L
    rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  simp_rw [hint_eq]
  have hlim := (htend_g.const_mul ((-1 : ℝ) ^ (m - m') / Real.pi)).add
    ((tendsto_sincPi_overlap_interval m m').const_mul (m' : ℝ))
  have hval : ((-1 : ℝ) ^ (m - m') / Real.pi) * 0 +
      (m' : ℝ) * (if m = m' then (1 : ℝ) else 0) = if m = m' then (m' : ℝ) else 0 := by
    split_ifs <;> simp
  rwa [hval] at hlim

/-- Projected position operator matrix element
$\langle W_{b, N, m} | \hat{\bm{r}} | W_{b, N, m'} \rangle =
\lim_{L \to \infty} \int_{|x^{(i)}| \le L} \overline{W_{b, N, m}(\bm{x})}\,
W_{b, N, m'}(\bm{x})\,\bm{x}\,d\bm{x}$,
defined as the real-space principal-value box limit over symmetric reduced-coordinate boxes
$|x^{(i)}| \le L$. -/
noncomputable def projectedPositionMatrixElement {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (N : Fin d → ℕ)
    (m m' : Fin d → ℤ) : EuclideanSpace ℂ (Fin d) :=
  Filter.limUnder Filter.atTop fun L : ℝ ↦
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |b.repr x i * (N i : ℝ)| ≤ L},
      (star (canonicalVacuumWannier b N m x) * canonicalVacuumWannier b N m' x) •
        (WithLp.toLp 2 (fun j : Fin d ↦ (x j : ℂ)) : EuclideanSpace ℂ (Fin d))

/-- Real-space principal-value convergence of the projected position matrix element:
$\int_{|x^{(i)}| \le L} \overline{W_{b, N, m}(\bm{x})}\,W_{b, N, m'}(\bm{x})\,\bm{x}\,d\bm{x}
\to \bm{\mathcal{R}}(m')\,\delta_{m, m'}$ as $L \to \infty$. -/
theorem projectedPositionMatrixElement_tendsto {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (m m' : Fin d → ℤ) :
    Filter.Tendsto
      (fun L : ℝ ↦
        ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |b.repr x i * (N i : ℝ)| ≤ L},
          (star (canonicalVacuumWannier b N m x) * canonicalVacuumWannier b N m' x) •
            (WithLp.toLp 2 (fun j : Fin d ↦ (x j : ℂ)) : EuclideanSpace ℂ (Fin d)))
      Filter.atTop
      (nhds (if m = m' then
        (WithLp.toLp 2 fun j : Fin d ↦
          (reducedLatticeSite b N m' j : ℂ) : EuclideanSpace ℂ (Fin d))
        else 0)) := by
  let Lc : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (reducedLatticeEndo b hN).toContinuousLinearEquiv
  let eLp := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving eLp volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let xC : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d) :=
    fun x ↦ WithLp.toLp 2 (fun j : Fin d ↦ (x j : ℂ))
  let aVecC : Fin d → EuclideanSpace ℂ (Fin d) :=
    fun j ↦ WithLp.toLp 2 (fun k : Fin d ↦ (reducedLatticeVec b N j k : ℂ))
  have hrepr : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
      (reducedLatticeBasis b hN).repr x i = b.repr x i * (N i : ℝ) := fun x i ↦ by
    have hx : x = ∑ j : Fin d, (b.repr x j * (N j : ℝ)) • reducedLatticeBasis b hN j := by
      conv_lhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [reducedLatticeBasis_apply, reducedLatticeVec, smul_smul, mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hN j).ne'), mul_one]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [Finset.sum_apply', map_smul, Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hLc_apply : ∀ y : EuclideanSpace ℝ (Fin d),
      Lc y = ∑ j : Fin d, y.ofLp j • reducedLatticeVec b N j := fun y ↦ by
    change (reducedLatticeBasis b hN).equivFun.symm
      ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.equivFun y) = _
    rw [Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [reducedLatticeBasis_apply]
  have hxC_Lc : ∀ y : EuclideanSpace ℝ (Fin d),
      xC (Lc y) = ∑ j : Fin d, (y.ofLp j : ℂ) • aVecC j := fun y ↦ by
    ext k
    have hk := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w k) (hLc_apply y)
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul] at hk
    change ((Lc y) k : ℂ) = (∑ j : Fin d, (y.ofLp j : ℂ) • aVecC j) k
    rw [hk]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, aVecC]
    push_cast; rfl
  have hdet : |(Lc.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det| =
      reducedCellVolume b N := det_reducedLatticeEndo b hN
  let F : Fin d → Fin d → ℝ → ℝ := fun j i t ↦
    (if i = j then t else 1) *
      (Real.sinc (Real.pi * (t - m i)) * Real.sinc (Real.pi * (t - m' i)))
  have hintegrand : ∀ y : EuclideanSpace ℝ (Fin d),
      |(Lc.toContinuousLinearMap :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det| •
        ((star (canonicalVacuumWannier b N m (Lc y)) *
          canonicalVacuumWannier b N m' (Lc y)) • xC (Lc y)) =
      ∑ j : Fin d, ((∏ i : Fin d, F j i (y.ofLp i) : ℝ) : ℂ) • aVecC j := fun y ↦ by
    rw [hdet, ← smul_assoc, Complex.real_smul,
      reducedCellVolume_mul_wannier_Lc b hN m m' y, hxC_Lc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]; congr 1
    have hF_prod :
        (∏ i : Fin d, Real.sinc (Real.pi * (y.ofLp i - m i)) *
          Real.sinc (Real.pi * (y.ofLp i - m' i))) * y.ofLp j =
        ∏ i : Fin d, F j i (y.ofLp i) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ F j i (y.ofLp i)) (Finset.mem_univ j)]
      have hother : ∏ i ∈ Finset.univ.erase j, F j i (y.ofLp i) =
          ∏ i ∈ Finset.univ.erase j, Real.sinc (Real.pi * (y.ofLp i - m i)) *
            Real.sinc (Real.pi * (y.ofLp i - m' i)) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [F, (Finset.mem_erase.mp hi).1]
      rw [hother]; simp [F]; ring
    exact_mod_cast hF_prod
  have hbox_eq : ∀ L : ℝ, 0 ≤ L →
      (∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |b.repr x i * (N i : ℝ)| ≤ L},
          (star (canonicalVacuumWannier b N m x) * canonicalVacuumWannier b N m' x) • xC x) =
        ∑ j : Fin d, ((∏ i : Fin d, ∫ t in -L..L, F j i t : ℝ) : ℂ) • aVecC j := fun L hL ↦ by
    let Q_L : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i : Fin d, y.ofLp i ∈ Set.Icc (-L) L}
    let Q_pi : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-L) L
    have hpre : Q_L = eLp ⁻¹' Q_pi := by
      ext y; simp only [Q_L, Q_pi, eLp, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
        Set.mem_univ, forall_true_left]; rfl
    have hQ_meas : MeasurableSet Q_L := by
      rw [hpre]; exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage eLp.measurable
    have hQ_compact : IsCompact Q_L := by
      have hpre2 : Q_L = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph ⁻¹'
          Q_pi := by
        ext y; simp only [Q_L, Q_pi, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
          Set.mem_univ, forall_true_left]; rfl
      rw [hpre2]
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph.isCompact_preimage.mpr
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have himage : Lc '' Q_L =
        {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |b.repr x i * (N i : ℝ)| ≤ L} := by
      ext x; simp only [Set.mem_image, Q_L, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨y, hy, rfl⟩ i; rw [← hrepr, reducedLatticeBasis_repr_Lc]; exact abs_le.mpr (hy i)
      · intro hx; refine ⟨Lc.symm x, fun i ↦ abs_le.mp ?_, Lc.apply_symm_apply x⟩
        rw [← reducedLatticeBasis_repr_Lc b hN (Lc.symm x) i, Lc.apply_symm_apply, hrepr]
        exact hx i
    have hchange := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      hQ_meas (fun _ _ ↦ Lc.hasFDerivWithinAt) (Lc.injective.injOn : Set.InjOn Lc Q_L)
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        (star (canonicalVacuumWannier b N m x) * canonicalVacuumWannier b N m' x) • xC x)
    rw [← himage, hchange]; simp_rw [hintegrand]
    have hcont_F : ∀ j i : Fin d,
        Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ F j i (y.ofLp i)) := fun j i ↦ by
      have hco : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) :=
        PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
      have hs1 : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
          Real.sinc (Real.pi * (y.ofLp i - m i))) :=
        Real.continuous_sinc.comp (continuous_const.mul (hco.sub continuous_const))
      have hs2 : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
          Real.sinc (Real.pi * (y.ofLp i - m' i))) :=
        Real.continuous_sinc.comp (continuous_const.mul (hco.sub continuous_const))
      exact (continuous_if_const (i = j) (fun _ ↦ hco) (fun _ ↦ continuous_const)).mul
        (hs1.mul hs2)
    have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦
          ((∏ i : Fin d, F j i (y.ofLp i) : ℝ) : ℂ) • aVecC j) Q_L volume := fun j _ ↦
      (Continuous.continuousOn ((Complex.continuous_ofReal.comp
        (continuous_finsetProd Finset.univ fun i _ ↦ hcont_F j i)).smul continuous_const)
        ).integrableOn_compact hQ_compact
    rw [MeasureTheory.integral_finsetSum Finset.univ hint_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [_root_.integral_smul_const]
    congr 1
    rw [show (∫ y in Q_L, ((∏ i : Fin d, F j i (y.ofLp i) : ℝ) : ℂ)) =
        ((∫ y in Q_L, ∏ i : Fin d, F j i (y.ofLp i) : ℝ) : ℂ) from
      _root_.integral_ofReal (𝕜 := ℂ)]
    congr 1
    rw [hpre]
    have hrewrite : (∫ y in eLp ⁻¹' Q_pi, ∏ i : Fin d, F j i (y.ofLp i)) =
        ∫ u in Q_pi, ∏ i : Fin d, F j i (u i) :=
      hmp.setIntegral_preimage_emb eLp.measurableEmbedding
        (fun u : Fin d → ℝ ↦ ∏ i : Fin d, F j i (u i)) Q_pi
    rw [hrewrite]
    change ∫ u in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-L) L),
      ∏ i : Fin d, F j i (u i) = ∏ i : Fin d, ∫ t in -L..L, F j i t
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun i t ↦ F j i t)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  have htend_sum : Filter.Tendsto
      (fun L : ℝ ↦ ∑ j : Fin d, ((∏ i : Fin d, ∫ t in -L..L, F j i t : ℝ) : ℂ) • aVecC j)
      Filter.atTop
      (nhds (if m = m' then
        (WithLp.toLp 2 fun j : Fin d ↦
          (reducedLatticeSite b N m' j : ℂ) : EuclideanSpace ℂ (Fin d))
        else 0)) := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        Filter.Tendsto (fun L : ℝ ↦ ((∏ i : Fin d, ∫ t in -L..L, F j i t : ℝ) : ℂ) • aVecC j)
          Filter.atTop
          (nhds (((if m = m' then (m' j : ℝ) else 0 : ℝ) : ℂ) • aVecC j)) := fun j _ ↦ by
      have hfac : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          Filter.Tendsto (fun L : ℝ ↦ ∫ t in -L..L, F j i t) Filter.atTop
            (nhds (if i = j then (if m i = m' i then (m' i : ℝ) else 0)
              else (if m i = m' i then 1 else 0))) := fun i _ ↦ by
        by_cases hij : i = j
        · subst hij; simpa [F, mul_assoc] using tendsto_sincPi_pos_integral (m i) (m' i)
        · simpa [F, hij] using tendsto_sincPi_overlap_interval (m i) (m' i)
      have hprod := tendsto_finsetProd Finset.univ hfac
      have hprod_val :
          (∏ i : Fin d, if i = j then (if m i = m' i then (m' i : ℝ) else 0)
            else (if m i = m' i then (1 : ℝ) else 0)) =
          if m = m' then (m' j : ℝ) else 0 := by
        by_cases hmm : m = m'
        · subst hmm; simp [Finset.prod_ite_eq']
        · simp only [hmm, ↓reduceIte]
          rw [Finset.prod_eq_zero_iff]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hmm
          exact ⟨i, Finset.mem_univ i, by
            by_cases hij : i = j
            · subst hij; simp [hi]
            · simp [hij, hi]⟩
      rw [hprod_val] at hprod
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hprod).smul_const (aVecC j)
    have hsum := tendsto_finsetSum Finset.univ hterm
    have hsum_val :
        (∑ j : Fin d, ((if m = m' then (m' j : ℝ) else 0 : ℝ) : ℂ) • aVecC j) =
        if m = m' then
          (WithLp.toLp 2 fun k : Fin d ↦
            (reducedLatticeSite b N m' k : ℂ) : EuclideanSpace ℂ (Fin d))
        else 0 := by
      by_cases hmm : m = m'
      · subst hmm; simp only [↓reduceIte]; ext k
        simp [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, aVecC, reducedLatticeSite]
      · simp [hmm]
    rwa [hsum_val] at hsum
  exact htend_sum.congr'
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun L hL ↦ (hbox_eq L hL).symm)

/-- Diagonalization of the projected position operator by the canonical vacuum Wannier
basis: $\langle W_{b, N, m} | \hat{\bm{r}} | W_{b, N, m'} \rangle =
\bm{\mathcal{R}}(m')\,\delta_{m, m'}$. -/
theorem projectedPositionMatrixElement_eq {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (m m' : Fin d → ℤ) :
    projectedPositionMatrixElement b N m m' =
      if m = m' then
        (WithLp.toLp 2 fun j : Fin d ↦
          (reducedLatticeSite b N m' j : ℂ) : EuclideanSpace ℂ (Fin d))
      else 0 := by
  unfold projectedPositionMatrixElement
  exact (projectedPositionMatrixElement_tendsto b hN m m').limUnder_eq

/-- Exact vanishing of every off-diagonal term in the gauge-dependent Marzari--Vanderbilt
spread functional $\tilde{\Omega} = \sum_{\bm{\mathcal{R}}' \neq \bm{\mathcal{R}}}
\|\langle W_{\bm{\mathcal{R}}} | \hat{\bm{r}} | W_{\bm{\mathcal{R}}'} \rangle\|^2 = 0$
for canonical multidimensional vacuum Wannier functions. -/
theorem canonicalOffDiagonalSpread_eq_zero {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    {m m' : Fin d → ℤ} (hne : m ≠ m') :
    ‖projectedPositionMatrixElement b N m m'‖ ^ 2 = 0 := by
  rw [projectedPositionMatrixElement_eq b hN m m']
  simp [hne]

/-- Reduction of the multidimensional canonical vacuum Wannier construction (`eq:WR`,
`submission.tex:184-186`) in dimension $d = 1$ with $N_1 = 1$ and $m_1 = 0$ to the 1D canonical
sinc Wannier function `canonicalSincWannier1D`. -/
theorem canonicalVacuumWannier_dim_one_eq_canonicalSincWannier1D
    (b : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1))) (x : EuclideanSpace ℝ (Fin 1)) :
    canonicalVacuumWannier b (fun _ ↦ 1) (fun _ ↦ 0) x =
      (canonicalSincWannier1D (supercellVolume b) (x 0) : ℂ) := by
  have hN : ∀ i : Fin 1, 0 < (1 : ℕ) := fun _ ↦ Nat.zero_lt_one
  rw [canonicalVacuumWannier_eq_prod_sincPi b hN (fun _ ↦ 0) x, canonicalSincWannier1D_def]
  have hvol : reducedCellVolume b (fun _ ↦ 1) = supercellVolume b := by
    unfold reducedCellVolume totalBands; simp
  have hb0_ne : (b 0) 0 ≠ 0 := fun h0 ↦ b.ne_zero 0 (by ext i; fin_cases i; exact h0)
  have hsuper : supercellVolume b = |(b 0) 0| := by
    unfold supercellVolume; rw [Matrix.det_unique]; congr 1
  have hx0 : x 0 = ((reducedLatticeBasis b hN).repr x 0) * (b 0) 0 := by
    have hsum := (reducedLatticeBasis b hN).sum_repr x
    rw [Fintype.sum_unique] at hsum
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hsum
    simpa [reducedLatticeBasis_apply, reducedLatticeVec] using h0.symm
  have hsinc_eq : Real.sinc (Real.pi * ((reducedLatticeBasis b hN).repr x 0 - (0 : ℤ))) =
      Real.sinc (Real.pi * (x 0 / supercellVolume b)) := by
    simp only [Int.cast_zero, sub_zero]
    rcases lt_or_gt_of_ne hb0_ne with hneg | hpos
    · have hsv : supercellVolume b = -((b 0) 0) := by rw [hsuper, abs_of_neg hneg]
      have hcoord : (reducedLatticeBasis b hN).repr x 0 = -(x 0 / supercellVolume b) := by
        rw [hsv, hx0]
        field_simp [hb0_ne]
      rw [hcoord, mul_neg, Real.sinc_neg]
    · have hsv : supercellVolume b = (b 0) 0 := by rw [hsuper, abs_of_pos hpos]
      have hcoord : (reducedLatticeBasis b hN).repr x 0 = x 0 / supercellVolume b := by
        rw [hsv, hx0]
        field_simp [hb0_ne]
      rw [hcoord]
  rw [hvol, Fin.prod_univ_one, hsinc_eq]
  push_cast
  rfl

/-- Surface integral $\int_{\partial \mathcal{B}_{\mathrm{red}}} d^{d-1}k\,\hat{\bm{n}}(\bm{k})\,
e^{i \langle \bm{k}, \bm{v} \rangle}$ over the $2d$ boundary faces of the reduced Brillouin zone
($\langle \bm{k}, \tilde{\bm{a}}_i \rangle = \pm\pi$), appearing in the commutator identity
$\langle \bm{\mathcal{R}}' | [\hat{\bm{r}}, \hat{P}_{\mathcal{B}_{\mathrm{red}}}] |
\bm{\mathcal{R}} \rangle = \frac{-i}{(2\pi)^d} \int_{\partial\mathcal{B}_{\mathrm{red}}}
d^{d-1}k\,\hat{\bm{n}}(\bm{k})\,e^{i\langle\bm{k}, \bm{\mathcal{R}}' - \bm{\mathcal{R}}\rangle}$
(`submission.tex:186-187`). -/
noncomputable def reducedBrillouinZoneBoundaryIntegral {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  ∑ i : Fin d,
    let faceArea := (2 * Real.pi) ^ (d - 1) / reducedCellVolume b N * ‖reducedLatticeVec b N i‖
    let nUnit := (‖reducedLatticeVec b N i‖⁻¹) • reducedLatticeVec b N i
    let nVec : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun j : Fin d ↦ (nUnit j : ℂ))
    let Q : Set (EuclideanSpace ℝ (Fin d)) :=
      {ξ | ∀ j : Fin d, ξ.ofLp j ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}
    let evalFace (s : ℝ) : EuclideanSpace ℂ (Fin d) :=
      ∫ ξ in Q,
        let kFace : EuclideanSpace ℝ (Fin d) :=
          reducedRecipEndo b hN (WithLp.toLp 2 (Function.update ξ.ofLp i (s / 2)))
        ((faceArea : ℝ) : ℂ) •
          ((Complex.exp (Complex.I * (inner ℝ kFace v : ℂ))) • ((s : ℂ) • nVec))
    evalFace 1 + evalFace (-1)

private lemma reducedLatticeVec_ne_zero {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (i : Fin d) : reducedLatticeVec b N i ≠ 0 := by
  rw [← reducedLatticeBasis_apply b hN i]
  exact (reducedLatticeBasis b hN).ne_zero i

private lemma inner_reducedLatticeVec_reducedRecipVec_comm {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (j i : Fin d) :
    inner ℝ (reducedRecipVec b hN j) (reducedLatticeVec b N i) =
      if i = j then 2 * Real.pi else 0 := by
  rw [real_inner_comm]
  exact inner_reducedLatticeVec_reducedRecipVec b hN i j

/-- Equivalence of the volume gradient integral
$\int_{\mathcal{B}_{\mathrm{red}}} \nabla_{\bm{k}}\bigl(e^{i\langle\bm{k}, \bm{v}\rangle}\bigr)\,
d^d\bm{k} =
\int_{\mathcal{B}_{\mathrm{red}}} i\,e^{i\langle\bm{k}, \bm{v}\rangle}\,\bm{v}\,d^d\bm{k}$
with the boundary normal integral `reducedBrillouinZoneBoundaryIntegral` over
$\partial\mathcal{B}_{\mathrm{red}}$ for arbitrary displacement $\bm{v} \in \mathbb{R}^d$. -/
theorem reducedBrillouinZoneBoundaryIntegral_eq_volume_gradient {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (v : EuclideanSpace ℝ (Fin d)) :
    (∫ k in reducedBrillouinZone b N,
        (Complex.I * Complex.exp (Complex.I * (inner ℝ k v : ℂ))) •
          (WithLp.toLp 2 (fun j : Fin d ↦ (v j : ℂ)) : EuclideanSpace ℂ (Fin d))) =
      reducedBrillouinZoneBoundaryIntegral b hN v := by
  let Rc : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (reducedRecipEndo b hN).toContinuousLinearEquiv
  let Q : Set (EuclideanSpace ℝ (Fin d)) :=
    {ξ | ∀ j : Fin d, ξ.ofLp j ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}
  have himage : Rc '' Q = reducedBrillouinZone b N := reducedRecipEndo_image_unitCube b hN
  let c : Fin d → ℝ := fun j ↦ inner ℝ (reducedRecipVec b hN j) v
  have hv_expand : v = ∑ i : Fin d, (c i / (2 * Real.pi)) • reducedLatticeVec b N i := by
    have hsum := (reducedLatticeBasis b hN).sum_repr v
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [reducedLatticeBasis_apply]
    congr 1
    have hpair : inner ℝ (reducedRecipVec b hN i) v =
        ∑ j : Fin d, (reducedLatticeBasis b hN).repr v j *
          inner ℝ (reducedRecipVec b hN i) (reducedLatticeVec b N j) := by
      conv_lhs => rw [← hsum]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, reducedLatticeBasis_apply]
    simp only [inner_reducedLatticeVec_reducedRecipVec_comm b hN, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpair
    have hpi2 : 2 * Real.pi ≠ 0 := by positivity
    dsimp only [c]; rw [hpair]; field_simp [hpi2]
  let vC : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun j : Fin d ↦ (v j : ℂ))
  have hvC_expand : vC = ∑ i : Fin d, ((c i / (2 * Real.pi) : ℝ) : ℂ) •
      (WithLp.toLp 2 (fun j : Fin d ↦ (reducedLatticeVec b N i j : ℂ)) :
        EuclideanSpace ℂ (Fin d)) := by
    ext j
    have hvj := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w j) hv_expand
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, vC] at hvj ⊢
    change (v j : ℂ) = ∑ i : Fin d, ((c i / (2 * Real.pi) : ℝ) : ℂ) *
      (reducedLatticeVec b N i j : ℂ)
    exact_mod_cast hvj
  have h1d_ftc : ∀ a : ℝ,
      ((Complex.I * (a : ℂ)) * ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
          Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (a : ℂ) * ((1 / 2 : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (a : ℂ) * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) := fun a ↦ by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hia : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ha0)
      rw [integral_exp_mul_complex hia, mul_div_cancel₀ _ hia]
  let eLp := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving eLp volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let Q_pi : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hpre : Q = eLp ⁻¹' Q_pi := by
    ext ξ; simp only [Q, Q_pi, eLp, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_true_left]; rfl
  have hQ_meas : MeasurableSet Q := by
    rw [hpre]; exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage eLp.measurable
  have hvol_eval :
      (∫ k in reducedBrillouinZone b N, Complex.I * Complex.exp (Complex.I * (inner ℝ k v : ℂ))) =
        (((2 * Real.pi) ^ d / reducedCellVolume b N : ℝ) : ℂ) * Complex.I *
          ∏ j : Fin d, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
            Complex.exp (Complex.I * (c j : ℂ) * (t : ℂ)) := by
    have hjac : ∀ ξ ∈ Q, HasFDerivWithinAt Rc Rc.toContinuousLinearMap Q ξ :=
      fun ξ _ ↦ Rc.hasFDerivWithinAt
    have hchange := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      hQ_meas hjac (Rc.injective.injOn : Set.InjOn Rc Q)
      (fun k : EuclideanSpace ℝ (Fin d) ↦ Complex.I * Complex.exp (Complex.I * (inner ℝ k v : ℂ)))
    rw [← himage, hchange]
    have hdet : |(Rc.toContinuousLinearMap :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det| =
        (2 * Real.pi) ^ d / reducedCellVolume b N := det_reducedRecipEndo b hN
    have hfn :
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          |(Rc.toContinuousLinearMap :
              EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det| •
            (Complex.I * Complex.exp (Complex.I * (inner ℝ (Rc ξ) v : ℂ)))) =
        fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ((((2 * Real.pi) ^ d / reducedCellVolume b N : ℝ) : ℂ) * Complex.I) *
            ∏ j : Fin d, Complex.exp (Complex.I * (c j : ℂ) * (ξ.ofLp j : ℂ)) := by
      ext ξ; rw [hdet, Complex.real_smul, ← Complex.exp_sum]
      have hin : inner ℝ (Rc ξ) v = ∑ j : Fin d, c j * ξ.ofLp j := by
        rw [reducedRecipEndo_apply, sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real]; dsimp only [c]; ring
      rw [hin]; push_cast; rw [Finset.mul_sum]; ring_nf
    rw [hfn, MeasureTheory.integral_const_mul, hpre]
    have hemb := hmp.setIntegral_preimage_emb eLp.measurableEmbedding
      (fun u : Fin d → ℝ ↦ ∏ j : Fin d, Complex.exp (Complex.I * (c j : ℂ) * (u j : ℂ))) Q_pi
    have hrewrite :
        (∫ ξ in eLp ⁻¹' Q_pi, ∏ j : Fin d, Complex.exp (Complex.I * (c j : ℂ) * (ξ.ofLp j : ℂ))) =
        ∫ y in Q_pi, ∏ j : Fin d, Complex.exp (Complex.I * (c j : ℂ) * (y j : ℂ)) := hemb
    rw [hrewrite, show Q_pi = Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
      from rfl, MeasureTheory.volume_pi, Measure.restrict_pi_pi,
      MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (j : Fin d) (t : ℝ) ↦ Complex.exp (Complex.I * (c j : ℂ) * (t : ℂ)))]
    have hprod_int :
        (∏ j : Fin d, ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          Complex.exp (Complex.I * (c j : ℂ) * (t : ℂ))) =
        ∏ j : Fin d, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
          Complex.exp (Complex.I * (c j : ℂ) * (t : ℂ)) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2)]
    rw [hprod_int, mul_assoc]
  rw [_root_.integral_smul_const, hvol_eval]
  change _ • vC = _
  rw [hvC_expand, Finset.smul_sum]
  unfold reducedBrillouinZoneBoundaryIntegral
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd_pos : 0 < d := Fin.pos i
  have ha_ne : ‖reducedLatticeVec b N i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (reducedLatticeVec_ne_zero b hN i)
  let aVecC : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 (fun j : Fin d ↦ (reducedLatticeVec b N i j : ℂ))
  have hunit_simp :
      ((((2 * Real.pi) ^ (d - 1) / reducedCellVolume b N * ‖reducedLatticeVec b N i‖ : ℝ) : ℂ)) •
        ((WithLp.toLp 2 fun j : Fin d ↦
          ((((‖reducedLatticeVec b N i‖⁻¹ • reducedLatticeVec b N i) j : ℝ) : ℂ)))) =
      (((2 * Real.pi) ^ (d - 1) / reducedCellVolume b N : ℝ) : ℂ) • aVecC := by
    ext j; simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, aVecC]; push_cast
    have ha_c : (‖reducedLatticeVec b N i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
    calc
      (((2 * Real.pi) ^ (d - 1) / reducedCellVolume b N : ℂ) * ↑‖reducedLatticeVec b N i‖) *
          ((↑‖reducedLatticeVec b N i‖)⁻¹ * ↑(reducedLatticeVec b N i j))
        = ((2 * Real.pi) ^ (d - 1) / reducedCellVolume b N : ℂ) *
            (↑‖reducedLatticeVec b N i‖ * (↑‖reducedLatticeVec b N i‖)⁻¹) *
            ↑(reducedLatticeVec b N i j) := by ring
      _ = _ := by rw [mul_inv_cancel₀ ha_c, mul_one]
  have hface_eval : ∀ s : ℝ,
      (∫ ξ in Q,
          ((((2 * Real.pi) ^ (d - 1) / reducedCellVolume b N *
              ‖reducedLatticeVec b N i‖ : ℝ) : ℂ)) •
            (Complex.exp (Complex.I * (inner ℝ (reducedRecipEndo b hN
                (WithLp.toLp 2 (Function.update ξ.ofLp i (s / 2)))) v : ℂ)) •
              (s : ℂ) • (WithLp.toLp 2 fun j : Fin d ↦
                ((((‖reducedLatticeVec b N i‖⁻¹ • reducedLatticeVec b N i) j : ℝ) : ℂ))))) =
      (((2 * Real.pi) ^ (d - 1) / reducedCellVolume b N : ℝ) : ℂ) • ((s : ℂ) •
        ((Complex.exp (Complex.I * (c i : ℂ) * ((s / 2 : ℝ) : ℂ)) *
          ∏ j ∈ Finset.univ.erase i, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
            Complex.exp (Complex.I * (c j : ℂ) * (t : ℂ))) • aVecC)) := fun s ↦ by
    have hfun :
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ((((2 * Real.pi) ^ (d - 1) / reducedCellVolume b N *
              ‖reducedLatticeVec b N i‖ : ℝ) : ℂ)) •
            (Complex.exp (Complex.I * (inner ℝ (reducedRecipEndo b hN
                (WithLp.toLp 2 (Function.update ξ.ofLp i (s / 2)))) v : ℂ)) •
              (s : ℂ) • (WithLp.toLp 2 fun j : Fin d ↦
                ((((‖reducedLatticeVec b N i‖⁻¹ • reducedLatticeVec b N i) j : ℝ) : ℂ))))) =
        fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ((((2 * Real.pi) ^ (d - 1) / reducedCellVolume b N : ℝ) : ℂ) * (s : ℂ) *
            Complex.exp (Complex.I * (c i : ℂ) * ((s / 2 : ℝ) : ℂ)) *
            ∏ j : Fin d, Complex.exp (Complex.I * (c j : ℂ) *
              (if j = i then (0 : ℝ) else ξ.ofLp j : ℂ))) • aVecC := by
      ext ξ j
      have hcomp := congr_arg (fun w : EuclideanSpace ℂ (Fin d) ↦ w j) hunit_simp
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul] at hcomp ⊢
      have hin_upd : inner ℝ (reducedRecipEndo b hN
          (WithLp.toLp 2 (Function.update ξ.ofLp i (s / 2)))) v =
          c i * (s / 2) + ∑ k : Fin d, c k * (if k = i then (0 : ℝ) else ξ.ofLp k) := by
        have hRc_upd :
            reducedRecipEndo b hN (WithLp.toLp 2 (Function.update ξ.ofLp i (s / 2))) =
            ∑ k : Fin d, (Function.update ξ.ofLp i (s / 2) k) • reducedRecipVec b hN k :=
          reducedRecipEndo_apply b hN _
        rw [hRc_upd, sum_inner]
        have hsum_upd :
            (∑ k : Fin d,
              inner ℝ (Function.update ξ.ofLp i (s / 2) k • reducedRecipVec b hN k) v) =
            ∑ k : Fin d, (Function.update ξ.ofLp i (s / 2) k) * c k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_left, RCLike.conj_to_real]
        rw [hsum_upd, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hsum2 : ∑ k : Fin d, c k * (if k = i then (0 : ℝ) else ξ.ofLp k) =
            ∑ k ∈ Finset.univ.erase i, Function.update ξ.ofLp i (s / 2) k * c k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hne : k ≠ i := (Finset.mem_erase.mp hk).1
          rw [ite_eq_right (fun h ↦ absurd h hne), Function.update_of_ne hne, mul_comm]
        rw [hsum2, Function.update_self, mul_comm]
      rw [hin_upd]; push_cast at hcomp ⊢
      rw [mul_add, Complex.exp_add, Finset.mul_sum, Complex.exp_sum]
      simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, aVecC] at hcomp ⊢
      have hprod_assoc : (∏ x : Fin d, Complex.exp (Complex.I * ((c x : ℂ) *
          if x = i then 0 else (ξ.ofLp x : ℂ)))) =
          ∏ x : Fin d, Complex.exp (Complex.I * (c x : ℂ) *
            if x = i then 0 else (ξ.ofLp x : ℂ)) :=
        Finset.prod_congr rfl fun x _ ↦ by rw [mul_assoc]
      rw [hprod_assoc]
      calc
        ((2 * (Real.pi : ℂ)) ^ (d - 1) / (reducedCellVolume b N : ℂ) *
              (‖reducedLatticeVec b N i‖ : ℂ)) *
            ((Complex.exp (Complex.I * ((c i : ℂ) * ((s : ℂ) / 2))) *
                ∏ x : Fin d, Complex.exp (Complex.I * (c x : ℂ) *
                  if x = i then 0 else (ξ.ofLp x : ℂ))) *
              ((s : ℂ) * ((‖reducedLatticeVec b N i‖ : ℂ)⁻¹ * (reducedLatticeVec b N i j : ℂ))))
          = ((2 * (Real.pi : ℂ)) ^ (d - 1) / (reducedCellVolume b N : ℂ) *
                (‖reducedLatticeVec b N i‖ : ℂ) *
                ((‖reducedLatticeVec b N i‖ : ℂ)⁻¹ * (reducedLatticeVec b N i j : ℂ))) *
              ((s : ℂ) * Complex.exp (Complex.I * (c i : ℂ) * ((s : ℂ) / 2)) *
                ∏ x : Fin d, Complex.exp (Complex.I * (c x : ℂ) *
                  if x = i then 0 else (ξ.ofLp x : ℂ))) := by ring
        _ = ((2 * (Real.pi : ℂ)) ^ (d - 1) / (reducedCellVolume b N : ℂ) *
                (reducedLatticeVec b N i j : ℂ)) *
              ((s : ℂ) * Complex.exp (Complex.I * (c i : ℂ) * ((s : ℂ) / 2)) *
                ∏ x : Fin d, Complex.exp (Complex.I * (c x : ℂ) *
                  if x = i then 0 else (ξ.ofLp x : ℂ))) := by rw [hcomp]
        _ = _ := by ring
    rw [hfun, _root_.integral_smul_const, MeasureTheory.integral_const_mul, hpre]
    have hemb := hmp.setIntegral_preimage_emb eLp.measurableEmbedding
      (fun u : Fin d → ℝ ↦ ∏ j : Fin d,
        Complex.exp (Complex.I * (c j : ℂ) * (if j = i then (0 : ℝ) else u j : ℂ))) Q_pi
    have hrewrite :
        (∫ ξ in eLp ⁻¹' Q_pi, ∏ j : Fin d,
          Complex.exp (Complex.I * (c j : ℂ) * (if j = i then (0 : ℝ) else ξ.ofLp j : ℂ))) =
        ∫ y in Q_pi, ∏ j : Fin d,
          Complex.exp (Complex.I * (c j : ℂ) * (if j = i then (0 : ℝ) else y j : ℂ)) := hemb
    rw [hrewrite, show Q_pi = Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
      from rfl, MeasureTheory.volume_pi, Measure.restrict_pi_pi,
      MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (j : Fin d) (t : ℝ) ↦ Complex.exp (Complex.I * (c j : ℂ) *
          (if j = i then (0 : ℝ) else t : ℂ)))]
    have hprod_split :
        (∏ j : Fin d, ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Complex.exp (Complex.I * (c j : ℂ) *
            (if j = i then ((0 : ℝ) : ℂ) else (t : ℂ)))) =
        ∏ j ∈ Finset.univ.erase i, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
          Complex.exp (Complex.I * (c j : ℂ) * (t : ℂ)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi1 : ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Complex.exp (Complex.I * (c i : ℂ) *
          (if i = i then ((0 : ℝ) : ℂ) else (t : ℂ))) = 1 := by
        simp [MeasureTheory.integral_const]; norm_num
      rw [hi1, one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [hne, ↓reduceIte]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-(1 / 2 : ℝ)) ≤ 1 / 2)]
    rw [hprod_split, smul_smul, smul_smul]; congr 1; ring_nf
  dsimp only
  rw [hface_eval 1, hface_eval (-1), ← smul_add]
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg,
    ← sub_smul, ← sub_mul]
  rw [show (WithLp.toLp 2 fun j : Fin d ↦ (reducedLatticeVec b N i j : ℂ)) = aVecC from rfl,
    smul_smul, smul_smul]; congr 1
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring]
  have hprod_erase : (∏ j : Fin d, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
      Complex.exp (Complex.I * (c j : ℂ) * (t : ℂ))) =
      (∫ t in (-(1 / 2 : ℝ))..(1 / 2), Complex.exp (Complex.I * (c i : ℂ) * (t : ℂ))) *
        ∏ j ∈ Finset.univ.erase i, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
          Complex.exp (Complex.I * (c j : ℂ) * (t : ℂ)) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [hprod_erase]
  have hd_pow : (2 * Real.pi : ℂ) ^ d = 2 * (Real.pi : ℂ) * (2 * Real.pi : ℂ) ^ (d - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hd_pos).symm, pow_succ]
    ring
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  calc
    ((((2 * Real.pi) ^ d / reducedCellVolume b N : ℝ) : ℂ) * Complex.I *
          ((∫ t in (-(1 / 2 : ℝ))..(1 / 2), Complex.exp (Complex.I * (c i : ℂ) * (t : ℂ))) *
            ∏ j ∈ Finset.univ.erase i, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
              Complex.exp (Complex.I * (c j : ℂ) * (t : ℂ)))) * ((c i / (2 * Real.pi) : ℝ) : ℂ)
      = ((2 * Real.pi : ℂ) ^ (d - 1) / (reducedCellVolume b N : ℂ)) *
          ((Complex.I * (c i : ℂ)) * ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
            Complex.exp (Complex.I * (c i : ℂ) * (t : ℂ))) *
          ∏ j ∈ Finset.univ.erase i, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
            Complex.exp (Complex.I * (c j : ℂ) * (t : ℂ)) := by
          push_cast; rw [hd_pow]; field_simp [h2pi_ne]
    _ = ((2 * Real.pi : ℂ) ^ (d - 1) / (reducedCellVolume b N : ℂ)) *
          (Complex.exp (Complex.I * (c i : ℂ) * ((1 / 2 : ℝ) : ℂ)) -
            Complex.exp (Complex.I * (c i : ℂ) * ((-(1 / 2 : ℝ) : ℝ) : ℂ))) *
          ∏ j ∈ Finset.univ.erase i, ∫ t in (-(1 / 2 : ℝ))..(1 / 2),
            Complex.exp (Complex.I * (c j : ℂ) * (t : ℂ)) := by rw [h1d_ftc (c i)]
    _ = _ := by push_cast; ring

/-- Vanishing of the commutator boundary integral $\langle \bm{\mathcal{R}}' | [\hat{\bm{r}},
\hat{P}_{\mathcal{B}_{\mathrm{red}}}] | \bm{\mathcal{R}} \rangle =
\frac{-i}{(2\pi)^d} \int_{\partial\mathcal{B}_{\mathrm{red}}} d^{d-1}k\,\hat{\bm{n}}(\bm{k})\,
e^{i\langle\bm{k}, \bm{\mathcal{R}}' - \bm{\mathcal{R}}\rangle} = 0$ across every reduced
lattice pair $m, m' \in \mathbb{Z}^d$ by Bloch periodicity across opposite Brillouin-zone faces
(`submission.tex:186-192`). -/
theorem commutatorPositionProjector_eq_boundaryIntegral_zero {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (m m' : Fin d → ℤ) :
    let ΔR := reducedLatticeSite b N m' - reducedLatticeSite b N m
    ((-Complex.I / ((2 * Real.pi : ℂ) ^ d)) • reducedBrillouinZoneBoundaryIntegral b hN ΔR =
      ((1 / (2 * Real.pi) ^ d : ℝ) : ℂ) •
        ∫ k in reducedBrillouinZone b N,
          Complex.exp (Complex.I * (inner ℝ k ΔR : ℂ)) •
            (WithLp.toLp 2 (fun j : Fin d ↦ (ΔR j : ℂ)) : EuclideanSpace ℂ (Fin d))) ∧
      reducedBrillouinZoneBoundaryIntegral b hN ΔR = 0 := by
  intro ΔR
  have hdiv := reducedBrillouinZoneBoundaryIntegral_eq_volume_gradient b hN ΔR
  have hcomm :
      (-Complex.I / ((2 * Real.pi : ℂ) ^ d)) • reducedBrillouinZoneBoundaryIntegral b hN ΔR =
      ((1 / (2 * Real.pi) ^ d : ℝ) : ℂ) •
        ∫ k in reducedBrillouinZone b N,
          Complex.exp (Complex.I * (inner ℝ k ΔR : ℂ)) •
            (WithLp.toLp 2 (fun j : Fin d ↦ (ΔR j : ℂ)) : EuclideanSpace ℂ (Fin d)) := by
    rw [← hdiv, ← MeasureTheory.integral_smul, ← MeasureTheory.integral_smul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only; rw [smul_smul, smul_smul]; congr 1
    have hI2 : -Complex.I * Complex.I = 1 := by rw [neg_mul, ← sq, Complex.I_sq, neg_neg]
    push_cast
    rw [show (-Complex.I / (2 * (Real.pi : ℂ)) ^ d) *
          (Complex.I * Complex.exp (Complex.I * (inner ℝ k ΔR : ℂ))) =
        (-Complex.I * Complex.I) / (2 * (Real.pi : ℂ)) ^ d *
          Complex.exp (Complex.I * (inner ℝ k ΔR : ℂ)) by ring, hI2]
  refine ⟨hcomm, ?_⟩
  unfold reducedBrillouinZoneBoundaryIntegral
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hexp_per : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Complex.exp (Complex.I * (inner ℝ (reducedRecipEndo b hN
          (WithLp.toLp 2 (Function.update ξ.ofLp i ((1 : ℝ) / 2)))) ΔR : ℂ)) =
      Complex.exp (Complex.I * (inner ℝ (reducedRecipEndo b hN
          (WithLp.toLp 2 (Function.update ξ.ofLp i ((-1 : ℝ) / 2)))) ΔR : ℂ)) := fun ξ ↦ by
    have hdiff_R :
        reducedRecipEndo b hN (WithLp.toLp 2 (Function.update ξ.ofLp i ((1 : ℝ) / 2))) -
          reducedRecipEndo b hN (WithLp.toLp 2 (Function.update ξ.ofLp i ((-1 : ℝ) / 2))) =
        reducedRecipVec b hN i := by
      have hsub : WithLp.toLp 2 (Function.update ξ.ofLp i ((1 : ℝ) / 2)) -
          WithLp.toLp 2 (Function.update ξ.ofLp i ((-1 : ℝ) / 2)) =
          ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis i) := by
        ext j; by_cases hj : j = i
        · subst hj; simp; norm_num
        · simp [hj]
      rw [← map_sub, hsub]; simp [reducedRecipEndo, reducedRecipBasis_apply]
    have h1 : inner ℝ (reducedRecipEndo b hN
          (WithLp.toLp 2 (Function.update ξ.ofLp i ((1 : ℝ) / 2)))) ΔR -
        inner ℝ (reducedRecipEndo b hN
          (WithLp.toLp 2 (Function.update ξ.ofLp i ((-1 : ℝ) / 2)))) ΔR =
        inner ℝ (reducedRecipVec b hN i) ΔR := by rw [← inner_sub_left, hdiff_R]
    have h2 : inner ℝ (reducedRecipVec b hN i) ΔR = 2 * Real.pi * ((m' i - m i : ℤ) : ℝ) := by
      have hΔR : ΔR = ∑ j : Fin d, ((m' j - m j : ℤ) : ℝ) • reducedLatticeVec b N j := by
        simp only [ΔR, reducedLatticeSite, ← Finset.sum_sub_distrib, ← sub_smul, Int.cast_sub]
      rw [hΔR, inner_sum]
      simp only [inner_smul_right, inner_reducedLatticeVec_reducedRecipVec_comm b hN,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    have hinner_diff :
        inner ℝ (reducedRecipEndo b hN
            (WithLp.toLp 2 (Function.update ξ.ofLp i ((1 : ℝ) / 2)))) ΔR =
        inner ℝ (reducedRecipEndo b hN
            (WithLp.toLp 2 (Function.update ξ.ofLp i ((-1 : ℝ) / 2)))) ΔR +
          2 * Real.pi * ((m' i - m i : ℤ) : ℝ) := by linarith
    rw [hinner_diff]; push_cast; rw [mul_add, Complex.exp_add]
    have hper : Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * ((m' i - m i : ℤ) : ℂ))) = 1 := by
      rw [show Complex.I * (2 * (Real.pi : ℂ) * ((m' i - m i : ℤ) : ℂ)) =
        ((m' i - m i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    push_cast at hper; rw [hper, mul_one]
  dsimp only
  have hQ_meas : MeasurableSet {ξ : EuclideanSpace ℝ (Fin d) |
      ∀ j : Fin d, ξ.ofLp j ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} := by
    let eLp := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    have hpre : {ξ : EuclideanSpace ℝ (Fin d) |
        ∀ j : Fin d, ξ.ofLp j ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} =
        eLp ⁻¹' Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      ext ξ; simp [eLp, Pi.le_def, forall_and]
    rw [hpre]; exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage eLp.measurable
  rw [← sub_neg_eq_add, sub_eq_zero, ← MeasureTheory.integral_neg]
  refine MeasureTheory.setIntegral_congr_fun hQ_meas fun ξ _ ↦ ?_
  rw [← hexp_per ξ]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, one_smul, neg_smul, smul_neg, neg_neg]

/-- Exact identity (`submission.tex:186-192`) showing that adding the momentum-space
commutator boundary integral $\frac{V_{\mathrm{red}}(-i)}{(2\pi)^d}
\int_{\partial\mathcal{B}_{\mathrm{red}}} d^{d-1}k\,\hat{\bm{n}}(\bm{k})\,
e^{i\langle\bm{k}, \bm{\mathcal{R}}(m) - \bm{\mathcal{R}}(m')\rangle}$ (which vanishes on all
lattice differences by `commutatorPositionProjector_eq_boundaryIntegral_zero`) to
`projectedPositionMatrixElement b N m m'` yields $\bm{\mathcal{R}}(m')\,\delta_{m, m'}$. -/
theorem projectedPositionMatrixElement_eq_with_commutator {d : ℕ}
    (b : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {N : Fin d → ℕ} (hN : ∀ i, 0 < N i)
    (m m' : Fin d → ℤ) :
    projectedPositionMatrixElement b N m m' +
      ((reducedCellVolume b N : ℂ) * (-Complex.I / (2 * (Real.pi : ℂ)) ^ d)) •
        reducedBrillouinZoneBoundaryIntegral b hN
          (reducedLatticeSite b N m - reducedLatticeSite b N m') =
      if m = m' then
        (WithLp.toLp 2 fun j : Fin d ↦
          (reducedLatticeSite b N m' j : ℂ) : EuclideanSpace ℂ (Fin d))
      else 0 := by
  have hbd0 := (commutatorPositionProjector_eq_boundaryIntegral_zero b hN m' m).2
  rw [hbd0, smul_zero, add_zero, projectedPositionMatrixElement_eq b hN m m']

end MultidimensionalBravais

end Papers.arxiv_2603_14105
