module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajit Sinha, "Linear Systems as
   Representations of Time Groups", arXiv:2604.08940 (v1), https://arxiv.org/abs/2604.08940v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.End.CyclicKernel
public import PaperLib.LinearAlgebra.Submodule.EndomorphismOrder.PrimaryCentralizer
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Papers.arxiv_2604_08940.TimeRepresentation
public import TauCeti.RingTheory.Polynomial.Factors

/-!
# Linear Systems Over Fields of Characteristic Zero

This module formalizes Section IV of `arXiv:2604.08940v1` (*Linear Systems
as Representations of Time Groups* by Subhrajit Sinha), establishing how invariant decompositions of
discrete-time linear systems $x_{t+1} = A x_t$ emerge as decompositions of the induced
$\mathbb{Z}$-representation $(V, \rho)$ into invariant subrepresentations according to the algebraic
properties of the base field $k$:

1. **Algebraically closed fields** (Subsection IV-A, Proposition 5):
   over an algebraically closed field $k$ (in particular of characteristic zero, such as
   $k = \mathbb{C}$), the subspaces $V_\lambda = \ker\bigl((A - \lambda I)^n\bigr)$ ($n = \dim_k V$)
   coincide with the maximal generalized eigenspaces of $A$, are invariant under the $\mathbb{Z}$-
   action $\rho(t) = A^t$, and decompose $(V, \rho)$ as an internal direct sum
   $V = \bigoplus_{\lambda \in \sigma(A)} V_\lambda$ of invariant subrepresentations.
2. **Non-algebraically closed fields and primary decomposition** (Subsection IV-B, Proposition 6):
   for a factorization $m_A(t) = \prod_{i \in s} p_i(t)^{e_i}$ of the minimal polynomial of $A$
   into powers of distinct monic irreducible polynomials over $k$, the primary subspaces
   $V_i = \ker\bigl(p_i(A)^{e_i}\bigr)$ are invariant subrepresentations of $(V, \rho)$, admit a
   complementary-product Bézout partition of unity
   $\sum_{i \in s} q_i(A) \bigl(\prod_{j \in s \setminus \{i\}} p_j^{e_j}\bigr)(A) = I$ (repairing
   the proof slip in Equations (19)–(20) of `main.tex:439–445`), and decompose $V$ as an internal
   direct sum $V = \bigoplus_{i \in s} V_i$.
3. **Real and complex linear systems** (Subsection IV-C, Lemma 7 and Lemma 8):
   over $\mathbb{R}$, every irreducible factor of $m_A$ is either linear ($\deg = 1$) or irreducible
   quadratic ($\deg = 2$), decomposing $(\mathbb{R}^n, \rho)$ into primary invariant
   subrepresentations of these two types. When $a \pm i b$ ($b \neq 0$) is a pair of complex
   conjugate eigenvalues of $A \in \mathrm{GL}_n(\mathbb{R})$ with complex eigenvector
   $v = u + i w$ ($u, w \in \mathbb{R}^n$), equating real and imaginary parts gives
   $A u = a u - b w$ and $A w = b u + a w$, the vectors $u, w$ are linearly independent over
   $\mathbb{R}$, and $W = \mathrm{span}_{\mathbb{R}}\{u, w\}$ is a two-dimensional invariant
   subrepresentation on which $A|_W$ has matrix $\begin{bmatrix} a & b \\ -b & a \end{bmatrix}$ with
   respect to the basis $(u, w)$.

## Main declarations

- `Papers.arxiv_2604_08940.genEigenspaceSubmodule`,
  `Papers.arxiv_2604_08940.genEigenspaceSubmodule_eq_maxGenEigenspace`,
  `Papers.arxiv_2604_08940.genEigenspaceSubrepresentation`,
  `Papers.arxiv_2604_08940.iSup_genEigenspaceSubrepresentation_eq_top`,
  `Papers.arxiv_2604_08940.isInternal_genEigenspaceSubrepresentation`: generalized
  eigenspace subrepresentations and Proposition 5.
- `Papers.arxiv_2604_08940.primarySubmodule`,
  `Papers.arxiv_2604_08940.primarySubrepresentation`,
  `Papers.arxiv_2604_08940.not_exists_bezout_single_irreducible_factor`,
  `Papers.arxiv_2604_08940.exists_bezout_sum_aeval_pow_eq_one`,
  `Papers.arxiv_2604_08940.aeval_complementary_prod_mem_primarySubmodule`,
  `Papers.arxiv_2604_08940.iSup_primarySubrepresentation_eq_top`,
  `Papers.arxiv_2604_08940.supIndep_primarySubrepresentation`,
  `Papers.arxiv_2604_08940.isInternal_primarySubrepresentation`,
  `Papers.arxiv_2604_08940.primaryDecompEquivPi`,
  `Papers.arxiv_2604_08940.canonicalPrimarySubrepresentation`,
  `Papers.arxiv_2604_08940.isInternal_canonicalPrimarySubrepresentation`: primary invariant
  subrepresentations, complementary-product Bézout partition of unity, and Proposition 6.
- `Papers.arxiv_2604_08940.real_irreducible_natDegree_eq_one_or_two`,
  `Papers.arxiv_2604_08940.real_minpoly_factor_natDegree_eq_one_or_two`,
  `Papers.arxiv_2604_08940.real_primary_decomposition_linear_or_quadratic`: Lemma 7 on real
  primary decompositions into linear and irreducible quadratic factors.
- `Papers.arxiv_2604_08940.planarRotationMatrix`,
  `Papers.arxiv_2604_08940.real_imag_eigenvector_eq_of_complex_eigenvalue`,
  `Papers.arxiv_2604_08940.linearIndependent_of_real_imag_eigenvector`,
  `Papers.arxiv_2604_08940.planarSubrepresentation`,
  `Papers.arxiv_2604_08940.finrank_planarSubrepresentation`,
  `Papers.arxiv_2604_08940.toMatrix_planarBasis_eq_planarRotationMatrix`,
  `Papers.arxiv_2604_08940.hasEigenvalue_conj_of_real_matrix`,
  `Papers.arxiv_2604_08940.exists_two_dim_subrepresentation_toMatrix_eq_planarRotationMatrix`,
  `Papers.arxiv_2604_08940.exists_two_dim_subrepresentation_of_hasEigenvalue`,
  `Papers.arxiv_2604_08940.rotation90_hasEigenvalue_I`:
  Lemma 8 on the two-dimensional planar realization of complex conjugate eigenvalue pairs and its
  intended-domain non-vacuity witness.

## Source correspondence

- `main.tex` (`arXiv:2604.08940v1`):
  - Section IV:
    - Subsection IV-A, Proposition 5 (lines 355–399): `genEigenspaceSubmodule`,
      `genEigenspaceSubmodule_eq_maxGenEigenspace`, `genEigenspaceSubrepresentation`,
      `iSup_genEigenspaceSubrepresentation_eq_top`,
      `iSupIndep_genEigenspaceSubrepresentation`,
      `isInternal_genEigenspaceSubrepresentation`.
    - Subsection IV-B, Proposition 6 (lines 401–461): `primarySubmodule`,
      `primarySubrepresentation`, `not_exists_bezout_single_irreducible_factor`,
      `exists_bezout_sum_aeval_pow_eq_one`, `aeval_complementary_prod_mem_primarySubmodule`,
      `iSup_primarySubrepresentation_eq_top`, `supIndep_primarySubrepresentation`,
      `isInternal_primarySubrepresentation`, `primaryDecompEquivPi`,
      `canonicalPrimarySubrepresentation`, `isInternal_canonicalPrimarySubrepresentation`.
    - Subsection IV-C, Lemma 7 (lines 472–489): `real_irreducible_natDegree_eq_one_or_two`,
      `real_minpoly_factor_natDegree_eq_one_or_two`,
      `real_primary_decomposition_linear_or_quadratic`.
    - Subsection IV-C, Lemma 8 (lines 497–525): `planarRotationMatrix`,
      `real_imag_eigenvector_eq_of_complex_eigenvalue`,
      `linearIndependent_of_real_imag_eigenvector`, `planarSubrepresentation`,
      `finrank_planarSubrepresentation`, `toMatrix_planarBasis_eq_planarRotationMatrix`,
      `hasEigenvalue_conj_of_real_matrix`,
      `exists_two_dim_subrepresentation_toMatrix_eq_planarRotationMatrix`,
      `exists_two_dim_subrepresentation_of_hasEigenvalue`, `rotation90_hasEigenvalue_I`.

## Formalization Notes

- Minor repairable proof slip in Equations (19)–(20) (`main.tex:439–445`, proof of Proposition 6):
  the Bézout partition of unity writes $p_i(t)^{e_i}$ in place of the complementary products
  $\prod_{j \neq i} p_j(t)^{e_j}$, which fails for $r = 1$ (see
  `not_exists_bezout_single_irreducible_factor` and `not_exists_bezout_single_factor_id_matrix`)
  and does not place summands in $V_i$ for $r \ge 3$. Proposition 6 itself holds unmodified; see
  `exists_bezout_sum_aeval_pow_eq_one`, `aeval_complementary_prod_mem_primarySubmodule`, and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2604_08940

open LinearMap Module Polynomial

/-! ### Subsection IV-A: Algebraically Closed Fields and Generalized Eigenspaces (Proposition 5) -/

section AlgebraicallyClosed

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- For an invertible linear operator $A \in \mathrm{GL}_k(V)$ on a $k$-vector space $V$ of
dimension $n = \mathrm{finrank}_k(V)$ and a scalar $\lambda \in k$, the generalized eigenspace
$V_\lambda = \ker\bigl((A - \lambda I)^n\bigr)$ (Equation (14) in Subsection IV-A,
`main.tex:380–382`). -/
noncomputable def genEigenspaceSubmodule (A : GeneralLinearGroup k V) (μ : k) : Submodule k V :=
  LinearMap.ker (((A : Module.End k V) - μ • 1) ^ Module.finrank k V)

theorem genEigenspaceSubmodule_def (A : GeneralLinearGroup k V) (μ : k) :
    genEigenspaceSubmodule A μ =
      LinearMap.ker (((A : Module.End k V) - μ • 1) ^ Module.finrank k V) :=
  rfl

/-- On a finite-dimensional vector space $V$, $V_\lambda = \ker\bigl((A - \lambda I)^n\bigr)$
coincides with Mathlib's `Module.End.maxGenEigenspace (A : Module.End k V) λ`. -/
theorem genEigenspaceSubmodule_eq_maxGenEigenspace [FiniteDimensional k V]
    (A : GeneralLinearGroup k V) (μ : k) :
    genEigenspaceSubmodule A μ = Module.End.maxGenEigenspace (A : Module.End k V) μ := by
  rw [genEigenspaceSubmodule_def,
    Module.End.maxGenEigenspace_eq_genEigenspace_finrank (A : Module.End k V) μ,
    Module.End.genEigenspace_nat]

/-- Each generalized eigenspace $V_\lambda = \ker\bigl((A - \lambda I)^n\bigr)$ is invariant under
every integer power $A^t$ ($t \in \mathbb{Z}$), since $A^t$ commutes with $(A - \lambda I)^n$. -/
theorem mem_genEigenspaceSubmodule_intTimeRepresentation (A : GeneralLinearGroup k V) (μ : k)
    (t : Multiplicative ℤ) {v : V} (hv : v ∈ genEigenspaceSubmodule A μ) :
    intTimeRepresentation A t v ∈ genEigenspaceSubmodule A μ := by
  rw [genEigenspaceSubmodule_def, LinearMap.mem_ker] at hv ⊢
  have hcomm_A : Commute ((A ^ Multiplicative.toAdd t : GeneralLinearGroup k V) : Module.End k V)
      (A : Module.End k V) := by
    change ((A ^ Multiplicative.toAdd t * A : GeneralLinearGroup k V) : Module.End k V) =
      ((A * A ^ Multiplicative.toAdd t : GeneralLinearGroup k V) : Module.End k V)
    rw [← _root_.zpow_add_one, ← _root_.zpow_one_add, add_comm]
  have hcomm : Commute ((A ^ Multiplicative.toAdd t : GeneralLinearGroup k V) : Module.End k V)
      (((A : Module.End k V) - μ • 1) ^ Module.finrank k V) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (hcomm_A.sub_right (Algebra.commute_algebraMap_right μ _)).pow_right (Module.finrank k V)
  change ((((A : Module.End k V) - μ • 1) ^ Module.finrank k V) *
    ((A ^ Multiplicative.toAdd t : GeneralLinearGroup k V) : Module.End k V)) v = 0
  rw [← hcomm.eq, mul_apply_eq_comp, hv, map_zero]

/-- The generalized eigenspace $V_\lambda = \ker\bigl((A - \lambda I)^n\bigr)$ packaged as an
invariant `Subrepresentation` of the discrete-time representation $\rho(t) = A^t$. -/
noncomputable def genEigenspaceSubrepresentation (A : GeneralLinearGroup k V) (μ : k) :
    Subrepresentation (intTimeRepresentation A) where
  toSubmodule := genEigenspaceSubmodule A μ
  apply_mem_toSubmodule t _ hv := mem_genEigenspaceSubmodule_intTimeRepresentation A μ t hv

@[simp, grind =]
theorem genEigenspaceSubrepresentation_toSubmodule (A : GeneralLinearGroup k V) (μ : k) :
    (genEigenspaceSubrepresentation A μ).toSubmodule = genEigenspaceSubmodule A μ := rfl

/-- The generalized eigenspace subrepresentations $\{V_\lambda\}_{\lambda \in k}$ form an
independent family of subspaces. -/
theorem iSupIndep_genEigenspaceSubrepresentation [FiniteDimensional k V]
    (A : GeneralLinearGroup k V) :
    iSupIndep fun μ : k ↦ (genEigenspaceSubrepresentation A μ).toSubmodule := by
  simp only [genEigenspaceSubrepresentation_toSubmodule,
    genEigenspaceSubmodule_eq_maxGenEigenspace]
  exact Module.End.independent_maxGenEigenspace (A : Module.End k V)

/-- Over an algebraically closed field $k$, the supremum of the generalized eigenspace
subrepresentations $V_\lambda = \ker\bigl((A - \lambda I)^n\bigr)$ spans the entire state space $V$.
-/
theorem iSup_genEigenspaceSubrepresentation_eq_top [IsAlgClosed k] [FiniteDimensional k V]
    (A : GeneralLinearGroup k V) :
    (⨆ μ : k, (genEigenspaceSubrepresentation A μ).toSubmodule) = ⊤ := by
  simp only [genEigenspaceSubrepresentation_toSubmodule,
    genEigenspaceSubmodule_eq_maxGenEigenspace]
  exact Module.End.iSup_maxGenEigenspace_eq_top (A : Module.End k V)

/-- Proposition 5 (Subsection IV-A): over an algebraically closed field $k$ (in particular of
characteristic zero, such as $k = \mathbb{C}$), the discrete-time representation $(V, \rho)$
decomposes as the internal direct sum $V = \bigoplus_{\lambda \in \sigma(A)} V_\lambda$ of the
generalized eigenspace invariant subrepresentations $V_\lambda = \ker\bigl((A - \lambda I)^n\bigr)$
indexed by the distinct eigenvalues of $A$. -/
theorem isInternal_genEigenspaceSubrepresentation [IsAlgClosed k] [FiniteDimensional k V]
    [DecidableEq k] (A : GeneralLinearGroup k V) :
    DirectSum.IsInternal fun μ : Module.End.Eigenvalues (A : Module.End k V) ↦
      (genEigenspaceSubrepresentation A μ.1).toSubmodule := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨(iSupIndep_genEigenspaceSubrepresentation A).comp Subtype.val_injective, ?_⟩
  rw [← iSup_genEigenspaceSubrepresentation_eq_top A]
  refine le_antisymm (iSup_le fun μ ↦ le_iSup_of_le μ.1 le_rfl) (iSup_le fun μ ↦ ?_)
  by_cases hμ : Module.End.HasEigenvalue (A : Module.End k V) μ
  · exact le_iSup_of_le ⟨μ, hμ⟩ le_rfl
  · have hbot : (genEigenspaceSubrepresentation A μ).toSubmodule = ⊥ := by
      rw [genEigenspaceSubrepresentation_toSubmodule, genEigenspaceSubmodule_eq_maxGenEigenspace]
      have hnot : ¬ Module.End.HasUnifEigenvalue (A : Module.End k V) μ ⊤ := by
        rwa [Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (ENat.natCast_lt_top 0)]
      exact not_ne_iff.mp hnot
    rw [hbot]
    exact bot_le

end AlgebraicallyClosed

/-! ### Subsection IV-B: Non-Algebraically Closed Fields & Primary Decomposition (Proposition 6) -/

section PrimaryDecomposition

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

private lemma commute_aeval_right {B C : Module.End k V} (hBC : Commute B C) (q : k[X]) :
    Commute B (aeval C q) := by
  refine Polynomial.induction_on' q (fun p₁ p₂ h₁ h₂ ↦ by rw [map_add]; exact h₁.add_right h₂) ?_
  intro n c
  rw [aeval_monomial, ← Algebra.smul_def]
  exact (hBC.pow_right n).smul_right c

/-- For an invertible operator $A \in \mathrm{GL}_k(V)$, a polynomial $p \in k[X]$, and an exponent
$e \in \mathbb{N}$, the primary subspace $V_{p, e} = \ker\bigl(p(A)^e\bigr)$ (Equation (16),
`main.tex:415–417`). -/
noncomputable def primarySubmodule (A : GeneralLinearGroup k V) (p : k[X]) (e : ℕ) :
    Submodule k V :=
  LinearMap.ker (aeval (A : Module.End k V) (p ^ e))

theorem primarySubmodule_def (A : GeneralLinearGroup k V) (p : k[X]) (e : ℕ) :
    primarySubmodule A p e = LinearMap.ker (aeval (A : Module.End k V) (p ^ e)) := rfl

@[simp, grind =]
theorem mem_primarySubmodule_iff (A : GeneralLinearGroup k V) (p : k[X]) (e : ℕ) (v : V) :
    v ∈ primarySubmodule A p e ↔ ((aeval (A : Module.End k V) p) ^ e) v = 0 := by
  rw [primarySubmodule_def, map_pow, LinearMap.mem_ker]

/-- Equation (18) (`main.tex:430–432`) in the proof of Proposition 6: since $A$ commutes with every
polynomial in $A$, $p(A)^e (A v) = A (p(A)^e v)$, so $v \in \ker(p(A)^e)$ implies
$A v \in \ker(p(A)^e)$. -/
theorem apply_mem_primarySubmodule (A : GeneralLinearGroup k V) (p : k[X]) (e : ℕ) {v : V}
    (hv : v ∈ primarySubmodule A p e) :
    (A : V →ₗ[k] V) v ∈ primarySubmodule A p e := by
  rw [primarySubmodule_def, LinearMap.mem_ker] at hv ⊢
  have hcomm : Commute (A : Module.End k V) (aeval (A : Module.End k V) (p ^ e)) :=
    commute_aeval_right (Commute.refl (A : Module.End k V)) (p ^ e)
  change (aeval (A : Module.End k V) (p ^ e) * (A : Module.End k V)) v = 0
  rw [← hcomm.eq, mul_apply_eq_comp, hv, map_zero]

/-- Each primary subspace $V_{p, e} = \ker\bigl(p(A)^e\bigr)$ is invariant under $\rho(t) = A^t$ for
every $t \in \mathbb{Z}$. -/
theorem intTimeRepresentation_mem_primarySubmodule (A : GeneralLinearGroup k V) (p : k[X]) (e : ℕ)
    (t : Multiplicative ℤ) {v : V} (hv : v ∈ primarySubmodule A p e) :
    intTimeRepresentation A t v ∈ primarySubmodule A p e := by
  rw [primarySubmodule_def, LinearMap.mem_ker] at hv ⊢
  have hcomm_A : Commute ((A ^ Multiplicative.toAdd t : GeneralLinearGroup k V) : Module.End k V)
      (A : Module.End k V) := by
    change ((A ^ Multiplicative.toAdd t * A : GeneralLinearGroup k V) : Module.End k V) =
      ((A * A ^ Multiplicative.toAdd t : GeneralLinearGroup k V) : Module.End k V)
    rw [← _root_.zpow_add_one, ← _root_.zpow_one_add, add_comm]
  have hcomm : Commute ((A ^ Multiplicative.toAdd t : GeneralLinearGroup k V) : Module.End k V)
      (aeval (A : Module.End k V) (p ^ e)) :=
    commute_aeval_right hcomm_A (p ^ e)
  change (aeval (A : Module.End k V) (p ^ e) *
    ((A ^ Multiplicative.toAdd t : GeneralLinearGroup k V) : Module.End k V)) v = 0
  rw [← hcomm.eq, mul_apply_eq_comp, hv, map_zero]

/-- The primary subspace $V_{p, e} = \ker\bigl(p(A)^e\bigr)$ packaged as an invariant
`Subrepresentation` of the discrete-time representation $\rho(t) = A^t$. -/
noncomputable def primarySubrepresentation (A : GeneralLinearGroup k V) (p : k[X]) (e : ℕ) :
    Subrepresentation (intTimeRepresentation A) where
  toSubmodule := primarySubmodule A p e
  apply_mem_toSubmodule t _ hv := intTimeRepresentation_mem_primarySubmodule A p e t hv

@[simp, grind =]
theorem primarySubrepresentation_toSubmodule (A : GeneralLinearGroup k V) (p : k[X]) (e : ℕ) :
    (primarySubrepresentation A p e).toSubmodule = primarySubmodule A p e := rfl

end PrimaryDecomposition

section FieldPrimaryDecomposition

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Counterexample to the literal displayed Equation (19) (`main.tex:439–441`) in the proof of
Proposition 6 when $r = 1$: if $p \in k[X]$ is irreducible and $e \ge 1$, there is no polynomial
$q \in k[X]$ satisfying $q(X) p(X)^e = 1$. The sharp repair uses the complementary products
$\prod_{j \neq i} p_j(X)^{e_j}$ in `exists_bezout_sum_aeval_pow_eq_one`. -/
theorem not_exists_bezout_single_irreducible_factor {p : k[X]} (hp : Irreducible p)
    {e : ℕ} (he : 1 ≤ e) : ¬ ∃ q : k[X], q * p ^ e = 1 := by
  rintro ⟨q, hq⟩
  have hunit : IsUnit (p ^ e) := isUnit_iff_exists_inv'.mpr ⟨q, hq⟩
  have hpunit : IsUnit p := by
    have : p ∣ p ^ e := dvd_pow_self p (by omega)
    exact isUnit_of_dvd_unit this hunit
  exact hp.not_isUnit hpunit

/-- Concrete instantiation of the `r = 1` counterexample to Equation (19) (`main.tex:439–441`): for
the invertible real operator $A = I \in \mathrm{GL}_{\mathbb{R}}(\mathbb{R})$, the minimal
polynomial is the single irreducible factor $m_A(X) = X - 1$ ($r = 1, e_1 = 1$), and no polynomial
$q_1 \in \mathbb{R}[X]$ satisfies $q_1(X) (X - 1) = 1$. -/
theorem not_exists_bezout_single_factor_id_matrix :
    minpoly ℝ ((1 : GeneralLinearGroup ℝ ℝ) : Module.End ℝ ℝ) = X - 1 ∧
      Irreducible (X - 1 : ℝ[X]) ∧
      ¬ ∃ q : ℝ[X], q * (X - 1) ^ 1 = 1 := by
  have hirr : Irreducible (X - 1 : ℝ[X]) := by
    simpa using Polynomial.irreducible_X_sub_C (1 : ℝ)
  refine ⟨?_, hirr, not_exists_bezout_single_irreducible_factor hirr le_rfl⟩
  have h1 : ((1 : GeneralLinearGroup ℝ ℝ) : Module.End ℝ ℝ) = algebraMap ℝ (Module.End ℝ ℝ) 1 := by
    simp
  rw [h1, minpoly.algebraMap_eq (RingHom.injective (algebraMap ℝ (Module.End ℝ ℝ)))]
  simp [minpoly.eq_X_sub_C']

/-- Complementary-product Bézout identity repairing Equations (19)–(20) (`main.tex:439–445`) in the
proof of Proposition 6: for any nonempty finite family of pairwise distinct monic irreducible
polynomials $(p_i)_{i \in s}$ over $k$, there exist polynomials $(q_i)_{i \in s}$ such that
$\sum_{i \in s} q_i(t) \prod_{j \in s \setminus \{i\}} p_j(t)^{e_j} = 1$, and evaluating at $A$
gives $\sum_{i \in s} q_i(A) \bigl(\prod_{j \in s \setminus \{i\}} p_j^{e_j}\bigr)(A) = I$. -/
theorem exists_bezout_sum_aeval_pow_eq_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (hnonempty : s.Nonempty) (p : ι → k[X]) (e : ι → ℕ)
    (hmonic : ∀ i ∈ s, (p i).Monic) (hirr : ∀ i ∈ s, Irreducible (p i))
    (hinj : Set.InjOn p s) (A : GeneralLinearGroup k V) :
    ∃ q : ι → k[X],
      (∑ i ∈ s, q i * ∏ j ∈ s.erase i, p j ^ e j) = 1 ∧
      (∑ i ∈ s, aeval (A : Module.End k V) (q i) *
        aeval (A : Module.End k V) (∏ j ∈ s.erase i, p j ^ e j)) = 1 := by
  have hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (p i ^ e i) (p j ^ e j) :=
    fun i hi j hj hij ↦ PaperLib.Polynomial.isCoprime_pow_of_monic_irreducible_ne
      (hmonic i hi) (hirr i hi) (hmonic j hj) (hirr j hj) (hinj.ne hi hj hij) (e i) (e j)
  have hBezout : ∃ q : ι → k[X], (∑ i ∈ s, q i * ∏ j ∈ s.erase i, p j ^ e j) = 1 := by
    revert hnonempty hmonic hirr hinj hcop
    refine Finset.induction_on s (fun h ↦ (Finset.not_nonempty_empty h).elim) ?_
    intro a t hat ih _ hmonic hirr hinj hcop
    by_cases ht : t.Nonempty
    · obtain ⟨q₀, hq₀⟩ := ih ht (fun i hi ↦ hmonic i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hirr i (Finset.mem_insert_of_mem hi))
        (hinj.mono (Finset.subset_insert a t))
        (fun i hi j hj hij ↦ hcop i (Finset.mem_insert_of_mem hi)
          j (Finset.mem_insert_of_mem hj) hij)
      have hcop_a : IsCoprime (p a ^ e a) (∏ j ∈ t, p j ^ e j) :=
        IsCoprime.prod_right fun j hj ↦ hcop a (Finset.mem_insert_self a t)
          j (Finset.mem_insert_of_mem hj) (fun h ↦ hat (h ▸ hj))
      obtain ⟨u, v, huv⟩ := hcop_a
      refine ⟨fun i ↦ if i = a then v else u * q₀ i, ?_⟩
      rw [Finset.sum_insert hat]
      dsimp only
      rw [ite_eq_left rfl, Finset.erase_insert hat]
      have hsum : (∑ x ∈ t, (if x = a then v else u * q₀ x) *
          ∏ j ∈ (insert a t).erase x, p j ^ e j) =
          u * p a ^ e a * ∑ x ∈ t, q₀ x * ∏ j ∈ t.erase x, p j ^ e j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxa : x ≠ a := fun h ↦ hat (h ▸ hx)
        have ha_not_mem : a ∉ t.erase x := fun h ↦ hat (Finset.mem_of_mem_erase h)
        rw [ite_eq_right hxa, Finset.erase_insert_of_ne hxa.symm, Finset.prod_insert ha_not_mem]
        ring
      rw [hsum, hq₀, mul_one, ← huv]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      refine ⟨fun _ ↦ 1, ?_⟩
      simp
  obtain ⟨q, hq⟩ := hBezout
  refine ⟨q, hq, ?_⟩
  have heval := congrArg (aeval (A : Module.End k V)) hq
  simpa only [map_sum, map_mul, map_one] using heval

/-- In the complementary-product Bézout partition of unity, each summand
$q_i(A) \bigl(\prod_{j \in s \setminus \{i\}} p_j^{e_j}\bigr)(A) v$ lies in the primary subspace
$V_i = \ker\bigl(p_i(A)^{e_i}\bigr)$ whenever $m_A \mid \prod_{j \in s} p_j^{e_j}$. -/
theorem aeval_complementary_prod_mem_primarySubmodule {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι → k[X]) (e : ι → ℕ) (A : GeneralLinearGroup k V)
    (hmin : minpoly k (A : Module.End k V) ∣ ∏ j ∈ s, p j ^ e j)
    (q : ι → k[X]) {i : ι} (hi : i ∈ s) (v : V) :
    (aeval (A : Module.End k V) (q i) *
      aeval (A : Module.End k V) (∏ j ∈ s.erase i, p j ^ e j)) v ∈
      primarySubmodule A (p i) (e i) := by
  rw [primarySubmodule_def, LinearMap.mem_ker]
  have hprod : p i ^ e i * (q i * ∏ j ∈ s.erase i, p j ^ e j) =
      q i * ∏ j ∈ s, p j ^ e j := by
    rw [← Finset.mul_prod_erase s (fun j ↦ p j ^ e j) hi]
    ring
  have hzero : aeval (A : Module.End k V) (∏ j ∈ s, p j ^ e j) = 0 := by
    rcases hmin with ⟨r, hr⟩
    rw [hr, map_mul, minpoly.aeval, zero_mul]
  change (aeval (A : Module.End k V) (p i ^ e i) *
    (aeval (A : Module.End k V) (q i) *
      aeval (A : Module.End k V) (∏ j ∈ s.erase i, p j ^ e j))) v = 0
  rw [← map_mul, ← map_mul, hprod, map_mul, hzero, mul_zero, LinearMap.zero_apply]

/-- Proposition 6 (part 1 — spanning): if the minimal polynomial $m_A$ of $A \in \mathrm{GL}_k(V)$
divides (or equals) $\prod_{i \in s} p_i^{e_i}$ where $(p_i)_{i \in s}$ are distinct monic
irreducible polynomials over $k$, then the invariant subrepresentations
$V_i = \ker\bigl(p_i(A)^{e_i}\bigr)$ span $V$: $V = \sum_{i \in s} V_i$. -/
theorem iSup_primarySubrepresentation_eq_top {ι : Type*} (s : Finset ι) (p : ι → k[X])
    (e : ι → ℕ) (hmonic : ∀ i ∈ s, (p i).Monic) (hirr : ∀ i ∈ s, Irreducible (p i))
    (hinj : Set.InjOn p s) (A : GeneralLinearGroup k V)
    (hmin : minpoly k (A : Module.End k V) ∣ ∏ i ∈ s, p i ^ e i) :
    (⨆ i ∈ s, (primarySubrepresentation A (p i) (e i)).toSubmodule) = ⊤ := by
  have hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (p i ^ e i) (p j ^ e j) :=
    fun i hi j hj hij ↦ PaperLib.Polynomial.isCoprime_pow_of_monic_irreducible_ne
      (hmonic i hi) (hirr i hi) (hmonic j hj) (hirr j hj) (hinj.ne hi hj hij) (e i) (e j)
  have hker := Module.End.ker_aeval_prod_eq_biSup_of_pairwise_isCoprime (A : Module.End k V) s
    (fun i ↦ p i ^ e i) hcop
  have hzero : aeval (A : Module.End k V) (∏ i ∈ s, p i ^ e i) = 0 := by
    rcases hmin with ⟨q, hq⟩
    rw [hq, map_mul, minpoly.aeval, zero_mul]
  rw [hzero, LinearMap.ker_zero] at hker
  exact hker.symm

/-- Proposition 6 (part 2 — independence): for pairwise distinct monic irreducible polynomials
$(p_i)_{i \in s}$, the primary invariant subrepresentations $V_i = \ker\bigl(p_i(A)^{e_i}\bigr)$
are supremum-independent. -/
theorem supIndep_primarySubrepresentation {ι : Type*} (s : Finset ι) (p : ι → k[X]) (e : ι → ℕ)
    (hmonic : ∀ i ∈ s, (p i).Monic) (hirr : ∀ i ∈ s, Irreducible (p i))
    (hinj : Set.InjOn p s) (A : GeneralLinearGroup k V) :
    s.SupIndep fun i ↦ (primarySubrepresentation A (p i) (e i)).toSubmodule := by
  have hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (p i ^ e i) (p j ^ e j) :=
    fun i hi j hj hij ↦ PaperLib.Polynomial.isCoprime_pow_of_monic_irreducible_ne
      (hmonic i hi) (hirr i hi) (hmonic j hj) (hirr j hj) (hinj.ne hi hj hij) (e i) (e j)
  exact Module.End.supIndep_ker_aeval_of_pairwise_isCoprime (A : Module.End k V) s
    (fun i ↦ p i ^ e i) hcop

/-- Proposition 6 (Subsection IV-B — internal direct sum decomposition): given a factorization
$m_A(t) = \prod_{i \in s} p_i(t)^{e_i}$ of the minimal polynomial of $A \in \mathrm{GL}_k(V)$ into
powers of distinct monic irreducible polynomials over $k$, the discrete-time representation
$(V, \rho)$ decomposes as the internal direct sum
$V = \bigoplus_{i \in s} V_i$ of the invariant subrepresentations
$V_i = \ker\bigl(p_i(A)^{e_i}\bigr)$. -/
theorem isInternal_primarySubrepresentation {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι → k[X]) (e : ι → ℕ) (hmonic : ∀ i ∈ s, (p i).Monic)
    (hirr : ∀ i ∈ s, Irreducible (p i)) (hinj : Set.InjOn p s) (A : GeneralLinearGroup k V)
    (hmin : minpoly k (A : Module.End k V) ∣ ∏ i ∈ s, p i ^ e i) :
    DirectSum.IsInternal fun i : s ↦
      (primarySubrepresentation A (p i.1) (e i.1)).toSubmodule := by
  have hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (p i ^ e i) (p j ^ e j) :=
    fun i hi j hj hij ↦ PaperLib.Polynomial.isCoprime_pow_of_monic_irreducible_ne
      (hmonic i hi) (hirr i hi) (hmonic j hj) (hirr j hj) (hinj.ne hi hj hij) (e i) (e j)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨Module.End.iSupIndep_ker_aeval_of_pairwise_isCoprime (A : Module.End k V) s
    (fun i ↦ p i ^ e i) hcop, ?_⟩
  rw [iSup_subtype, iSup_primarySubrepresentation_eq_top s p e hmonic hirr hinj A hmin]

/-- Explicit $k$-linear equivalence $V \simeq_k \prod_{i \in s} V_i$ realizing the primary
decomposition $V = \bigoplus_{i \in s} V_i$ of Proposition 6. -/
noncomputable def primaryDecompEquivPi {ι : Type*} (s : Finset ι) (p : ι → k[X]) (e : ι → ℕ)
    (hmonic : ∀ i ∈ s, (p i).Monic) (hirr : ∀ i ∈ s, Irreducible (p i))
    (hinj : Set.InjOn p s) (A : GeneralLinearGroup k V)
    (hmin : minpoly k (A : Module.End k V) ∣ ∏ i ∈ s, p i ^ e i) :
    V ≃ₗ[k] ∀ i : s, (primarySubrepresentation A (p i.1) (e i.1)).toSubmodule := by
  have hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (p i ^ e i) (p j ^ e j) :=
    fun i hi j hj hij ↦ PaperLib.Polynomial.isCoprime_pow_of_monic_irreducible_ne
      (hmonic i hi) (hirr i hi) (hmonic j hj) (hirr j hj) (hinj.ne hi hj hij) (e i) (e j)
  have htop : LinearMap.ker (aeval (A : Module.End k V) (∏ i ∈ s, p i ^ e i)) = ⊤ := by
    rcases hmin with ⟨q, hq⟩
    rw [hq, map_mul, minpoly.aeval, zero_mul, LinearMap.ker_zero]
  exact LinearEquiv.ofTop _ htop |>.symm.trans
    (Module.End.kerAevalProdEquivPi (A : Module.End k V) s (fun i ↦ p i ^ e i) hcop)

/-- Finite index type of the distinct monic irreducible factors of `minpoly k (A : Module.End k V)`.
-/
def MinpolyFactors (A : GeneralLinearGroup k V) : Type _ :=
  (minpoly k (A : Module.End k V)).Factors

noncomputable instance instDecidableEqMinpolyFactors (A : GeneralLinearGroup k V) :
    DecidableEq (MinpolyFactors A) :=
  Classical.decEq (MinpolyFactors A)

noncomputable instance instFintypeMinpolyFactors [FiniteDimensional k V]
    (A : GeneralLinearGroup k V) : Fintype (MinpolyFactors A) :=
  have _ : Finite (MinpolyFactors A) :=
    Polynomial.Factors.finite (minpoly.ne_zero (LinearMap.isIntegral (A : Module.End k V)))
  Fintype.ofFinite (MinpolyFactors A)

/-- Multiplicity $e_p \ge 1$ of an irreducible factor $p$ in the minimal polynomial $m_A$. -/
noncomputable def minpolyFactorExponent (A : GeneralLinearGroup k V) (p : MinpolyFactors A) : ℕ :=
  by
    classical
    exact (UniqueFactorizationMonoid.normalizedFactors (minpoly k (A : Module.End k V))).count p.1

/-- Canonical primary invariant subrepresentation $V_p = \ker\bigl(p(A)^{e_p}\bigr)$ associated to
each irreducible factor $p$ of `minpoly k A`. -/
noncomputable def canonicalPrimarySubrepresentation (A : GeneralLinearGroup k V)
    (p : MinpolyFactors A) : Subrepresentation (intTimeRepresentation A) :=
  primarySubrepresentation A p.1 (minpolyFactorExponent A p)

@[simp, grind =]
theorem canonicalPrimarySubrepresentation_toSubmodule (A : GeneralLinearGroup k V)
    (p : MinpolyFactors A) :
    (canonicalPrimarySubrepresentation A p).toSubmodule =
      primarySubmodule A p.1 (minpolyFactorExponent A p) := rfl

/-- Parameter-free form of Proposition 6: on any finite-dimensional $k$-vector space $V$, the
discrete-time representation $(V, \rho)$ decomposes as the internal direct sum of its canonical
primary invariant subrepresentations indexed by the irreducible factors of $m_A$. -/
theorem isInternal_canonicalPrimarySubrepresentation [FiniteDimensional k V]
    (A : GeneralLinearGroup k V) :
    DirectSum.IsInternal fun p : MinpolyFactors A ↦
      (canonicalPrimarySubrepresentation A p).toSubmodule := by
  classical
  have hmonic_min : (minpoly k (A : Module.End k V)).Monic :=
    minpoly.monic (LinearMap.isIntegral (A : Module.End k V))
  have hprod : (∏ p : MinpolyFactors A, p.1 ^ minpolyFactorExponent A p) =
      minpoly k (A : Module.End k V) := by
    let nf := UniqueFactorizationMonoid.normalizedFactors (minpoly k (A : Module.End k V))
    have hbij : (∏ p : MinpolyFactors A, p.1 ^ nf.count p.1) =
        ∏ q ∈ nf.toFinset, q ^ nf.count q := by
      refine Finset.prod_bij (fun (p : MinpolyFactors A) _ ↦ p.1)
        (fun p _ ↦ Multiset.mem_toFinset.mpr
          ((Polynomial.mem_normalizedFactors_iff hmonic_min.ne_zero).mpr p.2))
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun q hq ↦ ⟨⟨q, (Polynomial.mem_normalizedFactors_iff hmonic_min.ne_zero).mp
          (Multiset.mem_toFinset.mp hq)⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hexp : ∀ p : MinpolyFactors A, minpolyFactorExponent A p = nf.count p.1 := fun p ↦ by
      simp [minpolyFactorExponent, nf]
    simp_rw [hexp]
    rw [hbij, ← Finset.prod_multiset_count]
    simpa [hmonic_min.leadingCoeff] using
      Polynomial.leadingCoeff_mul_prod_normalizedFactors (minpoly k (A : Module.End k V))
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_iff_supIndep_univ.mpr
    (supIndep_primarySubrepresentation (Finset.univ : Finset (MinpolyFactors A))
      (fun p ↦ p.1) (minpolyFactorExponent A)
      (fun p _ ↦ p.2.2.1) (fun p _ ↦ p.2.1)
      (fun _ _ _ _ h ↦ Subtype.ext h) A), ?_⟩
  simpa using iSup_primarySubrepresentation_eq_top (Finset.univ : Finset (MinpolyFactors A))
    (fun p ↦ p.1) (minpolyFactorExponent A)
    (fun p _ ↦ p.2.2.1) (fun p _ ↦ p.2.1)
    (fun _ _ _ _ h ↦ Subtype.ext h) A (by rw [hprod])

end FieldPrimaryDecomposition

/-! ### Subsection IV-C: Real and Complex Linear Systems (Lemma 7 and Lemma 8) -/

section RealPrimaryDecomposition

/-- Every irreducible polynomial over $\mathbb{R}$ is either linear ($\deg = 1$) or irreducible
quadratic ($\deg = 2$). -/
theorem real_irreducible_natDegree_eq_one_or_two {p : ℝ[X]} (hp : Irreducible p) :
    p.natDegree = 1 ∨ p.natDegree = 2 := by
  have hpos : 0 < p.natDegree := hp.natDegree_pos
  have hle : p.natDegree ≤ 2 := hp.natDegree_le_two
  omega

/-- Every irreducible factor of the minimal polynomial of an invertible real operator
$A \in \mathrm{GL}_{\mathbb{R}}(V)$ is either a real linear factor ($\deg = 1$) or an irreducible
quadratic factor ($\deg = 2$). -/
theorem real_minpoly_factor_natDegree_eq_one_or_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : GeneralLinearGroup ℝ V) (p : MinpolyFactors A) :
    p.1.natDegree = 1 ∨ p.1.natDegree = 2 :=
  real_irreducible_natDegree_eq_one_or_two p.2.1

/-- Lemma 7 (Subsection IV-C): for any $A \in \mathrm{GL}_{\mathbb{R}}(V)$ on a finite-dimensional
real vector space $V$ (in particular $V = \mathbb{R}^n$), the discrete-time representation
$(V, \rho)$ decomposes as the internal direct sum of its primary invariant subrepresentations
$V_p = \ker\bigl(p(A)^{e_p}\bigr)$, where each irreducible factor $p$ of the minimal polynomial of
$A$ is either a real linear factor ($\deg p = 1$) or an irreducible quadratic factor
($\deg p = 2$). -/
theorem real_primary_decomposition_linear_or_quadratic {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A : GeneralLinearGroup ℝ V) :
    DirectSum.IsInternal (fun p : MinpolyFactors A ↦
      (canonicalPrimarySubrepresentation A p).toSubmodule) ∧
    ∀ p : MinpolyFactors A, p.1.natDegree = 1 ∨ p.1.natDegree = 2 :=
  ⟨isInternal_canonicalPrimarySubrepresentation A, real_minpoly_factor_natDegree_eq_one_or_two A⟩

end RealPrimaryDecomposition

section RealPlanarConjugateEigenvalues

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The $2 \times 2$ real planar rotation-scaling matrix
$\begin{bmatrix} a & b \\ -b & a \end{bmatrix}$ associated with a complex conjugate eigenvalue pair
$a \pm i b$ (Equation (23) in Lemma 8, `main.tex:502–508`). -/
def planarRotationMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => a
    | ⟨0, _⟩, ⟨1, _⟩ => b
    | ⟨1, _⟩, ⟨0, _⟩ => -b
    | ⟨1, _⟩, ⟨1, _⟩ => a

@[simp, grind =]
theorem planarRotationMatrix_zero_zero (a b : ℝ) : planarRotationMatrix a b 0 0 = a := rfl

@[simp, grind =]
theorem planarRotationMatrix_zero_one (a b : ℝ) : planarRotationMatrix a b 0 1 = b := rfl

@[simp, grind =]
theorem planarRotationMatrix_one_zero (a b : ℝ) : planarRotationMatrix a b 1 0 = -b := rfl

@[simp, grind =]
theorem planarRotationMatrix_one_one (a b : ℝ) : planarRotationMatrix a b 1 1 = a := rfl

/-- Complexified eigenvalue equation (Equations (24)–(25) in Lemma 8, `main.tex:514–520`): for a
real linear operator $A$ on $\mathbb{R}^n$ and a complex vector $v = u + i w \in \mathbb{C}^n$ with
real part $u \in \mathbb{R}^n$ and imaginary part $w \in \mathbb{R}^n$, the complex eigenvalue
equation $A_{\mathbb{C}} v = (a + i b) v$ holds if and only if $A u = a u - b w$ and
$A w = b u + a w$. -/
theorem real_imag_eigenvector_eq_of_complex_eigenvalue {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (a b : ℝ) (u w : n → ℝ) :
    (A.map (algebraMap ℝ ℂ)).mulVec (fun j ↦ (u j : ℂ) + Complex.I * (w j : ℂ)) =
      ((a : ℂ) + Complex.I * (b : ℂ)) • (fun j ↦ (u j : ℂ) + Complex.I * (w j : ℂ)) ↔
      A.mulVec u = a • u - b • w ∧ A.mulVec w = b • u + a • w := by
  have halg : (algebraMap ℝ ℂ : ℝ → ℂ) = Complex.ofReal := rfl
  have hre : ∀ x y : ℝ, ((x : ℂ) + Complex.I * (y : ℂ)).re = x := by simp
  have him : ∀ x y : ℝ, ((x : ℂ) + Complex.I * (y : ℂ)).im = y := by simp
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hi := congrArg Complex.re (congrFun h i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, halg,
        Complex.re_sum, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.mul_re,
        hre, him, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hi ⊢
      linarith
    · have hi := congrArg Complex.im (congrFun h i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, halg,
        Complex.im_sum, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.mul_im,
        hre, him, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hi ⊢
      linarith
  · rintro ⟨hu, hw⟩
    ext i
    have hui := congrFun hu i; have hwi := congrFun hw i
    apply Complex.ext
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, halg,
        Complex.re_sum, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.mul_re,
        hre, him, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hui ⊢
      linarith
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, halg,
        Complex.im_sum, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.mul_im,
        hre, him, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hwi ⊢
      linarith

/-- If $u, w \in V$ (not both zero) satisfy $A u = a u - b w$ and $A w = b u + a w$ with $b \neq 0$,
then the two-element family $![u, w] : \mathrm{Fin}\,2 \to V$ is linearly independent over
$\mathbb{R}$. -/
theorem linearIndependent_of_real_imag_eigenvector (A : Module.End ℝ V) {a b : ℝ} (hb : b ≠ 0)
    {u w : V} (hnot0 : u ≠ 0 ∨ w ≠ 0) (hu : A u = a • u - b • w) (hw : A w = b • u + a • w) :
    LinearIndependent ℝ ![u, w] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc; rw [Fin.sum_univ_two] at hc; change c 0 • u + c 1 • w = 0 at hc
  have hAc : A (c 0 • u + c 1 • w) = 0 := by rw [hc, map_zero]
  rw [map_add, map_smul, map_smul, hu, hw] at hAc
  have hcomb : a • (c 0 • u + c 1 • w) + b • (c 1 • u - c 0 • w) = 0 := by
    calc a • (c 0 • u + c 1 • w) + b • (c 1 • u - c 0 • w)
        = c 0 • (a • u - b • w) + c 1 • (b • u + a • w) := by module
      _ = 0 := hAc
  rw [hc, smul_zero, zero_add, smul_eq_zero] at hcomb
  have hc2 : c 1 • u - c 0 • w = 0 := hcomb.resolve_left hb
  have hsq_u : (c 0 ^ 2 + c 1 ^ 2) • u = 0 := by
    calc (c 0 ^ 2 + c 1 ^ 2) • u
        = c 0 • (c 0 • u + c 1 • w) + c 1 • (c 1 • u - c 0 • w) := by module
      _ = 0 := by rw [hc, hc2, smul_zero, smul_zero, add_zero]
  have hsq_w : (c 0 ^ 2 + c 1 ^ 2) • w = 0 := by
    calc (c 0 ^ 2 + c 1 ^ 2) • w
        = c 1 • (c 0 • u + c 1 • w) - c 0 • (c 1 • u - c 0 • w) := by module
      _ = 0 := by rw [hc, hc2, smul_zero, smul_zero, sub_self]
  have hsq0 : c 0 ^ 2 + c 1 ^ 2 = 0 := by
    rcases hnot0 with hu0 | hw0
    · exact (smul_eq_zero.mp hsq_u).resolve_right hu0
    · exact (smul_eq_zero.mp hsq_w).resolve_right hw0
  have hc0 : c 0 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
  have hc1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
  intro i; fin_cases i
  · exact hc0
  · exact hc1

/-- For $u, w \in V$ satisfying $A u = a u - b w$ and $A w = b u + a w$, the plane
$W = \mathrm{span}_{\mathbb{R}}\{u, w\}$ is invariant under $A$ and under $A^{-1}$ (hence under the
entire $\mathbb{Z}$-representation $\rho(t) = A^t$). -/
noncomputable def planarSubrepresentation (A : GeneralLinearGroup ℝ V) {a b : ℝ} {u w : V}
    (hu : (A : V →ₗ[ℝ] V) u = a • u - b • w) (hw : (A : V →ₗ[ℝ] V) w = b • u + a • w) :
    Subrepresentation (intTimeRepresentation A) :=
  let W : Submodule ℝ V := Submodule.span ℝ (Set.range ![u, w])
  have hAW : ∀ x ∈ W, (A : V →ₗ[ℝ] V) x ∈ W := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
      (fun r x _ hx ↦ by rw [map_smul]; exact W.smul_mem r hx) hx
    rintro _ ⟨i, rfl⟩
    have huW : u ∈ W := Submodule.subset_span ⟨0, rfl⟩
    have hwW : w ∈ W := Submodule.subset_span ⟨1, rfl⟩
    fin_cases i
    · change (A : V →ₗ[ℝ] V) u ∈ W
      rw [hu]
      exact W.sub_mem (W.smul_mem a huW) (W.smul_mem b hwW)
    · change (A : V →ₗ[ℝ] V) w ∈ W
      rw [hw]
      exact W.add_mem (W.smul_mem b huW) (W.smul_mem a hwW)
  have hAinvW : ∀ x ∈ W, ((A⁻¹ : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) x ∈ W := by
    by_cases hab : a ^ 2 + b ^ 2 = 0
    · have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hu0 : u = 0 := by
        have h1 : (A : V →ₗ[ℝ] V) u = 0 := by rw [hu, ha0, hb0, zero_smul, zero_smul, sub_self]
        exact (GeneralLinearGroup.toLinearEquiv A).injective (h1.trans (map_zero _).symm)
      have hw0 : w = 0 := by
        have h2 : (A : V →ₗ[ℝ] V) w = 0 := by rw [hw, ha0, hb0, zero_smul, zero_smul, add_zero]
        exact (GeneralLinearGroup.toLinearEquiv A).injective (h2.trans (map_zero _).symm)
      have hWbot : W = ⊥ := by
        rw [Submodule.span_eq_bot]
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp [hu0, hw0]
      intro x hx
      rw [hWbot, Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
    · intro x hx
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
        (fun r x _ hx ↦ by rw [map_smul]; exact W.smul_mem r hx) hx
      rintro _ ⟨i, rfl⟩
      have huW : u ∈ W := Submodule.subset_span ⟨0, rfl⟩
      have hwW : w ∈ W := Submodule.subset_span ⟨1, rfl⟩
      have hA_inv_u : ((A⁻¹ : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) u =
          (a / (a ^ 2 + b ^ 2)) • u + (b / (a ^ 2 + b ^ 2)) • w := by
        apply (GeneralLinearGroup.toLinearEquiv A).injective
        change (A : V →ₗ[ℝ] V) (((A⁻¹ : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) u) =
          (A : V →ₗ[ℝ] V) ((a / (a ^ 2 + b ^ 2)) • u + (b / (a ^ 2 + b ^ 2)) • w)
        have hleft : (A : V →ₗ[ℝ] V) (((A⁻¹ : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) u) = u := by
          change ((A * A⁻¹ : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) u = u; simp
        rw [hleft, map_add, map_smul, map_smul, hu, hw]
        have hcoef1 : a / (a ^ 2 + b ^ 2) * a + b / (a ^ 2 + b ^ 2) * b = 1 := by field_simp [hab]
        have hcoef2 : -(a / (a ^ 2 + b ^ 2) * b) + b / (a ^ 2 + b ^ 2) * a = 0 := by ring
        calc
          u = (a / (a ^ 2 + b ^ 2) * a + b / (a ^ 2 + b ^ 2) * b) • u +
              (-(a / (a ^ 2 + b ^ 2) * b) + b / (a ^ 2 + b ^ 2) * a) • w := by
            rw [hcoef1, hcoef2, one_smul, zero_smul, add_zero]
          _ = (a / (a ^ 2 + b ^ 2)) • (a • u - b • w) +
              (b / (a ^ 2 + b ^ 2)) • (b • u + a • w) := by module
      have hA_inv_w : ((A⁻¹ : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) w =
          -(b / (a ^ 2 + b ^ 2)) • u + (a / (a ^ 2 + b ^ 2)) • w := by
        apply (GeneralLinearGroup.toLinearEquiv A).injective
        change (A : V →ₗ[ℝ] V) (((A⁻¹ : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) w) =
          (A : V →ₗ[ℝ] V) (-(b / (a ^ 2 + b ^ 2)) • u + (a / (a ^ 2 + b ^ 2)) • w)
        have hleft : (A : V →ₗ[ℝ] V) (((A⁻¹ : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) w) = w := by
          change ((A * A⁻¹ : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) w = w; simp
        rw [hleft, map_add, map_smul, map_smul, hu, hw]
        have hcoef1 : -(b / (a ^ 2 + b ^ 2)) * a + a / (a ^ 2 + b ^ 2) * b = 0 := by ring
        have hcoef2 : -(-(b / (a ^ 2 + b ^ 2)) * b) + a / (a ^ 2 + b ^ 2) * a = 1 := by
          field_simp [hab]; ring
        calc
          w = (-(b / (a ^ 2 + b ^ 2)) * a + a / (a ^ 2 + b ^ 2) * b) • u +
              (-(-(b / (a ^ 2 + b ^ 2)) * b) + a / (a ^ 2 + b ^ 2) * a) • w := by
            rw [hcoef1, hcoef2, zero_smul, one_smul, zero_add]
          _ = -(b / (a ^ 2 + b ^ 2)) • (a • u - b • w) +
              (a / (a ^ 2 + b ^ 2)) • (b • u + a • w) := by module
      fin_cases i
      · change ((A⁻¹ : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) u ∈ W
        rw [hA_inv_u]; exact W.add_mem (W.smul_mem _ huW) (W.smul_mem _ hwW)
      · change ((A⁻¹ : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) w ∈ W
        rw [hA_inv_w]; exact W.add_mem (W.smul_mem _ huW) (W.smul_mem _ hwW)
  { toSubmodule := W
    apply_mem_toSubmodule := fun t x hx ↦ by
      have ht : t = Multiplicative.ofAdd (Multiplicative.toAdd t) := rfl
      rw [ht]
      generalize Multiplicative.toAdd t = n
      induction n using Int.induction_on with
      | zero => simpa using hx
      | succ k ih =>
        change ((A ^ ((k : ℤ) + 1) : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) x ∈ W
        rw [add_comm (k : ℤ) 1, zpow_add, zpow_one]; exact hAW _ ih
      | pred k ih =>
        change ((A ^ (- (k : ℤ) - 1) : GeneralLinearGroup ℝ V) : V →ₗ[ℝ] V) x ∈ W
        have hpow : (- (k : ℤ) - 1) = -1 + (- (k : ℤ)) := by omega
        rw [hpow, zpow_add, zpow_neg_one]; exact hAinvW _ ih }

/-- The canonical two-vector basis $B = (u, w)$ of `planarSubrepresentation A hu hw` when $b \neq 0$
and $(u, w) \neq (0, 0)$. -/
noncomputable def planarBasis (A : GeneralLinearGroup ℝ V) {a b : ℝ} (hb : b ≠ 0) {u w : V}
    (hnot0 : u ≠ 0 ∨ w ≠ 0) (hu : (A : V →ₗ[ℝ] V) u = a • u - b • w)
    (hw : (A : V →ₗ[ℝ] V) w = b • u + a • w) :
    Module.Basis (Fin 2) ℝ (planarSubrepresentation A hu hw).toSubmodule :=
  Module.Basis.span
    (linearIndependent_of_real_imag_eigenvector (A : Module.End ℝ V) hb hnot0 hu hw)

/-- The invariant subrepresentation $W = \mathrm{span}_{\mathbb{R}}\{u, w\}$ is two-dimensional. -/
theorem finrank_planarSubrepresentation (A : GeneralLinearGroup ℝ V) {a b : ℝ} (hb : b ≠ 0)
    {u w : V} (hnot0 : u ≠ 0 ∨ w ≠ 0) (hu : (A : V →ₗ[ℝ] V) u = a • u - b • w)
    (hw : (A : V →ₗ[ℝ] V) w = b • u + a • w) :
    Module.finrank ℝ (planarSubrepresentation A hu hw).toSubmodule = 2 := by
  rw [Module.finrank_eq_card_basis (planarBasis A hb hnot0 hu hw), Fintype.card_fin]

/-- Lemma 8 (Equation (23) in Subsection IV-C, `main.tex:502–508`): with respect to the basis
$B = (u, w)$ of the two-dimensional invariant subrepresentation
$W = \mathrm{span}_{\mathbb{R}}\{u, w\}$, the restriction $A|_W$ has matrix
$\begin{bmatrix} a & b \\ -b & a \end{bmatrix}$. -/
theorem toMatrix_planarBasis_eq_planarRotationMatrix (A : GeneralLinearGroup ℝ V) {a b : ℝ}
    (hb : b ≠ 0) {u w : V} (hnot0 : u ≠ 0 ∨ w ≠ 0) (hu : (A : V →ₗ[ℝ] V) u = a • u - b • w)
    (hw : (A : V →ₗ[ℝ] V) w = b • u + a • w) :
    let B := planarBasis A hb hnot0 hu hw
    let AW := (planarSubrepresentation A hu hw).toRepresentation (Multiplicative.ofAdd 1)
    LinearMap.toMatrix B B AW = planarRotationMatrix a b := by
  intro B AW
  have hli := linearIndependent_of_real_imag_eigenvector (A : Module.End ℝ V) hb hnot0 hu hw
  have hB0 : (B 0 : V) = u := by
    change ((Module.Basis.span hli 0 : (planarSubrepresentation A hu hw).toSubmodule) : V) = u
    rw [Module.Basis.span_apply]; rfl
  have hB1 : (B 1 : V) = w := by
    change ((Module.Basis.span hli 1 : (planarSubrepresentation A hu hw).toSubmodule) : V) = w
    rw [Module.Basis.span_apply]; rfl
  have hAW0 : AW (B 0) = a • B 0 + (-b) • B 1 := by
    apply Subtype.ext; change (A : V →ₗ[ℝ] V) (B 0 : V) = a • (B 0 : V) + (-b) • (B 1 : V)
    rw [hB0, hB1, hu, sub_eq_add_neg, neg_smul]
  have hAW1 : AW (B 1) = b • B 0 + a • B 1 := by
    apply Subtype.ext; change (A : V →ₗ[ℝ] V) (B 1 : V) = b • (B 0 : V) + a • (B 1 : V)
    rw [hB0, hB1, hw]
  ext i j; rw [LinearMap.toMatrix_apply]
  fin_cases j
  · change (B.repr (AW (B 0))) i = planarRotationMatrix a b i 0
    rw [hAW0, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
    fin_cases i <;> simp [planarRotationMatrix]
  · change (B.repr (AW (B 1))) i = planarRotationMatrix a b i 1
    rw [hAW1, map_add, map_smul, map_smul, B.repr_self, B.repr_self]
    fin_cases i <;> simp [planarRotationMatrix]

/-- For a real matrix $A \in M_n(\mathbb{R})$, complex eigenvalues come in conjugate pairs: if
$\lambda \in \mathbb{C}$ is an eigenvalue of $A_{\mathbb{C}}$, then $\overline{\lambda}$ is also
an eigenvalue of $A_{\mathbb{C}}$. -/
theorem hasEigenvalue_conj_of_real_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (A.map (algebraMap ℝ ℂ)).toLin' μ) :
    Module.End.HasEigenvalue (A.map (algebraMap ℝ ℂ)).toLin' (starRingEnd ℂ μ) := by
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  have hv_eq : (A.map (algebraMap ℝ ℂ)).mulVec v = μ • v :=
    Module.End.mem_eigenspace_iff.mp hv_mem
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun j ↦ starRingEnd ℂ (v j)) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    ext i
    have halg : (algebraMap ℝ ℂ : ℝ → ℂ) = Complex.ofReal := rfl
    have hi := congrArg (starRingEnd ℂ) (congrFun hv_eq i)
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
      Pi.smul_apply, smul_eq_mul, halg, Complex.conj_ofReal] using hi
  · intro hzero
    apply hv_ne
    ext j
    have hj := congrFun hzero j
    exact (starRingEnd ℂ).injective (by simpa using hj)

/-- Lemma 8 (Subsection IV-C — eigenvector form): given $A \in \mathrm{GL}_n(\mathbb{R})$ and a
nonzero complex eigenvector $v = u + i w \in \mathbb{C}^n$ for $a + i b$ ($b \neq 0$), there exist
a two-dimensional invariant subrepresentation $W$ of $(\mathbb{R}^n, \rho)$ and a basis $B$ of $W$
such that the matrix of $A|_W$ with respect to $B$ is
$\begin{bmatrix} a & b \\ -b & a \end{bmatrix}$. -/
theorem exists_two_dim_subrepresentation_toMatrix_eq_planarRotationMatrix {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix.GeneralLinearGroup n ℝ) {a b : ℝ} (hb : b ≠ 0) {u w : n → ℝ}
    (hnot0 : u ≠ 0 ∨ w ≠ 0)
    (heig : ((A : Matrix n n ℝ).map (algebraMap ℝ ℂ)).mulVec
      (fun j ↦ (u j : ℂ) + Complex.I * (w j : ℂ)) =
      ((a : ℂ) + Complex.I * (b : ℂ)) • (fun j ↦ (u j : ℂ) + Complex.I * (w j : ℂ))) :
    let A_gl : GeneralLinearGroup ℝ (n → ℝ) := Matrix.GeneralLinearGroup.toLin A
    ∃ (W : Subrepresentation (intTimeRepresentation A_gl))
      (B : Module.Basis (Fin 2) ℝ W.toSubmodule),
      Module.finrank ℝ W.toSubmodule = 2 ∧
      LinearMap.toMatrix B B (W.toRepresentation (Multiplicative.ofAdd 1)) =
        planarRotationMatrix a b := by
  intro A_gl
  obtain ⟨hu, hw⟩ := (real_imag_eigenvector_eq_of_complex_eigenvalue (A : Matrix n n ℝ) a b u w).mp
    heig
  have hu' : (A_gl : (n → ℝ) →ₗ[ℝ] (n → ℝ)) u = a • u - b • w := hu
  have hw' : (A_gl : (n → ℝ) →ₗ[ℝ] (n → ℝ)) w = b • u + a • w := hw
  refine ⟨planarSubrepresentation A_gl hu' hw', planarBasis A_gl hb hnot0 hu' hw',
    finrank_planarSubrepresentation A_gl hb hnot0 hu' hw',
    toMatrix_planarBasis_eq_planarRotationMatrix A_gl hb hnot0 hu' hw'⟩

/-- Lemma 8 (Subsection IV-C, `main.tex:497–509` — exact eigenvalue-hypothesis statement): let
$A \in \mathrm{GL}_n(\mathbb{R})$, and suppose $a + i b$ (hence also its conjugate $a - i b$) is a
complex eigenvalue of $A$ with $b \neq 0$. Then there exist a two-dimensional invariant
subrepresentation $W$ of $(\mathbb{R}^n, \rho)$ and a basis $B$ of $W$ such that the matrix of
$A|_W$ with respect to $B$ is $\begin{bmatrix} a & b \\ -b & a \end{bmatrix}$. -/
theorem exists_two_dim_subrepresentation_of_hasEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix.GeneralLinearGroup n ℝ) {a b : ℝ} (hb : b ≠ 0)
    (heig : Module.End.HasEigenvalue
      (((A : Matrix n n ℝ).map (algebraMap ℝ ℂ)).toLin') ((a : ℂ) + Complex.I * (b : ℂ))) :
    let A_gl : GeneralLinearGroup ℝ (n → ℝ) := Matrix.GeneralLinearGroup.toLin A
    ∃ (W : Subrepresentation (intTimeRepresentation A_gl))
      (B : Module.Basis (Fin 2) ℝ W.toSubmodule),
      Module.finrank ℝ W.toSubmodule = 2 ∧
      LinearMap.toMatrix B B (W.toRepresentation (Multiplicative.ofAdd 1)) =
        planarRotationMatrix a b := by
  obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
  let u : n → ℝ := fun j ↦ (v j).re
  let w : n → ℝ := fun j ↦ (v j).im
  have hv_eq : (fun j ↦ (u j : ℂ) + Complex.I * (w j : ℂ)) = v := by
    ext j
    simp [u, w, mul_comm Complex.I, Complex.re_add_im]
  have hnot0 : u ≠ 0 ∨ w ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hv_ne
    rw [← hv_eq, hboth.1, hboth.2]
    ext j
    simp
  have hmul : ((A : Matrix n n ℝ).map (algebraMap ℝ ℂ)).mulVec
      (fun j ↦ (u j : ℂ) + Complex.I * (w j : ℂ)) =
      ((a : ℂ) + Complex.I * (b : ℂ)) • (fun j ↦ (u j : ℂ) + Complex.I * (w j : ℂ)) := by
    rw [hv_eq]
    exact Module.End.mem_eigenspace_iff.mp hv_mem
  exact exists_two_dim_subrepresentation_toMatrix_eq_planarRotationMatrix A hb hnot0 hmul

/-- Intended-domain non-vacuity witness for Lemma 8: the $90^\circ$ rotation matrix
$R = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix} \in \mathrm{GL}_2(\mathbb{R})$ has complex
conjugate eigenvalues $\pm i$ ($a = 0, b = 1 \neq 0$), jointly satisfying all hypotheses of
`exists_two_dim_subrepresentation_of_hasEigenvalue`. -/
theorem rotation90_hasEigenvalue_I :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℝ,
      (A : Matrix (Fin 2) (Fin 2) ℝ) = planarRotationMatrix 0 1 ∧
      Module.End.HasEigenvalue
        (((A : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)).toLin')
        ((0 : ℝ) + Complex.I * (1 : ℝ)) ∧
      Module.End.HasEigenvalue
        (((A : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)).toLin')
        ((0 : ℝ) - Complex.I * (1 : ℝ)) := by
  let R := planarRotationMatrix 0 1
  have hdet : IsUnit R.det := by
    rw [Matrix.det_fin_two]
    simp [R, planarRotationMatrix]
  let A : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero R hdet.ne_zero
  have hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = R := rfl
  have hI : Module.End.HasEigenvalue ((R.map (algebraMap ℝ ℂ)).toLin')
      ((0 : ℝ) + Complex.I * (1 : ℝ)) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, Complex.I]) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      ext i
      fin_cases i <;>
        simp [R, planarRotationMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    · intro h0
      have := congrFun h0 0
      simp at this
  have hnegI := hasEigenvalue_conj_of_real_matrix R hI
  refine ⟨A, hA, hI, ?_⟩
  rw [hA]
  simpa using hnegI

end RealPlanarConjugateEigenvalues

end Papers.arxiv_2604_08940
