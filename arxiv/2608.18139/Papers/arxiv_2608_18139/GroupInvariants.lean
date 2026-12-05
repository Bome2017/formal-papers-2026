module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ComplexReflectionGroup.Monomial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Papers.arxiv_2608_18139.SymmetricSnBasic
public import Papers.arxiv_2608_18139.TransferPrinciple
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Quotient.Descent

/-!
# The Group $G(r, n)$, Ring of Invariants, Integer Basis, and Holomorphic Descent

Formalizes Section 2 (`\label{prop:invariants}`, `\label{lem:descent}`, `\label{cor:base}`) and
$E_h(x_I)$ from Section 4.1 of `arXiv:2608.18139` under standard Lean axioms.

## Main declarations

- `grnGroup`, `grnGroupWreathEquiv`, `grnGroup_finite`, `grnGroup_card`,
  `grnGroup_one_eq_permutationGroup`, `isReflectionGroup_grnGroup`: realization of
  $G(r, n) = \mu_r \wr S_n \le \mathrm{GL}_n(\mathbb{C})$ as a finite complex reflection group.
- `IsGrnStable`, `IsGrnInvariantOn`, `IsSnInvariantOn`, `grnActPoly`, `IsGrnInvariantPoly`,
  `grnInvariantSubalgebra`, `IsGrnInvariantIntPoly`, `grnInvariantIntHomogeneousSubmodule`,
  `powSubst`, `grnEsymmSubset`, `grnEsymm`, `grnNormEsymm`, `grnEsymmPart`, `grnNormEsymmPart`:
  $G(r, n)$-actions and invariant elementary/partition polynomials.
- `grnInvariantSubalgebra_eq_adjoin_grnEsymm`, `grnEsymmAlgEquiv`, `grnEsymmPart_basis_int`:
  invariant ring isomorphism and integer basis.
- `grn_free_on_distinctPowDomain`, `powVec_maps_distinctPowDomain_surjOn`,
  `exists_openPartialHomeomorph_powVec`, `analyticAt_localInverse_powVec`,
  `distinctPowQuotientHomeomorph`, `distinctPowQuotientBiholomorph`,
  `holomorphic_quotient_descent_iff`, `holomorphic_descent_distinctPowDomain`: free action,
  complex-manifold quotient biholomorphism $\Omega' / G(r, n) \xrightarrow{\sim} Y' / S_n$, and
  holomorphic descent.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`):
  - Section 2 (`\label{prop:invariants}`): `grnInvariantSubalgebra_eq_adjoin_grnEsymm`,
    `grnEsymmAlgEquiv`, `isHomogeneous_grnEsymm`.
  - Section 2 (`\label{lem:descent}`): `grn_free_on_distinctPowDomain`,
    `distinctPowQuotientHomeomorph`, `distinctPowQuotientBiholomorph`,
    `holomorphic_quotient_descent_iff`, `holomorphic_descent_distinctPowDomain`.
  - Section 2 (`\label{cor:base}`): `grnEsymmPart_basis_int`, `isHomogeneous_grnEsymmPart`.
  - Section 4.1: `grnEsymmSubset`.
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section GroupStructure

/-- The complex monomial reflection group $G(r, n) = \mu_r \wr S_n \le \mathrm{GL}_n(\mathbb{C})$.
-/
abbrev grnGroup (n r : ℕ) : Subgroup ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :=
  ComplexReflectionGroup.imprimitiveGroupG1 ℂ (Fin n) r

theorem mem_grnGroup_iff {n r : ℕ} {g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} :
    g ∈ grnGroup n r ↔ ∃ (u : Fin n → rootsOfUnity r ℂ) (σ : Equiv.Perm (Fin n)),
      ComplexReflectionGroup.monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ = g :=
  ComplexReflectionGroup.mem_imprimitiveGroupG1_iff

/-- Wreath-product group isomorphism $\mu_r(\mathbb{C}) \wr S_n \simeq^* G(r, n)$. -/
noncomputable def grnGroupWreathEquiv (n r : ℕ) :
    TauCeti.WreathProduct (rootsOfUnity r ℂ) (Fin n) ≃* grnGroup n r where
  toFun w := ComplexReflectionGroup.monomialSemidirectMulEquiv r ⟨w.left, w.right⟩
  invFun g :=
    let p := (ComplexReflectionGroup.monomialSemidirectMulEquiv r).symm g; ⟨p.left, p.right⟩
  left_inv w := let h := (ComplexReflectionGroup.monomialSemidirectMulEquiv (R := ℂ) (ι := Fin n)
    r).symm_apply_apply ⟨w.left, w.right⟩; SemidirectProduct.ext (congrArg _ h) (congrArg _ h)
  right_inv g :=
    (ComplexReflectionGroup.monomialSemidirectMulEquiv (R := ℂ) (ι := Fin n) r).apply_symm_apply g
  map_mul' _ _ := by rw [← map_mul (ComplexReflectionGroup.monomialSemidirectMulEquiv r)]; rfl
@[simp, grind =] theorem coe_grnGroupWreathEquiv_apply (n r : ℕ)
    (w : TauCeti.WreathProduct (rootsOfUnity r ℂ) (Fin n)) :
    (grnGroupWreathEquiv n r w : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) =
      ComplexReflectionGroup.monomialLinearEquiv (fun i ↦ (w.left i : ℂˣ)) w.right := rfl
theorem grnGroup_finite {n r : ℕ} (hr : 1 ≤ r) : Finite (grnGroup n r) :=
  ComplexReflectionGroup.finite_imprimitiveGroupG1 hr
/-- Cardinality formula $|G(r, n)| = r^n n!$ for $r \ge 1$. -/
theorem grnGroup_card (n r : ℕ) (hr : 1 ≤ r) : Nat.card (grnGroup n r) = r ^ n * n.factorial := by
  have : NeZero r := ⟨by omega⟩
  rw [← Nat.card_congr (grnGroupWreathEquiv n r).toEquiv, TauCeti.WreathProduct.card,
    Complex.card_rootsOfUnity r, Nat.card_fin]
/-- Specialization $G(1, n) = S_n$ inside $\mathrm{GL}_n(\mathbb{C})$. -/
theorem grnGroup_one_eq_permutationGroup (n : ℕ) :
    grnGroup n 1 = TauCeti.permutationGroup ℂ (Fin n) :=
  ComplexReflectionGroup.imprimitiveGroupG1_one_eq_permutationGroup
/-- $G(r, n)$ is generated by complex linear reflections. -/
theorem isReflectionGroup_grnGroup (n r : ℕ) : (grnGroup n r).IsReflectionGroup :=
  ComplexReflectionGroup.isReflectionGroup_imprimitiveGroupG1 r
theorem permLinearEquiv_mem_grnGroup {n r : ℕ} (σ : Equiv.Perm (Fin n)) :
    ComplexReflectionGroup.permLinearEquiv (R := ℂ) σ ∈ grnGroup n r :=
  mem_grnGroup_iff.mpr ⟨1, σ, rfl⟩
theorem coordScaleLinearEquiv_mem_grnGroup {n r : ℕ} (i : Fin n) (ζ : rootsOfUnity r ℂ) :
    ComplexReflectionGroup.coordScaleLinearEquiv i (ζ : ℂˣ) ∈ grnGroup n r := by
  classical
  refine mem_grnGroup_iff.mpr ⟨Pi.mulSingle i ζ, 1, ?_⟩
  ext v j; by_cases hj : j = i <;> simp [hj, ComplexReflectionGroup.coordScaleLinearEquiv_apply]
private lemma rootsOfUnity_coe_pow {r : ℕ} (ζ : rootsOfUnity r ℂ) : ((ζ : ℂˣ) : ℂ) ^ r = 1 := by
  rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity r (ζ : ℂˣ)).mp ζ.2, Units.val_one]

end GroupStructure

section ActionsAndInvariants

/-- Stability of $U \subseteq \mathbb{C}^n$ under $G(r, n)$. -/
def IsGrnStable {n : ℕ} (U : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∀ g ∈ grnGroup n r, ∀ x ∈ U, g x ∈ U
theorem isGrnStable_regularDomain (n r : ℕ) : IsGrnStable (regularDomain n) r := by
  intro g hg x hx i; rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩
  rw [ComplexReflectionGroup.monomialLinearEquiv_apply]
  exact mul_ne_zero (u i : ℂˣ).ne_zero (hx (σ⁻¹ i))
theorem isGrnStable_distinctPowDomain (n r : ℕ) : IsGrnStable (distinctPowDomain n r) r := by
  intro g hg x hx; refine ⟨isGrnStable_regularDomain n r g hg x hx.1, fun i j hij ↦ ?_⟩
  rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩
  simp only [ComplexReflectionGroup.monomialLinearEquiv_apply, mul_pow,
    rootsOfUnity_coe_pow, one_mul]
  exact hx.2 (σ⁻¹ i) (σ⁻¹ j) (σ⁻¹.injective.ne hij)

/-- A function $\phi : \mathbb{C}^n \to \mathbb{C}$ is $G(r, n)$-invariant on $U$ if
$\phi(g \cdot x) = \phi(x)$ for all $g \in G(r, n)$ and $x \in U$. -/
def IsGrnInvariantOn {n : ℕ} (U : Set (Fin n → ℂ)) (r : ℕ) (φ : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ g ∈ grnGroup n r, ∀ x ∈ U, φ (g x) = φ x
@[simp, grind =] theorem isGrnInvariantOn_iff {n : ℕ} {U : Set (Fin n → ℂ)} {r : ℕ}
    {φ : (Fin n → ℂ) → ℂ} :
    IsGrnInvariantOn U r φ ↔ ∀ g ∈ grnGroup n r, ∀ x ∈ U, φ (g x) = φ x := Iff.rfl
/-- Equivalence between $\phi(g \cdot x) = \phi(x)$ and $(g \cdot \phi)(x) := \phi(g^{-1} \cdot x)
= \phi(x)$ (which stays in $U$ whenever `IsGrnStable U r`). -/
theorem isGrnInvariantOn_iff_inv {n : ℕ} {U : Set (Fin n → ℂ)} {r : ℕ} {φ : (Fin n → ℂ) → ℂ} :
    IsGrnInvariantOn U r φ ↔ ∀ g ∈ grnGroup n r, ∀ x ∈ U, φ (g⁻¹ x) = φ x :=
  ⟨fun h g hg x hx ↦ h g⁻¹ (Subgroup.inv_mem _ hg) x hx,
    fun h g hg x hx ↦ by simpa using h g⁻¹ (Subgroup.inv_mem _ hg) x hx⟩

/-- A function $\eta : \mathbb{C}^n \to \mathbb{C}$ is $S_n$-invariant on $U$ if
$\eta(\sigma \cdot y) = \eta(y)$ for all $\sigma \in S_n$ and $y \in U$. -/
def IsSnInvariantOn {n : ℕ} (U : Set (Fin n → ℂ)) (η : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∀ y ∈ U, η (fun k ↦ y (σ⁻¹ k)) = η y
@[simp, grind =] theorem isSnInvariantOn_iff {n : ℕ} {U : Set (Fin n → ℂ)}
    {η : (Fin n → ℂ) → ℂ} :
    IsSnInvariantOn U η ↔ ∀ σ : Equiv.Perm (Fin n), ∀ y ∈ U, η (fun k ↦ y (σ⁻¹ k)) = η y :=
  Iff.rfl
theorem isSnInvariantOn_iff_inv {n : ℕ} {U : Set (Fin n → ℂ)} {η : (Fin n → ℂ) → ℂ} :
    IsSnInvariantOn U η ↔ ∀ σ : Equiv.Perm (Fin n), ∀ y ∈ U, η (fun k ↦ y (σ k)) = η y :=
  ⟨fun h σ y hy ↦ by simpa using h σ⁻¹ y hy, fun h σ y hy ↦ by simpa using h σ⁻¹ y hy⟩
theorem isGrnInvariantOn_one_iff_isSnInvariantOn {n : ℕ} {U : Set (Fin n → ℂ)}
    {φ : (Fin n → ℂ) → ℂ} : IsGrnInvariantOn U 1 φ ↔ IsSnInvariantOn U φ := by
  refine ⟨fun h σ x hx ↦ ?_, fun h g hg x hx ↦ ?_⟩
  · exact congr_arg φ (funext fun k ↦ ComplexReflectionGroup.permLinearEquiv_apply σ x k) ▸
      h _ (permLinearEquiv_mem_grnGroup σ) x hx
  · rw [grnGroup_one_eq_permutationGroup, TauCeti.mem_permutationGroup] at hg
    rcases hg with ⟨σ, rfl⟩; exact h σ x hx

/-- Pullback algebra endomorphism on $\mathbb{C}[x]$ for $M(u, \sigma)$, sending
$X_i \mapsto u_i X_{\sigma^{-1}(i)}$. -/
noncomputable def grnActPoly {n r : ℕ} (u : Fin n → rootsOfUnity r ℂ) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.C ((u i : ℂˣ) : ℂ) * MvPolynomial.X (σ⁻¹ i)
@[simp, grind =] theorem grnActPoly_X {n r : ℕ} (u : Fin n → rootsOfUnity r ℂ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : grnActPoly u σ (MvPolynomial.X i) =
      MvPolynomial.C ((u i : ℂˣ) : ℂ) * MvPolynomial.X (σ⁻¹ i) := by simp [grnActPoly]
theorem eval_grnActPoly {n r : ℕ} (u : Fin n → rootsOfUnity r ℂ) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval x (grnActPoly u σ p) =
      MvPolynomial.eval (ComplexReflectionGroup.monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ x)
        p := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq]
  | mul_X _ _ hp => simp [hp, ComplexReflectionGroup.monomialLinearEquiv_apply]
theorem grnActPoly_one_monomial {n r : ℕ} (u : Fin n → rootsOfUnity r ℂ)
    (α : Fin n →₀ ℕ) (c : ℂ) : grnActPoly u 1 (MvPolynomial.monomial α c) =
      MvPolynomial.monomial α (c * ∏ i : Fin n, ((u i : ℂˣ) : ℂ) ^ α i) := by
  rw [grnActPoly, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  simp only [inv_one, Equiv.Perm.one_apply, mul_pow, Finsupp.prod_mul]
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
  simp_rw [← map_pow]; rw [← map_prod, ← mul_assoc, ← map_mul, ← MvPolynomial.monomial_eq]
theorem coeff_grnActPoly_one {n r : ℕ} (u : Fin n → rootsOfUnity r ℂ)
    (α : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) ℂ) :
    (grnActPoly u 1 p).coeff α = (∏ i : Fin n, ((u i : ℂˣ) : ℂ) ^ α i) * p.coeff α := by
  conv_lhs => rw [p.as_sum, map_sum (grnActPoly u 1)]
  rw [MvPolynomial.coeff_sum]
  simp only [grnActPoly_one_monomial, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  by_cases hα : α ∈ p.support
  · simp [hα, mul_comm]
  · simp [hα, MvPolynomial.notMem_support_iff.mp hα]

/-- A polynomial $p \in \mathbb{C}[x]$ is $G(r, n)$-invariant if $p(g \cdot x) = p(x)$. -/
def IsGrnInvariantPoly (n r : ℕ) (p : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ g ∈ grnGroup n r, ∀ x : Fin n → ℂ, MvPolynomial.eval (g x) p = MvPolynomial.eval x p
@[simp, grind =] theorem isGrnInvariantPoly_iff {n r : ℕ} {p : MvPolynomial (Fin n) ℂ} :
    IsGrnInvariantPoly n r p ↔
      ∀ (u : Fin n → rootsOfUnity r ℂ) (σ : Equiv.Perm (Fin n)), grnActPoly u σ p = p := by
  refine ⟨fun hp u σ ↦ MvPolynomial.funext fun x ↦ ?_, fun hp g hg x ↦ ?_⟩
  · rw [eval_grnActPoly]; exact hp _ (mem_grnGroup_iff.mpr ⟨u, σ, rfl⟩) x
  · rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩; rw [← eval_grnActPoly, hp u σ]
theorem isGrnInvariantPoly_iff_isGrnInvariantOn {n r : ℕ} {p : MvPolynomial (Fin n) ℂ} :
    IsGrnInvariantPoly n r p ↔ IsGrnInvariantOn Set.univ r (fun x ↦ MvPolynomial.eval x p) := by
  simp [IsGrnInvariantPoly, IsGrnInvariantOn]

/-- The $\mathbb{C}$-subalgebra $\mathbb{C}[x_1,\dots,x_n]^{G(r, n)}$. -/
def grnInvariantSubalgebra (n r : ℕ) : Subalgebra ℂ (MvPolynomial (Fin n) ℂ) where
  carrier := Set.ofPred (IsGrnInvariantPoly n r)
  algebraMap_mem' _ _ _ _ := by simp
  mul_mem' ha hb g hg x := by simp [ha g hg x, hb g hg x]
  add_mem' ha hb g hg x := by simp [ha g hg x, hb g hg x]
@[simp] theorem mem_grnInvariantSubalgebra_iff {n r : ℕ} {p : MvPolynomial (Fin n) ℂ} :
    p ∈ grnInvariantSubalgebra n r ↔ IsGrnInvariantPoly n r p := Iff.rfl

/-- An integer polynomial $p \in \mathbb{Z}[x]$ is $G(r, n)$-invariant if its image in
$\mathbb{C}[x]$ is $G(r, n)$-invariant. -/
def IsGrnInvariantIntPoly (n r : ℕ) (p : MvPolynomial (Fin n) ℤ) : Prop :=
  IsGrnInvariantPoly n r (MvPolynomial.map (Int.castRingHom ℂ) p)
@[simp, grind =] theorem isGrnInvariantIntPoly_iff {n r : ℕ} {p : MvPolynomial (Fin n) ℤ} :
    IsGrnInvariantIntPoly n r p ↔
      IsGrnInvariantPoly n r (MvPolynomial.map (Int.castRingHom ℂ) p) := Iff.rfl

/-- The $\mathbb{Z}$-submodule $\mathbb{Z}[x_1,\dots,x_n]^{G(r, n)}_{rk}$. -/
def grnInvariantIntHomogeneousSubmodule (n k r : ℕ) : Submodule ℤ (MvPolynomial (Fin n) ℤ) where
  carrier := Set.ofPred fun p ↦ IsGrnInvariantIntPoly n r p ∧ p.IsHomogeneous (r * k)
  zero_mem' := ⟨by simp [IsGrnInvariantIntPoly], MvPolynomial.isHomogeneous_zero _ _ _⟩
  add_mem' ha hb := ⟨by simpa [IsGrnInvariantIntPoly, map_add] using
    (grnInvariantSubalgebra n r).add_mem ha.1 hb.1, ha.2.add hb.2⟩
  smul_mem' c p hp := ⟨by
      rw [isGrnInvariantIntPoly_iff, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
      exact (grnInvariantSubalgebra n r).mul_mem
        ((grnInvariantSubalgebra n r).algebraMap_mem _) hp.1,
    by rw [MvPolynomial.smul_eq_C_mul]
       simpa using (MvPolynomial.isHomogeneous_C (Fin n) c).mul hp.2⟩
@[simp, grind =] theorem mem_grnInvariantIntHomogeneousSubmodule_iff {n k r : ℕ}
    {p : MvPolynomial (Fin n) ℤ} :
    p ∈ grnInvariantIntHomogeneousSubmodule n k r ↔
      IsGrnInvariantIntPoly n r p ∧ p.IsHomogeneous (r * k) := Iff.rfl

end ActionsAndInvariants

section TransferredPolynomials

/-- The substitution algebra endomorphism $y_i \mapsto x_i^r$. -/
noncomputable def powSubst (r n : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.X i ^ r
theorem powSubst_def (r n : ℕ) (R : Type*) [CommSemiring R] :
    powSubst r n R = MvPolynomial.aeval fun i ↦ MvPolynomial.X i ^ r := rfl
@[simp, grind =] theorem powSubst_X (r n : ℕ) (R : Type*) [CommSemiring R] (i : Fin n) :
    powSubst r n R (MvPolynomial.X i) = MvPolynomial.X i ^ r := by simp [powSubst]
@[simp, grind =] theorem eval_powSubst (r n : ℕ) (x : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval x (powSubst r n ℂ p) = MvPolynomial.eval (powVec r x) p := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ _ hp => simp [hp, powVec_apply]
theorem powSubst_monomial (r n : ℕ) (R : Type*) [CommSemiring R] (α : Fin n →₀ ℕ) (c : R) :
    powSubst r n R (MvPolynomial.monomial α c) = MvPolynomial.monomial (r • α) c := by
  classical
  rw [powSubst_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    MvPolynomial.monomial_eq]
  congr 1; by_cases hr : r = 0
  · subst hr; simp [Finsupp.prod]
  · simp [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _), pow_mul]
theorem coeff_powSubst_smul {r n : ℕ} (hr : 1 ≤ r) (R : Type*) [CommSemiring R]
    (α : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) R) :
    (powSubst r n R p).coeff (r • α) = p.coeff α := by
  classical
  have hinj : Function.Injective (fun β : Fin n →₀ ℕ ↦ r • β) := fun _ _ h ↦ by
    ext i; exact Nat.mul_left_cancel hr (by simpa [smul_eq_mul] using DFunLike.congr_fun h i)
  conv_lhs => rw [p.as_sum, map_sum (powSubst r n R)]
  rw [MvPolynomial.coeff_sum]
  simp only [powSubst_monomial, MvPolynomial.coeff_monomial, hinj.eq_iff, Finset.sum_ite_eq']
  by_cases hα : α ∈ p.support <;> [simp [hα]; simp [hα, MvPolynomial.notMem_support_iff.mp hα]]
/-- For $1 \le r$, `powSubst r n R` is injective (monomial $y^\alpha \mapsto x^{r\alpha}$). -/
theorem powSubst_injective {r n : ℕ} (hr : 1 ≤ r) (R : Type*) [CommSemiring R] :
    Function.Injective (powSubst r n R) := fun p q hpq ↦ by
  ext α; rw [← coeff_powSubst_smul hr R α p, ← coeff_powSubst_smul hr R α q, hpq]
theorem mem_range_powSubst_iff {r n : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} :
    p ∈ (powSubst r n R).range ↔ ∀ α ∈ p.support, ∀ i : Fin n, r ∣ α i := by
  classical
  refine ⟨fun ⟨q, hq⟩ α hα i ↦ ?_, fun hdvd ↦ ⟨∑ α ∈ p.support, MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i ↦ α i / r) (p.coeff α), ?_⟩⟩
  · subst hq; change α ∈ (powSubst r n R q).support at hα
    conv_lhs at hα => rw [q.as_sum, map_sum (powSubst r n R)]
    rcases Finset.mem_biUnion.mp (Finset.mem_of_subset MvPolynomial.support_sum hα) with ⟨β, _, hβ⟩
    simp only [powSubst_monomial] at hβ
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβ)]; exact ⟨β i, rfl⟩
  · change powSubst r n R _ = p; rw [map_sum (powSubst r n R)]; conv_rhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [powSubst_monomial, show (r • Finsupp.equivFunOnFinite.symm fun i ↦ α i / r) = α from
      Finsupp.ext fun i ↦ by simp [Nat.mul_div_cancel' (hdvd α hα i)]]
theorem isHomogeneous_powSubst (r n : ℕ) (R : Type*) [CommSemiring R] {k : ℕ}
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous k) :
    (powSubst r n R p).IsHomogeneous (r * k) := by
  rw [p.as_sum, map_sum (powSubst r n R)]
  refine MvPolynomial.IsHomogeneous.sum _ _ (r * k) fun α hα ↦ ?_
  rw [powSubst_monomial]; refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [map_nsmul, smul_eq_mul, Finsupp.degree_eq_weight_one]
  exact congrArg (r * ·) (hp (MvPolynomial.mem_support_iff.mp hα))
theorem isHomogeneous_powSubst_iff {r n : ℕ} (hr : 1 ≤ r) (R : Type*) [CommSemiring R] {k : ℕ}
    {p : MvPolynomial (Fin n) R} :
    (powSubst r n R p).IsHomogeneous (r * k) ↔ p.IsHomogeneous k := by
  refine ⟨fun hp α hα ↦ ?_, isHomogeneous_powSubst r n R⟩
  have hdeg : Finsupp.weight (1 : Fin n → ℕ) (r • α) = r * k :=
    hp (by rwa [coeff_powSubst_smul hr R α p])
  rw [map_nsmul, smul_eq_mul] at hdeg; exact Nat.mul_left_cancel hr hdeg
theorem map_powSubst {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (r n : ℕ) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map f (powSubst r n R p) = powSubst r n S (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ _ hp => simp [hp]
theorem powSubst_rename (r n : ℕ) (R : Type*) [CommSemiring R] (σ : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) R) :
    powSubst r n R (MvPolynomial.rename σ p) = MvPolynomial.rename σ (powSubst r n R p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ _ hp => simp [hp]
theorem powSubst_isGrnInvariantPoly {n r : ℕ} {q : MvPolynomial (Fin n) ℂ} (hq : q.IsSymmetric) :
    IsGrnInvariantPoly n r (powSubst r n ℂ q) := by
  intro g hg x; rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩; rw [eval_powSubst, eval_powSubst]
  rw [show powVec r (ComplexReflectionGroup.monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ x) =
      fun i ↦ powVec r x (σ⁻¹ i) from funext fun i ↦ by
    simp [powVec_apply, ComplexReflectionGroup.monomialLinearEquiv_apply, mul_pow,
      rootsOfUnity_coe_pow]]
  simpa [MvPolynomial.eval_rename, Function.comp_def] using
    congrArg (MvPolynomial.eval (powVec r x)) (hq σ⁻¹)

/-- Transferred subset elementary symmetric polynomial $E_h(x_I) := e_h((x_i^r)_{i \in I})$. -/
noncomputable def grnEsymmSubset {n : ℕ} (I : Finset (Fin n)) (R : Type*) [CommSemiring R]
    (r h : ℕ) : MvPolynomial (Fin n) R := powSubst r n R (esymmSubset I R h)
theorem grnEsymmSubset_def {n : ℕ} (I : Finset (Fin n)) (R : Type*) [CommSemiring R] (r h : ℕ) :
    grnEsymmSubset I R r h = powSubst r n R (esymmSubset I R h) := rfl
/-- Transferred elementary symmetric polynomial $E_h := e_h(x_1^r, \dots, x_n^r)$. -/
noncomputable def grnEsymm (n : ℕ) (R : Type*) [CommSemiring R] (r h : ℕ) :
    MvPolynomial (Fin n) R := powSubst r n R (MvPolynomial.esymm (Fin n) R h)
theorem grnEsymm_def (n : ℕ) (R : Type*) [CommSemiring R] (r h : ℕ) :
    grnEsymm n R r h = powSubst r n R (MvPolynomial.esymm (Fin n) R h) := rfl
/-- Normalized transferred elementary symmetric polynomial
$\tilde{E}_h := \frac{(n-h)!}{n!} E_h$ for $h \le n$. -/
noncomputable def grnNormEsymm (n : ℕ) (R : Type*) [Field R] (r h : ℕ) :
    MvPolynomial (Fin n) R := powSubst r n R (normEsymm n R h)
theorem grnNormEsymm_def (n : ℕ) (R : Type*) [Field R] (r h : ℕ) :
    grnNormEsymm n R r h = powSubst r n R (normEsymm n R h) := rfl
/-- Transferred partition elementary symmetric polynomial $E_\lambda := \prod_h E_h^{m_h}$. -/
noncomputable def grnEsymmPart (n : ℕ) (R : Type*) [CommSemiring R] (r : ℕ) {k : ℕ}
    (lam : k.Partition) : MvPolynomial (Fin n) R :=
  powSubst r n R (MvPolynomial.esymmPart (Fin n) R lam)
theorem grnEsymmPart_def (n : ℕ) (R : Type*) [CommSemiring R] (r : ℕ) {k : ℕ} (lam : k.Partition) :
    grnEsymmPart n R r lam = powSubst r n R (MvPolynomial.esymmPart (Fin n) R lam) := rfl
/-- Normalized transferred partition symmetric polynomial
$\tilde{E}_\lambda := \prod_h \tilde{E}_h^{m_h}$. -/
noncomputable def grnNormEsymmPart (n : ℕ) (R : Type*) [Field R] (r : ℕ) {k : ℕ}
    (lam : k.Partition) : MvPolynomial (Fin n) R := powSubst r n R (normEsymmPart n R lam)
theorem grnNormEsymmPart_def (n : ℕ) (R : Type*) [Field R] (r : ℕ) {k : ℕ} (lam : k.Partition) :
    grnNormEsymmPart n R r lam = powSubst r n R (normEsymmPart n R lam) := rfl

@[simp] theorem grnEsymmSubset_univ (n : ℕ) (R : Type*) [CommSemiring R] (r h : ℕ) :
    grnEsymmSubset Finset.univ R r h = grnEsymm n R r h := by simp [grnEsymmSubset, grnEsymm]
@[simp] theorem grnEsymmSubset_zero {n : ℕ} (I : Finset (Fin n)) (R : Type*) [CommSemiring R]
    (r : ℕ) : grnEsymmSubset I R r 0 = 1 := by simp [grnEsymmSubset]
@[simp] theorem eval_grnEsymmSubset {n : ℕ} (I : Finset (Fin n)) (r h : ℕ) (x : Fin n → ℂ) :
    MvPolynomial.eval x (grnEsymmSubset I ℂ r h) =
      MvPolynomial.eval (powVec r x) (esymmSubset I ℂ h) := eval_powSubst r n x _
@[simp] theorem eval_grnEsymm (n r h : ℕ) (x : Fin n → ℂ) : MvPolynomial.eval x (grnEsymm n ℂ r h) =
    MvPolynomial.eval (powVec r x) (MvPolynomial.esymm (Fin n) ℂ h) := eval_powSubst r n x _
@[simp] theorem eval_grnNormEsymm (n r h : ℕ) (x : Fin n → ℂ) :
    MvPolynomial.eval x (grnNormEsymm n ℂ r h) =
      MvPolynomial.eval (powVec r x) (normEsymm n ℂ h) := eval_powSubst r n x _
@[simp] theorem eval_grnEsymmPart (n r : ℕ) {k : ℕ} (lam : k.Partition) (x : Fin n → ℂ) :
    MvPolynomial.eval x (grnEsymmPart n ℂ r lam) =
      MvPolynomial.eval (powVec r x) (MvPolynomial.esymmPart (Fin n) ℂ lam) := eval_powSubst r n x _
@[simp] theorem eval_grnNormEsymmPart (n r : ℕ) {k : ℕ} (lam : k.Partition) (x : Fin n → ℂ) :
    MvPolynomial.eval x (grnNormEsymmPart n ℂ r lam) =
      MvPolynomial.eval (powVec r x) (normEsymmPart n ℂ lam) := eval_powSubst r n x _
theorem grnEsymm_eq_sum_grnEsymmSubset {n : ℕ} (I : Finset (Fin n)) (R : Type*) [CommSemiring R]
    (r h : ℕ) : grnEsymm n R r h =
      ∑ l ∈ Finset.range (h + 1), grnEsymmSubset I R r l * grnEsymmSubset Iᶜ R r (h - l) := by
  simp only [grnEsymm_def, grnEsymmSubset_def, esymm_eq_sum_esymmSubset I R h, map_sum, map_mul]
theorem isHomogeneous_grnEsymm (n : ℕ) (R : Type*) [CommSemiring R] (r h : ℕ) :
    (grnEsymm n R r h).IsHomogeneous (r * h) :=
  isHomogeneous_powSubst r n R (esymmSubset_univ n R h ▸ isHomogeneous_esymmSubset _ R h)
theorem isHomogeneous_grnEsymmPart (n : ℕ) (R : Type*) [CommSemiring R] (r : ℕ) {k : ℕ}
    (lam : k.Partition) : (grnEsymmPart n R r lam).IsHomogeneous (r * k) :=
  isHomogeneous_powSubst r n R (isHomogeneous_esymmPart n k R lam)
theorem grnEsymm_isGrnInvariantPoly (n r h : ℕ) : IsGrnInvariantPoly n r (grnEsymm n ℂ r h) :=
  powSubst_isGrnInvariantPoly (MvPolynomial.esymm_isSymmetric (Fin n) ℂ h)
theorem grnEsymmPart_isGrnInvariantPoly (n r : ℕ) {k : ℕ} (lam : k.Partition) :
    IsGrnInvariantPoly n r (grnEsymmPart n ℂ r lam) :=
  powSubst_isGrnInvariantPoly (esymmPart_isSymmetric n k ℂ lam)
theorem grnEsymmPart_isGrnInvariantIntPoly (n r : ℕ) {k : ℕ} (lam : k.Partition) :
    IsGrnInvariantIntPoly n r (grnEsymmPart n ℤ r lam) := by
  rw [isGrnInvariantIntPoly_iff, grnEsymmPart_def, map_powSubst]
  exact powSubst_isGrnInvariantPoly ((esymmPart_isSymmetric n k ℤ lam).map _)

end TransferredPolynomials

section PropInvariantsAndCorBase

private lemma dvd_of_mem_support_of_isGrnInvariantPoly {n r : ℕ} (hr : 1 ≤ r)
    {p : MvPolynomial (Fin n) ℂ} (hp : IsGrnInvariantPoly n r p)
    {α : Fin n →₀ ℕ} (hα : α ∈ p.support) (i : Fin n) : r ∣ α i := by
  classical
  have hprim := Complex.isPrimitiveRoot_exp r (by omega)
  let ζu : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / r)) (Complex.exp_ne_zero _)
  let ζ : rootsOfUnity r ℂ := ⟨ζu, (mem_rootsOfUnity r ζu).mpr <| Units.ext <| by
    simpa [ζu] using hprim.pow_eq_one⟩
  have hcoeff := congrArg (fun q : MvPolynomial (Fin n) ℂ ↦ q.coeff α)
    ((isGrnInvariantPoly_iff.mp hp) (Pi.mulSingle i ζ) 1)
  rw [coeff_grnActPoly_one, Finset.prod_eq_single i (fun j _ hji ↦ by
      simp [Pi.mulSingle_eq_of_ne hji]) (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hcoeff
  exact hprim.dvd_of_pow_eq_one (α i)
    (mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hα) (by simpa [ζ, ζu] using hcoeff))

theorem mem_grnInvariantSubalgebra_iff_exists_symmetric {n r : ℕ} (hr : 1 ≤ r)
    {p : MvPolynomial (Fin n) ℂ} :
    p ∈ grnInvariantSubalgebra n r ↔
      ∃ q ∈ MvPolynomial.symmetricSubalgebra (Fin n) ℂ, powSubst r n ℂ q = p := by
  refine ⟨fun hp ↦ ?_, fun ⟨q, hq, hqp⟩ ↦ hqp ▸ powSubst_isGrnInvariantPoly hq⟩
  obtain ⟨q, hqp⟩ := mem_range_powSubst_iff.mpr fun α hα i ↦
    dvd_of_mem_support_of_isGrnInvariantPoly hr hp hα i
  change powSubst r n ℂ q = p at hqp; subst hqp; refine ⟨q, fun σ ↦ ?_, rfl⟩
  have hact := (isGrnInvariantPoly_iff.mp hp) 1 σ⁻¹
  rw [show grnActPoly (1 : Fin n → rootsOfUnity r ℂ) σ⁻¹ =
      (MvPolynomial.rename σ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) from by
    ext i; simp, ← powSubst_rename] at hact
  exact powSubst_injective hr ℂ hact

/-- Algebra equivalence $\mathbb{C}[y]^{S_n} \simeq_a \mathbb{C}[x]^{G(r, n)}$. -/
noncomputable def symmetricSubalgebraToGrnInvariantAlgEquiv (n r : ℕ) (hr : 1 ≤ r) :
    MvPolynomial.symmetricSubalgebra (Fin n) ℂ ≃ₐ[ℂ] grnInvariantSubalgebra n r :=
  AlgEquiv.ofBijective
    (((powSubst r n ℂ).comp (MvPolynomial.symmetricSubalgebra (Fin n) ℂ).val).codRestrict
      (grnInvariantSubalgebra n r) fun q ↦ powSubst_isGrnInvariantPoly q.2)
    ⟨fun _ _ h ↦ Subtype.ext (powSubst_injective hr ℂ (congrArg Subtype.val h)), fun p ↦ by
      obtain ⟨q, hq, hqp⟩ := (mem_grnInvariantSubalgebra_iff_exists_symmetric hr).mp p.2
      exact ⟨⟨q, hq⟩, Subtype.ext hqp⟩⟩
@[simp] theorem coe_symmetricSubalgebraToGrnInvariantAlgEquiv_apply (n r : ℕ) (hr : 1 ≤ r)
    (q : MvPolynomial.symmetricSubalgebra (Fin n) ℂ) :
    (symmetricSubalgebraToGrnInvariantAlgEquiv n r hr q : MvPolynomial (Fin n) ℂ) =
      powSubst r n ℂ q.1 := rfl

/-- Algebra isomorphism identifying the $G(r, n)$-invariant ring $\mathbb{C}[x]^{G(r, n)}$
with the free polynomial ring $\mathbb{C}[E_1, \dots, E_n]$ for $r \ge 1$. -/
noncomputable def grnEsymmAlgEquiv (n r : ℕ) (hr : 1 ≤ r) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] grnInvariantSubalgebra n r :=
  (MvPolynomial.esymmAlgEquiv (Fin n) ℂ (Fintype.card_fin n)).trans
    (symmetricSubalgebraToGrnInvariantAlgEquiv n r hr)
@[simp] theorem coe_grnEsymmAlgEquiv_X (n r : ℕ) (hr : 1 ≤ r) (h : Fin n) :
    (grnEsymmAlgEquiv n r hr (MvPolynomial.X h) : MvPolynomial (Fin n) ℂ) =
      grnEsymm n ℂ r (h.1 + 1) := by
  simp [grnEsymmAlgEquiv, grnEsymm, MvPolynomial.esymmAlgEquiv_apply,
    MvPolynomial.esymmAlgHom_apply]

theorem grnInvariantSubalgebra_eq_adjoin_grnEsymm (n r : ℕ) (hr : 1 ≤ r) :
    grnInvariantSubalgebra n r =
      Algebra.adjoin ℂ (Set.range fun h : Fin n ↦ grnEsymm n ℂ r (h.1 + 1)) := by
  refine le_antisymm (fun p hp ↦ ?_) (Algebra.adjoin_le fun _ ⟨h, hh⟩ ↦
    hh ▸ grnEsymm_isGrnInvariantPoly n r (h.1 + 1))
  obtain ⟨q, hq⟩ := (grnEsymmAlgEquiv n r hr).surjective ⟨p, hp⟩
  change (⟨p, hp⟩ : grnInvariantSubalgebra n r).1 ∈ _; rw [← hq]
  clear hq; induction q using MvPolynomial.induction_on with
  | C c => rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ c
  | add _ _ ha hb => rw [map_add, Subalgebra.coe_add]; exact Subalgebra.add_mem _ ha hb
  | mul_X _ h ha =>
    rw [map_mul, Subalgebra.coe_mul, coe_grnEsymmAlgEquiv_X]
    exact Subalgebra.mul_mem _ ha (Algebra.subset_adjoin ⟨h, rfl⟩)

/-- $\mathbb{Z}$-linear isomorphism between homogeneous $S_n$-symmetric integer polynomials of
degree $k$ and homogeneous $G(r, n)$-invariant integer polynomials of degree $rk$. -/
noncomputable def grnInvariantIntHomogeneousLinearEquiv (n k r : ℕ) (hr : 1 ≤ r) :
    esymmPartHomogeneousSubmodule n k ℤ ≃ₗ[ℤ] grnInvariantIntHomogeneousSubmodule n k r :=
  LinearEquiv.ofBijective
    { toFun := fun q ↦ ⟨powSubst r n ℤ q.1.1, (mem_grnInvariantIntHomogeneousSubmodule_iff).mpr
        ⟨by rw [isGrnInvariantIntPoly_iff, map_powSubst]
            exact powSubst_isGrnInvariantPoly (q.1.2.map _),
          isHomogeneous_powSubst r n ℤ ((mem_esymmPartHomogeneousSubmodule_iff q.1).mp q.2)⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (powSubst_injective hr ℤ (congrArg Subtype.val h))),
      fun p ↦ by
        have hpC : IsGrnInvariantPoly n r (MvPolynomial.map (Int.castRingHom ℂ) p.1) := p.2.1
        obtain ⟨q, hqp⟩ := mem_range_powSubst_iff.mpr fun α hα i ↦
          dvd_of_mem_support_of_isGrnInvariantPoly hr hpC
            (by simpa [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] using hα) i
        change powSubst r n ℤ q = p.1 at hqp
        obtain ⟨q', hq', hqq'⟩ := (mem_grnInvariantSubalgebra_iff_exists_symmetric hr).mp
          (by rw [mem_grnInvariantSubalgebra_iff, ← map_powSubst, hqp]; exact hpC :
            powSubst r n ℂ (MvPolynomial.map (Int.castRingHom ℂ) q) ∈ grnInvariantSubalgebra n r)
        have hqC : (MvPolynomial.map (Int.castRingHom ℂ) q).IsSymmetric := by
          rwa [← powSubst_injective hr ℂ hqq']
        exact ⟨⟨⟨q, fun σ ↦ MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
          (by simpa [MvPolynomial.map_rename] using hqC σ)⟩, (mem_esymmPartHomogeneousSubmodule_iff
            _).mpr ((isHomogeneous_powSubst_iff hr ℤ).mp (hqp.symm ▸ p.2.2))⟩, Subtype.ext hqp⟩⟩

/-- For $r \ge 1$, $\{E_\lambda\}_{\lambda \vdash k,\, l(\lambda^t) \le n}$ forms a
$\mathbb{Z}$-basis of $\mathbb{Z}[x]^{G(r, n)}_{rk}$. -/
noncomputable def grnEsymmPart_basis_int (n k r : ℕ) (hr : 1 ≤ r) :
    Module.Basis (PartitionLE n k) ℤ (grnInvariantIntHomogeneousSubmodule n k r) :=
  (esymmPart_basis n k ℤ).map (grnInvariantIntHomogeneousLinearEquiv n k r hr)
@[simp] theorem coe_grnEsymmPart_basis_int_apply (n k r : ℕ) (hr : 1 ≤ r) (lam : PartitionLE n k) :
    (grnEsymmPart_basis_int n k r hr lam : MvPolynomial (Fin n) ℤ) = grnEsymmPart n ℤ r lam.1 := by
  rw [grnEsymmPart_basis_int, Module.Basis.map_apply]
  change powSubst r n ℤ (esymmPart_basis n k ℤ lam).1.1 = _
  rw [esymmPart_basis_apply, grnEsymmPart_def]

end PropInvariantsAndCorBase

section HolomorphicDescent

/-- Scoped $G(r, n)$-action on $\Omega'$. -/
scoped instance instSMulGrnDistinctPowDomain (n r : ℕ) :
    SMul (grnGroup n r) (distinctPowDomain n r) where
  smul g x := ⟨g.1 x.1, isGrnStable_distinctPowDomain n r g.1 g.2 x.1 x.2⟩
/-- Scoped $G(r, n)$ multiplicative action on $\Omega'$. -/
scoped instance instMulActionGrnDistinctPowDomain (n r : ℕ) :
    MulAction (grnGroup n r) (distinctPowDomain n r) where
  one_smul _ := Subtype.ext rfl; mul_smul _ _ _ := Subtype.ext rfl
scoped instance instContinuousConstSMulGrnDistinctPowDomain (n r : ℕ) :
    ContinuousConstSMul (grnGroup n r) (distinctPowDomain n r) where
  continuous_const_smul g := Continuous.subtype_mk
    (g.1.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val) _
/-- Scoped coordinate-permutation action of $S_n$ on $\mathbb{C}^n$ and $Y'$. -/
scoped instance instMulActionPermFun (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Fin n → ℂ) where
  smul σ y i := y (σ⁻¹ i); one_smul _ := rfl
  mul_smul σ₁ σ₂ y := by
    ext i; change y ((σ₁ * σ₂)⁻¹ i) = y (σ₂⁻¹ (σ₁⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
/-- Stability of $Y'$ under the coordinate-permutation action of $S_n$. -/
theorem isSnStable_distinctSnDomain (n : ℕ) (σ : Equiv.Perm (Fin n)) {y : Fin n → ℂ}
    (hy : y ∈ distinctSnDomain n) : (σ • y) ∈ distinctSnDomain n :=
  ⟨fun i ↦ hy.1 (σ⁻¹ i), fun i j hij ↦ hy.2 (σ⁻¹ i) (σ⁻¹ j) (σ⁻¹.injective.ne hij)⟩
/-- Scoped $S_n$ multiplicative action on $Y'$. -/
scoped instance instMulActionPermDistinctSnDomain (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (distinctSnDomain n) where
  smul σ y := ⟨σ • y.1, isSnStable_distinctSnDomain n σ y.2⟩
  one_smul _ := Subtype.ext rfl; mul_smul σ₁ σ₂ y := Subtype.ext (mul_smul σ₁ σ₂ y.1)
scoped instance instContinuousConstSMulPermDistinctSnDomain (n : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin n)) (distinctSnDomain n) where
  continuous_const_smul σ := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact (continuous_apply (σ⁻¹ i)).comp continuous_subtype_val

/-- Freeness of the $G(r, n)$-action on $\Omega'$. -/
theorem grn_free_on_distinctPowDomain {n r : ℕ} {g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)}
    (hg : g ∈ grnGroup n r) {x : Fin n → ℂ} (hx : x ∈ distinctPowDomain n r) (hfix : g x = x) :
    g = 1 := by
  rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩
  have hcoord : ∀ i : Fin n, ((u i : ℂˣ) : ℂ) * x (σ⁻¹ i) = x i := fun i ↦ by
    simpa [ComplexReflectionGroup.monomialLinearEquiv_apply] using congrFun hfix i
  have hσ : σ = 1 := by
    rw [← inv_inj, inv_one]; refine Equiv.ext fun i ↦ ?_; by_contra hne
    have hpow := congrArg (fun z : ℂ ↦ z ^ r) (hcoord i)
    exact hx.2 (σ⁻¹ i) i hne (by simpa [mul_pow, rootsOfUnity_coe_pow] using hpow)
  subst hσ; ext v i
  have hui : ((u i : ℂˣ) : ℂ) = 1 := mul_right_cancel₀ (hx.1 i) (by simpa using hcoord i)
  simp [ComplexReflectionGroup.monomialLinearEquiv_apply, hui]
/-- $S_n$ acts freely on $Y'$. -/
theorem perm_free_on_distinctSnDomain {n : ℕ} {σ : Equiv.Perm (Fin n)} {y : Fin n → ℂ}
    (hy : y ∈ distinctSnDomain n) (hfix : (fun i ↦ y (σ⁻¹ i)) = y) : σ = 1 := by
  rw [← inv_inj, inv_one]; refine Equiv.ext fun i ↦ ?_
  by_contra hne; exact hy.2 (σ⁻¹ i) i hne (congrFun hfix i)
/-- Surjectivity of $x \mapsto x^r$ from $\Omega'$ onto $Y'$ for $r \ge 1$. -/
theorem powVec_maps_distinctPowDomain_surjOn {n r : ℕ} (hr : 1 ≤ r) :
    Set.SurjOn (powVec r (n := n)) (distinctPowDomain n r) (distinctSnDomain n) := by
  intro y hy; obtain ⟨x, hxy⟩ := powVec_surjective hr y
  refine ⟨x, ⟨fun i hx0 ↦ hy.1 i ?_, fun i j hij ↦ ?_⟩, hxy⟩
  · have hpow0 : x i ^ r = 0 := by rw [hx0, zero_pow (by omega)]
    simpa [← congrFun hxy i] using hpow0
  · simpa [← congrFun hxy i, ← congrFun hxy j] using hy.2 i j hij

private lemma exists_grn_smul_eq_of_powVec_eq_perm {n r : ℕ} {x₁ x₂ : Fin n → ℂ}
    (hx₁ : x₁ ∈ regularDomain n) (hx₂ : x₂ ∈ regularDomain n) (σ : Equiv.Perm (Fin n))
    (hpow : powVec r x₂ = fun i ↦ powVec r x₁ (σ⁻¹ i)) : ∃ g ∈ grnGroup n r, g x₁ = x₂ := by
  let u : Fin n → rootsOfUnity r ℂ := fun i ↦ ⟨Units.mk0 (x₂ i / x₁ (σ⁻¹ i))
    (div_ne_zero (hx₂ i) (hx₁ (σ⁻¹ i))), (mem_rootsOfUnity r _).mpr <| Units.ext <| by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, div_pow,
        show x₂ i ^ r = x₁ (σ⁻¹ i) ^ r by simpa [powVec_apply] using congrFun hpow i,
        div_self (pow_ne_zero r (hx₁ (σ⁻¹ i)))]⟩
  refine ⟨ComplexReflectionGroup.monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ,
    mem_grnGroup_iff.mpr ⟨u, σ, rfl⟩, funext fun i ↦ ?_⟩
  simp only [ComplexReflectionGroup.monomialLinearEquiv_apply, u, Units.val_mk0]
  exact div_mul_cancel₀ _ (hx₁ (σ⁻¹ i))

/-- Restriction of `powVec r` as a map $\Omega' \to Y'$. -/
def powVecOnDomain (n r : ℕ) (x : distinctPowDomain n r) : distinctSnDomain n :=
  ⟨powVec r x.1, ⟨fun i ↦ pow_ne_zero r (x.2.1 i), fun i j hij ↦ x.2.2 i j hij⟩⟩
private lemma orbitRel_powVec_iff {n r : ℕ} (x₁ x₂ : distinctPowDomain n r) :
    MulAction.orbitRel (Equiv.Perm (Fin n)) (distinctSnDomain n)
        (powVecOnDomain n r x₁) (powVecOnDomain n r x₂) ↔
      MulAction.orbitRel (grnGroup n r) (distinctPowDomain n r) x₁ x₂ := by
  rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨⟨g, hg⟩, hgx⟩ ↦ ?_⟩
  · obtain ⟨g, hg, hgx⟩ := exists_grn_smul_eq_of_powVec_eq_perm x₂.2.1 x₁.2.1 σ
      (funext fun i ↦ (congrFun (congrArg Subtype.val hσ) i).symm)
    exact ⟨⟨g, hg⟩, Subtype.ext hgx⟩
  · rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩
    refine ⟨σ, Subtype.ext (funext fun i ↦ ?_)⟩
    change powVec r x₂.1 (σ⁻¹ i) = powVec r x₁.1 i
    rw [powVec_apply, powVec_apply, ← congrFun (congrArg Subtype.val hgx) i]
    change x₂.1 (σ⁻¹ i) ^ r = (((u i : ℂˣ) : ℂ) * x₂.1 (σ⁻¹ i)) ^ r
    rw [mul_pow, rootsOfUnity_coe_pow, one_mul]

/-- Invertible diagonal Fréchet derivative of `powVec r` at $x_0 \in \Omega$. -/
noncomputable def powVecDerivEquiv {n : ℕ} (r : ℕ) {x₀ : Fin n → ℂ}
    (hx₀ : x₀ ∈ regularDomain n) (hr : 1 ≤ r) : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) where
  toFun v i := ((r : ℂ) * x₀ i ^ (r - 1)) * v i
  invFun w i := ((r : ℂ) * x₀ i ^ (r - 1))⁻¹ * w i
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv v := funext fun i ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀
    (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (hx₀ i))), one_mul]
  right_inv w := funext fun i ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀
    (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ (hx₀ i))), one_mul]
  continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
theorem hasFDerivAt_powVec {n r : ℕ} {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ regularDomain n) (hr : 1 ≤ r) :
    HasFDerivAt (powVec r (n := n)) ((powVecDerivEquiv r hx₀ hr :
      (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) x₀ := by
  rw [show ((powVecDerivEquiv r hx₀ hr : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) :
      (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) = ContinuousLinearMap.pi fun i ↦
        ((r : ℂ) * x₀ i ^ (r - 1)) • ContinuousLinearMap.proj i from by
    ext v i; simp [powVecDerivEquiv, mul_comm]]
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have hcomp := (hasDerivAt_pow r (x₀ i)).comp_hasFDerivAt x₀
    (ContinuousLinearMap.proj (R := ℂ) i).hasFDerivAt
  convert hcomp; rfl
theorem hasStrictFDerivAt_powVec {n r : ℕ} {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ regularDomain n)
    (hr : 1 ≤ r) : HasStrictFDerivAt (powVec r (n := n)) ((powVecDerivEquiv r hx₀ hr :
      (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) x₀ :=
  (hasFDerivAt_powVec hx₀ hr).fderiv ▸
    (analyticOnNhd_powVec n r x₀ (Set.mem_univ x₀)).hasStrictFDerivAt
/-- `powVec r` is a local biholomorphism at every $x_0 \in \Omega'$ (and on $\Omega$) for $r \ge 1$.
-/
theorem exists_openPartialHomeomorph_powVec {n r : ℕ} (hr : 1 ≤ r) {x₀ : Fin n → ℂ}
    {s : Set (Fin n → ℂ)} (hs : s ∈ nhds x₀) (hx₀ : x₀ ∈ regularDomain n) :
    ∃ Θ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
      ⇑Θ = powVec r (n := n) ∧ x₀ ∈ Θ.source ∧ Θ.source ⊆ s ∧
      AnalyticOnNhd ℂ (powVec r (n := n)) Θ.source ∧ AnalyticOnNhd ℂ Θ.symm Θ.target :=
  (analyticOnNhd_powVec n r x₀ (Set.mem_univ x₀)).exists_openPartialHomeomorph
    (hasFDerivAt_powVec hx₀ hr).fderiv hs
theorem analyticAt_localInverse_powVec {n r : ℕ} (hr : 1 ≤ r) {x₀ : Fin n → ℂ}
    (hx₀ : x₀ ∈ regularDomain n) : AnalyticAt ℂ ((hasStrictFDerivAt_powVec hx₀ hr).localInverse
      (powVec r (n := n)) (powVecDerivEquiv r hx₀ hr) x₀) (powVec r x₀) :=
  HasStrictFDerivAt.analyticAt_localInverse _ (analyticOnNhd_powVec n r x₀ (Set.mem_univ x₀))

theorem isOpenQuotientMap_powVecOnDomain {n r : ℕ} (hr : 1 ≤ r) :
    IsOpenQuotientMap (powVecOnDomain n r) := by
  refine ⟨fun y ↦ ?_, Continuous.subtype_mk ((continuous_powVec n r).comp continuous_subtype_val)
    _, fun W hW ↦ ?_⟩
  · obtain ⟨x, hx, hxy⟩ := powVec_maps_distinctPowDomain_surjOn hr y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  · rw [isOpen_induced_iff] at hW ⊢; rcases hW with ⟨U, hU, rfl⟩
    refine ⟨powVec r '' (U ∩ distinctPowDomain n r), isOpen_iff_mem_nhds.mpr ?_, by ext y; exact
      ⟨fun ⟨x, h, hxy⟩ ↦ ⟨⟨x, h.2⟩, h.1, Subtype.ext hxy⟩,
       fun ⟨x, h, hxy⟩ ↦ ⟨x.1, ⟨h, x.2⟩, congrArg Subtype.val hxy⟩⟩⟩
    rintro y ⟨x₀, ⟨hx₀U, hx₀D⟩, rfl⟩
    obtain ⟨Θ, hΘcoe, hx₀s, hsub, -, -⟩ := exists_openPartialHomeomorph_powVec hr
      ((hU.inter (isOpen_distinctPowDomain n r)).mem_nhds ⟨hx₀U, hx₀D⟩) hx₀D.1
    have hy : powVec r x₀ ∈ Θ.target := by simpa [← hΘcoe] using Θ.map_source hx₀s
    exact Filter.mem_of_superset (Θ.open_target.mem_nhds hy) fun z hz ↦
      ⟨Θ.symm z, hsub (Θ.map_target hz), by rw [← hΘcoe, Θ.right_inv hz]⟩

/-- Quotient homeomorphism $\Omega' / G(r, n) \simeq_t Y' / S_n$ induced by $x \mapsto x^r$. -/
noncomputable def distinctPowQuotientHomeomorph (n r : ℕ) (hr : 1 ≤ r) :
    Quotient (MulAction.orbitRel (grnGroup n r) (distinctPowDomain n r)) ≃ₜ
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (distinctSnDomain n)) := by
  let πX := Quotient.mk (MulAction.orbitRel (grnGroup n r) (distinctPowDomain n r))
  let πY := Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (distinctSnDomain n))
  have hcomp : ∀ x₁ x₂ : distinctPowDomain n r,
      πY (powVecOnDomain n r x₁) = πY (powVecOnDomain n r x₂) ↔ πX x₁ = πX x₂ := fun x₁ x₂ ↦ by
    simpa only [πX, πY, Quotient.eq] using orbitRel_powVec_iff x₁ x₂
  let e : Quotient (MulAction.orbitRel (grnGroup n r) (distinctPowDomain n r)) ≃
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (distinctSnDomain n)) :=
    Equiv.ofBijective (Quotient.lift (fun x ↦ πY (powVecOnDomain n r x)) fun _ _ h ↦
        (hcomp _ _).mpr (Quotient.sound h))
      ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun _ _ h ↦
          Quotient.sound ((Quotient.eq (r := _)).mp ((hcomp _ _).mp h)),
        fun q ↦ Quotient.inductionOn q fun y ↦ let ⟨x, hx⟩ :=
          (isOpenQuotientMap_powVecOnDomain hr).surjective y; ⟨πX x, hx ▸ rfl⟩⟩
  have hoYp : IsOpenQuotientMap (πY ∘ powVecOnDomain n r) :=
    MulAction.isOpenQuotientMap_quotientMk.comp (isOpenQuotientMap_powVecOnDomain hr)
  exact { e with
    continuous_toFun :=
      MulAction.isOpenQuotientMap_quotientMk.isQuotientMap.continuous_iff.mpr hoYp.continuous
    continuous_invFun := hoYp.isQuotientMap.continuous_iff.mpr ((funext fun x ↦
      e.symm_apply_apply (πX x) : e.symm ∘ (πY ∘ powVecOnDomain n r) = πX) ▸
      MulAction.isOpenQuotientMap_quotientMk.continuous) }
@[simp] theorem distinctPowQuotientHomeomorph_mk (n r : ℕ) (hr : 1 ≤ r)
    (x : distinctPowDomain n r) : distinctPowQuotientHomeomorph n r hr
        (Quotient.mk (MulAction.orbitRel (grnGroup n r) (distinctPowDomain n r)) x) =
      Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (distinctSnDomain n))
        (powVecOnDomain n r x) := rfl

section QuotientComplexManifold

open scoped Manifold ContDiff

/-- Open subset $\Omega'$ viewed in `TopologicalSpace.Opens (Fin n → ℂ)` for manifold charts. -/
def distinctPowOpens (n r : ℕ) : TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨distinctPowDomain n r, isOpen_distinctPowDomain n r⟩

/-- Open subset $Y'$ viewed in `TopologicalSpace.Opens (Fin n → ℂ)` for manifold charts. -/
def distinctSnOpens (n : ℕ) : TopologicalSpace.Opens (Fin n → ℂ) :=
  ⟨distinctSnDomain n, isOpen_distinctSnDomain n⟩

/-- Complex manifold charted space on $\Omega'$. -/
noncomputable scoped instance instChartedSpaceDistinctPowDomain (n r : ℕ) :
    ChartedSpace (Fin n → ℂ) (distinctPowDomain n r) :=
  inferInstanceAs (ChartedSpace (Fin n → ℂ) (distinctPowOpens n r))
/-- Complex manifold regularity on $\Omega'$. -/
scoped instance instIsManifoldDistinctPowDomain (n r : ℕ) (m : ℕ∞ω) :
    IsManifold 𝓘(ℂ, Fin n → ℂ) m (distinctPowDomain n r) :=
  inferInstanceAs (IsManifold 𝓘(ℂ, Fin n → ℂ) m (distinctPowOpens n r))
/-- Local compactness of $\Omega'$. -/
scoped instance instLocallyCompactSpaceDistinctPowDomain (n r : ℕ) :
    LocallyCompactSpace (distinctPowDomain n r) :=
  (isOpen_distinctPowDomain n r).locallyCompactSpace
/-- Free action property `IsCancelSMul` for $G(r, n)$ on $\Omega'$. -/
scoped instance instIsCancelSMulGrnDistinctPowDomain (n r : ℕ) :
    IsCancelSMul (grnGroup n r) (distinctPowDomain n r) where
  left_cancel' g _ _ h := Subtype.ext (g.1.injective (congrArg Subtype.val h))
  right_cancel' g₁ g₂ x h := by
    have hfix : (g₁⁻¹ * g₂).1 x.1 = x.1 := by
      change g₁.1⁻¹ (g₂.1 x.1) = x.1
      have hval : g₂.1 x.1 = g₁.1 x.1 := (congrArg Subtype.val h).symm
      rw [hval]; exact g₁.1.left_inv x.1
    exact inv_mul_eq_one.mp <| Subtype.ext <|
      grn_free_on_distinctPowDomain (g₁⁻¹ * g₂).2 x.2 hfix
/-- Proper discontinuity of $G(r, n)$ on $\Omega'$ for $r \ge 1$. -/
scoped instance instProperlyDiscontinuousSMulGrnDistinctPowDomain (n r : ℕ) [NeZero r] :
    ProperlyDiscontinuousSMul (grnGroup n r) (distinctPowDomain n r) :=
  let _ : Finite (grnGroup n r) := grnGroup_finite NeZero.one_le
  Finite.to_properlyDiscontinuousSMul

private lemma contMDiffAt_opens_iff {n : ℕ} {U V : TopologicalSpace.Opens (Fin n → ℂ)}
    {m : ℕ∞ω} {f : U → V} {g : (Fin n → ℂ) → (Fin n → ℂ)}
    (hfg : ∀ x : U, (f x : Fin n → ℂ) = g x.1) {x : U} :
    ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) m f x ↔ ContDiffAt ℂ m g x.1 := by
  rw [show ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) m f x ↔
      ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) m (Subtype.val ∘ f) x from
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := V) f Set.univ x).symm,
    show (Subtype.val ∘ f) = fun z : U ↦ g z.1 from funext hfg,
    contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]

/-- Holomorphy/analyticity of each $g \in G(r, n)$ acting on $\Omega'$. -/
scoped instance instContMDiffConstSMulGrnDistinctPowDomain (n r : ℕ) (m : ℕ∞ω) :
    ContMDiffConstSMul 𝓘(ℂ, Fin n → ℂ) m (grnGroup n r) (distinctPowDomain n r) where
  contMDiff_const_smul g _ := by
    have hL : ContDiff ℂ m (g.1.toLinearMap.toContinuousLinearMap) :=
      g.1.toLinearMap.toContinuousLinearMap.contDiff
    exact (contMDiffAt_opens_iff (U := distinctPowOpens n r) (V := distinctPowOpens n r)
      (fun _ ↦ rfl)).mpr hL.contDiffAt

/-- Complex manifold charted space on $Y'$. -/
noncomputable scoped instance instChartedSpaceDistinctSnDomain (n : ℕ) :
    ChartedSpace (Fin n → ℂ) (distinctSnDomain n) :=
  inferInstanceAs (ChartedSpace (Fin n → ℂ) (distinctSnOpens n))
/-- Complex manifold regularity on $Y'$. -/
scoped instance instIsManifoldDistinctSnDomain (n : ℕ) (m : ℕ∞ω) :
    IsManifold 𝓘(ℂ, Fin n → ℂ) m (distinctSnDomain n) :=
  inferInstanceAs (IsManifold 𝓘(ℂ, Fin n → ℂ) m (distinctSnOpens n))
/-- Local compactness of $Y'$. -/
scoped instance instLocallyCompactSpaceDistinctSnDomain (n : ℕ) :
    LocallyCompactSpace (distinctSnDomain n) :=
  (isOpen_distinctSnDomain n).locallyCompactSpace
/-- Free action property `IsCancelSMul` for $S_n$ on $Y'$. -/
scoped instance instIsCancelSMulPermDistinctSnDomain (n : ℕ) :
    IsCancelSMul (Equiv.Perm (Fin n)) (distinctSnDomain n) where
  left_cancel' σ x₁ x₂ h := Subtype.ext <| funext fun i ↦ by
    have hi : (σ • x₁).1 (σ i) = (σ • x₂).1 (σ i) := congrFun (congrArg Subtype.val h) (σ i)
    simpa [HSMul.hSMul, SMul.smul] using hi
  right_cancel' σ₁ σ₂ y h := by
    have hfix : (fun i ↦ y.1 ((σ₁⁻¹ * σ₂)⁻¹ i)) = y.1 := funext fun i ↦ by
      have hi : y.1 (σ₂⁻¹ (σ₁ i)) = y.1 (σ₁⁻¹ (σ₁ i)) :=
        (congrFun (congrArg Subtype.val h) (σ₁ i)).symm
      simpa [mul_inv_rev] using hi
    exact inv_mul_eq_one.mp (perm_free_on_distinctSnDomain y.2 hfix)
/-- Holomorphy/analyticity of each $\sigma \in S_n$ acting on $Y'$. -/
scoped instance instContMDiffConstSMulPermDistinctSnDomain (n : ℕ) (m : ℕ∞ω) :
    ContMDiffConstSMul 𝓘(ℂ, Fin n → ℂ) m (Equiv.Perm (Fin n)) (distinctSnDomain n) where
  contMDiff_const_smul σ _ := by
    let L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
      (ComplexReflectionGroup.permLinearEquiv (R := ℂ) σ).toLinearMap.toContinuousLinearMap
    exact (contMDiffAt_opens_iff (U := distinctSnOpens n) (V := distinctSnOpens n)
      (fun z ↦ funext fun i ↦ (ComplexReflectionGroup.permLinearEquiv_apply σ z.1 i).symm)).mpr
      L.contDiff.contDiffAt

/-- Complex-analytic regularity of `powVecOnDomain` as a manifold map $\Omega' \to Y'$. -/
theorem contMDiff_powVecOnDomain (n r : ℕ) (m : ℕ∞ω) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) m (powVecOnDomain n r) := fun _ ↦
  (contMDiffAt_opens_iff (U := distinctPowOpens n r) (V := distinctSnOpens n)
    (fun _ ↦ rfl)).mpr ((contDiff_pi.mpr fun i ↦ (contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) i).pow r
    ).contDiffAt)

/-- Quotient biholomorphism $\Omega' / G(r, n) \xrightarrow{\sim} Y' / S_n$ induced by $x \mapsto
x^r$ at every regularity order $m : \mathbb{N}\infty\omega$ (in particular analytic $m = \omega$ and
holomorphic $m = \infty$). -/
noncomputable def distinctPowQuotientBiholomorph (n r : ℕ) [NeZero r] (m : ℕ∞ω) :
    Quotient (MulAction.orbitRel (grnGroup n r) (distinctPowDomain n r)) ≃ₘ^m⟮𝓘(ℂ, Fin n → ℂ),
      𝓘(ℂ, Fin n → ℂ)⟯
      Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (distinctSnDomain n)) := by
  classical
  let hHomeo := distinctPowQuotientHomeomorph n r NeZero.one_le
  let πX := Quotient.mk (MulAction.orbitRel (grnGroup n r) (distinctPowDomain n r))
  let πY := Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (distinctSnDomain n))
  have hto : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) m hHomeo := by
    rw [← (TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, Fin n → ℂ)) (n := m)
      (G := grnGroup n r) (M := distinctPowDomain n r)).contMDiff_comp_iff
      Quotient.mk_surjective le_rfl]
    change ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) m (πY ∘ powVecOnDomain n r)
    exact (TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, Fin n → ℂ)) (n := m)
      (G := Equiv.Perm (Fin n)) (M := distinctSnDomain n)).contMDiff.comp
      (contMDiff_powVecOnDomain n r m)
  have hinv : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) m hHomeo.symm := by
    intro q
    induction q using Quotient.inductionOn with | h y₀ =>
    obtain ⟨x₀, hx₀D, hxy₀⟩ := powVec_maps_distinctPowDomain_surjOn (NeZero.one_le (n := r)) y₀.2
    obtain ⟨Θ, hΘcoe, hx₀s, hsub, -, hsymm⟩ :=
      exists_openPartialHomeomorph_powVec (NeZero.one_le (n := r))
        ((isOpen_distinctPowDomain n r).mem_nhds hx₀D) hx₀D.1
    have hy₀t : y₀.1 ∈ Θ.target := by
      rw [← hxy₀, ← hΘcoe]; exact Θ.map_source hx₀s
    let locInv : distinctSnDomain n → distinctPowDomain n r := fun y ↦
      if hy : y.1 ∈ Θ.target then ⟨Θ.symm y.1, hsub (Θ.map_target hy)⟩ else ⟨x₀, hx₀D⟩
    have hloc_an : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) m locInv y₀ := by
      have hsub_ev : (Subtype.val ∘ locInv : distinctSnDomain n → Fin n → ℂ) =ᶠ[nhds y₀]
          fun y ↦ Θ.symm y.1 := by
        filter_upwards [(Θ.open_target.preimage continuous_subtype_val).mem_nhds hy₀t] with y hy
        dsimp only [Function.comp_def, locInv]
        split_ifs with h
        · rfl
        · exact absurd hy h
      rw [show ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) m locInv y₀ ↔
          ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) m (Subtype.val ∘ locInv) y₀ from
        (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := distinctPowOpens n r)
          locInv Set.univ y₀).symm]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hsub_ev
      exact (contMDiffAt_subtype_iff (U := distinctSnOpens n) (f := Θ.symm) (x := y₀)).mpr
        ((contMDiffAt_iff_contDiffAt (f := Θ.symm) (x := y₀.1)).mpr
          ((hsymm y₀.1 hy₀t).contDiffAt (n := m)))
    have hev_inv : hHomeo.symm ∘ πY =ᶠ[nhds y₀] πX ∘ locInv := by
      filter_upwards [(Θ.open_target.preimage continuous_subtype_val).mem_nhds hy₀t] with y hy
      have hpy : powVecOnDomain n r (locInv y) = y := by
        apply Subtype.ext
        dsimp only [powVecOnDomain, locInv]
        split_ifs with h
        · simpa [← hΘcoe] using Θ.right_inv hy
        · exact absurd hy h
      change hHomeo.symm (πY y) = πX (locInv y)
      conv_lhs => rw [← hpy]
      change hHomeo.symm (hHomeo (πX (locInv y))) = πX (locInv y)
      exact hHomeo.symm_apply_apply (πX (locInv y))
    rw [← (TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, Fin n → ℂ)) (n := m)
      (G := Equiv.Perm (Fin n)) (M := distinctSnDomain n) y₀).contMDiffAt_comp_iff le_rfl]
    exact (((TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, Fin n → ℂ)) (n := m)
      (G := grnGroup n r) (M := distinctPowDomain n r) (locInv y₀)).contMDiffAt).comp y₀
      hloc_an).congr_of_eventuallyEq hev_inv
  exact { toEquiv := hHomeo.toEquiv, contMDiff_toFun := hto, contMDiff_invFun := hinv }

@[simp] theorem distinctPowQuotientBiholomorph_toHomeomorph (n r : ℕ) [NeZero r] (m : ℕ∞ω) :
    (distinctPowQuotientBiholomorph n r m).toHomeomorph =
      distinctPowQuotientHomeomorph n r NeZero.one_le :=
  Homeomorph.ext fun _ ↦ rfl

@[simp] theorem distinctPowQuotientBiholomorph_mk (n r : ℕ) [NeZero r] (m : ℕ∞ω)
    (x : distinctPowDomain n r) :
    distinctPowQuotientBiholomorph n r m
        (Quotient.mk (MulAction.orbitRel (grnGroup n r) (distinctPowDomain n r)) x) =
      Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (distinctSnDomain n))
        (powVecOnDomain n r x) := rfl

/-- Holomorphy (`MDifferentiable`) of the quotient biholomorphism and its inverse. -/
theorem mdifferentiable_distinctPowQuotientBiholomorph (n r : ℕ) [NeZero r] :
    MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (distinctPowQuotientBiholomorph n r ω) ∧
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (distinctPowQuotientBiholomorph n r ω).symm :=
  ⟨(distinctPowQuotientBiholomorph n r ω).contMDiff.mdifferentiable (by simp),
    (distinctPowQuotientBiholomorph n r ω).symm.contMDiff.mdifferentiable (by simp)⟩

/-- Holomorphic descent on quotient manifolds: a $G(r, n)$-invariant function $\phi$ on $\Omega'$
is holomorphic iff its induced map on $\Omega' / G(r, n)$ (equivalently on $Y' / S_n$ via the
quotient biholomorphism) is holomorphic on the complex quotient manifold. -/
theorem holomorphic_quotient_descent_iff {n r : ℕ} [NeZero r] {φ : (Fin n → ℂ) → ℂ}
    (hφ_inv : IsGrnInvariantOn (distinctPowDomain n r) r φ) :
    DifferentiableOn ℂ φ (distinctPowDomain n r) ↔
      MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ)
        (TauCeti.MulAction.orbitRelQuotientLift (G := grnGroup n r)
          (fun x : distinctPowDomain n r ↦ φ x.1)
          fun (g : grnGroup n r) x ↦ hφ_inv g.1 g.2 x.1 x.2) := by
  have hcm : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) ω (fun x : distinctPowDomain n r ↦ φ x.1) ↔
      DifferentiableOn ℂ φ (distinctPowDomain n r) := by
    constructor
    · intro hc x hx
      have hcx := ((contMDiffAt_subtype_iff (U := distinctPowOpens n r) (f := φ)
        (x := ⟨x, hx⟩)).mp (hc ⟨x, hx⟩)).mdifferentiableAt (by simp)
      exact hcx.differentiableAt.differentiableWithinAt
    · intro hd ⟨x, hx⟩
      have han := hd.analyticOnNhd_of_finiteDimensional (isOpen_distinctPowDomain n r) x hx
      exact (contMDiffAt_subtype_iff (U := distinctPowOpens n r) (f := φ)
        (x := ⟨x, hx⟩)).mpr ((contMDiffAt_iff_contDiffAt (f := φ) (x := x)).mpr
          (han.contDiffAt (n := ω)))
  rw [← hcm, ← TauCeti.contMDiff_orbitRelQuotientLift_iff (I := 𝓘(ℂ, Fin n → ℂ))
    (I' := 𝓘(ℂ, ℂ)) (m := ω) (n := ω) (G := grnGroup n r) (M := distinctPowDomain n r) le_rfl,
    TauCeti.contMDiff_iff_mdifferentiable (I := 𝓘(ℂ, Fin n → ℂ)) (I' := 𝓘(ℂ, ℂ))
      (n := ω) (by simp)]

end QuotientComplexManifold

/-- Descended function $\eta(y) := \phi(x)$ (for any $x \in \Omega'$ with $x^r = y$) from a
$G(r, n)$-invariant function $\phi$ on $\Omega'$. -/
noncomputable def descendToSn (r : ℕ) {n : ℕ} (φ : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) : ℂ :=
  by classical exact if h : ∃ x ∈ distinctPowDomain n r, powVec r x = y then φ h.choose else 0
theorem descendToSn_powVec {n r : ℕ} {φ : (Fin n → ℂ) → ℂ}
    (hφ : IsGrnInvariantOn (distinctPowDomain n r) r φ) {x : Fin n → ℂ}
    (hx : x ∈ distinctPowDomain n r) : φ x = descendToSn r φ (powVec r x) := by
  classical
  have hex : ∃ x' ∈ distinctPowDomain n r, powVec r x' = powVec r x := ⟨x, hx, rfl⟩
  simp only [descendToSn, hex, ↓reduceDIte]
  obtain ⟨g, hg, hgx⟩ := exists_grn_smul_eq_of_powVec_eq_perm (r := r) hx.1
    hex.choose_spec.1.1 1 (by rw [hex.choose_spec.2]; ext i; rfl)
  rw [← hgx]; exact (hφ g hg x hx).symm
theorem isSnInvariantOn_descendToSn {n r : ℕ} (hr : 1 ≤ r) {φ : (Fin n → ℂ) → ℂ}
    (hφ : IsGrnInvariantOn (distinctPowDomain n r) r φ) :
    IsSnInvariantOn (distinctSnDomain n) (descendToSn r φ) := by
  intro σ y hy; obtain ⟨x, hx, rfl⟩ := powVec_maps_distinctPowDomain_surjOn hr hy
  have hx' := isGrnStable_distinctPowDomain n r _ (permLinearEquiv_mem_grnGroup σ) x hx
  rw [show (fun k ↦ powVec r x (σ⁻¹ k)) = powVec r (ComplexReflectionGroup.permLinearEquiv σ x)
    from funext fun k ↦ by simp [ComplexReflectionGroup.permLinearEquiv_apply],
    ← descendToSn_powVec hφ hx', ← descendToSn_powVec hφ hx]
  exact hφ _ (permLinearEquiv_mem_grnGroup σ) x hx
theorem differentiableOn_descendToSn {n r : ℕ} (hr : 1 ≤ r) {φ : (Fin n → ℂ) → ℂ}
    (hφ_inv : IsGrnInvariantOn (distinctPowDomain n r) r φ)
    (hφ_diff : DifferentiableOn ℂ φ (distinctPowDomain n r)) :
    DifferentiableOn ℂ (descendToSn r φ) (distinctSnDomain n) := by
  intro y₀ hy₀; obtain ⟨x₀, hx₀, rfl⟩ := powVec_maps_distinctPowDomain_surjOn hr hy₀
  obtain ⟨Θ, hΘcoe, hx₀s, hsub, -, hsymm⟩ := exists_openPartialHomeomorph_powVec hr
    ((isOpen_distinctPowDomain n r).mem_nhds hx₀) hx₀.1
  have hy₀t : powVec r x₀ ∈ Θ.target := by simpa [← hΘcoe] using Θ.map_source hx₀s
  have hev : descendToSn r φ =ᶠ[nhds (powVec r x₀)] fun y ↦ φ (Θ.symm y) := by
    refine Filter.eventually_of_mem (Θ.open_target.mem_nhds hy₀t) fun y hy ↦ ?_
    conv_lhs => rw [← show powVec r (Θ.symm y) = y from by simpa [← hΘcoe] using Θ.right_inv hy]
    exact (descendToSn_powVec hφ_inv (hsub (Θ.map_target hy))).symm
  exact (((hφ_diff.differentiableAt ((isOpen_distinctPowDomain n r).mem_nhds
    (hsub (Θ.map_target hy₀t)))).comp (powVec r x₀)
    (hsymm (powVec r x₀) hy₀t).differentiableAt).congr_of_eventuallyEq
    hev).differentiableWithinAt
theorem descendToSn_unique {n r : ℕ} (hr : 1 ≤ r) {φ η : (Fin n → ℂ) → ℂ}
    (hφ : IsGrnInvariantOn (distinctPowDomain n r) r φ)
    (hη : ∀ x ∈ distinctPowDomain n r, φ x = η (powVec r x)) :
    Set.EqOn η (descendToSn r φ) (distinctSnDomain n) := by
  intro y hy; obtain ⟨x, hx, rfl⟩ := powVec_maps_distinctPowDomain_surjOn hr hy
  rw [← hη x hx, descendToSn_powVec hφ hx]
/-- Every $G(r, n)$-invariant holomorphic function $\phi$ on $\Omega'$ descends uniquely to an
$S_n$-invariant holomorphic function $\eta = \mathrm{descendToSn}\, r\, \phi$ on $Y'$ satisfying
$\phi(x) = \eta(x^r)$. -/
theorem holomorphic_descent_distinctPowDomain {n r : ℕ} (hr : 1 ≤ r) {φ : (Fin n → ℂ) → ℂ}
    (hφ_inv : IsGrnInvariantOn (distinctPowDomain n r) r φ)
    (hφ_diff : DifferentiableOn ℂ φ (distinctPowDomain n r)) :
    DifferentiableOn ℂ (descendToSn r φ) (distinctSnDomain n) ∧
      IsSnInvariantOn (distinctSnDomain n) (descendToSn r φ) ∧
      (∀ x ∈ distinctPowDomain n r, φ x = descendToSn r φ (powVec r x)) ∧
      (∀ η : (Fin n → ℂ) → ℂ, (∀ x ∈ distinctPowDomain n r, φ x = η (powVec r x)) →
        Set.EqOn η (descendToSn r φ) (distinctSnDomain n)) :=
  ⟨differentiableOn_descendToSn hr hφ_inv hφ_diff, isSnInvariantOn_descendToSn hr hφ_inv,
    fun _ hx ↦ descendToSn_powVec hφ_inv hx, fun _ hη ↦ descendToSn_unique hr hφ_inv hη⟩

end HolomorphicDescent

end Papers.arxiv_2608_18139

end
