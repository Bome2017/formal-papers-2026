module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Blanco-Chacón, Rodrigo Martín
   Sánchez-Ledesma, Raúl Durán Díaz, "Extensions of root-based attacks against PLWE via
   isomorphisms of rings", arXiv:2607.01340, https://arxiv.org/abs/2607.01340. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2607_01340.ArbitraryFactorization
public import Papers.arxiv_2607_01340.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Vandermonde Isomorphisms and Uniqueness in the Fully-Split Case

Formalization of Appendix A.1 (`main.tex:922-970`) and Appendix A.2 (`main.tex:1411-1557`)
of Blanco-Chacón, Martín Sánchez-Ledesma, and Durán Díaz,
*Extensions of root-based attacks against PLWE via isomorphisms of rings* (`arXiv:2607.01340`).

## Main definitions

* `Papers.arxiv_2607_01340.splitPoly`: the monic split polynomial
  $\prod_{i=1}^N (x - \alpha_i)$.
* `Papers.arxiv_2607_01340.polyQuotCoeffEquiv`: the polynomial-basis coordinate equivalence
  $F[x]/(f(x)) \simeq_F F^N$ for a monic polynomial `f` of degree `N`.
* `Papers.arxiv_2607_01340.splitEvalTupleEquiv`: the CRT evaluation isomorphism
  $F[x]/(\prod_{i=1}^N (x - \alpha_i)) \simeq F^N$.
* `Papers.arxiv_2607_01340.explicitSplitIso`: the explicit Vandermonde ring isomorphism
  $\phi = \phi_2^{-1} \circ \phi_1$ (`main.tex:928-970`).

## Main results

* `Papers.arxiv_2607_01340.splitEvalTupleEquiv_eq_vandermonde_mulVec` and
  `Papers.arxiv_2607_01340.explicitSplitIso_coeffEquiv`: in polynomial coordinates,
  $\phi_1$ acts as $V_f$ and $\phi = \phi_2^{-1} \circ \phi_1$ acts as $V_g^{-1} V_f$
  (`main.tex:947-970`).
* `Papers.arxiv_2607_01340.distinct_corresponding_roots`: Lemma `distintc_roots`
  (`main.tex:1438-1458`), showing that distinct roots $\beta_1 \neq \beta_2$ yield distinct
  corresponding roots $\alpha_{j_1} \neq \alpha_{j_2}$ under any ring isomorphism $\psi$.
* `Papers.arxiv_2607_01340.uniqueness_split_ringEquiv`: Theorem `uniqueness_isomorphism`
  (`main.tex:1420-1432`, `1463-1557`), proving that every ring isomorphism between fully-split
  separable polynomial rings over $\mathbb{F}_q$ has polynomial-basis action
  $V_g^{-1} \cdot V_{f, \sigma}$ for a permutation $\sigma$ of the roots of $f$.
-/

open scoped Polynomial

public section

namespace Papers.arxiv_2607_01340

/-! ### Power-Basis Coordinates and Fully-Split CRT Evaluation -/

/-- The monic fully-split polynomial $\prod_{i=1}^N (x - \alpha_i)$ with roots `α : Fin N → R`. -/
@[nolint defsWithUnderscore]
public noncomputable def splitPoly {R : Type*} [CommRing R] {N : ℕ} (α : Fin N → R) : R[X] :=
  ∏ i : Fin N, (Polynomial.X - Polynomial.C (α i))

/-- `splitPoly α` is monic. -/
public theorem splitPoly_monic {R : Type*} [CommRing R] {N : ℕ} (α : Fin N → R) :
    (splitPoly α).Monic := by
  exact Polynomial.monic_prod_X_sub_C α Finset.univ

/-- `splitPoly α` has degree `N` over a nontrivial commutative ring. -/
public theorem splitPoly_natDegree {R : Type*} [CommRing R] [Nontrivial R] {N : ℕ}
    (α : Fin N → R) : (splitPoly α).natDegree = N := by
  simp [splitPoly]

/-- Evaluating `splitPoly α` at `α i` yields `0`. -/
@[simp]
public theorem splitPoly_eval_root {R : Type*} [CommRing R] {N : ℕ} (α : Fin N → R) (i : Fin N) :
    (splitPoly α).eval (α i) = 0 := by
  rw [splitPoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Algebraic evaluation of `splitPoly α` at `α i` yields `0`. -/
@[simp]
public theorem splitPoly_aeval_root {R : Type*} [CommRing R] {N : ℕ} (α : Fin N → R) (i : Fin N) :
    Polynomial.aeval (α i) (splitPoly α) = 0 := by
  simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- Permuting the enumeration of roots leaves `splitPoly α` unchanged. -/
public theorem splitPoly_comp_equiv {R : Type*} [CommRing R] {N : ℕ}
    (α : Fin N → R) (σ : Equiv.Perm (Fin N)) :
    splitPoly (α ∘ σ) = splitPoly α := by
  exact Equiv.prod_comp σ fun i ↦ Polynomial.X - Polynomial.C (α i)

/-- The polynomial-basis coordinate linear equivalence
$F[x]/(f(x)) \simeq_F F^N$ sending $\sum_{k=0}^{N-1} a_k \bar{x}^k$ to $(a_0, \dotsc, a_{N-1})$,
for a monic polynomial `f` of degree `N`. -/
@[nolint defsWithUnderscore]
public noncomputable def polyQuotCoeffEquiv {F : Type*} [Field F] {N : ℕ}
    (f : F[X]) (hf_monic : f.Monic) (hf_deg : f.natDegree = N) :
    (F[X] ⧸ Ideal.span ({f} : Set F[X])) ≃ₗ[F] (Fin N → F) :=
  let pb : PowerBasis F (AdjoinRoot f) := AdjoinRoot.powerBasis' hf_monic
  let eDim : Fin pb.dim ≃ Fin N := finCongr (by rw [AdjoinRoot.powerBasis'_dim, hf_deg])
  (pb.basis.equivFun).trans (LinearEquiv.funCongrLeft F F eDim.symm)

/-- Inverse of `polyQuotCoeffEquiv`: builds the coset of $\sum_{j=0}^{N-1} c_j x^j$. -/
public theorem polyQuotCoeffEquiv_symm_apply {F : Type*} [Field F] {N : ℕ}
    (f : F[X]) (hf_monic : f.Monic) (hf_deg : f.natDegree = N) (c : Fin N → F) :
    (polyQuotCoeffEquiv f hf_monic hf_deg).symm c =
      Ideal.Quotient.mk (Ideal.span ({f} : Set F[X]))
        (∑ j : Fin N, Polynomial.C (c j) * Polynomial.X ^ j.1) := by
  let pb : PowerBasis F (AdjoinRoot f) := AdjoinRoot.powerBasis' hf_monic
  let eDim : Fin pb.dim ≃ Fin N := finCongr (by rw [AdjoinRoot.powerBasis'_dim, hf_deg])
  change pb.basis.equivFun.symm (c ∘ eDim) =
    Ideal.Quotient.mk (Ideal.span ({f} : Set F[X]))
      (∑ j : Fin N, Polynomial.C (c j) * Polynomial.X ^ j.1)
  rw [Module.Basis.equivFun_symm_apply]
  have hsum : ∑ i : Fin pb.dim, (c ∘ eDim) i • pb.basis i =
      ∑ j : Fin N, c j • pb.basis (eDim.symm j) := by
    refine Fintype.sum_equiv eDim _ _ fun i ↦ ?_
    simp
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hval : (eDim.symm j : ℕ) = j.1 := by simp [eDim]
  rw [pb.basis_eq_pow, hval, AdjoinRoot.powerBasis'_gen, Algebra.smul_def]
  change (AdjoinRoot.of f (c j)) * (AdjoinRoot.root f) ^ j.1 =
    AdjoinRoot.mk f (Polynomial.C (c j) * Polynomial.X ^ j.1)
  rw [map_mul, map_pow]
  rfl

/-- Applying `polyQuotCoeffEquiv` to the coset of $\sum_{j=0}^{N-1} c_j x^j$ recovers `c`. -/
public theorem polyQuotCoeffEquiv_mk_sum {F : Type*} [Field F] {N : ℕ}
    (f : F[X]) (hf_monic : f.Monic) (hf_deg : f.natDegree = N) (c : Fin N → F) :
    polyQuotCoeffEquiv f hf_monic hf_deg
      (Ideal.Quotient.mk (Ideal.span ({f} : Set F[X]))
        (∑ j : Fin N, Polynomial.C (c j) * Polynomial.X ^ j.1)) = c := by
  rw [← polyQuotCoeffEquiv_symm_apply f hf_monic hf_deg c]
  exact (polyQuotCoeffEquiv f hf_monic hf_deg).apply_symm_apply c

/-- Evaluating `x` at a root `r` of `f` equals $\sum_{j=0}^{N-1} a_j r^j$ where `a` is the
coordinate vector of `x` in the power basis. -/
public theorem evalQuotHom_eq_sum_coeffEquiv {q : ℕ} [Fact (Nat.Prime q)] {N : ℕ}
    (f : (ZMod q)[X]) (hf_monic : f.Monic) (hf_deg : f.natDegree = N)
    {r : ZMod q} (hr : Polynomial.aeval r f = 0)
    (x : (ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) :
    evalQuotHom f r hr x =
      ∑ j : Fin N, polyQuotCoeffEquiv f hf_monic hf_deg x j * r ^ j.1 := by
  let c := polyQuotCoeffEquiv f hf_monic hf_deg x
  have hx : x = Ideal.Quotient.mk (Ideal.span ({f} : Set (ZMod q)[X]))
      (∑ j : Fin N, Polynomial.C (c j) * Polynomial.X ^ j.1) := by
    rw [← polyQuotCoeffEquiv_symm_apply f hf_monic hf_deg c]
    exact ((polyQuotCoeffEquiv f hf_monic hf_deg).symm_apply_apply x).symm
  conv_lhs => rw [hx]
  rw [evalQuotHom_mk, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [c]

private noncomputable def quotXSubCEquiv {F : Type*} [Field F] (a : F) :
    (F[X] ⧸ Ideal.span ({Polynomial.X - Polynomial.C a} : Set F[X])) ≃+* F :=
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift (Ideal.span ({Polynomial.X - Polynomial.C a} : Set F[X]))
      (Polynomial.evalRingHom a) fun p hp ↦ by
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨r, rfl⟩
        simp)
    ((Ideal.Quotient.mk (Ideal.span ({Polynomial.X - Polynomial.C a} : Set F[X]))).comp
      Polynomial.C)
    (by
      ext c
      simp)
    (by
      apply Ideal.Quotient.ringHom_ext
      apply Polynomial.ringHom_ext'
      · ext c; simp
      · simp only [RingHom.comp_apply, RingHom.id_apply, Ideal.Quotient.lift_mk,
          Polynomial.coe_evalRingHom, Polynomial.eval_X]
        rw [Ideal.Quotient.eq]
        have hmem : Polynomial.C a - Polynomial.X ∈
            Ideal.span ({Polynomial.X - Polynomial.C a} : Set F[X]) := by
          rw [Ideal.mem_span_singleton]
          exact ⟨-1, by ring⟩
        exact hmem)

private theorem splitPoly_pairwise_isCoprime {F : Type*} [Field F] {N : ℕ}
    {α : Fin N → F} (hα : Function.Injective α) :
    Pairwise (Function.onFun IsCoprime fun i : Fin N ↦ Polynomial.X - Polynomial.C (α i)) := by
  intro i j hij
  refine (Polynomial.irreducible_X_sub_C (α i)).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  have hroot : (Polynomial.X - Polynomial.C (α j)).eval (α i) = 0 :=
    Polynomial.dvd_iff_isRoot.mp hdvd
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hroot
  exact hij (hα hroot)

private theorem splitPoly_span_pairwise_isCoprime {F : Type*} [Field F] {N : ℕ}
    {α : Fin N → F} (hα : Function.Injective α) :
    Pairwise (Function.onFun IsCoprime
      fun i : Fin N ↦ Ideal.span ({Polynomial.X - Polynomial.C (α i)} : Set F[X])) :=
  fun _ _ hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr (splitPoly_pairwise_isCoprime hα hij)

private theorem splitPoly_span_eq_iInf {F : Type*} [Field F] {N : ℕ}
    {α : Fin N → F} (hα : Function.Injective α) :
    Ideal.span ({splitPoly α} : Set F[X]) =
      ⨅ i : Fin N, Ideal.span ({Polynomial.X - Polynomial.C (α i)} : Set F[X]) := by
  rw [splitPoly]
  exact (Ideal.iInf_span_singleton fun _ _ hij ↦ splitPoly_pairwise_isCoprime hα hij).symm

/-- The CRT evaluation ring isomorphism
$\phi_1 \colon F[x]/(\prod_{i=1}^N (x - \alpha_i)) \simeq F^N$ sending
$\bar{p} \mapsto (p(\alpha_1), \dotsc, p(\alpha_N))$ (`main.tex:931-934`, `947`). -/
@[nolint defsWithUnderscore]
public noncomputable def splitEvalTupleEquiv {F : Type*} [Field F] {N : ℕ}
    (α : Fin N → F) (hα : Function.Injective α) :
    (F[X] ⧸ Ideal.span ({splitPoly α} : Set F[X])) ≃+* (Fin N → F) :=
  ((Ideal.quotEquivOfEq (splitPoly_span_eq_iInf hα)).trans
    (Ideal.quotientInfRingEquivPiQuotient
      (fun i : Fin N ↦ Ideal.span ({Polynomial.X - Polynomial.C (α i)} : Set F[X]))
      (splitPoly_span_pairwise_isCoprime hα))).trans
    (RingEquiv.piCongrRight fun i ↦ quotXSubCEquiv (α i))

/-- Action of `splitEvalTupleEquiv` on a polynomial coset (`main.tex:947`):
$\phi_1(\bar{p})_i = p(\alpha_i)$. -/
@[simp]
public theorem splitEvalTupleEquiv_mk {F : Type*} [Field F] {N : ℕ}
    (α : Fin N → F) (hα : Function.Injective α) (p : F[X]) (i : Fin N) :
    splitEvalTupleEquiv α hα (Ideal.Quotient.mk _ p) i = p.eval (α i) := by
  simp only [splitEvalTupleEquiv, RingEquiv.trans_apply, RingEquiv.piCongrRight_apply,
    Ideal.quotEquivOfEq_mk, Ideal.quotientInfRingEquivPiQuotient_mk_apply]
  simp [quotXSubCEquiv]

/-- Matrix representation of $\phi_1$ (`main.tex:950`): in polynomial coordinates,
$\phi_1(a(x)) = V_f \cdot \mathbf{a}$. -/
public theorem splitEvalTupleEquiv_eq_vandermonde_mulVec {F : Type*} [Field F] {N : ℕ}
    (α : Fin N → F) (hα : Function.Injective α)
    (x : F[X] ⧸ Ideal.span ({splitPoly α} : Set F[X])) :
    splitEvalTupleEquiv α hα x =
      (Matrix.vandermonde α).mulVec
        (polyQuotCoeffEquiv (splitPoly α) (splitPoly_monic α) (splitPoly_natDegree α) x) := by
  let c := polyQuotCoeffEquiv (splitPoly α) (splitPoly_monic α) (splitPoly_natDegree α) x
  have hx : x = Ideal.Quotient.mk (Ideal.span ({splitPoly α} : Set F[X]))
      (∑ j : Fin N, Polynomial.C (c j) * Polynomial.X ^ j.1) := by
    rw [← polyQuotCoeffEquiv_symm_apply (splitPoly α) (splitPoly_monic α)
      (splitPoly_natDegree α) c]
    exact ((polyQuotCoeffEquiv (splitPoly α) (splitPoly_monic α)
      (splitPoly_natDegree α)).symm_apply_apply x).symm
  ext i
  conv_lhs => rw [hx]
  rw [splitEvalTupleEquiv_mk]
  have heval : Polynomial.eval (α i) (∑ j : Fin N, Polynomial.C (c j) * Polynomial.X ^ j.1) =
      ∑ j : Fin N, Polynomial.eval (α i) (Polynomial.C (c j) * Polynomial.X ^ j.1) :=
    map_sum (Polynomial.evalRingHom (α i)) _ _
  rw [heval]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The explicit Vandermonde ring isomorphism
$\phi := \phi_2^{-1} \circ \phi_1 \colon F[x]/(\prod (x - \alpha_i)) \simeq
F[x]/(\prod (x - \beta_i))$ (`main.tex:928-970`). -/
@[nolint defsWithUnderscore]
public noncomputable def explicitSplitIso {F : Type*} [Field F] {N : ℕ}
    (α β : Fin N → F) (hα : Function.Injective α) (hβ : Function.Injective β) :
    (F[X] ⧸ Ideal.span ({splitPoly α} : Set F[X])) ≃+*
      (F[X] ⧸ Ideal.span ({splitPoly β} : Set F[X])) :=
  (splitEvalTupleEquiv α hα).trans (splitEvalTupleEquiv β hβ).symm

/-- Appendix A.1 (`main.tex:969`): in polynomial coordinates, the explicit isomorphism
$\phi = \phi_2^{-1} \circ \phi_1$ acts by left multiplication with $V_g^{-1} \cdot V_f$. -/
public theorem explicitSplitIso_coeffEquiv {F : Type*} [Field F] {N : ℕ}
    (α β : Fin N → F) (hα : Function.Injective α) (hβ : Function.Injective β)
    (x : F[X] ⧸ Ideal.span ({splitPoly α} : Set F[X])) :
    polyQuotCoeffEquiv (splitPoly β) (splitPoly_monic β) (splitPoly_natDegree β)
        (explicitSplitIso α β hα hβ x) =
      ((Matrix.vandermonde β)⁻¹ * Matrix.vandermonde α).mulVec
        (polyQuotCoeffEquiv (splitPoly α) (splitPoly_monic α) (splitPoly_natDegree α) x) := by
  have hdet : IsUnit (Matrix.vandermonde β).det :=
    (Matrix.det_vandermonde_ne_zero_iff.mpr hβ).isUnit
  have heq : splitEvalTupleEquiv β hβ (explicitSplitIso α β hα hβ x) =
      splitEvalTupleEquiv α hα x := by
    simp [explicitSplitIso]
  rw [splitEvalTupleEquiv_eq_vandermonde_mulVec β hβ,
    splitEvalTupleEquiv_eq_vandermonde_mulVec α hα] at heq
  have hmul := congrArg (Matrix.mulVec (Matrix.vandermonde β)⁻¹) heq
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_mulVec] at hmul
  exact hmul

/-! ### Appendix A.2: Lemma `distintc_roots` and Theorem `uniqueness_isomorphism` -/

/-- Lemma `distintc_roots` (`main.tex:1438-1458`): for distinct roots $\beta_{i_1} \neq \beta_{i_2}$
of $g(x)$, the corresponding roots $\alpha_{j_1}, \alpha_{j_2}$ of $f(x)$ defined by
$\mathrm{ev}_{\alpha_{j_i}} = \mathrm{ev}_{\beta_i} \circ \psi$ are distinct. -/
public theorem distinct_corresponding_roots {q : ℕ} [Fact (Nat.Prime q)] {N : ℕ}
    (α β : Fin N → ZMod q) (hβ : Function.Injective β)
    (ψ : ((ZMod q)[X] ⧸ Ideal.span ({splitPoly α} : Set (ZMod q)[X])) ≃+*
      ((ZMod q)[X] ⧸ Ideal.span ({splitPoly β} : Set (ZMod q)[X])))
    (α' : Fin N → ZMod q) (hα' : ∀ i, Polynomial.aeval (α' i) (splitPoly α) = 0)
    (heq : ∀ i, evalQuotHom (splitPoly α) (α' i) (hα' i) =
      (evalQuotHom (splitPoly β) (β i) (splitPoly_aeval_root β i)).comp ψ.toRingHom)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) :
    α' i₁ ≠ α' i₂ := by
  intro heq_roots
  let p : (ZMod q)[X] ⧸ Ideal.span ({splitPoly β} : Set (ZMod q)[X]) :=
    Ideal.Quotient.mk _ Polynomial.X
  let r := ψ.symm p
  have h1 : evalQuotHom (splitPoly α) (α' i₁) (hα' i₁) r = β i₁ := by
    have := congrFun (congrArg DFunLike.coe (heq i₁)) r
    simpa [r, p] using this
  have h2 : evalQuotHom (splitPoly α) (α' i₂) (hα' i₂) r = β i₂ := by
    have := congrFun (congrArg DFunLike.coe (heq i₂)) r
    simpa [r, p] using this
  have hsame : evalQuotHom (splitPoly α) (α' i₁) (hα' i₁) r =
      evalQuotHom (splitPoly α) (α' i₂) (hα' i₂) r := by
    rcases Ideal.Quotient.mk_surjective r with ⟨qpoly, hqpoly⟩
    rw [← hqpoly]
    simp [heq_roots]
  rw [h1, h2] at hsame
  exact hne (hβ hsame)

/-- Theorem `uniqueness_isomorphism` (`main.tex:1420-1432`, `1463-1557`):
for fully-split separable polynomials $f(x) = \prod_{i=1}^N (x - \alpha_i)$ and
$g(x) = \prod_{i=1}^N (x - \beta_i)$ over $\mathbb{F}_q$, *every* ring isomorphism
$\psi \colon \mathbb{F}_q[x]/(f(x)) \simeq \mathbb{F}_q[x]/(g(x))$ acts on polynomial coordinates
as $V_g^{-1} \cdot V_{f,\sigma}$ for a unique permutation $\sigma$ of the roots of $f$. -/
public theorem uniqueness_split_ringEquiv {q : ℕ} [Fact (Nat.Prime q)] {N : ℕ}
    (α β : Fin N → ZMod q) (hβ : Function.Injective β)
    (ψ : ((ZMod q)[X] ⧸ Ideal.span ({splitPoly α} : Set (ZMod q)[X])) ≃+*
      ((ZMod q)[X] ⧸ Ideal.span ({splitPoly β} : Set (ZMod q)[X]))) :
    ∃ σ : Equiv.Perm (Fin N),
      (∀ x,
        polyQuotCoeffEquiv (splitPoly β) (splitPoly_monic β) (splitPoly_natDegree β) (ψ x) =
          ((Matrix.vandermonde β)⁻¹ * Matrix.vandermonde (α ∘ σ)).mulVec
            (polyQuotCoeffEquiv (splitPoly α) (splitPoly_monic α) (splitPoly_natDegree α) x)) ∧
      (∀ i, evalQuotHom (splitPoly α) (α (σ i)) (splitPoly_aeval_root α (σ i)) =
        (evalQuotHom (splitPoly β) (β i) (splitPoly_aeval_root β i)).comp ψ.toRingHom) := by
  have hex : ∀ i : Fin N, ∃ (r : ZMod q) (hr : Polynomial.aeval r (splitPoly α) = 0),
      (evalQuotHom (splitPoly β) (β i) (splitPoly_aeval_root β i)).comp ψ.toRingHom =
        evalQuotHom (splitPoly α) r hr :=
    fun i ↦ ringHom_eq_evalQuotHom (splitPoly α)
      ((evalQuotHom (splitPoly β) (β i) (splitPoly_aeval_root β i)).comp ψ.toRingHom)
  choose α' hα' heq_raw using hex
  have heq : ∀ i, evalQuotHom (splitPoly α) (α' i) (hα' i) =
      (evalQuotHom (splitPoly β) (β i) (splitPoly_aeval_root β i)).comp ψ.toRingHom :=
    fun i ↦ (heq_raw i).symm
  have hmem : ∀ i : Fin N, ∃ j : Fin N, α' i = α j := by
    intro i
    have hroot : (splitPoly α).eval (α' i) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hα' i
    rw [splitPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
    rcases hroot with ⟨j, _, hj⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
    exact ⟨j, hj⟩
  choose f_idx hf_idx using hmem
  have hα'_inj : Function.Injective α' := fun i₁ i₂ h ↦ by
    by_contra hne
    exact distinct_corresponding_roots α β hβ ψ α' hα' heq hne h
  have hf_inj : Function.Injective f_idx := fun i₁ i₂ h ↦ by
    apply hα'_inj
    rw [hf_idx i₁, hf_idx i₂, h]
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective f_idx (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_eq : ∀ i, α (σ i) = α' i := fun i ↦ (hf_idx i).symm
  have hdet : IsUnit (Matrix.vandermonde β).det :=
    (Matrix.det_vandermonde_ne_zero_iff.mpr hβ).isUnit
  refine ⟨σ, fun x ↦ ?_, fun i ↦ ?_⟩
  · have hmat :
        (Matrix.vandermonde β).mulVec
            (polyQuotCoeffEquiv (splitPoly β) (splitPoly_monic β) (splitPoly_natDegree β) (ψ x)) =
          (Matrix.vandermonde (α ∘ σ)).mulVec
            (polyQuotCoeffEquiv (splitPoly α) (splitPoly_monic α) (splitPoly_natDegree α) x) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Function.comp_apply]
      have hcomm : ∀ (v : Fin N → ZMod q) (r : ZMod q),
          (∑ j : Fin N, r ^ j.1 * v j) = ∑ j : Fin N, v j * r ^ j.1 :=
        fun v r ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm, hcomm, ← evalQuotHom_eq_sum_coeffEquiv (splitPoly β) (splitPoly_monic β)
        (splitPoly_natDegree β) (splitPoly_aeval_root β i) (ψ x),
        ← evalQuotHom_eq_sum_coeffEquiv (splitPoly α) (splitPoly_monic α)
        (splitPoly_natDegree α) (splitPoly_aeval_root α (σ i)) x]
      have hstep := congrFun (congrArg DFunLike.coe (heq i)) x
      have hsame : evalQuotHom (splitPoly α) (α (σ i)) (splitPoly_aeval_root α (σ i)) x =
          evalQuotHom (splitPoly α) (α' i) (hα' i) x := by
        rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
        simp [hσ_eq i]
      rw [hsame, hstep]
      rfl
    have hmul := congrArg (Matrix.mulVec (Matrix.vandermonde β)⁻¹) hmat
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec] at hmul
    exact hmul
  · apply RingHom.ext
    intro x
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    have hstep := congrFun (congrArg DFunLike.coe (heq i)) (Ideal.Quotient.mk _ p)
    simpa [hσ_eq i] using hstep

/-- Joint non-vacuity witness for the fully-split uniqueness theorem (`main.tex:1420-1432`):
over $\mathbb{F}_5$, the polynomials $f(x) = (x - 1)(x - 4)$ and $g(x) = (x - 2)(x - 3)$ are
reductions of the monic irreducible integer polynomials $x^2 + 4$ and $x^2 + 1$, have distinct
roots, and admit an explicit Vandermonde ring isomorphism. -/
public theorem witness_fully_split_iso_f5 :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let α : Fin 2 → ZMod 5 := ![1, 4]
    let β : Fin 2 → ZMod 5 := ![2, 3]
    Function.Injective α ∧ Function.Injective β ∧
      splitPoly α = (Polynomial.X ^ 2 + 4 : ℤ[X]).map (Int.castRingHom (ZMod 5)) ∧
      splitPoly β = (Polynomial.X ^ 2 + 1 : ℤ[X]).map (Int.castRingHom (ZMod 5)) ∧
      Nonempty (((ZMod 5)[X] ⧸ Ideal.span ({splitPoly α} : Set (ZMod 5)[X])) ≃+*
        ((ZMod 5)[X] ⧸ Ideal.span ({splitPoly β} : Set (ZMod 5)[X]))) := by
  intro _ α β
  have hα : Function.Injective α := by
    intro i j hij
    have hv := congrArg ZMod.val hij
    fin_cases i <;> fin_cases j
    · rfl
    · change (1 : ℕ) = 4 at hv; omega
    · change (4 : ℕ) = 1 at hv; omega
    · rfl
  have hβ : Function.Injective β := by
    intro i j hij
    have hv := congrArg ZMod.val hij
    fin_cases i <;> fin_cases j
    · rfl
    · change (2 : ℕ) = 3 at hv; omega
    · change (3 : ℕ) = 2 at hv; omega
    · rfl
  refine ⟨hα, hβ, ?_, ?_, ⟨explicitSplitIso α β hα hβ⟩⟩
  · have hZ : ((Polynomial.X - 1) * (Polynomial.X - 4) : ℤ[X]) =
        (Polynomial.X ^ 2 + 4 : ℤ[X]) - 5 * Polynomial.X := by ring
    have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod 5))) hZ
    have h50 : (5 : (ZMod 5)[X]) = 0 := by
      rw [← Polynomial.C_ofNat 5, ← Polynomial.C_0]
      exact congrArg Polynomial.C (ZMod.val_injective 5 rfl)
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_ofNat, Polynomial.map_add, Polynomial.map_pow] at hmap
    rw [h50, zero_mul, sub_zero] at hmap
    simpa only [splitPoly, α, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.C_1, Polynomial.C_ofNat, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat] using hmap
  · have hZ : ((Polynomial.X - 2) * (Polynomial.X - 3) : ℤ[X]) =
        (Polynomial.X ^ 2 + 1 : ℤ[X]) + 5 * (1 - Polynomial.X) := by ring
    have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod 5))) hZ
    have h50 : (5 : (ZMod 5)[X]) = 0 := by
      rw [← Polynomial.C_ofNat 5, ← Polynomial.C_0]
      exact congrArg Polynomial.C (ZMod.val_injective 5 rfl)
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_ofNat, Polynomial.map_add, Polynomial.map_pow] at hmap
    rw [h50, zero_mul, add_zero] at hmap
    simpa only [splitPoly, β, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.C_ofNat, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one] using hmap

end Papers.arxiv_2607_01340
