module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17742.MonodromyDetCofinite
public import Papers.arxiv_2609_17742.QKZIntegralRep

import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import all Papers.arxiv_2609_17742.MultConnection

/-!
# Appendix B Final Assembly: Rank-One Bethe Eigenvectors, Monodromy Eigenbasis, and Non-Vacuity

This module completes the formalization of Appendix B of Tarasov--Varchenko
(`arXiv:2609.17742v2`):

1. **Corollary `\ref{cor:r=1}` (`L2529--2535`)**:
   - Exact identification `betheVecOne_eq_qkzBetheVec` between the rank-one Bethe vector
     `betheVecOne` (`\eqref{mx1}`, `L2519--2522`) and the general Bethe vector `qkzBetheVec`
     (`\eqref{mx0}`) at `r = 1`, together with `satisfiesExplicitMulBAE_one_iff` and
     `qkzMonodromyEigval_one`.
   - `betheVecOne_eigen` and `betheVecOne_eigen_qkzMonodromyGL`: every solution `t^0` to
     `\tilde\Phi_1(t^0; z^0) = 1` in `masterDomain × qkzDomain` yields a common eigenvector
     `betheVecOne` of the qKZ monodromy operators `\tilde K_m(z^0)` with eigenvalue
     `\tilde\Psi_m(t^0; z^0)` (`\eqref{mo psi no}`, `L2487--2489`).
2. **Automatic `qkzDomain` membership**:
   - `IsGenericBasisParams.mem_qkzDomain_one`: the Appendix B.3 genericity hypothesis
     `IsGenericBasisParams μ z0 k` (`\eqref{B:ass}`, `L2541--2549`) automatically implies
     `z0 ∈ qkzDomain q μ p 1` for every `q : ℂ` and every `k`-th root of unity `p`. Note that
     `IsGenericBasisParams` includes `μ m ^ (2 * k) ≠ 1` (`q^{2k Λ_m} ≠ 1`, from `i = m` of
     `\eqref{B:ass}`), which `arXiv:2609.17742v2` still omits at `L2452` (documented in
     `Errata.lean`).
3. **Theorem `\ref{thm:basis}` (`L2450--2463`, eigenvalue sign `+` at `L2460`) and Remark
   (`L2730--2734`)**:
   - `thm_basis_cofinite_kappa`: for every `(μ, z0)` satisfying `IsGenericBasisParams μ z0 k`,
     `q ≠ 0`, `0 < k`, and primitive `k`-th root `p`, for all but finitely many `κ ∈ ℂ`, there
     exist `n` distinct Bethe roots `u : Fin n → ℂ` solving `\tilde\Phi_1(u_i; z^0) = 1` whose
     Bethe vectors `betheVecOne q μ κ p k (u i) z0` are nonzero, form a `Module.Basis (Fin n) ℂ
     (WeightSpace q μ 1)`, are common eigenvectors of `qkzMonodromyOp` (and `qkzMonodromyGL`)
     with eigenvalues `tildePsiOne μ k m (u i) z0`, and have pairwise distinct nonzero
     eigenvalues for every site `m`.
4. **Joint non-vacuity witnesses (`n ≥ 2`, `k ≥ 2`)**:
   - `exists_joint_witness_thm_basis_and_cor_m_eigen` (general `n > 0, k > 0`) and
     `exists_concrete_n2_k2_witness` (`n = 2, k = 2, p = -1, q = 2`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open Polynomial
open scoped BigOperators

/-! ### Part 1: Corollary `\ref{cor:r=1}` (Rank-One Specialization of `cor m eigen`) -/

section CorollaryROne

/-- Exact identification between `betheVecOne` (`\eqref{mx1}`) and `qkzBetheVec` (`\eqref{mx0}`)
at `r = 1`. -/
theorem betheVecOne_eq_qkzBetheVec (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (κ p : ℂ) (k : ℕ)
    (t0 : ℂ) (z0 : Fin n → ℂ) :
    betheVecOne q μ κ p k t0 z0 = qkzBetheVec q μ κ p k (fun _ : Fin 1 ↦ t0) z0 := by
  rw [betheVecOne_def, qkzBetheVec_def, ← Fin.sum_univ_eq_sum_range]
  symm
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin k)) _ _ fun j ↦ ?_
  simp only [Equiv.funUnique_apply, Fin.prod_univ_one]
  have hwt : weightVec q μ (fun u : Fin 1 ↦ p ^ (j u).1 * t0) z0 =
      weightVecOne q μ (p ^ (j 0).1 * t0) z0 := by
    rw [← weightVecOne_eq_weightVec q μ (fun u : Fin 1 ↦ p ^ (j u).1 * t0) z0]
  rw [hwt]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have harg : (fun u : Fin 1 ↦ if u < 0 then p ^ (j u).1 * t0
      else if u = 0 then p ^ a * t0 else t0) = fun _ : Fin 1 ↦ p ^ a * t0 := by
    ext u
    have hu : u = 0 := Subsingleton.elim u 0
    subst hu
    simp
  rw [harg, ← phiOne_eq_masterPhi q μ κ p (fun _ : Fin 1 ↦ p ^ a * t0) z0]

/-- At `r = 1`, the explicit multiplicative Bethe ansatz equation `\eqref{m bae}` reduces to
`\tilde\Phi_1(t^0; z^0) = 1` (`\eqref{BAE}`). -/
theorem satisfiesExplicitMulBAE_one_iff (q : ℂ) {n : ℕ} (μ : Fin n → ℂ) (κ : ℂ) (k : ℕ)
    (t0 : ℂ) (z0 : Fin n → ℂ) :
    SatisfiesExplicitMulBAE q μ κ k (fun _ : Fin 1 ↦ t0) z0 ↔ tildePhiOne μ κ k t0 z0 = 1 := by
  rw [satisfiesExplicitMulBAE_iff, tildePhiOne_def]
  have hempty : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by
    ext j; simp [Subsingleton.elim j 0]
  constructor
  · intro h
    have h0 := h 0
    rw [hempty, Finset.prod_empty, mul_one] at h0
    exact h0
  · intro h l
    have hl : l = 0 := Subsingleton.elim l 0
    subst hl
    rw [hempty, Finset.prod_empty, mul_one]
    exact h

/-- At `r = 1`, `qkzMonodromyEigval` (`\eqref{Mon psi}`) equals `tildePsiOne`
(`\eqref{mo psi no}`). -/
theorem qkzMonodromyEigval_one {n : ℕ} (μ : Fin n → ℂ) (k : ℕ) (m : Fin n)
    (t0 : ℂ) (z0 : Fin n → ℂ) :
    qkzMonodromyEigval μ k m (fun _ : Fin 1 ↦ t0) z0 = tildePsiOne μ k m t0 z0 := by
  rw [qkzMonodromyEigval_def, tildePsiOne_def, Fin.prod_univ_one, div_pow]

/-- **Corollary `\ref{cor:r=1}`** (Appendix B.2, L2529--2535, endomorphism form):
whenever `(t^0, z^0)` lies in `masterDomain × qkzDomain` and solves `\tilde\Phi_1(t^0; z^0) = 1`,
`betheVecOne q μ κ p k t0 z0` is a common eigenvector of the monodromy operators
`qkzMonodromyOp ... m z0` with eigenvalues `tildePsiOne μ k m t0 z0`. -/
theorem betheVecOne_eigen {q : ℂ} {n k : ℕ} {μ : Fin n → ℂ} {κ p t0 : ℂ} {z0 : Fin n → ℂ}
    (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) (hκ : κ ≠ 0) (hp : IsPrimitiveRoot p k) (hk : k ≠ 0)
    (htz : ((fun _ : Fin 1 ↦ t0), z0) ∈ masterDomain q μ p) (hz : z0 ∈ qkzDomain q μ p 1)
    (hbae : tildePhiOne μ κ k t0 z0 = 1) (m : Fin n) :
    qkzMonodromyOp hq hμ κ p k 1 m z0 (betheVecOne q μ κ p k t0 z0) =
      tildePsiOne μ k m t0 z0 • betheVecOne q μ κ p k t0 z0 := by
  rw [betheVecOne_eq_qkzBetheVec, ← qkzMonodromyEigval_one μ k m t0 z0]
  exact qkzBetheVec_eigen hq hμ hκ hp hk htz hz
    ((satisfiesExplicitMulBAE_one_iff q μ κ k t0 z0).mpr hbae) m

/-- **Corollary `\ref{cor:r=1}`** (Appendix B.2, L2529--2535, `GL`-valued form). -/
theorem betheVecOne_eigen_qkzMonodromyGL {q : ℂ} {n k : ℕ} {μ : Fin n → ℂ} {κ p t0 : ℂ}
    {z0 : Fin n → ℂ} (hq : q ≠ 0) (hμ : ∀ i, μ i ≠ 0) (hκ : κ ≠ 0) (hp : IsPrimitiveRoot p k)
    (hk : k ≠ 0) (htz : ((fun _ : Fin 1 ↦ t0), z0) ∈ masterDomain q μ p)
    (hz : z0 ∈ qkzDomain q μ p 1) (hbae : tildePhiOne μ κ k t0 z0 = 1) (m : Fin n) :
    (qkzMonodromyGL hq hμ κ p k 1 m z0 : Module.End ℂ (WeightSpace q μ 1))
        (betheVecOne q μ κ p k t0 z0) =
      tildePsiOne μ k m t0 z0 • betheVecOne q μ κ p k t0 z0 := by
  rw [qkzMonodromyGL_coe_of_mem hq hμ hκ (hp.ne_zero hk) k 1 m hz]
  exact betheVecOne_eigen hq hμ hκ hp hk htz hz hbae m

end CorollaryROne

/-! ### Part 2: `IsGenericBasisParams` Implies `qkzDomain` Membership at `r = 1` -/

section GenericDomain

/-- Under `IsGenericBasisParams μ z0 k` (`\eqref{B:ass}`, Appendix B.3, L2541--2549), for every
`q : ℂ` and every `k`-th root of unity `p` (`p^k = 1`), `z0` automatically lies in
`qkzDomain q μ p 1`. -/
theorem IsGenericBasisParams.mem_qkzDomain_one {q : ℂ} {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ}
    (hp : p ^ k = 1) (hgen : IsGenericBasisParams μ z0 k) :
    z0 ∈ qkzDomain q μ p 1 := by
  refine ⟨hgen.z0_ne_zero, fun i j _ c ↦ ?_⟩
  rw [rMatrixDenom_ne_zero_iff]
  intro s hs
  have hs0 : s = 0 := Nat.lt_one_iff.mp hs
  subst hs0
  simp only [pow_zero, one_mul]
  intro h0
  have heq : μ i * μ j = p ^ c * z0 i / z0 j := sub_eq_zero.mp h0
  have hpc : (p ^ c) ^ k = 1 := by
    rw [← zpow_natCast (p ^ c) k, ← zpow_mul, mul_comm c (k : ℤ), zpow_mul, zpow_natCast, hp,
      one_zpow]
  have hpow : (μ i * μ j) ^ k = z0 i ^ k / z0 j ^ k := by
    rw [heq, div_pow, mul_pow, hpc, one_mul]
  rw [mul_pow] at hpow
  have hμi : μ i ^ k ≠ 0 := pow_ne_zero k (hgen.mu_ne_zero i)
  have hzj : z0 j ^ k ≠ 0 := pow_ne_zero k (hgen.z0_ne_zero j)
  apply ((isGenericBasisParams_iff μ z0 k).mp hgen).2.2.1 i j
  have h1 := congrArg (· * ((μ i ^ k)⁻¹ * z0 j ^ k)) hpow
  have hL : μ i ^ k * μ j ^ k * ((μ i ^ k)⁻¹ * z0 j ^ k) = μ j ^ k * z0 j ^ k := by
    field_simp [hμi]
  have hR : z0 i ^ k / z0 j ^ k * ((μ i ^ k)⁻¹ * z0 j ^ k) = (μ i ^ k)⁻¹ * z0 i ^ k := by
    field_simp [hμi, hzj]
  rw [hL, hR] at h1
  exact h1

/-- For every `n : ℕ`, `k > 0`, `q : ℂ`, and `k`-th root of unity `p`, there exist concrete
parameters `μ, z0 : Fin n → ℂ` simultaneously satisfying `IsGenericBasisParams μ z0 k` and
`z0 ∈ qkzDomain q μ p 1`. -/
theorem exists_generic_params_in_qkzDomain {n k : ℕ} (hk : 0 < k) {q p : ℂ} (hp : p ^ k = 1) :
    ∃ μ z0 : Fin n → ℂ, IsGenericBasisParams μ z0 k ∧ z0 ∈ qkzDomain q μ p 1 := by
  obtain ⟨μ, z0, hgen⟩ := exists_isGenericBasisParams (n := n) hk
  exact ⟨μ, z0, hgen, hgen.mem_qkzDomain_one hp⟩

end GenericDomain

/-! ### Part 3: Theorem `\ref{thm:basis}` and Distinct-Eigenvalues Remark (Appendix B.4) -/

section TheoremBasis

private theorem exists_pow_root_complex_local {k : ℕ} (hk : 0 < k) (y : ℂ) :
    ∃ u : ℂ, u ^ k = y := by
  let P : Polynomial ℂ := Polynomial.X ^ k - Polynomial.C y
  have hdeg : P.degree ≠ 0 := by
    have hnd : P.natDegree = k := by
      have hlt : (Polynomial.C y).natDegree < (Polynomial.X ^ k : Polynomial ℂ).natDegree := by
        rw [natDegree_C, natDegree_X_pow]; exact hk
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    intro h0
    have hnd0 : P.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root P hdeg
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hu
  exact ⟨u, hu⟩

/-- **Theorem `\ref{thm:basis}` (Appendix B, L2450--2463; proof in Appendix B.4, L2678--2728)
and Remark (Appendix B.4, L2730--2734)**:
For any `q ≠ 0`, `k > 0`, primitive `k`-th root of unity `p`, and generic parameters `(μ, z0)`
satisfying `IsGenericBasisParams μ z0 k` (`\eqref{B:ass}`, L2541--2549; note that this includes
`μ m ^ (2 * k) ≠ 1`, i.e., `q^{2k Λ_m} ≠ 1`, which `v2` still omits at L2452, documented in
`Errata.lean`), for all but finitely many `κ ∈ ℂ`:
1. `κ ≠ 0`,
2. there exist `n` distinct Bethe roots `u : Fin n → ℂ` solving `\tilde\Phi_1(u_i; z^0) = 1`
   with `((fun _ ↦ u i), z0) ∈ masterDomain q μ p`,
3. each Bethe vector `betheVecOne q μ κ p k (u i) z0` is nonzero,
4. `fun i ↦ betheVecOne q μ κ p k (u i) z0` forms a `Module.Basis (Fin n) ℂ (WeightSpace q μ 1)`
   (in particular, is linearly independent and spans `WeightSpace q μ 1`),
5. each `betheVecOne q μ κ p k (u i) z0` is a common eigenvector of `qkzMonodromyOp` (and
   `qkzMonodromyGL`) with nonzero eigenvalue `tildePsiOne μ k m (u i) z0` (positive sign at
   L2460 of `arXiv:2609.17742v2`),
6. for every site `m`, the eigenvalues `tildePsiOne μ k m (u i) z0` are pairwise distinct. -/
theorem thm_basis_cofinite_kappa {q : ℂ} {n k : ℕ} {μ z0 : Fin n → ℂ} {p : ℂ}
    (hq : q ≠ 0) (hk : 0 < k) (hp : IsPrimitiveRoot p k)
    (hgen : IsGenericBasisParams μ z0 k) :
    Set.Finite {κ : ℂ | ¬ (κ ≠ 0 ∧
      ∃ u : Fin n → ℂ,
        Function.Injective u ∧
        (∀ i, ((fun _ : Fin 1 ↦ u i), z0) ∈ masterDomain q μ p) ∧
        (∀ i, tildePhiOne μ κ k (u i) z0 = 1) ∧
        (∀ i, betheVecOne q μ κ p k (u i) z0 ≠ 0) ∧
        (∃ b : Module.Basis (Fin n) ℂ (WeightSpace q μ 1),
          ∀ i, b i = betheVecOne q μ κ p k (u i) z0) ∧
        LinearIndependent ℂ (fun i : Fin n ↦ betheVecOne q μ κ p k (u i) z0) ∧
        Submodule.span ℂ (Set.range fun i : Fin n ↦ betheVecOne q μ κ p k (u i) z0) = ⊤ ∧
        (∀ (m : Fin n) (i : Fin n),
          qkzMonodromyOp hq hgen.mu_ne_zero κ p k 1 m z0 (betheVecOne q μ κ p k (u i) z0) =
            tildePsiOne μ k m (u i) z0 • betheVecOne q μ κ p k (u i) z0) ∧
        (∀ (m : Fin n) (i : Fin n), tildePsiOne μ k m (u i) z0 ≠ 0) ∧
        (∀ (m : Fin n) (i j : Fin n), i ≠ j →
          tildePsiOne μ k m (u i) z0 ≠ tildePsiOne μ k m (u j) z0))} := by
  have hz : z0 ∈ qkzDomain q μ p 1 := hgen.mem_qkzDomain_one hp.pow_eq_one
  refine (finite_exceptional_kappa_betheDet hk hp hgen).subset fun κ hκ hgood ↦ hκ ?_
  rcases hgood with ⟨hκ0, _, y, hy_inj, _, _, hy_fac, hall_u⟩
  choose u hu using fun i ↦ exists_pow_root_complex_local hk (y i)
  rcases hall_u u hu with ⟨_, hu_inj, hdom, hBAE, hdet⟩
  have hdet_repr :
      Matrix.det (Matrix.of fun j i : Fin n ↦
        (weightSpaceBasis hq hgen.mu_ne_zero 1).repr
          (betheVecOne q μ κ p k (u i) z0) (finEquivWeightIdxOne n j)) ≠ 0 := by
    simpa only [weightSpaceBasis_repr_betheVecOne] using hdet
  let b : Module.Basis (Fin n) ℂ (WeightSpace q μ 1) :=
    basisOfDetNeZero hq hgen.mu_ne_zero (fun i ↦ betheVecOne q μ κ p k (u i) z0) hdet_repr
  have hb_apply : ∀ i : Fin n, b i = betheVecOne q μ κ p k (u i) z0 := fun i ↦
    basisOfDetNeZero_apply hq hgen.mu_ne_zero _ hdet_repr i
  have hfun_eq : (fun i : Fin n ↦ betheVecOne q μ κ p k (u i) z0) = ⇑b :=
    funext fun i ↦ (hb_apply i).symm
  have hli : LinearIndependent ℂ (fun i : Fin n ↦ betheVecOne q μ κ p k (u i) z0) := by
    rw [hfun_eq]; exact b.linearIndependent
  have hspan : Submodule.span ℂ
      (Set.range fun i : Fin n ↦ betheVecOne q μ κ p k (u i) z0) = ⊤ := by
    rw [hfun_eq]; exact b.span_eq
  refine ⟨hκ0, u, hu_inj, fun i ↦ hdom q i, hBAE, fun i ↦ hli.ne_zero i, ⟨b, hb_apply⟩,
    hli, hspan, ?_, ?_, ?_⟩
  · intro m i
    exact betheVecOne_eigen hq hgen.mu_ne_zero hκ0 hp hk.ne' (hdom q i) hz (hBAE i) m
  · intro m i
    rw [tildePsiOne_def, hu i]
    exact div_ne_zero (hy_fac i m).1 (hy_fac i m).2
  · intro m i j hij
    exact tildePsiOne_ne_of_isGenericBasisParams hgen (fun h ↦ hij (hy_inj h))
      (hu i) (hu j) m (hy_fac i m).2 (hy_fac j m).2

/-- `GL`-valued monodromy form of Theorem `\ref{thm:basis}`: for every `(κ, u)` given by
`thm_basis_cofinite_kappa`, each Bethe vector is also an eigenvector of `qkzMonodromyGL`. -/
theorem betheVecOne_eigen_qkzMonodromyGL_of_generic {q : ℂ} {n k : ℕ} {μ z0 : Fin n → ℂ}
    {p κ t0 : ℂ} (hq : q ≠ 0) (hk : 0 < k) (hp : IsPrimitiveRoot p k)
    (hgen : IsGenericBasisParams μ z0 k) (hκ : κ ≠ 0)
    (htz : ((fun _ : Fin 1 ↦ t0), z0) ∈ masterDomain q μ p)
    (hbae : tildePhiOne μ κ k t0 z0 = 1) (m : Fin n) :
    (qkzMonodromyGL hq hgen.mu_ne_zero κ p k 1 m z0 : Module.End ℂ (WeightSpace q μ 1))
        (betheVecOne q μ κ p k t0 z0) =
      tildePsiOne μ k m t0 z0 • betheVecOne q μ κ p k t0 z0 :=
  betheVecOne_eigen_qkzMonodromyGL hq hgen.mu_ne_zero hκ hp hk.ne' htz
    (hgen.mem_qkzDomain_one hp.pow_eq_one) hbae m

end TheoremBasis

/-! ### Part 4: Joint Non-Vacuity Witnesses for `thm:basis`, `cor:r=1`, and `cor m eigen` -/

section NonVacuity

/-- **Joint non-vacuity of Theorem `\ref{thm:basis}`, Corollary `\ref{cor:r=1}`, and Corollary
`\ref{cor m eigen}`** for every `n > 0`, `k > 0`, `q ≠ 0`, and primitive `k`-th root of unity `p`:
there exist parameters `(μ, z0, κ)` and `n` distinct Bethe roots `u : Fin n → ℂ` simultaneously
inhabiting all hypotheses of `thm_basis_cofinite_kappa`, `betheVecOne_eigen`, and
`qkzBetheVec_eigen` with a full eigenbasis of nonzero Bethe vectors and pairwise distinct nonzero
monodromy eigenvalues. -/
theorem exists_joint_witness_thm_basis_and_cor_m_eigen {n k : ℕ} (hk : 0 < k)
    {q p : ℂ} (hq : q ≠ 0) (hp : IsPrimitiveRoot p k) :
    ∃ (μ z0 : Fin n → ℂ) (hgen : IsGenericBasisParams μ z0 k) (κ : ℂ) (u : Fin n → ℂ),
      κ ≠ 0 ∧
      z0 ∈ qkzDomain q μ p 1 ∧
      Function.Injective u ∧
      (∀ i, ((fun _ : Fin 1 ↦ u i), z0) ∈ masterDomain q μ p) ∧
      (∀ i, SatisfiesExplicitMulBAE q μ κ k (fun _ : Fin 1 ↦ u i) z0) ∧
      (∀ i, tildePhiOne μ κ k (u i) z0 = 1) ∧
      (∀ i, qkzBetheVec q μ κ p k (fun _ : Fin 1 ↦ u i) z0 ≠ 0) ∧
      (∃ b : Module.Basis (Fin n) ℂ (WeightSpace q μ 1),
        ∀ i, b i = betheVecOne q μ κ p k (u i) z0) ∧
      (∀ (m : Fin n) (i : Fin n),
        qkzMonodromyOp hq hgen.mu_ne_zero κ p k 1 m z0 (betheVecOne q μ κ p k (u i) z0) =
          tildePsiOne μ k m (u i) z0 • betheVecOne q μ κ p k (u i) z0) ∧
      (∀ (m : Fin n) (i : Fin n), tildePsiOne μ k m (u i) z0 ≠ 0) ∧
      (∀ (m : Fin n) (i j : Fin n), i ≠ j →
        tildePsiOne μ k m (u i) z0 ≠ tildePsiOne μ k m (u j) z0) := by
  obtain ⟨μ, z0, hgen⟩ := exists_isGenericBasisParams (n := n) hk
  have hfin := thm_basis_cofinite_kappa hq hk hp hgen
  have hne : (Set.univ \ {κ : ℂ | ¬ (κ ≠ 0 ∧
      ∃ u : Fin n → ℂ,
        Function.Injective u ∧
        (∀ i, ((fun _ : Fin 1 ↦ u i), z0) ∈ masterDomain q μ p) ∧
        (∀ i, tildePhiOne μ κ k (u i) z0 = 1) ∧
        (∀ i, betheVecOne q μ κ p k (u i) z0 ≠ 0) ∧
        (∃ b : Module.Basis (Fin n) ℂ (WeightSpace q μ 1),
          ∀ i, b i = betheVecOne q μ κ p k (u i) z0) ∧
        LinearIndependent ℂ (fun i : Fin n ↦ betheVecOne q μ κ p k (u i) z0) ∧
        Submodule.span ℂ (Set.range fun i : Fin n ↦ betheVecOne q μ κ p k (u i) z0) = ⊤ ∧
        (∀ (m : Fin n) (i : Fin n),
          qkzMonodromyOp hq hgen.mu_ne_zero κ p k 1 m z0 (betheVecOne q μ κ p k (u i) z0) =
            tildePsiOne μ k m (u i) z0 • betheVecOne q μ κ p k (u i) z0) ∧
        (∀ (m : Fin n) (i : Fin n), tildePsiOne μ k m (u i) z0 ≠ 0) ∧
        (∀ (m : Fin n) (i j : Fin n), i ≠ j →
          tildePsiOne μ k m (u i) z0 ≠ tildePsiOne μ k m (u j) z0))}).Nonempty :=
    (Set.infinite_univ.sdiff hfin).nonempty
  obtain ⟨κ, _, hgood⟩ := hne
  rw [Set.mem_ofPred_eq, not_not] at hgood
  rcases hgood with ⟨hκ0, u, hu_inj, hdom, hBAE, hvec_ne, hbasis, _, _, heig, hlam_ne, hdist⟩
  refine ⟨μ, z0, hgen, κ, u, hκ0, hgen.mem_qkzDomain_one hp.pow_eq_one, hu_inj, hdom,
    fun i ↦ (satisfiesExplicitMulBAE_one_iff q μ κ k (u i) z0).mpr (hBAE i), hBAE,
    fun i ↦ by rw [← betheVecOne_eq_qkzBetheVec]; exact hvec_ne i, hbasis, heig, hlam_ne, hdist⟩

/-- Concrete nontrivial (`n = 2`, `k = 2`, `p = -1`, `q = 2`) joint non-vacuity witness for
Theorem `\ref{thm:basis}`, Corollary `\ref{cor:r=1}`, Corollary `\ref{cor m eigen}`, and the
Section 1.1 motivating example, with nonzero pairwise distinct monodromy eigenvalues. -/
theorem exists_concrete_n2_k2_witness :
    ∃ (μ z0 : Fin 2 → ℂ) (hgen : IsGenericBasisParams μ z0 2) (κ : ℂ) (u : Fin 2 → ℂ),
      κ ≠ 0 ∧
      z0 ∈ qkzDomain (2 : ℂ) μ (-1) 1 ∧
      Function.Injective u ∧
      (∀ i, ((fun _ : Fin 1 ↦ u i), z0) ∈ masterDomain (2 : ℂ) μ (-1)) ∧
      (∀ i, tildePhiOne μ κ 2 (u i) z0 = 1) ∧
      (∀ i, betheVecOne (2 : ℂ) μ κ (-1) 2 (u i) z0 ≠ 0) ∧
      (∃ b : Module.Basis (Fin 2) ℂ (WeightSpace (2 : ℂ) μ 1),
        ∀ i, b i = betheVecOne (2 : ℂ) μ κ (-1) 2 (u i) z0) ∧
      (∀ (m : Fin 2) (i : Fin 2),
        qkzMonodromyOp (by norm_num : (2 : ℂ) ≠ 0) hgen.mu_ne_zero κ (-1) 2 1 m z0
            (betheVecOne (2 : ℂ) μ κ (-1) 2 (u i) z0) =
          tildePsiOne μ 2 m (u i) z0 • betheVecOne (2 : ℂ) μ κ (-1) 2 (u i) z0) ∧
      (∀ (m : Fin 2) (i : Fin 2), tildePsiOne μ 2 m (u i) z0 ≠ 0) ∧
      (∀ (m : Fin 2) (i j : Fin 2), i ≠ j →
        tildePsiOne μ 2 m (u i) z0 ≠ tildePsiOne μ 2 m (u j) z0) := by
  obtain ⟨μ, z0, hgen, κ, u, hκ0, hz, hu_inj, hdom, _, hBAE, hvec_ne, hbasis, heig, hlam_ne,
      hdist⟩ :=
    exists_joint_witness_thm_basis_and_cor_m_eigen (n := 2) (k := 2) (by decide)
      (by norm_num : (2 : ℂ) ≠ 0) isPrimitiveRoot_neg_one
  refine ⟨μ, z0, hgen, κ, u, hκ0, hz, hu_inj, hdom, hBAE,
    fun i ↦ by rw [betheVecOne_eq_qkzBetheVec]; exact hvec_ne i, hbasis, heig, hlam_ne, hdist⟩

end NonVacuity

end

end Papers.arxiv_2609_17742
