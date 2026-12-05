module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Fransson, A. P. Sowa,
   "Entanglement-Inducing Quantum Markov Processes", arXiv:2609.21438 (v1),
   https://arxiv.org/abs/2609.21438. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21438.SchrodingerDirichlet

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Mixed-State Gen-Boson Transform, SDE, Erratum 3, No-Signalling, and Coherence Amplification

This module formalizes Section 4.2 of J. Fransson and A. P. Sowa: the repaired mixed-state
gen-boson transform $\mathcal{B}_\rho$, pure-state reduction $\mathcal{B}_{\rho_\psi} =
\mathcal{B}_\psi \mathcal{B}_\psi^\dagger$, lifting of the pure-state Schrödinger--Dirichlet
equation to the mixed-state von Neumann--Dirichlet equation,
**Erratum 3** on the swapped operator indices in `\label{Gene_boson_transform_rho}`, the
no-signalling locality property, and the explicit single-prime coherence-amplification commutator
(lines 815--857).

## Main declarations

- `DensityMatrix`, `rankOneOp`, `ketBra`, `densityOp`, `pureDensity`, `pureGenBosonCreate`,
  `pureGenBosonAnnih`, `pureGenBosonOp`, `mixedGenBosonOp`, `mixedGenBosonOpLiteral`, `opComm`:
  finitely supported density matrices and pure- and mixed-state gen-boson transforms.
- `mixedGenBosonOp_pureDensity`, `SatisfiesMixedSDE`, `pureSDE_lifts_to_mixedSDE`: pure-state
  reduction and lifting of the pure-state SDE to the mixed-state SDE.
- `erratum_mixedGenBoson_swapped_indices`: **Erratum 3** counterexamples on normalized pure states
  showing that the literal formula $\sum_{m,n} \rho_{m,n} \hat{b}_m \hat{b}_n^\dagger$ disagrees
  with $\mathcal{B}_\psi \mathcal{B}_\psi^\dagger$ both as an operator and inside the commutator.
- `mixedSDE_no_signalling`, `coherenceDensity`, `mixedGenBosonOp_coherenceDensity`,
  `opComm_coherenceDensity`, `inner_opComm_coherenceDensity`: no-signalling locality and exact
  coherence-amplification commutator computation.

## Source correspondence

Formalizes Section 4.2 of J. Fransson and A. P. Sowa, *Entanglement-Inducing Quantum Markov
Processes*, `arXiv:2609.21438v1` (`\label{Gene_boson_transform_rho}`, lines 776--858).

## Formalization Notes

Documents **Erratum 3** (`\label{Gene_boson_transform_rho}`, line 784): the literal formula
$\sum_{m,n} \rho_{m,n} \hat{b}_m \hat{b}_n^\dagger$ swaps the indices $(m, n)$ relative to
$\mathcal{B}_\psi \mathcal{B}_\psi^\dagger = \sum_{m,n} x_m \overline{x_n} \hat{b}_n
\hat{b}_m^\dagger$; the repaired transform is $\mathcal{B}_\rho = \sum_{m,n} \rho_{m,n}
\hat{b}_n \hat{b}_m^\dagger = \sum_{m,n} \rho_{n,m} \hat{b}_m \hat{b}_n^\dagger$.
-/

public section

namespace Papers.arxiv_2609_21438

open scoped BigOperators ComplexConjugate InnerProductSpace Real

/-! ### Section 1: Density Matrices, Pure/Mixed Gen-Boson Transforms, and Erratum 3 -/

/-- Finitely supported density matrix $\rho = \sum_{m, n} \rho_{m, n} |m\rangle \langle n|$. -/
abbrev DensityMatrix := ℕ+ × ℕ+ →₀ ℂ

/-- Rank-one bounded operator $|u\rangle \langle v|$ acting on `FockSpace` via
$\psi \mapsto \langle v, \psi \rangle u$. -/
noncomputable def rankOneOp (u v : FockSpace) : FockSpace →L[ℂ] FockSpace :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟪v, ψ⟫_ℂ • u
      map_add' := fun ψ₁ ψ₂ ↦ by rw [inner_add_right, add_smul]
      map_smul' := fun c ψ ↦ by rw [inner_smul_right, RingHom.id_apply, smul_smul] }
    (‖v‖ * ‖u‖)
    (fun ψ ↦ by
      change ‖⟪v, ψ⟫_ℂ • u‖ ≤ ‖v‖ * ‖u‖ * ‖ψ‖
      rw [norm_smul]
      calc ‖⟪v, ψ⟫_ℂ‖ * ‖u‖ ≤ (‖v‖ * ‖ψ‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (norm_inner_le_norm v ψ) (norm_nonneg u)
        _ = ‖v‖ * ‖u‖ * ‖ψ‖ := by ring)

@[simp]
theorem rankOneOp_apply (u v ψ : FockSpace) : rankOneOp u v ψ = ⟪v, ψ⟫_ℂ • u := by
  rfl

theorem comp_rankOneOp (A : FockSpace →L[ℂ] FockSpace) (u v : FockSpace) :
    A ∘L rankOneOp u v = rankOneOp (A u) v := by
  ext ψ k; simp [ContinuousLinearMap.comp_apply, map_smul]

theorem rankOneOp_comp (u v : FockSpace) (A : FockSpace →L[ℂ] FockSpace) :
    rankOneOp u v ∘L A = rankOneOp u (A.adjoint v) := by
  ext ψ k
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Elementary matrix unit $|m\rangle \langle n|$ on `FockSpace`. -/
noncomputable def ketBra (m n : ℕ+) : FockSpace →L[ℂ] FockSpace :=
  rankOneOp (ket m) (ket n)

@[simp]
theorem ketBra_apply (m n : ℕ+) (ψ : FockSpace) : ketBra m n ψ = ψ n • ket m := by
  simp [ketBra]

theorem ketBra_ket (m n k : ℕ+) : ketBra m n (ket k) = if k = n then ket m else 0 := by
  rw [ketBra_apply, ket_apply]; by_cases h : k = n
  · simp [h]
  · simp [h, Ne.symm h]

theorem inner_ket_ketBra_ket (k m n l : ℕ+) :
    ⟪ket k, ketBra m n (ket l)⟫_ℂ = if k = m ∧ l = n then 1 else 0 := by
  rw [ketBra_apply, ket_apply, inner_smul_right, inner_ket]
  split_ifs <;> simp_all

/-- Bounded operator $\sum_{m, n} \rho_{m, n} |m\rangle \langle n|$ on `FockSpace`. -/
noncomputable def densityOp (ρ : DensityMatrix) : FockSpace →L[ℂ] FockSpace :=
  ρ.sum fun mn c ↦ c • ketBra mn.1 mn.2

theorem densityOp_apply (ρ : DensityMatrix) (ψ : FockSpace) :
    densityOp ρ ψ = ∑ mn ∈ ρ.support, (ρ mn * ψ mn.2) • ket mn.1 := by
  simp only [densityOp, Finsupp.sum, sum_apply, smul_apply, ketBra_apply, smul_smul]

theorem inner_ket_densityOp_ket (ρ : DensityMatrix) (m n : ℕ+) :
    ⟪ket m, densityOp ρ (ket n)⟫_ℂ = ρ (m, n) := by
  rw [densityOp_apply, inner_sum]
  by_cases hmem : (m, n) ∈ ρ.support
  · rw [Finset.sum_eq_single (m, n)]
    · simp
    · intro mn _ hne
      rw [inner_smul_right, inner_ket, ket_apply]
      by_cases h1 : m = mn.1 <;> by_cases h2 : mn.2 = n
      · exfalso; exact hne (Prod.ext h1.symm h2)
      · simp [h2]
      · simp [h1]
      · simp [h1]
    · intro habs; exact absurd hmem habs
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun mn hmn ↦ ?_
    rw [inner_smul_right, inner_ket, ket_apply]
    by_cases h1 : m = mn.1 <;> by_cases h2 : mn.2 = n
    · exfalso; exact hmem (by rwa [h1, ← h2])
    · simp [h2]
    · simp [h1]
    · simp [h1]

/-- Pure-state density matrix $\rho_x = |x\rangle \langle x|$ with entries
$(\rho_x)_{m, n} = x_m \overline{x_n}$. -/
noncomputable def pureDensity (x : FinsuppState) : DensityMatrix :=
  Finsupp.onFinset (x.support ×ˢ x.support) (fun mn ↦ x mn.1 * star (x mn.2)) fun mn hmn ↦
    Finset.mem_product.mpr
      ⟨Finsupp.mem_support_iff.mpr fun h0 ↦ hmn (by simp [h0]),
       Finsupp.mem_support_iff.mpr fun h0 ↦ hmn (by simp [h0])⟩

@[simp]
theorem pureDensity_apply (x : FinsuppState) (m n : ℕ+) :
    pureDensity x (m, n) = x m * star (x n) := by
  rfl

theorem densityOp_pureDensity (x : FinsuppState) :
    densityOp (pureDensity x) = rankOneOp (finsuppToFock x) (finsuppToFock x) := by
  have hsub : (pureDensity x).support ⊆ x.support ×ˢ x.support :=
    Finsupp.support_onFinset_subset
  have hsum : finsuppToFock x = ∑ m ∈ x.support, x m • ket m := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ finsuppToFock_single m (x m)
  rw [densityOp,
    Finsupp.sum_of_support_subset _ hsub (fun mn c ↦ c • ketBra mn.1 mn.2)
      (fun _ _ ↦ zero_smul ℂ _),
    Finset.sum_product]
  ext ψ k
  simp only [sum_apply, smul_apply, ketBra_apply, rankOneOp_apply, pureDensity_apply]
  have hinner : ⟪finsuppToFock x, ψ⟫_ℂ = ∑ n ∈ x.support, star (x n) * ψ n := by
    rw [hsum, sum_inner]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_left, inner_ket_left]; rfl
  rw [hinner, hsum, Finset.smul_sum]
  change (∑ m ∈ x.support, ∑ n ∈ x.support, (x m * star (x n)) • (ψ n • ket m)) k =
    (∑ m ∈ x.support, (∑ n ∈ x.support, star (x n) * ψ n) • (x m • ket m)) k
  have heq : (∑ m ∈ x.support, ∑ n ∈ x.support, (x m * star (x n)) • (ψ n • ket m)) =
      ∑ m ∈ x.support, (∑ n ∈ x.support, star (x n) * ψ n) • (x m • ket m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; ring
  rw [heq]

/-- Pure-state gen-boson creation operator
$\mathcal{B}_x^\dagger = \sum_n x_n \hat{b}_n^\dagger$. -/
noncomputable def pureGenBosonCreate (x : FinsuppState) : FockSpace →L[ℂ] FockSpace :=
  x.sum fun n c ↦ c • genCreate n

/-- Pure-state gen-boson annihilation operator $\mathcal{B}_x = \sum_m \overline{x_m} \hat{b}_m$. -/
noncomputable def pureGenBosonAnnih (x : FinsuppState) : FockSpace →L[ℂ] FockSpace :=
  x.sum fun m c ↦ star c • genAnnih m

/-- Pure-state quadratic gen-boson operator $\mathcal{B}_x \mathcal{B}_x^\dagger$. -/
noncomputable def pureGenBosonOp (x : FinsuppState) : FockSpace →L[ℂ] FockSpace :=
  pureGenBosonAnnih x ∘L pureGenBosonCreate x

theorem pureGenBosonCreate_adjoint (x : FinsuppState) :
    (pureGenBosonCreate x).adjoint = pureGenBosonAnnih x := by
  simp only [pureGenBosonCreate, pureGenBosonAnnih, Finsupp.sum, map_sum, map_smulₛₗ,
    genCreate_adjoint]; rfl

theorem pureGenBosonOp_adjoint (x : FinsuppState) :
    (pureGenBosonOp x).adjoint = pureGenBosonOp x := by
  rw [pureGenBosonOp, ContinuousLinearMap.adjoint_comp, pureGenBosonCreate_adjoint,
    ← pureGenBosonCreate_adjoint, ContinuousLinearMap.adjoint_adjoint]

theorem pureGenBosonCreate_apply (x : FinsuppState) (ψ : FockSpace) (r : ℕ+) :
    pureGenBosonCreate x ψ r = dirichletProd x ψ r := by
  rw [dirichletProd_eq_tsum_genCreate_apply,
    tsum_eq_sum (s := x.support) (fun n hn ↦ by simp [Finsupp.notMem_support_iff.mp hn]),
    pureGenBosonCreate, Finsupp.sum, sum_apply]
  change (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 r) (∑ n ∈ x.support, (x n • genCreate n) ψ) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [lp.evalCLM]

theorem pureGenBosonAnnih_apply (x : FinsuppState) (ψ : FockSpace) (n : ℕ+) :
    pureGenBosonAnnih x ψ n = dirichletAdjMul x ψ n := by
  rw [dirichletAdjMul_def,
    tsum_eq_sum (s := x.support) (fun m hm ↦ by simp [Finsupp.notMem_support_iff.mp hm]),
    pureGenBosonAnnih, Finsupp.sum, sum_apply]
  change (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 n) (∑ m ∈ x.support, (star (x m) • genAnnih m) ψ) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change star (x m) * genAnnih m ψ n = star (x m) * ψ (m * n)
  rw [genAnnih_apply, mul_comm n m]

theorem pureGenBosonOp_apply_self (x : FinsuppState) (n : ℕ+) :
    pureGenBosonOp x (finsuppToFock x) n = cubicNonlinSeq (finsuppToFock x) n := by
  rw [pureGenBosonOp, ContinuousLinearMap.comp_apply, pureGenBosonAnnih_apply, cubicNonlinSeq_def,
    dirichletAdjMul_def, dirichletAdjMul_def]
  refine tsum_congr fun r ↦ ?_
  rw [finsuppToFock_apply, pureGenBosonCreate_apply]
  congr 1; exact congrFun (by congr 1; ext m; exact (finsuppToFock_apply x m).symm) (r * n)

/-- **Repaired mixed-state gen-boson transform**:
$\mathcal{B}_\rho = \sum_{m, n} \rho_{m, n} \hat{b}_n \hat{b}_m^\dagger =
\sum_{m, n} \rho_{n, m} \hat{b}_m \hat{b}_n^\dagger$. -/
noncomputable def mixedGenBosonOp (ρ : DensityMatrix) : FockSpace →L[ℂ] FockSpace :=
  ρ.sum fun mn c ↦ c • (genAnnih mn.2 ∘L genCreate mn.1)

/-- Literal (unrepaired) formula from `\label{Gene_boson_transform_rho}` (line 784):
$\sum_{m, n} \rho_{m, n} \hat{b}_m \hat{b}_n^\dagger$ (swapped indices). -/
noncomputable def mixedGenBosonOpLiteral (ρ : DensityMatrix) : FockSpace →L[ℂ] FockSpace :=
  ρ.sum fun mn c ↦ c • (genAnnih mn.1 ∘L genCreate mn.2)

/-- Operator commutator $[A, B] = AB - BA$ on `FockSpace`. -/
noncomputable def opComm (A B : FockSpace →L[ℂ] FockSpace) : FockSpace →L[ℂ] FockSpace :=
  A ∘L B - B ∘L A

/-- **Pure-state reduction of the repaired mixed-state gen-boson transform**:
$\mathcal{B}_{|x\rangle\langle x|} = \mathcal{B}_x \mathcal{B}_x^\dagger$. -/
theorem mixedGenBosonOp_pureDensity (x : FinsuppState) :
    mixedGenBosonOp (pureDensity x) = pureGenBosonOp x := by
  have hsub : (pureDensity x).support ⊆ x.support ×ˢ x.support :=
    Finsupp.support_onFinset_subset
  rw [mixedGenBosonOp,
    Finsupp.sum_of_support_subset _ hsub (fun mn c ↦ c • (genAnnih mn.2 ∘L genCreate mn.1))
      (fun _ _ ↦ zero_smul ℂ _),
    Finset.sum_product, pureGenBosonOp, pureGenBosonAnnih, pureGenBosonCreate, Finsupp.sum,
    Finsupp.sum]
  ext ψ k
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, map_sum, map_smul,
    Finset.smul_sum]
  have heq : (∑ m ∈ x.support, ∑ n ∈ x.support,
        (pureDensity x (m, n)) • genAnnih n (genCreate m ψ)) =
      ∑ m ∈ x.support, ∑ n ∈ x.support,
        x m • (star (x n) • genAnnih n (genCreate m ψ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [pureDensity_apply, smul_smul]
  rw [heq, Finset.sum_comm]

private lemma genAnnih_two_three_rules :
    genAnnih 2 (ket ((2 : ℕ+) * 2)) = ket 2 ∧
    genAnnih 2 (ket ((2 : ℕ+) * 3)) = ket 3 ∧
    genAnnih 2 (ket ((3 : ℕ+) * 2)) = ket 3 ∧
    genAnnih 2 (ket ((3 : ℕ+) * 3)) = 0 ∧
    genAnnih 3 (ket ((2 : ℕ+) * 2)) = 0 ∧
    genAnnih 3 (ket ((2 : ℕ+) * 3)) = ket 2 ∧
    genAnnih 3 (ket ((3 : ℕ+) * 2)) = ket 2 ∧
    genAnnih 3 (ket ((3 : ℕ+) * 3)) = ket 3 := by
  have hmul : ∀ a b : ℕ+, genAnnih a (ket (a * b)) = ket b := fun a b ↦ by
    rw [mul_comm a b, ← genCreate_ket, ← ContinuousLinearMap.comp_apply,
      genAnnih_comp_genCreate_self, ContinuousLinearMap.id_apply]
  refine ⟨hmul 2 2, hmul 2 3, by rw [mul_comm]; exact hmul 2 3, by rw [genAnnih_ket]; simp,
    by rw [genAnnih_ket]; simp, by rw [mul_comm]; exact hmul 3 2, hmul 3 2, hmul 3 3⟩

private lemma two_three_evals (a b : ℂ) :
    let x : FinsuppState := a • Finsupp.single (2 : ℕ+) 1 + b • Finsupp.single (3 : ℕ+) 1
    mixedGenBosonOpLiteral (pureDensity x) (finsuppToFock x) =
      ((a * star a * a + a * star b * b + b * star a * b) • ket 2 +
        (b * star b * b + b * star a * a + a * star b * a) • ket 3) ∧
    pureGenBosonOp x (finsuppToFock x) =
      (((a * star a + 2 * (b * star b)) * a) • ket 2 +
        ((2 * (a * star a) + b * star b) * b) • ket 3) := by
  intro x
  have h23 : (2 : ℕ+) ≠ (3 : ℕ+) := by decide
  have hx2 : x 2 = a := by simp [x]
  have hx3 : x 3 = b := by simp [x]
  have hfx : finsuppToFock x = a • ket 2 + b • ket 3 := by
    simp [x, map_add, finsuppToFock_single]
  have hsub1 : x.support ⊆ ({(2 : ℕ+), (3 : ℕ+)} : Finset ℕ+) := fun k hk ↦ by
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact Finsupp.mem_support_iff.mp hk
      (by simp [x, Ne.symm hnot.1, Ne.symm hnot.2])
  have hsub2 : (pureDensity x).support ⊆ ({(2 : ℕ+), (3 : ℕ+)} : Finset ℕ+) ×ˢ {2, 3} :=
    Finsupp.support_onFinset_subset.trans (Finset.product_subset_product hsub1 hsub1)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := genAnnih_two_three_rules
  constructor
  · rw [mixedGenBosonOpLiteral,
      Finsupp.sum_of_support_subset _ hsub2 (fun mn c ↦ c • (genAnnih mn.1 ∘L genCreate mn.2))
        (fun _ _ ↦ zero_smul ℂ _),
      Finset.sum_product, Finset.sum_pair h23, Finset.sum_pair h23, Finset.sum_pair h23]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      pureDensity_apply, hx2, hx3, hfx, map_add, map_smul, genCreate_ket, r1, r2, r3, r4, r5, r6,
      r7, r8, smul_zero, add_zero, zero_add, smul_add, smul_smul]
    ext k; simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [pureGenBosonOp, ContinuousLinearMap.comp_apply, pureGenBosonCreate, pureGenBosonAnnih,
      Finsupp.sum_of_support_subset _ hsub1 (fun m c ↦ star c • genAnnih m)
        (fun _ _ ↦ by simp only [star_zero, zero_smul]),
      Finsupp.sum_of_support_subset _ hsub1 (fun n c ↦ c • genCreate n)
        (fun _ _ ↦ zero_smul ℂ _),
      Finset.sum_pair h23, Finset.sum_pair h23]
    simp only [add_apply, smul_apply, hx2, hx3, hfx, map_add, map_smul,
      genCreate_ket, r1, r2, r3, r4, r5, r6, r7, r8, smul_zero, add_zero, zero_add, smul_add,
      smul_smul]
    ext k; simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Erratum 3 (`\label{Gene_boson_transform_rho}`, line 784)**: for normalized pure states, the
literal formula $\sum_{m,n} \rho_{m,n} \hat{b}_m \hat{b}_n^\dagger$ violates
$\mathcal{B}_{\rho_\psi} = \mathcal{B}_\psi \mathcal{B}_\psi^\dagger$ both in its action on
$|\psi\rangle = \frac{1}{\sqrt{2}}(|2\rangle + i|3\rangle)$ (giving $\frac{1}{2}|\psi\rangle$
instead of $\frac{3}{2}|\psi\rangle$) and in the commutator $[\mathcal{B}_{\rho_\phi}, \rho_\phi]$
for $|\phi\rangle = \frac{1}{\sqrt{5}}(|2\rangle + 2i|3\rangle)$ (reversing the $(2, 3)$ matrix
element from $-\frac{6i}{25}$ to $+\frac{6i}{25}$). -/
theorem erratum_mixedGenBoson_swapped_indices :
    let ψ : FinsuppState :=
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
        (Finsupp.single (2 : ℕ+) 1 + Complex.I • Finsupp.single (3 : ℕ+) 1)
    let φ : FinsuppState :=
      (((Real.sqrt 5 : ℝ)⁻¹ : ℝ) : ℂ) •
        (Finsupp.single (2 : ℕ+) 1 + (2 * Complex.I) • Finsupp.single (3 : ℕ+) 1)
    ‖finsuppToFock ψ‖ = 1 ∧
    mixedGenBosonOpLiteral (pureDensity ψ) (finsuppToFock ψ) =
      (1 / 2 : ℂ) • finsuppToFock ψ ∧
    pureGenBosonOp ψ (finsuppToFock ψ) = (3 / 2 : ℂ) • finsuppToFock ψ ∧
    mixedGenBosonOpLiteral (pureDensity ψ) (finsuppToFock ψ) ≠
      pureGenBosonOp ψ (finsuppToFock ψ) ∧
    ‖finsuppToFock φ‖ = 1 ∧
    ⟪ket 2, opComm (mixedGenBosonOpLiteral (pureDensity φ))
        (densityOp (pureDensity φ)) (ket 3)⟫_ℂ = ((6 / 25 : ℝ) : ℂ) * Complex.I ∧
    ⟪ket 2, opComm (pureGenBosonOp φ) (densityOp (pureDensity φ)) (ket 3)⟫_ℂ =
      -(((6 / 25 : ℝ) : ℂ) * Complex.I) ∧
    opComm (mixedGenBosonOpLiteral (pureDensity φ)) (densityOp (pureDensity φ)) ≠
      opComm (pureGenBosonOp φ) (densityOp (pureDensity φ)) := by
  intro ψ φ
  have h23 : (2 : ℕ+) ≠ (3 : ℕ+) := by decide
  have h32 : (3 : ℕ+) ≠ (2 : ℕ+) := by decide
  have hnorm_ab : ∀ (a b : ℂ),
      ‖finsuppToFock (a • Finsupp.single (2 : ℕ+) 1 + b • Finsupp.single (3 : ℕ+) 1)‖ ^ 2 =
        ‖a‖ ^ 2 + ‖b‖ ^ 2 := fun a b ↦ by
    rw [fock_norm_sq_eq_tsum, tsum_eq_sum (s := ({(2 : ℕ+), (3 : ℕ+)} : Finset ℕ+))]
    · rw [Finset.sum_pair h23, finsuppToFock_apply, finsuppToFock_apply]; simp
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [finsuppToFock_apply]
      simp [Ne.symm hk.1, Ne.symm hk.2]
  have hψ_eq : ψ = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • Finsupp.single (2 : ℕ+) 1 +
      ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) • Finsupp.single (3 : ℕ+) 1 := by
    simp only [ψ, smul_add, smul_smul]
  have hφ_eq : φ = (((Real.sqrt 5 : ℝ)⁻¹ : ℝ) : ℂ) • Finsupp.single (2 : ℕ+) 1 +
      ((((Real.sqrt 5 : ℝ)⁻¹ : ℝ) : ℂ) * (2 * Complex.I)) • Finsupp.single (3 : ℕ+) 1 := by
    simp only [φ, smul_add, smul_smul]
  have hs2_sq : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hs5_sq : (((Real.sqrt 5 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 5 : ℝ)⁻¹ : ℝ) : ℂ) = 1 / 5 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
  have hnorm_ψ : ‖finsuppToFock ψ‖ = 1 := by
    have hsq : ‖finsuppToFock ψ‖ ^ 2 = 1 := by
      rw [hψ_eq, hnorm_ab, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    nlinarith [norm_nonneg (finsuppToFock ψ)]
  have hnorm_φ : ‖finsuppToFock φ‖ = 1 := by
    have hsq : ‖finsuppToFock φ‖ ^ 2 = 1 := by
      rw [hφ_eq, hnorm_ab, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 5)), mul_pow,
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring
    nlinarith [norm_nonneg (finsuppToFock φ)]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hfx_ψ : finsuppToFock ψ =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • ket 2 +
        ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) • ket 3 := by
    rw [hψ_eq]; simp [map_add, finsuppToFock_single]
  have hlit_ψ : mixedGenBosonOpLiteral (pureDensity ψ) (finsuppToFock ψ) =
      (1 / 2 : ℂ) • finsuppToFock ψ := by
    rw [hψ_eq, (two_three_evals _ _).1, ← hψ_eq, hfx_ψ, smul_add, smul_smul, smul_smul]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    set s : ℂ := (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
    congr 1
    · congr 1; linear_combination s * hs2_sq
    · congr 1; linear_combination (s * Complex.I) * hs2_sq - (s * s * s * Complex.I) * hI2
  have hpure_ψ : pureGenBosonOp ψ (finsuppToFock ψ) = (3 / 2 : ℂ) • finsuppToFock ψ := by
    rw [hψ_eq, (two_three_evals _ _).2, ← hψ_eq, hfx_ψ, smul_add, smul_smul, smul_smul]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    set s : ℂ := (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
    congr 1
    · congr 1; linear_combination (3 * s) * hs2_sq - (2 * s * s * s) * hI2
    · congr 1; linear_combination (3 * s * Complex.I) * hs2_sq - (s * s * s * Complex.I) * hI2
  have hne_ψ : mixedGenBosonOpLiteral (pureDensity ψ) (finsuppToFock ψ) ≠
      pureGenBosonOp ψ (finsuppToFock ψ) := fun h ↦ by
    rw [hlit_ψ, hpure_ψ] at h
    have hpt := congrArg (fun v : FockSpace ↦ v 2) h
    have hψ2 : finsuppToFock ψ 2 ≠ 0 := by
      rw [hψ_eq, finsuppToFock_apply]; simp
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hpt
    have hhalf : (1 / 2 : ℂ) = 3 / 2 := mul_right_cancel₀ hψ2 hpt
    norm_num at hhalf
  have hlit_adj : (mixedGenBosonOpLiteral (pureDensity φ)).adjoint =
      mixedGenBosonOpLiteral (pureDensity φ) := by
    have hsub : (pureDensity φ).support ⊆ φ.support ×ˢ φ.support :=
      Finsupp.support_onFinset_subset
    rw [mixedGenBosonOpLiteral,
      Finsupp.sum_of_support_subset _ hsub (fun mn c ↦ c • (genAnnih mn.1 ∘L genCreate mn.2))
        (fun _ _ ↦ zero_smul ℂ _),
      Finset.sum_product, map_sum]
    simp only [map_sum, map_smulₛₗ, ContinuousLinearMap.adjoint_comp, genCreate_adjoint,
      genAnnih_adjoint, pureDensity_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    rw [map_mul, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have hcomm_entry : ∀ (A : FockSpace →L[ℂ] FockSpace), A.adjoint = A →
      ⟪ket 2, opComm A (densityOp (pureDensity φ)) (ket 3)⟫_ℂ =
        A (finsuppToFock φ) 2 * star (finsuppToFock φ 3) -
          finsuppToFock φ 2 * star (A (finsuppToFock φ) 3) := fun A hA ↦ by
    rw [opComm, sub_apply, densityOp_pureDensity, comp_rankOneOp,
      rankOneOp_comp, hA, rankOneOp_apply, rankOneOp_apply, inner_sub_right, inner_smul_right,
      inner_smul_right, inner_ket_left, inner_ket_left, inner_ket_right, inner_ket_right]; ring
  have hφ2 : finsuppToFock φ 2 = (((Real.sqrt 5 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [hφ_eq, finsuppToFock_apply]; simp
  have hφ3 : finsuppToFock φ 3 = (((Real.sqrt 5 : ℝ)⁻¹ : ℝ) : ℂ) * (2 * Complex.I) := by
    rw [hφ_eq, finsuppToFock_apply]; simp
  have hlit_comm : ⟪ket 2, opComm (mixedGenBosonOpLiteral (pureDensity φ))
      (densityOp (pureDensity φ)) (ket 3)⟫_ℂ = ((6 / 25 : ℝ) : ℂ) * Complex.I := by
    rw [hcomm_entry _ hlit_adj, hφ2, hφ3, hφ_eq, (two_three_evals _ _).1]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply,
      ↓reduceIte, h23, h32, mul_one, mul_zero, add_zero, zero_add, star_add, star_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_neg, map_ofNat]
    set s : ℂ := (((Real.sqrt 5 : ℝ)⁻¹ : ℝ) : ℂ)
    have hsq4 : s * s * (s * s) = 1 / 25 := by rw [hs5_sq]; norm_num
    push_cast
    linear_combination (6 * Complex.I) * hsq4 - (8 * s * s * s * s * Complex.I) * hI2
  have hpure_comm : ⟪ket 2, opComm (pureGenBosonOp φ) (densityOp (pureDensity φ)) (ket 3)⟫_ℂ =
      -(((6 / 25 : ℝ) : ℂ) * Complex.I) := by
    rw [hcomm_entry _ (pureGenBosonOp_adjoint φ), hφ2, hφ3, hφ_eq, (two_three_evals _ _).2]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket_apply,
      ↓reduceIte, h23, h32, mul_one, mul_zero, add_zero, zero_add, star_add, star_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, map_neg, map_ofNat]
    set s : ℂ := (((Real.sqrt 5 : ℝ)⁻¹ : ℝ) : ℂ)
    have hsq4 : s * s * (s * s) = 1 / 25 := by rw [hs5_sq]; norm_num
    push_cast
    linear_combination (-6 * Complex.I) * hsq4 + (8 * s * s * s * s * Complex.I) * hI2
  refine ⟨hnorm_ψ, hlit_ψ, hpure_ψ, hne_ψ, hnorm_φ, hlit_comm, hpure_comm, fun h ↦ ?_⟩
  have heq := congrArg (fun T : FockSpace →L[ℂ] FockSpace ↦ ⟪ket 2, T (ket 3)⟫_ℂ) h
  rw [hlit_comm, hpure_comm] at heq
  have h12 : ((12 / 25 : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast at heq ⊢
    linear_combination heq
  have h0 : ((12 / 25 : ℝ) : ℂ) = 0 := (mul_eq_zero.mp h12).resolve_right Complex.I_ne_zero
  have hreal : (12 / 25 : ℝ) = 0 := Complex.ofReal_injective h0
  norm_num at hreal

/-! ### Section 2: Mixed-State SDE, No-Signalling, and Coherence Amplification -/

/-- Mixed-state Schrödinger--Dirichlet equation:
$i \hbar \dot{\rho} = [\mathcal{H}_o - t \mathcal{B}_\rho, \rho]$ in Fock basis matrix elements. -/
def SatisfiesMixedSDE (hbar U μ t : ℝ) (ρ : ℝ → DensityMatrix) : Prop :=
  ∀ (τ : ℝ) (m n : ℕ+), ∃ d : ℂ,
    HasDerivAt (fun s ↦ ρ s (m, n)) d τ ∧
    Complex.I * (hbar : ℂ) * d =
      ((boseHubbardDiagCoeff U μ m - boseHubbardDiagCoeff U μ n : ℝ) : ℂ) * ρ τ (m, n) -
        (t : ℂ) * ⟪ket m, opComm (mixedGenBosonOp (ρ τ)) (densityOp (ρ τ)) (ket n)⟫_ℂ

/-- **Pure-state lifting to the mixed-state SDE**: if a curve of
finitely supported pure states satisfies `SatisfiesPureSDE`, then $\rho(\tau) = |\psi(\tau)\rangle
\langle \psi(\tau)|$ satisfies `SatisfiesMixedSDE`. -/
theorem pureSDE_lifts_to_mixedSDE (hbar U μ t : ℝ) (x : ℝ → FinsuppState)
    (hSDE : SatisfiesPureSDE hbar U μ t (fun s ↦ finsuppToFock (x s))) :
    SatisfiesMixedSDE hbar U μ t (fun s ↦ pureDensity (x s)) := by
  intro τ m n
  obtain ⟨dm, hdm, hm_eq⟩ := hSDE τ m
  obtain ⟨dn, hdn, hn_eq⟩ := hSDE τ n
  have hdm' : HasDerivAt (fun s ↦ x s m) dm τ := by
    simpa only [finsuppToFock_apply] using hdm
  have hdn' : HasDerivAt (fun s ↦ x s n) dn τ := by
    simpa only [finsuppToFock_apply] using hdn
  have hderiv : HasDerivAt (fun s ↦ pureDensity (x s) (m, n))
      (dm * star (x τ n) + x τ m * star dn) τ := by
    have hmul : HasDerivAt (fun s ↦ x s m * star (x s n))
        (dm * star (x τ n) + x τ m * star dn) τ := hdm'.mul hdn'.star
    exact hmul
  refine ⟨dm * star (x τ n) + x τ m * star dn, hderiv, ?_⟩
  have hn_conj : -Complex.I * (hbar : ℂ) * star dn =
      (boseHubbardDiagCoeff U μ n : ℂ) * star (x τ n) -
        (t : ℂ) * star (cubicNonlinSeq (finsuppToFock (x τ)) n) := by
    have h := congrArg star hn_eq
    simp only [star_mul, star_sub, finsuppToFock_apply] at h
    have hI : star Complex.I = -Complex.I := Complex.conj_I
    have hhb : star (hbar : ℂ) = (hbar : ℂ) := Complex.conj_ofReal hbar
    have ht : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    have hbh : star (boseHubbardDiagCoeff U μ n : ℂ) = (boseHubbardDiagCoeff U μ n : ℂ) :=
      Complex.conj_ofReal _
    rw [hI, hhb, ht, hbh] at h
    linear_combination h
  have hcomm : ⟪ket m, opComm (mixedGenBosonOp (pureDensity (x τ)))
      (densityOp (pureDensity (x τ))) (ket n)⟫_ℂ =
      cubicNonlinSeq (finsuppToFock (x τ)) m * star (x τ n) -
        x τ m * star (cubicNonlinSeq (finsuppToFock (x τ)) n) := by
    rw [mixedGenBosonOp_pureDensity, densityOp_pureDensity, opComm, sub_apply,
      comp_rankOneOp, rankOneOp_comp, pureGenBosonOp_adjoint, rankOneOp_apply, rankOneOp_apply,
      inner_sub_right, inner_smul_right, inner_smul_right, inner_ket_left, inner_ket_left,
      inner_ket_right, inner_ket_right, pureGenBosonOp_apply_self, pureGenBosonOp_apply_self,
      finsuppToFock_apply, finsuppToFock_apply]; ring
  rw [hcomm, pureDensity_apply]
  simp only [finsuppToFock_apply] at hm_eq
  push_cast
  linear_combination star (x τ n) * hm_eq - x τ m * hn_conj

private lemma genAnnih_genCreate_ket_not_dvd (p : Nat.Primes) {a b m : ℕ+}
    (ha : ¬ (p : ℕ) ∣ (a : ℕ)) (hm : ¬ (p : ℕ) ∣ (m : ℕ)) {k : ℕ+} (hk : (p : ℕ) ∣ (k : ℕ)) :
    ((genAnnih b ∘L genCreate a) (ket m)) k = 0 := by
  rw [ContinuousLinearMap.comp_apply, genAnnih_apply, genCreate_ket, ket_apply]
  refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
  have hdvd : (p : ℕ) ∣ ((m : ℕ) * (a : ℕ)) := by
    have hval := congrArg PNat.val heq
    rw [PNat.mul_coe, PNat.mul_coe] at hval
    exact hval ▸ dvd_mul_of_dvd_left hk (b : ℕ)
  exact (p.prop.dvd_mul.mp hdvd).elim hm ha

private lemma genAnnih_genCreate_ket_dvd (p : Nat.Primes) {a b l : ℕ+}
    (hb : ¬ (p : ℕ) ∣ (b : ℕ)) (hl : (p : ℕ) ∣ (l : ℕ)) {n : ℕ+} (hn : ¬ (p : ℕ) ∣ (n : ℕ)) :
    ((genAnnih b ∘L genCreate a) (ket l)) n = 0 := by
  rw [ContinuousLinearMap.comp_apply, genAnnih_apply, genCreate_ket, ket_apply]
  refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
  have hdvd : (p : ℕ) ∣ ((n : ℕ) * (b : ℕ)) := by
    have hval := congrArg PNat.val heq
    rw [PNat.mul_coe, PNat.mul_coe] at hval
    exact hval.symm ▸ dvd_mul_of_dvd_left hl (a : ℕ)
  exact (p.prop.dvd_mul.mp hdvd).elim hn hb

/-- **No-signalling property** (Section 4.2, lines 804--810): if prime site $p$ is absent from
the support of $\rho$ ($p \nmid m$ and $p \nmid n$ whenever $\rho_{m,n} \ne 0$), then the
commutator $[\mathcal{B}_\rho, \rho]$ has zero matrix elements whenever $p \mid k$ or $p \mid l$. -/
theorem mixedSDE_no_signalling (ρ : DensityMatrix) (p : Nat.Primes)
    (hρ : ∀ mn ∈ ρ.support, ¬ ((p : ℕ) ∣ (mn.1 : ℕ)) ∧ ¬ ((p : ℕ) ∣ (mn.2 : ℕ)))
    {k l : ℕ+} (hkl : (p : ℕ) ∣ (k : ℕ) ∨ (p : ℕ) ∣ (l : ℕ)) :
    ⟪ket k, opComm (mixedGenBosonOp ρ) (densityOp ρ) (ket l)⟫_ℂ = 0 := by
  rw [opComm, sub_apply, inner_sub_right]
  have h1 : ⟪ket k, (mixedGenBosonOp ρ ∘L densityOp ρ) (ket l)⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.comp_apply, densityOp_apply, map_sum, inner_sum]
    refine Finset.sum_eq_zero fun mn hmn ↦ ?_
    rw [map_smul, inner_smul_right, inner_ket_left]
    rcases hkl with hk | hl
    · have hzero : mixedGenBosonOp ρ (ket mn.1) k = 0 := by
        rw [mixedGenBosonOp, Finsupp.sum, sum_apply]
        change (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 k)
          (∑ ab ∈ ρ.support, (ρ ab • (genAnnih ab.2 ∘L genCreate ab.1)) (ket mn.1)) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        change ρ ab * ((genAnnih ab.2 ∘L genCreate ab.1) (ket mn.1)) k = 0
        rw [genAnnih_genCreate_ket_not_dvd p (hρ ab hab).1 (hρ mn hmn).1 hk, mul_zero]
      rw [hzero, mul_zero]
    · have hne : mn.2 ≠ l := fun h ↦ (hρ mn hmn).2 (h.symm ▸ hl)
      simp [ket_apply, hne]
  have h2 : ⟪ket k, (densityOp ρ ∘L mixedGenBosonOp ρ) (ket l)⟫_ℂ = 0 := by
    rw [ContinuousLinearMap.comp_apply, densityOp_apply, inner_sum]
    refine Finset.sum_eq_zero fun mn hmn ↦ ?_
    rw [inner_smul_right, inner_ket]
    rcases hkl with hk | hl
    · have hne : k ≠ mn.1 := fun h ↦ (hρ mn hmn).1 (h ▸ hk)
      simp [hne]
    · have hzero : mixedGenBosonOp ρ (ket l) mn.2 = 0 := by
        rw [mixedGenBosonOp, Finsupp.sum, sum_apply]
        change (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 mn.2)
          (∑ ab ∈ ρ.support, (ρ ab • (genAnnih ab.2 ∘L genCreate ab.1)) (ket l)) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        change ρ ab * ((genAnnih ab.2 ∘L genCreate ab.1) (ket l)) mn.2 = 0
        rw [genAnnih_genCreate_ket_dvd p (hρ ab hab).2 hl (hρ mn hmn).2, mul_zero]
      rw [hzero, mul_zero, zero_mul]
  rw [h1, h2, sub_self]

/-- Coherence-amplification density matrix (Section 4.2, lines 818--828):
$\rho = \frac{1}{2}(|p\rangle\langle p| + |p^2\rangle\langle p^2| +
|p\rangle\langle p^2| + |p^2\rangle\langle p|)$. -/
noncomputable def coherenceDensity (p : Nat.Primes) : DensityMatrix :=
  (1 / 2 : ℂ) • (Finsupp.single ((p : ℕ+), (p : ℕ+)) 1 +
    Finsupp.single ((p : ℕ+) ^ 2, (p : ℕ+) ^ 2) 1 +
    Finsupp.single ((p : ℕ+), (p : ℕ+) ^ 2) 1 +
    Finsupp.single ((p : ℕ+) ^ 2, (p : ℕ+)) 1)

private lemma pnat_prime_ne_sq (p : Nat.Primes) : (p : ℕ+) ≠ (p : ℕ+) ^ 2 := fun h ↦ by
  have hv : ((p : ℕ+) : ℕ) = ((p : ℕ+) : ℕ) ^ 2 := by
    simpa only [PNat.pow_coe] using congrArg PNat.val h
  have h2 : 2 ≤ ((p : ℕ+) : ℕ) := p.prop.two_le
  nlinarith

private lemma coherenceDensity_eq_pureDensity (p : Nat.Primes) :
    coherenceDensity p =
      pureDensity ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
        (Finsupp.single (p : ℕ+) 1 + Finsupp.single ((p : ℕ+) ^ 2) 1)) := by
  have hs2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  ext ⟨m, n⟩
  simp only [coherenceDensity, pureDensity_apply, Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, Finsupp.single_apply, Prod.mk.injEq, star_mul, star_add,
    Complex.star_def, Complex.conj_ofReal]
  have hind : ∀ a b : ℕ+, (starRingEnd ℂ) (if a = b then (1 : ℂ) else 0) =
      if a = b then 1 else 0 := fun a b ↦ by split_ifs <;> simp
  have hind_mul : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P ∧ Q then (1 : ℂ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
    intro P Q _ _; split_ifs <;> simp_all
  rw [hind, hind, hind_mul, hind_mul, hind_mul, hind_mul]
  linear_combination
    -(((if (p : ℕ+) = m then (1 : ℂ) else 0) + if (p : ℕ+) ^ 2 = m then 1 else 0) *
      ((if (p : ℕ+) = n then 1 else 0) + if (p : ℕ+) ^ 2 = n then 1 else 0)) * hs2

/-- **Coherence-amplification transform** (lines 830--833):
$\mathcal{B}_\rho = I + \frac{1}{2}(\hat{b}_p^\dagger + \hat{b}_p)$. -/
theorem mixedGenBosonOp_coherenceDensity (p : Nat.Primes) :
    mixedGenBosonOp (coherenceDensity p) =
      ContinuousLinearMap.id ℂ FockSpace +
        (1 / 2 : ℂ) • (genCreate (p : ℕ+) + genAnnih (p : ℕ+)) := by
  have hne := pnat_prime_ne_sq p
  let S : Finset (ℕ+ × ℕ+) :=
    {((p : ℕ+), (p : ℕ+)), ((p : ℕ+) ^ 2, (p : ℕ+) ^ 2),
      ((p : ℕ+), (p : ℕ+) ^ 2), ((p : ℕ+) ^ 2, (p : ℕ+))}
  have hsub : (coherenceDensity p).support ⊆ S := fun mn hmn ↦ by
    by_contra hnot
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact Finsupp.mem_support_iff.mp hmn (by
      simp [coherenceDensity, Ne.symm hnot.1, Ne.symm hnot.2.1,
        Ne.symm hnot.2.2.1, Ne.symm hnot.2.2.2])
  have hval : ∀ mn ∈ S, coherenceDensity p mn = 1 / 2 := fun mn hmn ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmn
    rcases hmn with rfl | rfl | rfl | rfl <;>
      simp [coherenceDensity, hne, hne.symm]
  rw [mixedGenBosonOp,
    Finsupp.sum_of_support_subset _ hsub (fun mn c ↦ c • (genAnnih mn.2 ∘L genCreate mn.1))
      (fun _ _ ↦ zero_smul ℂ _)]
  have hS : ∑ mn ∈ S, coherenceDensity p mn • (genAnnih mn.2 ∘L genCreate mn.1) =
      (1 / 2 : ℂ) • (genAnnih (p : ℕ+) ∘L genCreate (p : ℕ+)) +
      (1 / 2 : ℂ) • (genAnnih ((p : ℕ+) ^ 2) ∘L genCreate ((p : ℕ+) ^ 2)) +
      (1 / 2 : ℂ) • (genAnnih ((p : ℕ+) ^ 2) ∘L genCreate (p : ℕ+)) +
      (1 / 2 : ℂ) • (genAnnih (p : ℕ+) ∘L genCreate ((p : ℕ+) ^ 2)) := by
    rw [Finset.sum_congr rfl fun mn hmn ↦ by rw [hval mn hmn]]
    dsimp only [S]
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp [hne.symm]),
      Finset.sum_pair (by simp [hne])]; abel
  rw [hS, genAnnih_comp_genCreate_self, genAnnih_comp_genCreate_self]
  have hsq : (p : ℕ+) ^ 2 = (p : ℕ+) * (p : ℕ+) := sq (p : ℕ+)
  have hA : genAnnih ((p : ℕ+) ^ 2) ∘L genCreate (p : ℕ+) = genAnnih (p : ℕ+) := by
    rw [hsq, ← genAnnih_mul, ContinuousLinearMap.comp_assoc, genAnnih_comp_genCreate_self,
      ContinuousLinearMap.comp_id]
  have hC : genAnnih (p : ℕ+) ∘L genCreate ((p : ℕ+) ^ 2) = genCreate (p : ℕ+) := by
    rw [hsq, ← genCreate_mul, ← ContinuousLinearMap.comp_assoc, genAnnih_comp_genCreate_self,
      ContinuousLinearMap.id_comp]
  rw [hA, hC]; ext ψ k
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Coherence-amplification commutator** (lines 837--856): exact 8-term expansion of
$[\mathcal{B}_\rho, \rho]$ generating coherences with $|1\rangle$ and $|p^3\rangle$. -/
theorem opComm_coherenceDensity (p : Nat.Primes) :
    opComm (mixedGenBosonOp (coherenceDensity p)) (densityOp (coherenceDensity p)) =
      (1 / 4 : ℂ) • (ketBra ((p : ℕ+) ^ 3) (p : ℕ+) - ketBra (p : ℕ+) ((p : ℕ+) ^ 3) +
        ketBra 1 ((p : ℕ+) ^ 2) - ketBra ((p : ℕ+) ^ 2) 1 +
        ketBra 1 (p : ℕ+) - ketBra (p : ℕ+) 1 +
        ketBra ((p : ℕ+) ^ 3) ((p : ℕ+) ^ 2) - ketBra ((p : ℕ+) ^ 2) ((p : ℕ+) ^ 3)) := by
  let w : FockSpace := ket (p : ℕ+) + ket ((p : ℕ+) ^ 2)
  have hdens : densityOp (coherenceDensity p) = (1 / 2 : ℂ) • rankOneOp w w := by
    rw [coherenceDensity_eq_pureDensity, densityOp_pureDensity]
    have hfx : finsuppToFock ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
        (Finsupp.single (p : ℕ+) 1 + Finsupp.single ((p : ℕ+) ^ 2) 1)) =
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • w := by
      simp [w, map_add, finsuppToFock_single]
    rw [hfx]
    have hs2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    ext ψ k
    simp only [smul_apply, rankOneOp_apply, inner_smul_left, smul_smul, Complex.conj_ofReal]
    rw [show (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * ⟪w, ψ⟫_ℂ * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) =
      ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) * ⟪w, ψ⟫_ℂ by ring,
      hs2]
  let A : FockSpace →L[ℂ] FockSpace := genCreate (p : ℕ+) + genAnnih (p : ℕ+)
  have hA_adj : A.adjoint = A := by
    simp only [A, map_add, genCreate_adjoint, genAnnih_adjoint, add_comm]
  have hAp : genAnnih (p : ℕ+) (ket (p : ℕ+)) = ket 1 := by
    have h1 := congrArg (fun T : FockSpace →L[ℂ] FockSpace ↦ T (ket 1))
      (genAnnih_comp_genCreate_self (p : ℕ+))
    simpa [ContinuousLinearMap.comp_apply, genCreate_ket] using h1
  have hAp2 : genAnnih (p : ℕ+) (ket ((p : ℕ+) ^ 2)) = ket (p : ℕ+) := by
    have h1 := congrArg (fun T : FockSpace →L[ℂ] FockSpace ↦ T (ket (p : ℕ+)))
      (genAnnih_comp_genCreate_self (p : ℕ+))
    simpa [ContinuousLinearMap.comp_apply, genCreate_ket, sq] using h1
  have hAw : A w = w + ket 1 + ket ((p : ℕ+) ^ 3) := by
    simp only [A, w, add_apply, map_add, genCreate_ket, hAp, hAp2,
      show (p : ℕ+) * (p : ℕ+) = (p : ℕ+) ^ 2 from (sq (p : ℕ+)).symm,
      show (p : ℕ+) ^ 2 * (p : ℕ+) = (p : ℕ+) ^ 3 from (pow_succ (p : ℕ+) 2).symm]
    abel
  rw [mixedGenBosonOp_coherenceDensity, hdens, opComm]
  ext ψ k
  have hleft :
      ((ContinuousLinearMap.id ℂ FockSpace + (1 / 2 : ℂ) • A) ((1 / 2 : ℂ) • rankOneOp w w ψ) -
        (1 / 2 : ℂ) • rankOneOp w w ((ContinuousLinearMap.id ℂ FockSpace + (1 / 2 : ℂ) • A) ψ)) =
      (1 / 4 : ℂ) • (rankOneOp (A w) w ψ - rankOneOp w (A w) ψ) := by
    have hcomp : A (rankOneOp w w ψ) = rankOneOp (A w) w ψ :=
      congrArg (fun T : FockSpace →L[ℂ] FockSpace ↦ T ψ) (comp_rankOneOp A w w)
    have hcomp' : rankOneOp w w (A ψ) = rankOneOp w (A w) ψ := by
      have := congrArg (fun T : FockSpace →L[ℂ] FockSpace ↦ T ψ) (rankOneOp_comp w w A)
      rwa [hA_adj] at this
    simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, map_add,
      map_smul, hcomp, hcomp', smul_add, smul_sub, smul_smul]
    ext m; simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  have h2 : rankOneOp (A w) w ψ - rankOneOp w (A w) ψ =
      (ketBra ((p : ℕ+) ^ 3) (p : ℕ+) - ketBra (p : ℕ+) ((p : ℕ+) ^ 3) +
        ketBra 1 ((p : ℕ+) ^ 2) - ketBra ((p : ℕ+) ^ 2) 1 +
        ketBra 1 (p : ℕ+) - ketBra (p : ℕ+) 1 +
        ketBra ((p : ℕ+) ^ 3) ((p : ℕ+) ^ 2) - ketBra ((p : ℕ+) ^ 2) ((p : ℕ+) ^ 3)) ψ := by
    rw [hAw, rankOneOp_apply, rankOneOp_apply, inner_add_left, inner_add_left,
      inner_ket_left, inner_ket_left]
    simp only [w, inner_add_left, inner_ket_left, sub_apply, add_apply, ketBra_apply]
    ext m; simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  change ((ContinuousLinearMap.id ℂ FockSpace + (1 / 2 : ℂ) • A) ((1 / 2 : ℂ) • rankOneOp w w ψ) -
    (1 / 2 : ℂ) • rankOneOp w w ((ContinuousLinearMap.id ℂ FockSpace + (1 / 2 : ℂ) • A) ψ)) k = _
  rw [hleft, h2]; rfl

/-- Basis matrix elements of the coherence-amplification commutator (lines 837--856). -/
theorem inner_opComm_coherenceDensity (p : Nat.Primes) (k l : ℕ+) :
    ⟪ket k, opComm (mixedGenBosonOp (coherenceDensity p))
      (densityOp (coherenceDensity p)) (ket l)⟫_ℂ =
      (1 / 4 : ℂ) * ((if k = (p : ℕ+) ^ 3 ∧ l = (p : ℕ+) then 1 else 0) -
        (if k = (p : ℕ+) ∧ l = (p : ℕ+) ^ 3 then 1 else 0) +
        (if k = 1 ∧ l = (p : ℕ+) ^ 2 then 1 else 0) -
        (if k = (p : ℕ+) ^ 2 ∧ l = 1 then 1 else 0) +
        (if k = 1 ∧ l = (p : ℕ+) then 1 else 0) -
        (if k = (p : ℕ+) ∧ l = 1 then 1 else 0) +
        (if k = (p : ℕ+) ^ 3 ∧ l = (p : ℕ+) ^ 2 then 1 else 0) -
        (if k = (p : ℕ+) ^ 2 ∧ l = (p : ℕ+) ^ 3 then 1 else 0)) := by
  rw [opComm_coherenceDensity]
  simp only [smul_apply, add_apply, sub_apply,
    inner_smul_right, inner_add_right, inner_sub_right, inner_ket_ketBra_ket]

end Papers.arxiv_2609_21438
