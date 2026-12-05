module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Simplicial
   Regularizability of the Pseudo-Moment Cone and Carathéodory-Type Atomic Decomposition of
   Moment Matrices", arXiv:2605.06854, https://arxiv.org/abs/2605.06854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06854.MultiIndices
public import TauCeti.RingTheory.MvPolynomial.Finrank

import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Homogeneous Moment and Pseudo-Moment Cones

This module formalizes the homogeneous polynomial spaces, cones of nonnegative forms and sums of
squares, their dual moment and pseudo-moment cones, generalized multivariate Hankel matrices, and
the exact matrix-realization identities of Kang and Yang (`arXiv:2605.06854v1`, Section 3) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.06854».HomogPoly`, `Papers.«arxiv-2605.06854».homogMonomial`,
  `Papers.«arxiv-2605.06854».homogMonomialBasis`, `Papers.«arxiv-2605.06854».homogSq`:
  homogeneous polynomials $H_{n,d}$, monomial basis, and squaring map into $H_{n,2d}$.
- `Papers.«arxiv-2605.06854».nonnegFormCone`, `Papers.«arxiv-2605.06854».sosFormCone`,
  `Papers.«arxiv-2605.06854».nonnegFormDualCone`, `Papers.«arxiv-2605.06854».pseudoMomentDualCone`,
  `Papers.«arxiv-2605.06854».pointEvalHomog`: primal and dual cones $P_{n,2d}$, $\Sigma_{n,2d}$,
  $P_{n,2d}^*$, $\Sigma_{n,2d}^*$, and point evaluations $\ell_z$.
- `Papers.«arxiv-2605.06854».hankelSubspace`, `Papers.«arxiv-2605.06854».rieszHomogMatrix`,
  `Papers.«arxiv-2605.06854».atomicMomentMatrixCone`,
  `Papers.«arxiv-2605.06854».pseudoMomentMatrixCone`,
  `Papers.«arxiv-2605.06854».map_rieszHomogMatrix_pseudoMomentDualCone`,
  `Papers.«arxiv-2605.06854».map_rieszHomogMatrix_nonnegFormDualCone`: Hankel subspace
  $\mathcal{H}_{n,d}$ (`\eqref{eq:pre:hankel}`) and matrix realizations
  $\mathcal{M}_{n,2d}^{\mathsf{atm}}$ (`\eqref{eq:pre:moment-cone-atm}`) and
  $\mathcal{M}_{n,2d}^{\mathsf{ps}}$ (`\eqref{eq:pre:moment-cone-ps}`).

## Source correspondence

Corresponds to `sections/preliminary.tex` (`\label{sec:pre}`,
`\eqref{eq:pre:moment-cones}`, `\eqref{eq:pre:moment-cone-atm}`, `\eqref{eq:pre:moment-cone-ps}`,
`\eqref{eq:pre:hankel}`).

-/

@[expose] public section

open MvPolynomial

namespace Papers.arxiv_2605_06854

/-- The real vector space $H_{n,d}$ of homogeneous polynomials of degree $d$ in $n$ variables. -/
abbrev HomogPoly (n d : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.homogeneousSubmodule (Fin n) ℝ d

/-- Canonical monomial basis element $x^\alpha \in H_{n,d}$ for $\alpha \in \mathbb{N}_d^n$. -/
noncomputable def homogMonomial (n d : ℕ) (α : HomogeneousIndex n d) : HomogPoly n d :=
  ⟨monomial (Finsupp.equivFunOnFinite.symm α.1) 1,
    isHomogeneous_monomial 1 (by
      rw [Finsupp.degree_eq_sum]
      simpa using α.2)⟩

@[simp, grind =]
theorem coe_homogMonomial (n d : ℕ) (α : HomogeneousIndex n d) :
    (homogMonomial n d α : MvPolynomial (Fin n) ℝ) =
      monomial (Finsupp.equivFunOnFinite.symm α.1) 1 := rfl

/-- Canonical monomial basis of $H_{n,d}$ indexed by `HomogeneousIndex n d`. -/
noncomputable def homogMonomialBasis (n d : ℕ) :
    Module.Basis (HomogeneousIndex n d) ℝ (HomogPoly n d) :=
  (TauCeti.homogeneousMonomialBasis (σ := Fin n) (R := ℝ) d).reindex
    (homogeneousIndexEquivFinsupp n d).symm

@[simp, grind =]
theorem homogMonomialBasis_apply (n d : ℕ) (α : HomogeneousIndex n d) :
    homogMonomialBasis n d α = homogMonomial n d α := by
  apply Subtype.ext
  rw [homogMonomialBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    TauCeti.coe_homogeneousMonomialBasis, coe_homogMonomial]
  rfl

@[simp, grind =]
theorem homogMonomialBasis_repr_apply (n d : ℕ) (p : HomogPoly n d) (α : HomogeneousIndex n d) :
    (homogMonomialBasis n d).repr p α =
      p.1.coeff (Finsupp.equivFunOnFinite.symm α.1) := by
  rw [homogMonomialBasis, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
    TauCeti.homogeneousMonomialBasis_repr_apply]
  rfl

/-- Squaring map $q \mapsto q^2$ from $H_{n,d}$ into $H_{n,2d}$. -/
noncomputable def homogSq (n d : ℕ) (q : HomogPoly n d) : HomogPoly n (2 * d) :=
  ⟨q.1 ^ 2, by simpa [sq, two_mul] using q.2.mul q.2⟩

@[simp, grind =]
theorem coe_homogSq (n d : ℕ) (q : HomogPoly n d) :
    (homogSq n d q : MvPolynomial (Fin n) ℝ) = q.1 ^ 2 := rfl

/-- The pointed cone $P_{n,2d} = \{p \in H_{n,2d} \mid \forall x \in \mathbb{R}^n,\, p(x) \ge 0\}$
of nonnegative homogeneous forms of degree $2d$. -/
noncomputable def nonnegFormCone (n d : ℕ) : PointedCone ℝ (HomogPoly n (2 * d)) where
  carrier := {p | ∀ x : Fin n → ℝ, 0 ≤ eval x p.1}
  add_mem' {p q} hp hq x := by
    rw [Submodule.coe_add, map_add]
    exact add_nonneg (hp x) (hq x)
  zero_mem' x := by simp
  smul_mem' c {p} hp x := by
    change 0 ≤ eval x ((c : ℝ) • p.1)
    rw [smul_eq_C_mul, map_mul, eval_C]
    exact mul_nonneg c.2 (hp x)

/-- Definitional carrier formula for `nonnegFormCone`. -/
theorem nonnegFormCone_def (n d : ℕ) :
    (nonnegFormCone n d : Set (HomogPoly n (2 * d))) =
      {p | ∀ x : Fin n → ℝ, 0 ≤ eval x p.1} := rfl

@[simp, grind =]
theorem mem_nonnegFormCone_iff {n d : ℕ} {p : HomogPoly n (2 * d)} :
    p ∈ nonnegFormCone n d ↔ ∀ x : Fin n → ℝ, 0 ≤ eval x p.1 := Iff.rfl

/-- The pointed cone $\Sigma_{n,2d} = \mathrm{cone}\{q^2 \mid q \in H_{n,d}\}$ of sum-of-squares
homogeneous forms of degree $2d$. -/
noncomputable def sosFormCone (n d : ℕ) : PointedCone ℝ (HomogPoly n (2 * d)) :=
  PointedCone.hull ℝ (Set.range (homogSq n d))

/-- Definitional formula for `sosFormCone`. -/
theorem sosFormCone_def (n d : ℕ) :
    sosFormCone n d = PointedCone.hull ℝ (Set.range (homogSq n d)) := rfl

theorem homogSq_mem_sosFormCone (n d : ℕ) (q : HomogPoly n d) :
    homogSq n d q ∈ sosFormCone n d :=
  PointedCone.subset_hull ⟨q, rfl⟩

/-- Every sum-of-squares homogeneous form is nonnegative (`\Sigma_{n,2d} \subseteq P_{n,2d}`). -/
theorem sosFormCone_le_nonnegFormCone (n d : ℕ) :
    sosFormCone n d ≤ nonnegFormCone n d := by
  rw [sosFormCone_def, Submodule.span_le]
  rintro _ ⟨q, rfl⟩ x
  rw [coe_homogSq, map_pow]
  exact sq_nonneg (eval x q.1)

/-- Dual cone $P_{n,2d}^* = \{\ell \in H_{n,2d}^* \mid \forall p \in P_{n,2d},\, \ell(p) \ge 0\}$.
-/
noncomputable def nonnegFormDualCone (n d : ℕ) :
    PointedCone ℝ (Module.Dual ℝ (HomogPoly n (2 * d))) :=
  PointedCone.dual (Module.Dual.eval ℝ (HomogPoly n (2 * d)))
    (nonnegFormCone n d : Set (HomogPoly n (2 * d)))

/-- Definitional formula for `nonnegFormDualCone`. -/
theorem nonnegFormDualCone_def (n d : ℕ) :
    nonnegFormDualCone n d =
      PointedCone.dual (Module.Dual.eval ℝ (HomogPoly n (2 * d)))
        (nonnegFormCone n d : Set (HomogPoly n (2 * d))) := rfl

@[simp, grind =]
theorem mem_nonnegFormDualCone_iff {n d : ℕ} {ℓ : Module.Dual ℝ (HomogPoly n (2 * d))} :
    ℓ ∈ nonnegFormDualCone n d ↔ ∀ p ∈ nonnegFormCone n d, 0 ≤ ℓ p :=
  PointedCone.mem_dual

/-- Homogeneous pseudo-moment cone
$\Sigma_{n,2d}^* = \{\ell \in H_{n,2d}^* \mid \forall q \in H_{n,d},\, \ell(q^2) \ge 0\}$. -/
noncomputable def pseudoMomentDualCone (n d : ℕ) :
    PointedCone ℝ (Module.Dual ℝ (HomogPoly n (2 * d))) :=
  PointedCone.dual (Module.Dual.eval ℝ (HomogPoly n (2 * d)))
    (sosFormCone n d : Set (HomogPoly n (2 * d)))

/-- Definitional formula for `pseudoMomentDualCone`. -/
theorem pseudoMomentDualCone_def (n d : ℕ) :
    pseudoMomentDualCone n d =
      PointedCone.dual (Module.Dual.eval ℝ (HomogPoly n (2 * d)))
        (sosFormCone n d : Set (HomogPoly n (2 * d))) := rfl

theorem mem_pseudoMomentDualCone_iff_forall_sos {n d : ℕ}
    {ℓ : Module.Dual ℝ (HomogPoly n (2 * d))} :
    ℓ ∈ pseudoMomentDualCone n d ↔ ∀ p ∈ sosFormCone n d, 0 ≤ ℓ p :=
  PointedCone.mem_dual

/-- Membership in $\Sigma_{n,2d}^*$ is equivalent to $\ell(q^2) \ge 0$ for all $q \in H_{n,d}$. -/
@[simp, grind =]
theorem mem_pseudoMomentDualCone_iff {n d : ℕ} {ℓ : Module.Dual ℝ (HomogPoly n (2 * d))} :
    ℓ ∈ pseudoMomentDualCone n d ↔ ∀ q : HomogPoly n d, 0 ≤ ℓ (homogSq n d q) := by
  rw [mem_pseudoMomentDualCone_iff_forall_sos]
  refine ⟨fun h q ↦ h _ (homogSq_mem_sosFormCone n d q), fun h p hp ↦ ?_⟩
  rw [sosFormCone_def, PointedCone.mem_hull_set] at hp
  rcases hp with ⟨c, hc_sub, hc_nn, rfl⟩
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_nonneg fun x hx ↦ ?_
  rcases hc_sub hx with ⟨q, rfl⟩
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg (hc_nn _) (h q)

/-- Dual inclusion $P_{n,2d}^* \subseteq \Sigma_{n,2d}^*$. -/
theorem nonnegFormDualCone_le_pseudoMomentDualCone (n d : ℕ) :
    nonnegFormDualCone n d ≤ pseudoMomentDualCone n d :=
  fun _ hℓ _ hp ↦ hℓ (sosFormCone_le_nonnegFormCone n d hp)

/-- Point-evaluation linear functional $\ell_z \in H_{n,d}^*$ given by $\ell_z(p) = p(z)$. -/
noncomputable def pointEvalHomog (n d : ℕ) (z : Fin n → ℝ) :
    Module.Dual ℝ (HomogPoly n d) :=
  (aeval z).toLinearMap.comp (HomogPoly n d).subtype

/-- Definitional formula for `pointEvalHomog`. -/
theorem pointEvalHomog_def (n d : ℕ) (z : Fin n → ℝ) :
    pointEvalHomog n d z = (aeval z).toLinearMap.comp (HomogPoly n d).subtype := rfl

@[simp, grind =]
theorem pointEvalHomog_apply (n d : ℕ) (z : Fin n → ℝ) (p : HomogPoly n d) :
    pointEvalHomog n d z p = eval z p.1 := by
  simp [pointEvalHomog_def, aeval_eq_eval]

theorem pointEvalHomog_mem_nonnegFormDualCone (n d : ℕ) (z : Fin n → ℝ) :
    pointEvalHomog n (2 * d) z ∈ nonnegFormDualCone n d :=
  mem_nonnegFormDualCone_iff.mpr fun _ hp ↦ hp z

-- Source: \eqref{eq:pre:hankel}
/-- Generalized multivariate Hankel matrix subspace
$\mathcal{H}_{n,d} \subseteq \mathbb{S}^{\mathbb{N}_d^n}$. -/
def hankelSubspace (n d : ℕ) :
    Submodule ℝ (Matrix.SymmFrobenius (HomogeneousIndex n d)) where
  carrier := {X | ∀ α β α' β' : HomogeneousIndex n d,
    α.1 + β.1 = α'.1 + β'.1 → X.toMatrix α β = X.toMatrix α' β'}
  add_mem' {X Y} hX hY α β α' β' h := by
    simp only [map_add, Matrix.add_apply]
    rw [hX α β α' β' h, hY α β α' β' h]
  zero_mem' _ _ _ _ _ := by simp
  smul_mem' c {X} hX α β α' β' h := by
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul]
    rw [hX α β α' β' h]

/-- Definitional carrier formula for `hankelSubspace`. -/
theorem hankelSubspace_def (n d : ℕ) :
    (hankelSubspace n d : Set (Matrix.SymmFrobenius (HomogeneousIndex n d))) =
      {X | ∀ α β α' β' : HomogeneousIndex n d,
        α.1 + β.1 = α'.1 + β'.1 → X.toMatrix α β = X.toMatrix α' β'} := rfl

@[simp, grind =]
theorem mem_hankelSubspace_iff {n d : ℕ}
    {X : Matrix.SymmFrobenius (HomogeneousIndex n d)} :
    X ∈ hankelSubspace n d ↔
      ∀ α β α' β' : HomogeneousIndex n d,
        α.1 + β.1 = α'.1 + β'.1 → X.toMatrix α β = X.toMatrix α' β' := Iff.rfl

/-- Matrix realization linear map $M : H_{n,2d}^* \to \mathbb{S}^{\mathbb{N}_d^n}$ sending $\ell$
to the symmetric matrix with $(\alpha, \beta)$-entry $\ell(x^{\alpha+\beta})$. -/
noncomputable def rieszHomogMatrix (n d : ℕ) :
    Module.Dual ℝ (HomogPoly n (2 * d)) →ₗ[ℝ] Matrix.SymmFrobenius (HomogeneousIndex n d) where
  toFun ℓ := Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun α β ↦ ℓ (homogMonomial n (2 * d) ⟨α.1 + β.1, by
      simp [Finset.sum_add_distrib, α.2, β.2, two_mul]⟩))
    (by
      ext α β
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      congr 2
      exact HomogeneousIndex.ext (add_comm β.1 α.1))
  map_add' ℓ₁ ℓ₂ := by ext α β; simp
  map_smul' c ℓ := by ext α β; simp

/-- Definitional entry formula for `rieszHomogMatrix`. -/
@[simp, grind =]
theorem rieszHomogMatrix_toMatrix_apply (n d : ℕ)
    (ℓ : Module.Dual ℝ (HomogPoly n (2 * d))) (α β : HomogeneousIndex n d) :
    (rieszHomogMatrix n d ℓ).toMatrix α β =
      ℓ (homogMonomial n (2 * d) ⟨α.1 + β.1, by
        simp [Finset.sum_add_distrib, α.2, β.2, two_mul]⟩) := rfl

/-- Greedy splitting lemma: every multi-index $\gamma \in \mathbb{N}_{2d}^n$ decomposes as
$\gamma = \alpha + \beta$ with $\alpha, \beta \in \mathbb{N}_d^n$. -/
private lemma exists_add_eq_of_homogeneousIndex_two_mul {n d : ℕ}
    (γ : HomogeneousIndex n (2 * d)) :
    ∃ α β : HomogeneousIndex n d, α.1 + β.1 = γ.1 := by
  suffices hgen : ∀ {m k₁ k₂ : ℕ} (δ : Fin m → ℕ), ∑ i, δ i = k₁ + k₂ →
      ∃ u v : Fin m → ℕ, (∑ i, u i = k₁) ∧ (∑ i, v i = k₂) ∧ u + v = δ by
    obtain ⟨u, v, hu, hv, huv⟩ := hgen γ.1 (by simpa [two_mul] using γ.2)
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩
  intro m
  induction m with
  | zero =>
    intro k₁ k₂ δ hδ
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hδ
    exact ⟨0, 0, by simp; omega, by simp; omega, funext fun i ↦ i.elim0⟩
  | succ m ih =>
    intro k₁ k₂ δ hδ
    rw [Fin.sum_univ_succ] at hδ
    let x₀ := min (δ 0) k₁
    let y₀ := δ 0 - x₀
    have hx₀ : x₀ ≤ k₁ := min_le_right _ _
    have hy₀ : y₀ ≤ k₂ := by dsimp [x₀, y₀]; omega
    have hxy₀ : x₀ + y₀ = δ 0 := Nat.add_sub_of_le (min_le_left _ _)
    have hrem : ∑ i : Fin m, δ i.succ = (k₁ - x₀) + (k₂ - y₀) := by omega
    obtain ⟨u', v', hu', hv', huv'⟩ := ih (fun i : Fin m ↦ δ i.succ) hrem
    refine ⟨Fin.cons x₀ u', Fin.cons y₀ v', ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      have h1 : (∑ i : Fin m, Fin.cons (α := fun _ ↦ ℕ) x₀ u' i.succ) = ∑ i, u' i :=
        Finset.sum_congr rfl fun i _ ↦ Fin.cons_succ (α := fun _ ↦ ℕ) x₀ u' i
      rw [h1, hu']; omega
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      have h1 : (∑ i : Fin m, Fin.cons (α := fun _ ↦ ℕ) y₀ v' i.succ) = ∑ i, v' i :=
        Finset.sum_congr rfl fun i _ ↦ Fin.cons_succ (α := fun _ ↦ ℕ) y₀ v' i
      rw [h1, hv']; omega
    · funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [hxy₀]
      · simpa using congrFun huv' j

/-- `rieszHomogMatrix n d` is injective (`H_{n,2d}^*` embeds into symmetric matrices). -/
theorem rieszHomogMatrix_injective (n d : ℕ) :
    Function.Injective (rieszHomogMatrix n d) := by
  intro ℓ₁ ℓ₂ h
  refine (homogMonomialBasis n (2 * d)).ext fun γ ↦ ?_
  obtain ⟨α, β, hαβ⟩ := exists_add_eq_of_homogeneousIndex_two_mul γ
  have hentry := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix h) α) β
  rw [rieszHomogMatrix_toMatrix_apply, rieszHomogMatrix_toMatrix_apply] at hentry
  have hγ : (⟨α.1 + β.1, by simp [Finset.sum_add_distrib, α.2, β.2, two_mul]⟩ :
      HomogeneousIndex n (2 * d)) = γ := HomogeneousIndex.ext hαβ
  rw [hγ] at hentry
  simpa only [homogMonomialBasis_apply] using hentry

/-- The image of `rieszHomogMatrix n d` is precisely `hankelSubspace n d`. -/
theorem range_rieszHomogMatrix (n d : ℕ) :
    LinearMap.range (rieszHomogMatrix n d) = hankelSubspace n d := by
  ext X
  rw [LinearMap.mem_range, mem_hankelSubspace_iff]
  refine ⟨?_, fun hX ↦ ?_⟩
  · rintro ⟨ℓ, rfl⟩ α β α' β' h
    rw [rieszHomogMatrix_toMatrix_apply, rieszHomogMatrix_toMatrix_apply]
    congr 2
    exact HomogeneousIndex.ext h
  · classical
    choose fα fβ hf using fun γ : HomogeneousIndex n (2 * d) ↦
      exists_add_eq_of_homogeneousIndex_two_mul γ
    let ℓ : Module.Dual ℝ (HomogPoly n (2 * d)) :=
      (homogMonomialBasis n (2 * d)).constr ℝ fun γ ↦ X.toMatrix (fα γ) (fβ γ)
    refine ⟨ℓ, ?_⟩
    ext α β
    rw [rieszHomogMatrix_toMatrix_apply]
    let γ : HomogeneousIndex n (2 * d) :=
      ⟨α.1 + β.1, by simp [Finset.sum_add_distrib, α.2, β.2, two_mul]⟩
    have hγ : homogMonomial n (2 * d) γ = homogMonomialBasis n (2 * d) γ :=
      (homogMonomialBasis_apply n (2 * d) γ).symm
    change ℓ (homogMonomial n (2 * d) γ) = X.toMatrix α β
    rw [hγ]
    have hconstr : ℓ (homogMonomialBasis n (2 * d) γ) = X.toMatrix (fα γ) (fβ γ) :=
      Module.Basis.constr_basis (homogMonomialBasis n (2 * d)) ℝ _ γ
    rw [hconstr]
    exact hX (fα γ) (fβ γ) α β (hf γ)

/-- Matrix realization of the point-evaluation functional $\ell_z$:
$M(\ell_z) = v_d(z) v_d(z)^\top$. -/
@[simp, grind =]
theorem rieszHomogMatrix_pointEvalHomog (n d : ℕ) (z : Fin n → ℝ) :
    rieszHomogMatrix n d (pointEvalHomog n (2 * d) z) =
      Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d z) := by
  ext α β
  let γ : HomogeneousIndex n (2 * d) :=
    ⟨α.1 + β.1, by simp [Finset.sum_add_distrib, α.2, β.2, two_mul]⟩
  change pointEvalHomog n (2 * d) z (homogMonomial n (2 * d) γ) =
    (Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d z)).toMatrix α β
  rw [pointEvalHomog_apply, coe_homogMonomial, eval_monomial_eq_multiPower]
  change multiPower z (α.1 + β.1) = _
  rw [multiPower_add, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    homogMonomialVecLp_apply, homogMonomialVecLp_apply]

/-- Quadratic form identity for `rieszHomogMatrix n d ℓ`:
$c^\top M(\ell) c = \ell\bigl((\sum_\alpha c_\alpha x^\alpha)^2\bigr)$. -/
theorem dotProduct_rieszHomogMatrix_mulVec (n d : ℕ)
    (ℓ : Module.Dual ℝ (HomogPoly n (2 * d))) (c : HomogeneousIndex n d → ℝ) :
    dotProduct c ((rieszHomogMatrix n d ℓ).toMatrix.mulVec c) =
      ℓ (homogSq n d (∑ α, c α • homogMonomial n d α)) := by
  have hsq : homogSq n d (∑ α, c α • homogMonomial n d α) =
      ∑ α, ∑ β, (c α * c β) • homogMonomial n (2 * d) ⟨α.1 + β.1, by
        simp [Finset.sum_add_distrib, α.2, β.2, two_mul]⟩ := by
    apply Subtype.ext
    rw [coe_homogSq, Submodule.coe_sum, sq, Finset.sum_mul, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    let γ : HomogeneousIndex n (2 * d) :=
      ⟨α.1 + β.1, by simp [Finset.sum_add_distrib, α.2, β.2, two_mul]⟩
    change (c α • (homogMonomial n d α : MvPolynomial (Fin n) ℝ)) *
        (c β • (homogMonomial n d β : MvPolynomial (Fin n) ℝ)) =
      (c α * c β) • (homogMonomial n (2 * d) γ : MvPolynomial (Fin n) ℝ)
    simp only [coe_homogMonomial, smul_eq_C_mul]
    have hfs : Finsupp.equivFunOnFinite.symm γ.1 =
        Finsupp.equivFunOnFinite.symm α.1 + Finsupp.equivFunOnFinite.symm β.1 := by
      ext i
      rfl
    have hmul : monomial (Finsupp.equivFunOnFinite.symm γ.1) (1 : ℝ) =
        monomial (Finsupp.equivFunOnFinite.symm α.1) 1 *
          monomial (Finsupp.equivFunOnFinite.symm β.1) 1 := by
      rw [hfs, monomial_mul_monomial, one_mul]
    rw [hmul, map_mul]
    ring
  rw [hsq, map_sum]
  simp only [dotProduct, Matrix.mulVec, rieszHomogMatrix_toMatrix_apply, map_sum, map_smul,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

/-- A functional $\ell \in H_{n,2d}^*$ lies in $\Sigma_{n,2d}^*$ iff its matrix realization
$M(\ell)$ is positive semidefinite. -/
theorem posSemidef_rieszHomogMatrix_iff {n d : ℕ}
    {ℓ : Module.Dual ℝ (HomogPoly n (2 * d))} :
    (rieszHomogMatrix n d ℓ).toMatrix.PosSemidef ↔ ℓ ∈ pseudoMomentDualCone n d := by
  rw [mem_pseudoMomentDualCone_iff]
  refine ⟨fun hpsd q ↦ ?_, fun hℓ ↦ ?_⟩
  · let c : HomogeneousIndex n d → ℝ := fun α ↦ (homogMonomialBasis n d).repr q α
    have hq : q = ∑ α, c α • homogMonomial n d α := by
      simpa only [c, homogMonomialBasis_apply] using (homogMonomialBasis n d).sum_repr q |>.symm
    rw [hq, ← dotProduct_rieszHomogMatrix_mulVec]
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg c
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (rieszHomogMatrix n d ℓ).isHermitian_toMatrix fun c ↦ ?_
    rw [star_trivial, dotProduct_rieszHomogMatrix_mulVec]
    exact hℓ _

-- Source: \eqref{eq:pre:moment-cone-atm}
/-- Cone of moment matrices with representing measures
$\mathcal{M}_{n,2d}^{\mathsf{atm}} = \mathrm{cone}\{v_d(z) v_d(z)^\top \mid z \in \mathbb{R}^n\}$.
-/
noncomputable def atomicMomentMatrixCone (n d : ℕ) :
    PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex n d)) :=
  PointedCone.hull ℝ
    (Set.range fun z : Fin n → ℝ ↦ Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d z))

/-- Definitional formula for `atomicMomentMatrixCone`. -/
theorem atomicMomentMatrixCone_def (n d : ℕ) :
    atomicMomentMatrixCone n d =
      PointedCone.hull ℝ
        (Set.range fun z : Fin n → ℝ ↦ Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d z)) :=
  rfl

theorem outerSelf_homogMonomialVecLp_mem_atomicMomentMatrixCone (n d : ℕ) (z : Fin n → ℝ) :
    Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d z) ∈ atomicMomentMatrixCone n d :=
  PointedCone.subset_hull ⟨z, rfl⟩

-- Source: \eqref{eq:pre:moment-cone-ps}
/-- Cone of pseudo-moment matrices
$\mathcal{M}_{n,2d}^{\mathsf{ps}} = \mathcal{H}_{n,d} \cap \mathbb{S}_+^{\mathbb{N}_d^n}$. -/
noncomputable def pseudoMomentMatrixCone (n d : ℕ) :
    PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex n d)) :=
  (hankelSubspace n d : PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex n d))) ⊓
    (ProperCone.psdCone (HomogeneousIndex n d)).toPointedCone

/-- Definitional formula for `pseudoMomentMatrixCone`. -/
theorem pseudoMomentMatrixCone_def (n d : ℕ) :
    pseudoMomentMatrixCone n d =
      (hankelSubspace n d : PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex n d))) ⊓
        (ProperCone.psdCone (HomogeneousIndex n d)).toPointedCone := rfl

@[simp, grind =]
theorem mem_pseudoMomentMatrixCone_iff {n d : ℕ}
    {X : Matrix.SymmFrobenius (HomogeneousIndex n d)} :
    X ∈ pseudoMomentMatrixCone n d ↔
      X ∈ hankelSubspace n d ∧ X.toMatrix.PosSemidef := Iff.rfl

/-- Inclusion $\mathcal{M}_{n,2d}^{\mathsf{atm}} \subseteq \mathcal{M}_{n,2d}^{\mathsf{ps}}$. -/
theorem atomicMomentMatrixCone_le_pseudoMomentMatrixCone (n d : ℕ) :
    atomicMomentMatrixCone n d ≤ pseudoMomentMatrixCone n d := by
  rw [atomicMomentMatrixCone_def, Submodule.span_le]
  rintro _ ⟨z, rfl⟩
  dsimp only
  rw [SetLike.mem_coe, mem_pseudoMomentMatrixCone_iff]
  refine ⟨?_, ProperCone.outerSelf_mem_psdCone (homogMonomialVecLp d z)⟩
  rw [← rieszHomogMatrix_pointEvalHomog, ← range_rieszHomogMatrix]
  exact ⟨pointEvalHomog n (2 * d) z, rfl⟩

-- Source: \eqref{eq:pre:moment-cone-ps}
/-- Exact matrix realization identity:
$\{M(\ell) \mid \ell \in \Sigma_{n,2d}^*\} = \mathcal{M}_{n,2d}^{\mathsf{ps}}$. -/
theorem map_rieszHomogMatrix_pseudoMomentDualCone (n d : ℕ) :
    (pseudoMomentDualCone n d).map (rieszHomogMatrix n d) = pseudoMomentMatrixCone n d := by
  ext X
  rw [PointedCone.mem_map, mem_pseudoMomentMatrixCone_iff]
  refine ⟨?_, fun ⟨hHankel, hpsd⟩ ↦ ?_⟩
  · rintro ⟨ℓ, hℓ, rfl⟩
    refine ⟨?_, posSemidef_rieszHomogMatrix_iff.mpr hℓ⟩
    rw [← range_rieszHomogMatrix]
    exact ⟨ℓ, rfl⟩
  · rw [← range_rieszHomogMatrix, LinearMap.mem_range] at hHankel
    rcases hHankel with ⟨ℓ, rfl⟩
    exact ⟨ℓ, posSemidef_rieszHomogMatrix_iff.mp hpsd, rfl⟩

/-- Closedness of the conic hull of point evaluations in $H_{n,2d}^*$ (for all
$n, d \in \mathbb{N}$). -/
private lemma isClosed_hull_range_pointEvalHomog (n d : ℕ) :
    let _ : TopologicalSpace (Module.Dual ℝ (HomogPoly n (2 * d))) :=
      moduleTopology ℝ (Module.Dual ℝ (HomogPoly n (2 * d)))
    IsClosed (PointedCone.hull ℝ (Set.range (pointEvalHomog n (2 * d))) :
      Set (Module.Dual ℝ (HomogPoly n (2 * d)))) := by
  let _ : TopologicalSpace (Module.Dual ℝ (HomogPoly n (2 * d))) :=
    moduleTopology ℝ (Module.Dual ℝ (HomogPoly n (2 * d)))
  have : IsModuleTopology ℝ (Module.Dual ℝ (HomogPoly n (2 * d))) := ⟨rfl⟩
  by_cases hd : d = 0
  · subst hd
    have hrange : Set.range (pointEvalHomog n 0) = {pointEvalHomog n 0 0} := by
      ext ℓ
      simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ ?_, fun h ↦ ⟨0, h.symm⟩⟩
      ext q
      rw [pointEvalHomog_apply, pointEvalHomog_apply]
      have htd0 : q.1.totalDegree = 0 :=
        (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin n)).mpr q.2
      have hq : q.1 = C (q.1.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      rw [hq, eval_C, eval_C]
    rw [mul_zero, hrange]
    set v₀ := pointEvalHomog n 0 0
    have hray : (PointedCone.hull ℝ ({v₀} : Set (Module.Dual ℝ (HomogPoly n 0))) : Set _) =
        (fun t : ℝ ↦ t • v₀) '' Set.Ici 0 := by
      ext ℓ
      simp [PointedCone.mem_hull_singleton]
    rw [hray]
    have : T2Space (Module.Dual ℝ (HomogPoly n 0)) :=
      TauCeti.ModuleTopology.t2Space (Module.finBasis ℝ (Module.Dual ℝ (HomogPoly n 0)))
    by_cases hv₀ : v₀ = 0
    · have h0 : ((fun t : ℝ ↦ t • v₀) '' Set.Ici 0) = {0} := by
        ext x; simp [hv₀]
      rw [h0]
      exact isClosed_singleton
    · let e := (Module.finBasis ℝ (Module.Dual ℝ (HomogPoly n 0))).equivFun
      have he_cont : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
      obtain ⟨j, hj⟩ : ∃ j, e v₀ j ≠ 0 := by
        by_contra! hall
        exact hv₀ (e.injective (funext fun j ↦ by simpa using hall j))
      let φ : Module.Dual ℝ (HomogPoly n 0) → ℝ := fun x ↦ e x j / e v₀ j
      have hφ_cont : Continuous φ := (continuous_apply j).comp he_cont |>.div_const _
      have hset : ((fun t : ℝ ↦ t • v₀) '' Set.Ici 0) =
          {x | 0 ≤ φ x ∧ x = φ x • v₀} := by
        ext x
        simp only [Set.mem_image, Set.mem_Ici, Set.mem_ofPred_eq]
        refine ⟨fun ⟨t, ht, htx⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨φ x, h1, h2.symm⟩⟩
        rw [← htx]
        have hφt : φ (t • v₀) = t := by simp [φ, mul_div_cancel_right₀ _ hj]
        exact ⟨by linarith, by rw [hφt]⟩
      rw [hset]
      have := IsModuleTopology.toContinuousSMul ℝ (Module.Dual ℝ (HomogPoly n 0))
      exact (isClosed_Ici.preimage hφ_cont).inter
        (isClosed_eq continuous_id (hφ_cont.smul continuous_const))
  · by_cases hn : n = 0
    · subst hn
      have : Subsingleton (HomogPoly 0 (2 * d)) := by
        refine ⟨fun p q ↦ Subtype.ext ?_⟩
        have hp0 : p.1.IsHomogeneous 0 := isHomogeneous_of_isEmpty (σ := Fin 0) ℝ p.1
        have hq0 : q.1.IsHomogeneous 0 := isHomogeneous_of_isEmpty (σ := Fin 0) ℝ q.1
        have hp_zero : p.1 = 0 := by
          by_contra hpne
          have := hp0.inj_right p.2 hpne
          omega
        have hq_zero : q.1 = 0 := by
          by_contra hqne
          have := hq0.inj_right q.2 hqne
          omega
        exact hp_zero.trans hq_zero.symm
      have : Subsingleton (Module.Dual ℝ (HomogPoly 0 (2 * d))) := inferInstance
      exact Set.Subsingleton.isClosed Set.subsingleton_of_subsingleton
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      let M := Matrix.SymmFrobenius (HomogeneousIndex n d)
      have hM_closed : IsClosed (atomicMomentMatrixCone n d : Set M) := by
        let S1 : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
        let f : EuclideanSpace ℝ (Fin n) → M :=
          fun u ↦ Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d u.ofLp)
        have hf_cont : Continuous f := by
          have : IsModuleTopology ℝ (EuclideanSpace ℝ (HomogeneousIndex n d)) :=
            isModuleTopologyOfFiniteDimensional
          have : IsModuleTopology ℝ M := isModuleTopologyOfFiniteDimensional
          have hvec : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
              homogMonomialVecLp d u.ofLp) := by
            refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α ↦ ?_)
            change Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, u.ofLp i ^ α.1 i)
            have hprod : ∀ s : Finset (Fin n),
                Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ ∏ i ∈ s, u.ofLp i ^ α.1 i) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simpa using continuous_const
              | insert a s ha ih =>
                simp only [Finset.prod_insert ha]
                exact ((PiLp.continuous_apply 2 _ a).pow (α.1 a)).mul ih
            exact hprod Finset.univ
          let B : EuclideanSpace ℝ (HomogeneousIndex n d) →ₗ[ℝ]
              EuclideanSpace ℝ (HomogeneousIndex n d) →ₗ[ℝ] M :=
            { toFun := fun v ↦
                { toFun := fun w ↦ Matrix.SymmFrobenius.ofIsSymm
                    ((2⁻¹ : ℝ) • (Matrix.vecMulVec v.ofLp w.ofLp + Matrix.vecMulVec w.ofLp v.ofLp))
                    (by ext α β; simp [Matrix.vecMulVec_apply]; ring)
                  map_add' := fun w₁ w₂ ↦ by
                    ext α β; simp [Matrix.vecMulVec_apply]; ring
                  map_smul' := fun c w ↦ by
                    ext α β; simp [Matrix.vecMulVec_apply]; ring }
              map_add' := fun v₁ v₂ ↦ by
                ext w α β; simp [Matrix.vecMulVec_apply]; ring
              map_smul' := fun c v ↦ by
                ext w α β; simp [Matrix.vecMulVec_apply]; ring }
          have hB_cont : Continuous fun p : EuclideanSpace ℝ (HomogeneousIndex n d) ×
              EuclideanSpace ℝ (HomogeneousIndex n d) ↦ B p.1 p.2 :=
            IsModuleTopology.continuous_bilinear_of_finite_left B
          have hf_eq : f = fun u ↦ B (homogMonomialVecLp d u.ofLp)
              (homogMonomialVecLp d u.ofLp) := by
            funext u; ext α β; simp [B, f, Matrix.vecMulVec_apply]; ring
          rw [hf_eq]
          exact hB_cont.comp (hvec.prodMk hvec)
        let Ψ : EuclideanSpace ℝ (Fin n) → M :=
          fun u ↦ if u = 0 then 0 else (‖u‖ ^ 2) • f (‖u‖⁻¹ • u)
        have hΨ_hom : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin n)), Ψ (t • u) = (t ^ 2) • Ψ u := by
          intro t u
          by_cases ht : t = 0
          · subst ht; simp [Ψ]
          · by_cases hu : u = 0
            · subst hu; simp [Ψ]
            · have htu : t • u ≠ 0 := smul_ne_zero ht hu
              simp only [Ψ, htu, hu, ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
                mul_smul]
              congr 2
              have hunit : (|t| * ‖u‖)⁻¹ • (t • u) = (|t|⁻¹ * t) • (‖u‖⁻¹ • u) := by
                ext i
                simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_inv]
                ring
              have hsign_sq : (|t|⁻¹ * t) ^ 2 = 1 := by
                calc (|t|⁻¹ * t) ^ 2 = |t|⁻¹ ^ 2 * t ^ 2 := mul_pow _ _ 2
                  _ = (|t| ^ 2)⁻¹ * t ^ 2 := by rw [inv_pow]
                  _ = (t ^ 2)⁻¹ * t ^ 2 := by rw [sq_abs]
                  _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 ht)
              rw [hunit]
              dsimp only [f]
              have hofLp : ((|t|⁻¹ * t) • (‖u‖⁻¹ • u)).ofLp =
                  (|t|⁻¹ * t) • (‖u‖⁻¹ • u).ofLp := rfl
              rw [hofLp, homogMonomialVecLp_smul, Matrix.SymmFrobenius.outerSelf_smul,
                ← pow_mul, mul_comm d 2, pow_mul, hsign_sq, one_pow, one_smul]
        have hf_aniso : ∀ u : EuclideanSpace ℝ (Fin n), u ∈ S1 → f u ≠ 0 := by
          intro u hu hf0
          rw [Metric.mem_sphere, dist_zero_right] at hu
          have hex : ∃ i : Fin n, u.ofLp i ≠ 0 := by
            by_contra! hall
            have hu0 : u = 0 := by ext i; exact hall i
            simp [hu0] at hu
          obtain ⟨i₀, hi₀⟩ := hex
          let α₀ : HomogeneousIndex n d := ⟨Pi.single i₀ d, by simp⟩
          have hentry : (f u).toMatrix α₀ α₀ = 0 := by rw [hf0]; rfl
          dsimp only [f] at hentry
          rw [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, homogMonomialVecLp_apply] at hentry
          change multiPower u.ofLp (Pi.single i₀ d) *
              multiPower u.ofLp (Pi.single i₀ d) = 0 at hentry
          rw [multiPower_single, mul_self_eq_zero] at hentry
          exact pow_ne_zero d hi₀ hentry
        have hΨ_aniso : ∀ u : EuclideanSpace ℝ (Fin n), Ψ u = 0 → u = 0 := by
          intro u h0
          by_contra hu
          have h0' : (‖u‖ ^ 2) • f (‖u‖⁻¹ • u) = 0 := by simpa [Ψ, hu] using h0
          have hf0 : f (‖u‖⁻¹ • u) = 0 :=
            (smul_eq_zero.mp h0').resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
          have hunit : ‖u‖⁻¹ • u ∈ S1 := by
            simp [S1, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
          exact hf_aniso _ hunit hf0
        have hΨ_cont : Continuous Ψ := by
          rw [continuous_iff_continuousAt]
          intro u
          by_cases hu : u = 0
          · subst hu
            rw [Metric.continuousAt_iff]
            intro ε hε
            have hS1_comp : IsCompact S1 := isCompact_sphere 0 1
            let i₀ : Fin n := ⟨0, hn1⟩
            let u_ref : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
            have hS1_ne : S1.Nonempty := ⟨u_ref, by simp [S1, u_ref]⟩
            obtain ⟨w_max, _, hw_max⟩ := hS1_comp.exists_isMaxOn hS1_ne hf_cont.norm.continuousOn
            let C : ℝ := ‖f w_max‖ + 1
            have hC_pos : 0 < C := by positivity
            refine ⟨Real.sqrt (ε / C), Real.sqrt_pos.mpr (div_pos hε hC_pos), fun v hv ↦ ?_⟩
            rw [dist_zero_right] at hv
            have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
            rw [hΨ0, dist_zero_right]
            dsimp only [Ψ]
            split_ifs with hv0
            · simpa using hε
            · have hv_unit : ‖v‖⁻¹ • v ∈ S1 := by
                simp [S1, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
              have hfv_le : ‖f (‖v‖⁻¹ • v)‖ ≤ C := by
                have := hw_max hv_unit
                dsimp [C] at *; linarith
              rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ‖v‖)]
              have hv_sq : ‖v‖ ^ 2 < ε / C := (Real.lt_sqrt (norm_nonneg v)).mp hv
              calc ‖v‖ ^ 2 * ‖f (‖v‖⁻¹ • v)‖
                  ≤ ‖v‖ ^ 2 * C := mul_le_mul_of_nonneg_left hfv_le (sq_nonneg _)
                _ < (ε / C) * C := mul_lt_mul_of_pos_right hv_sq hC_pos
                _ = ε := div_mul_cancel₀ ε hC_pos.ne'
          · have hopen : IsOpen {v : EuclideanSpace ℝ (Fin n) | v ≠ 0} := isOpen_ne
            have hcont_ne : ContinuousOn (fun v : EuclideanSpace ℝ (Fin n) ↦
                (‖v‖ ^ 2) • f (‖v‖⁻¹ • v)) {v | v ≠ 0} := by
              refine ContinuousOn.smul (continuous_norm.pow 2).continuousOn ?_
              refine hf_cont.comp_continuousOn ?_
              exact ContinuousOn.smul
                (ContinuousOn.inv₀ continuous_norm.continuousOn fun v hv ↦
                  norm_ne_zero_iff.mpr hv)
                continuousOn_id
            refine (hcont_ne.continuousAt (hopen.mem_nhds hu)).congr ?_
            filter_upwards [hopen.mem_nhds hu] with v hv
            exact (ite_eq_right_iff.mpr fun h0 ↦ False.elim (hv h0)).symm
        have hrange_eq : PointedCone.hull ℝ (Set.range Ψ) = atomicMomentMatrixCone n d := by
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro _ ⟨u, rfl⟩
            by_cases hu : u = 0
            · simp [Ψ, hu]
            · simp only [Ψ, hu, ↓reduceIte, SetLike.mem_coe]
              exact (atomicMomentMatrixCone n d).smul_mem (sq_nonneg ‖u‖)
                (outerSelf_homogMonomialVecLp_mem_atomicMomentMatrixCone n d _)
          · rw [atomicMomentMatrixCone_def, Submodule.span_le]
            rintro _ ⟨z, rfl⟩
            dsimp only
            let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 z
            by_cases hu : u = 0
            · have hz0 : z = 0 := congrArg WithLp.ofLp hu
              subst hz0
              have hvec0 : homogMonomialVecLp d (0 : Fin n → ℝ) = 0 := by
                ext α
                obtain ⟨i, hi⟩ : ∃ i : Fin n, 1 ≤ α.1 i := by
                  by_contra! hall
                  have hsum0 : ∑ i : Fin n, α.1 i = 0 :=
                    Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
                  have := α.2; omega
                rw [homogMonomialVecLp_apply, WithLp.ofLp_zero, Pi.zero_apply, multiPower_def]
                exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow (by omega))
              rw [hvec0, Matrix.SymmFrobenius.outerSelf_zero]
              exact (PointedCone.hull ℝ (Set.range Ψ)).zero_mem
            · have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
              have hscale : Matrix.SymmFrobenius.outerSelf (homogMonomialVecLp d z) =
                  (‖u‖ ^ (2 * d - 2) : ℝ) • Ψ u := by
                simp only [Ψ, hu, ↓reduceIte, smul_smul]
                have hexp : ‖u‖ ^ (2 * d - 2) * ‖u‖ ^ 2 = (‖u‖ ^ d) ^ 2 := by
                  rw [← pow_add, Nat.sub_add_cancel (by omega), pow_mul']
                rw [hexp]
                dsimp only [f]
                have hofLp : (‖u‖⁻¹ • u).ofLp = ‖u‖⁻¹ • z := rfl
                rw [hofLp, homogMonomialVecLp_smul, Matrix.SymmFrobenius.outerSelf_smul,
                  smul_smul, ← mul_pow, ← mul_pow, mul_inv_cancel₀ hnu_pos.ne', one_pow,
                  one_pow, one_smul]
              rw [hscale, SetLike.mem_coe]
              exact (PointedCone.hull ℝ (Set.range Ψ)).smul_mem (pow_nonneg hnu_pos.le _)
                (PointedCone.subset_hull ⟨u, rfl⟩)
        have hsal : (PointedCone.hull ℝ (Set.range Ψ) : ConvexCone ℝ M).Salient := by
          rw [hrange_eq]
          intro X hX hX0 hneg
          have hpsd1 := (atomicMomentMatrixCone_le_pseudoMomentMatrixCone n d hX).2
          have hpsd2 := (atomicMomentMatrixCone_le_pseudoMomentMatrixCone n d hneg).2
          exact hX0 ((ProperCone.isSalient_psdCone (HomogeneousIndex n d)) hpsd1 hpsd2)
        have : IsModuleTopology ℝ (EuclideanSpace ℝ (Fin n)) := isModuleTopologyOfFiniteDimensional
        have : IsModuleTopology ℝ M := isModuleTopologyOfFiniteDimensional
        rw [← hrange_eq]
        exact PointedCone.isClosed_hull_range_of_salient hΨ_cont hΨ_hom hΨ_aniso hsal
      have hpre : (PointedCone.hull ℝ (Set.range (pointEvalHomog n (2 * d))) :
          Set (Module.Dual ℝ (HomogPoly n (2 * d)))) =
          (rieszHomogMatrix n d) ⁻¹' (atomicMomentMatrixCone n d : Set M) := by
        ext ℓ
        rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe]
        refine ⟨fun hℓ ↦ ?_, fun hM ↦ ?_⟩
        · rw [PointedCone.mem_hull_set] at hℓ
          rcases hℓ with ⟨c, hc_sub, hc_nn, rfl⟩
          rw [Finsupp.sum, map_sum]
          refine Submodule.sum_mem _ fun y hy ↦ ?_
          rcases hc_sub hy with ⟨z, rfl⟩
          rw [map_smul, rieszHomogMatrix_pointEvalHomog]
          exact (atomicMomentMatrixCone n d).smul_mem (hc_nn _)
            (outerSelf_homogMonomialVecLp_mem_atomicMomentMatrixCone n d z)
        · rw [atomicMomentMatrixCone_def, PointedCone.mem_hull_set] at hM
          rcases hM with ⟨c, hc_sub, hc_nn, hc_sum⟩
          choose z hz using fun y (hy : y ∈ c.support) ↦ hc_sub hy
          have hℓ_eq :
              ℓ = ∑ y ∈ c.support.attach, c y.1 • pointEvalHomog n (2 * d) (z y.1 y.2) := by
            apply rieszHomogMatrix_injective n d
            rw [← hc_sum, Finsupp.sum, map_sum, ← Finset.sum_attach (s := c.support)]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [map_smul, rieszHomogMatrix_pointEvalHomog]
            exact congrArg (c y.1 • ·) (hz y.1 y.2).symm
          rw [hℓ_eq]
          exact Submodule.sum_mem _ fun y _ ↦
            (PointedCone.hull ℝ (Set.range (pointEvalHomog n (2 * d)))).smul_mem (hc_nn y.1)
              (PointedCone.subset_hull ⟨z y.1 y.2, rfl⟩)
      have : IsModuleTopology ℝ M := isModuleTopologyOfFiniteDimensional
      rw [hpre]
      exact hM_closed.preimage (IsModuleTopology.continuous_of_linearMap (rieszHomogMatrix n d))

/-- Dual cone identity: $P_{n,2d}^* = \mathrm{cone}\{\ell_z \mid z \in \mathbb{R}^n\}$ via bipolar
duality. -/
theorem nonnegFormDualCone_eq_hull_pointEvalHomog (n d : ℕ) :
    nonnegFormDualCone n d =
      PointedCone.hull ℝ (Set.range (pointEvalHomog n (2 * d))) := by
  let V := HomogPoly n (2 * d)
  let _ : TopologicalSpace V := moduleTopology ℝ V
  have : IsModuleTopology ℝ V := ⟨rfl⟩
  let _ : TopologicalSpace (Module.Dual ℝ V) := moduleTopology ℝ (Module.Dual ℝ V)
  have : IsModuleTopology ℝ (Module.Dual ℝ V) := ⟨rfl⟩
  let K : PointedCone ℝ (Module.Dual ℝ V) :=
    PointedCone.hull ℝ (Set.range (pointEvalHomog n (2 * d)))
  have hdual_K : PointedCone.dual (Module.Dual.eval ℝ V).flip (K : Set (Module.Dual ℝ V)) =
      nonnegFormCone n d := by
    ext p
    rw [PointedCone.mem_dual, mem_nonnegFormCone_iff]
    refine ⟨fun hp x ↦ ?_, fun hp ℓ hℓ ↦ ?_⟩
    · have hmem : pointEvalHomog n (2 * d) x ∈ (K : Set (Module.Dual ℝ V)) :=
        PointedCone.subset_hull ⟨x, rfl⟩
      have hpx := hp hmem
      simp only [LinearMap.flip_apply, Module.Dual.eval_apply] at hpx
      rwa [pointEvalHomog_apply] at hpx
    · rw [SetLike.mem_coe, PointedCone.mem_hull_set] at hℓ
      rcases hℓ with ⟨c, hc_sub, hc_nn, rfl⟩
      simp only [LinearMap.flip_apply, Module.Dual.eval_apply, Finsupp.sum, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_nonneg fun y hy ↦ ?_
      rcases hc_sub hy with ⟨x, rfl⟩
      have hpx : 0 ≤ pointEvalHomog n (2 * d) x p := by
        rw [pointEvalHomog_apply]
        exact hp x
      exact mul_nonneg (hc_nn _) hpx
  have hbipolar := PointedCone.dual_dual_flip_eq_closure (V := V) K
  have hclosed := isClosed_hull_range_pointEvalHomog n d
  rw [hclosed.closure_eq, hdual_K] at hbipolar
  ext ℓ
  change ℓ ∈ (nonnegFormDualCone n d : Set (Module.Dual ℝ V)) ↔ ℓ ∈ (K : Set (Module.Dual ℝ V))
  rw [nonnegFormDualCone_def, hbipolar]

-- Source: \eqref{eq:pre:moment-cone-atm}
/-- Exact matrix realization identity:
$\{M(\ell) \mid \ell \in P_{n,2d}^*\} = \mathcal{M}_{n,2d}^{\mathsf{atm}}$. -/
theorem map_rieszHomogMatrix_nonnegFormDualCone (n d : ℕ) :
    (nonnegFormDualCone n d).map (rieszHomogMatrix n d) = atomicMomentMatrixCone n d := by
  rw [nonnegFormDualCone_eq_hull_pointEvalHomog]
  apply le_antisymm
  · rintro _ ⟨ℓ, hℓ, rfl⟩
    rw [SetLike.mem_coe, PointedCone.mem_hull_set] at hℓ
    rcases hℓ with ⟨c, hc_sub, hc_nn, rfl⟩
    change rieszHomogMatrix n d (c.sum fun m r ↦ r • m) ∈ atomicMomentMatrixCone n d
    rw [Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun y hy ↦ ?_
    rcases hc_sub hy with ⟨z, rfl⟩
    rw [map_smul, rieszHomogMatrix_pointEvalHomog]
    exact (atomicMomentMatrixCone n d).smul_mem (hc_nn _)
      (outerSelf_homogMonomialVecLp_mem_atomicMomentMatrixCone n d z)
  · rw [atomicMomentMatrixCone_def, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    exact ⟨pointEvalHomog n (2 * d) z, PointedCone.subset_hull ⟨z, rfl⟩,
      rieszHomogMatrix_pointEvalHomog n d z⟩


end Papers.arxiv_2605_06854
