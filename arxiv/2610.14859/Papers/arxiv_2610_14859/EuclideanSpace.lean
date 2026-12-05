module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
   "A Countable Three-Generated Orthomodular Lattice with No $\sigma$-Complete
   Embedding", arXiv:2610.14859, https://arxiv.org/abs/2610.14859. Original paper
   copyright (c) 2026 Joaquim Reizi Higuchi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2610_14859/README.md. -/

public import PaperLib.Order.Ortholattice.Hom
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Finite-Dimensional Euclidean Factors and Generator Projections

This module formalizes the finite-dimensional real Hilbert-space carriers, nilpotent shift
operators, three generators, and orthogonal-projection formulas for Section 5 of Joaquim Reizi
Higuchi, *A Countable Three-Generated Orthomodular Lattice with No $\sigma$-Complete Embedding*
(`arXiv:2610.14859`, `oml_negative_preprint.tex`).

For each positive integer $N : \mathbb{N}^+$, we set $H_N = \mathbb{R}^N$ (`CoordSpace N`) and
$E_N = H_N \oplus_2 H_N$ (`PairSpace N`), take the orthomodular lattice $M_N$ of closed real
subspaces of $E_N$ (`FactorOML N`, which identifies order-isomorphically with all real linear
subspaces of $E_N$ via `ClosedSubmodule.equivSubmodule` and has unclosed joins via
`ClosedSubmodule.toSubmodule_sup_of_finiteDimensional`), define the nilpotent right shift $T_N$
(`shiftMap N`) and its left-shift adjoint $T_N^*$ (`shiftAdj N`), and compute the explicit
orthogonal projections onto the three generator subspaces $p_N, q_N, r_N$ as well as the
Sasaki-projection identification $\pi_S(V) = P_S[V]$ via `PaperLib.Order.Ortholattice.Hom`.

## Main declarations

- `CoordSpace`, `basisVec`, `firstBasisVec`, `lastBasisVec`, `onesVec`: $H_N = \mathbb{R}^N$,
  its standard orthonormal basis $e_i$, endpoints $e_0, e_{N-1}$, and all-ones vector $u_N$.
- `PairSpace`, `pairVec`, `FactorOML`, `instNontrivialFactorOML`, `lineSubspace`: the Hilbert
  direct sum $E_N = H_N \oplus_2 H_N$, its subspace lattice $M_N$, and rank-one lines.
- `sasakiProj_le_iff_starProjection`, `sasakiProj_lineSubspace`: inclusion criterion and line
  action for Sasaki projections in `FactorOML N` via `ClosedSubmodule` lemmas from
  `PaperLib.Order.Ortholattice.Hom`.
- `shiftMap`, `shiftAdj`, `ker_shiftMap`, `ker_shiftAdj`: the nilpotent right shift $T_N$, its
  adjoint $T_N^*$, and their one-dimensional kernels.
- `genP`, `genQ`, `genR`, `qProjFst`, `starProjection_genP`, `starProjection_compl_genP`,
  `starProjection_genR`, `starProjection_genQ`, `starProjection_genQ_basisVec_of_lt`,
  `starProjection_genQ_lastBasisVec`: the three generator subspaces $p_N, q_N, r_N$ and explicit
  orthogonal-projection formulas.

## Source correspondence

Corresponds to Section 5 of
`oml_negative_preprint.tex`:

- : `CoordSpace`, `PairSpace`, `FactorOML` (with
  `ClosedSubmodule.ofSubmodule`, `ClosedSubmodule.equivSubmodule`, and
  `ClosedSubmodule.toSubmodule_sup_of_finiteDimensional`), `instNontrivialFactorOML`,
  `lineSubspace`, `shiftMap`, `shiftAdj`, `ker_shiftMap`, `ker_shiftAdj`.
- : `genP`, `genQ`, `genR`.
- : `sasakiProj_le_iff_starProjection`, `sasakiProj_lineSubspace`
  (via `ClosedSubmodule.toSubmodule_sasakiProj_of_finiteDimensional` and
  `ClosedSubmodule.sasakiProj_ofSubmodule_span_singleton`).
- : `qProjFst`, `starProjection_genQ`,
  `starProjection_genQ_basisVec_of_lt`, `starProjection_genQ_lastBasisVec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_14859

open scoped InnerProductSpace RealInnerProductSpace
open Ortholattice

section EuclideanCarriers

/-- The $N$-dimensional real Euclidean coordinate space $H_N = \mathbb{R}^N$ for
$N \in \mathbb{N}^+$. -/
abbrev CoordSpace (N : ℕ+) : Type := EuclideanSpace ℝ (Fin N)

/-- The $i$-th standard basis vector $e_i$ in `CoordSpace N`. -/
noncomputable def basisVec (N : ℕ+) (i : Fin N) : CoordSpace N := EuclideanSpace.single i 1

/-- Definitional equality unfolding `basisVec`. -/
lemma basisVec_def (N : ℕ+) (i : Fin N) : basisVec N i = EuclideanSpace.single i 1 := rfl

/-- Coordinate evaluation of `basisVec N i` at index `j`. -/
@[simp, grind =]
lemma basisVec_apply (N : ℕ+) (i j : Fin N) : basisVec N i j = if j = i then 1 else 0 := by
  simp [basisVec_def]

/-- Inner product on `CoordSpace N` expressed as the finite coordinate sum. -/
lemma coordSpace_inner_eq_sum (N : ℕ+) (x y : CoordSpace N) :
    ⟪x, y⟫_ℝ = ∑ i : Fin N, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

/-- Left inner product with `basisVec N i` extracts the `i`-th coordinate. -/
@[simp]
lemma inner_basisVec_left (N : ℕ+) (i : Fin N) (x : CoordSpace N) :
    ⟪basisVec N i, x⟫_ℝ = x i := by
  simp [basisVec_def, EuclideanSpace.inner_single_left]

/-- Right inner product with `basisVec N i` extracts the `i`-th coordinate. -/
@[simp]
lemma inner_basisVec_right (N : ℕ+) (i : Fin N) (x : CoordSpace N) :
    ⟪x, basisVec N i⟫_ℝ = x i := by
  simp [basisVec_def, EuclideanSpace.inner_single_right]

/-- The standard basis vectors `basisVec N` are orthonormal in `CoordSpace N`. -/
lemma orthonormal_basisVec (N : ℕ+) : Orthonormal ℝ (basisVec N) := by
  rw [show basisVec N = fun i : Fin N ↦ EuclideanSpace.single i (1 : ℝ) from rfl]
  exact EuclideanSpace.orthonormal_single

/-- Every standard basis vector `basisVec N i` is nonzero. -/
lemma basisVec_ne_zero (N : ℕ+) (i : Fin N) : basisVec N i ≠ 0 :=
  (orthonormal_basisVec N).ne_zero i

/-- Expansion of any vector in `CoordSpace N` in the standard basis `basisVec N`. -/
lemma coordSpace_eq_sum_basisVec (N : ℕ+) (x : CoordSpace N) :
    x = ∑ i : Fin N, x i • basisVec N i := by
  ext j
  simp [Finset.sum_apply, smul_eq_mul]

/-- The first standard basis vector $e_0$ in `CoordSpace N`. -/
noncomputable def firstBasisVec (N : ℕ+) : CoordSpace N := basisVec N ⟨0, N.pos⟩

/-- Definitional equality unfolding `firstBasisVec`. -/
lemma firstBasisVec_def (N : ℕ+) : firstBasisVec N = basisVec N ⟨0, N.pos⟩ := rfl

/-- Coordinate evaluation of `firstBasisVec N` at index `j`. -/
@[simp, grind =]
lemma firstBasisVec_apply (N : ℕ+) (j : Fin N) :
    firstBasisVec N j = if (j : ℕ) = 0 then 1 else 0 := by
  simp only [firstBasisVec_def, basisVec_apply, Fin.ext_iff]

/-- Left inner product with `firstBasisVec N` extracts coordinate `0`. -/
@[simp]
lemma inner_firstBasisVec_left (N : ℕ+) (x : CoordSpace N) :
    ⟪firstBasisVec N, x⟫_ℝ = x ⟨0, N.pos⟩ := by simp [firstBasisVec_def]

/-- Right inner product with `firstBasisVec N` extracts coordinate `0`. -/
@[simp]
lemma inner_firstBasisVec_right (N : ℕ+) (x : CoordSpace N) :
    ⟪x, firstBasisVec N⟫_ℝ = x ⟨0, N.pos⟩ := by simp [firstBasisVec_def]

/-- The first basis vector `firstBasisVec N` is nonzero. -/
lemma firstBasisVec_ne_zero (N : ℕ+) : firstBasisVec N ≠ 0 := basisVec_ne_zero N ⟨0, N.pos⟩

/-- The terminal standard basis vector $e_{N-1}$ in `CoordSpace N`. -/
noncomputable def lastBasisVec (N : ℕ+) : CoordSpace N :=
  basisVec N ⟨(N : ℕ) - 1, Nat.sub_lt N.pos Nat.one_pos⟩

/-- Definitional equality unfolding `lastBasisVec`. -/
lemma lastBasisVec_def (N : ℕ+) :
    lastBasisVec N = basisVec N ⟨(N : ℕ) - 1, Nat.sub_lt N.pos Nat.one_pos⟩ := rfl

/-- Coordinate evaluation of `lastBasisVec N` at index `j`. -/
@[simp, grind =]
lemma lastBasisVec_apply (N : ℕ+) (j : Fin N) :
    lastBasisVec N j = if (j : ℕ) = (N : ℕ) - 1 then 1 else 0 := by
  simp [lastBasisVec_def, Fin.ext_iff]

/-- Left inner product with `lastBasisVec N` extracts coordinate `N - 1`. -/
@[simp]
lemma inner_lastBasisVec_left (N : ℕ+) (x : CoordSpace N) :
    ⟪lastBasisVec N, x⟫_ℝ = x ⟨(N : ℕ) - 1, Nat.sub_lt N.pos Nat.one_pos⟩ := by
  simp [lastBasisVec_def]

/-- Right inner product with `lastBasisVec N` extracts coordinate `N - 1`. -/
@[simp]
lemma inner_lastBasisVec_right (N : ℕ+) (x : CoordSpace N) :
    ⟪x, lastBasisVec N⟫_ℝ = x ⟨(N : ℕ) - 1, Nat.sub_lt N.pos Nat.one_pos⟩ := by
  simp [lastBasisVec_def]

/-- The terminal basis vector `lastBasisVec N` is nonzero. -/
lemma lastBasisVec_ne_zero (N : ℕ+) : lastBasisVec N ≠ 0 :=
  basisVec_ne_zero N ⟨(N : ℕ) - 1, Nat.sub_lt N.pos Nat.one_pos⟩

/-- The all-ones vector $u_N = \sum_{i < N} e_i$ in `CoordSpace N`. -/
noncomputable def onesVec (N : ℕ+) : CoordSpace N := ∑ i : Fin N, basisVec N i

/-- Definitional equality unfolding `onesVec`. -/
lemma onesVec_def (N : ℕ+) : onesVec N = ∑ i : Fin N, basisVec N i := rfl

/-- Every coordinate of `onesVec N` equals `1`. -/
@[simp, grind =]
lemma onesVec_apply (N : ℕ+) (i : Fin N) : onesVec N i = 1 := by
  simp [onesVec_def, Finset.sum_apply]

/-- Squared Euclidean norm of `onesVec N` equals `N`. -/
lemma inner_onesVec_self (N : ℕ+) : ⟪onesVec N, onesVec N⟫_ℝ = (N : ℝ) := by
  rw [coordSpace_inner_eq_sum]; simp

/-- Inner product of `lastBasisVec N` with `onesVec N` equals `1`. -/
lemma inner_lastBasisVec_onesVec (N : ℕ+) : ⟪lastBasisVec N, onesVec N⟫_ℝ = 1 := by simp

/-- Inner product of `firstBasisVec N` with `onesVec N` equals `1`. -/
lemma inner_firstBasisVec_onesVec (N : ℕ+) : ⟪firstBasisVec N, onesVec N⟫_ℝ = 1 := by simp

/-- The all-ones vector `onesVec N` is nonzero. -/
lemma onesVec_ne_zero (N : ℕ+) : onesVec N ≠ 0 := by
  intro h
  have h1 : onesVec N ⟨0, N.pos⟩ = 1 := onesVec_apply N ⟨0, N.pos⟩
  rw [h] at h1
  norm_num at h1

/-- The $L^2$ direct sum $E_N = H_N \oplus_2 H_N$ for $N \in \mathbb{N}^+$. -/
abbrev PairSpace (N : ℕ+) : Type := WithLp 2 (CoordSpace N × CoordSpace N)

/-- Ordered-pair vector constructor `(x, y)` in `PairSpace N`. -/
noncomputable def pairVec (N : ℕ+) (x y : CoordSpace N) : PairSpace N := WithLp.toLp 2 (x, y)

/-- Definitional equality unfolding `pairVec`. -/
lemma pairVec_def (N : ℕ+) (x y : CoordSpace N) :
    pairVec N x y = WithLp.toLp 2 (x, y) := rfl

/-- First component of `pairVec N x y`. -/
@[simp] lemma pairVec_fst (N : ℕ+) (x y : CoordSpace N) : (pairVec N x y).fst = x := rfl

/-- Second component of `pairVec N x y`. -/
@[simp] lemma pairVec_snd (N : ℕ+) (x y : CoordSpace N) : (pairVec N x y).snd = y := rfl

/-- Zero vector in `PairSpace N` written as `pairVec N 0 0`. -/
@[simp] lemma pairVec_zero (N : ℕ+) : pairVec N 0 0 = 0 := rfl

/-- Addition of two `pairVec` vectors. -/
@[simp] lemma pairVec_add (N : ℕ+) (x₁ y₁ x₂ y₂ : CoordSpace N) :
    pairVec N x₁ y₁ + pairVec N x₂ y₂ = pairVec N (x₁ + x₂) (y₁ + y₂) := rfl

/-- Subtraction of two `pairVec` vectors. -/
@[simp] lemma pairVec_sub (N : ℕ+) (x₁ y₁ x₂ y₂ : CoordSpace N) :
    pairVec N x₁ y₁ - pairVec N x₂ y₂ = pairVec N (x₁ - x₂) (y₁ - y₂) := rfl

/-- Negation of a `pairVec` vector. -/
@[simp] lemma pairVec_neg (N : ℕ+) (x y : CoordSpace N) :
    -pairVec N x y = pairVec N (-x) (-y) := rfl

/-- Scalar multiplication of a `pairVec` vector. -/
@[simp] lemma pairVec_smul (N : ℕ+) (c : ℝ) (x y : CoordSpace N) :
    c • pairVec N x y = pairVec N (c • x) (c • y) := rfl

/-- Inner product of two `pairVec` vectors. -/
@[simp] lemma pairVec_inner (N : ℕ+) (x₁ y₁ x₂ y₂ : CoordSpace N) :
    ⟪pairVec N x₁ y₁, pairVec N x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := rfl

/-- Equality criterion for `pairVec`. -/
@[simp]
lemma pairVec_inj (N : ℕ+) {x₁ y₁ x₂ y₂ : CoordSpace N} :
    pairVec N x₁ y₁ = pairVec N x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  simp [pairVec_def, WithLp.ext_iff, Prod.ext_iff]

/-- Vanishing criterion for `pairVec`. -/
@[simp]
lemma pairVec_eq_zero (N : ℕ+) {x y : CoordSpace N} :
    pairVec N x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← pairVec_zero N, pairVec_inj]

/-- Decomposition of an arbitrary element of `PairSpace N` into `pairVec`. -/
lemma pairVec_fst_snd (N : ℕ+) (v : PairSpace N) : pairVec N v.fst v.snd = v := by
  cases v
  rfl

/-- Inner product in `PairSpace N` expressed via `fst` and `snd`. -/
lemma pairSpace_inner_eq (N : ℕ+) (u v : PairSpace N) :
    ⟪u, v⟫_ℝ = ⟪u.fst, v.fst⟫_ℝ + ⟪u.snd, v.snd⟫_ℝ := rfl

/-- The orthomodular lattice $M_N$ of closed real subspaces of $E_N = H_N \oplus_2 H_N$. -/
abbrev FactorOML (N : ℕ+) : Type := ClosedSubmodule ℝ (PairSpace N)

/-- Every finite-dimensional factor lattice `FactorOML N` is nontrivial (`⊥ ≠ ⊤`). -/
scoped instance instNontrivialFactorOML (N : ℕ+) : Nontrivial (FactorOML N) where
  exists_pair_ne := by
    refine ⟨⊥, ⊤, ?_⟩
    intro h
    have hv : pairVec N (firstBasisVec N) 0 ∈ (⊤ : FactorOML N) := ClosedSubmodule.mem_top
    rw [← h, ClosedSubmodule.mem_bot, pairVec_eq_zero] at hv
    exact firstBasisVec_ne_zero N hv.1

/-- The closed linear span `ℝ ∙ v` in `FactorOML N`. -/
noncomputable def lineSubspace (N : ℕ+) (v : PairSpace N) : FactorOML N :=
  ClosedSubmodule.ofSubmodule (ℝ ∙ v)

/-- Definitional equality unfolding `lineSubspace`. -/
lemma lineSubspace_def (N : ℕ+) (v : PairSpace N) :
    lineSubspace N v = ClosedSubmodule.ofSubmodule (ℝ ∙ v) := rfl

/-- Underlying submodule of `lineSubspace N v`. -/
@[simp, grind =]
lemma toSubmodule_lineSubspace (N : ℕ+) (v : PairSpace N) :
    (lineSubspace N v).toSubmodule = ℝ ∙ v := rfl

/-- Membership in `lineSubspace N v`. -/
@[simp, grind =]
lemma mem_lineSubspace (N : ℕ+) (v w : PairSpace N) :
    w ∈ lineSubspace N v ↔ ∃ c : ℝ, c • v = w := by
  simp [lineSubspace_def, Submodule.mem_span_singleton]

/-- Every vector belongs to its own spanned line `lineSubspace N v`. -/
lemma mem_lineSubspace_self (N : ℕ+) (v : PairSpace N) : v ∈ lineSubspace N v :=
  (mem_lineSubspace N v v).mpr ⟨1, one_smul ℝ v⟩

/-- The line spanned by `0` is `⊥`. -/
@[simp]
lemma lineSubspace_zero (N : ℕ+) : lineSubspace N 0 = ⊥ := by
  apply ClosedSubmodule.toSubmodule_injective; simp

/-- `lineSubspace N v = ⊥` if and only if `v = 0`. -/
@[simp]
lemma lineSubspace_eq_bot_iff (N : ℕ+) {v : PairSpace N} : lineSubspace N v = ⊥ ↔ v = 0 := by
  rw [← ClosedSubmodule.toSubmodule_injective.eq_iff, toSubmodule_lineSubspace,
    ClosedSubmodule.toSubmodule_bot, Submodule.span_singleton_eq_bot]

/-- A nonzero vector spans a nontrivial line in `FactorOML N`. -/
lemma lineSubspace_ne_bot (N : ℕ+) {v : PairSpace N} (hv : v ≠ 0) :
    lineSubspace N v ≠ ⊥ := by simp [hv]

/-- Scaling a vector by a nonzero scalar preserves its spanned line. -/
lemma lineSubspace_smul (N : ℕ+) {c : ℝ} (hc : c ≠ 0) (v : PairSpace N) :
    lineSubspace N (c • v) = lineSubspace N v := by
  apply ClosedSubmodule.toSubmodule_injective
  simp [Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

/-- Two vectors with `w ≠ 0` span the same line iff `w` is a nonzero scalar multiple of `v`. -/
lemma lineSubspace_eq_iff_of_ne_zero (N : ℕ+) {v w : PairSpace N} (hw : w ≠ 0) :
    lineSubspace N v = lineSubspace N w ↔ ∃ c : ℝ, c ≠ 0 ∧ c • v = w := by
  constructor
  · intro h
    rcases (mem_lineSubspace N v w).mp (h ▸ mem_lineSubspace_self N w) with ⟨c, hc⟩
    refine ⟨c, ?_, hc⟩
    rintro rfl
    rw [zero_smul] at hc
    exact hw hc.symm
  · rintro ⟨c, hc, rfl⟩
    exact (lineSubspace_smul N hc v).symm

/-- Formula for orthogonal projection onto a line `lineSubspace N v`. -/
lemma starProjection_lineSubspace (N : ℕ+) (v w : PairSpace N) :
    (lineSubspace N v).toSubmodule.starProjection w = (⟪v, w⟫_ℝ / ‖v‖ ^ 2) • v := by
  simpa only [toSubmodule_lineSubspace, RCLike.ofReal_real_eq_id, id_eq] using
    Submodule.starProjection_singleton ℝ w

end EuclideanCarriers

section ShiftOperators

/-- The nilpotent right shift $T_N : H_N \to H_N$ sending $e_i \mapsto e_{i+1}$ for $i < N - 1$
and $e_{N-1} \mapsto 0$. -/
noncomputable def shiftMap (N : ℕ+) : CoordSpace N →L[ℝ] CoordSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin N ↦
        if (j : ℕ) = 0 then 0 else x ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      map_add' := fun x y ↦ by ext j; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext j; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp }

/-- Coordinate evaluation of `shiftMap N x` at index `j`. -/
@[simp, grind =]
lemma shiftMap_apply (N : ℕ+) (x : CoordSpace N) (j : Fin N) :
    (shiftMap N x) j =
      if (j : ℕ) = 0 then 0 else x ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ :=
  rfl

/-- Right shift sends `basisVec N i` to `basisVec N ⟨i + 1, hi⟩` when `(i : ℕ) + 1 < N`. -/
@[simp]
lemma shiftMap_basisVec_succ (N : ℕ+) (i : Fin N) (hi : (i : ℕ) + 1 < (N : ℕ)) :
    shiftMap N (basisVec N i) = basisVec N ⟨(i : ℕ) + 1, hi⟩ := by
  ext j
  simp only [shiftMap_apply, basisVec_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- Right shift annihilates the terminal basis vector `lastBasisVec N`. -/
@[simp]
lemma shiftMap_lastBasisVec (N : ℕ+) : shiftMap N (lastBasisVec N) = 0 := by
  ext j
  simp only [shiftMap_apply, lastBasisVec_apply, PiLp.zero_apply]
  split_ifs with hj0 hj1 <;> first | rfl | exact absurd hj1 (by have := j.isLt; omega)

/-- The kernel of `shiftMap N` is the one-dimensional subspace spanned by `lastBasisVec N`. -/
lemma ker_shiftMap (N : ℕ+) : LinearMap.ker (shiftMap N).toLinearMap = ℝ ∙ lastBasisVec N := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    have hcoord : ∀ i : Fin N, (i : ℕ) + 1 < (N : ℕ) → x i = 0 := fun i hi ↦ by
      simpa [shiftMap_apply] using congr_fun (congr_arg WithLp.ofLp hx) ⟨(i : ℕ) + 1, hi⟩
    have hsum : x = x ⟨(N : ℕ) - 1, Nat.sub_lt N.pos Nat.one_pos⟩ • lastBasisVec N := by
      conv_lhs => rw [coordSpace_eq_sum_basisVec N x]
      refine Finset.sum_eq_single (a := (⟨(N : ℕ) - 1, Nat.sub_lt N.pos Nat.one_pos⟩ : Fin N))
        (fun i _ hi ↦ ?_) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
      have hlt : (i : ℕ) + 1 < (N : ℕ) := by
        have := i.isLt; have := Fin.val_ne_of_ne hi; dsimp at this; omega
      simp [hcoord i hlt]
    rw [hsum]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact shiftMap_lastBasisVec N

/-- The left-shift adjoint $T_N^* : H_N \to H_N$ sending $e_0 \mapsto 0$ and $e_j \mapsto e_{j-1}$
for $j \ge 1$. -/
noncomputable def shiftAdj (N : ℕ+) : CoordSpace N →L[ℝ] CoordSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 fun i : Fin N ↦
        if h : (i : ℕ) + 1 < (N : ℕ) then y ⟨(i : ℕ) + 1, h⟩ else 0
      map_add' := fun x y ↦ by ext i; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp }

/-- Coordinate evaluation of `shiftAdj N y` at index `i`. -/
@[simp, grind =]
lemma shiftAdj_apply (N : ℕ+) (y : CoordSpace N) (i : Fin N) :
    (shiftAdj N y) i = if h : (i : ℕ) + 1 < (N : ℕ) then y ⟨(i : ℕ) + 1, h⟩ else 0 := rfl

private lemma inner_shiftMap_basisVec (N : ℕ+) (i j : Fin N) :
    ⟪shiftMap N (basisVec N i), basisVec N j⟫_ℝ =
      ⟪basisVec N i, shiftAdj N (basisVec N j)⟫_ℝ := by
  rw [inner_basisVec_right, inner_basisVec_left, shiftMap_apply, shiftAdj_apply]
  split_ifs with hj hi <;> simp only [basisVec_apply, Fin.ext_iff]
  all_goals split_ifs <;> first | rfl | omega

/-- `shiftAdj N` is the Hilbert-space adjoint of `shiftMap N`. -/
lemma inner_shiftMap_left (N : ℕ+) (x y : CoordSpace N) :
    ⟪shiftMap N x, y⟫_ℝ = ⟪x, shiftAdj N y⟫_ℝ := by
  rw [coordSpace_eq_sum_basisVec N x, coordSpace_eq_sum_basisVec N y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    inner_shiftMap_basisVec]

/-- Left shift sends `basisVec N j` to `basisVec N ⟨j - 1, _⟩` when `0 < (j : ℕ)`. -/
@[simp]
lemma shiftAdj_basisVec_succ (N : ℕ+) (j : Fin N) (hj : 0 < (j : ℕ)) :
    shiftAdj N (basisVec N j) =
      basisVec N ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
  ext i
  simp only [shiftAdj_apply, basisVec_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- Left shift annihilates the first basis vector `firstBasisVec N`. -/
@[simp]
lemma shiftAdj_firstBasisVec (N : ℕ+) : shiftAdj N (firstBasisVec N) = 0 := by
  ext i
  rw [shiftAdj_apply, PiLp.zero_apply]
  by_cases hi : (i : ℕ) + 1 < (N : ℕ)
  · have hne : ((⟨(i : ℕ) + 1, hi⟩ : Fin N) : ℕ) ≠ 0 := by simp
    simp only [hi, ↓reduceDIte, firstBasisVec_apply, hne, ↓reduceIte]
  · simp only [hi, ↓reduceDIte]

/-- The kernel of `shiftAdj N` is the one-dimensional subspace spanned by `firstBasisVec N`. -/
lemma ker_shiftAdj (N : ℕ+) : LinearMap.ker (shiftAdj N).toLinearMap = ℝ ∙ firstBasisVec N := by
  apply le_antisymm
  · intro y hy
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
    have hcoord : ∀ j : Fin N, 0 < (j : ℕ) → y j = 0 := fun j hj ↦ by
      have hj_lt : ((j : ℕ) - 1) + 1 < (N : ℕ) := by have := j.isLt; omega
      have h0 := congr_fun (congr_arg WithLp.ofLp hy)
        ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      rw [shiftAdj_apply, PiLp.zero_apply] at h0
      simp only [hj_lt, ↓reduceDIte] at h0
      rwa [show (⟨((j : ℕ) - 1) + 1, hj_lt⟩ : Fin N) = j from Fin.ext (by dsimp; omega)] at h0
    have hsum : y = y ⟨0, N.pos⟩ • firstBasisVec N := by
      conv_lhs => rw [coordSpace_eq_sum_basisVec N y]
      refine Finset.sum_eq_single (a := (⟨0, N.pos⟩ : Fin N)) (fun j _ hj ↦ ?_)
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
      have hpos : 0 < (j : ℕ) := by have := Fin.val_ne_of_ne hj; dsimp at this; omega
      simp [hcoord j hpos]
    rw [hsum]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact shiftAdj_firstBasisVec N

end ShiftOperators

section GeneratorsAndProjections

/-- First generator $p_N = H_N \oplus 0 \in M_N$. -/
noncomputable def genP (N : ℕ+) : FactorOML N :=
  ClosedSubmodule.ofSubmodule
    { carrier := { v | v.snd = 0 }
      zero_mem' := rfl
      add_mem' := fun {a b} (ha : a.snd = 0) (hb : b.snd = 0) ↦ by simp [ha, hb]
      smul_mem' := fun c {x} (hx : x.snd = 0) ↦ by simp [hx] }

/-- Second generator $q_N = \mathrm{graph}(T_N) \in M_N$. -/
noncomputable def genQ (N : ℕ+) : FactorOML N :=
  ClosedSubmodule.ofSubmodule
    { carrier := { v | v.snd = shiftMap N v.fst }
      zero_mem' := by simp
      add_mem' := fun {a b} (ha : a.snd = shiftMap N a.fst) (hb : b.snd = shiftMap N b.fst) ↦ by
        simp [ha, hb]
      smul_mem' := fun c {x} (hx : x.snd = shiftMap N x.fst) ↦ by simp [hx] }

/-- Third generator $r_N = \mathrm{graph}(\mathrm{id}_{H_N}) \in M_N$. -/
noncomputable def genR (N : ℕ+) : FactorOML N :=
  ClosedSubmodule.ofSubmodule
    { carrier := { v | v.snd = v.fst }
      zero_mem' := rfl
      add_mem' := fun {a b} (ha : a.snd = a.fst) (hb : b.snd = b.fst) ↦ by simp [ha, hb]
      smul_mem' := fun c {x} (hx : x.snd = x.fst) ↦ by simp [hx] }

/-- Membership characterization for `genP N`. -/
@[simp, grind =]
lemma mem_genP (N : ℕ+) (v : PairSpace N) : v ∈ genP N ↔ v.snd = 0 := Iff.rfl

/-- Membership characterization for `genQ N`. -/
@[simp, grind =]
lemma mem_genQ (N : ℕ+) (v : PairSpace N) : v ∈ genQ N ↔ v.snd = shiftMap N v.fst := Iff.rfl

/-- Membership characterization for `genR N`. -/
@[simp, grind =]
lemma mem_genR (N : ℕ+) (v : PairSpace N) : v ∈ genR N ↔ v.snd = v.fst := Iff.rfl

/-- Membership characterization for `(genP N)ᶜ`. -/
lemma mem_compl_genP_iff (N : ℕ+) (v : PairSpace N) : v ∈ (genP N)ᶜ ↔ v.fst = 0 := by
  rw [ClosedSubmodule.compl_eq_orthogonal, ClosedSubmodule.mem_orthogonal]
  constructor
  · intro hv
    have h0 := hv (pairVec N v.fst 0) (by simp)
    simpa [pairSpace_inner_eq] using h0
  · intro hfst u hu
    rw [mem_genP] at hu
    rw [pairSpace_inner_eq, hu, hfst, inner_zero_left, inner_zero_right, add_zero]

/-- Membership characterization for `(genQ N)ᶜ`. -/
lemma mem_compl_genQ_iff (N : ℕ+) (v : PairSpace N) :
    v ∈ (genQ N)ᶜ ↔ v.fst = -shiftAdj N v.snd := by
  rw [ClosedSubmodule.compl_eq_orthogonal, ClosedSubmodule.mem_orthogonal]
  constructor
  · intro hv
    rw [← sub_eq_zero, sub_neg_eq_add]
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    have h0 := hv (pairVec N (v.fst + shiftAdj N v.snd) (shiftMap N (v.fst + shiftAdj N v.snd)))
      (by simp)
    rw [pairSpace_inner_eq, pairVec_fst, pairVec_snd, inner_shiftMap_left,
      ← inner_add_right] at h0
    exact h0
  · intro hfst u hu
    rw [mem_genQ] at hu
    rw [pairSpace_inner_eq, hu, inner_shiftMap_left, hfst, inner_neg_right, neg_add_cancel]

/-- Membership characterization for `(genR N)ᶜ`. -/
lemma mem_compl_genR_iff (N : ℕ+) (v : PairSpace N) : v ∈ (genR N)ᶜ ↔ v.fst = -v.snd := by
  rw [ClosedSubmodule.compl_eq_orthogonal, ClosedSubmodule.mem_orthogonal]
  constructor
  · intro hv
    rw [← sub_eq_zero, sub_neg_eq_add]
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    have h0 := hv (pairVec N (v.fst + v.snd) (v.fst + v.snd)) (by simp)
    rw [pairSpace_inner_eq, pairVec_fst, pairVec_snd, ← inner_add_right] at h0
    exact h0
  · intro hfst u hu
    rw [mem_genR] at hu
    rw [pairSpace_inner_eq, hu, hfst, inner_neg_right, neg_add_cancel]

/-- Characterization of inclusion of a Sasaki projection in `FactorOML N`. -/
lemma sasakiProj_le_iff_starProjection (N : ℕ+) (S V W : FactorOML N) :
    Ortholattice.sasakiProj S V ≤ W ↔ ∀ v ∈ V, S.toSubmodule.starProjection v ∈ W := by
  rw [← ClosedSubmodule.toSubmodule_le_toSubmodule,
    ClosedSubmodule.toSubmodule_sasakiProj_of_finiteDimensional, Submodule.map_le_iff_le_comap]
  exact ⟨fun h v hv ↦ h hv, fun h v hv ↦ h v hv⟩

/-- The Sasaki projection of a rank-one line `lineSubspace N v` onto `S` is the line spanned by
the orthogonal projection of `v` onto `S`. -/
theorem sasakiProj_lineSubspace (N : ℕ+) (S : FactorOML N) (v : PairSpace N) :
    Ortholattice.sasakiProj S (lineSubspace N v) =
      lineSubspace N (S.toSubmodule.starProjection v) := by
  simpa only [lineSubspace_def] using
    ClosedSubmodule.sasakiProj_ofSubmodule_span_singleton S v

/-- Explicit orthogonal projection onto `genP N`. -/
@[simp]
theorem starProjection_genP (N : ℕ+) (x y : CoordSpace N) :
    (genP N).toSubmodule.starProjection (pairVec N x y) = pairVec N x 0 := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (by simp)
  rw [← ClosedSubmodule.toSubmodule_compl, ClosedSubmodule.mem_toSubmodule_iff,
    mem_compl_genP_iff]; simp

/-- Explicit orthogonal projection onto `(genP N)ᶜ`. -/
theorem starProjection_compl_genP (N : ℕ+) (x y : CoordSpace N) :
    (genP N)ᶜ.toSubmodule.starProjection (pairVec N x y) = pairVec N 0 y := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [ClosedSubmodule.mem_toSubmodule_iff, mem_compl_genP_iff]; simp
  · rw [ClosedSubmodule.toSubmodule_compl, Submodule.orthogonal_orthogonal,
      ClosedSubmodule.mem_toSubmodule_iff, mem_genP]; simp

/-- Explicit orthogonal projection onto `genR N`. -/
@[simp]
theorem starProjection_genR (N : ℕ+) (x y : CoordSpace N) :
    (genR N).toSubmodule.starProjection (pairVec N x y) =
      pairVec N ((2 : ℝ)⁻¹ • (x + y)) ((2 : ℝ)⁻¹ • (x + y)) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (by simp)
  rw [← ClosedSubmodule.toSubmodule_compl, ClosedSubmodule.mem_toSubmodule_iff,
    mem_compl_genR_iff]
  simp only [pairVec_sub, pairVec_fst, pairVec_snd]
  ext i; simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- First component of the orthogonal projection of `(x, y)` onto `genQ N`. -/
noncomputable def qProjFst (N : ℕ+) (x y : CoordSpace N) : CoordSpace N :=
  WithLp.toLp 2 fun i : Fin N ↦
    if h : (i : ℕ) + 1 < (N : ℕ) then (x i + y ⟨(i : ℕ) + 1, h⟩) / 2 else x i

/-- Definitional equality unfolding `qProjFst`. -/
lemma qProjFst_def (N : ℕ+) (x y : CoordSpace N) :
    qProjFst N x y = WithLp.toLp 2 fun i : Fin N ↦
      if h : (i : ℕ) + 1 < (N : ℕ) then (x i + y ⟨(i : ℕ) + 1, h⟩) / 2 else x i := rfl

/-- Coordinate evaluation of `qProjFst N x y` at index `i`. -/
@[simp, grind =]
lemma qProjFst_apply (N : ℕ+) (x y : CoordSpace N) (i : Fin N) :
    qProjFst N x y i =
      if h : (i : ℕ) + 1 < (N : ℕ) then (x i + y ⟨(i : ℕ) + 1, h⟩) / 2 else x i := rfl

/-- Explicit orthogonal projection onto `genQ N`. -/
theorem starProjection_genQ (N : ℕ+) (x y : CoordSpace N) :
    (genQ N).toSubmodule.starProjection (pairVec N x y) =
      pairVec N (qProjFst N x y) (shiftMap N (qProjFst N x y)) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (by simp)
  rw [← ClosedSubmodule.toSubmodule_compl, ClosedSubmodule.mem_toSubmodule_iff,
    mem_compl_genQ_iff]
  simp only [pairVec_sub, pairVec_fst, pairVec_snd]
  ext i
  simp only [PiLp.sub_apply, PiLp.neg_apply, shiftAdj_apply, qProjFst_apply]
  by_cases hi : (i : ℕ) + 1 < (N : ℕ)
  · have hne0 : ((⟨(i : ℕ) + 1, hi⟩ : Fin N) : ℕ) ≠ 0 := by simp
    have hsub : (⟨((⟨(i : ℕ) + 1, hi⟩ : Fin N) : ℕ) - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi⟩ : Fin N) = i := Fin.ext (by simp)
    simp only [hi, ↓reduceDIte]
    rw [shiftMap_apply]; simp only [hne0, ↓reduceIte]
    rw [hsub, qProjFst_apply]; simp only [hi, ↓reduceDIte]; ring
  · simp only [hi, ↓reduceDIte, sub_self, neg_zero]

/-- Orthogonal projection onto `genQ N` applied to `(e_i, 0)` when `i + 1 < N`. -/
lemma starProjection_genQ_basisVec_of_lt (N : ℕ+) (i : Fin N) (hi : (i : ℕ) + 1 < (N : ℕ)) :
    (genQ N).toSubmodule.starProjection (pairVec N (basisVec N i) 0) =
      (2 : ℝ)⁻¹ • pairVec N (basisVec N i) (basisVec N ⟨(i : ℕ) + 1, hi⟩) := by
  rw [starProjection_genQ]
  have hq : qProjFst N (basisVec N i) 0 = (2 : ℝ)⁻¹ • basisVec N i := by
    ext j
    simp only [qProjFst_apply, PiLp.zero_apply, add_zero, PiLp.smul_apply, smul_eq_mul,
      basisVec_apply]
    by_cases hj : (j : ℕ) + 1 < (N : ℕ)
    · simp only [hj, ↓reduceDIte]; split_ifs <;> ring
    · by_cases hji : j = i
      · exact absurd (hji ▸ hi) hj
      · simp only [hj, ↓reduceDIte, hji, ↓reduceIte, mul_zero]
  rw [hq, map_smul, shiftMap_basisVec_succ N i hi, pairVec_smul]

/-- Orthogonal projection onto `genQ N` fixes `(e_{N-1}, 0)`. -/
lemma starProjection_genQ_lastBasisVec (N : ℕ+) :
    (genQ N).toSubmodule.starProjection (pairVec N (lastBasisVec N) 0) =
      pairVec N (lastBasisVec N) 0 := by
  rw [starProjection_genQ]
  have hq : qProjFst N (lastBasisVec N) 0 = lastBasisVec N := by
    ext j
    simp only [qProjFst_apply, PiLp.zero_apply, add_zero, lastBasisVec_apply]
    split_ifs with hj hjlast <;> first | exact absurd hj (by omega) | simp
  rw [hq, shiftMap_lastBasisVec]

end GeneratorsAndProjections

end Papers.arxiv_2610_14859
