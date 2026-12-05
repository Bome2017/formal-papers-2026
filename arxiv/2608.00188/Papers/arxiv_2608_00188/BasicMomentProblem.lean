module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ben Taher, K. Schmüdgen, E. H.
   Zerouali, "The Quaternionic Moment Problem", arXiv:2608.00188,
   https://arxiv.org/abs/2608.00188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00188.QuatPrelims
public import Papers.arxiv_2608_00188.QuatChoquet
public import Papers.arxiv_2608_00188.BasicPolySpace
public import Papers.arxiv_2608_00188.PolySpacesHermitian
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Moment Problem for Basic Quaternionic Polynomials

Formalizes Section 5 (`\label{mpbasic}`, lines 1436–1917) of *The Quaternionic Moment Problem*
(`arXiv:2608.00188`): quaternionic moment sequences on `\mathsf{N} = \{(m, n) : m \le n\}`, the
Riesz functional `L_S` on `\mathbb{H}^0[q^*, q]`, characterizations of right
`ℍ`-linearity and `∗`-invariance, `K`-moment sequences, the
basic quaternionic moment problem theorem, the spherical nonnegativity lemma, the
characterization of nonnegative polynomials on slice sets `K_h`, the repaired slice-set moment
theorem, and the five
concrete slice sets (`h = 1, 1 - x₀², 1 + x₀², x₀ - x₀², x₀ + x₀²`). Formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_00188.BasicSeqIdx`, `QuatSeq`, `extQuatSeq`, `rieszFun`: index set
  `\mathsf{N}`, extended moment sequence, and Riesz functional `L_S` (`\ref{eq47}`,
  `\ref{defintionriesz}`).
- `Papers.arxiv_2608_00188.isHLinear_rieszFun_iff`, `starInvariant_rieszFun_iff`,
  `isHLinear_and_starInvariant_rieszFun_iff`: characterizations of right `ℍ`-linearity and
  `∗`-invariance.
- `Papers.arxiv_2608_00188.IsBasicKMomentSeq`, `isBasicKMomentSeq_iff_isQuatKMomentFun`,
  `basicMomentProblem_tfae`, `basicMomentProblem_iff_nonneg`: `K`-moment sequences and
  Theorem `\label{qmp1}`.
- `Papers.arxiv_2608_00188.sphere_linear_nonneg_iff`: generalized spherical
  nonnegativity criterion.
- `Papers.arxiv_2608_00188.algebraicSliceSet`, `sliceDomainSet`, `quadLinearHermitian`,
  `nonneg_on_algebraicSliceSet_iff`: slice sets `K_h`, projection domain `M_h`, and Lemma
  `\label{positiveE}`.
- `Papers.arxiv_2608_00188.exists_isQuatKMomentFun_algebraicSliceSet_iff`: repaired Theorem
  `\label{mpK_h}`, together with the five special cases `h ∈ {1, 1 - X², 1 + X², X - X², X + X²}`.

## Formalization notes

- Theorem `\label{mpK_h}` (lines 1867–1881) omits the quotient compatibility condition that `L`
  vanishes on `(x_1^2 + x_2^2 + x_3^2 - h(x_0)) * P` for `P ∈ \mathbb{H}^0[q^*, q]_{\mathrm{her}}`,
  which is required since `L` acts on `\mathbb{H}^0[q^*, q]` rather than its restriction to `K_h`.
  The repaired equivalence includes this compatibility condition.
- Case 1 (`h(x_0) = 1`, lines 1895–1896) prints `p_0(x_0)^2 ≥ p_1(x_0)^2 + p_2(x_0)^2 + p_3(x_0)^2`
  without the condition `p_0(x_0) ≥ 0` from `\eqref{pestimate1}`; the exact characterization
  `0 ≤ p_0(x_0) ∧ p_1(x_0)^2 + p_2(x_0)^2 + p_3(x_0)^2 ≤ p_0(x_0)^2` is formalized here.
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Quaternion

namespace Papers.arxiv_2608_00188

/-! ### 1. Quaternionic sequences, the Riesz functional `L_S`, and symmetry criteria -/

section RieszFunctional

/-- The index set `\mathsf{N} := \{(m, n) : m, n ∈ ℕ₀, m ≤ n\}` (`\ref{eq47}`). -/
abbrev BasicSeqIdx : Type := { p : ℕ × ℕ // p.1 ≤ p.2 }

/-- A quaternionic sequence `S = \{s_{(m, n)}\}_{(m, n) ∈ \mathsf{N}}` (`L1446–1448`). -/
abbrev QuatSeq : Type := BasicSeqIdx → ℍ

/-- Extension of `S : QuatSeq` to all `(m, n) ∈ ℕ₀ × ℕ₀` via `s_{(m,n)} := s_{(n,m)}^*` for
`m > n` (`\ref{mn}`). -/
def extQuatSeq (S : QuatSeq) (m n : ℕ) : ℍ :=
  if h : m ≤ n then S ⟨(m, n), h⟩ else star (S ⟨(n, m), le_of_not_ge h⟩)

lemma extQuatSeq_def (S : QuatSeq) (m n : ℕ) :
    extQuatSeq S m n =
      if h : m ≤ n then S ⟨(m, n), h⟩ else star (S ⟨(n, m), le_of_not_ge h⟩) := by rfl

@[simp, grind =]
theorem extQuatSeq_of_le (S : QuatSeq) {m n : ℕ} (h : m ≤ n) :
    extQuatSeq S m n = S ⟨(m, n), h⟩ := by
  rw [extQuatSeq_def]
  split_ifs
  rfl

@[simp, grind =]
theorem extQuatSeq_of_lt (S : QuatSeq) {m n : ℕ} (h : n < m) :
    extQuatSeq S m n = star (S ⟨(n, m), h.le⟩) := by
  rw [extQuatSeq_def]
  split_ifs with h'
  · exact absurd h' (not_le_of_gt h)
  · rfl

theorem extQuatSeq_swap_of_ne (S : QuatSeq) {m n : ℕ} (hne : m ≠ n) :
    extQuatSeq S m n = star (extQuatSeq S n m) := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [extQuatSeq_of_le S hlt.le, extQuatSeq_of_lt S hlt, star_star]
  · exact (hne rfl).elim
  · rw [extQuatSeq_of_lt S hgt, extQuatSeq_of_le S hgt.le]

theorem extQuatSeq_swap (S : QuatSeq) (hreal : ∀ n : ℕ, IsRealQuat (S ⟨(n, n), le_rfl⟩))
    (m n : ℕ) : extQuatSeq S m n = star (extQuatSeq S n m) := by
  by_cases hne : m = n
  · subst hne
    rw [extQuatSeq_of_le S le_rfl]
    exact (isRealQuat_iff_star_eq.mp (hreal m)).symm
  · exact extQuatSeq_swap_of_ne S hne

private def rieszCoeffEval (S : QuatSeq) (c : CanonicalIdx →₀ ℍ) : ℍ :=
  ∑ idx ∈ c.support, c idx * S ⟨(idx.k, idx.n), idx.k_le_n⟩ * sigUnit idx.s

private lemma rieszCoeffEval_add (S : QuatSeq) (c₁ c₂ : CanonicalIdx →₀ ℍ) :
    rieszCoeffEval S (c₁ + c₂) = rieszCoeffEval S c₁ + rieszCoeffEval S c₂ := by
  simp only [rieszCoeffEval]
  change (c₁ + c₂).sum (fun idx a ↦ a * S ⟨(idx.k, idx.n), idx.k_le_n⟩ * sigUnit idx.s) =
    c₁.sum (fun idx a ↦ a * S ⟨(idx.k, idx.n), idx.k_le_n⟩ * sigUnit idx.s) +
      c₂.sum (fun idx a ↦ a * S ⟨(idx.k, idx.n), idx.k_le_n⟩ * sigUnit idx.s)
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])

private lemma rieszCoeffEval_smul (S : QuatSeq) (a : ℍ) (c : CanonicalIdx →₀ ℍ) :
    rieszCoeffEval S (a • c) = a * rieszCoeffEval S c := by
  classical
  simp only [rieszCoeffEval]
  rw [Finset.mul_sum]
  have hsub : (a • c).support ⊆ c.support := Finsupp.support_smul
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · intro idx _ hnot
    have h0 : a * c idx = 0 := Finsupp.notMem_support_iff.mp hnot
    rw [← mul_assoc, ← mul_assoc, h0, zero_mul, zero_mul]

private lemma rieszCoeffEval_single (S : QuatSeq) (idx : CanonicalIdx) (a : ℍ) :
    rieszCoeffEval S (Finsupp.single idx a) =
      a * S ⟨(idx.k, idx.n), idx.k_le_n⟩ * sigUnit idx.s := by
  classical
  simp only [rieszCoeffEval]
  change (Finsupp.single idx a).sum
    (fun i x ↦ x * S ⟨(i.k, i.n), i.k_le_n⟩ * sigUnit i.s) = _
  rw [Finsupp.sum_single_index (by simp)]

/-- The **Riesz functional** `L_S : \mathbb{H}^0[q^*, q] →ₗ[ℝ] ℍ` associated with a quaternionic
sequence `S : QuatSeq` (`\label{defn5.1}`, `\ref{defintionriesz}`). -/
def rieszFun (S : QuatSeq) : basicPolySpace →ₗ[ℝ] ℍ where
  toFun f :=
    rieszCoeffEval S (canonicalBasis.repr ⟨f.1, mem_basicPolySpaceHSubmodule_iff.mpr f.2⟩)
  map_add' f g := by
    have h : (⟨(f + g).1, mem_basicPolySpaceHSubmodule_iff.mpr (f + g).2⟩ :
        basicPolySpaceHSubmodule) =
        ⟨f.1, mem_basicPolySpaceHSubmodule_iff.mpr f.2⟩ +
          ⟨g.1, mem_basicPolySpaceHSubmodule_iff.mpr g.2⟩ := rfl
    rw [h, map_add, rieszCoeffEval_add]
  map_smul' r f := by
    have h : (⟨(r • f).1, mem_basicPolySpaceHSubmodule_iff.mpr (r • f).2⟩ :
        basicPolySpaceHSubmodule) =
        (r : ℍ) • ⟨f.1, mem_basicPolySpaceHSubmodule_iff.mpr f.2⟩ := by
      refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
      simp [Quaternion.coe_mul_eq_smul]
    rw [h, map_smul, rieszCoeffEval_smul, RingHom.id_apply, Quaternion.coe_mul_eq_smul]

lemma rieszFun_def (S : QuatSeq) (f : basicPolySpace) :
    rieszFun S f =
      let c := canonicalBasis.repr ⟨f.1, mem_basicPolySpaceHSubmodule_iff.mpr f.2⟩
      ∑ idx ∈ c.support, c idx * S ⟨(idx.k, idx.n), idx.k_le_n⟩ * sigUnit idx.s := by
  rfl

/-- Left `ℍ`-linearity of `rieszFun S` (`L1486`). -/
theorem rieszFun_const_mul (S : QuatSeq) (a : ℍ) (f : basicPolySpace) :
    rieszFun S ⟨ContinuousMap.const ℍ a * f.1,
      isTwoSidedHSubspace_basicPolySpace.const_mul_mem a f.2⟩ = a * rieszFun S f := by
  have h : (⟨ContinuousMap.const ℍ a * f.1,
      mem_basicPolySpaceHSubmodule_iff.mpr
        (isTwoSidedHSubspace_basicPolySpace.const_mul_mem a f.2)⟩ :
      basicPolySpaceHSubmodule) =
      a • ⟨f.1, mem_basicPolySpaceHSubmodule_iff.mpr f.2⟩ := by
    refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
    simp
  change rieszCoeffEval S (canonicalBasis.repr _) = a * rieszFun S f
  rw [h, map_smul, rieszCoeffEval_smul]
  rfl

/-- Action of `rieszFun S` on a canonical basis element `(q^*)^k q^n σ` (`\ref{defintionriesz}`). -/
@[simp]
theorem rieszFun_canonicalBasisFun (S : QuatSeq) (idx : CanonicalIdx) :
    rieszFun S ⟨canonicalBasisFun idx, canonicalBasisFun_mem_basicPolySpace idx⟩ =
      S ⟨(idx.k, idx.n), idx.k_le_n⟩ * sigUnit idx.s := by
  have h : (⟨canonicalBasisFun idx,
      mem_basicPolySpaceHSubmodule_iff.mpr (canonicalBasisFun_mem_basicPolySpace idx)⟩ :
      basicPolySpaceHSubmodule) = canonicalBasis idx := by
    apply Subtype.ext
    exact (canonicalBasis_apply idx).symm
  change rieszCoeffEval S (canonicalBasis.repr _) = _
  rw [h, Module.Basis.repr_self, rieszCoeffEval_single, one_mul]

private lemma basicMonomial_eq_conj_sum {m n : ℕ} (h : n < m) :
    basicMonomial m n = (-(1 / 2 : ℝ)) • ∑ s : Fin 4,
      ContinuousMap.const ℍ (sigUnit s) * canonicalBasisFun (CanonicalIdx.mkStrict h s) := by
  refine ContinuousMap.ext fun q ↦ ?_
  have hstar : basicMonomial m n q = star (basicMonomial n m q) := by
    simp [basicMonomial_apply, star_mul, star_pow]
  rw [hstar, conjugation_formula]
  simp [Fin.sum_univ_four, mul_assoc]

/-- Evaluation of `rieszFun S` on all basic monomials (`\ref{smnsnmstar}`):
`L_S((q^*)^m q^n) = s_{(m,n)}` for all `m, n : ℕ`. -/
@[simp]
theorem rieszFun_basicMonomial (S : QuatSeq) (m n : ℕ) :
    rieszFun S ⟨basicMonomial m n, basicMonomial_mem_basicPolySpace m n⟩ = extQuatSeq S m n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have heq : (⟨basicMonomial m n, basicMonomial_mem_basicPolySpace m n⟩ : basicPolySpace) =
        ⟨canonicalBasisFun (CanonicalIdx.mkStrict hlt 0),
          canonicalBasisFun_mem_basicPolySpace (CanonicalIdx.mkStrict hlt 0)⟩ := by
      refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
      simp
    rw [heq, rieszFun_canonicalBasisFun, extQuatSeq_of_le S hlt.le]
    simp
  · have heq : (⟨basicMonomial m m, basicMonomial_mem_basicPolySpace m m⟩ : basicPolySpace) =
        ⟨canonicalBasisFun (CanonicalIdx.mkDiag m),
          canonicalBasisFun_mem_basicPolySpace (CanonicalIdx.mkDiag m)⟩ := by
      refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
      simp
    rw [heq, rieszFun_canonicalBasisFun, extQuatSeq_of_le S le_rfl]
    simp
  · have heq : (⟨basicMonomial m n, basicMonomial_mem_basicPolySpace m n⟩ : basicPolySpace) =
        (-(1 / 2 : ℝ)) • ∑ s : Fin 4,
          (⟨ContinuousMap.const ℍ (sigUnit s) *
              canonicalBasisFun (CanonicalIdx.mkStrict hgt s),
            isTwoSidedHSubspace_basicPolySpace.const_mul_mem (sigUnit s)
              (canonicalBasisFun_mem_basicPolySpace (CanonicalIdx.mkStrict hgt s))⟩ :
            basicPolySpace) := by
      refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
      dsimp only
      rw [basicMonomial_eq_conj_sum hgt]
      simp
    rw [heq, map_smul, map_sum]
    have hterm (s : Fin 4) :
        rieszFun S ⟨ContinuousMap.const ℍ (sigUnit s) *
            canonicalBasisFun (CanonicalIdx.mkStrict hgt s),
          isTwoSidedHSubspace_basicPolySpace.const_mul_mem (sigUnit s)
            (canonicalBasisFun_mem_basicPolySpace (CanonicalIdx.mkStrict hgt s))⟩ =
          sigUnit s * (S ⟨(n, m), hgt.le⟩ * sigUnit s) := by
      rw [rieszFun_const_mul S (sigUnit s) ⟨canonicalBasisFun (CanonicalIdx.mkStrict hgt s),
        canonicalBasisFun_mem_basicPolySpace (CanonicalIdx.mkStrict hgt s)⟩,
        rieszFun_canonicalBasisFun]
      have hidx : (⟨((CanonicalIdx.mkStrict hgt s).k, (CanonicalIdx.mkStrict hgt s).n),
          (CanonicalIdx.mkStrict hgt s).k_le_n⟩ : BasicSeqIdx) = ⟨(n, m), hgt.le⟩ :=
        Subtype.ext (Prod.ext (CanonicalIdx.mkStrict_k hgt s) (CanonicalIdx.mkStrict_n hgt s))
      rw [hidx, CanonicalIdx.mkStrict_s]
    simp_rw [hterm]
    rw [extQuatSeq_of_lt S hgt, conjugation_formula]
    simp [Fin.sum_univ_four, mul_assoc]

/-- Symmetry identity `\ref{smnsnmstar}` for `m ≠ n`: `L_S((q^*)^m q^n) = L_S((q^*)^n q^m)^*`. -/
theorem rieszFun_basicMonomial_swap_of_ne (S : QuatSeq) {m n : ℕ} (hne : m ≠ n) :
    rieszFun S ⟨basicMonomial m n, basicMonomial_mem_basicPolySpace m n⟩ =
      star (rieszFun S ⟨basicMonomial n m, basicMonomial_mem_basicPolySpace n m⟩) := by
  rw [rieszFun_basicMonomial, rieszFun_basicMonomial, extQuatSeq_swap_of_ne S hne]

/-- Symmetry identity `\ref{smnsnmstar}` for all `m, n : ℕ` when `s_{(k,k)} ∈ ℝ`. -/
theorem rieszFun_basicMonomial_swap (S : QuatSeq)
    (hreal : ∀ k : ℕ, IsRealQuat (S ⟨(k, k), le_rfl⟩)) (m n : ℕ) :
    rieszFun S ⟨basicMonomial m n, basicMonomial_mem_basicPolySpace m n⟩ =
      star (rieszFun S ⟨basicMonomial n m, basicMonomial_mem_basicPolySpace n m⟩) := by
  rw [rieszFun_basicMonomial, rieszFun_basicMonomial, extQuatSeq_swap S hreal m n]

private lemma basicMonomial_diag_mul_const (n : ℕ) (b : ℍ) :
    basicMonomial n n * ContinuousMap.const ℍ b = ContinuousMap.const ℍ b * basicMonomial n n := by
  refine ContinuousMap.ext fun q ↦ ?_
  have hdiag : (star q) ^ n * q ^ n = algebraMap ℝ ℍ ((‖q‖ ^ 2) ^ n) := by
    rw [← (show Commute (star q) q from (star_mul_self_eq_self_mul_star q).1).mul_pow,
      (star_mul_self_eq_self_mul_star q).2, map_pow]
    rfl
  simp only [ContinuousMap.mul_apply, basicMonomial_apply, ContinuousMap.const_apply, hdiag]
  exact Algebra.commutes ((‖q‖ ^ 2) ^ n) b

private lemma rieszFun_const_mul_basicMonomial_lt_mul_const (S : QuatSeq) (a b : ℍ)
    {m n : ℕ} (h : m < n) :
    rieszFun S ⟨ContinuousMap.const ℍ a * basicMonomial m n * ContinuousMap.const ℍ b,
      isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem a b
        (basicMonomial_mem_basicPolySpace m n)⟩ = a * extQuatSeq S m n * b := by
  let coeff : Fin 4 → ℝ := ![b.re, b.imI, b.imJ, b.imK]
  have hb : b = ∑ s : Fin 4, coeff s • sigUnit s := by
    rw [Fin.sum_univ_four]
    simpa [coeff, sigUnit_zero, sigUnit_one, sigUnit_two, sigUnit_three, Algebra.smul_def] using
      quaternion_eq_sum_units b
  have hexp : (⟨ContinuousMap.const ℍ a * basicMonomial m n * ContinuousMap.const ℍ b,
      isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem a b
        (basicMonomial_mem_basicPolySpace m n)⟩ : basicPolySpace) =
      ∑ s : Fin 4,
        (⟨ContinuousMap.const ℍ (coeff s • a) *
            canonicalBasisFun (CanonicalIdx.mkStrict h s),
          isTwoSidedHSubspace_basicPolySpace.const_mul_mem (coeff s • a)
            (canonicalBasisFun_mem_basicPolySpace (CanonicalIdx.mkStrict h s))⟩ :
          basicPolySpace) := by
    refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
    dsimp only
    simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply, basicMonomial_apply,
      Submodule.coe_sum, ContinuousMap.coe_sum, Finset.sum_apply, canonicalBasisFun_apply,
      CanonicalIdx.mkStrict_k, CanonicalIdx.mkStrict_n, CanonicalIdx.mkStrict_s]
    conv_lhs => rw [hb]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
  rw [hexp, map_sum]
  have hterm (s : Fin 4) :
      rieszFun S ⟨ContinuousMap.const ℍ (coeff s • a) *
          canonicalBasisFun (CanonicalIdx.mkStrict h s),
        isTwoSidedHSubspace_basicPolySpace.const_mul_mem (coeff s • a)
          (canonicalBasisFun_mem_basicPolySpace (CanonicalIdx.mkStrict h s))⟩ =
        (coeff s • a) * (S ⟨(m, n), h.le⟩ * sigUnit s) := by
    rw [rieszFun_const_mul S (coeff s • a) ⟨canonicalBasisFun (CanonicalIdx.mkStrict h s),
      canonicalBasisFun_mem_basicPolySpace (CanonicalIdx.mkStrict h s)⟩,
      rieszFun_canonicalBasisFun]
    have hidx : (⟨((CanonicalIdx.mkStrict h s).k, (CanonicalIdx.mkStrict h s).n),
        (CanonicalIdx.mkStrict h s).k_le_n⟩ : BasicSeqIdx) = ⟨(m, n), h.le⟩ :=
      Subtype.ext (Prod.ext (CanonicalIdx.mkStrict_k h s) (CanonicalIdx.mkStrict_n h s))
    rw [hidx, CanonicalIdx.mkStrict_s]
  simp_rw [hterm]
  rw [extQuatSeq_of_le S h.le]
  conv_rhs => rw [hb]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]

private lemma rieszFun_const_mul_basicMonomial_mul_const_of_ne (S : QuatSeq) (a b : ℍ)
    {m n : ℕ} (hne : m ≠ n) :
    rieszFun S ⟨ContinuousMap.const ℍ a * basicMonomial m n * ContinuousMap.const ℍ b,
      isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem a b
        (basicMonomial_mem_basicPolySpace m n)⟩ = a * extQuatSeq S m n * b := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact rieszFun_const_mul_basicMonomial_lt_mul_const S a b hlt
  · exact (hne rfl).elim
  · have hexp : (⟨ContinuousMap.const ℍ a * basicMonomial m n * ContinuousMap.const ℍ b,
        isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem a b
          (basicMonomial_mem_basicPolySpace m n)⟩ : basicPolySpace) =
        (-(1 / 2 : ℝ)) • ∑ s : Fin 4,
          (⟨ContinuousMap.const ℍ (a * sigUnit s) * basicMonomial n m *
              ContinuousMap.const ℍ (sigUnit s * b),
            isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem (a * sigUnit s)
              (sigUnit s * b) (basicMonomial_mem_basicPolySpace n m)⟩ : basicPolySpace) := by
      refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
      dsimp only
      rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, ContinuousMap.const_apply,
        ContinuousMap.const_apply, basicMonomial_eq_conj_sum hgt]
      simp only [ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.mul_apply, ContinuousMap.const_apply, Submodule.coe_smul,
        Submodule.coe_sum, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [canonicalBasisFun_apply, CanonicalIdx.mkStrict_k, CanonicalIdx.mkStrict_n,
        CanonicalIdx.mkStrict_s, basicMonomial_apply, mul_assoc]
    rw [hexp, map_smul, map_sum]
    simp_rw [rieszFun_const_mul_basicMonomial_lt_mul_const S _ _ hgt]
    rw [extQuatSeq_of_lt S hgt, conjugation_formula]
    simp_rw [extQuatSeq_of_le S hgt.le]
    simp only [Fin.sum_univ_four, sigUnit_zero, sigUnit_one, sigUnit_two, sigUnit_three,
      one_mul, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_add, mul_assoc]

private lemma rieszFun_const_mul_basicMonomial_diag_mul_const (S : QuatSeq) (a b : ℍ) (n : ℕ) :
    rieszFun S ⟨ContinuousMap.const ℍ a * basicMonomial n n * ContinuousMap.const ℍ b,
      isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem a b
        (basicMonomial_mem_basicPolySpace n n)⟩ = a * b * S ⟨(n, n), le_rfl⟩ := by
  have heq : (⟨ContinuousMap.const ℍ a * basicMonomial n n * ContinuousMap.const ℍ b,
      isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem a b
        (basicMonomial_mem_basicPolySpace n n)⟩ : basicPolySpace) =
      ⟨ContinuousMap.const ℍ (a * b) * basicMonomial n n,
        isTwoSidedHSubspace_basicPolySpace.const_mul_mem (a * b)
          (basicMonomial_mem_basicPolySpace n n)⟩ := by
    refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
    dsimp only
    have h1 := DFunLike.congr_fun (basicMonomial_diag_mul_const n b) q
    simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply] at h1 ⊢
    rw [mul_assoc a _ b, h1, ← mul_assoc]
  rw [heq, rieszFun_const_mul S (a * b) ⟨basicMonomial n n, basicMonomial_mem_basicPolySpace n n⟩,
    rieszFun_basicMonomial, extQuatSeq_of_le S le_rfl]

theorem rieszFun_const_mul_basicMonomial_mul_const (S : QuatSeq)
    (hreal : ∀ k : ℕ, IsRealQuat (S ⟨(k, k), le_rfl⟩)) (a b : ℍ) (m n : ℕ) :
    rieszFun S ⟨ContinuousMap.const ℍ a * basicMonomial m n * ContinuousMap.const ℍ b,
      isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem a b
        (basicMonomial_mem_basicPolySpace m n)⟩ = a * extQuatSeq S m n * b := by
  by_cases hne : m = n
  · subst hne
    rw [rieszFun_const_mul_basicMonomial_diag_mul_const, extQuatSeq_of_le S le_rfl]
    have hcomm : b * S ⟨(m, m), le_rfl⟩ = S ⟨(m, m), le_rfl⟩ * b := by
      rw [isRealQuat_iff_eq_coe.mp (hreal m)]
      exact (Algebra.commutes (S ⟨(m, m), le_rfl⟩).re b).symm
    rw [mul_assoc, hcomm, ← mul_assoc]
  · exact rieszFun_const_mul_basicMonomial_mul_const_of_ne S a b hne

private lemma isRealQuat_of_forall_mul_comm {s : ℍ} (h : ∀ c : ℍ, c * s = s * c) :
    IsRealQuat s := by
  have hI := h qI
  have hJ := h qJ
  have hI_imJ : qI * s = ⟨-s.imI, s.re, -s.imK, s.imJ⟩ := by ext <;> simp [qI_def]
  have hI_imJ' : s * qI = ⟨-s.imI, s.re, s.imK, -s.imJ⟩ := by ext <;> simp [qI_def]
  have hJ_imI : qJ * s = ⟨-s.imJ, s.imK, s.re, -s.imI⟩ := by ext <;> simp [qJ_def]
  have hJ_imI' : s * qJ = ⟨-s.imJ, -s.imK, s.re, s.imI⟩ := by ext <;> simp [qJ_def]
  rw [hI_imJ, hI_imJ'] at hI
  rw [hJ_imI, hJ_imI'] at hJ
  have himJ : s.imJ = 0 := by linarith [congrArg QuaternionAlgebra.imK hI]
  have himK : s.imK = 0 := by linarith [congrArg QuaternionAlgebra.imJ hI]
  have himI : s.imI = 0 := by linarith [congrArg QuaternionAlgebra.imK hJ]
  rw [isRealQuat_iff]
  ext <;> simp [himI, himJ, himK]

/-- Lemma `\label{twosidedls}`: `rieszFun S` is two-sided `ℍ`-linear on `\mathbb{H}^0[q^*, q]`
iff `s_{(n, n)} ∈ ℝ` for all `n : ℕ`. -/
theorem isHLinear_rieszFun_iff (S : QuatSeq) :
    IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace (rieszFun S) ↔
      ∀ n : ℕ, IsRealQuat (S ⟨(n, n), le_rfl⟩) := by
  constructor
  · intro hL n
    refine isRealQuat_of_forall_mul_comm fun c ↦ ?_
    have hdiag := hL.map_mul_const ⟨basicMonomial n n, basicMonomial_mem_basicPolySpace n n⟩ c
    have heq : (⟨basicMonomial n n * ContinuousMap.const ℍ c,
        isTwoSidedHSubspace_basicPolySpace.mul_const_mem
          (basicMonomial_mem_basicPolySpace n n) c⟩ : basicPolySpace) =
        ⟨ContinuousMap.const ℍ c * basicMonomial n n,
          isTwoSidedHSubspace_basicPolySpace.const_mul_mem c
            (basicMonomial_mem_basicPolySpace n n)⟩ :=
      Subtype.ext (basicMonomial_diag_mul_const n c)
    rw [heq, rieszFun_const_mul S c ⟨basicMonomial n n, basicMonomial_mem_basicPolySpace n n⟩,
      rieszFun_basicMonomial, extQuatSeq_of_le S le_rfl] at hdiag
    exact hdiag
  · intro hreal
    rw [isHLinearOnSubspace_iff]
    intro a b f
    have hmem := f.2
    rw [mem_basicPolySpace_iff] at hmem
    rcases hmem with ⟨m, ca, cb, k, l, hfeq⟩
    have hf_sub : f = ∑ i : Fin m,
        (⟨ContinuousMap.const ℍ (ca i) * basicMonomial (k i) (l i) * ContinuousMap.const ℍ (cb i),
          isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem (ca i) (cb i)
            (basicMonomial_mem_basicPolySpace (k i) (l i))⟩ : basicPolySpace) := by
      refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
      rw [hfeq]
      simp [ContinuousMap.coe_sum]
    have haf_sub : (⟨ContinuousMap.const ℍ a * f.1 * ContinuousMap.const ℍ b,
        isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem a b f.2⟩ : basicPolySpace) =
        ∑ i : Fin m,
          (⟨ContinuousMap.const ℍ (a * ca i) * basicMonomial (k i) (l i) *
              ContinuousMap.const ℍ (cb i * b),
            isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem (a * ca i) (cb i * b)
              (basicMonomial_mem_basicPolySpace (k i) (l i))⟩ : basicPolySpace) := by
      refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
      dsimp only
      rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, ContinuousMap.const_apply,
        ContinuousMap.const_apply, hfeq]
      simp [ContinuousMap.coe_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [haf_sub, hf_sub, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [rieszFun_const_mul_basicMonomial_mul_const S hreal, mul_assoc]

/-- Lemma `\label{lsstarinvariant}`: `rieszFun S` is `∗`-invariant on `\mathbb{H}^0[q^*, q]` iff
`s_{(n, n)} ∈ ℝ` for all `n : ℕ`. -/
theorem starInvariant_rieszFun_iff (S : QuatSeq) :
    (∀ f : basicPolySpace,
      rieszFun S ⟨star f.1, isStarInvariant_basicPolySpace.star_mem f.2⟩ =
        star (rieszFun S f)) ↔
      ∀ n : ℕ, IsRealQuat (S ⟨(n, n), le_rfl⟩) := by
  constructor
  · intro hstar n
    have hdiag := hstar ⟨basicMonomial n n, basicMonomial_mem_basicPolySpace n n⟩
    have hsm : (⟨star (basicMonomial n n),
        isStarInvariant_basicPolySpace.star_mem (basicMonomial_mem_basicPolySpace n n)⟩ :
        basicPolySpace) =
        ⟨basicMonomial n n, basicMonomial_mem_basicPolySpace n n⟩ :=
      Subtype.ext (star_basicMonomial n n)
    rw [hsm, rieszFun_basicMonomial, extQuatSeq_of_le S le_rfl] at hdiag
    exact isRealQuat_iff_star_eq.mpr hdiag.symm
  · intro hreal f
    have hmem := f.2
    rw [mem_basicPolySpace_iff] at hmem
    rcases hmem with ⟨m, ca, cb, k, l, hfeq⟩
    have hf_sub : f = ∑ i : Fin m,
        (⟨ContinuousMap.const ℍ (ca i) * basicMonomial (k i) (l i) * ContinuousMap.const ℍ (cb i),
          isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem (ca i) (cb i)
            (basicMonomial_mem_basicPolySpace (k i) (l i))⟩ : basicPolySpace) := by
      refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
      rw [hfeq]
      simp [ContinuousMap.coe_sum]
    have hfstar_sub : (⟨star f.1, isStarInvariant_basicPolySpace.star_mem f.2⟩ : basicPolySpace) =
        ∑ i : Fin m,
          (⟨ContinuousMap.const ℍ (star (cb i)) * basicMonomial (l i) (k i) *
              ContinuousMap.const ℍ (star (ca i)),
            isTwoSidedHSubspace_basicPolySpace.const_mul_mul_const_mem (star (cb i)) (star (ca i))
              (basicMonomial_mem_basicPolySpace (l i) (k i))⟩ : basicPolySpace) := by
      refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
      dsimp only
      rw [ContinuousMap.star_apply, hfeq]
      simp [ContinuousMap.coe_sum, star_mul, star_pow, mul_assoc]
    rw [hfstar_sub, hf_sub, map_sum, map_sum, star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [rieszFun_const_mul_basicMonomial_mul_const S hreal]
      rw [extQuatSeq_swap S hreal (l i) (k i), star_mul, star_mul, mul_assoc]

/-- Proposition `\label{Riesztwosided}`: `rieszFun S` is a `∗`-invariant two-sided `ℍ`-linear
functional on `\mathbb{H}^0[q^*, q]` iff `s_{(n, n)} ∈ ℝ` for all `n : ℕ`. -/
theorem isHLinear_and_starInvariant_rieszFun_iff (S : QuatSeq) :
    (IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace (rieszFun S) ∧
      ∀ f : basicPolySpace,
        rieszFun S ⟨star f.1, isStarInvariant_basicPolySpace.star_mem f.2⟩ =
          star (rieszFun S f)) ↔
      ∀ n : ℕ, IsRealQuat (S ⟨(n, n), le_rfl⟩) :=
  ⟨fun h ↦ (isHLinear_rieszFun_iff S).mp h.1,
    fun h ↦ ⟨(isHLinear_rieszFun_iff S).mpr h, (starInvariant_rieszFun_iff S).mpr h⟩⟩

end RieszFunctional

/-! ### 2. `K`-moment sequences (`\label{momentsequence}`–`\label{qmp1}`) -/

section BasicMomentProblem

/-- A quaternionic sequence `S : QuatSeq` is a **`K`-moment sequence** represented by a regular
Borel measure `μ` on `ℍ` (`\label{momentsequence}`, `\ref{kmoments}`) if `μ.support ⊆ K` and
`S (m, n) = ∫ (q^*)^m q^n dμ(q)` for all `m ≤ n`. -/
def IsBasicKMomentSeq (K : Set ℍ) (S : QuatSeq) (μ : Measure ℍ) : Prop :=
  μ.Regular ∧ μ.support ⊆ K ∧
    ∀ (m n : ℕ) (h : m ≤ n),
      Integrable (fun q ↦ basicMonomial m n q) μ ∧
        S ⟨(m, n), h⟩ = ∫ q : ℍ, basicMonomial m n q ∂μ

lemma isBasicKMomentSeq_def (K : Set ℍ) (S : QuatSeq) (μ : Measure ℍ) :
    IsBasicKMomentSeq K S μ = (μ.Regular ∧ μ.support ⊆ K ∧
      ∀ (m n : ℕ) (h : m ≤ n),
        Integrable (fun q ↦ basicMonomial m n q) μ ∧
          S ⟨(m, n), h⟩ = ∫ q : ℍ, basicMonomial m n q ∂μ) := by rfl

@[simp, grind =]
theorem isBasicKMomentSeq_iff {K : Set ℍ} {S : QuatSeq} {μ : Measure ℍ} :
    IsBasicKMomentSeq K S μ ↔
      μ.Regular ∧ μ.support ⊆ K ∧
        ∀ (m n : ℕ) (h : m ≤ n),
          Integrable (fun q ↦ basicMonomial m n q) μ ∧
            S ⟨(m, n), h⟩ = ∫ q : ℍ, basicMonomial m n q ∂μ := by
  exact Iff.rfl

private lemma toQuatCMap_normSqCMap_pow (n : ℕ) :
    toQuatCMap (normSqCMap ^ n) = basicMonomial n n := by
  refine ContinuousMap.ext fun q ↦ ?_
  have h1 : toQuatCMap normSqCMap q = basicMonomial 1 1 q :=
    congrArg (fun f : C(ℍ, ℍ) ↦ f q) toQuatCMap_normSqCMap_eq
  have hcomm : Commute (star q) q := (star_mul_self_eq_self_mul_star q).1
  simp only [map_pow, ContinuousMap.pow_apply, toQuatCMap_apply, basicMonomial_apply,
    pow_one] at h1 ⊢
  rw [h1, hcomm.mul_pow]

private def reQuatCLM : ℍ →L[ℝ] ℝ where
  toFun q := q.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Quaternion.continuous_re

private def coeQuatCLM : ℝ →L[ℝ] ℍ where
  toLinearMap := Algebra.linearMap ℝ ℍ
  cont := Quaternion.continuous_coe

theorem IsBasicKMomentSeq.isRealQuat_diag {K : Set ℍ} {S : QuatSeq} {μ : Measure ℍ}
    (hS : IsBasicKMomentSeq K S μ) (n : ℕ) : IsRealQuat (S ⟨(n, n), le_rfl⟩) := by
  obtain ⟨hint, heq⟩ := (isBasicKMomentSeq_iff.mp hS).2.2 n n le_rfl
  have hfun : (fun q : ℍ ↦ basicMonomial n n q) = fun q : ℍ ↦ ((normSqCMap q ^ n : ℝ) : ℍ) :=
    funext fun q ↦ by
      have h := DFunLike.congr_fun (toQuatCMap_normSqCMap_pow n) q
      simpa using h.symm
  rw [hfun] at hint heq
  have hintR : Integrable (fun q : ℍ ↦ normSqCMap q ^ n) μ := reQuatCLM.integrable_comp hint
  have hcoe : ∫ q : ℍ, ((normSqCMap q ^ n : ℝ) : ℍ) ∂μ =
      coeQuatCLM (∫ q : ℍ, normSqCMap q ^ n ∂μ) :=
    coeQuatCLM.integral_comp_comm hintR
  rw [heq, hcoe]
  exact isRealQuat_coe _

/-- Lemma `\label{Riesz}`: `S` is a `K`-moment sequence represented by `μ` iff `rieszFun S` is a
`K`-moment functional on `\mathbb{H}^0[q^*, q]` represented by `μ`. -/
theorem isBasicKMomentSeq_iff_isQuatKMomentFun (K : Set ℍ) (S : QuatSeq) (μ : Measure ℍ) :
    IsBasicKMomentSeq K S μ ↔ IsQuatKMomentFun K basicPolySpace (rieszFun S) μ := by
  constructor
  · intro hS
    rw [isBasicKMomentSeq_iff] at hS
    rw [isQuatKMomentFun_iff]
    refine ⟨hS.1, hS.2.1, fun f ↦ ?_⟩
    set c := canonicalBasis.repr ⟨f.1, mem_basicPolySpaceHSubmodule_iff.mpr f.2⟩
    have hf_eq : f.1 = ∑ idx ∈ c.support,
        ContinuousMap.const ℍ (c idx) * canonicalBasisFun idx := by
      have h1 := canonicalEval_canonicalBasis_repr
        ⟨f.1, mem_basicPolySpaceHSubmodule_iff.mpr f.2⟩
      rw [← h1]
      exact canonicalEval_eq_sum c
    have hf_fun : (f.1 : ℍ → ℍ) = fun q ↦ ∑ idx ∈ c.support,
        (ContinuousMap.const ℍ (c idx) * canonicalBasisFun idx) q := by
      funext q
      rw [hf_eq]
      simp
    have hterm_int : ∀ idx : CanonicalIdx,
        Integrable (fun q : ℍ ↦ (ContinuousMap.const ℍ (c idx) * canonicalBasisFun idx) q) μ :=
      fun idx ↦ by
        have hint_idx := (hS.2.2 idx.k idx.n idx.k_le_n).1
        have heq_idx : (fun q : ℍ ↦
            (ContinuousMap.const ℍ (c idx) * canonicalBasisFun idx) q) =
            fun q : ℍ ↦ c idx * (basicMonomial idx.k idx.n q * sigUnit idx.s) :=
          funext fun q ↦ by
            simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply,
              canonicalBasisFun_apply, basicMonomial_apply, mul_assoc]
        rw [heq_idx]
        exact (hint_idx.mul_const (sigUnit idx.s)).const_mul (c idx)
    have hf_int : Integrable f.1 μ := by
      rw [hf_fun]
      exact integrable_finsetSum c.support fun idx _ ↦ hterm_int idx
    refine ⟨hf_int, ?_⟩
    have hint_sum : ∫ q : ℍ, f.1 q ∂μ =
        ∑ idx ∈ c.support, ∫ q : ℍ,
          (ContinuousMap.const ℍ (c idx) * canonicalBasisFun idx) q ∂μ := by
      have hf_q : ∀ q : ℍ, f.1 q =
          ∑ idx ∈ c.support, (ContinuousMap.const ℍ (c idx) * canonicalBasisFun idx) q := by
        intro q; rw [hf_eq]; simp
      simp_rw [hf_q]
      exact integral_finsetSum c.support fun idx _ ↦ hterm_int idx
    rw [hint_sum, rieszFun_def]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hint_idx := (hS.2.2 idx.k idx.n idx.k_le_n).1
    have heq_idx := (hS.2.2 idx.k idx.n idx.k_le_n).2
    have hfn : (fun q : ℍ ↦ (ContinuousMap.const ℍ (c idx) * canonicalBasisFun idx) q) =
        fun q : ℍ ↦ c idx * (basicMonomial idx.k idx.n q * sigUnit idx.s) :=
      funext fun q ↦ by
        simp only [ContinuousMap.mul_apply, ContinuousMap.const_apply, canonicalBasisFun_apply,
          basicMonomial_apply, mul_assoc]
    rw [hfn, integral_const_mul_of_integrable (hint_idx.mul_const (sigUnit idx.s)),
      integral_mul_const_of_integrable hint_idx, ← heq_idx, mul_assoc]
  · intro hL
    rw [isQuatKMomentFun_iff] at hL
    rw [isBasicKMomentSeq_iff]
    refine ⟨hL.1, hL.2.1, fun m n hmn ↦ ?_⟩
    obtain ⟨hint, heq⟩ := hL.2.2 ⟨basicMonomial m n, basicMonomial_mem_basicPolySpace m n⟩
    refine ⟨hint, ?_⟩
    rw [← extQuatSeq_of_le S hmn, ← rieszFun_basicMonomial S m n]
    exact heq

theorem exists_isBasicKMomentSeq_iff (K : Set ℍ) (S : QuatSeq) :
    (∃ μ : Measure ℍ, IsBasicKMomentSeq K S μ) ↔
      (∃ μ : Measure ℍ, IsQuatKMomentFun K basicPolySpace (rieszFun S) μ) :=
  ⟨fun ⟨μ, hμ⟩ ↦ ⟨μ, (isBasicKMomentSeq_iff_isQuatKMomentFun K S μ).mp hμ⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨μ, (isBasicKMomentSeq_iff_isQuatKMomentFun K S μ).mpr hμ⟩⟩

/-- Hermitian polynomial combination `f₀ + x₁ f₁ + x₂ f₂ + x₃ f₃` in `C(ℍ, ℝ)`. -/
def basicHerQuad (f₀ f₁ f₂ f₃ : C(ℍ, ℝ)) : C(ℍ, ℝ) :=
  f₀ + coordCMap 1 * f₁ + coordCMap 2 * f₂ + coordCMap 3 * f₃

lemma basicHerQuad_def (f₀ f₁ f₂ f₃ : C(ℍ, ℝ)) :
    basicHerQuad f₀ f₁ f₂ f₃ = f₀ + coordCMap 1 * f₁ + coordCMap 2 * f₂ + coordCMap 3 * f₃ := by
  rfl

@[simp, grind =]
theorem basicHerQuad_apply (f₀ f₁ f₂ f₃ : C(ℍ, ℝ)) (q : ℍ) :
    basicHerQuad f₀ f₁ f₂ f₃ q = f₀ q + q.imI * f₁ q + q.imJ * f₂ q + q.imK * f₃ q := by
  simp [basicHerQuad_def]

theorem basicHerQuad_mem_hermitianPart {f₀ f₁ f₂ f₃ : C(ℍ, ℝ)}
    (hf₀ : f₀ ∈ symmPolySubalg) (hf₁ : f₁ ∈ symmPolySubalg)
    (hf₂ : f₂ ∈ symmPolySubalg) (hf₃ : f₃ ∈ symmPolySubalg) :
    basicHerQuad f₀ f₁ f₂ f₃ ∈ hermitianPart basicPolySpace :=
  mem_hermitianPart_basicPolySpace_iff.mpr ⟨f₀, hf₀, f₁, hf₁, f₂, hf₂, f₃, hf₃, rfl⟩

/-- **Theorem `\label{qmp1}`** (Basic Quaternionic Moment Problem): for a closed `K ⊆ ℍ` and
`S : QuatSeq`, being a `K`-moment sequence, `rieszFun S` being a `K`-moment functional, and
`rieszFun S` being nonnegative on all `f = f₀ + x₁ f₁ + x₂ f₂ + x₃ f₃` (`f_j ∈ symmPolySubalg`)
that are nonnegative on `K`, are equivalent. -/
theorem basicMomentProblem_tfae {K : Set ℍ} (hK : IsClosed K) (S : QuatSeq) :
    List.TFAE [
      (∃ μ : Measure ℍ, IsBasicKMomentSeq K S μ),
      (∃ μ : Measure ℍ, IsQuatKMomentFun K basicPolySpace (rieszFun S) μ),
      (∀ (f₀ f₁ f₂ f₃ : C(ℍ, ℝ))
        (hf₀ : f₀ ∈ symmPolySubalg) (hf₁ : f₁ ∈ symmPolySubalg)
        (hf₂ : f₂ ∈ symmPolySubalg) (hf₃ : f₃ ∈ symmPolySubalg),
        (∀ q ∈ K, 0 ≤ basicHerQuad f₀ f₁ f₂ f₃ q) →
        IsNonnegRealQuat (rieszFun S
          ⟨toQuatCMap (basicHerQuad f₀ f₁ f₂ f₃),
            toQuatCMap_mem_of_mem_hermitianPart
              (basicHerQuad_mem_hermitianPart hf₀ hf₁ hf₂ hf₃)⟩))
    ] := by
  tfae_have 1 ↔ 2 := exists_isBasicKMomentSeq_iff K S
  tfae_have 2 → 3 := by
    rintro ⟨μ, hμ⟩ f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂ hf₃ hnonneg
    rcases isQuatKMomentFun_iff.mp hμ with ⟨_, hsupp, hrep⟩
    have hcompl : μ Kᶜ = 0 := (regular_support_subset_iff_compl_eq_zero hK).mp hsupp
    have hae : ∀ᵐ q ∂μ, 0 ≤ basicHerQuad f₀ f₁ f₂ f₃ q := by
      filter_upwards [mem_ae_iff.mpr hcompl] with q hq
      exact hnonneg q hq
    obtain ⟨hint, heq⟩ := hrep ⟨toQuatCMap (basicHerQuad f₀ f₁ f₂ f₃),
      toQuatCMap_mem_of_mem_hermitianPart (basicHerQuad_mem_hermitianPart hf₀ hf₁ hf₂ hf₃)⟩
    have hintR : Integrable (basicHerQuad f₀ f₁ f₂ f₃) μ := by
      have hfun : (fun q : ℍ ↦ reQuatCLM ((toQuatCMap (basicHerQuad f₀ f₁ f₂ f₃)) q)) =
          basicHerQuad f₀ f₁ f₂ f₃ := funext fun q ↦ by simp [reQuatCLM]
      exact hfun ▸ reQuatCLM.integrable_comp hint
    have hint_coe : ∫ q : ℍ, (toQuatCMap (basicHerQuad f₀ f₁ f₂ f₃)) q ∂μ =
        ((∫ q : ℍ, basicHerQuad f₀ f₁ f₂ f₃ q ∂μ : ℝ) : ℍ) := by
      have h1 : (fun q : ℍ ↦ (toQuatCMap (basicHerQuad f₀ f₁ f₂ f₃)) q) =
          fun q ↦ coeQuatCLM (basicHerQuad f₀ f₁ f₂ f₃ q) :=
        funext fun q ↦ by simp only [toQuatCMap_apply]; rfl
      rw [h1, coeQuatCLM.integral_comp_comm hintR]
      rfl
    rw [heq, hint_coe, isNonnegRealQuat_coe_iff]
    exact integral_nonneg_of_ae hae
  tfae_have 3 → 2 := by
    intro hpos
    have hdiag_nn : ∀ n : ℕ, IsNonnegRealQuat (S ⟨(n, n), le_rfl⟩) := fun n ↦ by
      have hpow_mem : normSqCMap ^ n ∈ symmPolySubalg :=
        symmPolySubalg.pow_mem normSqCMap_mem_symmPolySubalg n
      have hquad_nn : ∀ q ∈ K, 0 ≤ basicHerQuad (normSqCMap ^ n) 0 0 0 q := fun q _ ↦ by
        simp only [basicHerQuad_apply, ContinuousMap.pow_apply, ContinuousMap.zero_apply,
          mul_zero, add_zero]
        rw [normSqCMap_eq_norm_sq]
        positivity
      have hres := hpos (normSqCMap ^ n) 0 0 0 hpow_mem symmPolySubalg.zero_mem
        symmPolySubalg.zero_mem symmPolySubalg.zero_mem hquad_nn
      have heq_diag : (⟨toQuatCMap (basicHerQuad (normSqCMap ^ n) 0 0 0),
          toQuatCMap_mem_of_mem_hermitianPart
            (basicHerQuad_mem_hermitianPart hpow_mem symmPolySubalg.zero_mem
              symmPolySubalg.zero_mem symmPolySubalg.zero_mem)⟩ : basicPolySpace) =
          ⟨basicMonomial n n, basicMonomial_mem_basicPolySpace n n⟩ := by
        apply Subtype.ext
        dsimp only
        have hbq : basicHerQuad (normSqCMap ^ n) 0 0 0 = normSqCMap ^ n :=
          ContinuousMap.ext fun q ↦ by simp
        rw [hbq, toQuatCMap_normSqCMap_pow]
      rw [heq_diag, rieszFun_basicMonomial, extQuatSeq_of_le S le_rfl] at hres
      exact hres
    have hL : IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace (rieszFun S) :=
      (isHLinear_rieszFun_iff S).mpr fun n ↦ (hdiag_nn n).isRealQuat
    have hAd : IsAdaptedSubspace (hermitianPart (restrictQuatSubmodule K basicPolySpace)) := by
      have h0 := isAdaptedSubspace_polySpaceWithTop (0 : ℕ) hK
      change IsAdaptedSubspace
        (hermitianPart (restrictQuatSubmodule K (polySpaceWithTop ((0 : ℕ) : ℕ∞)))) at h0
      rwa [polySpaceWithTop_natCast, polySpace_zero] at h0
    refine (exists_isQuatKMomentFun_iff_of_adapted hK basicPolySpace
      isStarInvariant_basicPolySpace isTwoSidedHSubspace_basicPolySpace hAd (rieszFun S) hL).mpr ?_
    intro g hg
    obtain ⟨f₀, hf₀, f₁, hf₁, f₂, hf₂, f₃, hf₃, hgf⟩ :=
      mem_hermitianPart_basicPolySpace_iff.mp g.2
    have hgb : g.1 = basicHerQuad f₀ f₁ f₂ f₃ := hgf
    have hsub : (⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩ : basicPolySpace) =
        ⟨toQuatCMap (basicHerQuad f₀ f₁ f₂ f₃),
          toQuatCMap_mem_of_mem_hermitianPart
            (basicHerQuad_mem_hermitianPart hf₀ hf₁ hf₂ hf₃)⟩ :=
      Subtype.ext (congrArg toQuatCMap hgb)
    rw [hsub]
    exact hpos f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂ hf₃ fun q hq ↦ hgb ▸ hg q hq
  tfae_finish

/-- Equivalence between (i) and (iii) in Theorem `\label{qmp1}`. -/
theorem basicMomentProblem_iff_nonneg {K : Set ℍ} (hK : IsClosed K) (S : QuatSeq) :
    (∃ μ : Measure ℍ, IsBasicKMomentSeq K S μ) ↔
      ∀ (f₀ f₁ f₂ f₃ : C(ℍ, ℝ))
        (hf₀ : f₀ ∈ symmPolySubalg) (hf₁ : f₁ ∈ symmPolySubalg)
        (hf₂ : f₂ ∈ symmPolySubalg) (hf₃ : f₃ ∈ symmPolySubalg),
        (∀ q ∈ K, 0 ≤ basicHerQuad f₀ f₁ f₂ f₃ q) →
        IsNonnegRealQuat (rieszFun S
          ⟨toQuatCMap (basicHerQuad f₀ f₁ f₂ f₃),
            toQuatCMap_mem_of_mem_hermitianPart
              (basicHerQuad_mem_hermitianPart hf₀ hf₁ hf₂ hf₃)⟩) :=
  (basicMomentProblem_tfae hK S).out 1 3

end BasicMomentProblem

/-! ### 3. Spherical nonnegativity, slice sets `K_h`, and Theorem `\label{mpK_h}` -/

section SliceSetsAndTheorem

/-- Generalized Lemma `\label{auxlemma}` (spherical nonnegativity, including `a = 0`):
`a₀ ≥ 0` and `a₀ + ∑ i, a_i x_i ≥ 0` on `{x : ∑ x_i² = c}` iff `a₀ ≥ 0` and `c ∑ a_i² ≤ a₀²`. -/
theorem sphere_linear_nonneg_iff (k : ℕ) (a₀ : ℝ) (a : Fin k → ℝ) (c : ℝ) :
    (0 ≤ a₀ ∧ ∀ x : Fin k → ℝ, ∑ i, x i ^ 2 = c → 0 ≤ a₀ + ∑ i, a i * x i) ↔
      0 ≤ a₀ ∧ c * ∑ i, a i ^ 2 ≤ a₀ ^ 2 := by
  by_cases hc : c < 0
  · constructor
    · rintro ⟨ha₀, _⟩
      refine ⟨ha₀, ?_⟩
      have hA : 0 ≤ ∑ i : Fin k, a i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      nlinarith [sq_nonneg a₀]
    · rintro ⟨ha₀, _⟩
      refine ⟨ha₀, fun x hx ↦ ?_⟩
      have hX : 0 ≤ ∑ i : Fin k, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      linarith
  · have hc_nn : 0 ≤ c := le_of_not_gt hc
    constructor
    · rintro ⟨ha₀, hmin⟩
      refine ⟨ha₀, ?_⟩
      by_cases hA0 : ∑ i : Fin k, a i ^ 2 = 0
      · rw [hA0, mul_zero]
        exact sq_nonneg a₀
      · have hA_nn : 0 ≤ ∑ i : Fin k, a i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have hA_pos : 0 < ∑ i : Fin k, a i ^ 2 := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        let r : ℝ := Real.sqrt c / Real.sqrt (∑ i : Fin k, a i ^ 2)
        let x : Fin k → ℝ := fun i ↦ -(r * a i)
        have hx_sq : ∑ i : Fin k, x i ^ 2 = c := by
          calc ∑ i : Fin k, (-(r * a i)) ^ 2
              = r ^ 2 * ∑ i : Fin k, a i ^ 2 := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
            _ = (c / ∑ i : Fin k, a i ^ 2) * ∑ i : Fin k, a i ^ 2 := by
                rw [div_pow, Real.sq_sqrt hc_nn, Real.sq_sqrt hA_nn]
            _ = c := div_mul_cancel₀ c hA_pos.ne'
        have hx_nonneg := hmin x hx_sq
        have hdot : ∑ i : Fin k, a i * x i =
            -(Real.sqrt c * Real.sqrt (∑ i : Fin k, a i ^ 2)) := by
          calc ∑ i : Fin k, a i * (-(r * a i))
              = -r * ∑ i : Fin k, a i ^ 2 := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
            _ = -(Real.sqrt c / Real.sqrt (∑ i : Fin k, a i ^ 2) *
                (Real.sqrt (∑ i : Fin k, a i ^ 2) * Real.sqrt (∑ i : Fin k, a i ^ 2))) := by
                rw [Real.mul_self_sqrt hA_nn]; ring
            _ = -(Real.sqrt c * Real.sqrt (∑ i : Fin k, a i ^ 2)) := by
                have hs : Real.sqrt (∑ i : Fin k, a i ^ 2) ≠ 0 :=
                  (Real.sqrt_pos.mpr hA_pos).ne'
                field_simp [hs]
        rw [hdot] at hx_nonneg
        have hle : Real.sqrt c * Real.sqrt (∑ i : Fin k, a i ^ 2) ≤ a₀ := by linarith
        have hsq := mul_self_le_mul_self (by positivity) hle
        calc c * ∑ i : Fin k, a i ^ 2
            = (Real.sqrt c * Real.sqrt (∑ i : Fin k, a i ^ 2)) *
                (Real.sqrt c * Real.sqrt (∑ i : Fin k, a i ^ 2)) := by
              rw [mul_mul_mul_comm, Real.mul_self_sqrt hc_nn, Real.mul_self_sqrt hA_nn]
          _ ≤ a₀ * a₀ := hsq
          _ = a₀ ^ 2 := (sq a₀).symm
    · rintro ⟨ha₀, hsq⟩
      refine ⟨ha₀, fun x hx ↦ ?_⟩
      have hcs : (∑ i : Fin k, a i * x i) ^ 2 ≤ (∑ i : Fin k, a i ^ 2) * ∑ i : Fin k, x i ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a x
      rw [hx, mul_comm (∑ i : Fin k, a i ^ 2) c] at hcs
      have hsq' : (∑ i : Fin k, a i * x i) ^ 2 ≤ a₀ ^ 2 := hcs.trans hsq
      nlinarith

/-- Evaluation homomorphism `Polynomial ℝ →ₐ[ℝ] C(ℍ, ℝ)` sending `p(X)` to `q ↦ p.eval q.re`. -/
def univarToCoord0 : Polynomial ℝ →ₐ[ℝ] C(ℍ, ℝ) :=
  Polynomial.aeval (coordCMap 0)

lemma univarToCoord0_def : univarToCoord0 = Polynomial.aeval (coordCMap 0) := by rfl

@[simp, grind =]
theorem univarToCoord0_apply (p : Polynomial ℝ) (q : ℍ) : univarToCoord0 p q = p.eval q.re := by
  rw [univarToCoord0_def]
  induction p using Polynomial.induction_on with
  | C r =>
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one, Polynomial.eval_C]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, ContinuousMap.add_apply, Polynomial.eval_add, hp₁, hp₂]
  | monomial n r hr =>
    have hmul : Polynomial.C r * Polynomial.X ^ (n + 1) =
        (Polynomial.C r * Polynomial.X ^ n) * Polynomial.X := by ring
    rw [hmul, map_mul, Polynomial.aeval_X, ContinuousMap.mul_apply, coordCMap_zero_apply, hr]
    conv_rhs => rw [Polynomial.eval_mul, Polynomial.eval_X]

@[simp]
theorem univarToCoord0_C (r : ℝ) : univarToCoord0 (Polynomial.C r) = ContinuousMap.const ℍ r := by
  refine ContinuousMap.ext fun q ↦ ?_; simp

@[simp]
theorem univarToCoord0_X : univarToCoord0 Polynomial.X = coordCMap 0 := by
  refine ContinuousMap.ext fun q ↦ ?_; simp

theorem univarToCoord0_mem_symmPolySubalg (p : Polynomial ℝ) :
    univarToCoord0 p ∈ symmPolySubalg := by
  rw [univarToCoord0_def]
  induction p using Polynomial.induction_on with
  | C r =>
    rw [Polynomial.aeval_C]
    exact symmPolySubalg.algebraMap_mem r
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add]
    exact symmPolySubalg.add_mem hp₁ hp₂
  | monomial n r hr =>
    have hmul : Polynomial.C r * Polynomial.X ^ (n + 1) =
        (Polynomial.C r * Polynomial.X ^ n) * Polynomial.X := by ring
    rw [hmul, map_mul, Polynomial.aeval_X]
    exact symmPolySubalg.mul_mem hr coordCMap_zero_mem_symmPolySubalg

/-- The slice algebraic set `K_h = \{q ∈ ℍ : x₁² + x₂² + x₃² = h(x₀)\}` (`\ref{defK}`). -/
def algebraicSliceSet (h : Polynomial ℝ) : Set ℍ :=
  { q : ℍ | imagNormSqCMap q = h.eval (coordCMap 0 q) }

lemma algebraicSliceSet_def (h : Polynomial ℝ) :
    algebraicSliceSet h = { q : ℍ | imagNormSqCMap q = h.eval (coordCMap 0 q) } := by rfl

@[simp, grind =]
theorem mem_algebraicSliceSet_iff {h : Polynomial ℝ} {q : ℍ} :
    q ∈ algebraicSliceSet h ↔ q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = h.eval q.re := by
  simp [algebraicSliceSet_def]

theorem isClosed_algebraicSliceSet (h : Polynomial ℝ) : IsClosed (algebraicSliceSet h) := by
  have heq : algebraicSliceSet h = { q : ℍ | imagNormSqCMap q = univarToCoord0 h q } := by
    ext q
    simp
  rw [heq]
  exact isClosed_eq imagNormSqCMap.continuous (univarToCoord0 h).continuous

/-- The `x₀`-projection domain `M_h = \{x₀ ∈ ℝ : 0 ≤ h(x₀)\}` (`L1821–1824`). -/
def sliceDomainSet (h : Polynomial ℝ) : Set ℝ :=
  { x₀ : ℝ | 0 ≤ h.eval x₀ }

lemma sliceDomainSet_def (h : Polynomial ℝ) :
    sliceDomainSet h = { x₀ : ℝ | 0 ≤ h.eval x₀ } := by rfl

@[simp, grind =]
theorem mem_sliceDomainSet_iff {h : Polynomial ℝ} {x₀ : ℝ} :
    x₀ ∈ sliceDomainSet h ↔ 0 ≤ h.eval x₀ := by
  exact Iff.rfl

theorem sliceDomainSet_eq_image (h : Polynomial ℝ) :
    sliceDomainSet h = coordCMap 0 '' algebraicSliceSet h := by
  ext x₀
  constructor
  · intro hx₀
    rw [mem_sliceDomainSet_iff] at hx₀
    refine ⟨⟨x₀, Real.sqrt (h.eval x₀), 0, 0⟩, ?_, by simp⟩
    rw [mem_algebraicSliceSet_iff]
    simp [Real.sq_sqrt hx₀]
  · rintro ⟨q, hq, rfl⟩
    rw [mem_sliceDomainSet_iff]
    rw [mem_algebraicSliceSet_iff] at hq
    rw [coordCMap_zero_apply, ← hq]
    positivity

/-- The reduced hermitian form `p₀(x₀) + x₁ p₁(x₀) + x₂ p₂(x₀) + x₃ p₃(x₀)` (`L1809–1810`). -/
def quadLinearHermitian (p₀ p₁ p₂ p₃ : Polynomial ℝ) : C(ℍ, ℝ) :=
  univarToCoord0 p₀ + coordCMap 1 * univarToCoord0 p₁ +
    coordCMap 2 * univarToCoord0 p₂ + coordCMap 3 * univarToCoord0 p₃

lemma quadLinearHermitian_def (p₀ p₁ p₂ p₃ : Polynomial ℝ) :
    quadLinearHermitian p₀ p₁ p₂ p₃ =
      univarToCoord0 p₀ + coordCMap 1 * univarToCoord0 p₁ +
        coordCMap 2 * univarToCoord0 p₂ + coordCMap 3 * univarToCoord0 p₃ := by rfl

@[simp, grind =]
theorem quadLinearHermitian_apply (p₀ p₁ p₂ p₃ : Polynomial ℝ) (q : ℍ) :
    quadLinearHermitian p₀ p₁ p₂ p₃ q =
      p₀.eval q.re + q.imI * p₁.eval q.re + q.imJ * p₂.eval q.re + q.imK * p₃.eval q.re := by
  simp [quadLinearHermitian_def]

theorem quadLinearHermitian_mem_hermitianPart (p₀ p₁ p₂ p₃ : Polynomial ℝ) :
    quadLinearHermitian p₀ p₁ p₂ p₃ ∈ hermitianPart basicPolySpace :=
  mem_hermitianPart_basicPolySpace_iff.mpr
    ⟨univarToCoord0 p₀, univarToCoord0_mem_symmPolySubalg p₀,
      univarToCoord0 p₁, univarToCoord0_mem_symmPolySubalg p₁,
      univarToCoord0 p₂, univarToCoord0_mem_symmPolySubalg p₂,
      univarToCoord0 p₃, univarToCoord0_mem_symmPolySubalg p₃, rfl⟩

/-- Lemma `\label{positiveE}`: `p₀ + x₁ p₁ + x₂ p₂ + x₃ p₃ ≥ 0` on `K_h` iff for all `x₀ ∈ M_h`,
`0 ≤ p₀(x₀)` and `h(x₀) (p₁(x₀)² + p₂(x₀)² + p₃(x₀)²) ≤ p₀(x₀)²`. -/
theorem nonneg_on_algebraicSliceSet_iff (h p₀ p₁ p₂ p₃ : Polynomial ℝ) :
    (∀ q ∈ algebraicSliceSet h, 0 ≤ quadLinearHermitian p₀ p₁ p₂ p₃ q) ↔
      ∀ x₀ ∈ sliceDomainSet h,
        0 ≤ p₀.eval x₀ ∧
          h.eval x₀ * (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2 := by
  constructor
  · intro hnn x₀ hx₀
    rw [mem_sliceDomainSet_iff] at hx₀
    let r : ℝ := Real.sqrt (h.eval x₀)
    have hq_plus : (⟨x₀, r, 0, 0⟩ : ℍ) ∈ algebraicSliceSet h := by
      rw [mem_algebraicSliceSet_iff]; simp [r, Real.sq_sqrt hx₀]
    have hq_minus : (⟨x₀, -r, 0, 0⟩ : ℍ) ∈ algebraicSliceSet h := by
      rw [mem_algebraicSliceSet_iff]; simp [r, Real.sq_sqrt hx₀]
    have hp₀ : 0 ≤ p₀.eval x₀ := by
      have h1 := hnn ⟨x₀, r, 0, 0⟩ hq_plus
      have h2 := hnn ⟨x₀, -r, 0, 0⟩ hq_minus
      simp only [quadLinearHermitian_apply, zero_mul, add_zero] at h1 h2
      linarith
    have hsphere : ∀ x : Fin 3 → ℝ, ∑ i, x i ^ 2 = h.eval x₀ →
        0 ≤ p₀.eval x₀ + ∑ i, ![p₁.eval x₀, p₂.eval x₀, p₃.eval x₀] i * x i := by
      intro x hx
      have hq : (⟨x₀, x 0, x 1, x 2⟩ : ℍ) ∈ algebraicSliceSet h := by
        rw [mem_algebraicSliceSet_iff]
        simpa [Fin.sum_univ_three] using hx
      have hval := hnn ⟨x₀, x 0, x 1, x 2⟩ hq
      simp only [quadLinearHermitian_apply] at hval
      simpa [Fin.sum_univ_three, mul_comm, add_assoc] using hval
    have hcond := (sphere_linear_nonneg_iff 3 (p₀.eval x₀)
      ![p₁.eval x₀, p₂.eval x₀, p₃.eval x₀] (h.eval x₀)).mp ⟨hp₀, hsphere⟩
    simpa [Fin.sum_univ_three] using hcond
  · intro hcond q hq
    rw [mem_algebraicSliceSet_iff] at hq
    have hx₀ : q.re ∈ sliceDomainSet h := by
      rw [mem_sliceDomainSet_iff, ← hq]
      positivity
    obtain ⟨hp₀, hineq⟩ := hcond q.re hx₀
    have hsphere := (sphere_linear_nonneg_iff 3 (p₀.eval q.re)
      ![p₁.eval q.re, p₂.eval q.re, p₃.eval q.re] (h.eval q.re)).mpr
      ⟨hp₀, by simpa [Fin.sum_univ_three] using hineq⟩
    have hval := hsphere.2 ![q.imI, q.imJ, q.imK] (by simpa [Fin.sum_univ_three] using hq)
    simp only [quadLinearHermitian_apply]
    simpa [Fin.sum_univ_three, mul_comm, add_assoc] using hval

/-- Polynomial reduction on `symmPolySubalg` modulo `x₁² + x₂² + x₃² - h(x₀)`. -/
theorem symmPolySubalg_decomp_mod_slice (h : Polynomial ℝ) {f : C(ℍ, ℝ)}
    (hf : f ∈ symmPolySubalg) :
    ∃ (p : Polynomial ℝ) (Q : C(ℍ, ℝ)), Q ∈ symmPolySubalg ∧
      f = univarToCoord0 p + (imagNormSqCMap - univarToCoord0 h) * Q := by
  rw [symmPolySubalg_def] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨Polynomial.X, 0, symmPolySubalg.zero_mem, by simp⟩
    · refine ⟨h, 1, symmPolySubalg.one_mem, ?_⟩
      ring
  | algebraMap r =>
    exact ⟨Polynomial.C r, 0, symmPolySubalg.zero_mem, by
      rw [mul_zero, add_zero, univarToCoord0_C]
      refine ContinuousMap.ext fun q ↦ ?_
      simp [Algebra.algebraMap_eq_smul_one]⟩
  | add _ _ _ _ ihx ihy =>
    rcases ihx with ⟨px, Qx, hQx, rfl⟩
    rcases ihy with ⟨py, Qy, hQy, rfl⟩
    refine ⟨px + py, Qx + Qy, symmPolySubalg.add_mem hQx hQy, ?_⟩
    rw [map_add]
    ring
  | mul _ _ _ _ ihx ihy =>
    rcases ihx with ⟨px, Qx, hQx, rfl⟩
    rcases ihy with ⟨py, Qy, hQy, rfl⟩
    have hI : imagNormSqCMap - univarToCoord0 h ∈ symmPolySubalg :=
      symmPolySubalg.sub_mem imagNormSqCMap_mem_symmPolySubalg (univarToCoord0_mem_symmPolySubalg h)
    refine ⟨px * py,
      Qx * univarToCoord0 py + univarToCoord0 px * Qy +
        (imagNormSqCMap - univarToCoord0 h) * Qx * Qy,
      symmPolySubalg.add_mem
        (symmPolySubalg.add_mem
          (symmPolySubalg.mul_mem hQx (univarToCoord0_mem_symmPolySubalg py))
          (symmPolySubalg.mul_mem (univarToCoord0_mem_symmPolySubalg px) hQy))
        (symmPolySubalg.mul_mem (symmPolySubalg.mul_mem hI hQx) hQy),
      ?_⟩
    rw [map_mul]
    ring

theorem sliceIdeal_mul_mem_hermitianPart (h : Polynomial ℝ) {P : C(ℍ, ℝ)}
    (hP : P ∈ hermitianPart basicPolySpace) :
    (imagNormSqCMap - univarToCoord0 h) * P ∈ hermitianPart basicPolySpace := by
  have hI : imagNormSqCMap - univarToCoord0 h ∈ symmPolySubalg :=
    symmPolySubalg.sub_mem imagNormSqCMap_mem_symmPolySubalg (univarToCoord0_mem_symmPolySubalg h)
  rw [mul_comm]
  rw [← polySpace_zero] at hP ⊢
  exact symmPolySubalg_mul_mem_hermitianPart_polySpace 0 hP hI

/-- Decomposition of `g ∈ \mathbb{H}^0[q^*, q]_{\mathrm{her}}` modulo `x₁² + x₂² + x₃² - h(x₀)`. -/
theorem hermitianPart_basicPolySpace_decomp_mod_slice (h : Polynomial ℝ) {g : C(ℍ, ℝ)}
    (hg : g ∈ hermitianPart basicPolySpace) :
    ∃ (p₀ p₁ p₂ p₃ : Polynomial ℝ) (P : C(ℍ, ℝ)), P ∈ hermitianPart basicPolySpace ∧
      g = quadLinearHermitian p₀ p₁ p₂ p₃ + (imagNormSqCMap - univarToCoord0 h) * P := by
  obtain ⟨f₀, hf₀, f₁, hf₁, f₂, hf₂, f₃, hf₃, rfl⟩ :=
    mem_hermitianPart_basicPolySpace_iff.mp hg
  obtain ⟨p₀, Q₀, hQ₀, rfl⟩ := symmPolySubalg_decomp_mod_slice h hf₀
  obtain ⟨p₁, Q₁, hQ₁, rfl⟩ := symmPolySubalg_decomp_mod_slice h hf₁
  obtain ⟨p₂, Q₂, hQ₂, rfl⟩ := symmPolySubalg_decomp_mod_slice h hf₂
  obtain ⟨p₃, Q₃, hQ₃, rfl⟩ := symmPolySubalg_decomp_mod_slice h hf₃
  refine ⟨p₀, p₁, p₂, p₃, Q₀ + coordCMap 1 * Q₁ + coordCMap 2 * Q₂ + coordCMap 3 * Q₃,
    mem_hermitianPart_basicPolySpace_iff.mpr ⟨Q₀, hQ₀, Q₁, hQ₁, Q₂, hQ₂, Q₃, hQ₃, rfl⟩, ?_⟩
  rw [quadLinearHermitian_def]
  ring

/-- **Repaired Theorem `\label{mpK_h}`**: an `ℍ`-linear functional `L` on `\mathbb{H}^0[q^*, q]`
is a `K_h`-moment functional iff (1) `L` vanishes on the slice ideal
`(x₁² + x₂² + x₃² - h(x₀)) ⋅ \mathbb{H}^0[q^*, q]_{\mathrm{her}}`, and (2)
`L(p₀ + x₁ p₁ + x₂ p₂ + x₃ p₃) ≥ 0` whenever `0 ≤ p₀` and `h (p₁² + p₂² + p₃²) ≤ p₀²` on `M_h`. -/
theorem exists_isQuatKMomentFun_algebraicSliceSet_iff (h : Polynomial ℝ)
    (L : basicPolySpace →ₗ[ℝ] ℍ) (hL : IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace L) :
    (∃ μ : Measure ℍ, IsQuatKMomentFun (algebraicSliceSet h) basicPolySpace L μ) ↔
      (∀ (P : C(ℍ, ℝ)) (hP : P ∈ hermitianPart basicPolySpace),
        L ⟨toQuatCMap ((imagNormSqCMap - univarToCoord0 h) * P),
          toQuatCMap_mem_of_mem_hermitianPart (sliceIdeal_mul_mem_hermitianPart h hP)⟩ = 0) ∧
      (∀ p₀ p₁ p₂ p₃ : Polynomial ℝ,
        (∀ x₀ ∈ sliceDomainSet h,
          0 ≤ p₀.eval x₀ ∧
            h.eval x₀ * (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2) →
        IsNonnegRealQuat (L ⟨toQuatCMap (quadLinearHermitian p₀ p₁ p₂ p₃),
          toQuatCMap_mem_of_mem_hermitianPart
            (quadLinearHermitian_mem_hermitianPart p₀ p₁ p₂ p₃)⟩)) := by
  have hK := isClosed_algebraicSliceSet h
  have hAd : IsAdaptedSubspace
      (hermitianPart (restrictQuatSubmodule (algebraicSliceSet h) basicPolySpace)) := by
    have h0 := isAdaptedSubspace_polySpaceWithTop (0 : ℕ) hK
    change IsAdaptedSubspace
      (hermitianPart (restrictQuatSubmodule (algebraicSliceSet h)
        (polySpaceWithTop ((0 : ℕ) : ℕ∞)))) at h0
    rwa [polySpaceWithTop_natCast, polySpace_zero] at h0
  rw [exists_isQuatKMomentFun_iff_of_adapted hK basicPolySpace isStarInvariant_basicPolySpace
    isTwoSidedHSubspace_basicPolySpace hAd L hL]
  constructor
  · intro hpos
    refine ⟨fun P hP ↦ ?_, fun p₀ p₁ p₂ p₃ hcond ↦ ?_⟩
    · have h1 : IsNonnegRealQuat (L ⟨toQuatCMap ((imagNormSqCMap - univarToCoord0 h) * P),
          toQuatCMap_mem_of_mem_hermitianPart (sliceIdeal_mul_mem_hermitianPart h hP)⟩) :=
        hpos ⟨(imagNormSqCMap - univarToCoord0 h) * P, sliceIdeal_mul_mem_hermitianPart h hP⟩
          fun q hq ↦ by
            rw [mem_algebraicSliceSet_iff] at hq
            simp [hq]
      have h2 : IsNonnegRealQuat (L ⟨toQuatCMap (-((imagNormSqCMap - univarToCoord0 h) * P)),
          toQuatCMap_mem_of_mem_hermitianPart
            ((hermitianPart basicPolySpace).neg_mem (sliceIdeal_mul_mem_hermitianPart h hP))⟩) :=
        hpos ⟨-((imagNormSqCMap - univarToCoord0 h) * P),
            (hermitianPart basicPolySpace).neg_mem (sliceIdeal_mul_mem_hermitianPart h hP)⟩
          fun q hq ↦ by
            rw [mem_algebraicSliceSet_iff] at hq
            simp [hq]
      have hneg : (⟨toQuatCMap (-((imagNormSqCMap - univarToCoord0 h) * P)),
          toQuatCMap_mem_of_mem_hermitianPart
            ((hermitianPart basicPolySpace).neg_mem (sliceIdeal_mul_mem_hermitianPart h hP))⟩ :
            basicPolySpace) =
          -⟨toQuatCMap ((imagNormSqCMap - univarToCoord0 h) * P),
            toQuatCMap_mem_of_mem_hermitianPart (sliceIdeal_mul_mem_hermitianPart h hP)⟩ := by
        refine Subtype.ext (ContinuousMap.ext fun q ↦ ?_)
        dsimp only
        simp
      rw [hneg, map_neg] at h2
      exact h1.eq_zero_of_neg h2
    · exact hpos ⟨quadLinearHermitian p₀ p₁ p₂ p₃,
          quadLinearHermitian_mem_hermitianPart p₀ p₁ p₂ p₃⟩
        ((nonneg_on_algebraicSliceSet_iff h p₀ p₁ p₂ p₃).mpr hcond)
  · rintro ⟨hcompat, hquad⟩ g hg
    obtain ⟨p₀, p₁, p₂, p₃, P, hP, hdecomp⟩ :=
      hermitianPart_basicPolySpace_decomp_mod_slice h g.2
    have hnn_quad : ∀ q ∈ algebraicSliceSet h, 0 ≤ quadLinearHermitian p₀ p₁ p₂ p₃ q := by
      intro q hq
      have hgq := hg q hq
      rw [hdecomp] at hgq
      have hq' := hq
      rw [mem_algebraicSliceSet_iff] at hq'
      have hzero : (imagNormSqCMap - univarToCoord0 h) q = 0 := by simp [hq']
      simpa [hzero] using hgq
    have hq_pos := hquad p₀ p₁ p₂ p₃ ((nonneg_on_algebraicSliceSet_iff h p₀ p₁ p₂ p₃).mp hnn_quad)
    have hsplit : (⟨toQuatCMap g.1, toQuatCMap_mem_of_mem_hermitianPart g.2⟩ : basicPolySpace) =
        ⟨toQuatCMap (quadLinearHermitian p₀ p₁ p₂ p₃),
          toQuatCMap_mem_of_mem_hermitianPart
            (quadLinearHermitian_mem_hermitianPart p₀ p₁ p₂ p₃)⟩ +
        ⟨toQuatCMap ((imagNormSqCMap - univarToCoord0 h) * P),
          toQuatCMap_mem_of_mem_hermitianPart (sliceIdeal_mul_mem_hermitianPart h hP)⟩ := by
      apply Subtype.ext
      dsimp only
      rw [hdecomp, map_add]
      rfl
    rw [hsplit, map_add, hcompat P hP, add_zero]
    exact hq_pos

end SliceSetsAndTheorem

/-! ### 4. Five special cases of Theorem `\label{mpK_h}` (`L1883–1917`) -/

section SpecialCases

/-- Case 1 (`h = 1`, `L1887–1899`): `K_1` is the cylinder `x₁² + x₂² + x₃² = 1` in `ℍ`. -/
theorem algebraicSliceSet_one :
    algebraicSliceSet (1 : Polynomial ℝ) = { q : ℍ | q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 } := by
  ext q; simp

theorem sliceDomainSet_one : sliceDomainSet (1 : Polynomial ℝ) = Set.univ := by
  ext x₀; simp

/-- Repaired Case 1 positivity characterization (`L1895–1896`): `p₀(x₀) ≥ 0` is required alongside
`p₁(x₀)² + p₂(x₀)² + p₃(x₀)² ≤ p₀(x₀)²`. -/
theorem nonneg_on_cylinder_iff (p₀ p₁ p₂ p₃ : Polynomial ℝ) :
    (∀ q ∈ algebraicSliceSet (1 : Polynomial ℝ), 0 ≤ quadLinearHermitian p₀ p₁ p₂ p₃ q) ↔
      ∀ x₀ : ℝ, 0 ≤ p₀.eval x₀ ∧
        p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2 ≤ p₀.eval x₀ ^ 2 := by
  rw [nonneg_on_algebraicSliceSet_iff, sliceDomainSet_one]
  simp

theorem exists_isQuatKMomentFun_cylinder_iff (L : basicPolySpace →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace L) :
    (∃ μ : Measure ℍ, IsQuatKMomentFun (algebraicSliceSet (1 : Polynomial ℝ)) basicPolySpace L μ) ↔
      (∀ (P : C(ℍ, ℝ)) (hP : P ∈ hermitianPart basicPolySpace),
        L ⟨toQuatCMap ((imagNormSqCMap - univarToCoord0 1) * P),
          toQuatCMap_mem_of_mem_hermitianPart (sliceIdeal_mul_mem_hermitianPart 1 hP)⟩ = 0) ∧
      (∀ p₀ p₁ p₂ p₃ : Polynomial ℝ,
        (∀ x₀ : ℝ, 0 ≤ p₀.eval x₀ ∧
          p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2 ≤ p₀.eval x₀ ^ 2) →
        IsNonnegRealQuat (L ⟨toQuatCMap (quadLinearHermitian p₀ p₁ p₂ p₃),
          toQuatCMap_mem_of_mem_hermitianPart
            (quadLinearHermitian_mem_hermitianPart p₀ p₁ p₂ p₃)⟩)) := by
  rw [exists_isQuatKMomentFun_algebraicSliceSet_iff 1 L hL, sliceDomainSet_one]
  simp

/-- Case 2 (`h = 1 - X²`, `L1901–1904`): `K_{1 - X²}` is the unit sphere `‖q‖ = 1` in `ℍ`. -/
theorem algebraicSliceSet_one_sub_X_sq :
    algebraicSliceSet (1 - Polynomial.X ^ 2) = Metric.sphere (0 : ℍ) 1 := by
  ext q
  rw [mem_algebraicSliceSet_iff, Metric.mem_sphere, dist_zero_right]
  have hsq : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = ‖q‖ ^ 2 := by
    rw [← normSqCMap_apply q, normSqCMap_eq_norm_sq]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  constructor
  · intro h
    have hnorm : ‖q‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg q]
  · intro h
    rw [h, one_pow] at hsq
    linarith

theorem sliceDomainSet_one_sub_X_sq :
    sliceDomainSet (1 - Polynomial.X ^ 2) = Set.Icc (-1 : ℝ) 1 := by
  ext x₀
  simp only [mem_sliceDomainSet_iff, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Set.mem_Icc]
  rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]

theorem nonneg_on_unitSphere_iff (p₀ p₁ p₂ p₃ : Polynomial ℝ) :
    (∀ q ∈ Metric.sphere (0 : ℍ) 1, 0 ≤ quadLinearHermitian p₀ p₁ p₂ p₃ q) ↔
      ∀ x₀ ∈ Set.Icc (-1 : ℝ) 1,
        0 ≤ p₀.eval x₀ ∧
          (1 - x₀ ^ 2) * (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2 := by
  rw [← algebraicSliceSet_one_sub_X_sq, nonneg_on_algebraicSliceSet_iff,
    sliceDomainSet_one_sub_X_sq]
  simp

theorem exists_isQuatKMomentFun_unitSphere_iff (L : basicPolySpace →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace L) :
    (∃ μ : Measure ℍ, IsQuatKMomentFun (Metric.sphere (0 : ℍ) 1) basicPolySpace L μ) ↔
      (∀ (P : C(ℍ, ℝ)) (hP : P ∈ hermitianPart basicPolySpace),
        L ⟨toQuatCMap ((imagNormSqCMap - univarToCoord0 (1 - Polynomial.X ^ 2)) * P),
          toQuatCMap_mem_of_mem_hermitianPart
            (sliceIdeal_mul_mem_hermitianPart (1 - Polynomial.X ^ 2) hP)⟩ = 0) ∧
      (∀ p₀ p₁ p₂ p₃ : Polynomial ℝ,
        (∀ x₀ ∈ Set.Icc (-1 : ℝ) 1,
          0 ≤ p₀.eval x₀ ∧
            (1 - x₀ ^ 2) * (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2) →
        IsNonnegRealQuat (L ⟨toQuatCMap (quadLinearHermitian p₀ p₁ p₂ p₃),
          toQuatCMap_mem_of_mem_hermitianPart
            (quadLinearHermitian_mem_hermitianPart p₀ p₁ p₂ p₃)⟩)) := by
  rw [← algebraicSliceSet_one_sub_X_sq,
    exists_isQuatKMomentFun_algebraicSliceSet_iff (1 - Polynomial.X ^ 2) L hL,
    sliceDomainSet_one_sub_X_sq]
  simp

/-- Case 3 (`h = 1 + X²`, `L1906–1908`): `K_{1 + X²}` is a hyperboloid in `ℝ⁴`. -/
theorem algebraicSliceSet_one_add_X_sq :
    algebraicSliceSet (1 + Polynomial.X ^ 2) =
      { q : ℍ | q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 + q.re ^ 2 } := by
  ext q; simp

theorem sliceDomainSet_one_add_X_sq :
    sliceDomainSet (1 + Polynomial.X ^ 2) = Set.univ := by
  ext x₀
  simp only [mem_sliceDomainSet_iff, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X, Set.mem_univ, iff_true]
  positivity

theorem nonneg_on_hyperboloid_iff (p₀ p₁ p₂ p₃ : Polynomial ℝ) :
    (∀ q ∈ algebraicSliceSet (1 + Polynomial.X ^ 2), 0 ≤ quadLinearHermitian p₀ p₁ p₂ p₃ q) ↔
      ∀ x₀ : ℝ, 0 ≤ p₀.eval x₀ ∧
        (1 + x₀ ^ 2) * (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2 := by
  rw [nonneg_on_algebraicSliceSet_iff, sliceDomainSet_one_add_X_sq]
  simp

theorem exists_isQuatKMomentFun_hyperboloid_iff (L : basicPolySpace →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace L) :
    (∃ μ : Measure ℍ,
        IsQuatKMomentFun (algebraicSliceSet (1 + Polynomial.X ^ 2)) basicPolySpace L μ) ↔
      (∀ (P : C(ℍ, ℝ)) (hP : P ∈ hermitianPart basicPolySpace),
        L ⟨toQuatCMap ((imagNormSqCMap - univarToCoord0 (1 + Polynomial.X ^ 2)) * P),
          toQuatCMap_mem_of_mem_hermitianPart
            (sliceIdeal_mul_mem_hermitianPart (1 + Polynomial.X ^ 2) hP)⟩ = 0) ∧
      (∀ p₀ p₁ p₂ p₃ : Polynomial ℝ,
        (∀ x₀ : ℝ, 0 ≤ p₀.eval x₀ ∧
          (1 + x₀ ^ 2) * (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2) →
        IsNonnegRealQuat (L ⟨toQuatCMap (quadLinearHermitian p₀ p₁ p₂ p₃),
          toQuatCMap_mem_of_mem_hermitianPart
            (quadLinearHermitian_mem_hermitianPart p₀ p₁ p₂ p₃)⟩)) := by
  rw [exists_isQuatKMomentFun_algebraicSliceSet_iff (1 + Polynomial.X ^ 2) L hL,
    sliceDomainSet_one_add_X_sq]
  simp

/-- Case 4 (`h = X - X²`, `L1910`): parabolic set with `M_h = [0, 1]`. -/
theorem algebraicSliceSet_X_sub_X_sq :
    algebraicSliceSet (Polynomial.X - Polynomial.X ^ 2) =
      { q : ℍ | q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = q.re - q.re ^ 2 } := by
  ext q; simp

theorem sliceDomainSet_X_sub_X_sq :
    sliceDomainSet (Polynomial.X - Polynomial.X ^ 2) = Set.Icc (0 : ℝ) 1 := by
  ext x₀
  simp only [mem_sliceDomainSet_iff, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow,
    Set.mem_Icc]
  constructor
  · intro h
    rcases le_or_gt 0 x₀ with hx | hx <;> rcases le_or_gt x₀ 1 with hx1 | hx1 <;>
      exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h0, h1⟩; nlinarith

theorem nonneg_on_parabolic_sub_iff (p₀ p₁ p₂ p₃ : Polynomial ℝ) :
    (∀ q ∈ algebraicSliceSet (Polynomial.X - Polynomial.X ^ 2),
        0 ≤ quadLinearHermitian p₀ p₁ p₂ p₃ q) ↔
      ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ p₀.eval x₀ ∧
          (x₀ - x₀ ^ 2) * (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2 := by
  rw [nonneg_on_algebraicSliceSet_iff, sliceDomainSet_X_sub_X_sq]
  simp

theorem exists_isQuatKMomentFun_parabolic_sub_iff (L : basicPolySpace →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace L) :
    (∃ μ : Measure ℍ,
        IsQuatKMomentFun (algebraicSliceSet (Polynomial.X - Polynomial.X ^ 2))
          basicPolySpace L μ) ↔
      (∀ (P : C(ℍ, ℝ)) (hP : P ∈ hermitianPart basicPolySpace),
        L ⟨toQuatCMap ((imagNormSqCMap - univarToCoord0 (Polynomial.X - Polynomial.X ^ 2)) * P),
          toQuatCMap_mem_of_mem_hermitianPart
            (sliceIdeal_mul_mem_hermitianPart (Polynomial.X - Polynomial.X ^ 2) hP)⟩ = 0) ∧
      (∀ p₀ p₁ p₂ p₃ : Polynomial ℝ,
        (∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
          0 ≤ p₀.eval x₀ ∧
            (x₀ - x₀ ^ 2) * (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2) →
        IsNonnegRealQuat (L ⟨toQuatCMap (quadLinearHermitian p₀ p₁ p₂ p₃),
          toQuatCMap_mem_of_mem_hermitianPart
            (quadLinearHermitian_mem_hermitianPart p₀ p₁ p₂ p₃)⟩)) := by
  rw [exists_isQuatKMomentFun_algebraicSliceSet_iff (Polynomial.X - Polynomial.X ^ 2) L hL,
    sliceDomainSet_X_sub_X_sq]
  simp

/-- Case 5 (`h = X + X²`, `L1912–1914`): parabolic set with `M_h = (-∞, -1] ∪ [0, ∞)`. -/
theorem algebraicSliceSet_X_add_X_sq :
    algebraicSliceSet (Polynomial.X + Polynomial.X ^ 2) =
      { q : ℍ | q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = q.re + q.re ^ 2 } := by
  ext q; simp

theorem sliceDomainSet_X_add_X_sq :
    sliceDomainSet (Polynomial.X + Polynomial.X ^ 2) = { x₀ : ℝ | x₀ ≤ -1 ∨ 0 ≤ x₀ } := by
  ext x₀
  simp only [mem_sliceDomainSet_iff, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow,
    Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra! hlt
    nlinarith [hlt.1, hlt.2]
  · rintro (h | h) <;> nlinarith

theorem nonneg_on_parabolic_add_iff (p₀ p₁ p₂ p₃ : Polynomial ℝ) :
    (∀ q ∈ algebraicSliceSet (Polynomial.X + Polynomial.X ^ 2),
        0 ≤ quadLinearHermitian p₀ p₁ p₂ p₃ q) ↔
      ∀ x₀ : ℝ, x₀ ≤ -1 ∨ 0 ≤ x₀ →
        0 ≤ p₀.eval x₀ ∧
          (x₀ + x₀ ^ 2) * (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2 := by
  rw [nonneg_on_algebraicSliceSet_iff, sliceDomainSet_X_add_X_sq]
  simp

theorem exists_isQuatKMomentFun_parabolic_add_iff (L : basicPolySpace →ₗ[ℝ] ℍ)
    (hL : IsHLinearOnSubspace isTwoSidedHSubspace_basicPolySpace L) :
    (∃ μ : Measure ℍ,
        IsQuatKMomentFun (algebraicSliceSet (Polynomial.X + Polynomial.X ^ 2))
          basicPolySpace L μ) ↔
      (∀ (P : C(ℍ, ℝ)) (hP : P ∈ hermitianPart basicPolySpace),
        L ⟨toQuatCMap ((imagNormSqCMap - univarToCoord0 (Polynomial.X + Polynomial.X ^ 2)) * P),
          toQuatCMap_mem_of_mem_hermitianPart
            (sliceIdeal_mul_mem_hermitianPart (Polynomial.X + Polynomial.X ^ 2) hP)⟩ = 0) ∧
      (∀ p₀ p₁ p₂ p₃ : Polynomial ℝ,
        (∀ x₀ : ℝ, x₀ ≤ -1 ∨ 0 ≤ x₀ →
          0 ≤ p₀.eval x₀ ∧
            (x₀ + x₀ ^ 2) * (p₁.eval x₀ ^ 2 + p₂.eval x₀ ^ 2 + p₃.eval x₀ ^ 2) ≤ p₀.eval x₀ ^ 2) →
        IsNonnegRealQuat (L ⟨toQuatCMap (quadLinearHermitian p₀ p₁ p₂ p₃),
          toQuatCMap_mem_of_mem_hermitianPart
            (quadLinearHermitian_mem_hermitianPart p₀ p₁ p₂ p₃)⟩)) := by
  rw [exists_isQuatKMomentFun_algebraicSliceSet_iff (Polynomial.X + Polynomial.X ^ 2) L hL,
    sliceDomainSet_X_add_X_sq]
  simp

end SpecialCases

end Papers.arxiv_2608_00188

end
