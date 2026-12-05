module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Abstract Commuting-Projector ANOVA Decomposition and Tensor Averaging

This module formalizes Section 2.1, the approximability-space definition of Section 2.2, and the
recursive-cost lower bound of Section 2.3 of Simon Foucart and Jingchun Shao,
*Worst-Case Completion of Tensors with Approximately Few ANOVA Terms* (`arXiv:2609.38749`),
entirely under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.38749».commOpProd`: order-independent product of pairwise commuting bounded
  linear operators over a `Finset`.
- `Papers.«arxiv-2609.38749».anovaSetProj`, `Papers.«arxiv-2609.38749».anovaTermProj`,
  `Papers.«arxiv-2609.38749».anovaTruncProj`, `Papers.«arxiv-2609.38749».anovaSpace`:
  subset averaging projectors $P_S$, ANOVA component projectors $\Pi_S$, order-$s$ truncation
  projector $\Pi_{\le s}$, and ANOVA approximation subspace $V_s$ built from any commuting family
  of orthogonal projectors $\{P_{-j}\}_{j \in \iota}$ on a Hilbert space.
- `Papers.«arxiv-2609.38749».sum_anovaTermProj_eq_one`,
  `Papers.«arxiv-2609.38749».anovaTermProj_eq_alt_sum`,
  `Papers.«arxiv-2609.38749».isSelfAdjoint_anovaTermProj`,
  `Papers.«arxiv-2609.38749».anovaTermProj_idem`,
  `Papers.«arxiv-2609.38749».anovaTermProj_comp_of_ne`,
  `Papers.«arxiv-2609.38749».anovaTermProj_rec`:
  Proposition 1 on the alternative and recursive views of the ANOVA decomposition.
- `Papers.«arxiv-2609.38749».TensorIdx`, `Papers.«arxiv-2609.38749».TensorSpace`,
  `Papers.«arxiv-2609.38749».tensorCoordAvg`, `Papers.«arxiv-2609.38749».tensorAnovaSetProj`,
  `Papers.«arxiv-2609.38749».tensorAnovaTermProj`, `Papers.«arxiv-2609.38749».tensorAnovaTruncProj`,
  `Papers.«arxiv-2609.38749».tensorAnovaSpace`:
  instantiation on finite $d$-way tensors $\mathbb{K}^{n_1 \times \cdots \times n_d}$ indexed by
  $\prod_{j=1}^d \mathbb{Z}/n_j\mathbb{Z}$.
- `Papers.«arxiv-2609.38749».naiveAnovaCost`, `Papers.«arxiv-2609.38749».naiveAnovaCost_eq_tsum`,
  `Papers.«arxiv-2609.38749».two_mul_factorial_mul_pow_le_naiveAnovaCost`:
  explicit series solution and $2 s! n^d$ lower bound for the naive recursive ANOVA cost
  ($s \ge 1$).

## Source correspondence

Corresponds to `OR_ANOVA.tex` (`arXiv:2609.38749`):
- Section 2.1, Proposition 1 (`\label{AltSumANOVA}`, `\label{AltANOVA}`, `\label{TradANOVA}`,
  L525-587): `sum_anovaTermProj_eq_one`, `anovaTermProj_eq_alt_sum`,
  `isSelfAdjoint_anovaTermProj`, `anovaTermProj_idem`, `anovaTermProj_comp_of_ne`,
  `anovaTermProj_rec`.
- Section 2.2 (`\label{DefSpaceVs}`, L626-633): `anovaTruncProj`, `anovaSpace`,
  `anovaTruncProj_eq_starProjection`.
- Section 2.3 (L735-754): `naiveAnovaCost`, `naiveAnovaCost_eq_tsum`,
  `two_mul_factorial_mul_pow_le_naiveAnovaCost` (stated with $s \ge 1$, since at $s = 0$ there are
  no recursive subtractions and $c_0 = n^d$).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2609_38749

/-! ### 1. Finite Products of Pairwise Commuting Bounded Operators -/

section CommOpProd

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Finite product of pairwise commuting bounded operators over a `Finset`, ordered via
`Finset.noncommProd` using pairwise commutativity. -/
noncomputable def commOpProd (A : ι → E →L[𝕜] E) (hcomm : ∀ i j, A i * A j = A j * A i)
    (s : Finset ι) : E →L[𝕜] E :=
  s.noncommProd A fun i _ j _ _ ↦ hcomm i j

/-- Defining equation for `commOpProd`. -/
theorem commOpProd_def (A : ι → E →L[𝕜] E) (hcomm : ∀ i j, A i * A j = A j * A i)
    (s : Finset ι) :
    commOpProd A hcomm s = s.noncommProd A fun i _ j _ _ ↦ hcomm i j := by
  unfold commOpProd; rfl

@[simp]
theorem commOpProd_empty (A : ι → E →L[𝕜] E) (hcomm : ∀ i j, A i * A j = A j * A i) :
    commOpProd A hcomm ∅ = 1 := by
  rw [commOpProd_def]
  exact Finset.noncommProd_empty A _

theorem commOpProd_insert [DecidableEq ι] (A : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, A i * A j = A j * A i) {a : ι} {s : Finset ι} (ha : a ∉ s) :
    commOpProd A hcomm (insert a s) = A a * commOpProd A hcomm s := by
  rw [commOpProd_def, commOpProd_def]
  exact Finset.noncommProd_insert_of_notMem s a A _ ha

private theorem commOpProd_eq_one_of_eq_one (A : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, A i * A j = A j * A i) (h1 : ∀ i, A i = 1) (s : Finset ι) :
    commOpProd A hcomm s = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [commOpProd_insert A hcomm ha, h1 a, ih, one_mul]

private theorem commOpProd_mul_comm_single (A : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, A i * A j = A j * A i) (B : E →L[𝕜] E)
    (hB : ∀ i, A i * B = B * A i) (s : Finset ι) :
    commOpProd A hcomm s * B = B * commOpProd A hcomm s := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [commOpProd_insert A hcomm ha, mul_assoc, ih, ← mul_assoc, hB a, mul_assoc]

private theorem commOpProd_mul_comm (A B : ι → E →L[𝕜] E)
    (hA : ∀ i j, A i * A j = A j * A i) (hB : ∀ i j, B i * B j = B j * B i)
    (hAB : ∀ i j, A i * B j = B j * A i) (s t : Finset ι) :
    commOpProd A hA s * commOpProd B hB t = commOpProd B hB t * commOpProd A hA s := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert b t hb ih =>
    rw [commOpProd_insert B hB hb, ← mul_assoc,
      commOpProd_mul_comm_single A hA (B b) (fun i ↦ hAB i b), mul_assoc, ih, ← mul_assoc]

private theorem commOpProd_mul_commOpProd_eq_union [DecidableEq ι] (A : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, A i * A j = A j * A i) (hidem : ∀ i, A i * A i = A i) (s t : Finset ι) :
    commOpProd A hcomm s * commOpProd A hcomm t = commOpProd A hcomm (s ∪ t) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [commOpProd_insert A hcomm ha, mul_assoc, ih, Finset.insert_union]
    by_cases hmem : a ∈ s ∪ t
    · rw [Finset.insert_eq_of_mem hmem]
      have hsplit : s ∪ t = insert a ((s ∪ t).erase a) := (Finset.insert_erase hmem).symm
      conv_lhs => rw [hsplit]
      rw [commOpProd_insert A hcomm (Finset.notMem_erase a _), ← mul_assoc, hidem a,
        ← commOpProd_insert A hcomm (Finset.notMem_erase a _), ← hsplit]
    · rw [commOpProd_insert A hcomm hmem]

private theorem commOpProd_add_expansion [DecidableEq ι] (A B : ι → E →L[𝕜] E)
    (hA : ∀ i j, A i * A j = A j * A i) (hB : ∀ i j, B i * B j = B j * B i)
    (hAB : ∀ i j, A i * B j = B j * A i)
    (hSum : ∀ i j, (A i + B i) * (A j + B j) = (A j + B j) * (A i + B i))
    (s : Finset ι) :
    commOpProd (fun i ↦ A i + B i) hSum s =
      ∑ r ∈ s.powerset, commOpProd A hA r * commOpProd B hB (s \ r) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [commOpProd_insert _ hSum ha, ih, Finset.mul_sum, Finset.powerset_insert, Finset.sum_union]
    · simp_rw [add_mul]
      rw [Finset.sum_add_distrib, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have har : a ∉ r := fun h ↦ ha (Finset.mem_powerset.mp hr h)
        have hdiff : insert a s \ r = insert a (s \ r) := Finset.insert_sdiff_of_notMem s har
        have ha_diff : a ∉ s \ r := fun h ↦ ha (Finset.mem_sdiff.mp h).1
        rw [hdiff, commOpProd_insert B hB ha_diff, ← mul_assoc,
          ← commOpProd_mul_comm_single A hA (B a) (fun i ↦ hAB i a) r, mul_assoc]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          have har : a ∉ r := fun h ↦ ha (Finset.mem_powerset.mp hr h)
          have hdiff : insert a s \ insert a r = s \ r := by
            rw [Finset.insert_sdiff_insert]
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun hxr ↦ h (Or.inr hxr)⟩,
              fun ⟨hx, hxr⟩ ↦ ⟨hx, fun h ↦ h.elim (fun hxa ↦ ha (hxa ▸ hx)) hxr⟩⟩
          rw [commOpProd_insert A hA har, hdiff, mul_assoc]
        · intro r₁ hr₁ r₂ hr₂ heq
          have ha₁ : a ∉ r₁ := fun h ↦ ha (Finset.mem_powerset.mp hr₁ h)
          have ha₂ : a ∉ r₂ := fun h ↦ ha (Finset.mem_powerset.mp hr₂ h)
          have h1 := congrArg (fun t ↦ t.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h1
    · rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      rcases Finset.mem_image.mp hr₂ with ⟨t, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hr₁ (Finset.mem_insert_self a t))

private theorem commOpProd_isSelfAdjoint [CompleteSpace E] (A : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, A i * A j = A j * A i) (hsa : ∀ i, IsSelfAdjoint (A i)) (s : Finset ι) :
    IsSelfAdjoint (commOpProd A hcomm s) := by
  classical
  induction s using Finset.induction with
  | empty => rw [commOpProd_empty]; exact IsSelfAdjoint.one _
  | @insert a s ha ih =>
    rw [commOpProd_insert A hcomm ha, IsSelfAdjoint, star_mul, (hsa a).star_eq, ih.star_eq]
    exact commOpProd_mul_comm_single A hcomm (A a) (fun i ↦ hcomm i a) s

private theorem commOpProd_idem (A : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, A i * A j = A j * A i) (hidem : ∀ i, A i * A i = A i) (s : Finset ι) :
    commOpProd A hcomm s * commOpProd A hcomm s = commOpProd A hcomm s := by
  classical
  rw [commOpProd_mul_commOpProd_eq_union A hcomm hidem, Finset.union_idempotent]

private theorem commOpProd_mul_eq_zero_of_mem (A B : ι → E →L[𝕜] E)
    (hA : ∀ i j, A i * A j = A j * A i) (hB : ∀ i j, B i * B j = B j * B i)
    (hAB : ∀ i j, A i * B j = B j * A i) {i : ι} (hzero : A i * B i = 0)
    {s t : Finset ι} (hs : i ∈ s) (ht : i ∈ t) :
    commOpProd A hA s * commOpProd B hB t = 0 := by
  classical
  have hs' : s = insert i (s.erase i) := (Finset.insert_erase hs).symm
  have ht' : t = insert i (t.erase i) := (Finset.insert_erase ht).symm
  rw [hs', ht', commOpProd_insert A hA (Finset.notMem_erase i s),
    commOpProd_insert B hB (Finset.notMem_erase i t)]
  have hc := commOpProd_mul_comm_single A hA (B i) (fun j ↦ hAB j i) (s.erase i)
  calc
    (A i * commOpProd A hA (s.erase i)) * (B i * commOpProd B hB (t.erase i))
        = A i * ((commOpProd A hA (s.erase i) * B i) * commOpProd B hB (t.erase i)) := by
          simp only [mul_assoc]
    _ = A i * ((B i * commOpProd A hA (s.erase i)) * commOpProd B hB (t.erase i)) := by rw [hc]
    _ = (A i * B i) * (commOpProd A hA (s.erase i) * commOpProd B hB (t.erase i)) := by
          simp only [mul_assoc]
    _ = 0 := by rw [hzero, zero_mul]

/-- If a family of operators pairwise commutes, then the complementary family $1 - P_i$ also
pairwise commutes. -/
theorem comm_one_sub (P : ι → E →L[𝕜] E) (hcomm : ∀ i j, P i * P j = P j * P i) :
    ∀ i j, (1 - P i) * (1 - P j) = (1 - P j) * (1 - P i) := fun i j ↦ by
  simp only [mul_sub, sub_mul, one_mul, mul_one, hcomm i j]
  abel

private theorem comm_one_sub_with (P : ι → E →L[𝕜] E) (hcomm : ∀ i j, P i * P j = P j * P i) :
    ∀ i j, (1 - P i) * P j = P j * (1 - P i) := fun i j ↦ by
  simp only [sub_mul, mul_sub, one_mul, mul_one, hcomm i j]

private theorem comm_neg (P : ι → E →L[𝕜] E) (hcomm : ∀ i j, P i * P j = P j * P i) :
    ∀ i j, (-P i) * (-P j) = (-P j) * (-P i) := fun i j ↦ by
  simp only [neg_mul, mul_neg, neg_neg, hcomm i j]

end CommOpProd

/-! ### 2. Abstract Commuting-Projector ANOVA Decomposition -/

section CommutingProjectors

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι]

/-- Subset averaging projector $P_S = \prod_{\ell \notin S} P_{-\ell}$ associated with a commuting
family of coordinate-averaging projectors `Pminus : ι → E →L[𝕜] E`. -/
noncomputable def anovaSetProj (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i) (S : Finset ι) : E →L[𝕜] E :=
  commOpProd Pminus hcomm Sᶜ

/-- Defining equation for `anovaSetProj`. -/
theorem anovaSetProj_def (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i) (S : Finset ι) :
    anovaSetProj Pminus hcomm S = commOpProd Pminus hcomm Sᶜ := by
  unfold anovaSetProj; rfl

/-- ANOVA component projector $\Pi_S = \prod_{j \in S} (\mathrm{Id} - P_{-j}) \, P_S$. -/
noncomputable def anovaTermProj (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i) (S : Finset ι) : E →L[𝕜] E :=
  commOpProd (fun j ↦ 1 - Pminus j) (comm_one_sub Pminus hcomm) S * anovaSetProj Pminus hcomm S

/-- Defining equation for `anovaTermProj`. -/
theorem anovaTermProj_def (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i) (S : Finset ι) :
    anovaTermProj Pminus hcomm S =
      commOpProd (fun j ↦ 1 - Pminus j) (comm_one_sub Pminus hcomm) S *
        anovaSetProj Pminus hcomm S := by
  unfold anovaTermProj; rfl

/-- Order-$s$ truncated ANOVA projector $\Pi_{\le s} = \sum_{|S| \le s} \Pi_S$. -/
noncomputable def anovaTruncProj (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i) (s : ℕ) : E →L[𝕜] E :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ s), anovaTermProj Pminus hcomm S

/-- Defining equation for `anovaTruncProj`. -/
theorem anovaTruncProj_def (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i) (s : ℕ) :
    anovaTruncProj Pminus hcomm s =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ s),
        anovaTermProj Pminus hcomm S := by
  unfold anovaTruncProj; rfl

/-- Order-$s$ ANOVA approximation subspace $V_s = \mathrm{range}(\Pi_{\le s})$. -/
noncomputable def anovaSpace (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i) (s : ℕ) : Submodule 𝕜 E :=
  LinearMap.range (anovaTruncProj Pminus hcomm s).toLinearMap

/-- Defining equation for `anovaSpace`. -/
theorem anovaSpace_def (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i) (s : ℕ) :
    anovaSpace Pminus hcomm s = LinearMap.range (anovaTruncProj Pminus hcomm s).toLinearMap := by
  unfold anovaSpace; rfl

/-- **Alternative ANOVA decomposition** (`\label{AltSumANOVA}`): the ANOVA projectors $\Pi_S$
sum to the identity operator $\mathrm{Id} = \sum_{S \subseteq \iota} \Pi_S$. -/
theorem sum_anovaTermProj_eq_one (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i) :
    ∑ S : Finset ι, anovaTermProj Pminus hcomm S = 1 := by
  have hsum : ∀ i j, ((1 - Pminus i) + Pminus i) * ((1 - Pminus j) + Pminus j) =
      ((1 - Pminus j) + Pminus j) * ((1 - Pminus i) + Pminus i) := fun i j ↦ by simp
  have hexp := commOpProd_add_expansion (fun j ↦ 1 - Pminus j) Pminus
    (comm_one_sub Pminus hcomm) hcomm (comm_one_sub_with Pminus hcomm) hsum Finset.univ
  have hlhs : commOpProd (fun i ↦ (1 - Pminus i) + Pminus i) hsum Finset.univ = 1 :=
    commOpProd_eq_one_of_eq_one _ hsum (fun i ↦ sub_add_cancel 1 (Pminus i)) Finset.univ
  rw [hlhs] at hexp
  rw [hexp, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [anovaTermProj_def, anovaSetProj_def, Finset.compl_eq_univ_sdiff]

/-- Pointwise form of the ANOVA decomposition: $x = \sum_{S \subseteq \iota} \Pi_S(x)$. -/
theorem sum_anovaTermProj_apply (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i) (x : E) :
    ∑ S : Finset ι, anovaTermProj Pminus hcomm S x = x := by
  have h := DFunLike.congr_fun (sum_anovaTermProj_eq_one Pminus hcomm) x
  simpa using h

/-- Each ANOVA projector $\Pi_S$ is self-adjoint whenever the coordinate projectors $P_{-j}$ are
self-adjoint and pairwise commute. -/
theorem isSelfAdjoint_anovaTermProj [CompleteSpace E] (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i)
    (hsa : ∀ i, IsSelfAdjoint (Pminus i)) (S : Finset ι) :
    IsSelfAdjoint (anovaTermProj Pminus hcomm S) := by
  have hsa1 : ∀ i, IsSelfAdjoint (1 - Pminus i) := fun i ↦ (IsSelfAdjoint.one _).sub (hsa i)
  have h1 := commOpProd_isSelfAdjoint (fun j ↦ 1 - Pminus j) (comm_one_sub Pminus hcomm) hsa1 S
  have h2 := commOpProd_isSelfAdjoint Pminus hcomm hsa Sᶜ
  rw [anovaTermProj_def, anovaSetProj_def, IsSelfAdjoint, star_mul, h1.star_eq, h2.star_eq]
  exact (commOpProd_mul_comm (fun j ↦ 1 - Pminus j) Pminus (comm_one_sub Pminus hcomm) hcomm
    (comm_one_sub_with Pminus hcomm) S Sᶜ).symm

/-- Each ANOVA projector $\Pi_S$ is idempotent ($\Pi_S^2 = \Pi_S$) whenever the coordinate
projectors $P_{-j}$ are commuting idempotents. -/
theorem anovaTermProj_idem (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i)
    (hidem : ∀ i, Pminus i * Pminus i = Pminus i) (S : Finset ι) :
    anovaTermProj Pminus hcomm S * anovaTermProj Pminus hcomm S =
      anovaTermProj Pminus hcomm S := by
  have hidem1 : ∀ i, (1 - Pminus i) * (1 - Pminus i) = 1 - Pminus i := fun i ↦ by
    simp [mul_sub, sub_mul, hidem i]
  rw [anovaTermProj_def, anovaSetProj_def]
  set A := commOpProd (fun j ↦ 1 - Pminus j) (comm_one_sub Pminus hcomm) S
  set B := commOpProd Pminus hcomm Sᶜ
  have hAB : A * B = B * A :=
    commOpProd_mul_comm (fun j ↦ 1 - Pminus j) Pminus (comm_one_sub Pminus hcomm) hcomm
      (comm_one_sub_with Pminus hcomm) S Sᶜ
  have hAA : A * A = A :=
    commOpProd_idem (fun j ↦ 1 - Pminus j) (comm_one_sub Pminus hcomm) hidem1 S
  have hBB : B * B = B := commOpProd_idem Pminus hcomm hidem Sᶜ
  calc
    (A * B) * (A * B) = A * ((B * A) * B) := by simp only [mul_assoc]
    _ = A * ((A * B) * B) := by rw [← hAB]
    _ = (A * A) * (B * B) := by simp only [mul_assoc]
    _ = A * B := by rw [hAA, hBB]

/-- Distinct ANOVA projectors are mutually orthogonal ($\Pi_S \Pi_{S'} = 0$ for $S \neq S'$). -/
theorem anovaTermProj_comp_of_ne (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i)
    (hidem : ∀ i, Pminus i * Pminus i = Pminus i) {S S' : Finset ι} (hne : S ≠ S') :
    anovaTermProj Pminus hcomm S * anovaTermProj Pminus hcomm S' = 0 := by
  have h0 : ∀ i, (1 - Pminus i) * Pminus i = 0 := fun i ↦ by simp [sub_mul, hidem i]
  have h1 : ∀ i, Pminus i * (1 - Pminus i) = 0 := fun i ↦ by simp [mul_sub, hidem i]
  have hnot : ¬ (S ⊆ S' ∧ S' ⊆ S) := fun h ↦ hne (Finset.Subset.antisymm h.1 h.2)
  rw [not_and_or] at hnot
  rcases hnot with h | h
  · obtain ⟨i, hiS, hiS'⟩ := Finset.not_subset.mp h
    have hiS'_c : i ∈ S'ᶜ := Finset.mem_compl.mpr hiS'
    have hkill := commOpProd_mul_eq_zero_of_mem (fun j ↦ 1 - Pminus j) Pminus
      (comm_one_sub Pminus hcomm) hcomm (comm_one_sub_with Pminus hcomm) (h0 i) hiS hiS'_c
    rw [anovaTermProj_def, anovaTermProj_def, anovaSetProj_def, anovaSetProj_def]
    set A := commOpProd (fun j ↦ 1 - Pminus j) (comm_one_sub Pminus hcomm) S
    set B := commOpProd Pminus hcomm Sᶜ
    set C := commOpProd (fun j ↦ 1 - Pminus j) (comm_one_sub Pminus hcomm) S'
    set D := commOpProd Pminus hcomm S'ᶜ
    have hBD : B * D = D * B := commOpProd_mul_comm Pminus Pminus hcomm hcomm hcomm Sᶜ S'ᶜ
    have hBC : B * C = C * B :=
      (commOpProd_mul_comm (fun j ↦ 1 - Pminus j) Pminus (comm_one_sub Pminus hcomm) hcomm
        (comm_one_sub_with Pminus hcomm) S' Sᶜ).symm
    have hCD : C * D = D * C :=
      commOpProd_mul_comm (fun j ↦ 1 - Pminus j) Pminus (comm_one_sub Pminus hcomm) hcomm
        (comm_one_sub_with Pminus hcomm) S' S'ᶜ
    calc
      (A * B) * (C * D) = A * ((B * C) * D) := by simp only [mul_assoc]
      _ = A * ((C * B) * D) := by rw [hBC]
      _ = A * (C * (D * B)) := by rw [mul_assoc, hBD]
      _ = A * ((D * C) * B) := by rw [← mul_assoc C D B, hCD]
      _ = (A * D) * (C * B) := by simp only [mul_assoc]
      _ = 0 := by rw [hkill, zero_mul]
  · obtain ⟨i, hiS', hiS⟩ := Finset.not_subset.mp h
    have hiS_c : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
    have hkill := commOpProd_mul_eq_zero_of_mem Pminus (fun j ↦ 1 - Pminus j)
      hcomm (comm_one_sub Pminus hcomm) (fun j k ↦ (comm_one_sub_with Pminus hcomm k j).symm)
      (h1 i) hiS_c hiS'
    rw [anovaTermProj_def, anovaTermProj_def, anovaSetProj_def, anovaSetProj_def]
    set A := commOpProd (fun j ↦ 1 - Pminus j) (comm_one_sub Pminus hcomm) S
    set B := commOpProd Pminus hcomm Sᶜ
    set C := commOpProd (fun j ↦ 1 - Pminus j) (comm_one_sub Pminus hcomm) S'
    set D := commOpProd Pminus hcomm S'ᶜ
    calc
      (A * B) * (C * D) = A * ((B * C) * D) := by simp only [mul_assoc]
      _ = 0 := by rw [hkill, zero_mul, mul_zero]

/-- **Inclusion-exclusion expansion of ANOVA projectors** (`\label{AltANOVA}`, second identity):
$\Pi_S = \sum_{R \subseteq S} (-1)^{|S| - |R|} P_R$. -/
theorem anovaTermProj_eq_alt_sum (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i)
    (hidem : ∀ i, Pminus i * Pminus i = Pminus i) (S : Finset ι) :
    anovaTermProj Pminus hcomm S =
      ∑ R ∈ S.powerset, ((-1 : 𝕜) ^ (S.card - R.card)) • anovaSetProj Pminus hcomm R := by
  have h1c : ∀ i j : ι, (1 : E →L[𝕜] E) * 1 = 1 * 1 := fun _ _ ↦ rfl
  have h1n : ∀ i j : ι, (1 : E →L[𝕜] E) * (-Pminus j) = (-Pminus j) * 1 := fun _ _ ↦ by simp
  have hSum : ∀ i j, ((1 : E →L[𝕜] E) + (-Pminus i)) * (1 + (-Pminus j)) =
      (1 + (-Pminus j)) * (1 + (-Pminus i)) := fun i j ↦ by
    simpa [sub_eq_add_neg] using comm_one_sub Pminus hcomm i j
  have hfun : (fun j ↦ (1 : E →L[𝕜] E) - Pminus j) = fun j ↦ (1 : E →L[𝕜] E) + (-Pminus j) := by
    ext j x; simp [sub_eq_add_neg]
  have hexp : commOpProd (fun j ↦ 1 - Pminus j) (comm_one_sub Pminus hcomm) S =
      ∑ R ∈ S.powerset,
        commOpProd (fun _ ↦ (1 : E →L[𝕜] E)) h1c R *
          commOpProd (fun j ↦ -Pminus j) (comm_neg Pminus hcomm) (S \ R) := by
    have hEq : commOpProd (fun j ↦ 1 - Pminus j) (comm_one_sub Pminus hcomm) S =
        commOpProd (fun j ↦ (1 : E →L[𝕜] E) + (-Pminus j)) hSum S := by
      simp_rw [commOpProd_def, hfun]
    rw [hEq]
    exact commOpProd_add_expansion (fun _ ↦ (1 : E →L[𝕜] E)) (fun j ↦ -Pminus j) h1c
      (comm_neg Pminus hcomm) h1n hSum S
  have hone : ∀ R : Finset ι, commOpProd (fun _ ↦ (1 : E →L[𝕜] E)) h1c R = 1 := fun R ↦
    commOpProd_eq_one_of_eq_one _ h1c (fun _ ↦ rfl) R
  have hneg : ∀ T : Finset ι,
      commOpProd (fun j ↦ -Pminus j) (comm_neg Pminus hcomm) T =
        ((-1 : 𝕜) ^ T.card) • commOpProd Pminus hcomm T := fun T ↦ by
    induction T using Finset.induction with
    | empty => simp
    | @insert a T ha ih =>
      rw [commOpProd_insert _ (comm_neg Pminus hcomm) ha, commOpProd_insert _ hcomm ha, ih,
        Finset.card_insert_of_notMem ha, pow_succ, neg_mul, mul_smul_comm, ← neg_smul]
      congr 1
      ring
  rw [anovaTermProj_def, hexp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hRS : R ⊆ S := Finset.mem_powerset.mp hR
  rw [hone R, one_mul, hneg (S \ R), smul_mul_assoc, Finset.card_sdiff_of_subset hRS,
    anovaSetProj_def, anovaSetProj_def,
    commOpProd_mul_commOpProd_eq_union Pminus hcomm hidem]
  congr 2
  ext i
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
  tauto

/-- **Traditional recursive ANOVA relation** (`\label{TradANOVA}`):
$P_S = \sum_{R \subseteq S} \Pi_R$. -/
theorem anovaSetProj_eq_sum_anovaTermProj (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i)
    (hidem : ∀ i, Pminus i * Pminus i = Pminus i) (S : Finset ι) :
    anovaSetProj Pminus hcomm S = ∑ R ∈ S.powerset, anovaTermProj Pminus hcomm R := by
  have hSum : ∀ i j, ((1 - Pminus i) + Pminus i) * ((1 - Pminus j) + Pminus j) =
      ((1 - Pminus j) + Pminus j) * ((1 - Pminus i) + Pminus i) := fun i j ↦ by simp
  have hexp := commOpProd_add_expansion (fun j ↦ 1 - Pminus j) Pminus
    (comm_one_sub Pminus hcomm) hcomm (comm_one_sub_with Pminus hcomm) hSum S
  have hlhs : commOpProd (fun i ↦ (1 - Pminus i) + Pminus i) hSum S = 1 :=
    commOpProd_eq_one_of_eq_one _ hSum (fun i ↦ sub_add_cancel 1 (Pminus i)) S
  have hmul : anovaSetProj Pminus hcomm S =
      commOpProd (fun i ↦ (1 - Pminus i) + Pminus i) hSum S * anovaSetProj Pminus hcomm S := by
    rw [hlhs, one_mul]
  rw [hmul, hexp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hRS : R ⊆ S := Finset.mem_powerset.mp hR
  rw [anovaTermProj_def, anovaSetProj_def, anovaSetProj_def, mul_assoc,
    commOpProd_mul_commOpProd_eq_union Pminus hcomm hidem]
  congr 2
  ext i
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
  tauto

/-- Recursive characterization `\label{TradANOVA}`: $\Pi_S = P_S - \sum_{R \subsetneq S} \Pi_R$. -/
theorem anovaTermProj_rec (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i)
    (hidem : ∀ i, Pminus i * Pminus i = Pminus i) (S : Finset ι) :
    anovaTermProj Pminus hcomm S =
      anovaSetProj Pminus hcomm S -
        ∑ R ∈ S.ssubsets, anovaTermProj Pminus hcomm R := by
  have h := anovaSetProj_eq_sum_anovaTermProj Pminus hcomm hidem S
  have hsplit : S.powerset = insert S S.ssubsets := by
    ext R
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_ssubsets]
    constructor
    · intro hRS
      rcases eq_or_ne R S with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hRS, hne⟩)
    · rintro (rfl | hss)
      · exact Finset.Subset.rfl
      · exact hss.subset
  have hnotmem : S ∉ S.ssubsets := by simp
  rw [hsplit, Finset.sum_insert hnotmem] at h
  exact eq_sub_of_add_eq h.symm

/-- The order-$s$ truncation operator $\Pi_{\le s}$ is self-adjoint. -/
theorem isSelfAdjoint_anovaTruncProj [CompleteSpace E] (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i)
    (hsa : ∀ i, IsSelfAdjoint (Pminus i)) (s : ℕ) :
    IsSelfAdjoint (anovaTruncProj Pminus hcomm s) := by
  rw [anovaTruncProj_def, IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun S _ ↦ (isSelfAdjoint_anovaTermProj Pminus hcomm hsa S).star_eq

/-- The order-$s$ truncation operator $\Pi_{\le s}$ is idempotent. -/
theorem anovaTruncProj_idem (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i)
    (hidem : ∀ i, Pminus i * Pminus i = Pminus i) (s : ℕ) :
    anovaTruncProj Pminus hcomm s * anovaTruncProj Pminus hcomm s =
      anovaTruncProj Pminus hcomm s := by
  rw [anovaTruncProj_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single S]
  · exact anovaTermProj_idem Pminus hcomm hidem S
  · intro S' _ hne
    exact anovaTermProj_comp_of_ne Pminus hcomm hidem hne.symm
  · intro hnot
    exact absurd hS hnot

/-- The order-$s$ ANOVA truncation operator equals the orthogonal projection onto `anovaSpace`. -/
theorem anovaTruncProj_eq_starProjection [CompleteSpace E] (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i)
    (hsa : ∀ i, IsSelfAdjoint (Pminus i))
    (hidem : ∀ i, Pminus i * Pminus i = Pminus i) (s : ℕ)
    [(anovaSpace Pminus hcomm s).HasOrthogonalProjection] :
    anovaTruncProj Pminus hcomm s = (anovaSpace Pminus hcomm s).starProjection := by
  ext x
  have hidem' := anovaTruncProj_idem Pminus hcomm hidem s
  have hsa' := isSelfAdjoint_anovaTruncProj Pminus hcomm hsa s
  set P := anovaTruncProj Pminus hcomm s
  have hmem : P x ∈ anovaSpace Pminus hcomm s := ⟨x, rfl⟩
  have horth : x - P x ∈ (anovaSpace Pminus hcomm s)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, rfl⟩
    change ⟪P y, x - P x⟫_𝕜 = 0
    have hinner : ⟪P y, x - P x⟫_𝕜 = ⟪y, P (x - P x)⟫_𝕜 := by
      have hadj := ContinuousLinearMap.adjoint_inner_right P y (x - P x)
      rw [show ContinuousLinearMap.adjoint P = P from hsa'.star_eq] at hadj
      exact hadj.symm
    have hzero : P (x - P x) = 0 := by
      rw [map_sub]
      have hsq : P (P x) = P x := DFunLike.congr_fun hidem' x
      rw [hsq, sub_self]
    rw [hinner, hzero, inner_zero_right]
  have h1 : (anovaSpace Pminus hcomm s).starProjection (P x) = P x :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have h2 : (anovaSpace Pminus hcomm s).starProjection (x - P x) = 0 := by
    rw [Submodule.starProjection_apply,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal horth,
      ZeroMemClass.coe_zero]
  have hproj : (anovaSpace Pminus hcomm s).starProjection x = P x := by
    calc
      (anovaSpace Pminus hcomm s).starProjection x
          = (anovaSpace Pminus hcomm s).starProjection (P x + (x - P x)) := by abel_nf
      _ = (anovaSpace Pminus hcomm s).starProjection (P x) +
            (anovaSpace Pminus hcomm s).starProjection (x - P x) := map_add _ _ _
      _ = P x := by rw [h1, h2, add_zero]
  exact hproj.symm

/-- Pairwise orthogonality of ANOVA terms $\langle \Pi_S x, \Pi_{S'} y \rangle = 0$ for
$S \neq S'$. -/
theorem inner_anovaTermProj_eq_zero_of_ne [CompleteSpace E] (Pminus : ι → E →L[𝕜] E)
    (hcomm : ∀ i j, Pminus i * Pminus j = Pminus j * Pminus i)
    (hsa : ∀ i, IsSelfAdjoint (Pminus i))
    (hidem : ∀ i, Pminus i * Pminus i = Pminus i) {S S' : Finset ι} (hne : S ≠ S') (x y : E) :
    ⟪anovaTermProj Pminus hcomm S x, anovaTermProj Pminus hcomm S' y⟫_𝕜 = 0 := by
  have hadj := ContinuousLinearMap.adjoint_inner_right (anovaTermProj Pminus hcomm S) x
    (anovaTermProj Pminus hcomm S' y)
  rw [show ContinuousLinearMap.adjoint (anovaTermProj Pminus hcomm S) =
      anovaTermProj Pminus hcomm S from (isSelfAdjoint_anovaTermProj Pminus hcomm hsa S).star_eq]
    at hadj
  rw [← hadj]
  have hcomp : anovaTermProj Pminus hcomm S (anovaTermProj Pminus hcomm S' y) = 0 := by
    have h := DFunLike.congr_fun (anovaTermProj_comp_of_ne Pminus hcomm hidem hne) y
    simpa using h
  rw [hcomp, inner_zero_right]

end CommutingProjectors

/-! ### 3. Finite Tensor Space and Coordinate-Averaging Projectors -/

section TensorAnova

variable {d : ℕ}

/-- Multi-index type $\prod_{j=1}^d \mathbb{Z}/n_j\mathbb{Z}$ for $d$-way tensors with mode
dimensions `n : Fin d → ℕ`. -/
abbrev TensorIdx (n : Fin d → ℕ) : Type := ∀ j : Fin d, ZMod (n j)

/-- Hilbert space $\mathbb{K}^{n_1 \times \cdots \times n_d}$ of $d$-way tensors equipped with the
Frobenius (Euclidean) inner product. -/
abbrev TensorSpace (𝕜 : Type*) (n : Fin d → ℕ) : Type _ :=
  EuclideanSpace 𝕜 (TensorIdx n)

/-- Coordinate-averaging operator $P_{-\ell}$ on $\mathbb{K}^{n_1 \times \cdots \times n_d}$ that
averages out the $\ell$-th tensor mode. -/
noncomputable def tensorCoordAvg (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (l : Fin d) : TensorSpace 𝕜 n →L[𝕜] TensorSpace 𝕜 n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X : TensorSpace 𝕜 n ↦ WithLp.toLp 2 fun i : TensorIdx n ↦
        ((n l : 𝕜)⁻¹) * ∑ k : ZMod (n l), X (Function.update i l k)
      map_add' := fun X Y ↦ by
        ext i
        change ((n l : 𝕜)⁻¹) * ∑ k : ZMod (n l), (X (Function.update i l k) +
            Y (Function.update i l k)) =
          ((n l : 𝕜)⁻¹) * (∑ k : ZMod (n l), X (Function.update i l k)) +
            ((n l : 𝕜)⁻¹) * (∑ k : ZMod (n l), Y (Function.update i l k))
        rw [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c X ↦ by
        ext i
        change ((n l : 𝕜)⁻¹) * ∑ k : ZMod (n l), (c * X (Function.update i l k)) =
          c * (((n l : 𝕜)⁻¹) * ∑ k : ZMod (n l), X (Function.update i l k))
        rw [← Finset.mul_sum]
        ring }

/-- Pointwise evaluation formula for `tensorCoordAvg`. -/
@[simp, grind =]
theorem tensorCoordAvg_apply (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (l : Fin d) (X : TensorSpace 𝕜 n) (i : TensorIdx n) :
    tensorCoordAvg 𝕜 n l X i = ((n l : 𝕜)⁻¹) * ∑ k : ZMod (n l), X (Function.update i l k) := by
  unfold tensorCoordAvg; rfl

/-- Coordinate-averaging projectors pairwise commute:
$P_{-\ell_1} P_{-\ell_2} = P_{-\ell_2} P_{-\ell_1}$. -/
theorem tensorCoordAvg_comm (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (l₁ l₂ : Fin d) :
    tensorCoordAvg 𝕜 n l₁ * tensorCoordAvg 𝕜 n l₂ =
      tensorCoordAvg 𝕜 n l₂ * tensorCoordAvg 𝕜 n l₁ := by
  ext X i
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, tensorCoordAvg_apply]
  by_cases h : l₁ = l₂
  · subst h; rfl
  · simp_rw [← Finset.mul_sum]
    rw [← mul_assoc, ← mul_assoc, mul_comm ((n l₁ : 𝕜)⁻¹) ((n l₂ : 𝕜)⁻¹), mul_assoc, mul_assoc]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Function.update_comm h]

/-- Each coordinate-averaging projector $P_{-\ell}$ is idempotent. -/
theorem tensorCoordAvg_idem (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (l : Fin d) :
    tensorCoordAvg 𝕜 n l * tensorCoordAvg 𝕜 n l = tensorCoordAvg 𝕜 n l := by
  have hne : (n l : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (n l))
  ext X i
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, tensorCoordAvg_apply]
  simp_rw [Function.update_idem]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hne, one_mul]

/-- Each coordinate-averaging projector $P_{-\ell}$ is self-adjoint with respect to the Frobenius
inner product on `TensorSpace 𝕜 n`. -/
theorem isSelfAdjoint_tensorCoordAvg (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (l : Fin d) :
    IsSelfAdjoint (tensorCoordAvg 𝕜 n l) := by
  change ContinuousLinearMap.adjoint (tensorCoordAvg 𝕜 n l) = tensorCoordAvg 𝕜 n l
  refine ContinuousLinearMap.ext fun X ↦ ext_inner_right 𝕜 fun Y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, tensorCoordAvg_apply, RCLike.inner_apply]
  have hconj_inv : (starRingEnd 𝕜) ((n l : 𝕜)⁻¹) = (n l : 𝕜)⁻¹ := by simp
  have hlhs : ∑ i : TensorIdx n,
      Y i * (starRingEnd 𝕜) (((n l : 𝕜)⁻¹) * ∑ k : ZMod (n l), X (Function.update i l k)) =
      ((n l : 𝕜)⁻¹) * ∑ i : TensorIdx n, ∑ k : ZMod (n l),
        Y i * (starRingEnd 𝕜) (X (Function.update i l k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hconj_inv, map_sum, ← mul_assoc, mul_comm (Y i), mul_assoc, Finset.mul_sum]
  have hrhs : ∑ i : TensorIdx n,
      (((n l : 𝕜)⁻¹) * ∑ k : ZMod (n l), Y (Function.update i l k)) * (starRingEnd 𝕜) (X i) =
      ((n l : 𝕜)⁻¹) * ∑ i : TensorIdx n, ∑ k : ZMod (n l),
        Y (Function.update i l k) * (starRingEnd 𝕜) (X i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul]
  rw [hlhs, hrhs]
  congr 1
  let e : TensorIdx n × ZMod (n l) ≃ TensorIdx n × ZMod (n l) :=
    { toFun := fun p ↦ (Function.update p.1 l p.2, p.1 l)
      invFun := fun p ↦ (Function.update p.1 l p.2, p.1 l)
      left_inv := fun ⟨i, k⟩ ↦ by
        ext j
        · by_cases hj : j = l
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        · simp
      right_inv := fun ⟨i, k⟩ ↦ by
        ext j
        · by_cases hj : j = l
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        · simp }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e _ _ fun ⟨i, k⟩ ↦ by
    dsimp [e]
    have h1 : Function.update (Function.update i l k) l (i l) = i := by
      ext j
      by_cases hj : j = l
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    rw [h1]).symm

/-- Subset averaging projector $P_S$ on `TensorSpace 𝕜 n`. -/
noncomputable def tensorAnovaSetProj (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (S : Finset (Fin d)) : TensorSpace 𝕜 n →L[𝕜] TensorSpace 𝕜 n :=
  anovaSetProj (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) S

/-- Defining equation for `tensorAnovaSetProj`. -/
theorem tensorAnovaSetProj_def (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (S : Finset (Fin d)) :
    tensorAnovaSetProj 𝕜 n S =
      anovaSetProj (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) S := by
  unfold tensorAnovaSetProj; rfl

/-- Tensor ANOVA component projector $\Pi_S$ on `TensorSpace 𝕜 n`. -/
noncomputable def tensorAnovaTermProj (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (S : Finset (Fin d)) : TensorSpace 𝕜 n →L[𝕜] TensorSpace 𝕜 n :=
  anovaTermProj (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) S

/-- Defining equation for `tensorAnovaTermProj`. -/
theorem tensorAnovaTermProj_def (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (S : Finset (Fin d)) :
    tensorAnovaTermProj 𝕜 n S =
      anovaTermProj (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) S := by
  unfold tensorAnovaTermProj; rfl

/-- Tensor order-$s$ truncated ANOVA projector $\Pi_{\le s}$ on `TensorSpace 𝕜 n`. -/
noncomputable def tensorAnovaTruncProj (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (s : ℕ) : TensorSpace 𝕜 n →L[𝕜] TensorSpace 𝕜 n :=
  anovaTruncProj (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) s

/-- Defining equation for `tensorAnovaTruncProj`. -/
theorem tensorAnovaTruncProj_def (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (s : ℕ) :
    tensorAnovaTruncProj 𝕜 n s =
      anovaTruncProj (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) s := by
  unfold tensorAnovaTruncProj; rfl

/-- Tensor order-$s$ ANOVA approximation space $V_s = \mathrm{range}(\Pi_{\le s})$. -/
noncomputable def tensorAnovaSpace (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (s : ℕ) : Submodule 𝕜 (TensorSpace 𝕜 n) :=
  anovaSpace (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) s

/-- Defining equation for `tensorAnovaSpace`. -/
theorem tensorAnovaSpace_def (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (s : ℕ) :
    tensorAnovaSpace 𝕜 n s =
      anovaSpace (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) s := by
  unfold tensorAnovaSpace; rfl

/-- On finite tensors, `tensorAnovaTruncProj 𝕜 n s` equals the orthogonal projection onto
`tensorAnovaSpace 𝕜 n s`. -/
theorem tensorAnovaTruncProj_eq_starProjection (𝕜 : Type*) [RCLike 𝕜] (n : Fin d → ℕ)
    [∀ j, NeZero (n j)] (s : ℕ) :
    tensorAnovaTruncProj 𝕜 n s = (tensorAnovaSpace 𝕜 n s).starProjection := by
  rw [tensorAnovaTruncProj_def, tensorAnovaSpace_def]
  exact anovaTruncProj_eq_starProjection (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n)
    (isSelfAdjoint_tensorCoordAvg 𝕜 n) (tensorCoordAvg_idem 𝕜 n) s

end TensorAnova

/-! ### 4. Naive Recursive ANOVA Cost Recurrence and Lower Bound (Section 2.3) -/

section RecursiveCost

/-- Recursive operation count $c_s$ for naively computing $\Pi_S(X)$ ($|S| = s$) on an
$n \times \cdots \times n$ $d$-way tensor via `\eqref{TradANOVA}`:
$c_0 = n^d$ and $c_s = n^d + \sum_{r=0}^{s-1} \binom{s}{r} c_r$. -/
def naiveAnovaCost (d n : ℕ) : ℕ → ℕ
  | 0 => n ^ d
  | s + 1 =>
    n ^ d + ∑ r : Fin (s + 1), (s + 1).choose r.1 * naiveAnovaCost d n r.1
termination_by s => s
decreasing_by exact r.isLt

@[simp]
theorem naiveAnovaCost_zero (d n : ℕ) : naiveAnovaCost d n 0 = n ^ d := by
  rw [naiveAnovaCost]

theorem naiveAnovaCost_succ (d n s : ℕ) :
    naiveAnovaCost d n (s + 1) =
      n ^ d + ∑ r ∈ Finset.range (s + 1), (s + 1).choose r * naiveAnovaCost d n r := by
  rw [naiveAnovaCost]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun r ↦ (s + 1).choose r * naiveAnovaCost d n r) (s + 1)

private theorem summable_pow_div_two_pow (s : ℕ) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ s / (2 : ℝ) ^ k := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ s / (4 / 3 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt s (by norm_num : (1 : ℝ) < 4 / 3)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ s / (4 / 3 : ℝ) ^ k ≤ 1 :=
    hlim.eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)).comp_injective
      (add_left_injective K))
  have hk : ((k + K : ℕ) : ℝ) ^ s / (4 / 3 : ℝ) ^ (k + K) ≤ 1 := hK (k + K) (Nat.le_add_left K k)
  have hpos : (0 : ℝ) < (4 / 3 : ℝ) ^ (k + K) := by positivity
  have hbound : ((k + K : ℕ) : ℝ) ^ s ≤ (4 / 3 : ℝ) ^ (k + K) := (div_le_one hpos).mp hk
  calc
    ((k + K : ℕ) : ℝ) ^ s / (2 : ℝ) ^ (k + K)
        ≤ (4 / 3 : ℝ) ^ (k + K) / (2 : ℝ) ^ (k + K) := by gcongr
    _ = (2 / 3 : ℝ) ^ (k + K) := by rw [← div_pow]; norm_num

private theorem tsum_pow_div_two_pow_zero :
    (∑' k : ℕ, (k : ℝ) ^ 0 / (2 : ℝ) ^ k) = 2 := by
  have h : (fun k : ℕ ↦ (k : ℝ) ^ 0 / (2 : ℝ) ^ k) = fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k := by
    ext k; simp
  rw [h]
  exact hasSum_geometric_two.tsum_eq

private theorem tsum_pow_div_two_pow_succ (s : ℕ) :
    (∑' k : ℕ, (k : ℝ) ^ (s + 1) / (2 : ℝ) ^ k) =
      ∑ r ∈ Finset.range (s + 1),
        ((s + 1).choose r : ℝ) * (∑' k : ℕ, (k : ℝ) ^ r / (2 : ℝ) ^ k) := by
  have hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ (s + 1) / (2 : ℝ) ^ k :=
    summable_pow_div_two_pow (s + 1)
  have hstep : (∑' k : ℕ, (k : ℝ) ^ (s + 1) / (2 : ℝ) ^ k) =
      (1 / 2 : ℝ) * ∑ r ∈ Finset.range (s + 2),
        ((s + 1).choose r : ℝ) * (∑' k : ℕ, (k : ℝ) ^ r / (2 : ℝ) ^ k) := by
    conv_lhs => rw [hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero s), pow_zero, zero_div, zero_add]
    have hfun : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (s + 1) / (2 : ℝ) ^ (k + 1)) =
        fun k : ℕ ↦ (1 / 2 : ℝ) *
          ∑ r ∈ Finset.range (s + 2), ((s + 1).choose r : ℝ) * ((k : ℝ) ^ r / (2 : ℝ) ^ k) := by
      ext k
      rw [Nat.cast_add, Nat.cast_one, add_pow, pow_succ', Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [one_pow, mul_one]
      ring
    rw [hfun, tsum_mul_left, Summable.tsum_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun r _ ↦ tsum_mul_left
    · intro r _
      exact (summable_pow_div_two_pow r).mul_left _
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hstep
  linarith

/-- Closed-form series solution for the naive recursive ANOVA operation count (Section 2.3):
for every $s \ge 1$, $c_s = n^d \sum_{k=0}^\infty k^s / 2^k$. -/
theorem naiveAnovaCost_eq_tsum (d n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (naiveAnovaCost d n s : ℝ) = (n : ℝ) ^ d * ∑' k : ℕ, (k : ℝ) ^ s / (2 : ℝ) ^ k := by
  induction s using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hs)
    rw [naiveAnovaCost_succ, Nat.cast_add, Nat.cast_pow, Nat.cast_sum, tsum_pow_div_two_pow_succ]
    have hsplit : Finset.range (s' + 1) = insert 0 ((Finset.range (s' + 1)).erase 0) :=
      (Finset.insert_erase (Finset.mem_range.mpr (Nat.succ_pos s'))).symm
    have hnot : (0 : ℕ) ∉ (Finset.range (s' + 1)).erase 0 := Finset.notMem_erase 0 _
    rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot, Nat.choose_zero_right,
      Nat.cast_one, one_mul, naiveAnovaCost_zero, Nat.cast_pow, tsum_pow_div_two_pow_zero]
    have hrest :
        ∑ r ∈ (Finset.range (s' + 1)).erase 0,
            ((s' + 1).choose r : ℝ) * (naiveAnovaCost d n r : ℝ) =
          (n : ℝ) ^ d * ∑ r ∈ (Finset.range (s' + 1)).erase 0,
            ((s' + 1).choose r : ℝ) * ∑' k : ℕ, (k : ℝ) ^ r / (2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
      have hrm : r < s' + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hr).2
      rw [ih r hrm (Nat.pos_of_ne_zero hr0)]
      ring
    simp only [Nat.cast_mul]
    rw [hrest]
    ring

private theorem summable_choose_div_two_pow (s : ℕ) :
    Summable fun k : ℕ ↦ (k.choose s : ℝ) / (2 : ℝ) ^ k := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (summable_pow_div_two_pow s)
  gcongr
  exact_mod_cast Nat.choose_le_pow k s

/-- Binomial-series identity $\sum_{k=0}^\infty \binom{k}{s} 2^{-k} = 2$ for every
$s \in \mathbb{N}$ (Section 2.3). -/
theorem tsum_choose_div_two_pow (s : ℕ) :
    (∑' k : ℕ, (k.choose s : ℝ) / (2 : ℝ) ^ k) = 2 := by
  induction s with
  | zero =>
    have h : (fun k : ℕ ↦ (k.choose 0 : ℝ) / (2 : ℝ) ^ k) = fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k := by
      ext k; simp
    rw [h]
    exact hasSum_geometric_two.tsum_eq
  | succ s ih =>
    have hsum := summable_choose_div_two_pow (s + 1)
    have hstep : (∑' k : ℕ, (k.choose (s + 1) : ℝ) / (2 : ℝ) ^ k) =
        (1 / 2 : ℝ) * (∑' k : ℕ, (k.choose s : ℝ) / (2 : ℝ) ^ k) +
          (1 / 2 : ℝ) * (∑' k : ℕ, (k.choose (s + 1) : ℝ) / (2 : ℝ) ^ k) := by
      conv_lhs => rw [hsum.tsum_eq_zero_add]
      simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_div, zero_add]
      have hfun : (fun k : ℕ ↦ ((k + 1).choose (s + 1) : ℝ) / (2 : ℝ) ^ (k + 1)) =
          fun k : ℕ ↦ (1 / 2 : ℝ) * ((k.choose s : ℝ) / (2 : ℝ) ^ k) +
            (1 / 2 : ℝ) * ((k.choose (s + 1) : ℝ) / (2 : ℝ) ^ k) := by
        ext k
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ']
        ring
      rw [hfun, ((summable_choose_div_two_pow s).mul_left _).tsum_add
        ((summable_choose_div_two_pow (s + 1)).mul_left _), tsum_mul_left, tsum_mul_left]
    linarith

/-- Lower bound on the naive recursive ANOVA cost (Section 2.3): for every $s \ge 1$,
$2 s! n^d \le c_s$. -/
theorem two_mul_factorial_mul_pow_le_naiveAnovaCost (d n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    2 * (s.factorial : ℝ) * (n : ℝ) ^ d ≤ (naiveAnovaCost d n s : ℝ) := by
  rw [naiveAnovaCost_eq_tsum d n hs]
  have hle : 2 * (s.factorial : ℝ) ≤ ∑' k : ℕ, (k : ℝ) ^ s / (2 : ℝ) ^ k := by
    have h1 : 2 * (s.factorial : ℝ) =
        ∑' k : ℕ, (s.factorial : ℝ) * ((k.choose s : ℝ) / (2 : ℝ) ^ k) := by
      rw [tsum_mul_left, tsum_choose_div_two_pow, mul_comm]
    rw [h1]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_choose_div_two_pow s).mul_left _)
      (summable_pow_div_two_pow s)
    rw [← mul_div_assoc]
    gcongr
    have hdesc : s.factorial * k.choose s ≤ k ^ s := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow k s
    exact_mod_cast hdesc
  calc
    2 * (s.factorial : ℝ) * (n : ℝ) ^ d
        = (n : ℝ) ^ d * (2 * (s.factorial : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ d * ∑' k : ℕ, (k : ℝ) ^ s / (2 : ℝ) ^ k := by gcongr

end RecursiveCost

end Papers.arxiv_2609_38749
