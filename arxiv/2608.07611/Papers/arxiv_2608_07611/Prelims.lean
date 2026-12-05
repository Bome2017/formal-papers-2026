module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Two-Cut Coherence of
   Quintic Forms: Lifting Separations and Second-Derivative Completeness", arXiv:2608.07611,
   https://arxiv.org/abs/2608.07611. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07611.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Endpoint-Subspace Formulation, Linear Spaces of Slice Rank, and Nonvanishing of `Δ_2`

This module formalizes the algebraic preliminary propositions from §2 of Karthik Sheshadri,
*Two-Cut Coherence of Quintic Forms: Lifting Separations and Second-Derivative Completeness*
(`arXiv:2608.07611`):

## Main results

* `Papers.arxiv_2608_07611.oneCutComplexity_eq_min_finrank_subspace`,
  `twoCutComplexity_eq_min_max_finrank_subspace`,
  `max_oneCutComplexity_le_twoCutComplexity`: endpoint-subspace characterization of `C_k` and
  `C_{k,ℓ}` and the local lower bound `C_{k,ℓ}(f) ≥ max(C_k(f), C_ℓ(f))`
  (`Proposition 2.2`, `prop:endpoint-subspace`, `eq:one-subspace`, `eq:two-subspace`,
  `eq:local-lower`, `main.tex:241-259`).
* `Papers.arxiv_2608_07611.sliceRank_eq_min_codim_vanishingSubspace`: polynomial slice rank
  `C_1(g)` equals the minimum codimension of a linear subspace `W ≤ V` on which `g` vanishes
  identically (`Proposition 2.3`, part 1, `prop:slice-geometry`, `main.tex:263-273`).
* `Papers.arxiv_2608_07611.one_le_secondDerivSliceMax`: every nonzero quintic in characteristic
  zero satisfies `Δ_2(f) ≥ 1` (`Lemma 2.4`, `lem:Delta-positive`, `main.tex:283-289`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07611

open MvPolynomial

/-! ### Rectangular-to-square padding helper -/

section RectPadding

variable {σ F : Type*} [CommSemiring F]

private lemma sum_fin_pad {M : Type*} [AddCommMonoid M] {r R : ℕ} (h : r ≤ R)
    (g : Fin r → M) :
    ∑ i : Fin R, (if hi : i.1 < r then g ⟨i.1, hi⟩ else 0) = ∑ i : Fin r, g i := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin r, (if hi : (Fin.castAdd c i).1 < r then g ⟨(Fin.castAdd c i).1, hi⟩ else 0) =
      ∑ i : Fin r, g i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have h2 : ∑ j : Fin c,
      (if hj : (Fin.natAdd r j).1 < r then g ⟨(Fin.natAdd r j).1, hj⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp
  rw [h1, h2, add_zero]

/-- Any rectangular three-block factorization of left width `rL` and right width `rR` yields a
square two-cut representation of width `max rL rR`. -/
theorem hasTwoCutWidth_of_rect {k l d rL rR : ℕ}
    (p : Fin rL → MvPolynomial σ F)
    (m : Fin rL → Fin rR → MvPolynomial σ F)
    (q : Fin rR → MvPolynomial σ F)
    (hp : ∀ i, (p i).IsHomogeneous k)
    (hm : ∀ i j, (m i j).IsHomogeneous (l - k))
    (hq : ∀ j, (q j).IsHomogeneous (d - l)) :
    HasTwoCutWidth k l d (∑ i, ∑ j, p i * m i j * q j) (max rL rR) := by
  rw [hasTwoCutWidth_iff]
  set R := max rL rR
  let p' : Fin R → MvPolynomial σ F := fun i ↦ if hi : i.1 < rL then p ⟨i.1, hi⟩ else 0
  let q' : Fin R → MvPolynomial σ F := fun j ↦ if hj : j.1 < rR then q ⟨j.1, hj⟩ else 0
  let m' : Fin R → Fin R → MvPolynomial σ F := fun i j ↦
    if hi : i.1 < rL then if hj : j.1 < rR then m ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
  refine ⟨p', m', q', ?_, ?_, ?_, ?_⟩
  · intro i; simp only [p']; split_ifs; exacts [hp _, isHomogeneous_zero σ F k]
  · intro i j
    simp only [m']
    split_ifs
    · exact hm _ _
    · exact isHomogeneous_zero σ F (l - k)
    · exact isHomogeneous_zero σ F (l - k)
  · intro j; simp only [q']; split_ifs; exacts [hq _, isHomogeneous_zero σ F (d - l)]
  · symm
    have hinner : ∀ i : Fin R,
        ∑ j : Fin R, p' i * m' i j * q' j =
          if hi : i.1 < rL then ∑ j : Fin rR, p ⟨i.1, hi⟩ * m ⟨i.1, hi⟩ j * q j else 0 := by
      intro i
      by_cases hi : i.1 < rL
      · simp only [hi, ↓reduceDIte]
        have hterm : ∀ j : Fin R, p' i * m' i j * q' j =
            if hj : j.1 < rR then p ⟨i.1, hi⟩ * m ⟨i.1, hi⟩ ⟨j.1, hj⟩ * q ⟨j.1, hj⟩ else 0 := by
          intro j
          simp only [p', m', q', hi, ↓reduceDIte]
          split_ifs <;> simp
        simp_rw [hterm]
        exact sum_fin_pad (le_max_right rL rR) (fun j ↦ p ⟨i.1, hi⟩ * m ⟨i.1, hi⟩ j * q j)
      · simp only [hi, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [p', hi]
    simp_rw [hinner]
    exact sum_fin_pad (le_max_left rL rR) (fun i ↦ ∑ j : Fin rR, p i * m i j * q j)

end RectPadding

/-! ### Proposition 2.2: Endpoint-subspace formulation -/

section EndpointSubspace

variable {σ F : Type*} [Field F]

/-- The subspace `P · R_{d - k} ⊆ R` spanned by products `p * q` with `p ∈ P` and `q ∈ R_{d - k}`
(`eq:one-subspace`, `main.tex:244-245`). -/
def oneCutEndpointSpan (k d : ℕ) (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k)) :
    Submodule F (MvPolynomial σ F) :=
  Submodule.span F
    {x : MvPolynomial σ F |
      ∃ p ∈ P, ∃ q : MvPolynomial.homogeneousSubmodule σ F (d - k), x = p.1 * q.1}

/-- The subspace `P · R_{l - k} · Q ⊆ R` spanned by three-factor products `p * m * q` with
`p ∈ P`, `m ∈ R_{l - k}`, and `q ∈ Q` (`eq:two-subspace`, `main.tex:247-249`). -/
def twoCutEndpointSpan (k l d : ℕ)
    (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
    (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))) :
    Submodule F (MvPolynomial σ F) :=
  Submodule.span F
    {x : MvPolynomial σ F |
      ∃ p ∈ P, ∃ m : MvPolynomial.homogeneousSubmodule σ F (l - k),
        ∃ q ∈ Q, x = p.1 * m.1 * q.1}

/-- Semantic span characterization of `oneCutEndpointSpan`. -/
theorem oneCutEndpointSpan_eq_span (k d : ℕ)
    (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k)) :
    oneCutEndpointSpan k d P =
      Submodule.span F
        {x : MvPolynomial σ F |
          ∃ p ∈ P, ∃ q : MvPolynomial.homogeneousSubmodule σ F (d - k), x = p.1 * q.1} := by
  rfl

/-- Every product `p * q` with `p ∈ P` and `q ∈ R_{d - k}` lies in `oneCutEndpointSpan k d P`. -/
theorem mul_mem_oneCutEndpointSpan {k d : ℕ}
    {P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k)}
    {p : MvPolynomial.homogeneousSubmodule σ F k} (hp : p ∈ P)
    (q : MvPolynomial.homogeneousSubmodule σ F (d - k)) :
    p.1 * q.1 ∈ oneCutEndpointSpan k d P :=
  Submodule.subset_span ⟨p, hp, q, rfl⟩

/-- Semantic span characterization of `twoCutEndpointSpan`. -/
theorem twoCutEndpointSpan_eq_span (k l d : ℕ)
    (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
    (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))) :
    twoCutEndpointSpan k l d P Q =
      Submodule.span F
        {x : MvPolynomial σ F |
          ∃ p ∈ P, ∃ m : MvPolynomial.homogeneousSubmodule σ F (l - k),
            ∃ q ∈ Q, x = p.1 * m.1 * q.1} := by
  rfl

/-- Every three-factor product `p * m * q` with `p ∈ P`, `m ∈ R_{l - k}`, `q ∈ Q` lies in
`twoCutEndpointSpan k l d P Q`. -/
theorem mul_mem_twoCutEndpointSpan {k l d : ℕ}
    {P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k)}
    {Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))}
    {p : MvPolynomial.homogeneousSubmodule σ F k} (hp : p ∈ P)
    (m : MvPolynomial.homogeneousSubmodule σ F (l - k))
    {q : MvPolynomial.homogeneousSubmodule σ F (d - l)} (hq : q ∈ Q) :
    p.1 * m.1 * q.1 ∈ twoCutEndpointSpan k l d P Q :=
  Submodule.subset_span ⟨p, hp, m, q, hq, rfl⟩

/-- Existence of a one-cut decomposition of width `r` is equivalent to membership in `P · R_{d - k}`
for some subspace `P ≤ R_k` of dimension at most `r`. -/
theorem hasOneCutWidth_iff_exists_subspace [Finite σ] {k d r : ℕ} {f : MvPolynomial σ F} :
    HasOneCutWidth k d f r ↔
      ∃ P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k),
        Module.finrank F P ≤ r ∧ f ∈ oneCutEndpointSpan k d P := by
  have := finiteDimensional_homogeneousSubmodule σ F k
  constructor
  · intro h
    rw [hasOneCutWidth_iff] at h
    rcases h with ⟨p, q, hp, hq, rfl⟩
    let P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k) :=
      Submodule.span F (Set.range fun i : Fin r ↦ (⟨p i, hp i⟩ : homogeneousSubmodule σ F k))
    refine ⟨P, ?_, ?_⟩
    · classical
      exact (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp))
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ?_
      exact ⟨⟨p i, hp i⟩, Submodule.subset_span ⟨i, rfl⟩, ⟨q i, hq i⟩, rfl⟩
  · rintro ⟨P, hdim, hf⟩
    have := Module.Finite.of_injective P.subtype Subtype.val_injective
    let b := Module.finBasis F P
    have hwidth : HasOneCutWidth k d f (Module.finrank F P) := by
      rw [hasOneCutWidth_iff]
      refine Submodule.span_induction (p := fun x _ ↦
        ∃ q : Fin (Module.finrank F P) → MvPolynomial σ F,
          (∀ i, (q i).IsHomogeneous (d - k)) ∧ x = ∑ i, (b i : homogeneousSubmodule σ F k).1 * q i)
        ?_ ?_ ?_ ?_ hf |>.elim fun q ⟨hq, hxq⟩ ↦
        ⟨fun i ↦ (b i : homogeneousSubmodule σ F k).1, q, fun i ↦ (b i).1.2, hq, hxq⟩
      · rintro x ⟨p, hp, q, rfl⟩
        let c := b.repr ⟨p, hp⟩
        refine ⟨fun i ↦ c i • q.1, fun i ↦ isHomogeneous_smul q.2 (c i), ?_⟩
        have hp_eq : (⟨p, hp⟩ : P) = ∑ i, c i • b i := (b.sum_repr ⟨p, hp⟩).symm
        have hp_val : p.1 = ∑ i, c i • (b i : homogeneousSubmodule σ F k).1 := by
          have := congrArg (fun z : P ↦ z.1.1) hp_eq
          simpa [map_sum] using this
        rw [hp_val, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm]
      · exact ⟨fun _ ↦ 0, fun _ ↦ isHomogeneous_zero σ F (d - k), by simp⟩
      · rintro x y _ _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩
        refine ⟨fun i ↦ q₁ i + q₂ i, fun i ↦ (hq₁ i).add (hq₂ i), ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      · rintro a x _ ⟨q, hq, rfl⟩
        refine ⟨fun i ↦ a • q i, fun i ↦ isHomogeneous_smul (hq i) a, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_smul_comm]
    exact hwidth.mono hdim

/-- **Proposition 2.2 (eq. `eq:one-subspace`)**: `C_k(f)` equals the minimum dimension of a
subspace `P ≤ R_k` such that `f ∈ P · R_{d - k}` (`main.tex:241-245`). -/
theorem oneCutComplexity_eq_min_finrank_subspace [Finite σ] {k d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hk : k ≤ d) :
    oneCutComplexity k d f =
      sInf {r : ℕ | ∃ P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k),
        Module.finrank F P = r ∧ f ∈ oneCutEndpointSpan k d P} := by
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · obtain ⟨r, hr⟩ := exists_hasOneCutWidth hf hk
      obtain ⟨P, _, hP⟩ := hasOneCutWidth_iff_exists_subspace.mp hr
      exact ⟨Module.finrank F P, P, rfl, hP⟩
    · rintro r ⟨P, rfl, hP⟩
      exact oneCutComplexity_le (hasOneCutWidth_iff_exists_subspace.mpr ⟨P, le_rfl, hP⟩)
  · obtain ⟨P, hdim, hP⟩ :=
      hasOneCutWidth_iff_exists_subspace.mp (hasOneCutWidth_oneCutComplexity hf hk)
    have hmem : Module.finrank F P ∈
        {r : ℕ | ∃ P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k),
          Module.finrank F P = r ∧ f ∈ oneCutEndpointSpan k d P} :=
      ⟨P, rfl, hP⟩
    exact (Nat.sInf_le hmem).trans hdim

/-- Existence of a two-cut representation of width `r` is equivalent to membership in
`P · R_{l - k} · Q` for subspaces `P ≤ R_k` and `Q ≤ R_{d - l}` of dimension at most `r`. -/
theorem hasTwoCutWidth_iff_exists_subspaces [Finite σ] {k l d r : ℕ} {f : MvPolynomial σ F} :
    HasTwoCutWidth k l d f r ↔
      ∃ (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
        (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))),
        max (Module.finrank F P) (Module.finrank F Q) ≤ r ∧
        f ∈ twoCutEndpointSpan k l d P Q := by
  have := finiteDimensional_homogeneousSubmodule σ F k
  have := finiteDimensional_homogeneousSubmodule σ F (d - l)
  constructor
  · intro h
    rw [hasTwoCutWidth_iff] at h
    rcases h with ⟨p, m, q, hp, hm, hq, rfl⟩
    let P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k) :=
      Submodule.span F (Set.range fun i : Fin r ↦ (⟨p i, hp i⟩ : homogeneousSubmodule σ F k))
    let Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l)) :=
      Submodule.span F (Set.range fun j : Fin r ↦ (⟨q j, hq j⟩ : homogeneousSubmodule σ F (d - l)))
    refine ⟨P, Q, max_le ?_ ?_, ?_⟩
    · classical
      exact (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp))
    · classical
      exact (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp))
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ?_
      exact ⟨⟨p i, hp i⟩, Submodule.subset_span ⟨i, rfl⟩, ⟨m i j, hm i j⟩,
        ⟨q j, hq j⟩, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  · rintro ⟨P, Q, hdim, hf⟩
    have := Module.Finite.of_injective P.subtype Subtype.val_injective
    have := Module.Finite.of_injective Q.subtype Subtype.val_injective
    let bP := Module.finBasis F P
    let bQ := Module.finBasis F Q
    set rP := Module.finrank F P
    set rQ := Module.finrank F Q
    have hrect : ∃ m : Fin rP → Fin rQ → MvPolynomial σ F,
        (∀ i j, (m i j).IsHomogeneous (l - k)) ∧
        f = ∑ i, ∑ j, (bP i : homogeneousSubmodule σ F k).1 * m i j *
          (bQ j : homogeneousSubmodule σ F (d - l)).1 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro x ⟨p, hp, m₀, q, hq, rfl⟩
        let cP := bP.repr ⟨p, hp⟩
        let cQ := bQ.repr ⟨q, hq⟩
        refine ⟨fun i j ↦ (cP i * cQ j) • m₀.1, fun i j ↦ isHomogeneous_smul m₀.2 _, ?_⟩
        have hp_val : p.1 = ∑ i, cP i • (bP i : homogeneousSubmodule σ F k).1 := by
          have h1 : (⟨p, hp⟩ : P) = ∑ i, cP i • bP i := (bP.sum_repr ⟨p, hp⟩).symm
          have h2 := congrArg ((homogeneousSubmodule σ F k).subtype.comp P.subtype) h1
          simpa only [LinearMap.comp_apply, Submodule.coe_subtype, map_sum, LinearMap.map_smul]
            using h2
        have hq_val : q.1 = ∑ j, cQ j • (bQ j : homogeneousSubmodule σ F (d - l)).1 := by
          have h1 : (⟨q, hq⟩ : Q) = ∑ j, cQ j • bQ j := (bQ.sum_repr ⟨q, hq⟩).symm
          have h2 := congrArg ((homogeneousSubmodule σ F (d - l)).subtype.comp Q.subtype) h1
          simpa only [LinearMap.comp_apply, Submodule.coe_subtype, map_sum, LinearMap.map_smul]
            using h2
        rw [hp_val, hq_val, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Algebra.smul_def, map_mul]
        ring
      · exact ⟨fun _ _ ↦ 0, fun _ _ ↦ isHomogeneous_zero σ F (l - k), by simp⟩
      · rintro x y _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
        refine ⟨fun i j ↦ m₁ i j + m₂ i j, fun i j ↦ (hm₁ i j).add (hm₂ i j), ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · rintro a x _ ⟨m₁, hm₁, rfl⟩
        refine ⟨fun i j ↦ a • m₁ i j, fun i j ↦ isHomogeneous_smul (hm₁ i j) a, ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Algebra.smul_def]
        ring
    obtain ⟨m, hm, rfl⟩ := hrect
    exact (hasTwoCutWidth_of_rect
      (fun i ↦ (bP i : homogeneousSubmodule σ F k).1) m
      (fun j ↦ (bQ j : homogeneousSubmodule σ F (d - l)).1)
      (fun i ↦ (bP i).1.2) hm (fun j ↦ (bQ j).1.2)).mono hdim

/-- **Proposition 2.2 (eq. `eq:two-subspace`)**: `C_{k,ℓ}(f)` equals the minimum of
`max(dim P, dim Q)` over subspaces `P ≤ R_k` and `Q ≤ R_{d - ℓ}` with `f ∈ P · R_{ℓ - k} · Q`
(`main.tex:246-250`). -/
theorem twoCutComplexity_eq_min_max_finrank_subspace [Finite σ] {k l d : ℕ}
    {f : MvPolynomial σ F} (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    twoCutComplexity k l d f =
      sInf {r : ℕ | ∃ (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
        (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))),
        max (Module.finrank F P) (Module.finrank F Q) = r ∧
        f ∈ twoCutEndpointSpan k l d P Q} := by
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · obtain ⟨r, hr⟩ := exists_hasTwoCutWidth hf hkl hld
      obtain ⟨P, Q, _, hPQ⟩ := hasTwoCutWidth_iff_exists_subspaces.mp hr
      exact ⟨max (Module.finrank F P) (Module.finrank F Q), P, Q, rfl, hPQ⟩
    · rintro r ⟨P, Q, rfl, hPQ⟩
      exact twoCutComplexity_le (hasTwoCutWidth_iff_exists_subspaces.mpr ⟨P, Q, le_rfl, hPQ⟩)
  · obtain ⟨P, Q, hdim, hPQ⟩ :=
      hasTwoCutWidth_iff_exists_subspaces.mp (hasTwoCutWidth_twoCutComplexity hf hkl hld)
    have hmem : max (Module.finrank F P) (Module.finrank F Q) ∈
        {r : ℕ | ∃ (P : Submodule F (MvPolynomial.homogeneousSubmodule σ F k))
          (Q : Submodule F (MvPolynomial.homogeneousSubmodule σ F (d - l))),
          max (Module.finrank F P) (Module.finrank F Q) = r ∧
          f ∈ twoCutEndpointSpan k l d P Q} :=
      ⟨P, Q, rfl, hPQ⟩
    exact (Nat.sInf_le hmem).trans hdim

/-- **Proposition 2.2 (eq. `eq:local-lower`)**: `C_{k,ℓ}(f) ≥ max(C_k(f), C_ℓ(f))`
(`main.tex:251-255`). -/
theorem max_oneCutComplexity_le_twoCutComplexity {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    max (oneCutComplexity k d f) (oneCutComplexity l d f) ≤ twoCutComplexity k l d f := by
  have hw := hasTwoCutWidth_twoCutComplexity hf hkl hld
  rw [hasTwoCutWidth_iff] at hw
  obtain ⟨p, m, q, hp, hm, hq, hfeq⟩ := hw
  refine max_le ?_ ?_
  · refine oneCutComplexity_le (hasOneCutWidth_iff.mpr ⟨p, fun i ↦ ∑ j, m i j * q j, hp, ?_, ?_⟩)
    · intro i
      refine IsHomogeneous.sum _ _ (d - k) fun j _ ↦ ?_
      have hdeg : l - k + (d - l) = d - k := by omega
      rw [← hdeg]
      exact (hm i j).mul (hq j)
    · refine hfeq.trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
  · refine oneCutComplexity_le (hasOneCutWidth_iff.mpr ⟨fun j ↦ ∑ i, p i * m i j, q, ?_, hq, ?_⟩)
    · intro j
      refine IsHomogeneous.sum _ _ l fun i _ ↦ ?_
      have hdeg : k + (l - k) = l := by omega
      rw [← hdeg]
      exact (hp i).mul (hm i j)
    · refine hfeq.trans (Finset.sum_comm.trans ?_)
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]

end EndpointSubspace

/-! ### Proposition 2.3 (Part 1): Slice rank as minimum codimension of a vanishing subspace -/

section SliceGeometry

variable {σ F : Type*} [Field F]

/-- The linear functional on `σ → F` induced by evaluating a homogeneous linear form `ℓ ∈ R_1`. -/
def evalLinearForm (ℓ : MvPolynomial.homogeneousSubmodule σ F 1) : (σ → F) →ₗ[F] F where
  toFun v := eval v ℓ.1
  map_add' u v := by
    classical
    have hlin : ℓ.1 = ∑ m ∈ ℓ.1.support, monomial m (ℓ.1.coeff m) := ℓ.1.as_sum
    have hmon_add : ∀ m ∈ ℓ.1.support,
        eval (u + v) (monomial m (ℓ.1.coeff m)) =
          eval u (monomial m (ℓ.1.coeff m)) + eval v (monomial m (ℓ.1.coeff m)) := by
      intro m hm
      have hdeg : m.degree = 1 := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hm (ℓ.2.coeff_eq_zero hne)
      have hne : m.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [Finsupp.degree_apply, h, Finset.sum_empty] at hdeg
        omega
      obtain ⟨i, hi⟩ := hne
      have hmi : m = Finsupp.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji
          have hsi : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
          have hle : m j ≤ ∑ k ∈ m.support, m k :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
          rw [Finsupp.single_eq_same]
          have : m j ≤ 1 := hle.trans_eq (by rw [← Finsupp.degree_apply]; exact hdeg)
          omega
        · simp only [Finsupp.single_apply, Ne.symm hji, ↓reduceIte]
          by_contra hne0
          have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hne0
          have hsi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
          have hsj : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hne0
          have hle : m i + m j ≤ ∑ k ∈ m.support, m k := by
            rw [← Finset.sum_pair (Ne.symm hji)]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> assumption
          have : m i + m j ≤ 1 := hle.trans_eq (by rw [← Finsupp.degree_apply]; exact hdeg)
          omega
      rw [hmi, eval_monomial, eval_monomial, eval_monomial]
      simp [Finsupp.prod_single_index, mul_add]
    conv_lhs => rw [hlin, map_sum]
    conv_rhs => rw [hlin, map_sum, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hmon_add
  map_smul' c u := by
    simpa [smul_eq_mul, pow_one] using ℓ.2.eval_smul c u

@[simp]
theorem evalLinearForm_apply (ℓ : MvPolynomial.homogeneousSubmodule σ F 1) (v : σ → F) :
    evalLinearForm ℓ v = eval v ℓ.1 := by
  rfl

/-- A linear form `MvPolynomial σ F` representing a given linear functional `φ : (σ → F) →ₗ[F] F`
when `σ` is finite. -/
def linearFormOfDual [Fintype σ] (φ : (σ → F) →ₗ[F] F) : MvPolynomial σ F := by
  classical
  exact ∑ i : σ, C (φ (Pi.single i 1)) * X i

/-- `linearFormOfDual φ` is homogeneous of degree `1`. -/
theorem isHomogeneous_linearFormOfDual [Fintype σ] (φ : (σ → F) →ₗ[F] F) :
    (linearFormOfDual φ).IsHomogeneous 1 := by
  classical
  exact IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X _ _

/-- Evaluating `linearFormOfDual φ` at `v` recovers `φ v`. -/
@[simp]
theorem eval_linearFormOfDual [Fintype σ] (φ : (σ → F) →ₗ[F] F) (v : σ → F) :
    eval v (linearFormOfDual φ) = φ v := by
  classical
  have hv : v = ∑ i : σ, v i • Pi.single i (1 : F) := by
    ext j; simp [Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [linearFormOfDual, map_sum, map_mul, eval_C, eval_X, LinearMap.map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The codimension of a subspace `W ≤ (σ → F)`, defined as `finrank F ((σ → F) ⧸ W)`. -/
def subspaceCodim (W : Submodule F (σ → F)) : ℕ :=
  Module.finrank F ((σ → F) ⧸ W)

/-- Codimension equals `Fintype.card σ - Module.finrank F W`. -/
theorem subspaceCodim_eq_card_sub [Fintype σ] (W : Submodule F (σ → F)) :
    subspaceCodim W = Fintype.card σ - Module.finrank F W := by
  have h := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_pi] at h
  unfold subspaceCodim
  omega

/-- A homogeneous form `g` of degree `d` (`1 ≤ d`) over an infinite field has slice rank at most
`s` if and only if it vanishes identically on some linear subspace `W ≤ (σ → F)` of codimension
at most `s` (`Proposition 2.3`, part 1, `prop:slice-geometry`, `main.tex:263-273`). -/
theorem hasOneCutWidth_one_iff_exists_vanishingSubspace [Infinite F] [Finite σ]
    {d s : ℕ} {g : MvPolynomial σ F} (hg : g.IsHomogeneous d) (hd : 1 ≤ d) :
    HasOneCutWidth 1 d g s ↔
      ∃ W : Submodule F (σ → F), subspaceCodim W ≤ s ∧ ∀ w ∈ W, eval w g = 0 := by
  classical
  have := Fintype.ofFinite σ
  constructor
  · intro h
    rw [hasOneCutWidth_iff] at h
    rcases h with ⟨ℓ, h, hℓ, hh, rfl⟩
    let T : (σ → F) →ₗ[F] (Fin s → F) :=
      LinearMap.pi fun i ↦ evalLinearForm ⟨ℓ i, hℓ i⟩
    refine ⟨LinearMap.ker T, ?_, ?_⟩
    · have hle : Module.finrank F ((σ → F) ⧸ LinearMap.ker T) ≤ Module.finrank F (Fin s → F) := by
        rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange T)]
        exact Submodule.finrank_le (LinearMap.range T)
      simpa [subspaceCodim, Module.finrank_pi] using hle
    · intro w hw
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : eval w (ℓ i) = 0 := by
        have := congrFun (LinearMap.mem_ker.mp hw) i
        simpa [T] using this
      rw [map_mul, hi, zero_mul]
  · rintro ⟨W, hcod, hvan⟩
    set k := Module.finrank F W
    set r := subspaceCodim W
    have hkr : r + k = Fintype.card σ := by
      have h := Submodule.finrank_quotient_add_finrank W
      rw [Module.finrank_pi] at h
      exact h
    -- Choose a complement `U` of `W` in `σ → F`, so `U × W ≃ₗ[F] (σ → F)`.
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
    have hdimU : Module.finrank F U = r := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hU
      rw [Module.finrank_pi] at h1
      omega
    let bU : Module.Basis (Fin r) F U := (Module.finBasis F U).reindex (finCongr hdimU)
    let bW : Module.Basis (Fin k) F W := Module.finBasis F W
    let eSum : ((Fin r → F) × (Fin k → F)) ≃ₗ[F] (σ → F) :=
      (bU.equivFun.symm.prodCongr bW.equivFun.symm).trans
        (Submodule.prodEquivOfIsCompl U W hU.symm)
    let eCoord : (Fin r ⊕ Fin k → F) ≃ₗ[F] (σ → F) :=
      { toFun := fun v ↦ eSum (v ∘ Sum.inl, v ∘ Sum.inr)
        invFun := fun w ↦ Sum.elim (eSum.symm w).1 (eSum.symm w).2
        map_add' := fun v₁ v₂ ↦ by
          change eSum ((v₁ ∘ Sum.inl, v₁ ∘ Sum.inr) + (v₂ ∘ Sum.inl, v₂ ∘ Sum.inr)) = _
          rw [map_add]
        map_smul' := fun c v ↦ by
          change eSum (c • (v ∘ Sum.inl, v ∘ Sum.inr)) = c • eSum (v ∘ Sum.inl, v ∘ Sum.inr)
          rw [map_smul]
        left_inv := fun v ↦ by
          change Sum.elim (eSum.symm (eSum (v ∘ Sum.inl, v ∘ Sum.inr))).1
            (eSum.symm (eSum (v ∘ Sum.inl, v ∘ Sum.inr))).2 = v
          rw [eSum.symm_apply_apply]
          ext (a | b) <;> rfl
        right_inv := fun w ↦ by
          change eSum (Sum.elim (eSum.symm w).1 (eSum.symm w).2 ∘ Sum.inl,
            Sum.elim (eSum.symm w).1 (eSum.symm w).2 ∘ Sum.inr) = w
          have h1 : (Sum.elim (eSum.symm w).1 (eSum.symm w).2 ∘ Sum.inl,
              Sum.elim (eSum.symm w).1 (eSum.symm w).2 ∘ Sum.inr) = eSum.symm w := by
            ext <;> rfl
          rw [h1, eSum.apply_symm_apply] }
    -- Linear forms corresponding to the coordinate change `eCoord` and its inverse.
    let fwdL : σ → MvPolynomial (Fin r ⊕ Fin k) F := fun x ↦
      linearFormOfDual ((LinearMap.proj x).comp eCoord.toLinearMap)
    let invL : Fin r ⊕ Fin k → MvPolynomial σ F := fun idx ↦
      linearFormOfDual ((LinearMap.proj idx).comp eCoord.symm.toLinearMap)
    have hfwdL : ∀ x, (fwdL x).IsHomogeneous 1 := fun _ ↦ isHomogeneous_linearFormOfDual _
    have hinvL : ∀ idx, (invL idx).IsHomogeneous 1 := fun _ ↦ isHomogeneous_linearFormOfDual _
    let g' : MvPolynomial (Fin r ⊕ Fin k) F := aeval fwdL g
    have hg'_hom : g'.IsHomogeneous d := by
      change (aeval fwdL g).IsHomogeneous d
      rw [g.as_sum, map_sum]
      refine IsHomogeneous.sum _ _ d fun m hm ↦ ?_
      rw [aeval_monomial]
      have hdeg : m.degree = d := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hm (hg.coeff_eq_zero hne)
      have hprod : (m.prod fun i e ↦ fwdL i ^ e).IsHomogeneous m.degree := by
        rw [Finsupp.prod, Finsupp.degree_apply]
        refine IsHomogeneous.prod m.support (fun i ↦ fwdL i ^ m i) (fun i ↦ m i) fun i _ ↦ ?_
        simpa using (hfwdL i).pow (m i)
      rw [hdeg] at hprod
      simpa [algebraMap_eq] using hprod.C_mul (g.coeff m)
    -- Every monomial in `g'.support` must use at least one `Sum.inl j` variable (`j : Fin r`).
    have hg'_inl : ∀ m ∈ g'.support, ∃ j : Fin r, 1 ≤ m (Sum.inl j) := by
      -- Restrict `g'` to the `Sum.inr` variables (`W`); it vanishes everywhere on `Fin k → F`.
      let restrL : Fin r ⊕ Fin k → MvPolynomial (Fin k) F := Sum.elim (fun _ ↦ 0) X
      let gW : MvPolynomial (Fin k) F := aeval restrL g'
      have hgW_hom : gW.IsHomogeneous d := by
        change (aeval restrL g').IsHomogeneous d
        rw [g'.as_sum, map_sum]
        refine IsHomogeneous.sum _ _ d fun m hm ↦ ?_
        rw [aeval_monomial]
        have hdeg : m.degree = d := by
          by_contra hne
          exact Finsupp.mem_support_iff.mp hm (hg'_hom.coeff_eq_zero hne)
        have hrestr : ∀ idx, (restrL idx).IsHomogeneous 1 := by
          rintro (a | b)
          · exact isHomogeneous_zero _ _ 1
          · exact isHomogeneous_X F b
        have hprod : (m.prod fun i e ↦ restrL i ^ e).IsHomogeneous m.degree := by
          rw [Finsupp.prod, Finsupp.degree_apply]
          refine IsHomogeneous.prod m.support (fun i ↦ restrL i ^ m i) (fun i ↦ m i) fun i _ ↦ ?_
          simpa using (hrestr i).pow (m i)
        rw [hdeg] at hprod
        simpa [algebraMap_eq] using hprod.C_mul (g'.coeff m)
      have hgW_eval : ∀ z : Fin k → F, eval z gW = 0 := by
        intro z
        have h1 : eval z gW = eval (Sum.elim (fun _ ↦ (0 : F)) z) g' := by
          have hcomp : (eval z).comp (aeval restrL).toRingHom =
              eval (Sum.elim (fun _ ↦ (0 : F)) z) := by
            apply MvPolynomial.ringHom_ext
            · intro a; simp [restrL]
            · rintro (a | b) <;> simp [restrL]
          exact RingHom.congr_fun hcomp g'
        have h2 : eval (Sum.elim (fun _ ↦ (0 : F)) z) g' =
            eval (eCoord (Sum.elim (fun _ ↦ (0 : F)) z)) g := by
          have hcomp : (eval (Sum.elim (fun _ ↦ (0 : F)) z)).comp (aeval fwdL).toRingHom =
              eval (eCoord (Sum.elim (fun _ ↦ (0 : F)) z)) := by
            apply MvPolynomial.ringHom_ext
            · intro a; simp [fwdL]
            · intro x; simp [fwdL]
          exact RingHom.congr_fun hcomp g
        rw [h1, h2]
        refine hvan _ ?_
        have hmem : eCoord (Sum.elim (fun _ ↦ (0 : F)) z) = (bW.equivFun.symm z : σ → F) := by
          have h1 : Sum.elim (fun _ : Fin r ↦ (0 : F)) z ∘ Sum.inl = 0 := by funext _; rfl
          have h2 : Sum.elim (fun _ : Fin r ↦ (0 : F)) z ∘ Sum.inr = z := by funext _; rfl
          change eSum (Sum.elim (fun _ ↦ (0 : F)) z ∘ Sum.inl,
            Sum.elim (fun _ ↦ (0 : F)) z ∘ Sum.inr) = _
          rw [h1, h2]
          simp [eSum]
        rw [hmem]
        exact (bW.equivFun.symm z).2
      have hgW_zero : gW = 0 := hgW_hom.eq_zero_of_forall_eval_eq_zero hgW_eval
      intro m hm
      by_contra hno
      push Not at hno
      have h0 : ∀ j : Fin r, m (Sum.inl j) = 0 := fun j ↦ by
        have := hno j; omega
      let mR : Fin k →₀ ℕ :=
        Finsupp.onFinset Finset.univ (fun b ↦ m (Sum.inr b)) (fun _ _ ↦ Finset.mem_univ _)
      have hcoeff : gW.coeff mR = g'.coeff m := by
        change (aeval restrL g').coeff mR = g'.coeff m
        conv_lhs => rw [g'.as_sum, map_sum, coeff_sum]
        have hterm : ∀ n ∈ g'.support,
            (aeval restrL (monomial n (g'.coeff n))).coeff mR =
              if n = m then g'.coeff m else 0 := by
          intro n _
          rw [aeval_monomial, algebraMap_eq]
          by_cases hnl : ∃ j : Fin r, n (Sum.inl j) ≠ 0
          · obtain ⟨j, hj⟩ := hnl
            have hprod0 : (n.prod fun i e ↦ restrL i ^ e) = 0 := by
              rw [Finsupp.prod]
              refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj) ?_
              simp [restrL, zero_pow hj]
            rw [hprod0, mul_zero]
            simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            split_ifs with hnm
            · subst hnm; exact absurd (h0 j) hj
            · rfl
          · push Not at hnl
            have hprod_eq : (n.prod fun i e ↦ restrL i ^ e) =
                monomial (Finsupp.onFinset Finset.univ (fun b ↦ n (Sum.inr b))
                  (fun _ _ ↦ Finset.mem_univ _)) (1 : F) := by
              rw [Finsupp.prod]
              have hsub : n.support ⊆ Finset.univ.image Sum.inr := by
                intro idx hidx
                rcases idx with a | b
                · exact absurd (hnl a) (Finsupp.mem_support_iff.mp hidx)
                · exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
              rw [Finset.prod_subset hsub (fun idx _ hni ↦ by
                rw [Finsupp.notMem_support_iff.mp hni, pow_zero])]
              rw [Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
              simp only [restrL, Sum.elim_inr]
              rw [monomial_eq, map_one, one_mul, Finsupp.prod]
              refine (Finset.prod_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
              have hnb : n (Sum.inr b) = 0 := by
                simpa using Finsupp.notMem_support_iff.mp hb
              simp [hnb]
            rw [hprod_eq, C_mul_monomial, mul_one, coeff_monomial]
            split_ifs with h1 h2 h2
            · subst h2; rfl
            · exfalso; apply h2
              ext (a | b)
              · rw [hnl a, h0 a]
              · have := congrArg (fun f : Fin k →₀ ℕ ↦ f b) h1
                simpa [mR] using this
            · exfalso; apply h1
              subst h2; rfl
            · rfl
        rw [Finset.sum_congr rfl hterm]
        simp [hm]
      rw [hgW_zero] at hcoeff
      have h0coeff : g'.coeff m = 0 := by simpa using hcoeff.symm
      exact Finsupp.mem_support_iff.mp hm h0coeff
    -- Decompose `g'` along the `r` coordinates `X (Sum.inl j)` (`j : Fin r`).
    have hdecomp_g' : HasOneCutWidth 1 d g' r := by
      rw [hasOneCutWidth_iff]
      by_cases hr0 : r = 0
      · have hempty : IsEmpty (Fin r) := by rw [hr0]; infer_instance
        have hg'0 : g' = 0 := by
          by_contra hne
          have hsupp : g'.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
          obtain ⟨m, hm⟩ := hsupp
          obtain ⟨j, _⟩ := hg'_inl m hm
          exact hempty.false j
        rw [hg'0]
        exact ⟨fun i ↦ hempty.elim i, fun i ↦ hempty.elim i,
          fun i ↦ hempty.elim i, fun i ↦ hempty.elim i, by simp⟩
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        let pick : (Fin r ⊕ Fin k →₀ ℕ) → Fin r := fun m ↦
          if hm : m ∈ g'.support then (hg'_inl m hm).choose else ⟨0, hrpos⟩
        refine ⟨fun j ↦ X (Sum.inl j), fun j ↦
          ∑ m ∈ g'.support.filter (fun m ↦ pick m = j),
            monomial (m - Finsupp.single (Sum.inl j) 1) (g'.coeff m),
          fun j ↦ isHomogeneous_X F (Sum.inl j), ?_, ?_⟩
        · intro j
          refine IsHomogeneous.sum _ _ (d - 1) fun m hm ↦ ?_
          obtain ⟨hmf, hpm⟩ := Finset.mem_filter.mp hm
          have h1 : 1 ≤ m (Sum.inl j) := by
            rw [← hpm]
            simp only [pick, hmf, ↓reduceDIte]
            exact (hg'_inl m hmf).choose_spec
          have hadd : (m - Finsupp.single (Sum.inl j) 1) + Finsupp.single (Sum.inl j) 1 = m := by
            ext y
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            split_ifs with hy
            · subst hy; omega
            · simp
          have hdeg : (m - Finsupp.single (Sum.inl j) 1).degree = d - 1 := by
            have htot : ((m - Finsupp.single (Sum.inl j) 1) + Finsupp.single (Sum.inl j) 1).degree =
                (m - Finsupp.single (Sum.inl j) 1).degree + (Finsupp.single (Sum.inl j) 1).degree :=
              map_add Finsupp.degree _ _
            have hmd : m.degree = d := by
              by_contra hne
              exact Finsupp.mem_support_iff.mp hmf (hg'_hom.coeff_eq_zero hne)
            rw [hadd, hmd, Finsupp.degree_single] at htot
            omega
          exact isHomogeneous_monomial (g'.coeff m) hdeg
        · calc
            g' = ∑ m ∈ g'.support, monomial m (g'.coeff m) := g'.as_sum
            _ = ∑ j : Fin r, ∑ m ∈ g'.support.filter (fun m ↦ pick m = j),
                  monomial m (g'.coeff m) := by
                rw [← Finset.sum_fiberwise_of_maps_to (g := pick) (fun _ _ ↦ Finset.mem_univ _)]
            _ = ∑ j : Fin r, X (Sum.inl j) *
                  ∑ m ∈ g'.support.filter (fun m ↦ pick m = j),
                    monomial (m - Finsupp.single (Sum.inl j) 1) (g'.coeff m) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m hm ↦ ?_
                obtain ⟨hmf, hpm⟩ := Finset.mem_filter.mp hm
                have h1 : 1 ≤ m (Sum.inl j) := by
                  rw [← hpm]
                  simp only [pick, hmf, ↓reduceDIte]
                  exact (hg'_inl m hmf).choose_spec
                have hadd :
                    Finsupp.single (Sum.inl j) 1 + (m - Finsupp.single (Sum.inl j) 1) = m := by
                  ext y
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                  split_ifs with hy
                  · subst hy; omega
                  · simp
                rw [X, monomial_mul_monomial, one_mul, hadd]
    -- Pull the decomposition back to `g` via `aeval invL`.
    have hback : aeval invL g' = g := by
      have hcomp : (aeval invL).comp (aeval fwdL) = AlgHom.id F (MvPolynomial σ F) := by
        apply MvPolynomial.algHom_ext
        intro x
        simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
        have h1 : (aeval invL (fwdL x)).IsHomogeneous 1 := by
          simp only [fwdL, linearFormOfDual, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
          exact IsHomogeneous.sum _ _ 1 fun idx _ ↦ (hinvL idx).C_mul _
        refine h1.funext (isHomogeneous_X F x) fun v ↦ ?_
        have hcomp_eval : (eval v).comp (aeval invL).toRingHom = eval (eCoord.symm v) := by
          apply MvPolynomial.ringHom_ext
          · intro a; simp [invL]
          · intro idx; simp [invL]
        have hev := RingHom.congr_fun hcomp_eval (fwdL x)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hev
        rw [hev]
        simp [fwdL]
      exact AlgHom.congr_fun hcomp g
    rw [← hback]
    exact (hdecomp_g'.aeval_linear invL hinvL).mono hcod

/-- **Proposition 2.3 (Part 1, `prop:slice-geometry`)**: For a homogeneous polynomial `g ∈ R_d`
(`1 ≤ d`) over an infinite field, `C_1(g)` equals the minimum codimension of a linear subspace
`W ≤ V` on which `g` vanishes identically (`main.tex:263-273`). -/
theorem sliceRank_eq_min_codim_vanishingSubspace [Infinite F] [Finite σ]
    {d : ℕ} {g : MvPolynomial σ F} (hg : g.IsHomogeneous d) (hd : 1 ≤ d) :
    oneCutComplexity 1 d g =
      sInf {s : ℕ | ∃ W : Submodule F (σ → F),
        subspaceCodim W = s ∧ ∀ w ∈ W, eval w g = 0} := by
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · refine ⟨subspaceCodim (⊥ : Submodule F (σ → F)), ⊥, rfl, fun w hw ↦ ?_⟩
      have hw0 : w = 0 := by simpa using hw
      rw [hw0]
      have h0 : eval (0 : σ → F) g = 0 ^ d * eval (0 : σ → F) g := by
        simpa using hg.eval_smul (0 : F) (0 : σ → F)
      rw [zero_pow (by omega : d ≠ 0), zero_mul] at h0
      exact h0
    · rintro s ⟨W, rfl, hW⟩
      exact oneCutComplexity_le
        ((hasOneCutWidth_one_iff_exists_vanishingSubspace hg hd).mpr ⟨W, le_rfl, hW⟩)
  · obtain ⟨W, hcod, hW⟩ :=
      (hasOneCutWidth_one_iff_exists_vanishingSubspace hg hd).mp
        (hasOneCutWidth_oneCutComplexity hg hd)
    have hmem : subspaceCodim W ∈
        {s : ℕ | ∃ W : Submodule F (σ → F), subspaceCodim W = s ∧ ∀ w ∈ W, eval w g = 0} :=
      ⟨W, rfl, hW⟩
    exact (Nat.sInf_le hmem).trans hcod

end SliceGeometry

/-! ### Lemma 2.4: Nonvanishing of `Δ_2(f)` for nonzero quintics -/

section DeltaPositive

variable {σ F : Type*} [Field F] [CharZero F]

/-- **Lemma 2.4 (`lem:Delta-positive`)**: Every nonzero quintic `f ∈ R_5` over a field of
characteristic zero satisfies `Δ_2(f) ≥ 1` (`main.tex:283-289`). -/
theorem one_le_secondDerivSliceMax [Finite σ] {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous 5) (hne : f ≠ 0) :
    1 ≤ secondDerivSliceMax f := by
  classical
  have := Fintype.ofFinite σ
  by_contra hlt
  have hzero : secondDerivSliceMax f = 0 := by omega
  have hdir0 : ∀ u : σ → F, dirDerivSq u f = 0 := by
    intro u
    have hle : oneCutComplexity 1 3 (dirDerivSq u f) ≤ 0 := by
      have := oneCutComplexity_dirDerivSq_le_secondDerivSliceMax hf u
      omega
    have hw := hasOneCutWidth_oneCutComplexity (isHomogeneous_dirDerivSq hf u) (by omega : 1 ≤ 3)
    rw [Nat.eq_zero_of_le_zero hle] at hw
    exact eq_zero_of_hasOneCutWidth_zero hw
  -- Polarization: `∂_{e_i + e_j}^2 f - ∂_{e_i}^2 f - ∂_{e_j}^2 f = 2 ∂_i ∂_j f`.
  have hp2 : ∀ i j : σ, pderiv i (pderiv j f) = 0 := by
    intro i j
    have he : ∀ k : σ, dirDeriv (Pi.single (M := fun _ ↦ F) k 1) = pderiv k := by
      intro k
      apply MvPolynomial.derivation_ext
      intro l
      rw [dirDeriv_X]
      by_cases hlk : l = k
      · subst hlk; simp
      · simp [Pi.single_eq_of_ne hlk, pderiv_X_of_ne hlk]
    have hadd : dirDeriv (Pi.single (M := fun _ ↦ F) i 1 + Pi.single (M := fun _ ↦ F) j 1) =
        pderiv i + pderiv j := by
      apply MvPolynomial.derivation_ext
      intro l
      rw [dirDeriv_X, Pi.add_apply, map_add, add_apply, ← he i, ← he j,
        dirDeriv_X, dirDeriv_X]
    have hsq := hdir0 (Pi.single (M := fun _ ↦ F) i 1 + Pi.single (M := fun _ ↦ F) j 1)
    have hsqi := hdir0 (Pi.single (M := fun _ ↦ F) i 1)
    have hsqj := hdir0 (Pi.single (M := fun _ ↦ F) j 1)
    simp only [dirDerivSq_apply, he] at hsqi hsqj
    rw [dirDerivSq_apply, hadd] at hsq
    simp only [add_apply, map_add, hsqi, hsqj, zero_add, add_zero, pderiv_comm j i] at hsq
    have h2 : (2 : F) • pderiv i (pderiv j f) = 0 := by
      rw [two_smul]
      exact hsq
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Apply Euler's identity twice to conclude `f = 0`.
  have hp1 : ∀ j : σ, pderiv j f = 0 := by
    intro j
    have heuler := (hf.pderiv (i := j)).sum_X_mul_pderiv
    have hsum0 : ∑ i : σ, X i * pderiv i (pderiv j f) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hp2 i j, mul_zero]
    rw [hsum0] at heuler
    have h4 : (4 : F) • pderiv j f = 0 := by
      simpa using heuler.symm
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  have heuler5 := hf.sum_X_mul_pderiv
  have hsum5 : ∑ j : σ, X j * pderiv j f = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hp1 j, mul_zero]
  rw [hsum5] at heuler5
  have h5 : (5 : F) • f = 0 := by
    simpa using heuler5.symm
  exact hne ((smul_eq_zero.mp h5).resolve_left (by norm_num))

end DeltaPositive

end Papers.arxiv_2608_07611
