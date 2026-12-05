module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Chacón-Rivera, "Characterization of
   bichromatic maximum-sum matchings of points and matching equilibrium", arXiv:2607.10070,
   https://arxiv.org/abs/2607.10070. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10070.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Characterization of Bichromatic Matching Equilibrium

Formalization under standard Lean axioms of the matching equilibrium section of Oscar
Chacón-Rivera's `arXiv:2607.10070`, characterizing balanced bichromatic matchings via directed red
cycle gains, the $2 \times 2$ alternating-difference and additive decompositions of the distance
matrix, constant distance-difference level sets, and orthogonality of pairwise vector-difference
spans in the squared Euclidean plane.

## Main declarations

- `isBalancedMatching_iff_forall_cycleGain_eq_zero`: a matching is balanced if and only if every
  directed red cycle of length at least $2$ has cycle gain $0$.
- `isBalancedMatching_iff_distMatrix_rect`, `distMatrix_rect_iff_additive`,
  `isBalancedMatching_iff_additive`, `isBalancedMatching_tfae_distMatrix`: equivalence between
  equilibrium, vanishing of all $2 \times 2$ alternating differences of `distMatrix`, and
  additive decomposition `D i j = α' i + β' j`.
- `isBalancedMatching_iff_forall_redDiffFun_const`,
  `isBalancedMatching_iff_forall_blueDiffFun_const`: level-set characterizations in terms of
  `redDiffFun` and `blueDiffFun`.
- `redDiffFun_eq_on_blue_of_isBalancedMatching`, `mem_SSet_of_isBalancedMatching`: common boundary
  level-set and strip membership for balanced matchings.
- `sqDist_rect_alternating_eq_inner`, `isBalancedMatching_sqDist_iff_inner_eq_zero`,
  `isBalancedMatching_sqDist_iff_isOrtho`: squared Euclidean equilibrium as orthogonality of
  `diffSpan a` and `diffSpan b`.
- `all_blue_eq_of_not_collinear_red_sqDist`, `all_red_eq_of_not_collinear_blue_sqDist`,
  `collinear_and_isOrtho_of_nontrivial_sqDist`, `isBalancedMatching_sqDist_of_isOrtho`,
  `isBalancedMatching_sqDist_of_collinear_isOrtho`: collapse vs. collinear-orthogonal
  classification for squared Euclidean equilibrium.

## Source correspondence

- `main.tex`: Subsection `\label{subsec:bic-2}`
  (`\label{thm:balance-cycle-characterization}`, boundary remark, and Subsubsection
  `\label{subsubsec:bic-2-1}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_10070

open scoped InnerProductSpace

/-! ### Cycle-Gain Characterization of Equilibrium -/

private lemma matchingWeight_mul_sub_of_disjoint {α β : Type*} {n : ℕ} (d : α → β → ℝ)
    (a : Fin n → α) (b : Fin n → β) {σ τ : Equiv.Perm (Fin n)} (h : σ.Disjoint τ) :
    matchingWeight d a b (σ * τ) - matchingWeight d a b 1 =
      (matchingWeight d a b σ - matchingWeight d a b 1) +
        (matchingWeight d a b τ - matchingWeight d a b 1) := by
  rw [matchingWeight_one, matchingWeight_def, matchingWeight_def, matchingWeight_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hτi : τ i = i
  · rw [Equiv.Perm.mul_apply, hτi, sub_self, add_zero]
  · have hdisj := Equiv.Perm.disjoint_iff_eq_or_eq.mp h
    have hσi : σ i = i := (hdisj i).resolve_right hτi
    have hττi : τ (τ i) ≠ τ i := fun h_eq ↦ hτi (τ.injective h_eq)
    have hστi : σ (τ i) = τ i := (hdisj (τ i)).resolve_right hττi
    rw [Equiv.Perm.mul_apply, hστi, hσi, sub_self, zero_add]

private lemma exists_cyclePerm_of_isCycle {n : ℕ} (τ : Equiv.Perm (Fin n)) (hτ : τ.IsCycle) :
    ∃ (m : ℕ) (_ : 2 ≤ m) (c : Fin m → Fin n) (hc : Function.Injective c),
      τ = cyclePerm c hc := by
  obtain ⟨x, hx, -⟩ := id hτ
  let l := τ.toList x
  have hl_len : 2 ≤ l.length :=
    Equiv.Perm.two_le_length_toList_iff_mem_support.mpr (Equiv.Perm.mem_support.mpr hx)
  let c : Fin l.length → Fin n := fun j ↦ l[j.1]
  have hc : Function.Injective c := by
    have hinj := List.nodup_iff_injective_getElem.mp (Equiv.Perm.nodup_toList τ x)
    intro j k hjk
    exact Fin.ext (Fin.mk.inj (hinj hjk))
  refine ⟨l.length, hl_len, c, hc, ?_⟩
  refine Equiv.ext fun i ↦ ?_
  by_cases hi : i ∈ Set.range c
  · obtain ⟨j, rfl⟩ := hi
    rw [cyclePerm_apply_cycle]
    have hmod : (j.1 + 1) % l.length < l.length := Nat.mod_lt _ j.pos
    have hc_next : c (cycleNext j) = l[(j.1 + 1) % l.length]'hmod := by
      simp [c, cycleNext_def]
    rw [hc_next, Equiv.Perm.getElem_toList τ x ((j.1 + 1) % l.length) hmod]
    change τ (l[j.1]) = (τ ^ ((j.1 + 1) % l.length)) x
    rw [Equiv.Perm.getElem_toList τ x j.1 j.isLt, ← Equiv.Perm.mul_apply, ← pow_succ']
    have hlen : l.length = (τ.cycleOf x).support.card := Equiv.Perm.length_toList τ x
    rw [congrArg (fun d ↦ (τ ^ ((j.1 + 1) % d)) x) hlen,
      Equiv.Perm.pow_mod_card_support_cycleOf_self_apply]
  · rw [cyclePerm_apply_of_notMem_range c hc hi]
    by_contra hτi
    have hmem : i ∈ l := Equiv.Perm.mem_toList_iff.mpr
      ⟨hτ.sameCycle hx hτi, Equiv.Perm.mem_support.mpr hx⟩
    obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp hmem
    exact hi ⟨⟨k, hk⟩, hki⟩

/-- A matching is balanced if and only if every directed red cycle of length at least `2` has
cycle gain `0`. -/
theorem isBalancedMatching_iff_forall_cycleGain_eq_zero {α β : Type*} {n : ℕ}
    (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β) :
    IsBalancedMatching d a b ↔
      ∀ (m : ℕ), 2 ≤ m → ∀ (c : Fin m → Fin n), Function.Injective c →
        cycleGain d a b c = 0 := by
  constructor
  · intro hM m _hm c hc
    rw [← matchingWeight_cyclePerm_sub d a b c hc,
      isBalancedMatching_iff.mp hM (cyclePerm c hc), sub_self]
  · intro hgain
    rw [isBalancedMatching_iff]
    intro σ
    rw [← sub_eq_zero]
    refine Equiv.Perm.cycle_induction_on
      (P := fun π : Equiv.Perm (Fin n) ↦
        matchingWeight d a b π - matchingWeight d a b 1 = 0) σ ?_ ?_ ?_
    · exact sub_self _
    · intro τ hτ
      obtain ⟨m, hm, c, hc, rfl⟩ := exists_cyclePerm_of_isCycle τ hτ
      rw [matchingWeight_cyclePerm_sub d a b c hc]
      exact hgain m hm c hc
    · intro π ρ hd _hπ hπ0 hρ0
      rw [matchingWeight_mul_sub_of_disjoint d a b hd, hπ0, hρ0, add_zero]

/-! ### Distance-Matrix Characterization of Equilibrium -/

private lemma matchingWeight_sub_swap_apply {α β : Type*} {n : ℕ} (d : α → β → ℝ)
    (a : Fin n → α) (b : Fin n → β) (σ : Equiv.Perm (Fin n)) {i k : Fin n} (hik : i ≠ k) :
    matchingWeight d a b σ - matchingWeight d a b (σ * Equiv.swap i k) =
      (d (a i) (b (σ i)) + d (a k) (b (σ k))) -
        (d (a i) (b (σ k)) + d (a k) (b (σ i))) := by
  rw [matchingWeight_def, matchingWeight_def]
  have hmem_i : i ∈ Finset.univ := Finset.mem_univ i
  have hmem_k : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
  have hL : ∑ r : Fin n, d (a r) (b (σ r)) =
      d (a i) (b (σ i)) + (d (a k) (b (σ k)) +
        ∑ r ∈ (Finset.univ.erase i).erase k, d (a r) (b (σ r))) := by
    rw [← Finset.add_sum_erase _ _ hmem_i, ← Finset.add_sum_erase _ _ hmem_k]
  have hR : ∑ r : Fin n, d (a r) (b ((σ * Equiv.swap i k) r)) =
      d (a i) (b (σ k)) + (d (a k) (b (σ i)) +
        ∑ r ∈ (Finset.univ.erase i).erase k, d (a r) (b (σ r))) := by
    rw [← Finset.add_sum_erase _ _ hmem_i, ← Finset.add_sum_erase _ _ hmem_k,
      Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    congr 2
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hri hrk]
  linarith

private lemma distMatrix_rect_of_isBalancedMatching {α β : Type*} {n : ℕ}
    {d : α → β → ℝ} {a : Fin n → α} {b : Fin n → β} (hM : IsBalancedMatching d a b)
    (i k j l : Fin n) :
    distMatrix d a b i j + distMatrix d a b k l =
      distMatrix d a b i l + distMatrix d a b k j := by
  simp only [distMatrix_apply]
  by_cases hik : i = k
  · subst hik; rw [add_comm]
  · by_cases hjl : j = l
    · subst hjl; rfl
    · let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i j
      let σ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ k) l * σ₁
      have hσ₁k_ne_j : σ₁ k ≠ j := by
        simpa [σ₁] using σ₁.injective.ne (Ne.symm hik)
      have hσi : σ i = j := by
        simp [σ, σ₁, Equiv.swap_apply_of_ne_of_ne hσ₁k_ne_j.symm hjl]
      have hσk : σ k = l := by
        simp [σ]
      have hwt := (isBalancedMatching_iff_forall_eq.mp hM) σ (σ * Equiv.swap i k)
      have hsub := matchingWeight_sub_swap_apply d a b σ hik
      rw [hwt, sub_self, hσi, hσk] at hsub
      linarith

/-- All $2 \times 2$ alternating differences of `distMatrix d a b` vanish if and only if
`distMatrix d a b` decomposes additively as `α' i + β' j`. -/
theorem distMatrix_rect_iff_additive {α β : Type*} {n : ℕ}
    (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β) :
    (∀ i k j l : Fin n,
      distMatrix d a b i j + distMatrix d a b k l =
        distMatrix d a b i l + distMatrix d a b k j) ↔
      ∃ (α' β' : Fin n → ℝ), ∀ i j : Fin n, distMatrix d a b i j = α' i + β' j := by
  constructor
  · intro hrect
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i⟩
    · let z : Fin n := ⟨0, hn⟩
      refine ⟨fun i ↦ distMatrix d a b i z,
        fun j ↦ distMatrix d a b z j - distMatrix d a b z z, fun i j ↦ ?_⟩
      linarith [hrect i z j z]
  · rintro ⟨α', β', hadd⟩ i k j l
    rw [hadd i j, hadd k l, hadd i l, hadd k j]
    ring

private lemma isBalancedMatching_of_additive {α β : Type*} {n : ℕ}
    {d : α → β → ℝ} {a : Fin n → α} {b : Fin n → β}
    (hadd : ∃ (α' β' : Fin n → ℝ), ∀ i j : Fin n, distMatrix d a b i j = α' i + β' j) :
    IsBalancedMatching d a b := by
  obtain ⟨α', β', h⟩ := hadd
  rw [isBalancedMatching_iff]
  intro σ
  rw [matchingWeight_def, matchingWeight_one]
  calc
    ∑ i : Fin n, d (a i) (b (σ i))
        = ∑ i : Fin n, (α' i + β' (σ i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simpa [distMatrix_apply] using h i (σ i)
    _ = (∑ i : Fin n, α' i) + (∑ i : Fin n, β' (σ i)) := Finset.sum_add_distrib
    _ = (∑ i : Fin n, α' i) + (∑ i : Fin n, β' i) := by
          congr 1
          exact Fintype.sum_bijective σ σ.bijective _ _ fun _ ↦ rfl
    _ = ∑ i : Fin n, (α' i + β' i) := Finset.sum_add_distrib.symm
    _ = ∑ i : Fin n, d (a i) (b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simpa [distMatrix_apply] using (h i i).symm

/-- A matching is balanced if and only if every $2 \times 2$ alternating difference of
`distMatrix d a b` vanishes. -/
theorem isBalancedMatching_iff_distMatrix_rect {α β : Type*} {n : ℕ}
    (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β) :
    IsBalancedMatching d a b ↔
      ∀ i k j l : Fin n,
        distMatrix d a b i j + distMatrix d a b k l =
          distMatrix d a b i l + distMatrix d a b k j :=
  ⟨distMatrix_rect_of_isBalancedMatching,
    fun hrect ↦ isBalancedMatching_of_additive ((distMatrix_rect_iff_additive d a b).mp hrect)⟩

/-- A matching is balanced if and only if its distance matrix decomposes additively as
`α' i + β' j`. -/
theorem isBalancedMatching_iff_additive {α β : Type*} {n : ℕ}
    (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β) :
    IsBalancedMatching d a b ↔
      ∃ (α' β' : Fin n → ℝ), ∀ i j : Fin n, distMatrix d a b i j = α' i + β' j :=
  (isBalancedMatching_iff_distMatrix_rect d a b).trans (distMatrix_rect_iff_additive d a b)

/-- Equivalence of equilibrium, vanishing of $2 \times 2$ alternating distance-matrix
differences, and additive decomposition of the distance matrix. -/
theorem isBalancedMatching_tfae_distMatrix {α β : Type*} {n : ℕ}
    (d : α → β → ℝ) (a : Fin n → α) (b : Fin n → β) :
    [ IsBalancedMatching d a b,
      ∀ i k j l : Fin n,
        distMatrix d a b i j + distMatrix d a b k l =
          distMatrix d a b i l + distMatrix d a b k j,
      ∃ (α' β' : Fin n → ℝ), ∀ i j : Fin n, distMatrix d a b i j = α' i + β' j ].TFAE := by
  refine List.tfae_of_forall (b := IsBalancedMatching d a b) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isBalancedMatching_iff_distMatrix_rect d a b).symm
  · exact (isBalancedMatching_iff_additive d a b).symm

/-! ### Level-Set Characterization and Strip Boundary -/

/-- A matching is balanced if and only if for every pair of red points `a i, a k`, all blue
points lie on a common level set of `redDiffFun d a i k`. -/
theorem isBalancedMatching_iff_forall_redDiffFun_const {X : Type*} {n : ℕ}
    (d : X → X → ℝ) (a b : Fin n → X) :
    IsBalancedMatching d a b ↔
      ∀ i k : Fin n, ∃ lam : ℝ, ∀ j : Fin n, redDiffFun d a i k (b j) = lam := by
  rw [isBalancedMatching_iff_distMatrix_rect]
  simp only [distMatrix_apply, redDiffFun_apply]
  constructor
  · intro h i k
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun j ↦ Fin.elim0 j⟩
    · let z : Fin n := ⟨0, hn⟩
      refine ⟨d (a i) (b z) - d (a k) (b z), fun j ↦ ?_⟩
      linarith [h i k j z]
  · intro h i k j l
    obtain ⟨lam, hlam⟩ := h i k
    linarith [hlam j, hlam l]

/-- A matching is balanced if and only if for every pair of blue points `b j, b l`, all red
points lie on a common level set of `blueDiffFun d b j l`. -/
theorem isBalancedMatching_iff_forall_blueDiffFun_const {X : Type*} {n : ℕ}
    (d : X → X → ℝ) (a b : Fin n → X) :
    IsBalancedMatching d a b ↔
      ∀ j l : Fin n, ∃ mu : ℝ, ∀ i : Fin n, blueDiffFun d b j l (a i) = mu := by
  rw [isBalancedMatching_iff_distMatrix_rect]
  simp only [distMatrix_apply, blueDiffFun_apply]
  constructor
  · intro h j l
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun i ↦ Fin.elim0 i⟩
    · let z : Fin n := ⟨0, hn⟩
      refine ⟨d (a z) (b j) - d (a z) (b l), fun i ↦ ?_⟩
      linarith [h i z j l]
  · intro h i k j l
    obtain ⟨mu, hmu⟩ := h j l
    linarith [hmu i, hmu k]

/-- In equilibrium, every blue point attains the common boundary value of `redDiffFun d a i k`
at both `b i` and `b k`. -/
theorem redDiffFun_eq_on_blue_of_isBalancedMatching {X : Type*} {n : ℕ}
    {d : X → X → ℝ} {a b : Fin n → X} (hM : IsBalancedMatching d a b) (i k j : Fin n) :
    redDiffFun d a i k (b j) = redDiffFun d a i k (b i) ∧
      redDiffFun d a i k (b j) = redDiffFun d a i k (b k) := by
  obtain ⟨lam, hlam⟩ := (isBalancedMatching_iff_forall_redDiffFun_const d a b).mp hM i k
  exact ⟨(hlam j).trans (hlam i).symm, (hlam j).trans (hlam k).symm⟩

/-- In equilibrium, every blue point `b j` lies in every strip `SSet d a b i k`. -/
theorem mem_SSet_of_isBalancedMatching {X : Type*} {n : ℕ}
    {d : X → X → ℝ} {a b : Fin n → X} (hM : IsBalancedMatching d a b) (i k j : Fin n) :
    b j ∈ SSet d a b i k := by
  rw [mem_SSet_iff]
  have ⟨hi, hk⟩ := redDiffFun_eq_on_blue_of_isBalancedMatching hM i k j
  simp only [redDiffFun_apply] at hi hk
  exact ⟨hk.ge, hi.le⟩

/-! ### Squared Euclidean Equilibrium -/

/-- Alternating difference identity for squared Euclidean distance in the plane. -/
theorem sqDist_rect_alternating_eq_inner (a b c d' : EuclideanSpace ℝ (Fin 2)) :
    sqDist a b + sqDist c d' - sqDist a d' - sqDist c b = -2 * ⟪a - c, b - d'⟫_ℝ := by
  simp only [sqDist_eq_norm_sq, norm_sub_sq_real, inner_sub_left, inner_sub_right]
  ring

/-- For squared Euclidean distance, a matching is balanced if and only if every red difference
`a i - a k` is orthogonal to every blue difference `b j - b l`. -/
theorem isBalancedMatching_sqDist_iff_inner_eq_zero {n : ℕ}
    (a b : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsBalancedMatching sqDist a b ↔ ∀ i k j l : Fin n, ⟪a i - a k, b j - b l⟫_ℝ = 0 := by
  rw [isBalancedMatching_iff_distMatrix_rect]
  simp only [distMatrix_apply]
  refine ⟨fun h i k j l ↦ ?_, fun h i k j l ↦ ?_⟩
  · have halt := sqDist_rect_alternating_eq_inner (a i) (b j) (a k) (b l)
    have h0 : sqDist (a i) (b j) + sqDist (a k) (b l) -
        sqDist (a i) (b l) - sqDist (a k) (b j) = 0 := by
      linarith [h i k j l]
    linarith
  · have halt := sqDist_rect_alternating_eq_inner (a i) (b j) (a k) (b l)
    rw [h i k j l, mul_zero] at halt
    linarith

/-- For squared Euclidean distance, a matching is balanced if and only if the difference spans
`diffSpan a` and `diffSpan b` are orthogonal. -/
theorem isBalancedMatching_sqDist_iff_isOrtho {n : ℕ}
    (a b : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsBalancedMatching sqDist a b ↔ Submodule.IsOrtho (diffSpan a) (diffSpan b) := by
  rw [isBalancedMatching_sqDist_iff_inner_eq_zero, diffSpan_def, diffSpan_def,
    Submodule.isOrtho_span]
  constructor
  · rintro h u ⟨i, k, rfl⟩ v ⟨j, l, rfl⟩
    exact h i k j l
  · intro h i k j l
    exact h ⟨i, k, rfl⟩ ⟨j, l, rfl⟩

/-- The pairwise difference span `diffSpan p` coincides with `vectorSpan ℝ (Set.range p)`. -/
theorem diffSpan_eq_vectorSpan_range {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (p : Fin n → V) :
    diffSpan p = vectorSpan ℝ (Set.range p) := by
  rw [diffSpan_def, vectorSpan_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_vsub, Set.mem_range, vsub_eq_sub]
  constructor
  · rintro ⟨i, k, rfl⟩
    exact ⟨p i, ⟨i, rfl⟩, p k, ⟨k, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    exact ⟨i, k, rfl⟩

private lemma diffSpan_eq_top_of_not_collinear {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} (hnc : ¬Collinear ℝ (Set.range p)) :
    diffSpan p = ⊤ := by
  rw [diffSpan_eq_vectorSpan_range]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_euclideanSpace_fin]
  have hgt : 1 < Module.finrank ℝ (vectorSpan ℝ (Set.range p)) := by
    rw [collinear_iff_finrank_le_one] at hnc
    exact Nat.lt_of_not_ge hnc
  have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) ≤ 2 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (vectorSpan ℝ (Set.range p))
  omega

/-- If a squared Euclidean matching is balanced and the red points are not collinear, then all
blue points coincide. -/
theorem all_blue_eq_of_not_collinear_red_sqDist {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)} (hM : IsBalancedMatching sqDist a b)
    (hnc : ¬Collinear ℝ (Set.range a)) (j l : Fin n) : b j = b l := by
  have hortho : Submodule.IsOrtho (diffSpan a) (diffSpan b) :=
    (isBalancedMatching_sqDist_iff_isOrtho a b).mp hM
  rw [diffSpan_eq_top_of_not_collinear hnc, Submodule.isOrtho_top_left] at hortho
  have hmem : b j - b l ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hortho]
    exact sub_mem_diffSpan b j l
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem)

/-- If a squared Euclidean matching is balanced and the blue points are not collinear, then all
red points coincide. -/
theorem all_red_eq_of_not_collinear_blue_sqDist {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)} (hM : IsBalancedMatching sqDist a b)
    (hnc : ¬Collinear ℝ (Set.range b)) (i k : Fin n) : a i = a k := by
  have hortho : Submodule.IsOrtho (diffSpan b) (diffSpan a) :=
    ((isBalancedMatching_sqDist_iff_isOrtho a b).mp hM).symm
  rw [diffSpan_eq_top_of_not_collinear hnc, Submodule.isOrtho_top_left] at hortho
  have hmem : a i - a k ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hortho]
    exact sub_mem_diffSpan a i k
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem)

/-- If a squared Euclidean matching is balanced and both color classes have at least two distinct
locations, then both color classes are collinear and their difference spans are orthogonal. -/
theorem collinear_and_isOrtho_of_nontrivial_sqDist {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)} (hM : IsBalancedMatching sqDist a b)
    (ha : (Set.range a).Nontrivial) (hb : (Set.range b).Nontrivial) :
    Collinear ℝ (Set.range a) ∧ Collinear ℝ (Set.range b) ∧
      Submodule.IsOrtho (diffSpan a) (diffSpan b) := by
  refine ⟨?_, ?_, (isBalancedMatching_sqDist_iff_isOrtho a b).mp hM⟩
  · by_contra hnc
    obtain ⟨_, ⟨j, rfl⟩, _, ⟨l, rfl⟩, hjl⟩ := hb
    exact hjl (all_blue_eq_of_not_collinear_red_sqDist hM hnc j l)
  · by_contra hnc
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨k, rfl⟩, hik⟩ := ha
    exact hik (all_red_eq_of_not_collinear_blue_sqDist hM hnc i k)

/-- If the difference spans `diffSpan a` and `diffSpan b` are orthogonal, then the matching is
balanced for squared Euclidean distance. -/
theorem isBalancedMatching_sqDist_of_isOrtho {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h_ortho : Submodule.IsOrtho (diffSpan a) (diffSpan b)) :
    IsBalancedMatching sqDist a b :=
  (isBalancedMatching_sqDist_iff_isOrtho a b).mpr h_ortho

/-- Any configuration in which both color classes are collinear with orthogonal difference spans
yields a balanced matching for squared Euclidean distance. -/
theorem isBalancedMatching_sqDist_of_collinear_isOrtho {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)}
    (ha : Collinear ℝ (Set.range a)) (hb : Collinear ℝ (Set.range b))
    (h_ortho : Submodule.IsOrtho (diffSpan a) (diffSpan b)) :
    IsBalancedMatching sqDist a b := by
  rw [isBalancedMatching_sqDist_iff_inner_eq_zero]
  intro i k j l
  obtain ⟨p₀, u, hu⟩ := (collinear_iff_exists_forall_eq_smul_vadd (Set.range a)).mp ha
  obtain ⟨q₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (Set.range b)).mp hb
  obtain ⟨ri, hri⟩ := hu (a i) ⟨i, rfl⟩
  obtain ⟨rk, hrk⟩ := hu (a k) ⟨k, rfl⟩
  obtain ⟨sj, hsj⟩ := hv (b j) ⟨j, rfl⟩
  obtain ⟨sl, hsl⟩ := hv (b l) ⟨l, rfl⟩
  have ha_sub : a i - a k = (ri - rk) • u := by
    rw [hri, hrk, vadd_eq_add, vadd_eq_add]
    module
  have hb_sub : b j - b l = (sj - sl) • v := by
    rw [hsj, hsl, vadd_eq_add, vadd_eq_add]
    module
  rw [ha_sub, hb_sub]
  exact h_ortho.inner_eq
    (by rw [← ha_sub]; exact sub_mem_diffSpan a i k)
    (by rw [← hb_sub]; exact sub_mem_diffSpan b j l)

/-- When both color classes have at least two distinct points, a squared Euclidean matching is
balanced if and only if both color classes are collinear and their difference spans are
orthogonal. -/
theorem isBalancedMatching_sqDist_iff_collinear_and_isOrtho_of_nontrivial {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)}
    (ha : (Set.range a).Nontrivial) (hb : (Set.range b).Nontrivial) :
    IsBalancedMatching sqDist a b ↔
      Collinear ℝ (Set.range a) ∧ Collinear ℝ (Set.range b) ∧
        Submodule.IsOrtho (diffSpan a) (diffSpan b) :=
  ⟨fun hM ↦ collinear_and_isOrtho_of_nontrivial_sqDist hM ha hb,
    fun ⟨_, _, hortho⟩ ↦ isBalancedMatching_sqDist_of_isOrtho hortho⟩

end Papers.arxiv_2607_10070
