module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Radisic, "Optimal Equivariant
   Matchings on the 6-Cube with an Application to the King Wen Sequence", arXiv:2601.07175 (v3),
   https://arxiv.org/abs/2601.07175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07175.KingWen

import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted Energy Phase Transition and Arithmetic Obstruction on Hypercubes

This module formalizes (under standard Lean axioms) the weighted energy functional `E_{α,β}`
from Section 1.1 (`thm:weightedintro`), Section 4.4 (`thm:phase`), and Figure 4 of Radisic
(`arXiv:2601.07175v3`), global optimality across the phase boundary `α = β` on `Hexagram`, and
the Section 5.5 arithmetic obstruction (`8 ∣ 2 * m`) governing nondegenerate tie profiles in even
dimensions.

## Main definitions

* `Papers.arxiv_2601_07175.weightedEnergy`: Weighted pairing energy
  `α * |(hammingNorm h : ℝ) - (hammingNorm h' : ℝ)| + β * (hammingDist h h' : ℝ)`.
* `Papers.arxiv_2601_07175.matchingWeightedEnergy`: Total undirected edge-sum of
  `weightedEnergy α β` over a subgraph `M` of `⊤ : SimpleGraph (CubeVertex n)`.

## Main results

* `Papers.arxiv_2601_07175.phase_stable_optimality_iff`,
  `Papers.arxiv_2601_07175.phase_stable_optimality`,
  `Papers.arxiv_2601_07175.phase_boundary_tie`,
  `Papers.arxiv_2601_07175.phase_below_boundary`: Local comparison on generic distance-4
  hexagrams (`4 * β` vs `2 * α + 2 * β`), proving reversal is strictly favored for `β < α`,
  ties at `α = β`, and loses to `cubeCompRev` for `α < β`.
* `Papers.arxiv_2601_07175.reversePriorityMatching_six_weightedEnergy_le`,
  `Papers.arxiv_2601_07175.reversePriorityMatching_six_weightedEnergy_unique_optimal`,
  `Papers.arxiv_2601_07175.kingWenMatching_weightedEnergy_unique_optimal`,
  `Papers.arxiv_2601_07175.matchingWeightedEnergy_boundary_tie`,
  `Papers.arxiv_2601_07175.k4OptimalMatching_six_weightedEnergy_unique_optimal`: Global phase
  transition between `reversePriorityMatching` / `kingWenMatching` (`β < α`), the tie at
  `α = β`, and `k4OptimalMatching` (`α < β`) among all `IsOrbitMatching` perfect matchings.
* `Papers.arxiv_2601_07175.exists_tie_profile_iff_eight_dvd`,
  `Papers.arxiv_2601_07175.exists_nondegenerate_tie_profile_iff_eight_dvd`,
  `Papers.arxiv_2601_07175.not_exists_tie_profile_hexagram`,
  `Papers.arxiv_2601_07175.exists_tie_profile_eight`: Characterization of even dimensions
  `2 * m` admitting simultaneous tie profiles `hammingDist h (cubeRev h) = m` and
  `hammingNorm h = m` as `8 ∣ 2 * m`, ruling out `n = 6` and witnessing `n = 8`.
-/

public section

namespace Papers.arxiv_2601_07175

open SimpleGraph

/-! ### Private Mirror-Pair Helpers in Even Dimension -/

private def halfLeftIdx {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨i.val, by omega⟩

private def halfRightIdx {m : ℕ} (i : Fin m) : Fin (2 * m) :=
  ⟨2 * m - 1 - i.val, by omega⟩

private lemma fin_rev_halfLeftIdx {m : ℕ} (i : Fin m) :
    Fin.rev (halfLeftIdx i) = halfRightIdx i := by
  ext
  simp [Fin.rev, halfLeftIdx, halfRightIdx]
  omega

private lemma fin_rev_halfRightIdx {m : ℕ} (i : Fin m) :
    Fin.rev (halfRightIdx i) = halfLeftIdx i := by
  ext
  simp [Fin.rev, halfLeftIdx, halfRightIdx]
  omega

private def sumHalfEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun := Sum.elim halfLeftIdx halfRightIdx
  invFun k :=
    if hk : k.val < m then Sum.inl ⟨k.val, hk⟩
    else Sum.inr ⟨2 * m - 1 - k.val, by omega⟩
  left_inv x := by
    rcases x with i | i
    · simp [halfLeftIdx, i.isLt]
    · have hge : ¬(2 * m - 1 - i.val < m) := by omega
      simp only [Sum.elim_inr, halfRightIdx, hge, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  right_inv k := by
    by_cases hk : k.val < m
    · simp only [hk, ↓reduceDIte, Sum.elim_inl, halfLeftIdx]
    · simp only [hk, ↓reduceDIte, Sum.elim_inr, halfRightIdx]
      exact Fin.ext (by dsimp only; omega)

private lemma sum_fin_two_mul (m : ℕ) (f : Fin (2 * m) → ℕ) :
    ∑ k : Fin (2 * m), f k = ∑ i : Fin m, (f (halfLeftIdx i) + f (halfRightIdx i)) := by
  rw [← Fintype.sum_equiv (sumHalfEquiv m) (fun x ↦ f (sumHalfEquiv m x)) f (fun _ ↦ rfl)]
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

private lemma hammingDist_cubeRev_two_mul {m : ℕ} (h : CubeVertex (2 * m)) :
    hammingDist h (cubeRev h) =
      2 * (Finset.univ.filter fun i : Fin m ↦
        h (halfLeftIdx i) ≠ h (halfRightIdx i)).card := by
  rw [hammingDist, Finset.card_filter, sum_fin_two_mul, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [cubeRev_apply, fin_rev_halfLeftIdx, fin_rev_halfRightIdx]
  have hcomm : (h (halfRightIdx i) ≠ h (halfLeftIdx i)) ↔
      (h (halfLeftIdx i) ≠ h (halfRightIdx i)) := ne_comm
  simp only [hcomm]
  split_ifs <;> omega

private lemma mirrorPair_weight_eq (a b : Fin 2) :
    (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) =
      (if a ≠ b then 1 else 0) + 2 * (if a = 1 ∧ b = 1 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma hammingNorm_two_mul {m : ℕ} (h : CubeVertex (2 * m)) :
    hammingNorm h =
      (Finset.univ.filter fun i : Fin m ↦ h (halfLeftIdx i) ≠ h (halfRightIdx i)).card +
      2 * (Finset.univ.filter fun i : Fin m ↦
        h (halfLeftIdx i) = 1 ∧ h (halfRightIdx i) = 1).card := by
  rw [hammingNorm_cubeVertex_eq_card_eq_one, Finset.card_filter, sum_fin_two_mul,
    Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mirrorPair_weight_eq (h (halfLeftIdx i)) (h (halfRightIdx i))

private lemma mirrorPair_counts_sum_le {m : ℕ} (h : CubeVertex (2 * m)) :
    (Finset.univ.filter fun i : Fin m ↦ h (halfLeftIdx i) ≠ h (halfRightIdx i)).card +
    (Finset.univ.filter fun i : Fin m ↦
      h (halfLeftIdx i) = 1 ∧ h (halfRightIdx i) = 1).card ≤ m := by
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin m ↦ h (halfLeftIdx i) ≠ h (halfRightIdx i))
      (Finset.univ.filter fun i : Fin m ↦
        h (halfLeftIdx i) = 1 ∧ h (halfRightIdx i) = 1) := by
    rw [Finset.disjoint_filter]
    intro i _ hne ⟨h1, h2⟩
    exact hne (h1.trans h2.symm)
  rw [← Finset.card_union_of_disjoint hdisj]
  calc
    ((Finset.univ.filter fun i : Fin m ↦ h (halfLeftIdx i) ≠ h (halfRightIdx i)) ∪
      (Finset.univ.filter fun i : Fin m ↦
        h (halfLeftIdx i) = 1 ∧ h (halfRightIdx i) = 1)).card ≤
      (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
    _ = m := Finset.card_fin m

/-! ### Weighted Energy $E_{\alpha,\beta}$ and Local Phase Boundary -/

/-- Weighted pairing energy `E_{α,β}(h, h') = α |w(h) - w(h')| + β d_H(h, h')`. -/
noncomputable def weightedEnergy (α β : ℝ) {n : ℕ} (h h' : CubeVertex n) : ℝ :=
  α * |(hammingNorm h : ℝ) - (hammingNorm h' : ℝ)| + β * (hammingDist h h' : ℝ)

/-- Definitional unfolding of `weightedEnergy`. -/
theorem weightedEnergy_def (α β : ℝ) {n : ℕ} (h h' : CubeVertex n) :
    weightedEnergy α β h h' =
      α * |(hammingNorm h : ℝ) - (hammingNorm h' : ℝ)| + β * (hammingDist h h' : ℝ) := by
  rfl

/-- `weightedEnergy α β` is symmetric in the two vertices. -/
theorem weightedEnergy_symm (α β : ℝ) {n : ℕ} (h h' : CubeVertex n) :
    weightedEnergy α β h h' = weightedEnergy α β h' h := by
  simp only [weightedEnergy_def, abs_sub_comm, hammingDist_comm]

/-- Reversal preserves Hamming weight, so `weightedEnergy α β h (cubeRev h)` reduces to the
Hamming term `β * d_H(h, cubeRev h)`. -/
theorem weightedEnergy_cubeRev (α β : ℝ) {n : ℕ} (h : CubeVertex n) :
    weightedEnergy α β h (cubeRev h) = β * (hammingDist h (cubeRev h) : ℝ) := by
  simp [weightedEnergy_def, hammingNorm_cubeRev]

private lemma weightedEnergy_cubeComp_eq (α β : ℝ) {n : ℕ} (h : CubeVertex n) :
    weightedEnergy α β h (cubeComp h) =
      α * |(hammingNorm h : ℝ) - ((n - hammingNorm h : ℕ) : ℝ)| + β * (n : ℝ) := by
  rw [weightedEnergy_def, hammingNorm_cubeComp, hammingDist_cubeComp]

private lemma weightedEnergy_cubeCompRev_eq (α β : ℝ) {n : ℕ} (h : CubeVertex n) :
    weightedEnergy α β h (cubeCompRev h) =
      α * |(hammingNorm h : ℝ) - ((n - hammingNorm h : ℕ) : ℝ)| +
        β * (hammingDist h (cubeCompRev h) : ℝ) := by
  rw [weightedEnergy_def, hammingNorm_cubeCompRev]

/-- Any hexagram `h` with `hammingDist h (cubeRev h) = 4` has Hamming weight `2` or `4`. -/
theorem hammingNorm_mem_two_or_four_of_hammingDist_cubeRev_eq_four {h : Hexagram}
    (hd : hammingDist h (cubeRev h) = 4) :
    hammingNorm h = 2 ∨ hammingNorm h = 4 := by
  have hdist := hammingDist_cubeRev_two_mul (m := 3) h
  have hnorm := hammingNorm_two_mul (m := 3) h
  have hle := mirrorPair_counts_sum_le (m := 3) h
  change hammingDist h (cubeRev h) = _ at hdist
  change hammingNorm h = _ at hnorm
  omega

/-- On any hexagram with `hammingDist h (cubeRev h) = 4`, the reversal energy is `4 * β`. -/
theorem weightedEnergy_cubeRev_of_distFour (α β : ℝ) {h : Hexagram}
    (hd : hammingDist h (cubeRev h) = 4) :
    weightedEnergy α β h (cubeRev h) = 4 * β := by
  rw [weightedEnergy_cubeRev, hd]
  norm_num
  ring

/-- On any hexagram with `hammingDist h (cubeRev h) = 4`, the `cubeCompRev` energy is
`2 * α + 2 * β`. -/
theorem weightedEnergy_cubeCompRev_of_distFour (α β : ℝ) {h : Hexagram}
    (hd : hammingDist h (cubeRev h) = 4) :
    weightedEnergy α β h (cubeCompRev h) = 2 * α + 2 * β := by
  have hsum : hammingDist h (cubeRev h) + hammingDist h (cubeCompRev h) = 6 :=
    hammingDist_cubeRev_add_cubeCompRev h
  have hdcr : hammingDist h (cubeCompRev h) = 2 := by omega
  have hw := hammingNorm_mem_two_or_four_of_hammingDist_cubeRev_eq_four hd
  rw [weightedEnergy_cubeCompRev_eq, hdcr]
  rcases hw with hw2 | hw4
  · rw [hw2]
    norm_num
    ring
  · rw [hw4]
    norm_num
    ring

private lemma hammingDist_cubeRev_generic_hexagram {h : Hexagram}
    (hp : ¬IsPalindrome h) (ha : ¬IsAntiSymmetric h) :
    hammingDist h (cubeRev h) = 2 ∨ hammingDist h (cubeRev h) = 4 := by
  have hdist := hammingDist_cubeRev_two_mul (m := 3) h
  have hle := mirrorPair_counts_sum_le (m := 3) h
  have hne0 : hammingDist h (cubeRev h) ≠ 0 := fun h0 ↦
    hp ((isPalindrome_iff_eq_cubeRev h).mpr (hammingDist_eq_zero.mp h0))
  have hne6 : hammingDist h (cubeRev h) ≠ 6 :=
    (hammingDist_cubeRev_eq_iff h).not.mpr ha
  change hammingDist h (cubeRev h) = _ at hdist
  omega

/-- On a generic hexagram, `cubeCompRev` strictly improves pure Hamming distance over `cubeRev`
if and only if `hammingDist h (cubeRev h) = 4`. -/
theorem hammingDist_cubeCompRev_lt_cubeRev_iff {h : Hexagram}
    (hp : ¬IsPalindrome h) (ha : ¬IsAntiSymmetric h) :
    hammingDist h (cubeCompRev h) < hammingDist h (cubeRev h) ↔
      hammingDist h (cubeRev h) = 4 := by
  have hsum : hammingDist h (cubeRev h) + hammingDist h (cubeCompRev h) = 6 :=
    hammingDist_cubeRev_add_cubeCompRev h
  rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
  · constructor <;> intro hlt <;> omega
  · constructor <;> intro _ <;> omega

/-- On a hexagram with `hammingDist h (cubeRev h) = 4`, `cubeRev` has strictly smaller weighted
energy than `cubeCompRev` if and only if `β < α`. -/
theorem phase_stable_optimality_iff (α β : ℝ) {h : Hexagram}
    (hd : hammingDist h (cubeRev h) = 4) :
    weightedEnergy α β h (cubeRev h) < weightedEnergy α β h (cubeCompRev h) ↔ β < α := by
  rw [weightedEnergy_cubeRev_of_distFour α β hd, weightedEnergy_cubeCompRev_of_distFour α β hd]
  constructor <;> intro hcmp <;> linarith

/-- Whenever `β < α` and `cubeCompRev h ≠ h` strictly improves pure Hamming distance over
`cubeRev`, `priorityPartner h` has strictly smaller weighted energy than `cubeCompRev h` (in
particular for all `0 < α, 0 < β` with `β < α`). Here `cubeCompRev h ≠ h` excludes anti-symmetric
vertices where `cubeCompRev` is the identity rather than a matching pairing. -/
theorem phase_stable_optimality {α β : ℝ} (hgt : β < α)
    {h : Hexagram} (hne : cubeCompRev h ≠ h)
    (himp : hammingDist h (cubeCompRev h) < hammingDist h (cubeRev h)) :
    weightedEnergy α β h (priorityPartner h) < weightedEnergy α β h (cubeCompRev h) := by
  have hp : ¬IsPalindrome h := by
    intro hpal
    rw [(isPalindrome_def h).mp hpal, hammingDist_self] at himp
    exact Nat.not_lt_zero _ himp
  have ha : ¬IsAntiSymmetric h := by
    intro hant
    exact hne ((cubeCompRev_eq_self_iff h).mpr
      ((isAntiSymmetric_iff_cubeRev_eq_cubeComp h).mp hant))
  have hd : hammingDist h (cubeRev h) = 4 :=
    (hammingDist_cubeCompRev_lt_cubeRev_iff hp ha).mp himp
  rw [priorityPartner_of_not_isPalindrome hp]
  exact (phase_stable_optimality_iff α β hd).mpr hgt

/-- Without excluding anti-symmetric vertices (`cubeCompRev h = h`), the inequality
`weightedEnergy α β h (priorityPartner h) < weightedEnergy α β h (cubeCompRev h)` fails on
anti-symmetric hexagrams such as `(0, 0, 0, 1, 1, 1)`. -/
theorem not_forall_phase_stable_optimality_unguarded :
    ¬ ∀ (α β : ℝ), 0 < α → 0 < β → β < α →
      ∀ h : Hexagram, hammingDist h (cubeCompRev h) < hammingDist h (cubeRev h) →
        weightedEnergy α β h (priorityPartner h) < weightedEnergy α β h (cubeCompRev h) := by
  intro hall
  let h : Hexagram := fun i ↦ if i.val < 3 then 0 else 1
  have ha : IsAntiSymmetric h := by
    intro i
    fin_cases i <;> decide
  have hnp : ¬IsPalindrome h := not_isPalindrome_of_isAntiSymmetric (by omega : 1 ≤ 6) ha
  have hcr : cubeCompRev h = h :=
    (cubeCompRev_eq_self_iff h).mpr ((isAntiSymmetric_iff_cubeRev_eq_cubeComp h).mp ha)
  have hdcr : hammingDist h (cubeCompRev h) = 0 := by
    rw [hcr, hammingDist_self]
  have hdr : hammingDist h (cubeRev h) = 6 := (hammingDist_cubeRev_eq_iff h).mpr ha
  have hlt := hall 2 1 (by norm_num) (by norm_num) (by norm_num) h (by omega)
  rw [priorityPartner_of_not_isPalindrome hnp, weightedEnergy_cubeRev, hdr, hcr] at hlt
  have hzero : weightedEnergy 2 1 h h = 0 := by
    simp [weightedEnergy_def]
  rw [hzero] at hlt
  norm_num at hlt

/-- At the phase boundary `α = β`, `cubeRev` and `cubeCompRev` have equal weighted energy on
every distance-4 generic hexagram. -/
theorem phase_boundary_tie {α β : ℝ} (heq : α = β) {h : Hexagram}
    (hd : hammingDist h (cubeRev h) = 4) :
    weightedEnergy α β h (cubeRev h) = weightedEnergy α β h (cubeCompRev h) := by
  rw [weightedEnergy_cubeRev_of_distFour α β hd, weightedEnergy_cubeCompRev_of_distFour α β hd]
  linarith

/-- Below the phase boundary (`α < β`), `cubeCompRev` has strictly smaller weighted energy than
`cubeRev` on every distance-4 generic hexagram. -/
theorem phase_below_boundary {α β : ℝ} (hlt : α < β) {h : Hexagram}
    (hd : hammingDist h (cubeRev h) = 4) :
    weightedEnergy α β h (cubeCompRev h) < weightedEnergy α β h (cubeRev h) := by
  rw [weightedEnergy_cubeRev_of_distFour α β hd, weightedEnergy_cubeCompRev_of_distFour α β hd]
  linarith

/-! ### Global Matching Weighted Energy across the Phase Boundary -/

/-- Total undirected weighted energy of a subgraph `M` of `⊤ : SimpleGraph (CubeVertex n)`. -/
noncomputable def matchingWeightedEnergy (α β : ℝ) {n : ℕ}
    (M : Subgraph (⊤ : SimpleGraph (CubeVertex n))) : ℝ := by
  classical
  exact ∑ e ∈ M.spanningCoe.edgeFinset,
    Sym2.lift ⟨weightedEnergy α β, weightedEnergy_symm α β⟩ e

/-- Definitional unfolding of `matchingWeightedEnergy` for any `Fintype` instance on
`M.spanningCoe.edgeSet`. -/
theorem matchingWeightedEnergy_def (α β : ℝ) {n : ℕ}
    (M : Subgraph (⊤ : SimpleGraph (CubeVertex n))) [Fintype M.spanningCoe.edgeSet] :
    matchingWeightedEnergy α β M =
      ∑ e ∈ M.spanningCoe.edgeFinset,
        Sym2.lift ⟨weightedEnergy α β, weightedEnergy_symm α β⟩ e := by
  have h : matchingWeightedEnergy α β M =
      ∑ e ∈ @SimpleGraph.edgeFinset (CubeVertex n) M.spanningCoe
        (@SimpleGraph.fintypeEdgeSet (CubeVertex n) M.spanningCoe Sym2.instFintype
          (Classical.decRel M.spanningCoe.Adj)),
        Sym2.lift ⟨weightedEnergy α β, weightedEnergy_symm α β⟩ e :=
    rfl
  rw [h]
  congr!

private lemma dart_edge_fiber_card_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)).card = 2 := by
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeFinset.mp he
  have hne : (⟨(u, v), huv⟩ : G.Dart) ≠ ⟨(v, u), huv.symm⟩ := by
    intro h
    exact huv.ne (congrArg (fun d : G.Dart ↦ d.fst) h)
  have hset : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) =
      {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, SimpleGraph.Dart.edge, Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact Dart.ext _ _ (Prod.ext h1 h2)
      · right; exact Dart.ext _ _ (Prod.ext h1 h2)
    · rintro (rfl | rfl)
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
  rw [hset, Finset.card_pair hne]

/-- Twice the total weighted energy of a perfect matching `M` equals the vertex sum of
`weightedEnergy α β v (partnerOf hM v)`. -/
theorem two_mul_matchingWeightedEnergy_eq_sum (α β : ℝ) {n : ℕ}
    {M : Subgraph (⊤ : SimpleGraph (CubeVertex n))} (hM : M.IsPerfectMatching) :
    2 * matchingWeightedEnergy α β M =
      ∑ v : CubeVertex n, weightedEnergy α β v (partnerOf hM v) := by
  classical
  rw [matchingWeightedEnergy_def]
  let eDart : CubeVertex n ≃ M.spanningCoe.Dart :=
    { toFun := fun v ↦ ⟨(v, partnerOf hM v), partnerOf_spec hM v⟩
      invFun := fun d ↦ d.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (partnerOf_unique hM d.adj)) }
  have h1 : (∑ v : CubeVertex n, weightedEnergy α β v (partnerOf hM v)) =
      ∑ d : M.spanningCoe.Dart,
        Sym2.lift ⟨weightedEnergy α β, weightedEnergy_symm α β⟩ d.edge := by
    refine Fintype.sum_equiv eDart _ _ fun _ ↦ rfl
  rw [h1]
  have hmaps : ∀ d ∈ (Finset.univ : Finset M.spanningCoe.Dart),
      d.edge ∈ M.spanningCoe.edgeFinset := fun d _ ↦
    M.spanningCoe.mem_edgeFinset.mpr d.edge_mem
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hcard : (Finset.univ.filter (fun d : M.spanningCoe.Dart ↦ d.edge = e)).card = 2 :=
    dart_edge_fiber_card_aux M.spanningCoe e he
  have hconst : ∑ d ∈ Finset.univ.filter (fun d : M.spanningCoe.Dart ↦ d.edge = e),
      Sym2.lift ⟨weightedEnergy α β, weightedEnergy_symm α β⟩ d.edge =
      ∑ _ ∈ Finset.univ.filter (fun d : M.spanningCoe.Dart ↦ d.edge = e),
        Sym2.lift ⟨weightedEnergy α β, weightedEnergy_symm α β⟩ e := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [(Finset.mem_filter.mp hd).2]
  rw [hconst, Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

private lemma matchingWeightedEnergy_matchingOfInvol (α β : ℝ) {n : ℕ}
    (σ : CubeVertex n → CubeVertex n) (h_invol : Function.Involutive σ)
    (h_adj : ∀ v, (⊤ : SimpleGraph (CubeVertex n)).Adj v (σ v)) :
    2 * matchingWeightedEnergy α β (matchingOfInvol ⊤ σ h_invol h_adj) =
      ∑ v : CubeVertex n, weightedEnergy α β v (σ v) := by
  rw [two_mul_matchingWeightedEnergy_eq_sum α β
    (matchingOfInvol_isPerfectMatching ⊤ σ h_invol h_adj)]
  simp only [partnerOf_matchingOfInvol]

private lemma matchingWeightedEnergy_le_of_pointwise_le (α β : ℝ) {n : ℕ}
    (σ : CubeVertex n → CubeVertex n) (h_invol : Function.Involutive σ)
    (h_adj : ∀ v, (⊤ : SimpleGraph (CubeVertex n)).Adj v (σ v))
    (P : CubeVertex n → CubeVertex n → Prop)
    (h_le : ∀ v u, u ≠ v → P v u → weightedEnergy α β v (σ v) ≤ weightedEnergy α β v u)
    {M : Subgraph (⊤ : SimpleGraph (CubeVertex n))} (hM : M.IsPerfectMatching)
    (hMP : ∀ u v, M.Adj u v → P u v) :
    matchingWeightedEnergy α β (matchingOfInvol ⊤ σ h_invol h_adj) ≤
      matchingWeightedEnergy α β M := by
  have hsum : 2 * matchingWeightedEnergy α β (matchingOfInvol ⊤ σ h_invol h_adj) ≤
      2 * matchingWeightedEnergy α β M := by
    rw [matchingWeightedEnergy_matchingOfInvol, two_mul_matchingWeightedEnergy_eq_sum α β hM]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    exact h_le v (partnerOf hM v) (partnerOf_ne_self hM v) (hMP v _ (partnerOf_spec hM v))
  linarith

private lemma eq_matchingOfInvol_of_pointwise_lt_real (α β : ℝ) {n : ℕ}
    (σ : CubeVertex n → CubeVertex n) (h_invol : Function.Involutive σ)
    (h_adj : ∀ v, (⊤ : SimpleGraph (CubeVertex n)).Adj v (σ v))
    (P : CubeVertex n → CubeVertex n → Prop)
    (h_le : ∀ v u, u ≠ v → P v u → weightedEnergy α β v (σ v) ≤ weightedEnergy α β v u)
    (h_lt : ∀ v u, u ≠ v → u ≠ σ v → P v u →
      weightedEnergy α β v (σ v) < weightedEnergy α β v u)
    {M : Subgraph (⊤ : SimpleGraph (CubeVertex n))} (hM : M.IsPerfectMatching)
    (hMP : ∀ u v, M.Adj u v → P u v)
    (h_cost : matchingWeightedEnergy α β M ≤
      matchingWeightedEnergy α β (matchingOfInvol ⊤ σ h_invol h_adj)) :
    M = matchingOfInvol ⊤ σ h_invol h_adj := by
  have h_pt : ∀ v ∈ (Finset.univ : Finset (CubeVertex n)),
      weightedEnergy α β v (σ v) ≤ weightedEnergy α β v (partnerOf hM v) :=
    fun v _ ↦ h_le v (partnerOf hM v) (partnerOf_ne_self hM v) (hMP v _ (partnerOf_spec hM v))
  have h_sum_le : ∑ v : CubeVertex n, weightedEnergy α β v (partnerOf hM v) ≤
      ∑ v : CubeVertex n, weightedEnergy α β v (σ v) := by
    rw [← two_mul_matchingWeightedEnergy_eq_sum α β hM,
      ← matchingWeightedEnergy_matchingOfInvol α β σ h_invol h_adj]
    linarith
  have h_sum_eq : ∑ v : CubeVertex n, weightedEnergy α β v (σ v) =
      ∑ v : CubeVertex n, weightedEnergy α β v (partnerOf hM v) :=
    le_antisymm (Finset.sum_le_sum h_pt) h_sum_le
  have h_pt_eq : ∀ v : CubeVertex n,
      weightedEnergy α β v (σ v) = weightedEnergy α β v (partnerOf hM v) :=
    fun v ↦ (Finset.sum_eq_sum_iff_of_le h_pt).mp h_sum_eq v (Finset.mem_univ v)
  refine eq_of_partnerOf_eq hM (matchingOfInvol_isPerfectMatching ⊤ σ h_invol h_adj) fun v ↦ ?_
  rw [partnerOf_matchingOfInvol]
  by_contra hne
  have heq : weightedEnergy α β v (σ v) = weightedEnergy α β v (partnerOf hM v) := h_pt_eq v
  have hstrict : weightedEnergy α β v (σ v) < weightedEnergy α β v (partnerOf hM v) :=
    h_lt v (partnerOf hM v) (partnerOf_ne_self hM v) hne (hMP v _ (partnerOf_spec hM v))
  linarith

private lemma k4OptimalPartner_of_generic_le {n : ℕ} {h : CubeVertex n}
    (hp : ¬IsPalindrome h) (ha : ¬IsAntiSymmetric h)
    (hle : hammingDist h (cubeRev h) ≤ n / 2) :
    k4OptimalPartner h = cubeRev h := by
  simp [k4OptimalPartner_def, hp, ha, hle]

private lemma k4OptimalPartner_of_generic_gt {n : ℕ} {h : CubeVertex n}
    (hp : ¬IsPalindrome h) (ha : ¬IsAntiSymmetric h)
    (hgt : ¬hammingDist h (cubeRev h) ≤ n / 2) :
    k4OptimalPartner h = cubeCompRev h := by
  simp [k4OptimalPartner_def, hp, ha, hgt]

private lemma weightedEnergy_cubeRev_lt_cubeComp_of_generic {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) {v : Hexagram}
    (hp : ¬IsPalindrome v) (ha : ¬IsAntiSymmetric v) :
    weightedEnergy α β v (cubeRev v) < weightedEnergy α β v (cubeComp v) := by
  rw [weightedEnergy_cubeRev, weightedEnergy_cubeComp_eq]
  have habs : 0 ≤ α * |(hammingNorm v : ℝ) - ((6 - hammingNorm v : ℕ) : ℝ)| :=
    mul_nonneg hα (abs_nonneg _)
  rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
  · rw [h2]; norm_num; linarith
  · rw [h4]; norm_num; linarith

private lemma weightedEnergy_cubeRev_lt_cubeCompRev_of_distTwo {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) {v : Hexagram}
    (hd : hammingDist v (cubeRev v) = 2) :
    weightedEnergy α β v (cubeRev v) < weightedEnergy α β v (cubeCompRev v) := by
  have hsum : hammingDist v (cubeRev v) + hammingDist v (cubeCompRev v) = 6 :=
    hammingDist_cubeRev_add_cubeCompRev v
  have hdcr : hammingDist v (cubeCompRev v) = 4 := by omega
  rw [weightedEnergy_cubeRev, hd, weightedEnergy_cubeCompRev_eq, hdcr]
  have habs : 0 ≤ α * |(hammingNorm v : ℝ) - ((6 - hammingNorm v : ℕ) : ℝ)| :=
    mul_nonneg hα (abs_nonneg _)
  norm_num
  linarith

private lemma weightedEnergy_cubeCompRev_lt_cubeComp_of_distFour {α β : ℝ}
    (hβ : 0 < β) {v : Hexagram} (hd : hammingDist v (cubeRev v) = 4) :
    weightedEnergy α β v (cubeCompRev v) < weightedEnergy α β v (cubeComp v) := by
  rw [weightedEnergy_cubeCompRev_of_distFour α β hd, weightedEnergy_cubeComp_eq]
  rcases hammingNorm_mem_two_or_four_of_hammingDist_cubeRev_eq_four hd with hw2 | hw4
  · rw [hw2]; norm_num; linarith
  · rw [hw4]; norm_num; linarith

private lemma weightedEnergy_priorityPartner_lt_hexagram {α β : ℝ}
    (hβ : 0 < β) (hgt : β < α) (v u : Hexagram)
    (huv : u ≠ v) (hup : u ≠ priorityPartner v) (horb : u ∈ kleinOrbit v) :
    weightedEnergy α β v (priorityPartner v) < weightedEnergy α β v u := by
  have hα : 0 ≤ α := by linarith
  rw [kleinOrbit_eq_insert] at horb
  rcases horb with rfl | rfl | rfl | rfl
  · exact absurd rfl huv
  · by_cases hp : IsPalindrome v
    · rw [priorityPartner_of_isPalindrome hp] at hup
      exact absurd rfl hup
    · by_cases ha : IsAntiSymmetric v
      · rw [priorityPartner_of_not_isPalindrome hp] at hup
        exact absurd ((isAntiSymmetric_iff_cubeRev_eq_cubeComp v).mp ha).symm hup
      · rw [priorityPartner_of_not_isPalindrome hp]
        exact weightedEnergy_cubeRev_lt_cubeComp_of_generic hα hβ hp ha
  · by_cases hp : IsPalindrome v
    · exact absurd ((isPalindrome_def v).mp hp) huv
    · rw [priorityPartner_of_not_isPalindrome hp] at hup
      exact absurd rfl hup
  · by_cases hp : IsPalindrome v
    · rw [priorityPartner_of_isPalindrome hp] at hup
      exact absurd ((cubeCompRev_eq_cubeComp_iff v).mpr ((isPalindrome_def v).mp hp)) hup
    · by_cases ha : IsAntiSymmetric v
      · exact absurd ((cubeCompRev_eq_self_iff v).mpr
          ((isAntiSymmetric_iff_cubeRev_eq_cubeComp v).mp ha)) huv
      · rw [priorityPartner_of_not_isPalindrome hp]
        rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
        · exact weightedEnergy_cubeRev_lt_cubeCompRev_of_distTwo hα hβ h2
        · exact (phase_stable_optimality_iff α β h4).mpr hgt

private lemma weightedEnergy_priorityPartner_le_hexagram {α β : ℝ}
    (hβ : 0 < β) (hle : β ≤ α) (v u : Hexagram)
    (huv : u ≠ v) (horb : u ∈ kleinOrbit v) :
    weightedEnergy α β v (priorityPartner v) ≤ weightedEnergy α β v u := by
  by_cases hup : u = priorityPartner v
  · subst hup
    exact le_rfl
  · rcases lt_or_eq_of_le hle with hgt | heq
    · exact le_of_lt (weightedEnergy_priorityPartner_lt_hexagram hβ hgt v u huv hup horb)
    · have hα : 0 ≤ α := by linarith
      rw [kleinOrbit_eq_insert] at horb
      rcases horb with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · by_cases hp : IsPalindrome v
        · rw [priorityPartner_of_isPalindrome hp] at hup
          exact absurd rfl hup
        · by_cases ha : IsAntiSymmetric v
          · rw [priorityPartner_of_not_isPalindrome hp] at hup
            exact absurd ((isAntiSymmetric_iff_cubeRev_eq_cubeComp v).mp ha).symm hup
          · rw [priorityPartner_of_not_isPalindrome hp]
            exact le_of_lt (weightedEnergy_cubeRev_lt_cubeComp_of_generic hα hβ hp ha)
      · by_cases hp : IsPalindrome v
        · exact absurd ((isPalindrome_def v).mp hp) huv
        · rw [priorityPartner_of_not_isPalindrome hp] at hup
          exact absurd rfl hup
      · by_cases hp : IsPalindrome v
        · rw [priorityPartner_of_isPalindrome hp] at hup
          exact absurd ((cubeCompRev_eq_cubeComp_iff v).mpr ((isPalindrome_def v).mp hp)) hup
        · by_cases ha : IsAntiSymmetric v
          · exact absurd ((cubeCompRev_eq_self_iff v).mpr
              ((isAntiSymmetric_iff_cubeRev_eq_cubeComp v).mp ha)) huv
          · rw [priorityPartner_of_not_isPalindrome hp]
            rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
            · exact le_of_lt (weightedEnergy_cubeRev_lt_cubeCompRev_of_distTwo hα hβ h2)
            · exact le_of_eq (phase_boundary_tie heq.symm h4)

/-- For `0 < β` and `β ≤ α`, `reversePriorityMatching 6 _` minimizes `matchingWeightedEnergy α β`
among all `IsOrbitMatching` perfect matchings on `Hexagram`. -/
theorem reversePriorityMatching_six_weightedEnergy_le {α β : ℝ}
    (hβ : 0 < β) (hle : β ≤ α) {M : Subgraph (⊤ : SimpleGraph Hexagram)}
    (hM : M.IsPerfectMatching) (hOrb : IsOrbitMatching M) :
    matchingWeightedEnergy α β (reversePriorityMatching 6 (by omega)) ≤
      matchingWeightedEnergy α β M :=
  matchingWeightedEnergy_le_of_pointwise_le α β priorityPartner (priorityPartner_involutive 6)
    (fun v ↦ (top_adj v (priorityPartner v)).mpr (priorityPartner_ne_self (by omega : 1 ≤
      6) v).symm)
    (fun v u ↦ u ∈ kleinOrbit v)
    (weightedEnergy_priorityPartner_le_hexagram hβ hle)
    hM ((isOrbitMatching_def M).mp hOrb)

/-- For `0 < β` and `β ≤ α`, `kingWenMatching` minimizes `matchingWeightedEnergy α β` among all
`IsOrbitMatching` perfect matchings on `Hexagram`. -/
theorem kingWenMatching_weightedEnergy_le {α β : ℝ}
    (hβ : 0 < β) (hle : β ≤ α) {M : Subgraph (⊤ : SimpleGraph Hexagram)}
    (hM : M.IsPerfectMatching) (hOrb : IsOrbitMatching M) :
    matchingWeightedEnergy α β kingWenMatching ≤ matchingWeightedEnergy α β M := by
  rw [kingWenMatching_eq_reversePriorityMatching]
  exact reversePriorityMatching_six_weightedEnergy_le hβ hle hM hOrb

/-- For `0 < β` and `β < α`, `reversePriorityMatching 6 _` uniquely minimizes
`matchingWeightedEnergy α β` among all `IsOrbitMatching` perfect matchings on `Hexagram`. -/
theorem reversePriorityMatching_six_weightedEnergy_unique_optimal {α β : ℝ}
    (hβ : 0 < β) (hgt : β < α) {M : Subgraph (⊤ : SimpleGraph Hexagram)}
    (hM : M.IsPerfectMatching) (hOrb : IsOrbitMatching M)
    (hE : matchingWeightedEnergy α β M ≤
      matchingWeightedEnergy α β (reversePriorityMatching 6 (by omega))) :
    M = reversePriorityMatching 6 (by omega) :=
  eq_matchingOfInvol_of_pointwise_lt_real α β priorityPartner (priorityPartner_involutive 6)
    (fun v ↦ (top_adj v (priorityPartner v)).mpr (priorityPartner_ne_self (by omega : 1 ≤
      6) v).symm)
    (fun v u ↦ u ∈ kleinOrbit v)
    (weightedEnergy_priorityPartner_le_hexagram hβ (le_of_lt hgt))
    (weightedEnergy_priorityPartner_lt_hexagram hβ hgt)
    hM ((isOrbitMatching_def M).mp hOrb) hE

/-- For `0 < β` and `β < α`, `kingWenMatching` uniquely minimizes `matchingWeightedEnergy α β`
among all `IsOrbitMatching` perfect matchings on `Hexagram`. -/
theorem kingWenMatching_weightedEnergy_unique_optimal {α β : ℝ}
    (hβ : 0 < β) (hgt : β < α) {M : Subgraph (⊤ : SimpleGraph Hexagram)}
    (hM : M.IsPerfectMatching) (hOrb : IsOrbitMatching M)
    (hE : matchingWeightedEnergy α β M ≤ matchingWeightedEnergy α β kingWenMatching) :
    M = kingWenMatching := by
  rw [kingWenMatching_eq_reversePriorityMatching] at hE ⊢
  exact reversePriorityMatching_six_weightedEnergy_unique_optimal hβ hgt hM hOrb hE

/-- At the phase boundary `α = β`, `reversePriorityMatching 6 _` and `k4OptimalMatching 6 _` have
equal `matchingWeightedEnergy`. -/
theorem matchingWeightedEnergy_boundary_tie {α β : ℝ} (heq : α = β) :
    matchingWeightedEnergy α β (reversePriorityMatching 6 (by omega)) =
      matchingWeightedEnergy α β (k4OptimalMatching 6 (by omega)) := by
  have hsum : 2 * matchingWeightedEnergy α β (reversePriorityMatching 6 (by omega)) =
      2 * matchingWeightedEnergy α β (k4OptimalMatching 6 (by omega)) := by
    rw [two_mul_matchingWeightedEnergy_eq_sum α β (reversePriorityMatching_isPerfectMatching 6 _),
      two_mul_matchingWeightedEnergy_eq_sum α β (k4OptimalMatching_isPerfectMatching 6 _)]
    simp only [partnerOf_reversePriorityMatching, partnerOf_k4OptimalMatching]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hp : IsPalindrome v
    · rw [priorityPartner_of_isPalindrome hp, k4OptimalPartner_of_isPalindrome hp]
    · by_cases ha : IsAntiSymmetric v
      · rw [priorityPartner_of_not_isPalindrome hp, k4OptimalPartner_of_isAntiSymmetric ha]
      · rw [priorityPartner_of_not_isPalindrome hp]
        rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
        · rw [k4OptimalPartner_of_generic_le hp ha (by omega)]
        · rw [k4OptimalPartner_of_generic_gt hp ha (by omega)]
          exact phase_boundary_tie heq h4
  linarith

/-- At the phase boundary `α = β`, `kingWenMatching` and `k4OptimalMatching 6 _` have equal
`matchingWeightedEnergy`. -/
theorem kingWenMatching_weightedEnergy_boundary_tie {α β : ℝ} (heq : α = β) :
    matchingWeightedEnergy α β kingWenMatching =
      matchingWeightedEnergy α β (k4OptimalMatching 6 (by omega)) := by
  rw [kingWenMatching_eq_reversePriorityMatching]
  exact matchingWeightedEnergy_boundary_tie heq

private lemma weightedEnergy_k4OptimalPartner_lt_hexagram {α β : ℝ}
    (hα : 0 < α) (hlt : α < β) (v u : Hexagram)
    (huv : u ≠ v) (hup : u ≠ k4OptimalPartner v) (horb : u ∈ kleinOrbit v) :
    weightedEnergy α β v (k4OptimalPartner v) < weightedEnergy α β v u := by
  have hβ : 0 < β := by linarith
  rw [kleinOrbit_eq_insert] at horb
  rcases horb with rfl | rfl | rfl | rfl
  · exact absurd rfl huv
  · by_cases hp : IsPalindrome v
    · rw [k4OptimalPartner_of_isPalindrome hp] at hup
      exact absurd rfl hup
    · by_cases ha : IsAntiSymmetric v
      · rw [k4OptimalPartner_of_isAntiSymmetric ha] at hup
        exact absurd ((isAntiSymmetric_iff_cubeRev_eq_cubeComp v).mp ha).symm hup
      · rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
        · rw [k4OptimalPartner_of_generic_le hp ha (by omega)]
          exact weightedEnergy_cubeRev_lt_cubeComp_of_generic (le_of_lt hα) hβ hp ha
        · rw [k4OptimalPartner_of_generic_gt hp ha (by omega)]
          exact weightedEnergy_cubeCompRev_lt_cubeComp_of_distFour hβ h4
  · by_cases hp : IsPalindrome v
    · exact absurd ((isPalindrome_def v).mp hp) huv
    · by_cases ha : IsAntiSymmetric v
      · rw [k4OptimalPartner_of_isAntiSymmetric ha] at hup
        exact absurd rfl hup
      · rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
        · rw [k4OptimalPartner_of_generic_le hp ha (by omega)] at hup
          exact absurd rfl hup
        · rw [k4OptimalPartner_of_generic_gt hp ha (by omega)]
          exact phase_below_boundary hlt h4
  · by_cases hp : IsPalindrome v
    · rw [k4OptimalPartner_of_isPalindrome hp] at hup
      exact absurd ((cubeCompRev_eq_cubeComp_iff v).mpr ((isPalindrome_def v).mp hp)) hup
    · by_cases ha : IsAntiSymmetric v
      · exact absurd ((cubeCompRev_eq_self_iff v).mpr
          ((isAntiSymmetric_iff_cubeRev_eq_cubeComp v).mp ha)) huv
      · rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
        · rw [k4OptimalPartner_of_generic_le hp ha (by omega)]
          exact weightedEnergy_cubeRev_lt_cubeCompRev_of_distTwo (le_of_lt hα) hβ h2
        · rw [k4OptimalPartner_of_generic_gt hp ha (by omega)] at hup
          exact absurd rfl hup

private lemma weightedEnergy_k4OptimalPartner_le_hexagram {α β : ℝ}
    (hα : 0 < α) (hle : α ≤ β) (v u : Hexagram)
    (huv : u ≠ v) (horb : u ∈ kleinOrbit v) :
    weightedEnergy α β v (k4OptimalPartner v) ≤ weightedEnergy α β v u := by
  by_cases hup : u = k4OptimalPartner v
  · subst hup
    exact le_rfl
  · rcases lt_or_eq_of_le hle with hlt | heq
    · exact le_of_lt (weightedEnergy_k4OptimalPartner_lt_hexagram hα hlt v u huv hup horb)
    · have hβ : 0 < β := by linarith
      rw [kleinOrbit_eq_insert] at horb
      rcases horb with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · by_cases hp : IsPalindrome v
        · rw [k4OptimalPartner_of_isPalindrome hp] at hup
          exact absurd rfl hup
        · by_cases ha : IsAntiSymmetric v
          · rw [k4OptimalPartner_of_isAntiSymmetric ha] at hup
            exact absurd ((isAntiSymmetric_iff_cubeRev_eq_cubeComp v).mp ha).symm hup
          · rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
            · rw [k4OptimalPartner_of_generic_le hp ha (by omega)]
              exact le_of_lt (weightedEnergy_cubeRev_lt_cubeComp_of_generic (le_of_lt hα) hβ hp ha)
            · rw [k4OptimalPartner_of_generic_gt hp ha (by omega)]
              exact le_of_lt (weightedEnergy_cubeCompRev_lt_cubeComp_of_distFour hβ h4)
      · by_cases hp : IsPalindrome v
        · exact absurd ((isPalindrome_def v).mp hp) huv
        · by_cases ha : IsAntiSymmetric v
          · rw [k4OptimalPartner_of_isAntiSymmetric ha] at hup
            exact absurd rfl hup
          · rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
            · rw [k4OptimalPartner_of_generic_le hp ha (by omega)] at hup
              exact absurd rfl hup
            · rw [k4OptimalPartner_of_generic_gt hp ha (by omega)]
              exact le_of_eq (phase_boundary_tie heq h4).symm
      · by_cases hp : IsPalindrome v
        · rw [k4OptimalPartner_of_isPalindrome hp] at hup
          exact absurd ((cubeCompRev_eq_cubeComp_iff v).mpr ((isPalindrome_def v).mp hp)) hup
        · by_cases ha : IsAntiSymmetric v
          · exact absurd ((cubeCompRev_eq_self_iff v).mpr
              ((isAntiSymmetric_iff_cubeRev_eq_cubeComp v).mp ha)) huv
          · rcases hammingDist_cubeRev_generic_hexagram hp ha with h2 | h4
            · rw [k4OptimalPartner_of_generic_le hp ha (by omega)]
              exact le_of_lt (weightedEnergy_cubeRev_lt_cubeCompRev_of_distTwo (le_of_lt hα) hβ h2)
            · rw [k4OptimalPartner_of_generic_gt hp ha (by omega)] at hup
              exact absurd rfl hup

/-- For `0 < α` and `α ≤ β`, `k4OptimalMatching 6 _` minimizes `matchingWeightedEnergy α β`
among all `IsOrbitMatching` perfect matchings on `Hexagram`. -/
theorem k4OptimalMatching_six_weightedEnergy_le {α β : ℝ}
    (hα : 0 < α) (hle : α ≤ β) {M : Subgraph (⊤ : SimpleGraph Hexagram)}
    (hM : M.IsPerfectMatching) (hOrb : IsOrbitMatching M) :
    matchingWeightedEnergy α β (k4OptimalMatching 6 (by omega)) ≤
      matchingWeightedEnergy α β M :=
  matchingWeightedEnergy_le_of_pointwise_le α β k4OptimalPartner (k4OptimalPartner_involutive 6)
    (fun v ↦ (top_adj v (k4OptimalPartner v)).mpr
      (k4OptimalPartner_ne_self (by omega : 1 ≤ 6) v).symm)
    (fun v u ↦ u ∈ kleinOrbit v)
    (weightedEnergy_k4OptimalPartner_le_hexagram hα hle)
    hM ((isOrbitMatching_def M).mp hOrb)

/-- For `0 < α` and `α < β`, `k4OptimalMatching 6 _` uniquely minimizes
`matchingWeightedEnergy α β` among all `IsOrbitMatching` perfect matchings on `Hexagram`. -/
theorem k4OptimalMatching_six_weightedEnergy_unique_optimal {α β : ℝ}
    (hα : 0 < α) (hlt : α < β) {M : Subgraph (⊤ : SimpleGraph Hexagram)}
    (hM : M.IsPerfectMatching) (hOrb : IsOrbitMatching M)
    (hE : matchingWeightedEnergy α β M ≤
      matchingWeightedEnergy α β (k4OptimalMatching 6 (by omega))) :
    M = k4OptimalMatching 6 (by omega) :=
  eq_matchingOfInvol_of_pointwise_lt_real α β k4OptimalPartner (k4OptimalPartner_involutive 6)
    (fun v ↦ (top_adj v (k4OptimalPartner v)).mpr
      (k4OptimalPartner_ne_self (by omega : 1 ≤ 6) v).symm)
    (fun v u ↦ u ∈ kleinOrbit v)
    (weightedEnergy_k4OptimalPartner_le_hexagram hα (le_of_lt hlt))
    (weightedEnergy_k4OptimalPartner_lt_hexagram hα hlt)
    hM ((isOrbitMatching_def M).mp hOrb) hE

/-! ### Section 5.5 Arithmetic Obstruction (`8 ∣ n`) for Nondegenerate Tie Profiles -/

/-- In even dimension `2 * m`, `cubeRev h` and `cubeCompRev h` are equidistant from `h` iff
`hammingDist h (cubeRev h) = m`. -/
theorem hammingDist_cubeRev_eq_cubeCompRev_iff {m : ℕ} (h : CubeVertex (2 * m)) :
    hammingDist h (cubeRev h) = hammingDist h (cubeCompRev h) ↔
      hammingDist h (cubeRev h) = m := by
  have hsum : hammingDist h (cubeRev h) + hammingDist h (cubeCompRev h) = 2 * m :=
    hammingDist_cubeRev_add_cubeCompRev h
  omega

/-- In even dimension `2 * m`, `cubeRev h` and `cubeCompRev h` have equal Hamming weight iff
`hammingNorm h = m`. -/
theorem hammingNorm_cubeRev_eq_cubeCompRev_iff {m : ℕ} (h : CubeVertex (2 * m)) :
    hammingNorm (cubeRev h) = hammingNorm (cubeCompRev h) ↔ hammingNorm h = m := by
  have hle := hammingNorm_cubeVertex_le h
  rw [hammingNorm_cubeRev, hammingNorm_cubeCompRev]
  omega

/-- Any vertex `h : CubeVertex (2 * m)` (`1 ≤ m`) satisfying `hammingDist h (cubeRev h) = m` and
`hammingNorm h = m` realizes a nondegenerate weighted-energy tie between distinct Klein-orbit
partners `cubeRev h` and `cubeCompRev h` for all `α, β : ℝ`. -/
theorem nondegenerate_tie_of_profile {m : ℕ} (hm : 1 ≤ m) {h : CubeVertex (2 * m)}
    (hd : hammingDist h (cubeRev h) = m) (hw : hammingNorm h = m) :
    cubeRev h ≠ cubeCompRev h ∧ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧
      hammingDist h (cubeRev h) = hammingDist h (cubeCompRev h) ∧
      hammingNorm (cubeRev h) = hammingNorm (cubeCompRev h) ∧
      ∀ α β : ℝ, weightedEnergy α β h (cubeRev h) = weightedEnergy α β h (cubeCompRev h) := by
  have hne : cubeRev h ≠ cubeCompRev h := by
    rw [cubeCompRev_def]
    exact (cubeComp_ne_self (by omega : 1 ≤ 2 * m) (cubeRev h)).symm
  have hnp : ¬IsPalindrome h := by
    intro hp
    rw [(isPalindrome_def h).mp hp, hammingDist_self] at hd
    omega
  have hna : ¬IsAntiSymmetric h := by
    intro ha
    rw [(hammingDist_cubeRev_eq_iff h).mpr ha] at hd
    omega
  have hdeq : hammingDist h (cubeRev h) = hammingDist h (cubeCompRev h) :=
    (hammingDist_cubeRev_eq_cubeCompRev_iff h).mpr hd
  have hweq : hammingNorm (cubeRev h) = hammingNorm (cubeCompRev h) :=
    (hammingNorm_cubeRev_eq_cubeCompRev_iff h).mpr hw
  refine ⟨hne, hnp, hna, hdeq, hweq, fun α β ↦ ?_⟩
  rw [weightedEnergy_def, weightedEnergy_def, hammingNorm_cubeRev, ← hweq, hammingNorm_cubeRev,
    hdeq]

private def tieWitness (m r : ℕ) : CubeVertex (2 * m) :=
  fun k ↦
    if k.val < r then 0
    else if k.val < 4 * r then 1
    else if k.val < 6 * r then 0
    else if k.val < 7 * r then 1
    else 0

private lemma tieWitness_leftIdx_lt_r {m r : ℕ} (hm : m = 4 * r) {i : Fin m} (hi : i.val < r) :
    tieWitness m r (halfLeftIdx i) = 0 ∧ tieWitness m r (halfRightIdx i) = 0 := by
  have hL : (halfLeftIdx i).val < r := hi
  have hR1 : ¬((halfRightIdx i).val < r) := by dsimp [halfRightIdx]; omega
  have hR2 : ¬((halfRightIdx i).val < 4 * r) := by dsimp [halfRightIdx]; omega
  have hR3 : ¬((halfRightIdx i).val < 6 * r) := by dsimp [halfRightIdx]; omega
  have hR4 : ¬((halfRightIdx i).val < 7 * r) := by dsimp [halfRightIdx]; omega
  simp [tieWitness, hL, hR1, hR2, hR3, hR4]

private lemma tieWitness_leftIdx_r_to_2r {m r : ℕ} (hm : m = 4 * r) {i : Fin m}
    (hi1 : r ≤ i.val) (hi2 : i.val < 2 * r) :
    tieWitness m r (halfLeftIdx i) = 1 ∧ tieWitness m r (halfRightIdx i) = 1 := by
  have hL1 : ¬((halfLeftIdx i).val < r) := by dsimp [halfLeftIdx]; omega
  have hL2 : (halfLeftIdx i).val < 4 * r := by dsimp [halfLeftIdx]; omega
  have hR1 : ¬((halfRightIdx i).val < r) := by dsimp [halfRightIdx]; omega
  have hR2 : ¬((halfRightIdx i).val < 4 * r) := by dsimp [halfRightIdx]; omega
  have hR3 : ¬((halfRightIdx i).val < 6 * r) := by dsimp [halfRightIdx]; omega
  have hR4 : (halfRightIdx i).val < 7 * r := by dsimp [halfRightIdx]; omega
  simp [tieWitness, hL1, hL2, hR1, hR2, hR3, hR4]

private lemma tieWitness_leftIdx_2r_to_4r {m r : ℕ} (hm : m = 4 * r) {i : Fin m}
    (hi : 2 * r ≤ i.val) :
    tieWitness m r (halfLeftIdx i) = 1 ∧ tieWitness m r (halfRightIdx i) = 0 := by
  have hL1 : ¬((halfLeftIdx i).val < r) := by dsimp [halfLeftIdx]; omega
  have hL2 : (halfLeftIdx i).val < 4 * r := by dsimp [halfLeftIdx]; omega
  have hR1 : ¬((halfRightIdx i).val < r) := by dsimp [halfRightIdx]; omega
  have hR2 : ¬((halfRightIdx i).val < 4 * r) := by dsimp [halfRightIdx]; omega
  have hR3 : (halfRightIdx i).val < 6 * r := by dsimp [halfRightIdx]; omega
  simp [tieWitness, hL1, hL2, hR1, hR2, hR3]

private lemma tieWitness_diff_iff {m r : ℕ} (hm : m = 4 * r) (i : Fin m) :
    tieWitness m r (halfLeftIdx i) ≠ tieWitness m r (halfRightIdx i) ↔ 2 * r ≤ i.val := by
  by_cases h1 : i.val < r
  · obtain ⟨hL, hR⟩ := tieWitness_leftIdx_lt_r hm h1
    rw [hL, hR]
    constructor <;> intro hc <;> [exact absurd rfl hc; omega]
  · by_cases h2 : i.val < 2 * r
    · obtain ⟨hL, hR⟩ := tieWitness_leftIdx_r_to_2r hm (by omega) h2
      rw [hL, hR]
      constructor <;> intro hc <;> [exact absurd rfl hc; omega]
    · obtain ⟨hL, hR⟩ := tieWitness_leftIdx_2r_to_4r hm (i := i) (by omega)
      rw [hL, hR]
      constructor <;> intro _ <;> [omega; decide]

private lemma tieWitness_both_one_iff {m r : ℕ} (hm : m = 4 * r) (i : Fin m) :
    (tieWitness m r (halfLeftIdx i) = 1 ∧ tieWitness m r (halfRightIdx i) = 1) ↔
      (r ≤ i.val ∧ i.val < 2 * r) := by
  by_cases h1 : i.val < r
  · obtain ⟨hL, hR⟩ := tieWitness_leftIdx_lt_r hm h1
    rw [hL, hR]
    constructor <;> intro hc <;> [exact absurd hc.1 (by decide); omega]
  · by_cases h2 : i.val < 2 * r
    · obtain ⟨hL, hR⟩ := tieWitness_leftIdx_r_to_2r hm (by omega) h2
      rw [hL, hR]
      constructor <;> intro _ <;> [exact ⟨by omega, h2⟩; exact ⟨rfl, rfl⟩]
    · obtain ⟨hL, hR⟩ := tieWitness_leftIdx_2r_to_4r hm (i := i) (by omega)
      rw [hL, hR]
      constructor <;> intro hc <;> [exact absurd hc.2 (by decide); omega]

private lemma card_filter_ge_two_mul {m r : ℕ} (hm : m = 4 * r) :
    (Finset.univ.filter fun i : Fin m ↦ 2 * r ≤ i.val).card = 2 * r := by
  rw [← Fintype.card_subtype]
  have e : Fin (2 * r) ≃ {i : Fin m // 2 * r ≤ i.val} :=
    { toFun := fun j ↦ ⟨⟨2 * r + j.val, by omega⟩, by dsimp only; omega⟩
      invFun := fun i ↦ ⟨i.1.val - 2 * r, by have := i.1.isLt; have := i.2; omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun i ↦ Subtype.ext (Fin.ext (by dsimp only; have := i.2; omega)) }
  rw [← Fintype.card_congr e, Fintype.card_fin]

private lemma card_filter_r_to_2r {m r : ℕ} (hm : m = 4 * r) :
    (Finset.univ.filter fun i : Fin m ↦ r ≤ i.val ∧ i.val < 2 * r).card = r := by
  rw [← Fintype.card_subtype]
  have e : Fin r ≃ {i : Fin m // r ≤ i.val ∧ i.val < 2 * r} :=
    { toFun := fun j ↦ ⟨⟨r + j.val, by omega⟩, by dsimp only; omega⟩
      invFun := fun i ↦ ⟨i.1.val - r, by have := i.2; omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun i ↦ Subtype.ext (Fin.ext (by dsimp only; have := i.2; omega)) }
  rw [← Fintype.card_congr e, Fintype.card_fin]

/-- In even dimension `2 * m`, a tie profile `hammingDist h (cubeRev h) = m` and
`hammingNorm h = m` exists if and only if `8 ∣ 2 * m`. -/
theorem exists_tie_profile_iff_eight_dvd (m : ℕ) :
    (∃ h : CubeVertex (2 * m), hammingDist h (cubeRev h) = m ∧ hammingNorm h = m) ↔
      8 ∣ (2 * m) := by
  constructor
  · rintro ⟨h, hd, hw⟩
    have hdist := hammingDist_cubeRev_two_mul h
    have hnorm := hammingNorm_two_mul h
    rw [hd] at hdist
    rw [hw] at hnorm
    refine ⟨(Finset.univ.filter fun i : Fin m ↦
      h (halfLeftIdx i) = 1 ∧ h (halfRightIdx i) = 1).card, ?_⟩
    omega
  · rintro ⟨r, hr⟩
    have hm : m = 4 * r := by omega
    refine ⟨tieWitness m r, ?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun i : Fin m ↦
          tieWitness m r (halfLeftIdx i) ≠ tieWitness m r (halfRightIdx i)) =
          Finset.univ.filter fun i : Fin m ↦ 2 * r ≤ i.val :=
        Finset.filter_congr fun i _ ↦ tieWitness_diff_iff hm i
      rw [hammingDist_cubeRev_two_mul, hfilt, card_filter_ge_two_mul hm]
      omega
    · have hfilt1 : (Finset.univ.filter fun i : Fin m ↦
          tieWitness m r (halfLeftIdx i) ≠ tieWitness m r (halfRightIdx i)) =
          Finset.univ.filter fun i : Fin m ↦ 2 * r ≤ i.val :=
        Finset.filter_congr fun i _ ↦ tieWitness_diff_iff hm i
      have hfilt2 : (Finset.univ.filter fun i : Fin m ↦
          tieWitness m r (halfLeftIdx i) = 1 ∧ tieWitness m r (halfRightIdx i) = 1) =
          Finset.univ.filter fun i : Fin m ↦ r ≤ i.val ∧ i.val < 2 * r :=
        Finset.filter_congr fun i _ ↦ tieWitness_both_one_iff hm i
      rw [hammingNorm_two_mul, hfilt1, hfilt2, card_filter_ge_two_mul hm, card_filter_r_to_2r hm]
      omega

/-- In positive even dimension `2 * m` (`1 ≤ m`), a nondegenerate tie profile (neither
palindromic nor anti-symmetric, with `hammingDist h (cubeRev h) = m` and `hammingNorm h = m`)
exists if and only if `8 ∣ 2 * m`. -/
theorem exists_nondegenerate_tie_profile_iff_eight_dvd {m : ℕ} (hm : 1 ≤ m) :
    (∃ h : CubeVertex (2 * m),
      ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧
        hammingDist h (cubeRev h) = m ∧ hammingNorm h = m) ↔
      8 ∣ (2 * m) := by
  constructor
  · rintro ⟨h, _, _, hd, hw⟩
    exact (exists_tie_profile_iff_eight_dvd m).mp ⟨h, hd, hw⟩
  · intro hdvd
    obtain ⟨h, hd, hw⟩ := (exists_tie_profile_iff_eight_dvd m).mpr hdvd
    obtain ⟨_, hnp, hna, _⟩ := nondegenerate_tie_of_profile hm hd hw
    exact ⟨h, hnp, hna, hd, hw⟩

/-- On `Hexagram = CubeVertex 6`, no vertex satisfies `hammingDist h (cubeRev h) = 3` and
`hammingNorm h = 3`. -/
theorem not_exists_tie_profile_hexagram :
    ¬ ∃ h : Hexagram, hammingDist h (cubeRev h) = 3 ∧ hammingNorm h = 3 := by
  intro hex
  have hdvd : 8 ∣ (2 * 3) := (exists_tie_profile_iff_eight_dvd 3).mp hex
  omega

/-- On `CubeVertex 8`, there exists a generic vertex realizing the nondegenerate tie profile
`hammingDist h (cubeRev h) = 4` and `hammingNorm h = 4`. -/
theorem exists_tie_profile_eight :
    ∃ h : CubeVertex 8,
      ¬IsPalindrome h ∧ ¬IsAntiSymmetric h ∧
        hammingDist h (cubeRev h) = 4 ∧ hammingNorm h = 4 :=
  (exists_nondegenerate_tie_profile_iff_eight_dvd (m := 4) (by omega)).mpr (by omega)

end Papers.arxiv_2601_07175
