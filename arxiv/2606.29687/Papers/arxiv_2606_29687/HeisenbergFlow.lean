module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Kol, Maor Ben-Shahar, Kfir Sulimany,
   Dirk Englund, "A Machine-Verified Proof of a Quantum-Optimization Conjecture",
   arXiv:2606.29687 (v1), https://arxiv.org/abs/2606.29687. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2606_29687.JordanWigner

/-!
# Orthogonal Heisenberg Majorana Flow for the Ring of Disagrees

This module formalizes the $2N \times 2N$ real orthogonal Heisenberg transition matrices for
depth-$p$ Ring of Disagrees QAOA, proves their closed-form linear decompositions in terms of
$\Omega_0$ and the cost skew matrix $C_N$, lifts QAOA mixer and cost unitaries to products of
planar Majorana rotations in the even $X$-parity sector, and establishes the exact Heisenberg
Majorana trace formula for QAOA energy along with a concrete benchmark check at $N = 2, p = 1$.

## Main declarations

- `Papers.«arxiv-2606.29687».costSkewMat`: skew-symmetric cost coupling matrix $C_N$.
- `Papers.«arxiv-2606.29687».listGivensMat`: ordered product of canonical planar Givens
  rotations `Matrix.givensMatrix` in $\mathrm{O}(2N, \mathbb{R})$.
- `Papers.«arxiv-2606.29687».heisenbergMixerMat`,
  `Papers.«arxiv-2606.29687».heisenbergCostMat`,
  `Papers.«arxiv-2606.29687».heisenbergMat`: exact $2N \times 2N$ real orthogonal Heisenberg
  matrices and their closed-form linear identities `heisenbergMixerMat_eq` and
  `heisenbergCostMat_eq`.
- `Papers.«arxiv-2606.29687».majoranaQaoaUnitary`,
  `Papers.«arxiv-2606.29687».qaoaEnergy_eq_trace_heisenbergMat`: even-parity Majorana circuit
  lift and exact trace formula $\langle H_C \rangle = \frac{1}{2}\mathrm{tr}(C_N M \Omega_0 M^T)$.

## Source correspondence

- `FGGring.tex` (`arXiv:2606.29687v1`):
  - Free-fermion orthogonal Heisenberg flow (`\label{sec:review}`, `\label{sec:symmetry}`):
    `costSkewMat`, `heisenbergMixerMat`, `heisenbergCostMat`, `heisenbergMat`,
    `qaoaEnergy_eq_trace_heisenbergMat`.

-/

@[expose] public section

namespace Papers.arxiv_2606_29687

open Matrix
open scoped BigOperators InnerProductSpace

section SkewAndGivensMatrices

/-- Real $2N \times 2N$ skew-symmetric cost coupling matrix $C$ for the Ring of Disagrees
Hamiltonian in the even $X$-parity sector. -/
def costSkewMat (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun α β ↦
    if (α.val % 2 = 1 ∧ α.val + 1 < 2 * N ∧ β.val = α.val + 1) ∨
        (α.val = 0 ∧ β.val = 2 * N - 1) then -1
    else if (β.val % 2 = 1 ∧ β.val + 1 < 2 * N ∧ α.val = β.val + 1) ∨
        (β.val = 0 ∧ α.val = 2 * N - 1) then 1
    else 0

/-- Entrywise expansion of `costSkewMat N`. -/
lemma costSkewMat_apply (N : ℕ) (α β : Fin (2 * N)) :
    costSkewMat N α β =
      if (α.val % 2 = 1 ∧ α.val + 1 < 2 * N ∧ β.val = α.val + 1) ∨
          (α.val = 0 ∧ β.val = 2 * N - 1) then -1
      else if (β.val % 2 = 1 ∧ β.val + 1 < 2 * N ∧ α.val = β.val + 1) ∨
          (β.val = 0 ∧ α.val = 2 * N - 1) then 1
      else 0 :=
  rfl

/-- `costSkewMat N` is skew-symmetric: $C^T = -C$. -/
lemma costSkewMat_transpose (N : ℕ) : (costSkewMat N)ᵀ = -costSkewMat N := by
  ext α β
  rw [Matrix.transpose_apply, Matrix.neg_apply, costSkewMat_apply, costSkewMat_apply]
  split_ifs with h1 h2
  · exfalso; rcases h1 with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
  · norm_num
  · norm_num
  · norm_num

private def skewElemMat (M : ℕ) (p q : Fin M) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun α β ↦ if α = p ∧ β = q then -1 else if α = q ∧ β = p then 1 else 0

private lemma trace_skewElemMat_mul {M : ℕ} {p q : Fin M} (hpq : p ≠ q)
    {A : Matrix (Fin M) (Fin M) ℝ} (hA : Aᵀ = -A) :
    Matrix.trace (skewElemMat M p q * A) = 2 * A p q := by
  change ∑ α : Fin M, (skewElemMat M p q * A) α α = 2 * A p q
  simp only [Matrix.mul_apply, skewElemMat, Matrix.of_apply]
  have hsplit : ∀ α β : Fin M,
      (if α = p ∧ β = q then (-1 : ℝ) else if α = q ∧ β = p then 1 else 0) * A β α =
        (if α = p ∧ β = q then -A β α else 0) + (if α = q ∧ β = p then A β α else 0) := by
    intro α β
    by_cases h1 : α = p <;> by_cases h2 : β = q <;> by_cases h3 : α = q <;>
      by_cases h4 : β = p <;> simp [h1, h2, h3, h4, hpq, hpq.symm]
  simp_rw [hsplit, Finset.sum_add_distrib, ite_and]
  have h1 : (∑ x : Fin M, ∑ y : Fin M, if x = p then if y = q then -A y x else 0 else 0) =
      -A q p := by
    simp [Finset.sum_ite_eq']
  have h2 : (∑ x : Fin M, ∑ y : Fin M, if x = q then if y = p then A y x else 0 else 0) =
      A p q := by
    simp [Finset.sum_ite_eq']
  rw [h1, h2]
  have hAqp : A q p = -A p q := by
    simpa using congrArg (fun X ↦ X p q) hA
  linarith

private lemma costSkewMat_eq_sum {N : ℕ} (hN : 2 ≤ N) :
    costSkewMat N =
      skewElemMat (2 * N) ⟨0, by omega⟩ ⟨2 * N - 1, by omega⟩ +
        ∑ j : Fin (N - 1),
          skewElemMat (2 * N) ⟨2 * j.val + 1, by omega⟩ ⟨2 * (j.val + 1), by omega⟩ := by
  ext α β
  simp only [Matrix.add_apply, Matrix.sum_apply, costSkewMat, skewElemMat, Matrix.of_apply]
  have hsplit : ∀ j : Fin (N - 1),
      (if α = (⟨2 * j.val + 1, by omega⟩ : Fin (2 * N)) ∧
          β = (⟨2 * (j.val + 1), by omega⟩ : Fin (2 * N)) then (-1 : ℝ)
       else if α = (⟨2 * (j.val + 1), by omega⟩ : Fin (2 * N)) ∧
          β = (⟨2 * j.val + 1, by omega⟩ : Fin (2 * N)) then 1 else 0) =
        (if α.val = 2 * j.val + 1 ∧ β.val = 2 * (j.val + 1) then -1 else 0) +
        (if β.val = 2 * j.val + 1 ∧ α.val = 2 * (j.val + 1) then 1 else 0) := by
    intro j
    have ha : α = (⟨2 * j.val + 1, by omega⟩ : Fin (2 * N)) ∧
        β = ⟨2 * (j.val + 1), by omega⟩ ↔
        α.val = 2 * j.val + 1 ∧ β.val = 2 * (j.val + 1) := by simp [Fin.ext_iff]
    have hb : α = (⟨2 * (j.val + 1), by omega⟩ : Fin (2 * N)) ∧
        β = ⟨2 * j.val + 1, by omega⟩ ↔
        β.val = 2 * j.val + 1 ∧ α.val = 2 * (j.val + 1) := by simp [Fin.ext_iff, and_comm]
    simp only [ha, hb]
    by_cases h1 : α.val = 2 * j.val + 1 ∧ β.val = 2 * (j.val + 1)
    · have h2 : ¬ (β.val = 2 * j.val + 1 ∧ α.val = 2 * (j.val + 1)) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), zero_add]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsum1 :
      (∑ j : Fin (N - 1),
        if α.val = 2 * j.val + 1 ∧ β.val = 2 * (j.val + 1) then (-1 : ℝ) else 0) =
      if α.val % 2 = 1 ∧ α.val + 1 < 2 * N ∧ β.val = α.val + 1 then -1 else 0 := by
    split_ifs with h
    · refine Eq.trans (Finset.sum_eq_single (⟨α.val / 2, by omega⟩ : Fin (N - 1)) ?_ (by simp)) ?_
      · intro j _ hjne
        have hne : j.val ≠ α.val / 2 := fun hv ↦ hjne (Fin.ext hv)
        exact ite_eq_right_iff.mpr fun hp ↦ by omega
      · exact ite_eq_left_iff.mpr fun hp ↦ (hp ⟨by dsimp; omega, by dsimp; omega⟩).elim
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := j.isLt
      exact ite_eq_right_iff.mpr fun hp ↦ by omega
  have hsum2 :
      (∑ j : Fin (N - 1),
        if β.val = 2 * j.val + 1 ∧ α.val = 2 * (j.val + 1) then (1 : ℝ) else 0) =
      if β.val % 2 = 1 ∧ β.val + 1 < 2 * N ∧ α.val = β.val + 1 then 1 else 0 := by
    split_ifs with h
    · refine Eq.trans (Finset.sum_eq_single (⟨β.val / 2, by omega⟩ : Fin (N - 1)) ?_ (by simp)) ?_
      · intro j _ hjne
        have hne : j.val ≠ β.val / 2 := fun hv ↦ hjne (Fin.ext hv)
        exact ite_eq_right_iff.mpr fun hp ↦ by omega
      · exact ite_eq_left_iff.mpr fun hp ↦ (hp ⟨by dsimp; omega, by dsimp; omega⟩).elim
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := j.isLt
      exact ite_eq_right_iff.mpr fun hp ↦ by omega
  rw [hsum1, hsum2]
  have hiff0 : α = (⟨0, by omega⟩ : Fin (2 * N)) ∧ β = ⟨2 * N - 1, by omega⟩ ↔
      α.val = 0 ∧ β.val = 2 * N - 1 := by simp [Fin.ext_iff]
  have hiffN : α = (⟨2 * N - 1, by omega⟩ : Fin (2 * N)) ∧ β = ⟨0, by omega⟩ ↔
      β.val = 0 ∧ α.val = 2 * N - 1 := by simp [Fin.ext_iff, and_comm]
  simp only [hiff0, hiffN]
  have h4cases : ∀ (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D],
      (A → ¬ B ∧ ¬ C ∧ ¬ D) → (B → ¬ C ∧ ¬ D) → (C → ¬ D) →
      (if A ∨ B then (-1 : ℝ) else if C ∨ D then 1 else 0) =
        (if B then -1 else if D then 1 else 0) +
          ((if A then -1 else 0) + (if C then 1 else 0)) := by
    intro A B C D _ _ _ _ hA hB hC
    by_cases ha : A
    · have ⟨hb, hc, hd⟩ := hA ha; simp [ha, hb, hc, hd]
    · by_cases hb : B
      · have ⟨hc, _⟩ := hB hb; simp [ha, hb, hc]
      · by_cases hc : C
        · have hd := hC hc; simp [ha, hb, hc, hd]
        · by_cases hd : D <;> simp [ha, hb, hc, hd]
  exact h4cases _ _ _ _
    (fun h ↦ ⟨by omega, by omega, by omega⟩)
    (fun h ↦ ⟨by omega, by omega⟩)
    (fun h ↦ by omega)

/-- Ordered product of planar Givens rotations along a list of Majorana index pairs. -/
noncomputable def listGivensMat (N : ℕ)
    (l : List (Fin (2 * N) × Fin (2 * N))) (θ : ℝ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  (l.map fun pq ↦
    Matrix.givensMatrix pq.1 pq.2 (Real.cos (2 * θ)) (Real.sin (2 * θ))).foldr (· * ·) 1

private lemma listGivensMat_mem_orthogonalGroup {N : ℕ}
    {l : List (Fin (2 * N) × Fin (2 * N))} (hl : ∀ pq ∈ l, pq.1 ≠ pq.2) (θ : ℝ) :
    listGivensMat N l θ ∈ Matrix.orthogonalGroup (Fin (2 * N)) ℝ := by
  induction l with
  | nil => exact Submonoid.one_mem _
  | cons pq l ih =>
    simp only [listGivensMat, List.map_cons, List.foldr_cons]
    have hcs : ‖Real.cos (2 * θ)‖ ^ 2 + ‖Real.sin (2 * θ)‖ ^ 2 = 1 := by
      simp [Real.cos_sq_add_sin_sq]
    exact Submonoid.mul_mem _
      (Matrix.givensMatrix_mem_unitaryGroup (hl pq (by simp)) hcs)
      (ih fun r hr ↦ hl r (by simp [hr]))

private def pairsDisjoint {M : ℕ} : List (Fin M × Fin M) → Prop
  | [] => True
  | pq :: l =>
      pq.1 ≠ pq.2 ∧
      (∀ r ∈ l, pq.1 ≠ r.1 ∧ pq.1 ≠ r.2 ∧ pq.2 ≠ r.1 ∧ pq.2 ≠ r.2) ∧
      pairsDisjoint l

private lemma listGivensMat_apply_of_pairsDisjoint {N : ℕ}
    {l : List (Fin (2 * N) × Fin (2 * N))} (hl : pairsDisjoint l) (θ : ℝ)
    (i j : Fin (2 * N)) :
    listGivensMat N l θ i j =
      if i = j then (if ∃ pq ∈ l, i = pq.1 ∨ i = pq.2 then Real.cos (2 * θ) else 1)
      else if (i, j) ∈ l then Real.sin (2 * θ)
      else if (j, i) ∈ l then -Real.sin (2 * θ)
      else 0 := by
  induction l generalizing i j with
  | nil => simp [listGivensMat, Matrix.one_apply]
  | cons pq l ih =>
    rcases hl with ⟨hpq, hdisj, htail⟩
    have ih' := fun a b ↦ ih htail a b
    have hp_not_mem : ¬ ∃ r ∈ l, pq.1 = r.1 ∨ pq.1 = r.2 := by
      rintro ⟨r, hr, h | h⟩
      · exact (hdisj r hr).1 h
      · exact (hdisj r hr).2.1 h
    have hq_not_mem : ¬ ∃ r ∈ l, pq.2 = r.1 ∨ pq.2 = r.2 := by
      rintro ⟨r, hr, h | h⟩
      · exact (hdisj r hr).2.2.1 h
      · exact (hdisj r hr).2.2.2 h
    have hp_row : ∀ k : Fin (2 * N), listGivensMat N l θ pq.1 k = if pq.1 = k then 1 else 0 := by
      intro k
      rw [ih']
      by_cases hk : pq.1 = k
      · subst hk; simp [hp_not_mem]
      · have h1 : (pq.1, k) ∉ l := fun h ↦ hp_not_mem ⟨(pq.1, k), h, Or.inl rfl⟩
        have h2 : (k, pq.1) ∉ l := fun h ↦ hp_not_mem ⟨(k, pq.1), h, Or.inr rfl⟩
        simp [hk, h1, h2]
    have hq_row : ∀ k : Fin (2 * N), listGivensMat N l θ pq.2 k = if pq.2 = k then 1 else 0 := by
      intro k
      rw [ih']
      by_cases hk : pq.2 = k
      · subst hk; simp [hq_not_mem]
      · have h1 : (pq.2, k) ∉ l := fun h ↦ hq_not_mem ⟨(pq.2, k), h, Or.inl rfl⟩
        have h2 : (k, pq.2) ∉ l := fun h ↦ hq_not_mem ⟨(k, pq.2), h, Or.inr rfl⟩
        simp [hk, h1, h2]
    set c : ℝ := Real.cos (2 * θ)
    set s : ℝ := Real.sin (2 * θ)
    have hmul : listGivensMat N (pq :: l) θ i j =
        ∑ k : Fin (2 * N),
          Matrix.givensMatrix pq.1 pq.2 c s i k * listGivensMat N l θ k j := by
      simp [listGivensMat, Matrix.mul_apply, c, s]
    rw [hmul]
    by_cases hip : i = pq.1
    · subst i
      have hsum : (∑ k : Fin (2 * N),
            Matrix.givensMatrix pq.1 pq.2 c s pq.1 k * listGivensMat N l θ k j) =
          c * listGivensMat N l θ pq.1 j + s * listGivensMat N l θ pq.2 j := by
        rw [← Finset.sum_subset (Finset.subset_univ {pq.1, pq.2})]
        · rw [Finset.sum_pair hpq, Matrix.givensMatrix_apply_pp,
            Matrix.givensMatrix_apply_pq hpq]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [Matrix.givensMatrix_apply_of_ne_col hk.1 hk.2, ite_eq_right (Ne.symm hk.1),
            zero_mul]
      rw [hsum, hp_row, hq_row]
      by_cases hij : pq.1 = j
      · subst j; simp [c, hpq, hpq.symm]
      · by_cases hqj : pq.2 = j
        · subst j
          have heq : (pq.1, pq.2) = pq := Prod.ext rfl rfl
          simp [s, hij, heq]
        · have hne1 : (pq.1, j) ≠ pq := fun h ↦ hqj (congrArg Prod.snd h).symm
          have hne2 : (j, pq.1) ≠ pq := fun h ↦ hij (congrArg Prod.fst h).symm
          have h1 : (pq.1, j) ∉ l := fun h ↦ hp_not_mem ⟨_, h, Or.inl rfl⟩
          have h2 : (j, pq.1) ∉ l := fun h ↦ hp_not_mem ⟨_, h, Or.inr rfl⟩
          simp [hij, hqj, hne1, hne2, h1, h2]
    · by_cases hiq : i = pq.2
      · subst i
        have hsum : (∑ k : Fin (2 * N),
              Matrix.givensMatrix pq.1 pq.2 c s pq.2 k * listGivensMat N l θ k j) =
            (-s) * listGivensMat N l θ pq.1 j + c * listGivensMat N l θ pq.2 j := by
          rw [← Finset.sum_subset (Finset.subset_univ {pq.1, pq.2})]
          · rw [Finset.sum_pair hpq, Matrix.givensMatrix_apply_qp hpq,
              Matrix.givensMatrix_apply_qq hpq, star_trivial, star_trivial]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            rw [Matrix.givensMatrix_apply_of_ne_col hk.1 hk.2, ite_eq_right (Ne.symm hk.2),
              zero_mul]
        rw [hsum, hp_row, hq_row]
        by_cases hij : pq.2 = j
        · subst j; simp [c, hpq, hpq.symm]
        · by_cases hpj : pq.1 = j
          · subst j
            have heq : (pq.1, pq.2) = pq := Prod.ext rfl rfl
            have hne1 : (pq.2, pq.1) ≠ pq := fun h ↦ hpq (congrArg Prod.fst h).symm
            have h1 : (pq.2, pq.1) ∉ l := fun h ↦ hq_not_mem ⟨_, h, Or.inl rfl⟩
            simp [s, hij, hne1, h1, heq]
          · have hne1 : (pq.2, j) ≠ pq := fun h ↦ hpq (congrArg Prod.fst h).symm
            have hne2 : (j, pq.2) ≠ pq := fun h ↦ hpj (congrArg Prod.fst h).symm
            have h1 : (pq.2, j) ∉ l := fun h ↦ hq_not_mem ⟨_, h, Or.inl rfl⟩
            have h2 : (j, pq.2) ∉ l := fun h ↦ hq_not_mem ⟨_, h, Or.inr rfl⟩
            simp [hij, hpj, hne1, hne2, h1, h2]
      · have hsingle : (∑ k : Fin (2 * N),
              Matrix.givensMatrix pq.1 pq.2 c s i k * listGivensMat N l θ k j) =
            listGivensMat N l θ i j := by
          refine Eq.trans (Finset.sum_eq_single i (fun k _ hki ↦ ?_) (by simp)) ?_
          · rw [Matrix.givensMatrix_apply_of_ne_row hip hiq]
            simp [Ne.symm hki]
          · rw [Matrix.givensMatrix_apply_of_ne_row hip hiq]
            simp
        rw [hsingle, ih']
        have hne_or : ¬ (i = pq.1 ∨ i = pq.2) := not_or.mpr ⟨hip, hiq⟩
        have hne1 : (i, j) ≠ pq := fun h ↦ hip (congrArg Prod.fst h)
        have hne2 : (j, i) ≠ pq := fun h ↦ hiq (congrArg Prod.snd h)
        simp [List.mem_cons, hne_or, hne1, hne2, c, s]

/-- Disjoint on-site Majorana pairs $(a_j, b_j) = (2j, 2j+1)$ coupled by the mixer unitary. -/
def mixerPairs (N : ℕ) : List (Fin (2 * N) × Fin (2 * N)) :=
  (List.finRange N).map fun j ↦ (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩)

/-- Disjoint inter-site Majorana pairs coupled by the Ring of Disagrees cost unitary. -/
def costPairs {N : ℕ} (hN : 2 ≤ N) : List (Fin (2 * N) × Fin (2 * N)) :=
  (⟨0, by omega⟩, ⟨2 * N - 1, by omega⟩) ::
    ((List.finRange (N - 1)).map fun j ↦
      (⟨2 * j.val + 1, by omega⟩, ⟨2 * (j.val + 1), by omega⟩))

private lemma mixerPairs_disjoint (N : ℕ) : pairsDisjoint (mixerPairs N) := by
  have hgen : ∀ l : List (Fin N), l.Nodup →
      pairsDisjoint (M := 2 * N)
        (l.map fun j ↦ (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩)) := by
    intro l hnod
    induction l with
    | nil => trivial
    | cons a t ih =>
      rcases List.nodup_cons.mp hnod with ⟨hat, ht⟩
      refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega, fun r hr ↦ ?_, ih ht⟩
      simp only [List.mem_map] at hr
      rcases hr with ⟨b, hb, rfl⟩
      have hab : a.val ≠ b.val := fun hv ↦ hat (Fin.ext hv ▸ hb)
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        have hv := congrArg Fin.val h <;> dsimp at hv <;> omega
  exact hgen (List.finRange N) (List.nodup_finRange N)

private lemma costPairs_disjoint {N : ℕ} (hN : 2 ≤ N) : pairsDisjoint (costPairs hN) := by
  have hgen : ∀ l : List (Fin (N - 1)), l.Nodup →
      pairsDisjoint (M := 2 * N)
        (l.map fun j ↦ (⟨2 * j.val + 1, by omega⟩, ⟨2 * (j.val + 1), by omega⟩)) := by
    intro l hnod
    induction l with
    | nil => trivial
    | cons a t ih =>
      rcases List.nodup_cons.mp hnod with ⟨hat, ht⟩
      refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega, fun r hr ↦ ?_, ih ht⟩
      simp only [List.mem_map] at hr
      rcases hr with ⟨b, hb, rfl⟩
      have hab : a.val ≠ b.val := fun hv ↦ hat (Fin.ext hv ▸ hb)
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        have hv := congrArg Fin.val h <;> dsimp at hv <;> omega
  refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega, fun r hr ↦ ?_,
    hgen (List.finRange (N - 1)) (List.nodup_finRange (N - 1))⟩
  simp only [List.mem_map] at hr
  rcases hr with ⟨j, _, rfl⟩
  have hj := j.isLt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have hv := congrArg Fin.val h <;> dsimp at hv <;> omega

/-- Exact $2N \times 2N$ real orthogonal Heisenberg matrix `heisenbergMixerMat N β` for the
transverse-field mixer unitary $U_M(\beta)$. -/
noncomputable def heisenbergMixerMat (N : ℕ) (β : ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  listGivensMat N (mixerPairs N) β

/-- Closed-form decomposition of `heisenbergMixerMat`:
$M_{\mathrm{mix}}(\beta) = \cos(2\beta) I + \sin(2\beta) \Omega_0$. -/
theorem heisenbergMixerMat_eq (N : ℕ) (β : ℝ) :
    heisenbergMixerMat N β = Real.cos (2 * β) • 1 + Real.sin (2 * β) • initCovMat N := by
  ext α γ
  rw [heisenbergMixerMat, listGivensMat_apply_of_pairsDisjoint (mixerPairs_disjoint N) β α γ]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, initCovMat_apply]
  have hmem : ∀ u v : Fin (2 * N), (u, v) ∈ mixerPairs N ↔
      u.val % 2 = 0 ∧ v.val = u.val + 1 := fun u v ↦ by
    simp only [mixerPairs, List.mem_map, List.mem_finRange, true_and, Prod.ext_iff, Fin.ext_iff]
    constructor
    · rintro ⟨j, hu, hv⟩; omega
    · rintro ⟨hu, hv⟩
      exact ⟨⟨u.val / 2, by omega⟩, by dsimp; omega, by dsimp; omega⟩
  have hex : ∃ pq ∈ mixerPairs N, α = pq.1 ∨ α = pq.2 := by
    refine ⟨(⟨2 * (α.val / 2), by omega⟩, ⟨2 * (α.val / 2) + 1, by omega⟩), ?_, ?_⟩
    · simp only [mixerPairs, List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨α.val / 2, by omega⟩, rfl⟩
    · by_cases hp : α.val % 2 = 0
      · exact Or.inl (Fin.ext (by dsimp; omega))
      · exact Or.inr (Fin.ext (by dsimp; omega))
  by_cases hαγ : α = γ
  · subst hαγ
    have hnot : ¬ (α.val % 2 = 0 ∧ α.val = α.val + 1) := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hex).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
    ring
  · simp only [hαγ, ↓reduceIte, hmem α γ, hmem γ α]
    split_ifs <;> ring

/-- `heisenbergMixerMat N β` belongs to `Matrix.orthogonalGroup (Fin (2 * N)) ℝ`. -/
lemma heisenbergMixerMat_mem_orthogonalGroup (N : ℕ) (β : ℝ) :
    heisenbergMixerMat N β ∈ Matrix.orthogonalGroup (Fin (2 * N)) ℝ := by
  refine listGivensMat_mem_orthogonalGroup (fun pq hpq ↦ ?_) β
  simp only [mixerPairs, List.mem_map] at hpq
  rcases hpq with ⟨j, _, rfl⟩
  intro h
  have hv := congrArg Fin.val h
  dsimp at hv
  omega

/-- Exact $2N \times 2N$ real orthogonal Heisenberg matrix `heisenbergCostMat N γ` for the
Ring of Disagrees cost unitary in the even $X$-parity sector. -/
noncomputable def heisenbergCostMat (N : ℕ) (γ : ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  if hN : 2 ≤ N then listGivensMat N (costPairs hN) γ else 1

/-- Closed-form decomposition of `heisenbergCostMat` for $N \ge 2$:
$M_{\mathrm{cost}}(\gamma) = \cos(2\gamma) I - \sin(2\gamma) C_N$. -/
theorem heisenbergCostMat_eq {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) :
    heisenbergCostMat N γ = Real.cos (2 * γ) • 1 - Real.sin (2 * γ) • costSkewMat N := by
  ext α β
  have hdef : heisenbergCostMat N γ = listGivensMat N (costPairs hN) γ := by
    simp [heisenbergCostMat, hN]
  rw [hdef, listGivensMat_apply_of_pairsDisjoint (costPairs_disjoint hN) γ α β]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, costSkewMat_apply]
  have hmem : ∀ u v : Fin (2 * N), (u, v) ∈ costPairs hN ↔
      (u.val % 2 = 1 ∧ u.val + 1 < 2 * N ∧ v.val = u.val + 1) ∨
        (u.val = 0 ∧ v.val = 2 * N - 1) := fun u v ↦ by
    simp only [costPairs, List.mem_cons, List.mem_map, List.mem_finRange, true_and, Prod.ext_iff,
      Fin.ext_iff]
    constructor
    · rintro (⟨hu, hv⟩ | ⟨j, hu, hv⟩)
      · exact Or.inr ⟨hu, hv⟩
      · have hj := j.isLt
        exact Or.inl ⟨by omega, by omega, by omega⟩
    · rintro (⟨hpar, hlt, hv⟩ | ⟨hu, hv⟩)
      · right
        exact ⟨⟨u.val / 2, by omega⟩, by dsimp; omega, by dsimp; omega⟩
      · left; exact ⟨hu, hv⟩
  have hex : ∃ pq ∈ costPairs hN, α = pq.1 ∨ α = pq.2 := by
    by_cases h0 : α.val = 0 ∨ α.val = 2 * N - 1
    · refine ⟨(⟨0, by omega⟩, ⟨2 * N - 1, by omega⟩), List.mem_cons_self, ?_⟩
      rcases h0 with h0 | h0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h0)
    · have h1 : 1 ≤ α.val ∧ α.val ≤ 2 * N - 2 := by
        have := α.isLt; omega
      let j : Fin (N - 1) := ⟨(α.val - 1) / 2, by omega⟩
      refine ⟨(⟨2 * j.val + 1, by omega⟩, ⟨2 * (j.val + 1), by omega⟩), ?_, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      · by_cases hp : α.val % 2 = 1
        · exact Or.inl (Fin.ext (by dsimp [j]; omega))
        · exact Or.inr (Fin.ext (by dsimp [j]; omega))
  by_cases hαβ : α = β
  · subst hαβ
    have hnot : ¬ ((α.val % 2 = 1 ∧ α.val + 1 < 2 * N ∧ α.val = α.val + 1) ∨
        (α.val = 0 ∧ α.val = 2 * N - 1)) := by omega
    simp only [↓reduceIte, hex, hnot]
    ring
  · simp only [hαβ, ↓reduceIte, hmem α β, hmem β α]
    split_ifs <;> ring

/-- `heisenbergCostMat N γ` belongs to `Matrix.orthogonalGroup (Fin (2 * N)) ℝ`. -/
lemma heisenbergCostMat_mem_orthogonalGroup (N : ℕ) (γ : ℝ) :
    heisenbergCostMat N γ ∈ Matrix.orthogonalGroup (Fin (2 * N)) ℝ := by
  rw [heisenbergCostMat]
  split_ifs with hN
  · refine listGivensMat_mem_orthogonalGroup (fun pq hpq ↦ ?_) γ
    simp only [costPairs, List.mem_cons, List.mem_map] at hpq
    rcases hpq with rfl | ⟨j, _, rfl⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
      dsimp at hv <;> omega
  · exact Submonoid.one_mem _

/-- Exact $2N \times 2N$ real orthogonal Heisenberg transition matrix `heisenbergMat N γ β`
for depth-$p$ Ring of Disagrees QAOA. -/
noncomputable def heisenbergMat (N : ℕ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ
  | 0, _, _ => 1
  | p + 1, γ, β =>
    (heisenbergMixerMat N (β (Fin.last p)) * heisenbergCostMat N (γ (Fin.last p))) *
      heisenbergMat N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)

lemma heisenbergMat_zero (N : ℕ) (γ β : Fin 0 → ℝ) : heisenbergMat N γ β = 1 := rfl

lemma heisenbergMat_succ (N : ℕ) {p : ℕ} (γ β : Fin (p + 1) → ℝ) :
    heisenbergMat N γ β =
      (heisenbergMixerMat N (β (Fin.last p)) * heisenbergCostMat N (γ (Fin.last p))) *
        heisenbergMat N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) :=
  rfl

/-- `heisenbergMat N γ β` belongs to `Matrix.orthogonalGroup (Fin (2 * N)) ℝ`. -/
lemma heisenbergMat_mem_orthogonalGroup (N : ℕ) {p : ℕ} (γ β : Fin p → ℝ) :
    heisenbergMat N γ β ∈ Matrix.orthogonalGroup (Fin (2 * N)) ℝ := by
  induction p with
  | zero => exact Submonoid.one_mem _
  | succ p ih =>
    rw [heisenbergMat]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (heisenbergMixerMat_mem_orthogonalGroup N _)
        (heisenbergCostMat_mem_orthogonalGroup N _))
      (ih _ _)

end SkewAndGivensMatrices

section HeisenbergFlowAndTrace

/-- Planar Majorana pair rotation unitary
$\exp(\theta \gamma_p \gamma_q) = \cos(\theta)\,\mathrm{id} + \sin(\theta)\,\gamma_p \gamma_q$. -/
noncomputable def majPairRotOp (N : ℕ) (p q : Fin (2 * N)) (θ : ℝ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  (Real.cos θ : ℂ) • LinearMap.id + (Real.sin θ : ℂ) • (maj N p ∘ₗ maj N q)

private lemma majPairRotOp_zero (N : ℕ) (p q : Fin (2 * N)) :
    majPairRotOp N p q 0 = LinearMap.id := by
  simp [majPairRotOp]

private lemma maj_comp_anti {N : ℕ} {p q : Fin (2 * N)} (hpq : p ≠ q) :
    maj N q ∘ₗ maj N p = -(maj N p ∘ₗ maj N q) := by
  have hanti := anticommutatorOp_maj_of_ne hpq
  rw [QuantumInformation.anticommutatorOp_def] at hanti
  exact eq_neg_of_add_eq_zero_right hanti

private lemma majPairRotOp_comp {N : ℕ} {p q : Fin (2 * N)} (hpq : p ≠ q) (θ₁ θ₂ : ℝ) :
    majPairRotOp N p q θ₁ ∘ₗ majPairRotOp N p q θ₂ = majPairRotOp N p q (θ₁ + θ₂) := by
  have hanti := maj_comp_anti hpq
  have hsq : (maj N p ∘ₗ maj N q) ∘ₗ (maj N p ∘ₗ maj N q) = -LinearMap.id := by
    calc
      (maj N p ∘ₗ maj N q) ∘ₗ (maj N p ∘ₗ maj N q)
        = maj N p ∘ₗ (maj N q ∘ₗ maj N p) ∘ₗ maj N q := by simp only [LinearMap.comp_assoc]
      _ = maj N p ∘ₗ (-(maj N p ∘ₗ maj N q)) ∘ₗ maj N q := by rw [hanti]
      _ = -((maj N p ∘ₗ maj N p) ∘ₗ (maj N q ∘ₗ maj N q)) := by
        simp only [LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.comp_assoc]
      _ = -LinearMap.id := by rw [maj_comp_self, maj_comp_self, LinearMap.id_comp]
  ext ψ x
  simp only [majPairRotOp, LinearMap.comp_add, LinearMap.add_comp, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id, hsq, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.id_apply, PiLp.add_apply,
    PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Real.cos_add, Real.sin_add,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  ring

private lemma inner_majPairRotOp {N : ℕ} {p q : Fin (2 * N)} (hpq : p ≠ q) (θ : ℝ)
    (ψ φ : QuantumInformation.QubitSpace N) :
    ⟪majPairRotOp N p q θ ψ, majPairRotOp N p q θ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have hanti := maj_comp_anti hpq
  have hadj : ∀ u v : QuantumInformation.QubitSpace N,
      ⟪(maj N p ∘ₗ maj N q) u, v⟫_ℂ = -⟪u, (maj N p ∘ₗ maj N q) v⟫_ℂ := by
    intro u v
    rw [LinearMap.comp_apply, isSymmetric_maj N p, isSymmetric_maj N q, ← LinearMap.comp_apply,
      hanti, LinearMap.neg_apply, inner_neg_right]
  have hleft : ∀ u v : QuantumInformation.QubitSpace N,
      ⟪majPairRotOp N p q θ u, v⟫_ℂ = ⟪u, majPairRotOp N p q (-θ) v⟫_ℂ := by
    intro u v
    simp only [majPairRotOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_add_left, inner_smul_left, inner_add_right, inner_smul_right,
      Complex.conj_ofReal, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, hadj]
    ring
  rw [hleft, ← LinearMap.comp_apply, majPairRotOp_comp hpq, neg_add_cancel, majPairRotOp_zero,
    LinearMap.id_apply]

private lemma majPairRotOp_conj_maj {N : ℕ} {p q : Fin (2 * N)} (hpq : p ≠ q) (θ : ℝ)
    (μ : Fin (2 * N)) :
    majPairRotOp N p q (-θ) ∘ₗ maj N μ ∘ₗ majPairRotOp N p q θ =
      ∑ ν : Fin (2 * N),
        ((Matrix.givensMatrix p q (Real.cos (2 * θ)) (Real.sin (2 * θ)) μ ν : ℝ) : ℂ) •
          maj N ν := by
  have hanti := maj_comp_anti hpq
  have hcomm_op : ∀ (χ : Fin (2 * N)) (hc : (maj N p ∘ₗ maj N q) ∘ₗ maj N χ =
      -(maj N χ ∘ₗ (maj N p ∘ₗ maj N q))),
      majPairRotOp N p q (-θ) ∘ₗ maj N χ ∘ₗ majPairRotOp N p q θ =
        (Real.cos (2 * θ) : ℂ) • maj N χ -
          (Real.sin (2 * θ) : ℂ) • ((maj N p ∘ₗ maj N q) ∘ₗ maj N χ) := by
    intro χ hc
    have hmove : maj N χ ∘ₗ majPairRotOp N p q θ = majPairRotOp N p q (-θ) ∘ₗ maj N χ := by
      simp only [majPairRotOp, LinearMap.comp_add, LinearMap.add_comp, LinearMap.smul_comp,
        LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg]
      have hc' : maj N χ ∘ₗ (maj N p ∘ₗ maj N q) = -((maj N p ∘ₗ maj N q) ∘ₗ maj N χ) :=
        neg_eq_iff_eq_neg.mp hc.symm
      rw [hc', smul_neg, neg_smul]
    rw [LinearMap.comp_assoc, hmove, ← LinearMap.comp_assoc, majPairRotOp_comp hpq]
    have h2 : (-θ + -θ) = -(2 * θ) := by ring
    rw [h2]
    simp only [majPairRotOp, LinearMap.add_comp, LinearMap.smul_comp, LinearMap.id_comp,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul, LinearMap.neg_comp,
      sub_eq_add_neg, LinearMap.comp_assoc]
  by_cases hμp : μ = p
  · subst μ
    have hc : (maj N p ∘ₗ maj N q) ∘ₗ maj N p = -(maj N p ∘ₗ (maj N p ∘ₗ maj N q)) := by
      calc
        (maj N p ∘ₗ maj N q) ∘ₗ maj N p
          = maj N p ∘ₗ (maj N q ∘ₗ maj N p) := by rw [LinearMap.comp_assoc]
        _ = maj N p ∘ₗ (-(maj N p ∘ₗ maj N q)) := by rw [hanti]
        _ = -(maj N p ∘ₗ (maj N p ∘ₗ maj N q)) := by rw [LinearMap.comp_neg]
    have hJ : (maj N p ∘ₗ maj N q) ∘ₗ maj N p = -maj N q := by
      rw [LinearMap.comp_assoc, hanti, LinearMap.comp_neg, ← LinearMap.comp_assoc,
        maj_comp_self, LinearMap.id_comp]
    rw [hcomm_op p hc, hJ, smul_neg, sub_neg_eq_add]
    have hsum :
        (∑ ν : Fin (2 * N),
            ((Matrix.givensMatrix p q (Real.cos (2 * θ)) (Real.sin (2 * θ)) p ν : ℝ) : ℂ) •
              maj N ν) =
          (Real.cos (2 * θ) : ℂ) • maj N p + (Real.sin (2 * θ) : ℂ) • maj N q := by
      rw [← Finset.sum_subset (Finset.subset_univ {p, q})]
      · rw [Finset.sum_pair hpq, Matrix.givensMatrix_apply_pp,
          Matrix.givensMatrix_apply_pq hpq]
      · intro ν _ hν
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hν
        rw [Matrix.givensMatrix_apply_of_ne_col hν.1 hν.2, ite_eq_right (Ne.symm hν.1),
          Complex.ofReal_zero, zero_smul]
    exact hsum.symm
  · by_cases hμq : μ = q
    · subst μ
      have hc : (maj N p ∘ₗ maj N q) ∘ₗ maj N q = -(maj N q ∘ₗ (maj N p ∘ₗ maj N q)) := by
        calc
          (maj N p ∘ₗ maj N q) ∘ₗ maj N q
            = maj N p ∘ₗ (maj N q ∘ₗ maj N q) := by rw [LinearMap.comp_assoc]
          _ = maj N p := by rw [maj_comp_self, LinearMap.comp_id]
          _ = -((maj N q ∘ₗ maj N p) ∘ₗ maj N q) := by
            rw [hanti, LinearMap.neg_comp, neg_neg, LinearMap.comp_assoc, maj_comp_self,
              LinearMap.comp_id]
          _ = -(maj N q ∘ₗ (maj N p ∘ₗ maj N q)) := by rw [LinearMap.comp_assoc]
      have hJ : (maj N p ∘ₗ maj N q) ∘ₗ maj N q = maj N p := by
        rw [LinearMap.comp_assoc, maj_comp_self, LinearMap.comp_id]
      rw [hcomm_op q hc, hJ]
      have hsum :
          (∑ ν : Fin (2 * N),
              ((Matrix.givensMatrix p q (Real.cos (2 * θ)) (Real.sin (2 * θ)) q ν : ℝ) : ℂ) •
                maj N ν) =
            (Real.cos (2 * θ) : ℂ) • maj N q - (Real.sin (2 * θ) : ℂ) • maj N p := by
        rw [← Finset.sum_subset (Finset.subset_univ {p, q})]
        · rw [Finset.sum_pair hpq, Matrix.givensMatrix_apply_qp hpq,
            Matrix.givensMatrix_apply_qq hpq, star_trivial, star_trivial, Complex.ofReal_neg,
            neg_smul, sub_eq_add_neg, add_comm]
        · intro ν _ hν
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hν
          rw [Matrix.givensMatrix_apply_of_ne_col hν.1 hν.2, ite_eq_right (Ne.symm hν.2),
            Complex.ofReal_zero, zero_smul]
      exact hsum.symm
    · have hpμ := maj_comp_anti (Ne.symm hμp)
      have hqμ := maj_comp_anti (Ne.symm hμq)
      have hcomm : maj N μ ∘ₗ majPairRotOp N p q θ = majPairRotOp N p q θ ∘ₗ maj N μ := by
        have hJ : maj N μ ∘ₗ (maj N p ∘ₗ maj N q) = (maj N p ∘ₗ maj N q) ∘ₗ maj N μ := by
          calc
            maj N μ ∘ₗ (maj N p ∘ₗ maj N q)
              = (maj N μ ∘ₗ maj N p) ∘ₗ maj N q := by rw [← LinearMap.comp_assoc]
            _ = (-(maj N p ∘ₗ maj N μ)) ∘ₗ maj N q := by rw [hpμ]
            _ = -(maj N p ∘ₗ (maj N μ ∘ₗ maj N q)) := by
              rw [LinearMap.neg_comp, LinearMap.comp_assoc]
            _ = -(maj N p ∘ₗ (-(maj N q ∘ₗ maj N μ))) := by rw [hqμ]
            _ = (maj N p ∘ₗ maj N q) ∘ₗ maj N μ := by
              rw [LinearMap.comp_neg, neg_neg, LinearMap.comp_assoc]
        simp only [majPairRotOp, LinearMap.comp_add, LinearMap.add_comp, LinearMap.smul_comp,
          LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id, hJ]
      rw [hcomm, ← LinearMap.comp_assoc, majPairRotOp_comp hpq, neg_add_cancel, majPairRotOp_zero,
        LinearMap.id_comp]
      have hsum :
          (∑ ν : Fin (2 * N),
              ((Matrix.givensMatrix p q (Real.cos (2 * θ)) (Real.sin (2 * θ)) μ ν : ℝ) : ℂ) •
                maj N ν) =
            maj N μ := by
        refine Eq.trans (Finset.sum_eq_single μ (fun ν _ hνμ ↦ ?_) (by simp)) ?_
        · rw [Matrix.givensMatrix_apply_of_ne_row hμp hμq]
          simp [Ne.symm hνμ]
        · rw [Matrix.givensMatrix_apply_of_ne_row hμp hμq]
          simp
      exact hsum.symm

/-- Ordered composition of Majorana pair rotations along a list of index pairs. -/
noncomputable def listMajRot (N : ℕ)
    (l : List (Fin (2 * N) × Fin (2 * N))) (θ : ℝ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  (l.map fun pq ↦ majPairRotOp N pq.1 pq.2 θ).foldr LinearMap.comp LinearMap.id

/-- Inverse of `listMajRot` obtained by reversing the pair order and negating the angle. -/
noncomputable def listMajRotInv (N : ℕ) :
    List (Fin (2 * N) × Fin (2 * N)) → ℝ →
      (QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
  | [], _ => LinearMap.id
  | pq :: l, θ => listMajRotInv N l θ ∘ₗ majPairRotOp N pq.1 pq.2 (-θ)

private lemma linearMap_comp_sum {V : Type*} [AddCommMonoid V] [Module ℂ V] {ι : Type*}
    (s : Finset ι) (A : V →ₗ[ℂ] V) (f : ι → (V →ₗ[ℂ] V)) :
    A ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, A ∘ₗ f i := by ext v; simp

private lemma linearMap_sum_comp {V : Type*} [AddCommMonoid V] [Module ℂ V] {ι : Type*}
    (s : Finset ι) (f : ι → (V →ₗ[ℂ] V)) (B : V →ₗ[ℂ] V) :
    (∑ i ∈ s, f i) ∘ₗ B = ∑ i ∈ s, f i ∘ₗ B := by ext v; simp

private lemma listMajRot_spec {N : ℕ} {l : List (Fin (2 * N) × Fin (2 * N))}
    (hl : ∀ pq ∈ l, pq.1 ≠ pq.2) (θ : ℝ) :
    (listMajRotInv N l θ ∘ₗ listMajRot N l θ = LinearMap.id) ∧
    (listMajRot N l θ ∘ₗ listMajRotInv N l θ = LinearMap.id) ∧
    (∀ ψ φ, ⟪listMajRot N l θ ψ, listMajRot N l θ φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) ∧
    (∀ μ, listMajRotInv N l θ ∘ₗ maj N μ ∘ₗ listMajRot N l θ =
      ∑ ν : Fin (2 * N), (listGivensMat N l θ μ ν : ℂ) • maj N ν) := by
  induction l with
  | nil =>
    refine ⟨LinearMap.id_comp _, LinearMap.id_comp _, fun _ _ ↦ rfl, fun μ ↦ ?_⟩
    simp [listMajRotInv, listMajRot, listGivensMat, Matrix.one_apply]
  | cons pq l ih =>
    have hpq : pq.1 ≠ pq.2 := hl pq (by simp)
    rcases ih (fun r hr ↦ hl r (by simp [hr])) with ⟨hinv1, hinv2, hinner, hconj⟩
    have hcons : listMajRot N (pq :: l) θ = majPairRotOp N pq.1 pq.2 θ ∘ₗ listMajRot N l θ :=
      rfl
    have hinvcons : listMajRotInv N (pq :: l) θ =
        listMajRotInv N l θ ∘ₗ majPairRotOp N pq.1 pq.2 (-θ) :=
      rfl
    refine ⟨?_, ?_, ?_, fun μ ↦ ?_⟩
    · calc
        listMajRotInv N (pq :: l) θ ∘ₗ listMajRot N (pq :: l) θ
          = listMajRotInv N l θ ∘ₗ
              (majPairRotOp N pq.1 pq.2 (-θ) ∘ₗ majPairRotOp N pq.1 pq.2 θ) ∘ₗ
              listMajRot N l θ := by simp only [hinvcons, hcons, LinearMap.comp_assoc]
        _ = listMajRotInv N l θ ∘ₗ listMajRot N l θ := by
              rw [majPairRotOp_comp hpq, neg_add_cancel, majPairRotOp_zero, LinearMap.id_comp]
        _ = LinearMap.id := hinv1
    · calc
        listMajRot N (pq :: l) θ ∘ₗ listMajRotInv N (pq :: l) θ
          = majPairRotOp N pq.1 pq.2 θ ∘ₗ
              (listMajRot N l θ ∘ₗ listMajRotInv N l θ) ∘ₗ
              majPairRotOp N pq.1 pq.2 (-θ) := by simp only [hinvcons, hcons, LinearMap.comp_assoc]
        _ = majPairRotOp N pq.1 pq.2 θ ∘ₗ majPairRotOp N pq.1 pq.2 (-θ) := by
              rw [hinv2, LinearMap.id_comp]
        _ = LinearMap.id := by rw [majPairRotOp_comp hpq, add_neg_cancel, majPairRotOp_zero]
    · intro ψ φ
      rw [hcons, LinearMap.comp_apply, LinearMap.comp_apply, inner_majPairRotOp hpq, hinner]
    · rw [hinvcons, hcons]
      have hassoc :
          (listMajRotInv N l θ ∘ₗ majPairRotOp N pq.1 pq.2 (-θ)) ∘ₗ maj N μ ∘ₗ
            (majPairRotOp N pq.1 pq.2 θ ∘ₗ listMajRot N l θ) =
          listMajRotInv N l θ ∘ₗ
            (majPairRotOp N pq.1 pq.2 (-θ) ∘ₗ maj N μ ∘ₗ majPairRotOp N pq.1 pq.2 θ) ∘ₗ
            listMajRot N l θ := by
        simp only [LinearMap.comp_assoc]
      rw [hassoc, majPairRotOp_conj_maj hpq θ μ]
      simp only [linearMap_sum_comp, linearMap_comp_sum, LinearMap.smul_comp, LinearMap.comp_smul,
        hconj, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [listGivensMat, List.map_cons, List.foldr_cons, Matrix.mul_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]

private lemma pauliXRotOp_eq_majPairRotOp (N : ℕ) (β : ℝ) (j : Fin N) :
    QuantumInformation.pauliXRotOp β j =
      majPairRotOp N ⟨2 * j.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ β := by
  rw [QuantumInformation.pauliXRotOp_def, majPairRotOp, pauliXOp_eq_maj N j, smul_smul]
  have hcos : Complex.cos (β : ℂ) = (Real.cos β : ℂ) := (Complex.ofReal_cos β).symm
  have hsin : Complex.sin (β : ℂ) = (Real.sin β : ℂ) := (Complex.ofReal_sin β).symm
  have hI : -(Complex.I * (Real.sin β : ℂ) * Complex.I) = (Real.sin β : ℂ) := by
    linear_combination -(Real.sin β : ℂ) * Complex.I_sq
  rw [hcos, hsin, sub_eq_add_neg, ← neg_smul, hI]

private lemma qaoaMixerUnitary_eq_listMajRot (N : ℕ) (β : ℝ) :
    QuantumInformation.qaoaMixerUnitary β = listMajRot N (mixerPairs N) β := by
  rw [QuantumInformation.qaoaMixerUnitary_def, listMajRot, mixerPairs, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ ↦ pauliXRotOp_eq_majPairRotOp N β j

private lemma mixerPairs_ne (N : ℕ) : ∀ pq ∈ mixerPairs N, pq.1 ≠ pq.2 := by
  intro pq hpq
  simp only [mixerPairs, List.mem_map] at hpq
  rcases hpq with ⟨j, _, rfl⟩
  intro h
  have hv := congrArg Fin.val h
  dsimp at hv
  omega

/-- Heisenberg evolution of `maj N μ` under the transverse-field mixer `qaoaMixerUnitary β`. -/
theorem qaoaMixerUnitary_conj_maj (N : ℕ) (β : ℝ) (μ : Fin (2 * N)) :
    QuantumInformation.qaoaMixerUnitary (-β) ∘ₗ maj N μ ∘ₗ
        QuantumInformation.qaoaMixerUnitary β =
      ∑ ν : Fin (2 * N), (heisenbergMixerMat N β μ ν : ℂ) • maj N ν := by
  rcases listMajRot_spec (mixerPairs_ne N) β with ⟨hinv1, _, _, hconj⟩
  have hinv_eq : listMajRotInv N (mixerPairs N) β =
      QuantumInformation.qaoaMixerUnitary (n := N) (-β) := by
    calc
      listMajRotInv N (mixerPairs N) β
        = listMajRotInv N (mixerPairs N) β ∘ₗ
            (QuantumInformation.qaoaMixerUnitary (n := N) β ∘ₗ
              QuantumInformation.qaoaMixerUnitary (n := N) (-β)) := by
          rw [← QuantumInformation.qaoaMixerUnitary_add, add_neg_cancel,
            QuantumInformation.qaoaMixerUnitary_zero, LinearMap.comp_id]
      _ = (listMajRotInv N (mixerPairs N) β ∘ₗ listMajRot N (mixerPairs N) β) ∘ₗ
            QuantumInformation.qaoaMixerUnitary (n := N) (-β) := by
          rw [qaoaMixerUnitary_eq_listMajRot, LinearMap.comp_assoc]
      _ = QuantumInformation.qaoaMixerUnitary (n := N) (-β) := by
          rw [hinv1, LinearMap.id_comp]
  rw [← hinv_eq, qaoaMixerUnitary_eq_listMajRot, heisenbergMixerMat]
  exact hconj μ

/-- Even-$X$-parity Majorana quadratic cost unitary $U_C^{(+)}(\gamma)$ on `QubitSpace N`. -/
noncomputable def majoranaCostUnitary (N : ℕ) (γ : ℝ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  if hN : 2 ≤ N then listMajRot N (costPairs hN) γ else LinearMap.id

/-- Inverse of `majoranaCostUnitary N γ` on `QubitSpace N`. -/
noncomputable def majoranaCostUnitaryInv (N : ℕ) (γ : ℝ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  if hN : 2 ≤ N then listMajRotInv N (costPairs hN) γ else LinearMap.id

private lemma costPairs_ne {N : ℕ} (hN : 2 ≤ N) : ∀ pq ∈ costPairs hN, pq.1 ≠ pq.2 := by
  intro pq hpq
  simp only [costPairs, List.mem_cons, List.mem_map] at hpq
  rcases hpq with rfl | ⟨j, _, rfl⟩ <;>
    intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega

/-- Even-$X$-parity single QAOA layer $U_M(\beta) \circ U_C^{(+)}(\gamma)$. -/
noncomputable def majoranaQaoaLayer (N : ℕ) (γ β : ℝ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  QuantumInformation.qaoaMixerUnitary β ∘ₗ majoranaCostUnitary N γ

/-- Inverse of `majoranaQaoaLayer N γ β` on `QubitSpace N`. -/
noncomputable def majoranaQaoaLayerInv (N : ℕ) (γ β : ℝ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  majoranaCostUnitaryInv N γ ∘ₗ QuantumInformation.qaoaMixerUnitary (-β)

/-- Depth-$p$ even-$X$-parity Majorana QAOA circuit unitary. -/
noncomputable def majoranaQaoaUnitary (N : ℕ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) →
      (QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
  | 0, _, _ => LinearMap.id
  | p + 1, γ, β =>
    majoranaQaoaLayer N (γ (Fin.last p)) (β (Fin.last p)) ∘ₗ
      majoranaQaoaUnitary N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)

/-- Inverse of `majoranaQaoaUnitary N γ β` on `QubitSpace N`. -/
noncomputable def majoranaQaoaUnitaryInv (N : ℕ) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) →
      (QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N)
  | 0, _, _ => LinearMap.id
  | p + 1, γ, β =>
    majoranaQaoaUnitaryInv N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) ∘ₗ
      majoranaQaoaLayerInv N (γ (Fin.last p)) (β (Fin.last p))

private lemma majoranaQaoaUnitary_spec (N : ℕ) {p : ℕ} (γ β : Fin p → ℝ) :
    (majoranaQaoaUnitaryInv N γ β ∘ₗ majoranaQaoaUnitary N γ β = LinearMap.id) ∧
    (majoranaQaoaUnitary N γ β ∘ₗ majoranaQaoaUnitaryInv N γ β = LinearMap.id) ∧
    (∀ ψ φ, ⟪majoranaQaoaUnitary N γ β ψ, majoranaQaoaUnitary N γ β φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) ∧
    (∀ μ, majoranaQaoaUnitaryInv N γ β ∘ₗ maj N μ ∘ₗ majoranaQaoaUnitary N γ β =
      ∑ ν : Fin (2 * N), (heisenbergMat N γ β μ ν : ℂ) • maj N ν) := by
  induction p with
  | zero =>
    refine ⟨LinearMap.id_comp _, LinearMap.id_comp _, fun _ _ ↦ rfl, fun μ ↦ ?_⟩
    simp [majoranaQaoaUnitaryInv, majoranaQaoaUnitary, heisenbergMat, Matrix.one_apply]
  | succ p ih =>
    rcases ih (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) with ⟨hinv1, hinv2, hinner, hconj⟩
    set γp := γ (Fin.last p)
    set βp := β (Fin.last p)
    have hcost_spec :
        (majoranaCostUnitaryInv N γp ∘ₗ majoranaCostUnitary N γp = LinearMap.id) ∧
        (majoranaCostUnitary N γp ∘ₗ majoranaCostUnitaryInv N γp = LinearMap.id) ∧
        (∀ ψ φ, ⟪majoranaCostUnitary N γp ψ, majoranaCostUnitary N γp φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) ∧
        (∀ μ, majoranaCostUnitaryInv N γp ∘ₗ maj N μ ∘ₗ majoranaCostUnitary N γp =
          ∑ ν : Fin (2 * N), (heisenbergCostMat N γp μ ν : ℂ) • maj N ν) := by
      by_cases hN : 2 ≤ N
      · simpa [majoranaCostUnitary, majoranaCostUnitaryInv, heisenbergCostMat, hN] using
          listMajRot_spec (costPairs_ne hN) γp
      · refine ⟨?_, ?_, ?_, fun μ ↦ ?_⟩ <;>
          simp [majoranaCostUnitary, majoranaCostUnitaryInv, heisenbergCostMat, hN,
            Matrix.one_apply]
    rcases hcost_spec with ⟨hc1, hc2, hcinner, hcconj⟩
    have hm1 : QuantumInformation.qaoaMixerUnitary (n := N) (-βp) ∘ₗ
        QuantumInformation.qaoaMixerUnitary (n := N) βp = LinearMap.id := by
      rw [← QuantumInformation.qaoaMixerUnitary_add, neg_add_cancel,
        QuantumInformation.qaoaMixerUnitary_zero]
    have hm2 : QuantumInformation.qaoaMixerUnitary (n := N) βp ∘ₗ
        QuantumInformation.qaoaMixerUnitary (n := N) (-βp) = LinearMap.id := by
      rw [← QuantumInformation.qaoaMixerUnitary_add, add_neg_cancel,
        QuantumInformation.qaoaMixerUnitary_zero]
    have hlayer1 : majoranaQaoaLayerInv N γp βp ∘ₗ majoranaQaoaLayer N γp βp = LinearMap.id := by
      calc
        majoranaQaoaLayerInv N γp βp ∘ₗ majoranaQaoaLayer N γp βp
          = majoranaCostUnitaryInv N γp ∘ₗ
              (QuantumInformation.qaoaMixerUnitary (n := N) (-βp) ∘ₗ
                QuantumInformation.qaoaMixerUnitary (n := N) βp) ∘ₗ
              majoranaCostUnitary N γp := by
                simp only [majoranaQaoaLayerInv, majoranaQaoaLayer, LinearMap.comp_assoc]
        _ = majoranaCostUnitaryInv N γp ∘ₗ majoranaCostUnitary N γp := by
              rw [hm1, LinearMap.id_comp]
        _ = LinearMap.id := hc1
    have hlayer2 : majoranaQaoaLayer N γp βp ∘ₗ majoranaQaoaLayerInv N γp βp = LinearMap.id := by
      calc
        majoranaQaoaLayer N γp βp ∘ₗ majoranaQaoaLayerInv N γp βp
          = QuantumInformation.qaoaMixerUnitary (n := N) βp ∘ₗ
              (majoranaCostUnitary N γp ∘ₗ majoranaCostUnitaryInv N γp) ∘ₗ
              QuantumInformation.qaoaMixerUnitary (n := N) (-βp) := by
                simp only [majoranaQaoaLayerInv, majoranaQaoaLayer, LinearMap.comp_assoc]
        _ = QuantumInformation.qaoaMixerUnitary (n := N) βp ∘ₗ
              QuantumInformation.qaoaMixerUnitary (n := N) (-βp) := by
              rw [hc2, LinearMap.id_comp]
        _ = LinearMap.id := hm2
    have hlayer_conj : ∀ μ,
        majoranaQaoaLayerInv N γp βp ∘ₗ maj N μ ∘ₗ majoranaQaoaLayer N γp βp =
          ∑ ν : Fin (2 * N),
            ((heisenbergMixerMat N βp * heisenbergCostMat N γp) μ ν : ℂ) • maj N ν := by
      intro μ
      have ha :
          majoranaQaoaLayerInv N γp βp ∘ₗ maj N μ ∘ₗ majoranaQaoaLayer N γp βp =
            majoranaCostUnitaryInv N γp ∘ₗ
              (QuantumInformation.qaoaMixerUnitary (n := N) (-βp) ∘ₗ maj N μ ∘ₗ
                QuantumInformation.qaoaMixerUnitary (n := N) βp) ∘ₗ
              majoranaCostUnitary N γp := by
        simp only [majoranaQaoaLayerInv, majoranaQaoaLayer, LinearMap.comp_assoc]
      rw [ha, qaoaMixerUnitary_conj_maj]
      simp only [linearMap_sum_comp, linearMap_comp_sum, LinearMap.smul_comp, LinearMap.comp_smul,
        hcconj, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    refine ⟨?_, ?_, ?_, fun μ ↦ ?_⟩
    · calc
        majoranaQaoaUnitaryInv N γ β ∘ₗ majoranaQaoaUnitary N γ β
          = majoranaQaoaUnitaryInv N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) ∘ₗ
              (majoranaQaoaLayerInv N γp βp ∘ₗ majoranaQaoaLayer N γp βp) ∘ₗ
              majoranaQaoaUnitary N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) := by
                simp only [majoranaQaoaUnitaryInv, majoranaQaoaUnitary, LinearMap.comp_assoc,
                  γp, βp]
        _ = majoranaQaoaUnitaryInv N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) ∘ₗ
              majoranaQaoaUnitary N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) := by
                rw [hlayer1, LinearMap.id_comp]
        _ = LinearMap.id := hinv1
    · calc
        majoranaQaoaUnitary N γ β ∘ₗ majoranaQaoaUnitaryInv N γ β
          = majoranaQaoaLayer N γp βp ∘ₗ
              (majoranaQaoaUnitary N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) ∘ₗ
                majoranaQaoaUnitaryInv N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)) ∘ₗ
              majoranaQaoaLayerInv N γp βp := by
                simp only [majoranaQaoaUnitaryInv, majoranaQaoaUnitary, LinearMap.comp_assoc,
                  γp, βp]
        _ = majoranaQaoaLayer N γp βp ∘ₗ majoranaQaoaLayerInv N γp βp := by
              rw [hinv2, LinearMap.id_comp]
        _ = LinearMap.id := hlayer2
    · intro ψ φ
      rw [majoranaQaoaUnitary, LinearMap.comp_apply, LinearMap.comp_apply, majoranaQaoaLayer,
        LinearMap.comp_apply, LinearMap.comp_apply, QuantumInformation.inner_qaoaMixerUnitary,
        hcinner, hinner]
    · rw [majoranaQaoaUnitaryInv, majoranaQaoaUnitary, heisenbergMat]
      have ha :
          (majoranaQaoaUnitaryInv N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) ∘ₗ
              majoranaQaoaLayerInv N γp βp) ∘ₗ maj N μ ∘ₗ
            (majoranaQaoaLayer N γp βp ∘ₗ
              majoranaQaoaUnitary N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)) =
          majoranaQaoaUnitaryInv N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) ∘ₗ
            (majoranaQaoaLayerInv N γp βp ∘ₗ maj N μ ∘ₗ majoranaQaoaLayer N γp βp) ∘ₗ
            majoranaQaoaUnitary N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) := by
        simp only [LinearMap.comp_assoc]
      rw [ha, hlayer_conj]
      simp only [linearMap_sum_comp, linearMap_comp_sum, LinearMap.smul_comp, LinearMap.comp_smul,
        hconj, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, γp, βp]

/-- Exact Heisenberg evolution of `maj N μ` under the depth-$p$ even-$X$-parity Majorana QAOA
circuit. -/
theorem majoranaQaoaUnitary_conj_maj (N : ℕ) {p : ℕ} (γ β : Fin p → ℝ) (μ : Fin (2 * N)) :
    majoranaQaoaUnitaryInv N γ β ∘ₗ maj N μ ∘ₗ majoranaQaoaUnitary N γ β =
      ∑ ν : Fin (2 * N), (heisenbergMat N γ β μ ν : ℂ) • maj N ν :=
  (majoranaQaoaUnitary_spec N γ β).2.2.2 μ

private lemma diagPhaseUnitary_bitSpin_mul {N : ℕ} (j k : Fin N) (γ : ℝ) :
    QuantumInformation.diagPhaseUnitary γ
        (fun x ↦ QuantumInformation.bitSpin (x j) * QuantumInformation.bitSpin (x k)) =
      (Real.cos γ : ℂ) • LinearMap.id -
        (Complex.I * (Real.sin γ : ℂ)) •
          (QuantumInformation.pauliZOp j ∘ₗ QuantumInformation.pauliZOp k) := by
  ext ψ x
  simp only [QuantumInformation.diagPhaseUnitary_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.comp_apply, QuantumInformation.pauliZOp_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  have heq : -Complex.I * ↑γ *
      ↑(QuantumInformation.bitSpin (x j) * QuantumInformation.bitSpin (x k)) =
      ((-(γ * (QuantumInformation.bitSpin (x j) * QuantumInformation.bitSpin (x k))) : ℝ) : ℂ) *
        Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_mul_I]
  cases hx1 : x j <;> cases hx2 : x k <;>
    simp [QuantumInformation.bitSpin_true, QuantumInformation.bitSpin_false,
      Complex.ofReal_cos, Complex.ofReal_sin] <;> ring

private lemma globalParityX_comm_majPairRotOp_bulk {N : ℕ} (j : Fin (N - 1))
    (hj : j.val + 1 < N) (γ : ℝ) :
    globalParityX N ∘ₗ majPairRotOp N ⟨2 * j.val + 1, by omega⟩ ⟨2 * (j.val + 1), by omega⟩ γ =
      majPairRotOp N ⟨2 * j.val + 1, by omega⟩ ⟨2 * (j.val + 1), by omega⟩ γ ∘ₗ
        globalParityX N := by
  ext ψ x
  simp only [majPairRotOp, LinearMap.comp_add, LinearMap.add_comp, LinearMap.smul_comp,
    LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id, LinearMap.add_apply,
    LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hZ : (maj N ⟨2 * j.val + 1, by omega⟩ ∘ₗ maj N ⟨2 * (j.val + 1), by omega⟩) =
      (-Complex.I) • (QuantumInformation.pauliZOp ⟨j.val, by omega⟩ ∘ₗ
        QuantumInformation.pauliZOp ⟨j.val + 1, hj⟩) := by
    rw [pauliZOp_comp_pauliZOp_succ ⟨j.val, by omega⟩ hj, smul_smul]
    simp
  rw [hZ]
  simp [QuantumInformation.bitSpin_not]

private lemma list_sum_fun_apply {α β : Type*} [AddCommMonoid β] (l : List (α → β)) (x : α) :
    l.sum x = (l.map fun f ↦ f x).sum := by
  induction l with
  | nil => rfl
  | cons f t ih => simp [ih]

private lemma diagPhaseUnitary_ringCost_eq_majoranaCostUnitary {N : ℕ} (hN : 2 ≤ N) (γ : ℝ)
    {ψ : QuantumInformation.QubitSpace N} (hψ : globalParityX N ψ = ψ) :
    QuantumInformation.diagPhaseUnitary γ (ringCost N) ψ = majoranaCostUnitary N γ ψ := by
  have hmc : majoranaCostUnitary N γ = listMajRot N (costPairs hN) γ := by
    simp [majoranaCostUnitary, hN]
  rw [hmc, costPairs, listMajRot, List.map_cons, List.foldr_cons]
  set bulkList := (List.finRange (N - 1)).map fun j ↦
    majPairRotOp N ⟨2 * j.val + 1, by omega⟩ ⟨2 * (j.val + 1), by omega⟩ γ with hbulk_def
  have hbulk_comm : globalParityX N ∘ₗ bulkList.foldr LinearMap.comp LinearMap.id =
      bulkList.foldr LinearMap.comp LinearMap.id ∘ₗ globalParityX N := by
    rw [hbulk_def]
    induction (List.finRange (N - 1)) with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [← LinearMap.comp_assoc, globalParityX_comm_majPairRotOp_bulk j (by omega),
        LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
  have hbulk_cost :
      QuantumInformation.diagPhaseUnitary γ
          (fun x ↦ ∑ j : Fin (N - 1),
            QuantumInformation.bitSpin (x ⟨j.val, by omega⟩) *
              QuantumInformation.bitSpin (x ⟨j.val + 1, by omega⟩)) =
        bulkList.foldr LinearMap.comp LinearMap.id := by
    have hlist_sum :
        (fun x ↦ ∑ j : Fin (N - 1),
          QuantumInformation.bitSpin (x ⟨j.val, by omega⟩) *
            QuantumInformation.bitSpin (x ⟨j.val + 1, by omega⟩)) =
        ((List.finRange (N - 1)).map fun j (x : Fin N → Bool) ↦
          QuantumInformation.bitSpin (x ⟨j.val, by omega⟩) *
            QuantumInformation.bitSpin (x ⟨j.val + 1, by omega⟩)).sum := by
      ext x
      rw [list_sum_fun_apply, List.map_map, Fin.sum_univ_def]
      rfl
    rw [hlist_sum, QuantumInformation.diagPhaseUnitary_list_sum, hbulk_def, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    have hI : -(Complex.I * (Real.sin γ : ℂ) * Complex.I) = (Real.sin γ : ℂ) := by
      linear_combination -(Real.sin γ : ℂ) * Complex.I_sq
    have hjlt : j.val + 1 < N := by have := j.isLt; omega
    have hZ := pauliZOp_comp_pauliZOp_succ (N := N) ⟨j.val, by omega⟩ hjlt
    rw [Function.comp_apply, diagPhaseUnitary_bitSpin_mul, hZ, smul_smul,
      majPairRotOp, sub_eq_add_neg, ← neg_smul, hI]
  have hring_split :
      ringCost N =
        (fun x ↦ QuantumInformation.bitSpin (x ⟨N - 1, by omega⟩) *
            QuantumInformation.bitSpin (x ⟨0, by omega⟩)) +
        (fun x ↦ ∑ j : Fin (N - 1),
          QuantumInformation.bitSpin (x ⟨j.val, by omega⟩) *
            QuantumInformation.bitSpin (x ⟨j.val + 1, by omega⟩)) := by
    ext x
    rw [ringCost_def, Pi.add_apply]
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hcast : ∀ j : Fin m, nextSite (m + 1) j.castSucc = ⟨j.val + 1, by omega⟩ := by
      intro j; ext; rw [nextSite_val, Fin.val_castSucc]
      exact Nat.mod_eq_of_lt (by omega : j.val + 1 < m + 1)
    have hlast : nextSite (m + 1) (Fin.last m) = ⟨0, by omega⟩ := by
      ext; rw [nextSite_val, Fin.val_last, Nat.mod_self]
    rw [Fin.sum_univ_castSucc (n := m) (fun j : Fin (m + 1) ↦
      QuantumInformation.bitSpin (x j) * QuantumInformation.bitSpin (x (nextSite (m + 1) j)))]
    simp only [hlast, Nat.add_sub_cancel]
    simp_rw [hcast]
    rw [add_comm]; rfl
  rw [hring_split, QuantumInformation.diagPhaseUnitary_add_right, hbulk_cost, LinearMap.comp_apply]
  set φ := (bulkList.foldr LinearMap.comp LinearMap.id) ψ
  have hφ : globalParityX N φ = φ := by
    rw [← LinearMap.comp_apply, hbulk_comm, LinearMap.comp_apply, hψ]
  have hZlast :
      (QuantumInformation.pauliZOp ⟨N - 1, by omega⟩ ∘ₗ
          QuantumInformation.pauliZOp ⟨0, by omega⟩) φ =
        (Complex.I • (maj N ⟨0, by omega⟩ ∘ₗ maj N ⟨2 * N - 1, by omega⟩)) φ := by
    have h1 := DFunLike.congr_fun (pauliZOp_last_comp_pauliZOp_zero_eq (by omega : 0 < N)) φ
    have h2 : globalParityX N
        ((QuantumInformation.pauliZOp ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∘ₗ
          QuantumInformation.pauliZOp ⟨0, by omega⟩) φ) =
        (QuantumInformation.pauliZOp ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∘ₗ
          QuantumInformation.pauliZOp ⟨0, by omega⟩) φ := by
      have hcommZ : globalParityX N ∘ₗ
          (QuantumInformation.pauliZOp ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∘ₗ
            QuantumInformation.pauliZOp ⟨0, by omega⟩) =
          (QuantumInformation.pauliZOp ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∘ₗ
            QuantumInformation.pauliZOp ⟨0, by omega⟩) ∘ₗ globalParityX N := by
        ext u y
        simp [QuantumInformation.bitSpin_not]
      rw [← LinearMap.comp_apply, hcommZ, LinearMap.comp_apply, hφ]
    have h3 : (QuantumInformation.pauliZOp ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∘ₗ
          QuantumInformation.pauliZOp ⟨0, by omega⟩) φ =
        (Complex.I • (maj N ⟨0, by omega⟩ ∘ₗ maj N ⟨2 * (N - 1) + 1, by omega⟩)) φ := by
      calc
        (QuantumInformation.pauliZOp ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∘ₗ
            QuantumInformation.pauliZOp ⟨0, by omega⟩) φ
          = globalParityX N ((QuantumInformation.pauliZOp
              ⟨N - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∘ₗ
              QuantumInformation.pauliZOp ⟨0, by omega⟩) φ) := h2.symm
        _ = globalParityX N (globalParityX N
              ((Complex.I • (maj N ⟨0, by omega⟩ ∘ₗ maj N ⟨2 * (N - 1) + 1, by omega⟩)) φ)) :=
                congrArg (globalParityX N) h1
        _ = (Complex.I • (maj N ⟨0, by omega⟩ ∘ₗ maj N ⟨2 * (N - 1) + 1, by omega⟩)) φ :=
              globalParityX_apply_globalParityX N _
    simpa [show 2 * (N - 1) + 1 = 2 * N - 1 by omega] using h3
  have hbulk_map :
      List.map (fun pq ↦ majPairRotOp N pq.1 pq.2 γ)
        (List.map (fun j ↦ (⟨2 * j.val + 1, by omega⟩, ⟨2 * (j.val + 1), by omega⟩))
          (List.finRange (N - 1))) = bulkList := by
    rw [hbulk_def, List.map_map]
    rfl
  rw [hbulk_map, LinearMap.comp_apply]
  change (QuantumInformation.diagPhaseUnitary γ
      (fun x ↦ QuantumInformation.bitSpin (x ⟨N - 1, by omega⟩) *
        QuantumInformation.bitSpin (x ⟨0, by omega⟩))) φ =
    majPairRotOp N ⟨0, by omega⟩ ⟨2 * N - 1, by omega⟩ γ φ
  rw [diagPhaseUnitary_bitSpin_mul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.smul_apply, hZlast, LinearMap.smul_apply, smul_smul]
  have hI : -(Complex.I * (Real.sin γ : ℂ) * Complex.I) = (Real.sin γ : ℂ) := by
    linear_combination -(Real.sin γ : ℂ) * Complex.I_sq
  rw [majPairRotOp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.smul_apply, sub_eq_add_neg, ← neg_smul, hI]

private lemma qaoaUnitary_ringCost_eq_majoranaQaoaUnitary {N : ℕ} (hN : 2 ≤ N) {p : ℕ}
    (γ β : Fin p → ℝ) {ψ : QuantumInformation.QubitSpace N} (hψ : globalParityX N ψ = ψ) :
    QuantumInformation.qaoaUnitary (ringCost N) γ β ψ = majoranaQaoaUnitary N γ β ψ := by
  induction p generalizing ψ with
  | zero => rfl
  | succ p ih =>
    rw [QuantumInformation.qaoaUnitary_succ, majoranaQaoaUnitary, LinearMap.comp_apply,
      LinearMap.comp_apply, ih _ _ hψ, QuantumInformation.qaoaLayer_apply, majoranaQaoaLayer,
      LinearMap.comp_apply]
    congr 1
    refine diagPhaseUnitary_ringCost_eq_majoranaCostUnitary hN _ ?_
    have hprev : majoranaQaoaUnitary N (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) ψ =
        QuantumInformation.qaoaUnitary (ringCost N) (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) ψ :=
      (ih _ _ hψ).symm
    rw [hprev, ← LinearMap.comp_apply, globalParityX_comm_qaoaUnitary, LinearMap.comp_apply, hψ]

private lemma inner_I_maj_mul_maj_qaoaState {N : ℕ} (hN : 2 ≤ N) {p : ℕ} (γ β : Fin p → ℝ)
    {μ ν : Fin (2 * N)} (hμν : μ ≠ ν) :
    ⟪QuantumInformation.qaoaState (ringCost N) γ β (plusState N),
        (Complex.I • (maj N μ ∘ₗ maj N ν))
          (QuantumInformation.qaoaState (ringCost N) γ β (plusState N))⟫_ℂ =
      ((heisenbergMat N γ β * initCovMat N * (heisenbergMat N γ β)ᵀ) μ ν : ℂ) := by
  rw [QuantumInformation.qaoaState_def,
    qaoaUnitary_ringCost_eq_majoranaQaoaUnitary hN γ β (globalParityX_plusState N)]
  rcases majoranaQaoaUnitary_spec N γ β with ⟨hinv1, hinv2, hinner, _⟩
  set U := majoranaQaoaUnitary N γ β
  set Uinv := majoranaQaoaUnitaryInv N γ β
  set M := heisenbergMat N γ β
  have hid :
      (Complex.I • (maj N μ ∘ₗ maj N ν)) (U (plusState N)) =
        U ((Complex.I • ((Uinv ∘ₗ maj N μ ∘ₗ U) ∘ₗ (Uinv ∘ₗ maj N ν ∘ₗ U))) (plusState N)) := by
    simp only [LinearMap.smul_apply, map_smul, LinearMap.comp_apply]
    congr 1
    have h2 : U (Uinv (maj N ν (U (plusState N)))) = maj N ν (U (plusState N)) :=
      DFunLike.congr_fun hinv2 _
    have h1 : U (Uinv (maj N μ (U (Uinv (maj N ν (U (plusState N))))))) =
        maj N μ (maj N ν (U (plusState N))) := by
      rw [h2]
      exact DFunLike.congr_fun hinv2 _
    exact h1.symm
  rw [hid, hinner, majoranaQaoaUnitary_conj_maj, majoranaQaoaUnitary_conj_maj]
  have hop_expand :
      Complex.I •
          ((∑ α : Fin (2 * N), (M μ α : ℂ) • maj N α) ∘ₗ
            (∑ β' : Fin (2 * N), (M ν β' : ℂ) • maj N β')) =
        ∑ α : Fin (2 * N), ∑ β' : Fin (2 * N),
          ((M μ α : ℂ) * (M ν β' : ℂ)) • (Complex.I • (maj N α ∘ₗ maj N β')) := by
    rw [linearMap_sum_comp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [LinearMap.smul_comp, linearMap_comp_sum, smul_comm, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β' _ ↦ ?_
    rw [LinearMap.comp_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  rw [hop_expand]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
  have hinner_eq :
      (∑ α : Fin (2 * N), ∑ β' : Fin (2 * N),
        (M μ α : ℂ) * (M ν β' : ℂ) *
          (Complex.I * ⟪plusState N, (maj N α ∘ₗ maj N β') (plusState N)⟫_ℂ)) =
      ∑ α : Fin (2 * N), ∑ β' : Fin (2 * N),
        ((M μ α : ℂ) * (M ν β' : ℂ)) *
          (if α = β' then Complex.I else (initCovMat N α β' : ℂ)) := by
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
    congr 1
    simpa only [LinearMap.smul_apply, inner_smul_right] using
      plusState_inner_I_maj_mul_maj_eq N α β'
  rw [hinner_eq]
  have hsplit :
      (∑ α : Fin (2 * N), ∑ β' : Fin (2 * N),
        ((M μ α : ℂ) * (M ν β' : ℂ)) *
          (if α = β' then Complex.I else (initCovMat N α β' : ℂ))) =
      (∑ α : Fin (2 * N), (M μ α : ℂ) * (M ν α : ℂ) * Complex.I) +
      (∑ α : Fin (2 * N), ∑ β' : Fin (2 * N),
        (M μ α : ℂ) * (M ν β' : ℂ) * (initCovMat N α β' : ℂ)) := by
    have hterm : ∀ α β' : Fin (2 * N),
        ((M μ α : ℂ) * (M ν β' : ℂ)) *
          (if α = β' then Complex.I else (initCovMat N α β' : ℂ)) =
        (if α = β' then (M μ α : ℂ) * (M ν α : ℂ) * Complex.I else 0) +
        ((M μ α : ℂ) * (M ν β' : ℂ) * (initCovMat N α β' : ℂ)) := by
      intro α β'
      by_cases h : α = β'
      · subst h
        simp [initCovMat_diag]
      · simp [h]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsplit]
  have horth : (∑ α : Fin (2 * N), (M μ α : ℂ) * (M ν α : ℂ) * Complex.I) = 0 := by
    have hMMT : M * Mᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (A := M)).mp (heisenbergMat_mem_orthogonalGroup N γ β)
    have h0 : (∑ α : Fin (2 * N), M μ α * M ν α) = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, hμν] using congrArg (fun X ↦ X μ ν) hMMT
    have h0c : ((∑ α : Fin (2 * N), M μ α * M ν α : ℝ) : ℂ) = 0 := by
      rw [h0, Complex.ofReal_zero]
    rw [← Finset.sum_mul]
    calc
      (∑ α : Fin (2 * N), (M μ α : ℂ) * (M ν α : ℂ)) * Complex.I
        = ((∑ α : Fin (2 * N), M μ α * M ν α : ℝ) : ℂ) * Complex.I := by
          simp [Complex.ofReal_sum, Complex.ofReal_mul]
      _ = 0 := by rw [h0c, zero_mul]
  rw [horth, zero_add]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_
  ring

/-- **Exact Heisenberg Majorana Trace Formula**: for $N \ge 2$ and any depth-$p$ QAOA schedule
$(\gamma, \beta)$, the expected Ring of Disagrees energy equals
$\frac{1}{2}\,\mathrm{tr}\bigl(C\,M(\gamma, \beta)\,\Omega_0\,M(\gamma, \beta)^T\bigr)$. -/
theorem qaoaEnergy_eq_trace_heisenbergMat {N : ℕ} (hN : 2 ≤ N) {p : ℕ} (γ β : Fin p → ℝ) :
    QuantumInformation.qaoaEnergy (ringCost N) γ β (plusState N) =
      (1 / 2 : ℝ) *
        Matrix.trace
          (costSkewMat N * heisenbergMat N γ β * initCovMat N * (heisenbergMat N γ β)ᵀ) := by
  set ψp := QuantumInformation.qaoaState (ringCost N) γ β (plusState N)
  set M := heisenbergMat N γ β
  set A := M * initCovMat N * Mᵀ
  have hA : Aᵀ = -A := by
    simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, initCovMat_transpose,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have htrace :
      (1 / 2 : ℝ) * Matrix.trace (costSkewMat N * M * initCovMat N * Mᵀ) =
        A ⟨0, by omega⟩ ⟨2 * N - 1, by omega⟩ +
          ∑ j : Fin (N - 1), A ⟨2 * j.val + 1, by omega⟩ ⟨2 * (j.val + 1), by omega⟩ := by
    have hassoc : costSkewMat N * M * initCovMat N * Mᵀ = costSkewMat N * A := by
      simp only [A, Matrix.mul_assoc]
    rw [hassoc, costSkewMat_eq_sum hN, Matrix.add_mul, Matrix.sum_mul, Matrix.trace_add,
      Matrix.trace_sum]
    have h0 : Matrix.trace (skewElemMat (2 * N) ⟨0, by omega⟩ ⟨2 * N - 1, by omega⟩ * A) =
        2 * A ⟨0, by omega⟩ ⟨2 * N - 1, by omega⟩ :=
      trace_skewElemMat_mul (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) hA
    have hj : ∀ j : Fin (N - 1),
        Matrix.trace
          (skewElemMat (2 * N) ⟨2 * j.val + 1, by omega⟩ ⟨2 * (j.val + 1), by omega⟩ * A) =
        2 * A ⟨2 * j.val + 1, by omega⟩ ⟨2 * (j.val + 1), by omega⟩ :=
      fun j ↦ trace_skewElemMat_mul
        (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) hA
    simp_rw [h0, hj, ← Finset.mul_sum]
    ring
  rw [htrace, QuantumInformation.qaoaEnergy_def, QuantumInformation.expectationValue_apply,
    ← ringHamiltonian_def, ringHamiltonian_eq_sum]
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hcast : ∀ j : Fin m, nextSite (m + 1) j.castSucc = ⟨j.val + 1, by omega⟩ := by
    intro j; ext; rw [nextSite_val, Fin.val_castSucc]
    exact Nat.mod_eq_of_lt (by omega : j.val + 1 < m + 1)
  have hlast : nextSite (m + 1) (Fin.last m) = ⟨0, by omega⟩ := by
    ext; rw [nextSite_val, Fin.val_last, Nat.mod_self]
  simp only [LinearMap.sum_apply, inner_sum, Complex.re_sum]
  rw [Fin.sum_univ_castSucc (n := m) (fun j : Fin (m + 1) ↦
    (⟪ψp, (QuantumInformation.pauliZOp j ∘ₗ
      QuantumInformation.pauliZOp (nextSite (m + 1) j)) ψp⟫_ℂ).re)]
  simp only [hcast, hlast]
  have hbulk_eq : ∀ j : Fin m,
      (⟪ψp, (QuantumInformation.pauliZOp j.castSucc ∘ₗ
        QuantumInformation.pauliZOp ⟨j.val + 1, by omega⟩) ψp⟫_ℂ).re =
      A ⟨2 * j.val + 1, by omega⟩ ⟨2 * (j.val + 1), by omega⟩ := by
    intro j
    have hjlt : j.val + 1 < m + 1 := by omega
    have hjeq : (j.castSucc : Fin (m + 1)) = ⟨j.val, by omega⟩ := rfl
    have hZ := pauliZOp_comp_pauliZOp_succ (N := m + 1) ⟨j.val, by omega⟩ hjlt
    rw [hjeq, hZ]
    have hne : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (m + 1))) ≠
        ⟨2 * (j.val + 1), by omega⟩ := fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [inner_I_maj_mul_maj_qaoaState hN γ β hne, Complex.ofReal_re]
  have hlast_eq :
      (⟪ψp, (QuantumInformation.pauliZOp (Fin.last m) ∘ₗ
        QuantumInformation.pauliZOp ⟨0, by omega⟩) ψp⟫_ℂ).re =
      A ⟨0, by omega⟩ ⟨2 * (m + 1) - 1, by omega⟩ := by
    have hpeq : (Fin.last m : Fin (m + 1)) =
        ⟨m + 1 - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := Fin.ext (by simp)
    rw [hpeq, pauliZOp_last_comp_pauliZOp_zero_eq (by omega : 0 < m + 1), LinearMap.comp_apply,
      ← isSymmetric_globalParityX (m + 1), globalParityX_qaoaState]
    have hne : (⟨0, by omega⟩ : Fin (2 * (m + 1))) ≠
        ⟨2 * (m + 1 - 1) + 1, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [inner_I_maj_mul_maj_qaoaState hN γ β hne, Complex.ofReal_re]
    exact congrArg (A ⟨0, by omega⟩) (Fin.ext (by dsimp; omega))
  simp_rw [hbulk_eq, hlast_eq]
  rw [add_comm]; rfl

end HeisenbergFlowAndTrace

end Papers.arxiv_2606_29687
