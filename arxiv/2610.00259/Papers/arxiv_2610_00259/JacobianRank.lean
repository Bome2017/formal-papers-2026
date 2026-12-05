module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Xie, "Derivative and multiplicity loci
   of elementary symmetric polynomials in positive characteristic", arXiv:2610.00259,
   https://arxiv.org/abs/2610.00259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00259.PartitionDim
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import Mathlib.Algebra.CharP.Algebra
import Papers.arxiv_2610_00259.FirstOrder

/-!
# Hessian and Jacobian Rank on Extremal Partition Spaces (Section 4.2)

This module formalizes the Hessian and Jacobian rank computations of Section 4.2 of Ying Xie,
*Derivative and multiplicity loci of elementary symmetric polynomials in positive characteristic*
(`arXiv:2610.00259`, `main.tex:498-536`):

- Part A: Primality and block-collapse quotient of $P_\pi$, and $I(D_\pi) = P_\pi$ over infinite
  fields.
- Part B: Exact Hessian block formula $c_j (J_{m_j} - I_{m_j})$ and rank $n - (d - 1)$ on $q = 1$
  extremal partition spaces for $C_1(e_d)$ and $Z_2(e_d)$ (`main.tex:500-514`).
- Part C: Complement-incidence Jacobian entries and rank $n - (d - q)$ on single-large-block
  extremal spaces for $C_q(e_d)$ ($q \ge 2$) and $Z_{q+1}(e_d)$ (`main.tex:516-535`).
-/

public section

namespace Papers.arxiv_2610_00259

open MvPolynomial
open scoped Matrix

/-! ## Shared Generating-Function and Linear-Algebra Helpers -/

private lemma natDegree_prod_one_add_C_mul_X_le {ι R : Type*} [CommRing R] (S : Finset ι)
    (f : ι → R) : (∏ b ∈ S, (1 + Polynomial.C (f b) * Polynomial.X)).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : (1 + Polynomial.C (f a) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma coeff_one_add_C_mul_X_pow_vanish {R : Type*} [CommRing R] {p : ℕ}
    [CharP R p] [Fact p.Prime] {M h : ℕ} (hdvd : smallestPPowGe p h ∣ M) (a : R) :
    ((1 + Polynomial.C a * Polynomial.X) ^ M).coeff 0 = 1 ∧
      ∀ k, 1 ≤ k → k < h → ((1 + Polynomial.C a * Polynomial.X) ^ M).coeff k = 0 := by
  have hp : p.Prime := Fact.out
  refine ⟨by rw [Polynomial.coeff_zero_eq_eval_zero]; simp, fun k hk1 hkh => ?_⟩
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, pow_mul, smallestPPowGe_def, add_pow_char_pow, one_pow, mul_pow, ← map_pow,
    add_comm, add_pow, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hterm : (Polynomial.C (a ^ p ^ Nat.clog p h) * Polynomial.X ^ p ^ Nat.clog p h) ^ j *
      (1 : Polynomial R) ^ (q - j) * ((q.choose j : ℕ) : Polynomial R) =
      Polynomial.C ((a ^ p ^ Nat.clog p h) ^ j * (q.choose j : R)) *
        Polynomial.X ^ (j * p ^ Nat.clog p h) := by
    rw [one_pow, mul_one, mul_pow, ← map_pow, ← pow_mul, mul_comm (p ^ Nat.clog p h) j,
      ← Polynomial.C_eq_natCast, map_mul]; ring
  rw [hterm, Polynomial.coeff_C_mul_X_pow]
  have hne : k ≠ j * p ^ Nat.clog p h := by
    cases j with
    | zero => simp; omega
    | succ j =>
      have h1 : h ≤ p ^ Nat.clog p h := by
        rw [← smallestPPowGe_def]; exact le_smallestPPowGe hp.one_lt h
      have h2 : p ^ Nat.clog p h ≤ (j + 1) * p ^ Nat.clog p h :=
        Nat.le_mul_of_pos_left (p ^ Nat.clog p h) (Nat.succ_pos j)
      omega
  simp [hne]

private lemma coeff_prod_vanish {ι R : Type*} [CommRing R] (S : Finset ι) (F : ι → Polynomial R)
    {h : ℕ} (hF : ∀ i ∈ S, (F i).coeff 0 = 1 ∧ ∀ k, 1 ≤ k → k < h → (F i).coeff k = 0) :
    (∏ i ∈ S, F i).coeff 0 = 1 ∧ ∀ k, 1 ≤ k → k < h → (∏ i ∈ S, F i).coeff k = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k hk1 _ => by
      rw [Finset.prod_empty, Polynomial.coeff_one]; simp [show k ≠ 0 by omega]⟩
  | @insert a s ha ih =>
    obtain ⟨hs0, hsk⟩ := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    obtain ⟨ha0, hak⟩ := hF a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha]
    refine ⟨by rw [Polynomial.mul_coeff_zero, ha0, hs0, mul_one], fun k hk1 hkh => ?_⟩
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    by_cases ha' : ab.1 = 0
    · rw [hsk ab.2 (by omega) (by omega), mul_zero]
    · rw [hak ab.1 (by omega) (by omega), zero_mul]

private lemma coeff_mul_eq_left_of_vanish {R : Type*} [CommRing R] {F G : Polynomial R} {h m : ℕ}
    (hF0 : F.coeff 0 = 1) (hFk : ∀ k, 1 ≤ k → k < h → F.coeff k = 0) (hm : m < h) :
    (G * F).coeff m = G.coeff m := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, 0)]
  · rw [hF0, mul_one]
  · intro ab hab hne
    have hsum := Finset.mem_antidiagonal.mp hab
    have hb1 : 1 ≤ ab.2 := by by_contra h0; exact hne (Prod.ext (by omega) (by omega))
    rw [hFk ab.2 hb1 (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero m)) h

private lemma coeff_one_add_C_mul_X_pow_sub_one_mul {R : Type*} [CommRing R] {b : R}
    {M h : ℕ} (hM : 1 ≤ M)
    (hF0 : ((1 + Polynomial.C b * Polynomial.X) ^ M).coeff 0 = 1)
    (hFk : ∀ k, 1 ≤ k → k < h → ((1 + Polynomial.C b * Polynomial.X) ^ M).coeff k = 0)
    (Q : Polynomial R) {m : ℕ} (hm : m < h) :
    ((1 + Polynomial.C b * Polynomial.X) ^ (M - 1) * Q).coeff m =
      ∑ j ∈ Finset.range (m + 1), (-b) ^ j * Q.coeff (m - j) := by
  let A : Polynomial R := (1 + Polynomial.C b * Polynomial.X) ^ (M - 1) * Q
  have hmul : (1 + Polynomial.C b * Polynomial.X) * A =
      Q * (1 + Polynomial.C b * Polynomial.X) ^ M := by
    dsimp only [A]; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hM, mul_comm]
  change A.coeff m = _
  induction m with
  | zero =>
    have h0 := congrArg (fun P => P.coeff 0) hmul
    rw [coeff_mul_eq_left_of_vanish hF0 hFk hm, Polynomial.mul_coeff_zero, Polynomial.coeff_add,
      AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
      add_zero, one_mul] at h0
    simpa using h0
  | succ k ih =>
    have hk := congrArg (fun P => P.coeff (k + 1)) hmul
    rw [coeff_mul_eq_left_of_vanish hF0 hFk hm, add_mul, one_mul, mul_assoc,
      Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] at hk
    have hstep : A.coeff (k + 1) = Q.coeff (k + 1) - b * A.coeff k := by linear_combination hk
    rw [hstep, ih (by omega), Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ]
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring

private lemma sum_neg_pow_mul_coeff_prod_eq {ι R : Type*} [CommRing R] (S : Finset ι)
    (f : ι → R) (b : R) :
    ∑ j ∈ Finset.range (S.card + 1),
        (-b) ^ j * (∏ a ∈ S, (1 + Polynomial.C (f a) * Polynomial.X)).coeff (S.card - j) =
      ∏ a ∈ S, (f a - b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let Q : Polynomial R := ∏ x ∈ s, (1 + Polynomial.C (f x) * Polynomial.X)
    have hQgt : Q.coeff (s.card + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_prod_one_add_C_mul_X_le s f) (Nat.lt_succ_self s.card))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hcoeff : ∀ j ∈ Finset.range (s.card + 2),
        (-b) ^ j * ((1 + Polynomial.C (f a) * Polynomial.X) * Q).coeff (s.card + 1 - j) =
          (-b) ^ j * Q.coeff (s.card + 1 - j) +
          (-b) ^ j * (if j ≤ s.card then f a * Q.coeff (s.card - j) else 0) := fun j hj => by
      have hjle : j ≤ s.card + 1 := by have := Finset.mem_range.mp hj; omega
      rw [← mul_add, add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      congr 1
      by_cases hjs : j ≤ s.card
      · simp only [hjs, ↓reduceIte, show s.card + 1 - j = (s.card - j) + 1 by omega,
          Polynomial.coeff_X_mul]
      · have hjeq : j = s.card + 1 := by omega
        subst hjeq; simp [Nat.not_le.mpr (Nat.lt_succ_self s.card)]
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range (s.card + 2), (-b) ^ j * Q.coeff (s.card + 1 - j) =
        (-b) * ∑ j ∈ Finset.range (s.card + 1), (-b) ^ j * Q.coeff (s.card - j) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, Nat.sub_zero, hQgt, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.succ_sub_succ, pow_succ']; ring
    have h2 : ∑ j ∈ Finset.range (s.card + 2),
        (-b) ^ j * (if j ≤ s.card then f a * Q.coeff (s.card - j) else 0) =
        f a * ∑ j ∈ Finset.range (s.card + 1), (-b) ^ j * Q.coeff (s.card - j) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      simp only [Nat.not_le.mpr (Nat.lt_succ_self s.card), ↓reduceIte, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte]; ring
    rw [h1, h2, ih]; ring

private lemma prod_compl_partition {R : Type*} [CommRing R] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (y : π.parts → R) (U : Finset (Fin n)) :
    ∏ k ∈ Uᶜ, (1 + Polynomial.C (y (partBlk π k)) * Polynomial.X) =
      ∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1 \ U).card := by
  have hcomp : Uᶜ = (Finset.univ : Finset π.parts).biUnion (fun B => B.1 \ U) := by
    ext k; simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    exact ⟨fun hk => ⟨partBlk π k, mem_partBlk π k, hk⟩, fun ⟨_, _, hk⟩ => hk⟩
  have hdisj : ((Finset.univ : Finset π.parts) : Set π.parts).PairwiseDisjoint
      (fun B => B.1 \ U) := fun A _ B _ hAB =>
    (π.supIndep.pairwiseDisjoint A.2 B.2 fun h => hAB (Subtype.ext h)).mono
      Finset.sdiff_subset Finset.sdiff_subset
  rw [hcomp, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun B _ => ?_
  rw [Finset.prod_congr rfl (fun k hk => by rw [partBlk_eq π (Finset.mem_sdiff.mp hk).1]),
    Finset.prod_const]

private lemma prod_partition_factor {R : Type*} [CommRing R] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (y : π.parts → R)
    (T : Finset π.parts) (g : π.parts → ℕ)
    (hg : ∀ B : π.parts, g B = if B ∈ T then B.1.card else B.1.card - 1) :
    ∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ g B =
      (∏ B ∈ T, (1 + Polynomial.C (y B) * Polynomial.X)) *
      (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)) := by
  have hterm : ∀ B : π.parts,
      (1 + Polynomial.C (y B) * Polynomial.X) ^ g B =
        (if B ∈ T then 1 + Polynomial.C (y B) * Polynomial.X else 1) *
        (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1) := fun B => by
    rw [hg B]; split_ifs
    · have hpos : 1 ≤ B.1.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2)
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    · rw [one_mul]
  rw [Finset.prod_congr rfl (fun B _ => hterm B), Finset.prod_mul_distrib,
    Finset.prod_ite_mem, Finset.univ_inter]

private lemma mem_partitionSubmodule_iff {K : Type*} [Semiring K] {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} {v : Fin n → K} :
    v ∈ partitionSubmodule K π ↔ v ∈ partitionSpace K π := by
  rw [← SetLike.mem_coe, coe_partitionSubmodule]

/-- Linear equivalence between the partition subspace $D_\pi$ and $K^{\pi}$. -/
noncomputable def partitionSubmoduleEquiv (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    partitionSubmodule K π ≃ₗ[K] (π.parts → K) where
  toFun v B := v.1 (partRep π B)
  invFun w := ⟨fun i => w (partBlk π i), mem_partitionSubmodule_iff.mpr (blockPoint_mem π w)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := Subtype.ext <| funext fun i =>
    mem_partitionSpace_iff.mp (mem_partitionSubmodule_iff.mp v.2) _ (partBlk π i).2 _
      (partRep_mem π _) _ (mem_partBlk π i)
  right_inv w := funext fun B => by simp [partBlk_eq π (partRep_mem π B)]

/-- The $K$-vector space dimension of the partition subspace $D_\pi$ equals $|\pi|$. -/
theorem finrank_partitionSubmodule (K : Type*) [Field K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Module.finrank K (partitionSubmodule K π) = π.parts.card := by
  rw [(partitionSubmoduleEquiv K π).finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma partitionSubmodule_le_ker_jacobiMatrixAt {K : Type*} [Field K] {n : ℕ} {ι : Type*}
    {π : Finpartition (Finset.univ : Finset (Fin n))} {f : ι → MvPolynomial (Fin n) K}
    (hf : ∀ a, f a ∈ partitionIdeal K π) {x : Fin n → K} (hx : x ∈ partitionSpace K π) :
    partitionSubmodule K π ≤ LinearMap.ker (TauCeti.jacobiMatrixAt f x).mulVecLin := by
  have hvan : ∀ g ∈ partitionIdeal K π, MvPolynomial.eval x g = 0 := fun g hg => by
    rw [partitionIdeal_def] at hg
    induction hg using Submodule.span_induction with
    | mem p hp =>
      rcases hp with ⟨B, hB, i, hi, j, hj, rfl⟩
      simp [mem_partitionSpace_iff.mp hx B hB i hi j hj]
    | zero => simp
    | add _ _ _ _ ihp ihq => simp [ihp, ihq]
    | smul _ _ _ ihp => simp [smul_eq_mul, ihp]
  intro v hv; rw [LinearMap.mem_ker]; ext a
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply,
    Pi.zero_apply]
  have hg := hf a; rw [partitionIdeal_def] at hg
  generalize f a = g at hg ⊢
  induction hg using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨B, hB, i, hi, j, hj, rfl⟩
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    have hX : ∀ k : Fin n,
        ∑ l : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv l (MvPolynomial.X k)) * v l = v k :=
      fun k => by
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk; simp [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hlk.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
    rw [hX i, hX j,
      mem_partitionSpace_iff.mp (mem_partitionSubmodule_iff.mp hv) B hB i hi j hj, sub_self]
  | zero => simp
  | add _ _ _ _ ihp ihq => simp [add_mul, Finset.sum_add_distrib, ihp, ihq]
  | smul c p hp ihp =>
    have hp0 : MvPolynomial.eval x p = 0 := hvan p (partitionIdeal_def K π ▸ hp)
    have hstep : ∀ l, MvPolynomial.eval x (MvPolynomial.pderiv l (c • p)) * v l =
        MvPolynomial.eval x c * (MvPolynomial.eval x (MvPolynomial.pderiv l p) * v l) :=
      fun l => by simp [smul_eq_mul, Derivation.leibniz, hp0]; ring
    simp_rw [hstep, ← Finset.mul_sum, ihp, mul_zero]

/-! ## Part A: Partition Ideal Primality, Block-Collapse Quotient, and Vanishing Ideal -/

/-- Block-collapse algebra homomorphism $K[x_1, \ldots, x_n] \to K[y_B : B \in \pi]$ sending each
variable $x_i$ to its block variable $y_{\mathrm{blk}_\pi(i)}$. -/
noncomputable def partitionCollapse (K : Type*) [CommRing K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial π.parts K :=
  MvPolynomial.aeval fun i => MvPolynomial.X (partBlk π i)

theorem partitionCollapse_X (K : Type*) [CommRing K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    partitionCollapse K π (MvPolynomial.X i) = MvPolynomial.X (partBlk π i) := by
  simp [partitionCollapse]

theorem partitionCollapse_surjective (K : Type*) [CommRing K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Function.Surjective (partitionCollapse K π) := fun g => ⟨MvPolynomial.rename (partRep π) g, by
  induction g using MvPolynomial.induction_on with
  | C a => simp [partitionCollapse]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p B hp =>
    simp [map_mul, hp, MvPolynomial.rename_X, partitionCollapse_X, partBlk_eq π (partRep_mem π B)]⟩

/-- The kernel of the block-collapse homomorphism is the partition ideal $P_\pi$. -/
theorem ker_partitionCollapse (K : Type*) [CommRing K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    RingHom.ker (partitionCollapse K π).toRingHom = partitionIdeal K π := by
  have hsub : ∀ f, f - MvPolynomial.rename (partRep π) (partitionCollapse K π f) ∈
      partitionIdeal K π := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp [partitionCollapse]
    | add p q hp hq =>
      have : p + q - MvPolynomial.rename (partRep π) (partitionCollapse K π (p + q)) =
          (p - MvPolynomial.rename (partRep π) (partitionCollapse K π p)) +
          (q - MvPolynomial.rename (partRep π) (partitionCollapse K π q)) := by
        simp only [map_add]; ring
      rw [this]; exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      have : p * MvPolynomial.X i -
            MvPolynomial.rename (partRep π) (partitionCollapse K π (p * MvPolynomial.X i)) =
          (p - MvPolynomial.rename (partRep π) (partitionCollapse K π p)) * MvPolynomial.X i +
          MvPolynomial.rename (partRep π) (partitionCollapse K π p) *
            (MvPolynomial.X i - MvPolynomial.X (partRep π (partBlk π i))) := by
        simp only [map_mul, partitionCollapse_X, MvPolynomial.rename_X]; ring
      rw [this]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
      rw [partitionIdeal_def]
      exact Ideal.subset_span ⟨(partBlk π i).1, (partBlk π i).2, i, mem_partBlk π i,
        partRep π (partBlk π i), partRep_mem π (partBlk π i), rfl⟩
  apply le_antisymm
  · intro f hf; rw [RingHom.mem_ker] at hf; change partitionCollapse K π f = 0 at hf
    simpa [hf] using hsub f
  · rw [partitionIdeal_def, Ideal.span_le]
    rintro f ⟨B, hB, i, hi, j, hj, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change partitionCollapse K π (MvPolynomial.X i - MvPolynomial.X j) = 0
    simp [partitionCollapse_X, partBlk_eq π (B := ⟨B, hB⟩) hi, partBlk_eq π (B := ⟨B, hB⟩) hj]

/-- Coordinate ring of a partition space:
$K[x_1, \ldots, x_n] / P_\pi \cong_K K[y_B : B \in \pi]$. -/
noncomputable def partitionQuotAlgEquiv (K : Type*) [CommRing K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (MvPolynomial (Fin n) K ⧸ partitionIdeal K π) ≃ₐ[K] MvPolynomial π.parts K :=
  (Ideal.quotientEquivAlgOfEq K (ker_partitionCollapse K π).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (partitionCollapse_surjective K π))

/-- The partition ideal $P_\pi$ is prime over any integral domain. -/
theorem isPrime_partitionIdeal (K : Type*) [CommRing K] [IsDomain K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) : (partitionIdeal K π).IsPrime := by
  rw [← ker_partitionCollapse K π]; exact RingHom.ker_isPrime (partitionCollapse K π).toRingHom

/-- Over an infinite field $K$, the vanishing ideal of $D_\pi$ equals $P_\pi$. -/
theorem vanishingIdeal_partitionSpace {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    MvPolynomial.vanishingIdeal K (partitionSpace K π) = partitionIdeal K π := by
  apply le_antisymm
  · intro f hf; rw [← ker_partitionCollapse K π, RingHom.mem_ker]
    change partitionCollapse K π f = 0
    have hvan : partitionCollapse K π f ∈
        MvPolynomial.vanishingIdeal K (Set.univ : Set (π.parts → K)) := fun y _ => by
      have hcomp := DFunLike.congr_fun
        (MvPolynomial.comp_aeval (R := K) (fun i => (MvPolynomial.X (partBlk π i) :
          MvPolynomial π.parts K)) (MvPolynomial.aeval y)) f
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X] at hcomp
      rw [partitionCollapse, hcomp]; exact hf _ (blockPoint_mem π y)
    rwa [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot] at hvan
  · rw [← zeroLocus_partitionIdeal K π]
    exact MvPolynomial.le_vanishingIdeal_zeroLocus (partitionIdeal K π)

/-- Over an infinite field $K$, $D_\pi \subseteq V(I)$ implies $I \le P_\pi$. -/
theorem le_partitionIdeal_of_partitionSpace_subset_zeroLocus {K : Type*} [Field K] [Infinite K]
    {n : ℕ} {π : Finpartition (Finset.univ : Finset (Fin n))}
    {I : Ideal (MvPolynomial (Fin n) K)}
    (h : partitionSpace K π ⊆ MvPolynomial.zeroLocus K I) : I ≤ partitionIdeal K π := by
  rw [← vanishingIdeal_partitionSpace π]
  exact (MvPolynomial.le_vanishingIdeal_zeroLocus I).trans fun f hf x hx => hf x (h hx)

/-! ## Part B: Hessian of $e_d$ on $q = 1$ Extremal Partition Spaces (`main.tex:500-514`) -/

private lemma partitionCollapse_esymmSubset_eq_coeff {K : Type*} [CommRing K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (U : Finset (Fin n)) (k : ℕ) :
    partitionCollapse K π (esymmSubset K U k) =
      (∏ i ∈ U, (1 + Polynomial.C (MvPolynomial.X (partBlk π i) : MvPolynomial π.parts K) *
        Polynomial.X)).coeff k := by
  have heq : partitionCollapse K π (esymmSubset K U k) =
      MvPolynomial.eval (fun i => (MvPolynomial.X (partBlk π i) : MvPolynomial π.parts K))
        (esymmSubset (MvPolynomial π.parts K) U k) := by
    rw [partitionCollapse, aeval_esymmSubset, eval_esymmSubset]
  rw [heq, eval_esymmSubset_eq_coeff_prod]

private lemma modEq_smallestPPowGe_of_gt {p d m : ℕ} (hp : p.Prime)
    (h : m ≡ 1 [MOD smallestPPowGt p d]) : m ≡ 1 [MOD smallestPPowGe p d] :=
  h.of_dvd <| by
    rw [smallestPPowGe_def, smallestPPowGt_def]
    exact Nat.pow_dvd_pow p ((Nat.clog_le_iff_le_pow hp.one_lt).mpr
      (le_of_lt (Nat.lt_pow_succ_log_self hp.one_lt d)))

/-- Ideal containment for $q = 1$ extremal partition spaces: $I(C_1(e_d)) \le P_\pi$ whenever
$|\pi| = d - 1$ and every block size is $\equiv 1 \pmod{P_-(d)}$. -/
theorem derivIdeal_one_le_partitionIdeal {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1)
    (hmod : ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGe p d]) :
    derivIdeal K n d 1 ≤ partitionIdeal K π := by
  have : CharP (MvPolynomial π.parts K) p :=
    charP_of_injective_ringHom (f := MvPolynomial.C) (MvPolynomial.C_injective π.parts K) p
  rw [derivIdeal_def, Ideal.span_le]
  rintro f ⟨I, hI, rfl⟩
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
  rw [SetLike.mem_coe, ← ker_partitionCollapse K π, RingHom.mem_ker]
  change partitionCollapse K π (pderivFinset {i} (MvPolynomial.esymm (Fin n) K d)) = 0
  rw [pderivFinset_esymm_of_le (by simp; omega), Finset.card_singleton,
    partitionCollapse_esymmSubset_eq_coeff, prod_compl_partition π MvPolynomial.X {i},
    prod_partition_factor π MvPolynomial.X ((Finset.univ : Finset π.parts).erase (partBlk π i))
      (fun B => (B.1 \ {i}).card) (fun B => by
        by_cases hB : B = partBlk π i
        · subst hB
          simp [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (mem_partBlk π i)]
        · have hni : i ∉ B.1 := fun hi => hB (partBlk_eq π hi).symm
          simp [hB, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hni])]
  have hvan := coeff_prod_vanish (Finset.univ : Finset π.parts)
    (fun B => (1 + Polynomial.C (MvPolynomial.X B : MvPolynomial π.parts K) * Polynomial.X) ^
      (B.1.card - 1))
    (fun B _ => coeff_one_add_C_mul_X_pow_vanish (M := B.1.card - 1) (h := d)
      ((Nat.modEq_iff_dvd' (Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2))).mp
        (hmod B.1 B.2).symm) _)
  rw [coeff_mul_eq_left_of_vanish hvan.1 hvan.2 (by omega)]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_prod_one_add_C_mul_X_le _ _).trans_lt ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe, hπ]; omega

/-- Ideal containment for $s = 2$ extremal partition spaces: $I(Z_2(e_d)) \le P_\pi$ whenever
$|\pi| = d - 1$ and every block size is $\equiv 1 \pmod{P_+(d)}$. -/
theorem multIdeal_two_le_partitionIdeal {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1)
    (hmod : ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGt p d]) :
    multIdeal K n d 2 ≤ partitionIdeal K π := by
  have hp : p.Prime := Fact.out
  have : CharP (MvPolynomial π.parts K) p :=
    charP_of_injective_ringHom (f := MvPolynomial.C) (MvPolynomial.C_injective π.parts K) p
  rw [multIdeal_def, Ideal.span_le]
  rintro f ⟨I, hI, rfl⟩
  rcases (show I.card = 0 ∨ I.card = 1 by omega) with hc0 | hc1
  · rw [Finset.card_eq_zero.mp hc0, pderivFinset_empty, SetLike.mem_coe,
      ← ker_partitionCollapse K π, RingHom.mem_ker]
    change partitionCollapse K π (MvPolynomial.esymm (Fin n) K d) = 0
    rw [← esymmSubset_univ, partitionCollapse_esymmSubset_eq_coeff]
    have hprod := prod_compl_partition π (fun B => (MvPolynomial.X B : MvPolynomial π.parts K)) ∅
    rw [Finset.compl_empty] at hprod
    rw [hprod, prod_partition_factor π MvPolynomial.X Finset.univ
      (fun B => (B.1 \ ∅).card) (fun B => by simp)]
    have hvan := coeff_prod_vanish (Finset.univ : Finset π.parts)
      (fun B => (1 + Polynomial.C (MvPolynomial.X B : MvPolynomial π.parts K) * Polynomial.X) ^
        (B.1.card - 1))
      (fun B _ => coeff_one_add_C_mul_X_pow_vanish (M := B.1.card - 1) (h := d + 1)
        (by rw [smallestPPowGe_succ hp.one_lt (by omega)]
            exact (Nat.modEq_iff_dvd' (Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2))).mp
              (hmod B.1 B.2).symm) _)
    rw [coeff_mul_eq_left_of_vanish hvan.1 hvan.2 (Nat.lt_succ_self d)]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_prod_one_add_C_mul_X_le _ _).trans_lt ?_)
    rw [Finset.card_univ, Fintype.card_coe, hπ]; omega
  · exact derivIdeal_one_le_partitionIdeal hd hπ
      (fun B hB => modEq_smallestPPowGe_of_gt hp (hmod B hB))
      (by rw [derivIdeal_def]; exact Ideal.subset_span ⟨I, hc1, rfl⟩)

/-- Exact Hessian entries of $e_d$ on a $q = 1$ extremal partition space (`main.tex:501-508`):
diagonal and cross-block entries vanish, while distinct coordinates $i \ne j$ in block $B$ give
$c_B = \prod_{B' \ne B} (y_{B'} - y_B)$. -/
theorem hessian_esymm_entry_eq {K : Type*} [Field K] {p : ℕ} [CharP K p] [Fact p.Prime]
    {n d : ℕ} (hd : 2 ≤ d) {π : Finpartition (Finset.univ : Finset (Fin n))}
    (hπ : π.parts.card = d - 1)
    (hmod : ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGe p d])
    {x : Fin n → K} (hx : x ∈ partitionSpace K π) (i j : Fin n) :
    MvPolynomial.eval x
        (MvPolynomial.pderiv j (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d))) =
      if i ≠ j ∧ partBlk π i = partBlk π j then
        ∏ B' ∈ (Finset.univ : Finset π.parts).erase (partBlk π i),
          (x (partRep π B') - x (partRep π (partBlk π i)))
      else 0 := by
  let y : π.parts → K := fun B => x (partRep π B)
  have hxy : ∀ k : Fin n, x k = y (partBlk π k) := fun k =>
    mem_partitionSpace_iff.mp hx _ (partBlk π k).2 _ (mem_partBlk π k) _ (partRep_mem π _)
  have hvan_all : ∀ B : π.parts,
      ((1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)).coeff 0 = 1 ∧
      ∀ k, 1 ≤ k → k < d →
        ((1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)).coeff k = 0 := fun B =>
    coeff_one_add_C_mul_X_pow_vanish (M := B.1.card - 1)
      ((Nat.modEq_iff_dvd' (Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2))).mp
        (hmod B.1 B.2).symm) _
  by_cases hij : i = j
  · subst hij; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    rw [← pderivFinset_singleton i (MvPolynomial.esymm (Fin n) K d),
      pderiv_pderivFinset_esymm_of_mem (Finset.mem_singleton_self i), map_zero]
  · have hni : j ∉ ({i} : Finset (Fin n)) := by simp [Ne.symm hij]
    have hcard2 : ({j, i} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hij)
    have hpair : MvPolynomial.pderiv j (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d)) =
        esymmSubset K ({j, i}ᶜ : Finset (Fin n)) (d - 2) := by
      rw [← pderivFinset_singleton i, ← pderivFinset_insert hni,
        pderivFinset_esymm_of_le (by omega), hcard2]
    rw [hpair, eval_esymmSubset_eq_coeff_prod,
      Finset.prod_congr rfl (fun k _ => by rw [hxy k]), prod_compl_partition π y {j, i}]
    by_cases hBeq : partBlk π i = partBlk π j
    · simp only [hij, ne_eq, not_false_eq_true, hBeq, and_self, ↓reduceIte]
      have hsub2 : ({j, i} : Finset (Fin n)) ⊆ (partBlk π i).1 :=
        Finset.insert_subset_iff.mpr
          ⟨hBeq.symm ▸ mem_partBlk π j, Finset.singleton_subset_iff.mpr (mem_partBlk π i)⟩
      have hB2 : 2 ≤ (partBlk π i).1.card := hcard2 ▸ Finset.card_le_card hsub2
      have hfac : ∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1 \ {j, i}).card =
          ((1 + Polynomial.C (y (partBlk π i)) * Polynomial.X) ^ ((partBlk π i).1.card - 2) *
            ∏ B ∈ (Finset.univ : Finset π.parts).erase (partBlk π i),
              (1 + Polynomial.C (y B) * Polynomial.X)) *
          (∏ B ∈ (Finset.univ : Finset π.parts).erase (partBlk π i),
            (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)) := by
        rw [← Finset.mul_prod_erase (Finset.univ : Finset π.parts) _ (Finset.mem_univ _),
          Finset.card_sdiff_of_subset hsub2, hcard2, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun B hB => ?_
        have hdisj : Disjoint B.1 ({j, i} : Finset (Fin n)) :=
          Finset.disjoint_right.mpr fun k hk hkB =>
            Finset.ne_of_mem_erase hB (by
              rcases Finset.mem_insert.mp hk with rfl | hk'
              · exact (partBlk_eq π hkB).symm.trans hBeq.symm
              · exact (partBlk_eq π (Finset.mem_singleton.mp hk' ▸ hkB)).symm)
        have hpos : 1 ≤ B.1.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2)
        rw [Finset.sdiff_eq_self_of_disjoint hdisj, ← pow_succ', Nat.sub_add_cancel hpos]
      rw [hfac]
      have hvan_er := coeff_prod_vanish ((Finset.univ : Finset π.parts).erase (partBlk π i))
        (fun B => (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)) (fun B _ => hvan_all B)
      rw [coeff_mul_eq_left_of_vanish hvan_er.1 hvan_er.2 (by omega),
        show (partBlk π i).1.card - 2 = ((partBlk π i).1.card - 1) - 1 by omega,
        coeff_one_add_C_mul_X_pow_sub_one_mul (by omega)
          (hvan_all (partBlk π i)).1 (hvan_all (partBlk π i)).2 _ (by omega)]
      have hcard_er : ((Finset.univ : Finset π.parts).erase (partBlk π i)).card = d - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe, hπ]
        omega
      rw [← hcard_er, ← hBeq]
      exact sum_neg_pow_mul_coeff_prod_eq
        ((Finset.univ : Finset π.parts).erase (partBlk π i)) y (y (partBlk π i))
    · simp only [hBeq, and_false, ↓reduceIte]
      let T := ((Finset.univ : Finset π.parts).erase (partBlk π i)).erase (partBlk π j)
      rw [prod_partition_factor π y T (fun B => (B.1 \ {j, i}).card) (fun B => by
        by_cases h1 : B = partBlk π i
        · subst h1
          have hnj : j ∉ (partBlk π i).1 := fun hj => hBeq (partBlk_eq π hj).symm
          have hseq : (partBlk π i).1 \ {j, i} = (partBlk π i).1.erase i := by
            ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_erase]
            exact ⟨fun ⟨hk, hn⟩ => ⟨fun h => hn (Or.inr h), hk⟩,
              fun ⟨hki, hk⟩ => ⟨hk, fun h => h.elim (fun hkj => hnj (hkj ▸ hk)) hki⟩⟩
          simp [T, hseq, Finset.card_erase_of_mem (mem_partBlk π i)]
        · by_cases h2 : B = partBlk π j
          · subst h2
            have hni' : i ∉ (partBlk π j).1 := fun hi => hBeq (partBlk_eq π hi)
            have hseq : (partBlk π j).1 \ {j, i} = (partBlk π j).1.erase j := by
              ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_erase]
              exact ⟨fun ⟨hk, hn⟩ => ⟨fun h => hn (Or.inl h), hk⟩,
                fun ⟨hkj, hk⟩ => ⟨hk, fun h => h.elim hkj (fun hki => hni' (hki ▸ hk))⟩⟩
            simp [T, hseq, Finset.card_erase_of_mem (mem_partBlk π j)]
          · have hdisj : Disjoint B.1 ({j, i} : Finset (Fin n)) :=
              Finset.disjoint_right.mpr fun k hk hkB => by
                rcases Finset.mem_insert.mp hk with rfl | hk'
                · exact h2 (partBlk_eq π hkB).symm
                · exact h1 (partBlk_eq π (Finset.mem_singleton.mp hk' ▸ hkB)).symm
            simp [T, h1, h2, Finset.sdiff_eq_self_of_disjoint hdisj])]
      have hvan := coeff_prod_vanish (Finset.univ : Finset π.parts)
        (fun B => (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)) (fun B _ => hvan_all B)
      rw [coeff_mul_eq_left_of_vanish hvan.1 hvan.2 (by omega)]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_prod_one_add_C_mul_X_le _ _).trans_lt ?_)
      have hmem2 : partBlk π j ∈ (Finset.univ : Finset π.parts).erase (partBlk π i) :=
        Finset.mem_erase.mpr ⟨Ne.symm hBeq, Finset.mem_univ _⟩
      have hcard_ge2 : 2 ≤ π.parts.card := by
        have := Finset.card_le_card (Finset.subset_univ ({partBlk π i, partBlk π j} : Finset _))
        rw [Finset.card_pair hBeq, Finset.card_univ, Fintype.card_coe] at this; exact this
      simp only [T, Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_coe, hπ]
      omega

/-- Kernel of the Hessian of $e_d$ at a generic point of a $q = 1$ extremal partition space
equals $D_\pi$ (`main.tex:509-511`). -/
theorem ker_hessian_esymm_on_partition {K : Type*} [Field K] {p : ℕ} [CharP K p] [Fact p.Prime]
    {n d : ℕ} (hd : 2 ≤ d) {π : Finpartition (Finset.univ : Finset (Fin n))}
    (hπ : π.parts.card = d - 1)
    (hmod : ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGe p d])
    {x : Fin n → K} (hx : x ∈ partitionSpace K π)
    (hdist : ∀ B₁ ∈ π.parts, ∀ B₂ ∈ π.parts, B₁ ≠ B₂ → ∀ i ∈ B₁, ∀ j ∈ B₂, x i ≠ x j) :
    LinearMap.ker (TauCeti.jacobiMatrixAt
      (fun i : Fin n => MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d)) x).mulVecLin =
      partitionSubmodule K π := by
  have hp : p.Prime := Fact.out
  let H := TauCeti.jacobiMatrixAt
    (fun i : Fin n => MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d)) x
  let c : π.parts → K := fun B =>
    ∏ B' ∈ (Finset.univ : Finset π.parts).erase B, (x (partRep π B') - x (partRep π B))
  have hc_ne : ∀ B : π.parts, c B ≠ 0 := fun B =>
    Finset.prod_ne_zero_iff.mpr fun B' hB' =>
      sub_ne_zero.mpr (hdist B'.1 B'.2 B.1 B.2 (fun h => Finset.ne_of_mem_erase hB' (Subtype.ext h))
        _ (partRep_mem π B') _ (partRep_mem π B))
  have hmulVec : ∀ v i, (H *ᵥ v) i = c (partBlk π i) * ((∑ j ∈ (partBlk π i).1, v j) - v i) := by
    intro v i
    simp only [H, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply,
      hessian_esymm_entry_eq hd hπ hmod hx i]
    have hsplit : ∑ j : Fin n,
          (if i ≠ j ∧ partBlk π i = partBlk π j then c (partBlk π i) else 0) * v j =
        ∑ j ∈ (partBlk π i).1.erase i, c (partBlk π i) * v j := by
      rw [← Finset.sum_subset (Finset.subset_univ ((partBlk π i).1.erase i))]
      · exact Finset.sum_congr rfl fun j hj => by
          simp [Ne.symm (Finset.ne_of_mem_erase hj),
            (partBlk_eq π (Finset.mem_of_mem_erase hj)).symm]
      · intro j _ hj
        have hnot : ¬ (i ≠ j ∧ partBlk π i = partBlk π j) := fun ⟨hij, hB⟩ =>
          hj (Finset.mem_erase.mpr ⟨Ne.symm hij, hB ▸ mem_partBlk π j⟩)
        simp [hnot]
    rw [hsplit, ← Finset.mul_sum, Finset.sum_erase_eq_sub (mem_partBlk π i)]
  apply le_antisymm
  · intro v hv; rw [LinearMap.mem_ker] at hv
    refine mem_partitionSubmodule_iff.mpr (mem_partitionSpace_iff.mpr fun B hB i hi j hj => ?_)
    have hi0 : (H *ᵥ v) i = 0 := congrFun hv i
    have hj0 : (H *ᵥ v) j = 0 := congrFun hv j
    rw [hmulVec, partBlk_eq π (B := ⟨B, hB⟩) hi] at hi0
    rw [hmulVec, partBlk_eq π (B := ⟨B, hB⟩) hj] at hj0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hi0).resolve_left (hc_ne ⟨B, hB⟩))).symm.trans
      (sub_eq_zero.mp ((mul_eq_zero.mp hj0).resolve_left (hc_ne ⟨B, hB⟩)))
  · intro v hv; rw [LinearMap.mem_ker]; ext i
    change (H *ᵥ v) i = 0; rw [hmulVec]
    have hconst : ∑ j ∈ (partBlk π i).1, v j = ((partBlk π i).1.card : K) * v i := by
      rw [Finset.sum_congr rfl (fun j hj =>
        mem_partitionSpace_iff.mp (mem_partitionSubmodule_iff.mp hv) _ (partBlk π i).2 _ hj _
          (mem_partBlk π i)), Finset.sum_const, nsmul_eq_mul]
    have hpos : 1 ≤ (partBlk π i).1.card :=
      Finset.card_pos.mpr (π.nonempty_of_mem_parts (partBlk π i).2)
    have hp_dvd : p ∣ (partBlk π i).1.card - 1 := by
      have h1 : p ∣ smallestPPowGe p d := by
        rw [smallestPPowGe_def]
        have hclog : 1 ≤ Nat.clog p d := by
          by_contra h0; have hle := le_smallestPPowGe hp.one_lt d
          rw [smallestPPowGe_def, show Nat.clog p d = 0 by omega, pow_zero] at hle; omega
        exact dvd_pow_self p (by omega)
      exact h1.trans ((Nat.modEq_iff_dvd' hpos).mp (hmod _ (partBlk π i).2).symm)
    have hsub : ((partBlk π i).1.card : K) * v i - v i =
        (((partBlk π i).1.card - 1 : ℕ) : K) * v i := by rw [Nat.cast_sub hpos, Nat.cast_one]; ring
    rw [hconst, hsub, (CharP.cast_eq_zero_iff K p _).mpr hp_dvd, zero_mul, mul_zero]

/-- Hessian rank of $e_d$ at a generic point of a $q = 1$ extremal partition space is $n - (d - 1)$
(`main.tex:510-512`). -/
theorem rank_hessian_esymm_on_partition {K : Type*} [Field K] {p : ℕ} [CharP K p] [Fact p.Prime]
    {n d : ℕ} (hd : 2 ≤ d) {π : Finpartition (Finset.univ : Finset (Fin n))}
    (hπ : π.parts.card = d - 1)
    (hmod : ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGe p d])
    {x : Fin n → K} (hx : x ∈ partitionSpace K π)
    (hdist : ∀ B₁ ∈ π.parts, ∀ B₂ ∈ π.parts, B₁ ≠ B₂ → ∀ i ∈ B₁, ∀ j ∈ B₂, x i ≠ x j) :
    (TauCeti.jacobiMatrixAt
      (fun i : Fin n => MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d)) x).rank =
      n - (d - 1) := by
  let H := TauCeti.jacobiMatrixAt
    (fun i : Fin n => MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) K d)) x
  have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
  rw [ker_hessian_esymm_on_partition hd hπ hmod hx hdist, finrank_partitionSubmodule, hπ,
    Module.finrank_pi, Fintype.card_fin] at hrn
  change Module.finrank K (LinearMap.range H.mulVecLin) = n - (d - 1); omega

/-- Jacobian rank of the $Z_2(e_d)$ equations on a $q = 1$ extremal partition space is
$n - (d - 1)$ (`main.tex:512-514`). -/
theorem rank_jacobian_multLocus_two_on_partition {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1)
    (hmod : ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGt p d])
    {x : Fin n → K} (hx : x ∈ partitionSpace K π)
    (hdist : ∀ B₁ ∈ π.parts, ∀ B₂ ∈ π.parts, B₁ ≠ B₂ → ∀ i ∈ B₁, ∀ j ∈ B₂, x i ≠ x j) :
    (TauCeti.jacobiMatrixAt
      (fun I : {I : Finset (Fin n) // I.card < 2} =>
        pderivFinset I.1 (MvPolynomial.esymm (Fin n) K d)) x).rank = n - (d - 1) := by
  have hp : p.Prime := Fact.out
  let J := TauCeti.jacobiMatrixAt
    (fun I : {I : Finset (Fin n) // I.card < 2} =>
      pderivFinset I.1 (MvPolynomial.esymm (Fin n) K d)) x
  have hker : LinearMap.ker J.mulVecLin = partitionSubmodule K π := by
    apply le_antisymm
    · intro v hv
      rw [← ker_hessian_esymm_on_partition hd hπ
        (fun B hB => modEq_smallestPPowGe_of_gt hp (hmod B hB)) hx hdist, LinearMap.mem_ker]
      ext i
      have hi := congrFun (LinearMap.mem_ker.mp hv) ⟨{i}, by simp⟩
      simpa only [J, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        TauCeti.jacobiMatrixAt_apply, pderivFinset_singleton, Pi.zero_apply] using hi
    · exact partitionSubmodule_le_ker_jacobiMatrixAt
        (fun I => multIdeal_two_le_partitionIdeal hd hπ hmod
          (by rw [multIdeal_def]; exact Ideal.subset_span ⟨I.1, I.2, rfl⟩)) hx
  have hrn := LinearMap.finrank_range_add_finrank_ker J.mulVecLin
  rw [hker, finrank_partitionSubmodule, hπ, Module.finrank_pi, Fintype.card_fin] at hrn
  change Module.finrank K (LinearMap.range J.mulVecLin) = n - (d - 1); omega

/-! ## Part C: Jacobian of $C_q$ and $Z_{q+1}$ ($q \ge 2$) on Single-Large-Block Spaces -/

private lemma singleLargeBlockPartition_parts_mem {n : ℕ} (S : Finset (Fin n))
    (hS : S ≠ Finset.univ) :
    Sᶜ ∈ (singleLargeBlockPartition S hS).parts ∧
      ∀ i ∈ S, ({i} : Finset (Fin n)) ∈ (singleLargeBlockPartition S hS).parts := by
  let π := singleLargeBlockPartition S hS
  have hblk_compl : ∀ i ∉ S, ∀ j ∉ S, partBlk π i = partBlk π j := fun i hi j hj => by
    let x : Fin n → Bool := fun k => decide (k ∈ (partBlk π i).1)
    have hx : x ∈ singleLargeBlockSpace Bool S := by
      rw [← partitionSpace_singleLargeBlockPartition Bool S hS, mem_partitionSpace_iff]
      intro B hB a ha b hb
      by_cases hBi : B = (partBlk π i).1
      · subst hBi; simp [x, ha, hb]
      · have hd : Disjoint B (partBlk π i).1 := π.supIndep.pairwiseDisjoint hB (partBlk π i).2 hBi
        simp [x, Finset.disjoint_left.mp hd ha, Finset.disjoint_left.mp hd hb]
    have hEq := mem_singleLargeBlockSpace_iff.mp hx j hj i hi
    simp only [x, mem_partBlk π i, decide_true, decide_eq_true_eq] at hEq
    exact (partBlk_eq π hEq).symm
  have hblk_sing : ∀ i ∈ S, (partBlk π i).1 = {i} := fun i hi => by
    ext j; simp only [Finset.mem_singleton]
    refine ⟨fun hj => ?_, fun h => h ▸ mem_partBlk π i⟩
    let x : Fin n → Bool := fun k => decide (k = i)
    have hx : x ∈ partitionSpace Bool π := by
      rw [partitionSpace_singleLargeBlockPartition Bool S hS, mem_singleLargeBlockSpace_iff]
      intro a ha b hb
      simp [x, show a ≠ i from fun h => ha (h ▸ hi), show b ≠ i from fun h => hb (h ▸ hi)]
    simpa [x] using mem_partitionSpace_iff.mp hx _ (partBlk π i).2 j hj i (mem_partBlk π i)
  refine ⟨?_, fun i hi => hblk_sing i hi ▸ (partBlk π i).2⟩
  have hne : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; apply hS; ext k
    simp only [Finset.mem_univ, iff_true]; by_contra hk
    exact Finset.notMem_empty k (h ▸ Finset.mem_compl.mpr hk)
  obtain ⟨j₀, hj₀⟩ := hne
  have hEq : (partBlk π j₀).1 = Sᶜ := by
    ext k; simp only [Finset.mem_compl]
    refine ⟨fun hk hkS => ?_,
      fun hk => hblk_compl k hk j₀ (Finset.mem_compl.mp hj₀) ▸ mem_partBlk π k⟩
    have h2 : j₀ ∈ ({k} : Finset (Fin n)) := by
      rw [← hblk_sing k hkS, partBlk_eq π hk]; exact mem_partBlk π j₀
    exact Finset.mem_compl.mp hj₀ (Finset.mem_singleton.mp h2 ▸ hkS)
  exact hEq ▸ (partBlk π j₀).2

private lemma smallestPPowGt_dvd_of_le {p a b : ℕ} (hab : a ≤ b) :
    smallestPPowGt p a ∣ smallestPPowGt p b := by
  rw [smallestPPowGt_def, smallestPPowGt_def]
  exact Nat.pow_dvd_pow p (Nat.add_le_add_right (Nat.log_mono_right hab) 1)

private lemma partitionCollapse_esymmSubset_singleLargeBlock_eq_zero {K : Type*} [Field K]
    {p : ℕ} [CharP K p] [Fact p.Prime] {n d q : ℕ} (hqd : q < d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - q - 1) (hS : S ≠ Finset.univ)
    {I : Finset (Fin n)} {m : ℕ} (hI : I.card ≤ q) (hdiv : smallestPPowGt p m ∣ paramL n d)
    (hm : d - I.card ≤ m) (hm_pos : 0 < m) :
    pderivFinset I (MvPolynomial.esymm (Fin n) K d) ∈
      partitionIdeal K (singleLargeBlockPartition S hS) := by
  have hp : p.Prime := Fact.out
  let π := singleLargeBlockPartition S hS
  have : CharP (MvPolynomial π.parts K) p :=
    charP_of_injective_ringHom (f := MvPolynomial.C) (MvPolynomial.C_injective π.parts K) p
  rw [← ker_partitionCollapse K π, RingHom.mem_ker]
  change partitionCollapse K π (pderivFinset I (MvPolynomial.esymm (Fin n) K d)) = 0
  have hsplit : Iᶜ = (S \ I) ∪ (Sᶜ \ I) := by
    ext k; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (S \ I) (Sᶜ \ I) := Finset.disjoint_left.mpr fun k hk1 hk2 =>
    Finset.mem_compl.mp (Finset.mem_sdiff.mp hk2).1 (Finset.mem_sdiff.mp hk1).1
  rw [pderivFinset_esymm_of_le (by omega), partitionCollapse_esymmSubset_eq_coeff,
    hsplit, Finset.prod_union hdisj]
  let B₀ : π.parts := ⟨Sᶜ, (singleLargeBlockPartition_parts_mem S hS).1⟩
  have hprod_B₀ : ∏ k ∈ Sᶜ \ I,
        (1 + Polynomial.C (MvPolynomial.X (partBlk π k) : MvPolynomial π.parts K) * Polynomial.X) =
      (1 + Polynomial.C (MvPolynomial.X B₀ : MvPolynomial π.parts K) * Polynomial.X) ^
        (Sᶜ \ I).card := by
    rw [Finset.prod_congr rfl fun k hk => by rw [partBlk_eq π (B := B₀) (Finset.mem_sdiff.mp hk).1],
      Finset.prod_const]
  rw [hprod_B₀]
  have hSc_card : Sᶜ.card = paramL n d + q := by
    rw [Finset.card_compl, Fintype.card_fin, hScard, paramL_def]; omega
  have hcard_inter : (S ∩ I).card + (Sᶜ ∩ I).card = I.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun k hk1 hk2 =>
      Finset.mem_compl.mp (Finset.mem_inter.mp hk2).1 (Finset.mem_inter.mp hk1).1)]
    congr 1; ext k; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  have := Finset.card_sdiff_add_card_inter S I
  have := Finset.card_sdiff_add_card_inter Sᶜ I
  let e : ℕ := (Sᶜ \ I).card - paramL n d
  rw [show (Sᶜ \ I).card = e + paramL n d by omega, pow_add, ← mul_assoc]
  have hvan := coeff_one_add_C_mul_X_pow_vanish (R := MvPolynomial π.parts K) (M := paramL n d)
    (h := m + 1) (by rw [smallestPPowGe_succ hp.one_lt hm_pos]; exact hdiv)
    (MvPolynomial.X B₀ : MvPolynomial π.parts K)
  rw [coeff_mul_eq_left_of_vanish hvan.1 hvan.2 (by omega)]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have hdeg1 := natDegree_prod_one_add_C_mul_X_le (S \ I)
    (fun k => (MvPolynomial.X (partBlk π k) : MvPolynomial π.parts K))
  have hdeg2 : ((1 + Polynomial.C (MvPolynomial.X B₀ : MvPolynomial π.parts K) *
      Polynomial.X) ^ e).natDegree ≤ e :=
    Polynomial.natDegree_pow_le.trans <| by
      have h1 : (1 + Polynomial.C (MvPolynomial.X B₀ : MvPolynomial π.parts K) *
          Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
      exact (Nat.mul_le_mul_left e h1).trans_eq (mul_one e)
  exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdeg1 hdeg2)).trans_lt (by omega)

/-- Ideal containment for $C_q(e_d)$ ($q \ge 2$) on a single-large-block extremal space:
$I(C_q(e_d)) \le P_{\pi_S}$ when $P_+(d - q) \mid L$. -/
theorem derivIdeal_le_partitionIdeal_singleLargeBlock {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hqd : q < d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - q - 1) (hS : S ≠ Finset.univ)
    (hdiv : smallestPPowGt p (d - q) ∣ paramL n d) :
    derivIdeal K n d q ≤ partitionIdeal K (singleLargeBlockPartition S hS) := by
  rw [derivIdeal_def, Ideal.span_le]; rintro f ⟨I, hI, rfl⟩
  exact partitionCollapse_esymmSubset_singleLargeBlock_eq_zero hqd hdn hScard hS
    (le_of_eq hI) hdiv (by omega) (by omega)

/-- Ideal containment for $Z_{q+1}(e_d)$ on a single-large-block extremal space:
$I(Z_{q+1}(e_d)) \le P_{\pi_S}$ when $P_+(d) \mid L$. -/
theorem multIdeal_le_partitionIdeal_singleLargeBlock {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hqd : q < d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - q - 1) (hS : S ≠ Finset.univ)
    (hdiv : smallestPPowGt p d ∣ paramL n d) :
    multIdeal K n d (q + 1) ≤ partitionIdeal K (singleLargeBlockPartition S hS) := by
  rw [multIdeal_def, Ideal.span_le]; rintro f ⟨I, hI, rfl⟩
  exact partitionCollapse_esymmSubset_singleLargeBlock_eq_zero hqd hdn hScard hS
    (by omega) hdiv (by omega) (by omega)

/-- Complement-incidence Jacobian entries of $C_q(e_d)$ on a single-large-block extremal space
(`main.tex:519-525`): for $I \subseteq S^c$ of size $q$, $\partial_j \partial_I e_d (x)$ equals
$\prod_{i \in S} (x_i - b)$ for $j \in S^c \setminus I$ and $0$ otherwise. -/
theorem jacobian_derivLocus_singleLargeBlock_entry {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hqd : q < d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - q - 1)
    (hdiv : smallestPPowGt p (d - q) ∣ paramL n d)
    {x : Fin n → K} {b : K} (hxb : ∀ k ∈ Sᶜ, x k = b)
    {I : Finset (Fin n)} (hIcard : I.card = q) (hIsub : I ⊆ Sᶜ) (j : Fin n) :
    MvPolynomial.eval x (MvPolynomial.pderiv j (pderivFinset I (MvPolynomial.esymm (Fin n) K d))) =
      if j ∈ Sᶜ \ I then ∏ i ∈ S, (x i - b) else 0 := by
  have hp : p.Prime := Fact.out
  have hvan := coeff_one_add_C_mul_X_pow_vanish (R := K) (M := paramL n d) (h := d - q + 1)
    (by rw [smallestPPowGe_succ hp.one_lt (by omega)]; exact hdiv) b
  have hSc_card : Sᶜ.card = paramL n d + q := by
    rw [Finset.card_compl, Fintype.card_fin, hScard, paramL_def]; omega
  by_cases hjI : j ∈ I
  · simp only [show j ∉ Sᶜ \ I from fun h => (Finset.mem_sdiff.mp h).2 hjI, ↓reduceIte]
    rw [pderiv_pderivFinset_esymm_of_mem hjI, map_zero]
  · have hins_card : (insert j I).card = q + 1 := by rw [Finset.card_insert_of_notMem hjI, hIcard]
    rw [← pderivFinset_insert hjI, pderivFinset_esymm_of_le (by omega), hins_card,
      eval_esymmSubset_eq_coeff_prod]
    by_cases hjS : j ∈ S
    · simp only [show j ∉ Sᶜ \ I from fun h => Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1 hjS,
        ↓reduceIte]
      have hsplit : (insert j I)ᶜ = S.erase j ∪ (Sᶜ \ I) := by
        ext k; simp only [Finset.mem_compl, Finset.mem_insert, not_or, Finset.mem_union,
          Finset.mem_erase, Finset.mem_sdiff]
        by_cases hkS : k ∈ S
        · have : k ∉ I := fun h => Finset.mem_compl.mp (hIsub h) hkS; tauto
        · have : k ≠ j := fun h => hkS (h ▸ hjS); tauto
      have hdisj : Disjoint (S.erase j) (Sᶜ \ I) := Finset.disjoint_left.mpr fun k hk1 hk2 =>
        Finset.mem_compl.mp (Finset.mem_sdiff.mp hk2).1 (Finset.mem_of_mem_erase hk1)
      have hprod_b : ∏ k ∈ Sᶜ \ I, (1 + Polynomial.C (x k) * Polynomial.X) =
          (1 + Polynomial.C b * Polynomial.X) ^ paramL n d := by
        rw [Finset.prod_congr rfl (fun k hk => by rw [hxb k (Finset.mem_sdiff.mp hk).1]),
          Finset.prod_const, Finset.card_sdiff_of_subset hIsub, hSc_card, hIcard,
          Nat.add_sub_cancel]
      rw [hsplit, Finset.prod_union hdisj, hprod_b,
        coeff_mul_eq_left_of_vanish hvan.1 hvan.2 (by omega)]
      refine Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_prod_one_add_C_mul_X_le _ _).trans_lt ?_)
      have := Finset.card_pos.mpr ⟨j, hjS⟩; rw [Finset.card_erase_of_mem hjS]; omega
    · have hjSc : j ∈ Sᶜ := Finset.mem_compl.mpr hjS
      simp only [Finset.mem_sdiff.mpr ⟨hjSc, hjI⟩, ↓reduceIte]
      have hsplit : (insert j I)ᶜ = (Sᶜ \ insert j I) ∪ S := by
        ext k; simp only [Finset.mem_compl, Finset.mem_insert, not_or, Finset.mem_union,
          Finset.mem_sdiff]
        by_cases hkS : k ∈ S
        · have : k ∉ I := fun h => Finset.mem_compl.mp (hIsub h) hkS
          have : k ≠ j := fun h => hjS (h ▸ hkS); tauto
        · tauto
      have hdisj : Disjoint (Sᶜ \ insert j I) S := Finset.disjoint_left.mpr fun k hk1 hk2 =>
        Finset.mem_compl.mp (Finset.mem_sdiff.mp hk1).1 hk2
      have hprod_b : ∏ k ∈ Sᶜ \ insert j I, (1 + Polynomial.C (x k) * Polynomial.X) =
          (1 + Polynomial.C b * Polynomial.X) ^ (paramL n d - 1) := by
        rw [Finset.prod_congr rfl (fun k hk => by rw [hxb k (Finset.mem_sdiff.mp hk).1]),
          Finset.prod_const,
          Finset.card_sdiff_of_subset (Finset.insert_subset_iff.mpr ⟨hjSc, hIsub⟩),
          hSc_card, hins_card, show paramL n d + q - (q + 1) = paramL n d - 1 by omega]
      rw [hsplit, Finset.prod_union hdisj, hprod_b,
        coeff_one_add_C_mul_X_pow_sub_one_mul (paramL_pos n d) hvan.1 hvan.2 _ (by omega)]
      rw [show d - (q + 1) = S.card by omega]
      exact sum_neg_pow_mul_coeff_prod_eq S x b

/-- Kernel of the order-$q$ Jacobian ($q \ge 2$) at a generic point of a single-large-block
extremal space equals $D_{\pi_S}$ (`main.tex:526-532`). -/
theorem ker_jacobian_derivLocus_on_singleLargeBlock {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - q - 1) (hS : S ≠ Finset.univ)
    (hdiv : smallestPPowGt p (d - q) ∣ paramL n d)
    {x : Fin n → K} {b : K} (hxb : ∀ k ∈ Sᶜ, x k = b) (hdist : ∀ i ∈ S, x i ≠ b) :
    LinearMap.ker (TauCeti.jacobiMatrixAt
      (fun I : {I : Finset (Fin n) // I.card = q} =>
        pderivFinset I.1 (MvPolynomial.esymm (Fin n) K d)) x).mulVecLin =
      partitionSubmodule K (singleLargeBlockPartition S hS) := by
  have hp : p.Prime := Fact.out
  have hx_mem : x ∈ partitionSpace K (singleLargeBlockPartition S hS) := by
    rw [partitionSpace_singleLargeBlockPartition, mem_singleLargeBlockSpace_iff]
    intro i hi j hj; rw [hxb i (Finset.mem_compl.mpr hi), hxb j (Finset.mem_compl.mpr hj)]
  let c : K := ∏ i ∈ S, (x i - b)
  have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hdist i hi)
  have hL_ge2 : 2 ≤ paramL n d := by
    have := lt_smallestPPowGt hp.one_lt (d - q)
    have := Nat.le_of_dvd (paramL_pos n d) hdiv; omega
  apply le_antisymm
  · intro v hv; rw [LinearMap.mem_ker] at hv
    rw [mem_partitionSubmodule_iff, partitionSpace_singleLargeBlockPartition,
      mem_singleLargeBlockSpace_iff]
    intro i hi j hj
    by_cases hij : i = j
    · rw [hij]
    · have hSc_card : Sᶜ.card = paramL n d + q := by
        rw [Finset.card_compl, Fintype.card_fin, hScard, paramL_def]; omega
      have hiSc : i ∈ Sᶜ := Finset.mem_compl.mpr hi
      have hjSc : j ∈ Sᶜ := Finset.mem_compl.mpr hj
      have hj_er : j ∈ Sᶜ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hjSc⟩
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
        (show q - 1 ≤ ((Sᶜ.erase i).erase j).card by
          rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hiSc, hSc_card]; omega)
      have hTSc : T ⊆ Sᶜ :=
        hTsub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have hiT : i ∉ T := fun h => Finset.notMem_erase i Sᶜ (Finset.erase_subset j _ (hTsub h))
      have hjT : j ∉ T := fun h => Finset.notMem_erase j (Sᶜ.erase i) (hTsub h)
      have hrow : ∀ (I : Finset (Fin n)) (hIc : I.card = q) (hIs : I ⊆ Sᶜ),
          ∑ k ∈ Sᶜ \ I, v k = 0 := fun I hIc hIs => by
        have h0 := congrFun hv ⟨I, hIc⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply,
          Pi.zero_apply,
          jacobian_derivLocus_singleLargeBlock_entry hqd hdn hScard hdiv hxb hIc hIs] at h0
        rw [← Finset.sum_subset (Finset.subset_univ (Sᶜ \ I)) (fun k _ hk => by simp [hk])] at h0
        have hcongr : ∑ k ∈ Sᶜ \ I, (if k ∈ Sᶜ \ I then c else 0) * v k =
            c * ∑ k ∈ Sᶜ \ I, v k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk => by simp [hk]
        rw [hcongr] at h0; exact (mul_eq_zero.mp h0).resolve_left hc_ne
      have hs1 := hrow (insert i T) (by rw [Finset.card_insert_of_notMem hiT, hTcard]; omega)
        (Finset.insert_subset_iff.mpr ⟨hiSc, hTSc⟩)
      have hs2 := hrow (insert j T) (by rw [Finset.card_insert_of_notMem hjT, hTcard]; omega)
        (Finset.insert_subset_iff.mpr ⟨hjSc, hTSc⟩)
      have hsub1 : Sᶜ \ insert i T = (Sᶜ \ T).erase i := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      have hsub2 : Sᶜ \ insert j T = (Sᶜ \ T).erase j := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hsub1, Finset.sum_erase_eq_sub (Finset.mem_sdiff.mpr ⟨hiSc, hiT⟩)] at hs1
      rw [hsub2, Finset.sum_erase_eq_sub (Finset.mem_sdiff.mpr ⟨hjSc, hjT⟩)] at hs2
      exact (sub_eq_zero.mp hs1).symm.trans (sub_eq_zero.mp hs2)
  · exact partitionSubmodule_le_ker_jacobiMatrixAt
      (fun I => derivIdeal_le_partitionIdeal_singleLargeBlock hqd hdn hScard hS hdiv
        (by rw [derivIdeal_def]; exact Ideal.subset_span ⟨I.1, I.2, rfl⟩)) hx_mem

/-- Jacobian rank of the $C_q(e_d)$ equations ($q \ge 2$) on a single-large-block extremal space
is $n - (d - q)$ (`main.tex:532-534`). -/
theorem rank_jacobian_derivLocus_on_singleLargeBlock {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - q - 1) (hS : S ≠ Finset.univ)
    (hdiv : smallestPPowGt p (d - q) ∣ paramL n d)
    {x : Fin n → K} {b : K} (hxb : ∀ k ∈ Sᶜ, x k = b) (hdist : ∀ i ∈ S, x i ≠ b) :
    (TauCeti.jacobiMatrixAt
      (fun I : {I : Finset (Fin n) // I.card = q} =>
        pderivFinset I.1 (MvPolynomial.esymm (Fin n) K d)) x).rank = n - (d - q) := by
  let J := TauCeti.jacobiMatrixAt
    (fun I : {I : Finset (Fin n) // I.card = q} =>
      pderivFinset I.1 (MvPolynomial.esymm (Fin n) K d)) x
  have hrn := LinearMap.finrank_range_add_finrank_ker J.mulVecLin
  rw [ker_jacobian_derivLocus_on_singleLargeBlock hq hqd hdn hScard hS hdiv hxb hdist,
    finrank_partitionSubmodule, card_parts_singleLargeBlockPartition S hS, hScard,
    Module.finrank_pi, Fintype.card_fin] at hrn
  change Module.finrank K (LinearMap.range J.mulVecLin) = n - (d - q); omega

/-- Jacobian rank of the $Z_{q+1}(e_d)$ equations ($q \ge 2$) on a single-large-block extremal
space is $n - (d - q)$ (`main.tex:534-535`). -/
theorem rank_jacobian_multLocus_on_singleLargeBlock {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - q - 1) (hS : S ≠ Finset.univ)
    (hdiv : smallestPPowGt p d ∣ paramL n d)
    {x : Fin n → K} {b : K} (hxb : ∀ k ∈ Sᶜ, x k = b) (hdist : ∀ i ∈ S, x i ≠ b) :
    (TauCeti.jacobiMatrixAt
      (fun I : {I : Finset (Fin n) // I.card < q + 1} =>
        pderivFinset I.1 (MvPolynomial.esymm (Fin n) K d)) x).rank = n - (d - q) := by
  let J := TauCeti.jacobiMatrixAt
    (fun I : {I : Finset (Fin n) // I.card < q + 1} =>
      pderivFinset I.1 (MvPolynomial.esymm (Fin n) K d)) x
  have hdiv_r := (smallestPPowGt_dvd_of_le (Nat.sub_le d q)).trans hdiv
  have hx_mem : x ∈ partitionSpace K (singleLargeBlockPartition S hS) := by
    rw [partitionSpace_singleLargeBlockPartition, mem_singleLargeBlockSpace_iff]
    intro i hi j hj; rw [hxb i (Finset.mem_compl.mpr hi), hxb j (Finset.mem_compl.mpr hj)]
  have hker : LinearMap.ker J.mulVecLin =
      partitionSubmodule K (singleLargeBlockPartition S hS) := by
    apply le_antisymm
    · intro v hv
      rw [← ker_jacobian_derivLocus_on_singleLargeBlock hq hqd hdn hScard hS hdiv_r hxb hdist,
        LinearMap.mem_ker]
      ext I
      have hI := congrFun (LinearMap.mem_ker.mp hv) ⟨I.1, by omega⟩
      simpa only [J, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        TauCeti.jacobiMatrixAt_apply, Pi.zero_apply] using hI
    · exact partitionSubmodule_le_ker_jacobiMatrixAt
        (fun I => multIdeal_le_partitionIdeal_singleLargeBlock hqd hdn hScard hS hdiv
          (by rw [multIdeal_def]; exact Ideal.subset_span ⟨I.1, I.2, rfl⟩)) hx_mem
  have hrn := LinearMap.finrank_range_add_finrank_ker J.mulVecLin
  rw [hker, finrank_partitionSubmodule, card_parts_singleLargeBlockPartition S hS, hScard,
    Module.finrank_pi, Fintype.card_fin] at hrn
  change Module.finrank K (LinearMap.range J.mulVecLin) = n - (d - q); omega


end Papers.arxiv_2610_00259
