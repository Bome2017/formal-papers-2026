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

public import Papers.arxiv_2610_00259.Defs

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Papers.arxiv_2610_00259.PartitionDim

/-!
# First Derivative and Order-Two Loci (Section 2)

This module formalizes Section 2 of Ying Xie, *Derivative and multiplicity loci of elementary
symmetric polynomials in positive characteristic* (`arXiv:2610.00259`, `main.tex:251-345`):

- The deletion identity (`main.tex:266`) and Lemma 2.1 (`lem:roots`).
- Generating-function algebra and Frobenius criteria (`main.tex:291-331`).
- Lemma 2.2 (`lem:block`, equations `eq:blockcritical` and `eq:blockzero`).
- Partition existence modulo $P$ (`main.tex:338-340`) and the first-order specialization
  ($q = 1$, $s = 2$) of Theorems 1.1 and 1.3 and Corollary 1.2.
-/

public section

namespace Papers.arxiv_2610_00259

open MvPolynomial TopologicalSpace

/-! ## Part C: Deletion Identity, Lemma 2.1, Generating Functions, and Lemma 2.2 -/

/-- The deletion identity (`main.tex:266`):
$\partial_i e_d = \sum_{j=0}^{d-1} (-x_i)^j e_{d-1-j}(x)$. -/
theorem pderiv_esymm_eq_sum {σ R : Type*} [Fintype σ] [CommRing R] (i : σ) (d : ℕ) :
    MvPolynomial.pderiv i (MvPolynomial.esymm σ R d) =
      ∑ j ∈ Finset.range d, (-MvPolynomial.X i) ^ j * MvPolynomial.esymm σ R (d - 1 - j) := by
  classical
  have hrec : ∀ k : ℕ, esymmSubset R ({i}ᶜ : Finset σ) k =
      ∑ j ∈ Finset.range (k + 1), (-MvPolynomial.X i) ^ j * MvPolynomial.esymm σ R (k - j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hins : insert i ({i}ᶜ : Finset σ) = Finset.univ := by ext a; simp
      have hsplit := esymmSubset_insert R (by simp : i ∉ ({i}ᶜ : Finset σ)) k
      rw [hins, esymmSubset_univ] at hsplit
      have hsub : esymmSubset R ({i}ᶜ : Finset σ) (k + 1) =
          MvPolynomial.esymm σ R (k + 1) +
            (-MvPolynomial.X i) * esymmSubset R ({i}ᶜ : Finset σ) k := by rw [hsplit]; ring
      rw [hsub, ih, Finset.mul_sum,
        Finset.sum_range_succ'
          (fun j => (-MvPolynomial.X i) ^ j * MvPolynomial.esymm σ R (k + 1 - j)) (k + 1)]
      simp only [pow_zero, one_mul, Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← pow_succ', Nat.succ_sub_succ]
  cases d with
  | zero => simp
  | succ k =>
    rw [← pderivFinset_singleton,
      pderivFinset_esymm_of_le (by simp : ({i} : Finset σ).card ≤ k + 1)]
    simpa [Nat.add_sub_cancel] using hrec k

private lemma coeff_rev_sum {K : Type*} [CommRing K] (c : ℕ → K) (d k : ℕ) :
    (∑ j ∈ Finset.range d, Polynomial.C (c j) * (-Polynomial.X) ^ j).coeff k =
      if k < d then (-1 : K) ^ k * c k else 0 := by
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j : ℕ, (Polynomial.C (c j) * (-Polynomial.X) ^ j).coeff k =
      if k = j then (-1 : K) ^ j * c j else 0 := fun j => by
    have : Polynomial.C (c j) * (-Polynomial.X) ^ j =
        Polynomial.C ((-1 : K) ^ j * c j) * Polynomial.X ^ j := by
      rw [neg_eq_neg_one_mul (Polynomial.X (R := K)), mul_pow, map_mul, map_pow, map_neg,
        map_one]
      ring
    rw [this, Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm]
  by_cases hk : k < d
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : k ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [this]

/-- Lemma 2.1 (`lem:roots`, `main.tex:258-274`): every point of $C_1(e_d)$ has at most $d - 1$
distinct coordinate values. -/
theorem card_image_le_of_mem_derivLocus_one {K : Type*} [Field K] [DecidableEq K] {n d : ℕ}
    (hd : 1 ≤ d) {x : Fin n → K} (hx : x ∈ derivLocus K n d 1) :
    (Finset.univ.image x).card ≤ d - 1 := by
  let c : ℕ → K := fun j => MvPolynomial.eval x (MvPolynomial.esymm (Fin n) K (d - 1 - j))
  let P : Polynomial K := ∑ j ∈ Finset.range d, Polynomial.C (c j) * (-Polynomial.X) ^ j
  have hP_ne : P ≠ 0 := fun h0 => by
    have hcoeff := coeff_rev_sum c d (d - 1)
    change P.coeff (d - 1) = _ at hcoeff
    rw [h0, Polynomial.coeff_zero] at hcoeff
    simp only [show d - 1 < d by omega, ↓reduceIte, c, Nat.sub_self, MvPolynomial.esymm_zero,
      map_one, mul_one] at hcoeff
    exact pow_ne_zero (d - 1) (neg_ne_zero.mpr one_ne_zero) hcoeff.symm
  have hP_deg : P.natDegree ≤ d - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [coeff_rev_sum]; simp [show ¬ k < d by omega]
  have hsub : Finset.univ.image x ⊆ P.roots.toFinset := fun a ha => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
      Polynomial.eval_finsetSum]
    have hi := mem_derivLocus_iff.mp hx {i} (Finset.card_singleton i)
    rw [pderivFinset_singleton, pderiv_esymm_eq_sum, map_sum] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ => by simp [c, mul_comm]
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg))

private lemma exists_finpartition_split {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (hlt : π.parts.card < n) :
    ∃ π' : Finpartition (Finset.univ : Finset (Fin n)),
      π'.parts.card = π.parts.card + 1 ∧ ∀ B' ∈ π'.parts, ∃ B ∈ π.parts, B' ⊆ B := by
  have hex : ∃ B ∈ π.parts, 2 ≤ B.card := by
    by_contra hall; push Not at hall
    have hsum := Finset.sum_le_sum fun B hB => Nat.lt_succ_iff.mp (hall B hB)
    rw [π.sum_card_parts, Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul,
      mul_one] at hsum
    omega
  obtain ⟨B, hB, hBcard⟩ := hex
  obtain ⟨a, haB⟩ := π.nonempty_of_mem_parts hB
  let B₁ : Finset (Fin n) := {a}; let B₂ : Finset (Fin n) := B.erase a
  have hB₂_ne : B₂.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haB]; omega)
  have hdisj_er : ∀ C ∈ π.parts.erase B, Disjoint C B := fun C hC =>
    π.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase hC) hB (Finset.ne_of_mem_erase hC)
  have hB₁_not : B₁ ∉ π.parts.erase B := fun h =>
    Finset.disjoint_left.mp (hdisj_er B₁ h) (Finset.mem_singleton_self a) haB
  have hB₂_not : B₂ ∉ π.parts.erase B := fun h =>
    let ⟨b, hb⟩ := hB₂_ne; Finset.disjoint_left.mp (hdisj_er B₂ h) hb (Finset.mem_of_mem_erase hb)
  have hB₁₂ : B₁ ≠ B₂ := fun h =>
    Finset.notMem_erase a B (show a ∈ B₂ by rw [← h]; exact Finset.mem_singleton_self a)
  let π' : Finpartition (Finset.univ : Finset (Fin n)) :=
    { parts := insert B₁ (insert B₂ (π.parts.erase B))
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; intro X hX Y hY hXY
        simp only [Finset.mem_coe, Finset.mem_insert] at hX hY; change Disjoint X Y
        rcases hX with rfl | rfl | hX <;> rcases hY with rfl | rfl | hY
        · exact absurd rfl hXY
        · exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase a B)
        · exact Finset.disjoint_singleton_left.mpr fun h =>
            Finset.disjoint_left.mp (hdisj_er Y hY) h haB
        · exact Finset.disjoint_singleton_right.mpr (Finset.notMem_erase a B)
        · exact absurd rfl hXY
        · exact Disjoint.mono_left (Finset.erase_subset a B) (hdisj_er Y hY).symm
        · exact Finset.disjoint_singleton_right.mpr fun h =>
            Finset.disjoint_left.mp (hdisj_er X hX) h haB
        · exact Disjoint.mono_right (Finset.erase_subset a B) (hdisj_er X hX)
        · exact π.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase hX)
            (Finset.mem_of_mem_erase hY) hXY
      sup_parts := by
        ext k; simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_univ, iff_true, id_eq]
        by_cases hkB : k ∈ B
        · by_cases hka : k = a
          · exact ⟨B₁, Or.inl rfl, hka ▸ Finset.mem_singleton_self a⟩
          · exact ⟨B₂, Or.inr (Or.inl rfl), Finset.mem_erase.mpr ⟨hka, hkB⟩⟩
        · obtain ⟨C, hC, hkC⟩ := π.exists_mem (Finset.mem_univ k)
          exact ⟨C, Or.inr (Or.inr (Finset.mem_erase.mpr ⟨fun h => hkB (h ▸ hkC), hC⟩)), hkC⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_insert, not_or]
        exact ⟨(Finset.singleton_ne_empty a).symm, hB₂_ne.ne_empty.symm, fun h =>
          π.bot_notMem (Finset.mem_of_mem_erase h)⟩ }
  refine ⟨π', ?_, fun X hX => ?_⟩
  · have h1 : B₁ ∉ insert B₂ (π.parts.erase B) := by simp [hB₁₂, hB₁_not]
    simp only [π', Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hB₂_not,
      Finset.card_erase_of_mem hB]
    have : 1 ≤ π.parts.card := Finset.card_pos.mpr ⟨B, hB⟩; omega
  · simp only [π', Finset.mem_insert] at hX
    rcases hX with rfl | rfl | hX
    · exact ⟨B, hB, Finset.singleton_subset_iff.mpr haB⟩
    · exact ⟨B, hB, Finset.erase_subset a B⟩
    · exact ⟨X, Finset.mem_of_mem_erase hX, Finset.Subset.refl X⟩

/-- Any point $x \in K^n$ with at most $r \le n$ distinct coordinate values lies in an $r$-block
partition space $D_\pi$ (`main.tex:270-273`). -/
theorem exists_finpartition_of_card_image_le {K : Type*} {n r : ℕ} (x : Fin n → K)
    [DecidableEq K] (hcard : (Finset.univ.image x).card ≤ r) (hrn : r ≤ n) :
    ∃ π : Finpartition (Finset.univ : Finset (Fin n)),
      π.parts.card = r ∧ x ∈ partitionSpace K π := by
  let fib : K → Finset (Fin n) := fun c => Finset.univ.filter fun i => x i = c
  let π₀ : Finpartition (Finset.univ : Finset (Fin n)) :=
    { parts := (Finset.univ.image x).image fib
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
        simp only [Finset.mem_coe, Finset.mem_image] at hA hB
        obtain ⟨c₁, _, rfl⟩ := hA; obtain ⟨c₂, _, rfl⟩ := hB
        change Disjoint (fib c₁) (fib c₂); rw [Finset.disjoint_left]; intro i hi₁ hi₂
        exact hAB (by rw [(Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2])
      sup_parts := by
        ext i; simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, iff_true, id_eq]
        exact ⟨fib (x i), ⟨x i, ⟨i, trivial, rfl⟩, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
        rintro c ⟨i, _, rfl⟩ heq
        have hi : i ∈ fib (x i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
        rw [heq] at hi; exact Finset.notMem_empty i hi }
  have hπ₀_card : π₀.parts.card ≤ r := Finset.card_image_le.trans hcard
  have hxπ₀ : x ∈ partitionSpace K π₀ := mem_partitionSpace_iff.mpr fun B hB i hi j hj => by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hB
    rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
  have hstep : ∀ k : ℕ, ∀ π : Finpartition (Finset.univ : Finset (Fin n)),
      π.parts.card + k = r → x ∈ partitionSpace K π →
        ∃ π' : Finpartition (Finset.univ : Finset (Fin n)),
          π'.parts.card = r ∧ x ∈ partitionSpace K π' := fun k => by
    induction k with
    | zero => intro π hπ hxπ; exact ⟨π, by omega, hxπ⟩
    | succ k ih =>
      intro π hπ hxπ
      obtain ⟨π₁, hπ₁_card, hπ₁_sub⟩ := exists_finpartition_split π (by omega)
      refine ih π₁ (by omega) (mem_partitionSpace_iff.mpr fun B' hB' i hi j hj => ?_)
      obtain ⟨B, hB, hBB'⟩ := hπ₁_sub B' hB'
      exact mem_partitionSpace_iff.mp hxπ B hB i (hBB' hi) j (hBB' hj)
  exact hstep (r - π₀.parts.card) π₀ (by omega) hxπ₀

/-- The critical locus $C_1(e_d)$ is contained in the union of all $(d-1)$-block partition spaces
(`main.tex:270-273`). -/
theorem derivLocus_one_subset_iUnion_partitionSpace {K : Type*} [Field K] {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) :
    derivLocus K n d 1 ⊆
      ⋃ π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = d - 1},
        partitionSpace K π.1 := by
  classical
  intro x hx
  obtain ⟨π, hπr, hxπ⟩ := exists_finpartition_of_card_image_le x
    (card_image_le_of_mem_derivLocus_one hd hx) (by omega)
  exact Set.mem_iUnion.mpr ⟨⟨π, hπr⟩, hxπ⟩

/-- Lemma 2.1 dimension bound for $C_1(e_d)$ (`main.tex:260-261`): $\dim C_1(e_d) \le d - 1$. -/
theorem affineDim_derivLocus_one_le {K : Type*} [Field K] [Infinite K] {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) :
    affineDim (derivLocus K n d 1) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) :=
  affineDim_le_of_subset_iUnion_partitionSpace
    (derivLocus_one_subset_iUnion_partitionSpace hd hdn)

/-- Lemma 2.1 dimension bound for $Z_2(e_d)$ (`main.tex:260-261`): $\dim Z_2(e_d) \le d - 1$. -/
theorem affineDim_multLocus_two_le {K : Type*} [Field K] [Infinite K] {n d : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) :
    affineDim (multLocus K n d 2) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  exact ((Topology.IsEmbedding.inclusion
    (multLocus_subset_derivLocus K n d 1)).isInducing.topologicalKrullDim_le).trans
    (affineDim_derivLocus_one_le hd hdn)

/-! ### Generating-Function Algebra and Frobenius Congruence -/

/-- Generating function for subset elementary symmetric polynomials:
$e_k(v_S) = [T^k] \prod_{i \in S} (1 + v_i T)$. -/
theorem eval_esymmSubset_eq_coeff_prod {σ R : Type*} [CommRing R] (S : Finset σ) (v : σ → R)
    (k : ℕ) :
    MvPolynomial.eval v (esymmSubset R S k) =
      (∏ i ∈ S, (1 + Polynomial.C (v i) * Polynomial.X)).coeff k := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      rw [esymmSubset_eq_zero_of_card_lt R (show (∅ : Finset σ).card < k + 1 by simp), map_zero,
        Finset.prod_empty, Polynomial.coeff_one]
      simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    cases k with
    | zero =>
      simp only [esymmSubset_zero, map_one, Polynomial.mul_coeff_zero, Polynomial.coeff_add,
        AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_X_zero, mul_zero, add_zero, one_mul]
      simpa using ih 0
    | succ k =>
      rw [esymmSubset_insert R ha k, map_add, map_mul, MvPolynomial.eval_X, ih (k + 1), ih k,
        add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]

/-- Evaluating $e_k$ on a point of $D_\pi$ with block values $y : \pi \to K$ equals the $T^k$
coefficient of $\prod_{B \in \pi} (1 + y_B T)^{|B|}$ (`main.tex:293-296`). -/
theorem eval_esymm_on_partitionSpace_eq_coeff_prod {K : Type*} [CommRing K] {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} {x : Fin n → K}
    (y : π.parts → K) (hxy : ∀ B : π.parts, ∀ i ∈ B.1, x i = y B) (k : ℕ) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) K k) =
      (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ B.1.card).coeff k := by
  rw [← esymmSubset_univ, eval_esymmSubset_eq_coeff_prod]
  suffices hprod : ∏ i : Fin n, (1 + Polynomial.C (x i) * Polynomial.X) =
      ∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ B.1.card by rw [hprod]
  have huniv : (Finset.univ : Finset (Fin n)) = π.parts.biUnion id := by
    ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff]
    exact π.exists_mem (Finset.mem_univ i)
  conv_lhs => rw [huniv]
  rw [Finset.prod_biUnion (fun A hA B hB hAB => π.supIndep.pairwiseDisjoint hA hB hAB),
    ← Finset.prod_attach]
  refine Finset.prod_congr rfl fun B _ => ?_
  calc
    ∏ i ∈ B.1, (1 + Polynomial.C (x i) * Polynomial.X)
        = ∏ _i ∈ B.1, (1 + Polynomial.C (y B) * Polynomial.X) :=
      Finset.prod_congr rfl fun i hi => by rw [hxy B i hi]
    _ = (1 + Polynomial.C (y B) * Polynomial.X) ^ B.1.card := Finset.prod_const _

/-- Frobenius criterion in characteristic $p > 0$ (`main.tex:318-328`): the coefficients of
$T^1, \ldots, T^{h-1}$ in $(1 + T)^M$ vanish if and only if $P_-(h) \mid M$. -/
theorem one_add_X_pow_coeff_eq_zero_iff_charP {K : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {M h : ℕ} :
    (∀ k, 1 ≤ k → k < h → ((1 + Polynomial.X : Polynomial K) ^ M).coeff k = 0) ↔
      smallestPPowGe p h ∣ M := by
  have hp : p.Prime := Fact.out
  by_cases hM : M = 0
  · subst hM; simp only [pow_zero, dvd_zero, iff_true]
    intro k hk _; rw [Polynomial.coeff_one]; simp [show k ≠ 0 by omega]
  · let a := padicValNat p M; let b := M / p ^ a
    have hpa_dvd : p ^ a ∣ M := by
      dsimp only [a]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p M
    have hab : p ^ a * b = M := Nat.mul_div_cancel' hpa_dvd
    have ha_eq : a = multiplicity p M := by dsimp only [a]; exact Nat.padicValNat_def
    have hb_ndvd : ¬ p ∣ b := fun hpb => by
      have hmul : p ^ (a + 1) ∣ M := by rw [pow_succ, ← hab]; exact mul_dvd_mul_left (p ^ a) hpb
      rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one hM] at hmul; omega
    have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 => hM (by rw [← hab, hb0, mul_zero])
    have hexp : (1 + Polynomial.X : Polynomial K) ^ M =
        ∑ j ∈ Finset.range (b + 1),
          Polynomial.C ((b.choose j : ℕ) : K) * Polynomial.X ^ (j * p ^ a) := by
      rw [← hab, pow_mul, add_pow_char_pow, one_pow, add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, ← pow_mul, mul_comm (p ^ a) j, Polynomial.C_eq_natCast, mul_comm]
    have hcoeff_lt : ∀ k, 1 ≤ k → k < p ^ a →
        ((1 + Polynomial.X : Polynomial K) ^ M).coeff k = 0 := fun k hk1 hkp => by
      rw [hexp, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      have hne : k ≠ j * p ^ a := by
        cases j with
        | zero => simp; omega
        | succ j =>
          have : p ^ a ≤ (j + 1) * p ^ a := Nat.le_mul_of_pos_left _ (Nat.succ_pos j); omega
      simp [hne]
    have hcoeff_pa : ((1 + Polynomial.X : Polynomial K) ^ M).coeff (p ^ a) = (b : K) := by
      rw [hexp, Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
      · simp [Nat.choose_one_right]
      · intro j _ hj1; rw [Polynomial.coeff_C_mul_X_pow]
        have hne : p ^ a ≠ j * p ^ a := fun heq => hj1
          (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos a) (by simpa using heq)).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    constructor
    · intro hall
      have hle : h ≤ p ^ a := by
        by_contra hlt; push Not at hlt
        have h0 := hall (p ^ a) (Nat.one_le_pow a p hp.pos) hlt
        rw [hcoeff_pa] at h0; exact hb_ndvd ((CharP.cast_eq_zero_iff K p b).mp h0)
      rw [← smallestPPowGe_le_pow_iff hp.one_lt, smallestPPowGe_def] at hle
      rw [smallestPPowGe_def]
      exact (Nat.pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp hle)).trans hpa_dvd
    · intro hdvd k hk1 hkh
      rw [smallestPPowGe_def, Nat.pow_dvd_iff_le_multiplicity hp.ne_one hM] at hdvd
      have hle : h ≤ p ^ a := (le_smallestPPowGe hp.one_lt h).trans
        (by rw [smallestPPowGe_def]; exact Nat.pow_le_pow_right hp.pos (by omega))
      exact hcoeff_lt k hk1 (lt_of_lt_of_le hkh hle)

/-- Characteristic-zero counterpart (`main.tex:329-330`): for $h \ge 2$, the coefficients of
$T^1, \ldots, T^{h-1}$ in $(1 + T)^M$ vanish if and only if $M = 0$. -/
theorem one_add_X_pow_coeff_eq_zero_iff_charZero {K : Type*} [Field K] [CharZero K]
    {M h : ℕ} (hh : 2 ≤ h) :
    (∀ k, 1 ≤ k → k < h → ((1 + Polynomial.X : Polynomial K) ^ M).coeff k = 0) ↔ M = 0 := by
  constructor
  · intro hall
    have h1 := hall 1 le_rfl (by omega)
    rw [Polynomial.coeff_one_add_X_pow, Nat.choose_one_right] at h1
    exact Nat.cast_eq_zero.mp h1
  · rintro rfl k hk _
    rw [pow_zero, Polynomial.coeff_one]; simp [show k ≠ 0 by omega]

/-! ### Lemma 2.2: Partition Space Containment Criteria -/

private lemma natDegree_prod_one_add_C_mul_X_le {ι K : Type*} [CommRing K] (S : Finset ι)
    (f : ι → K) :
    (∏ b ∈ S, (1 + Polynomial.C (f b) * Polynomial.X)).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : (1 + Polynomial.C (f a) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma prod_C_sub_X_eq_rev_sum {ι K : Type*} [CommRing K] (S : Finset ι) (f : ι → K) :
    ∏ a ∈ S, (Polynomial.C (f a) - Polynomial.X) =
      ∑ j ∈ Finset.range (S.card + 1),
        Polynomial.C ((∏ a ∈ S, (1 + Polynomial.C (f a) * Polynomial.X)).coeff (S.card - j)) *
          (-Polynomial.X) ^ j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let R : Polynomial K := ∏ b ∈ s, (1 + Polynomial.C (f b) * Polynomial.X)
    have hRgt : R.coeff (s.card + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_prod_one_add_C_mul_X_le s f) (Nat.lt_succ_self s.card))
    rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    have hstep : (Polynomial.C (f a) - Polynomial.X) *
        ∑ j ∈ Finset.range (s.card + 1), Polynomial.C (R.coeff (s.card - j)) * (-Polynomial.X) ^ j =
        (∑ j ∈ Finset.range (s.card + 2),
          Polynomial.C (if j ≤ s.card then f a * R.coeff (s.card - j) else 0) * (-Polynomial.X) ^ j)
        + (∑ j ∈ Finset.range (s.card + 2),
          Polynomial.C (if j = 0 then 0 else R.coeff (s.card + 1 - j)) * (-Polynomial.X) ^ j) := by
      rw [sub_eq_add_neg, add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · symm; rw [Finset.sum_range_succ]
        simp only [Nat.not_le.mpr (Nat.lt_succ_self s.card), ↓reduceIte, map_zero, zero_mul,
          add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjs : j ≤ s.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [hjs, ↓reduceIte, map_mul, mul_assoc]
      · symm; rw [Finset.sum_range_succ']
        simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.succ_ne_zero, Nat.succ_sub_succ]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [hstep, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← add_mul, ← map_add]; congr 2
    rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    by_cases hj0 : j = 0
    · subst hj0; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, add_zero]
      rw [show (∏ x ∈ s, (1 + Polynomial.C (f x) * Polynomial.X)) = R from rfl, hRgt, zero_add,
        Polynomial.coeff_X_mul]
    · by_cases hjs : j ≤ s.card
      · simp only [hj0, hjs, ↓reduceIte]
        rw [show s.card + 1 - j = (s.card - j) + 1 by omega, Polynomial.coeff_X_mul, add_comm]
      · have hjeq : j = s.card + 1 := by have := Finset.mem_range.mp hj; omega
        subst hjeq
        simp only [Nat.not_le.mpr (Nat.lt_succ_self s.card), Nat.succ_ne_zero, ↓reduceIte,
          Nat.sub_self, zero_add, Polynomial.coeff_X_mul_zero, mul_zero, add_zero]
        rfl

private lemma coeff_prod_eq_zero_of_factors {ι K : Type*} [CommRing K] (S : Finset ι)
    (F : ι → Polynomial K) {h : ℕ}
    (h0 : ∀ i ∈ S, (F i).coeff 0 = 1)
    (hk : ∀ i ∈ S, ∀ k, 1 ≤ k → k < h → (F i).coeff k = 0) :
    (∏ i ∈ S, F i).coeff 0 = 1 ∧ ∀ k, 1 ≤ k → k < h → (∏ i ∈ S, F i).coeff k = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k hk1 _ => by
      rw [Finset.prod_empty, Polynomial.coeff_one]; simp [show k ≠ 0 by omega]⟩
  | @insert a s ha ih =>
    obtain ⟨hs0, hsk⟩ := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hk i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha]
    refine ⟨by rw [Polynomial.mul_coeff_zero, h0 a (Finset.mem_insert_self a s), hs0, mul_one],
      fun k hk1 hkh => ?_⟩
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum := Finset.mem_antidiagonal.mp hab
    by_cases ha' : ab.1 = 0
    · rw [hsk ab.2 (by omega) (by omega), mul_zero]
    · rw [hk a (Finset.mem_insert_self a s) ab.1 (by omega) (by omega), zero_mul]

private lemma prod_block_factor {K : Type*} [CommRing K] {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (y : π.parts → K) :
    (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ B.1.card) =
      (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X)) *
        (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun B _ => ?_
  have hpos : 1 ≤ B.1.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2)
  rw [← pow_succ', Nat.sub_add_cancel hpos]

/-- Generating-function criterion for $D_\pi \subseteq C_1(e_d)$ (`eq:blockcritical`,
`main.tex:307`). -/
theorem partitionSpace_subset_derivLocus_one_iff_genfun {K : Type*} [Field K] [Infinite K]
    {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1) :
    partitionSpace K π ⊆ derivLocus K n d 1 ↔
      ∀ y : π.parts → K, ∀ k, 1 ≤ k → k < d →
        (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)).coeff k = 0 := by
  let E : (π.parts → K) → Polynomial K := fun y =>
    ∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ B.1.card
  let R : (π.parts → K) → Polynomial K := fun y =>
    ∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X)
  let H : (π.parts → K) → Polynomial K := fun y =>
    ∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)
  have hERH : ∀ y, E y = R y * H y := fun y => prod_block_factor π y
  have hR0 : ∀ y, (R y).coeff 0 = 1 := fun y => by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp [R, Polynomial.eval_prod]
  have hH0 : ∀ y, (H y).coeff 0 = 1 := fun y => by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp [H, Polynomial.eval_prod]
  have hcard : (Finset.univ : Finset π.parts).card = d - 1 := by
    rw [Finset.card_univ, Fintype.card_coe, hπ]
  constructor
  · intro hsub
    have hinj : ∀ y : π.parts → K, Function.Injective y → ∀ k, 1 ≤ k → k < d →
        (H y).coeff k = 0 := by
      classical
      intro y hy
      let P : Polynomial K :=
        ∑ j ∈ Finset.range d, Polynomial.C ((E y).coeff (d - 1 - j)) * (-Polynomial.X) ^ j
      let Q : Polynomial K :=
        ∑ j ∈ Finset.range d, Polynomial.C ((R y).coeff (d - 1 - j)) * (-Polynomial.X) ^ j
      have hQeq : Q = ∏ B : π.parts, (Polynomial.C (y B) - Polynomial.X) := by
        have h := prod_C_sub_X_eq_rev_sum (Finset.univ : Finset π.parts) y
        rw [hcard, show d - 1 + 1 = d by omega] at h; exact h.symm
      have hPQ_coeff : ∀ k : ℕ, (P - Q).coeff k =
          if k < d then (-1 : K) ^ k * ((E y).coeff (d - 1 - k) - (R y).coeff (d - 1 - k))
          else 0 := fun k => by
        rw [Polynomial.coeff_sub, coeff_rev_sum, coeff_rev_sum]; split_ifs <;> ring
      have hPQ_zero : P - Q = 0 := by
        by_contra hne
        have hdeg : (P - Q).natDegree < d - 1 := by
          refine (Polynomial.natDegree_lt_iff_degree_lt hne).mpr
            ((Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk => ?_)
          rw [hPQ_coeff]
          by_cases hkd : k < d
          · have hkeq : k = d - 1 := by omega
            subst hkeq
            simp only [hkd, ↓reduceIte, Nat.sub_self, hERH, Polynomial.mul_coeff_zero, hR0, hH0,
              mul_one, sub_self, mul_zero]
          · simp [hkd]
        have hsub_roots : Finset.univ.image y ⊆ (P - Q).roots.toFinset := fun a ha => by
          obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp ha
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
            Polynomial.eval_sub]
          obtain ⟨i, hiB⟩ := π.nonempty_of_mem_parts B.2
          have hPi : P.eval (y B) = 0 := by
            have hi := mem_derivLocus_iff.mp (hsub (blockPoint_mem π y)) {i}
              (Finset.card_singleton i)
            rw [pderivFinset_singleton, pderiv_esymm_eq_sum, map_sum] at hi
            rw [← hi, Polynomial.eval_finsetSum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, eval_esymm_on_partitionSpace_eq_coeff_prod y
              (fun C m hm => by simp [partBlk_eq π hm])]
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_neg, Polynomial.eval_X, map_pow, map_neg, MvPolynomial.eval_X,
              partBlk_eq π hiB]
            ring
          have hQi : Q.eval (y B) = 0 := by
            rw [hQeq, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ B) (by simp)
          rw [hPi, hQi, sub_zero]
        have hle := (Finset.card_le_card hsub_roots).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (P - Q)))
        rw [Finset.card_image_of_injective _ hy, hcard] at hle; omega
      have hER : ∀ m < d, (E y).coeff m = (R y).coeff m := fun m hm => by
        have h0 := hPQ_coeff (d - 1 - m)
        rw [hPQ_zero, Polynomial.coeff_zero] at h0
        simp only [show d - 1 - m < d by omega, ↓reduceIte,
          show d - 1 - (d - 1 - m) = m by omega] at h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left
          (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk1 hkd
        have hEk := hER k hkd
        rw [hERH, Polynomial.coeff_mul] at hEk
        have hpair : ({(k, 0), (0, k)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal k := by
          intro ab hab; simp only [Finset.mem_insert, Finset.mem_singleton] at hab
          rcases hab with rfl | rfl <;> simp
        have hsum : ∑ ab ∈ Finset.antidiagonal k, (R y).coeff ab.1 * (H y).coeff ab.2 =
            (R y).coeff k + (H y).coeff k := by
          rw [← Finset.sum_subset hpair,
            Finset.sum_pair (by intro h; cases h; omega), hH0, hR0, mul_one, one_mul]
          intro ab hab hnot
          have hsum_ab := Finset.mem_antidiagonal.mp hab
          have hb1 : 1 ≤ ab.2 := by
            by_contra h0; apply hnot
            have hab_eq : ab = (k, 0) := Prod.ext (by omega) (by omega)
            rw [hab_eq]; exact Finset.mem_insert_self _ _
          have hbk : ab.2 < k := by
            by_contra hge; apply hnot
            have hab_eq : ab = (0, k) := Prod.ext (by omega) (by omega)
            rw [hab_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rw [ih ab.2 hbk hb1 (by omega), mul_zero]
        rw [hsum] at hEk
        simpa using hEk
    intro y k hk1 hkd
    let Hpoly : Polynomial (MvPolynomial π.parts K) :=
      ∏ B : π.parts, (1 + Polynomial.C (MvPolynomial.X B) * Polynomial.X) ^ (B.1.card - 1)
    let fk : MvPolynomial π.parts K := Hpoly.coeff k
    have hfk_eval : ∀ z : π.parts → K, MvPolynomial.aeval z fk = (H z).coeff k := fun z => by
      have hmap : Hpoly.map (MvPolynomial.eval z) = H z := by
        simp [Hpoly, H, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_add,
          Polynomial.map_mul, Polynomial.map_C]
      rw [← hmap, Polynomial.coeff_map, MvPolynomial.aeval_eq_eval]
    let Δ : MvPolynomial π.parts K :=
      ∏ p ∈ (Finset.univ : Finset π.parts).offDiag, (MvPolynomial.X p.1 - MvPolynomial.X p.2)
    have hΔ_ne : Δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp h0 => by
      have hev := congrArg (MvPolynomial.eval (Pi.single p.1 (1 : K))) h0
      simp [Pi.single_eq_same, Pi.single_eq_of_ne (Finset.mem_offDiag.mp hp).2.2.symm] at hev
    have hvan : fk * Δ ∈ MvPolynomial.vanishingIdeal K (Set.univ : Set (π.parts → K)) := by
      intro z _; rw [map_mul, hfk_eval]
      by_cases hz : Function.Injective z
      · rw [hinj z hz k hk1 hkd, zero_mul]
      · simp only [Function.Injective, not_forall] at hz
        obtain ⟨B₁, B₂, heq, hne⟩ := hz
        have hΔ0 : MvPolynomial.aeval z Δ = 0 := by
          rw [map_prod]
          refine Finset.prod_eq_zero (i := (B₁, B₂))
            (Finset.mem_offDiag.mpr ⟨Finset.mem_univ B₁, Finset.mem_univ B₂, hne⟩) (by simp [heq])
        rw [hΔ0, mul_zero]
    rw [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot] at hvan
    rw [← hfk_eval y, (mul_eq_zero.mp hvan).resolve_right hΔ_ne, map_zero]
  · intro hall x hx
    rw [mem_derivLocus_iff]; intro I hI
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
    rw [pderivFinset_singleton, pderiv_esymm_eq_sum, map_sum]
    let y : π.parts → K := fun B => x (partRep π B)
    have hxy : ∀ B : π.parts, ∀ j ∈ B.1, x j = y B := fun B j hj =>
      mem_partitionSpace_iff.mp hx B.1 B.2 j hj (partRep π B) (partRep_mem π B)
    have hER : ∀ m < d, (E y).coeff m = (R y).coeff m := fun m hm => by
      rw [hERH, Polynomial.coeff_mul, Finset.sum_eq_single (m, 0)]
      · rw [hH0, mul_one]
      · intro ab hab hne
        have hsum := Finset.mem_antidiagonal.mp hab
        have hb1 : 1 ≤ ab.2 := by by_contra h0; exact hne (Prod.ext (by omega) (by omega))
        rw [hall y ab.2 hb1 (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero m)) h
    have hsum : ∑ j ∈ Finset.range d,
        MvPolynomial.eval x ((-MvPolynomial.X i) ^ j * MvPolynomial.esymm (Fin n) K (d - 1 - j)) =
        (∏ B : π.parts, (Polynomial.C (y B) - Polynomial.X)).eval (x i) := by
      rw [prod_C_sub_X_eq_rev_sum, hcard, show d - 1 + 1 = d by omega, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, eval_esymm_on_partitionSpace_eq_coeff_prod y hxy,
        hER (d - 1 - j) (by have := Finset.mem_range.mp hj; omega)]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg,
        Polynomial.eval_X, map_pow, map_neg, MvPolynomial.eval_X]
      ring
    rw [hsum, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (partBlk π i)) ?_
    simp [hxy (partBlk π i) i (mem_partBlk π i)]

/-- Generating-function criterion for $D_\pi \subseteq Z_2(e_d)$ (`eq:blockzero`,
`main.tex:314`). -/
theorem partitionSpace_subset_multLocus_two_iff_genfun {K : Type*} [Field K] [Infinite K]
    {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1) :
    partitionSpace K π ⊆ multLocus K n d 2 ↔
      ∀ y : π.parts → K, ∀ k, 1 ≤ k → k ≤ d →
        (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)).coeff k = 0 := by
  have hRd : ∀ y : π.parts → K, (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X)).coeff d =
      0 := fun y => Polynomial.coeff_eq_zero_of_natDegree_lt <|
    lt_of_le_of_lt (natDegree_prod_one_add_C_mul_X_le Finset.univ y)
      (by rw [Finset.card_univ, Fintype.card_coe, hπ]; omega)
  have hEd : ∀ y : π.parts → K,
      (∀ k, 1 ≤ k → k < d →
        (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)).coeff k = 0) →
      (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ B.1.card).coeff d =
        (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)).coeff d := by
    intro y hHy
    rw [prod_block_factor π y, Polynomial.coeff_mul, Finset.sum_eq_single (0, d)]
    · rw [Polynomial.coeff_zero_eq_eval_zero]; simp [Polynomial.eval_prod]
    · intro ab hab hne
      have hsum := Finset.mem_antidiagonal.mp hab
      by_cases hb0 : ab.2 = 0
      · rw [show ab.1 = d by omega, hRd, zero_mul]
      · have hbd : ab.2 < d := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [hHy ab.2 (by omega) hbd, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) h
  have hmult_iff : ∀ x, x ∈ multLocus K n d 2 ↔
      x ∈ derivLocus K n d 1 ∧ MvPolynomial.eval x (MvPolynomial.esymm (Fin n) K d) = 0 := by
    intro x; rw [mem_multLocus_iff, mem_derivLocus_iff]
    refine ⟨fun h => ⟨fun I hI => h I (by omega), by simpa using h ∅ (by simp)⟩, ?_⟩
    rintro ⟨h1, h0⟩ I hI
    rcases (show I.card = 0 ∨ I.card = 1 by omega) with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, pderivFinset_empty]; exact h0
    · exact h1 I hc1
  constructor
  · intro hsub
    have hlt := (partitionSpace_subset_derivLocus_one_iff_genfun hd hπ).mp
      (hsub.trans (multLocus_subset_derivLocus K n d 1))
    intro y k hk1 hkd
    rcases lt_or_eq_of_le hkd with hlt_k | rfl
    · exact hlt y k hk1 hlt_k
    · have hed0 := ((hmult_iff _).mp (hsub (blockPoint_mem π y))).2
      rw [eval_esymm_on_partitionSpace_eq_coeff_prod y (fun B i hi => by rw [partBlk_eq π hi]),
        hEd y (hlt y)] at hed0
      exact hed0
  · intro hall
    have hsub1 := (partitionSpace_subset_derivLocus_one_iff_genfun hd hπ).mpr
      (fun y k hk1 hkd => hall y k hk1 (le_of_lt hkd))
    intro x hx; rw [hmult_iff]; refine ⟨hsub1 hx, ?_⟩
    let y : π.parts → K := fun B => x (partRep π B)
    have hxy : ∀ B : π.parts, ∀ i ∈ B.1, x i = y B := fun B i hi =>
      mem_partitionSpace_iff.mp hx B.1 B.2 i hi (partRep π B) (partRep_mem π B)
    rw [eval_esymm_on_partitionSpace_eq_coeff_prod y hxy,
      hEd y (fun k hk1 hkd => hall y k hk1 (le_of_lt hkd))]
    exact hall y d (by omega) le_rfl

private lemma genfun_iff_charP {K : Type*} [Field K] {p : ℕ} [CharP K p] [Fact p.Prime]
    {n h : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (∀ y : π.parts → K, ∀ k, 1 ≤ k → k < h →
        (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)).coeff k = 0) ↔
      ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGe p h] := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hall B hB
    let B₀ : π.parts := ⟨B, hB⟩
    let y : π.parts → K := Pi.single B₀ 1
    have hprod : ∏ C : π.parts, (1 + Polynomial.C (y C) * Polynomial.X) ^ (C.1.card - 1) =
        (1 + Polynomial.X) ^ (B.card - 1) := by
      rw [Finset.prod_eq_single B₀]
      · simp [y, B₀]
      · intro C _ hCB; simp [y, Pi.single_eq_of_ne hCB]
      · intro h; exact absurd (Finset.mem_univ B₀) h
    have hdvd := (one_add_X_pow_coeff_eq_zero_iff_charP (K := K) (p := p)).mp fun k hk1 hkh => by
      rw [← hprod]; exact hall y k hk1 hkh
    have hpos : 1 ≤ B.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hB)
    exact ((Nat.modEq_iff_dvd' hpos).mpr hdvd).symm
  · intro hmod y k hk1 hkh
    refine (coeff_prod_eq_zero_of_factors Finset.univ
      (fun B : π.parts => (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1))
      (fun B _ => by rw [Polynomial.coeff_zero_eq_eval_zero]; simp)
      (fun B _ m hm1 hmh => ?_)).2 k hk1 hkh
    have hpos : 1 ≤ B.1.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2)
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hpos).mp (hmod B.1 B.2).symm
    rw [hq, pow_mul, smallestPPowGe_def, add_pow_char_pow, one_pow, mul_pow, ← map_pow,
      add_comm, add_pow, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hterm : (Polynomial.C (y B ^ p ^ Nat.clog p h) * Polynomial.X ^ p ^ Nat.clog p h) ^ j *
        (1 : Polynomial K) ^ (q - j) * ((q.choose j : ℕ) : Polynomial K) =
        Polynomial.C ((y B ^ p ^ Nat.clog p h) ^ j * (q.choose j : K)) *
          Polynomial.X ^ (j * p ^ Nat.clog p h) := by
      rw [one_pow, mul_one, mul_pow, ← map_pow, ← pow_mul, mul_comm (p ^ Nat.clog p h) j,
        ← Polynomial.C_eq_natCast, map_mul]
      ring
    rw [hterm, Polynomial.coeff_C_mul_X_pow]
    have hne : m ≠ j * p ^ Nat.clog p h := by
      cases j with
      | zero => simp; omega
      | succ j =>
        have h1 : h ≤ p ^ Nat.clog p h := by
          rw [← smallestPPowGe_def]; exact le_smallestPPowGe hp.one_lt h
        have h2 : p ^ Nat.clog p h ≤ (j + 1) * p ^ Nat.clog p h :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
        omega
    simp [hne]

/-- Lemma 2.2 (`lem:block`, `main.tex:276-287`), critical locus in characteristic $p > 0$:
$D_\pi \subseteq C_1(e_d)$ iff every block size is congruent to $1$ modulo $P_-(d)$. -/
theorem partitionSpace_subset_derivLocus_one_iff_charP {K : Type*} [Field K] [Infinite K]
    {p : ℕ} [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1) :
    partitionSpace K π ⊆ derivLocus K n d 1 ↔
      ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGe p d] :=
  (partitionSpace_subset_derivLocus_one_iff_genfun hd hπ).trans (genfun_iff_charP π)

/-- Lemma 2.2 (`lem:block`, `main.tex:276-287`), multiplicity-two locus in characteristic $p > 0$:
$D_\pi \subseteq Z_2(e_d)$ iff every block size is congruent to $1$ modulo $P_+(d)$. -/
theorem partitionSpace_subset_multLocus_two_iff_charP {K : Type*} [Field K] [Infinite K]
    {p : ℕ} [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1) :
    partitionSpace K π ⊆ multLocus K n d 2 ↔
      ∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGt p d] := by
  have hp : p.Prime := Fact.out
  rw [partitionSpace_subset_multLocus_two_iff_genfun hd hπ,
    ← smallestPPowGe_succ hp.one_lt (by omega : 0 < d)]
  have heq : (∀ y : π.parts → K, ∀ k, 1 ≤ k → k ≤ d →
      (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)).coeff k = 0) ↔
      (∀ y : π.parts → K, ∀ k, 1 ≤ k → k < d + 1 →
      (∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1)).coeff k = 0) :=
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => by rw [Nat.lt_succ_iff]
  exact heq.trans (genfun_iff_charP π)

/-- Lemma 2.2 (`lem:block`, `main.tex:288-290`) in characteristic zero for $C_1(e_d)$:
$D_\pi \subseteq C_1(e_d)$ iff every block is a singleton. -/
theorem partitionSpace_subset_derivLocus_one_iff_charZero {K : Type*} [Field K] [CharZero K]
    {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1) :
    partitionSpace K π ⊆ derivLocus K n d 1 ↔ ∀ B ∈ π.parts, B.card = 1 := by
  rw [partitionSpace_subset_derivLocus_one_iff_genfun hd hπ]
  constructor
  · intro hall B hB
    let B₀ : π.parts := ⟨B, hB⟩
    let y : π.parts → K := Pi.single B₀ 1
    have hprod : ∏ C : π.parts, (1 + Polynomial.C (y C) * Polynomial.X) ^ (C.1.card - 1) =
        (1 + Polynomial.X) ^ (B.card - 1) := by
      rw [Finset.prod_eq_single B₀]
      · simp [y, B₀]
      · intro C _ hCB; simp [y, Pi.single_eq_of_ne hCB]
      · intro h; exact absurd (Finset.mem_univ B₀) h
    have hsub0 := (one_add_X_pow_coeff_eq_zero_iff_charZero (K := K) hd).mp fun k hk1 hkd => by
      rw [← hprod]; exact hall y k hk1 hkd
    have hpos : 1 ≤ B.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hB)
    omega
  · intro hones y k hk1 _
    have hprod : ∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1) = 1 :=
      Finset.prod_eq_one fun B _ => by rw [hones B.1 B.2]; simp
    rw [hprod, Polynomial.coeff_one]; simp [show k ≠ 0 by omega]

/-- Lemma 2.2 (`lem:block`, `main.tex:288-290`) in characteristic zero for $Z_2(e_d)$:
$D_\pi \subseteq Z_2(e_d)$ iff every block is a singleton. -/
theorem partitionSpace_subset_multLocus_two_iff_charZero {K : Type*} [Field K] [CharZero K]
    {n d : ℕ} (hd : 2 ≤ d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - 1) :
    partitionSpace K π ⊆ multLocus K n d 2 ↔ ∀ B ∈ π.parts, B.card = 1 := by
  refine ⟨fun hsub => (partitionSpace_subset_derivLocus_one_iff_charZero hd hπ).mp
    (hsub.trans (multLocus_subset_derivLocus K n d 1)), fun hones => ?_⟩
  rw [partitionSpace_subset_multLocus_two_iff_genfun hd hπ]
  intro y k hk1 _
  have hprod : ∏ B : π.parts, (1 + Polynomial.C (y B) * Polynomial.X) ^ (B.1.card - 1) = 1 :=
    Finset.prod_eq_one fun B _ => by rw [hones B.1 B.2]; simp
  rw [hprod, Polynomial.coeff_one]; simp [show k ≠ 0 by omega]

/-! ### Partition Existence and First-Order Dimension and Component Theorems -/

private lemma exists_finset_card {n k : ℕ} (hk : k ≤ n) :
    ∃ S : Finset (Fin n), S.card = k := by
  refine ⟨Finset.univ.filter fun i : Fin n => (i : ℕ) < k, ?_⟩
  have hbi : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k).card = (Finset.range k).card :=
    Finset.card_bij (fun i _ => (i : ℕ))
      (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [hbi, Finset.card_range]

/-- Partition existence (`main.tex:338-340`): there exists a partition of $[n]$ into $r$ blocks
of sizes congruent to $1$ modulo $P$ iff $P \mid n - r$. -/
theorem exists_finpartition_modEq_one_iff {n r P : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (∃ π : Finpartition (Finset.univ : Finset (Fin n)),
      π.parts.card = r ∧ ∀ B ∈ π.parts, B.card ≡ 1 [MOD P]) ↔ P ∣ (n - r) := by
  constructor
  · rintro ⟨π, hπr, hmod⟩
    have hsum_sub : ∑ B ∈ π.parts, (B.card - 1) = n - r := by
      have hadd : (∑ B ∈ π.parts, (B.card - 1)) + ∑ _B ∈ π.parts, 1 = ∑ B ∈ π.parts, B.card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hpos : 1 ≤ B.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hB)
        omega
      rw [Finset.sum_const, smul_eq_mul, mul_one, π.sum_card_parts, Finset.card_univ,
        Fintype.card_fin, hπr] at hadd
      omega
    rw [← hsum_sub]
    refine Finset.dvd_sum fun B hB => ?_
    have hpos : 1 ≤ B.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hB)
    exact (Nat.modEq_iff_dvd' hpos).mp (hmod B hB).symm
  · intro hdvd
    obtain ⟨S, hScard⟩ := exists_finset_card (n := n) (k := r - 1) (by omega)
    have hScompl_card : Sᶜ.card = (n - r) + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
    have hSne : Sᶜ ∉ S.image (fun i => ({i} : Finset (Fin n))) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro i hi heq
      exact (Finset.mem_compl.mp (heq ▸ Finset.mem_singleton_self i)) hi
    let π : Finpartition (Finset.univ : Finset (Fin n)) :=
      { parts := insert Sᶜ (S.image fun i => ({i} : Finset (Fin n)))
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hA hB
          change Disjoint A B
          rcases hA with rfl | ⟨i, hi, rfl⟩ <;> rcases hB with rfl | ⟨j, hj, rfl⟩
          · exact absurd rfl hAB
          · rw [Finset.disjoint_singleton_right]; simpa using hj
          · rw [Finset.disjoint_singleton_left]; simpa using hi
          · rw [Finset.disjoint_singleton]; exact fun hij => hAB (by rw [hij])
        sup_parts := by
          ext k; simp only [Finset.mem_sup, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            iff_true, id_eq]
          by_cases hk : k ∈ S
          · exact ⟨{k}, Or.inr ⟨k, hk, rfl⟩, Finset.mem_singleton_self k⟩
          · exact ⟨Sᶜ, Or.inl rfl, Finset.mem_compl.mpr hk⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_image, not_or, not_exists,
            not_and]
          exact ⟨fun h => by rw [← h] at hScompl_card; simp at hScompl_card,
            fun i _ h => Finset.singleton_ne_empty i h⟩ }
    refine ⟨π, ?_, fun B hB => ?_⟩
    · simp only [π, Finset.card_insert_of_notMem hSne,
        Finset.card_image_of_injective _ Finset.singleton_injective, hScard]; omega
    · simp only [π, Finset.mem_insert, Finset.mem_image] at hB
      rcases hB with rfl | ⟨i, _, rfl⟩
      · rw [hScompl_card]
        exact ((Nat.modEq_iff_dvd' (by omega)).mpr (by simpa using hdvd)).symm
      · simp only [Finset.card_singleton]; exact Nat.ModEq.refl 1

/-- First-order case ($q = 1$) of Theorem 1.1 and Corollary 1.2 in characteristic $p > 0$
(`main.tex:137, 152, 340-342`): $\dim C_1(e_d) = d - 1$ iff $P_-(d) \mid L$, else $d - 2$. -/
theorem affineDim_derivLocus_one_charP {K : Type*} [Field K] [Infinite K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    affineDim (derivLocus K n d 1) =
      if smallestPPowGe p d ∣ paramL n d then ((d - 1 : ℕ) : WithBot ℕ∞)
      else ((d - 2 : ℕ) : WithBot ℕ∞) := by
  classical
  have hd2 : d - 1 - 1 = d - 2 := by omega
  obtain ⟨S, hScard⟩ := exists_finset_card (n := n) (k := d - 2) (by omega)
  have hdim := affineDim_eq_of_subset_iUnion_partitionSpace (K := K) (r := d - 1) (by omega)
    (isClosed_derivLocus n d 1) (derivLocus_one_subset_iUnion_partitionSpace (by omega) hdn)
    ⟨S, by omega, coordSubspace_subset_derivLocus (by omega)⟩
  have hiff : (∃ π : Finpartition (Finset.univ : Finset (Fin n)),
      π.parts.card = d - 1 ∧ partitionSpace K π ⊆ derivLocus K n d 1) ↔
      smallestPPowGe p d ∣ paramL n d := by
    have hL : paramL n d = n - (d - 1) := by rw [paramL_def]; omega
    rw [hL, ← exists_finpartition_modEq_one_iff (by omega) (by omega)]
    exact exists_congr fun π => and_congr_right fun hπ =>
      partitionSpace_subset_derivLocus_one_iff_charP hd hπ
  rw [hdim, hd2]
  by_cases h : smallestPPowGe p d ∣ paramL n d
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-- First-order case ($s = 2$) of Theorem 1.1 and Corollary 1.2 in characteristic $p > 0$
(`main.tex:138, 154, 340-342`): $\dim Z_2(e_d) = d - 1$ iff $P_+(d) \mid L$, else $d - 2$. -/
theorem affineDim_multLocus_two_charP {K : Type*} [Field K] [Infinite K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    affineDim (multLocus K n d 2) =
      if smallestPPowGt p d ∣ paramL n d then ((d - 1 : ℕ) : WithBot ℕ∞)
      else ((d - 2 : ℕ) : WithBot ℕ∞) := by
  classical
  have hd2 : d - 1 - 1 = d - 2 := by omega
  obtain ⟨S, hScard⟩ := exists_finset_card (n := n) (k := d - 2) (by omega)
  have hcov : multLocus K n d 2 ⊆
      ⋃ π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = d - 1},
        partitionSpace K π.1 :=
    (multLocus_subset_derivLocus K n d 1).trans
      (derivLocus_one_subset_iUnion_partitionSpace (by omega) hdn)
  have hdim := affineDim_eq_of_subset_iUnion_partitionSpace (K := K) (r := d - 1) (by omega)
    (isClosed_multLocus n d 2) hcov ⟨S, by omega, coordSubspace_subset_multLocus (by omega)⟩
  have hiff : (∃ π : Finpartition (Finset.univ : Finset (Fin n)),
      π.parts.card = d - 1 ∧ partitionSpace K π ⊆ multLocus K n d 2) ↔
      smallestPPowGt p d ∣ paramL n d := by
    have hL : paramL n d = n - (d - 1) := by rw [paramL_def]; omega
    rw [hL, ← exists_finpartition_modEq_one_iff (by omega) (by omega)]
    exact exists_congr fun π => and_congr_right fun hπ =>
      partitionSpace_subset_multLocus_two_iff_charP hd hπ
  rw [hdim, hd2]
  by_cases h : smallestPPowGt p d ∣ paramL n d
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-- First-order case ($q = 1$) of Theorem 1.1 in characteristic zero (`main.tex:140, 342-344`):
$\dim C_1(e_d) = d - 2$. -/
theorem affineDim_derivLocus_one_charZero {K : Type*} [Field K] [CharZero K]
    {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    affineDim (derivLocus K n d 1) = ((d - 2 : ℕ) : WithBot ℕ∞) := by
  classical
  have hd2 : d - 1 - 1 = d - 2 := by omega
  obtain ⟨S, hScard⟩ := exists_finset_card (n := n) (k := d - 2) (by omega)
  have hdim := affineDim_eq_of_subset_iUnion_partitionSpace (K := K) (r := d - 1) (by omega)
    (isClosed_derivLocus n d 1) (derivLocus_one_subset_iUnion_partitionSpace (by omega) hdn)
    ⟨S, by omega, coordSubspace_subset_derivLocus (by omega)⟩
  have hno : ¬ ∃ π : Finpartition (Finset.univ : Finset (Fin n)),
      π.parts.card = d - 1 ∧ partitionSpace K π ⊆ derivLocus K n d 1 := by
    rintro ⟨π, hπr, hπsub⟩
    have hones := (partitionSpace_subset_derivLocus_one_iff_charZero hd hπr).mp hπsub
    have hsum : ∑ B ∈ π.parts, B.card = ∑ _B ∈ π.parts, 1 := Finset.sum_congr rfl hones
    rw [π.sum_card_parts, Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul,
      mul_one, hπr] at hsum; omega
  rw [hdim, hd2]; simp only [hno, ↓reduceIte]

/-- First-order case ($s = 2$) of Theorem 1.1 in characteristic zero (`main.tex:140, 342-344`):
$\dim Z_2(e_d) = d - 2$. -/
theorem affineDim_multLocus_two_charZero {K : Type*} [Field K] [CharZero K]
    {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    affineDim (multLocus K n d 2) = ((d - 2 : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  obtain ⟨S, hScard⟩ := exists_finset_card (n := n) (k := d - 2) (by omega)
  refine le_antisymm ?_ ?_
  · exact ((Topology.IsEmbedding.inclusion
      (multLocus_subset_derivLocus K n d 1)).isInducing.topologicalKrullDim_le).trans_eq
      (affineDim_derivLocus_one_charZero hd hdn)
  · have hge := (Topology.IsEmbedding.inclusion
      (coordSubspace_subset_multLocus (K := K) (n := n) (d := d) (q := 1) (S := S)
        (by omega))).isInducing.topologicalKrullDim_le
    change affineDim (coordSubspace K S) ≤ affineDim (multLocus K n d 2) at hge
    rwa [affineDim_coordSubspace, hScard] at hge

/-- Theorem 1.3(1) (`thm:components`, `main.tex:178-182, 341-342`) for $C_1(e_d)$: the
$(d-1)$-dimensional irreducible components of $C_1(e_d)$ are precisely the partition spaces with
$d - 1$ blocks of sizes $\equiv 1 \pmod{P_-(d)}$. -/
theorem mem_extremalComponents_derivLocus_one_iff_charP {K : Type*} [Field K] [Infinite K]
    {p : ℕ} [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n)
    {T : Set (Fin n → K)} :
    (T ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (derivLocus K n d 1) ∧
        affineDim T = ((d - 1 : ℕ) : WithBot ℕ∞)) ↔
      ∃ π : Finpartition (Finset.univ : Finset (Fin n)),
        π.parts.card = d - 1 ∧
          (∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGe p d]) ∧
          T = partitionSpace K π := by
  rw [mem_extremalComponents_iff_of_subset_iUnion_partitionSpace
    (isClosed_derivLocus n d 1) (derivLocus_one_subset_iUnion_partitionSpace (by omega) hdn)]
  exact exists_congr fun π => and_congr_right fun hπ =>
    and_congr_left fun _ => partitionSpace_subset_derivLocus_one_iff_charP hd hπ

/-- Theorem 1.3(1) (`thm:components`, `main.tex:178-182, 341-342`) for $Z_2(e_d)$: the
$(d-1)$-dimensional irreducible components of $Z_2(e_d)$ are precisely the partition spaces with
$d - 1$ blocks of sizes $\equiv 1 \pmod{P_+(d)}$. -/
theorem mem_extremalComponents_multLocus_two_iff_charP {K : Type*} [Field K] [Infinite K]
    {p : ℕ} [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n)
    {T : Set (Fin n → K)} :
    (T ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (multLocus K n d 2) ∧
        affineDim T = ((d - 1 : ℕ) : WithBot ℕ∞)) ↔
      ∃ π : Finpartition (Finset.univ : Finset (Fin n)),
        π.parts.card = d - 1 ∧
          (∀ B ∈ π.parts, B.card ≡ 1 [MOD smallestPPowGt p d]) ∧
          T = partitionSpace K π := by
  have hcov : multLocus K n d 2 ⊆
      ⋃ π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = d - 1},
        partitionSpace K π.1 :=
    (multLocus_subset_derivLocus K n d 1).trans
      (derivLocus_one_subset_iUnion_partitionSpace (by omega) hdn)
  rw [mem_extremalComponents_iff_of_subset_iUnion_partitionSpace (isClosed_multLocus n d 2) hcov]
  exact exists_congr fun π => and_congr_right fun hπ =>
    and_congr_left fun _ => partitionSpace_subset_multLocus_two_iff_charP hd hπ

end Papers.arxiv_2610_00259
