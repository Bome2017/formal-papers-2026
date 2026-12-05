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
import Papers.arxiv_2610_00259.FirstOrder
import Papers.arxiv_2610_00259.PartitionDim

/-!
# Higher Derivative and Multiplicity Loci (Section 3, Theorem 1.1, Corollary 1.2)

This module formalizes Section 3, Theorem 1.1 (`thm:dimensions`), and Corollary 1.2
(`cor:criterion`) of Ying Xie, *Derivative and multiplicity loci of elementary symmetric
polynomials in positive characteristic* (`arXiv:2610.00259`, `main.tex:129-166, 346-444`):

- Part A: Distinct coordinate bound for $C_q(e_d)$ ($2 \le q < d$) and finite partition-space
  covers of $C_q(e_d)$ and $Z_s(e_d)$.
- Part B: The capacity transfer argument, Lemma 3.1 (`lem:oneblock`, equation `eq:removal`),
  the characteristic-zero nonexistence of $r$-block partition spaces in $C_q(e_d)$, and the
  extremal component description for $C_q(e_d)$.
- Part C: The characteristic-$p$ binomial step $\binom{L+R-r}{R} \equiv L/R \pmod p$, the
  higher-multiplicity partition criterion for $Z_{q+1}(e_d)$, and its extremal components.
- Part D: Exact dimensions of $C_q(e_d)$ and $Z_s(e_d)$ in positive and zero characteristic
  (Theorem 1.1, `eq:Cdim` and `eq:Zdim`) and the order-two criterion (Corollary 1.2).
-/

public section

namespace Papers.arxiv_2610_00259

open MvPolynomial TopologicalSpace

private lemma exists_finset_card {n k : ℕ} (hk : k ≤ n) : ∃ S : Finset (Fin n), S.card = k :=
  let ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa)
  ⟨S, hS⟩

private lemma ne_univ_of_card_lt {n : ℕ} {S : Finset (Fin n)} (h : S.card < n) :
    S ≠ Finset.univ := fun heq => by
  have := congrArg Finset.card heq; rw [Finset.card_univ, Fintype.card_fin] at this; omega

private lemma sum_card_sub_one {n r : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = r) :
    ∑ B : π.parts, (B.1.card - 1) = n - r := by
  have hadd : (∑ B : π.parts, (B.1.card - 1)) + ∑ _B : π.parts, 1 = ∑ B : π.parts, B.1.card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun B _ => by
      have := Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2); omega
  have htot : ∑ B : π.parts, B.1.card = n := by
    rw [Finset.sum_coe_sort π.parts Finset.card, π.sum_card_parts, Finset.card_univ,
      Fintype.card_fin]
  rw [htot, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hπ, smul_eq_mul, mul_one] at hadd
  omega

private lemma natDegree_one_add_C_mul_X_le {K : Type*} [CommRing K] (c : K) :
    (1 + Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))

private lemma natDegree_prod_one_add_C_mul_X_le {ι K : Type*} [CommRing K] (S : Finset ι)
    (f : ι → K) : (∏ b ∈ S, (1 + Polynomial.C (f b) * Polynomial.X)).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_one_add_C_mul_X_le (f a)) ih |>.trans (by omega))

/-! ## Part A: Distinct Coordinate Bound for Higher Derivative Loci -/

private lemma eval_pderiv_esymm_reindex {K : Type*} [CommRing K] {n d q m : ℕ}
    (hq : 1 ≤ q) (hqd : q < d) {B : Finset (Fin n)} (hB : B.card = q - 1)
    (e : Fin m ≃ {i : Fin n // i ∈ Bᶜ}) (x : Fin n → K) (j : Fin m) :
    MvPolynomial.eval (fun a => x (e a).1)
        (pderivFinset {j} (MvPolynomial.esymm (Fin m) K (d - q + 1))) =
      MvPolynomial.eval x (pderivFinset (insert (e j).1 B) (MvPolynomial.esymm (Fin n) K d)) := by
  have hins : (insert (e j).1 B).card = q := by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp (e j).2), hB]; omega
  rw [pderivFinset_esymm_of_le (by simp : ({j} : Finset (Fin m)).card ≤ d - q + 1),
    pderivFinset_esymm_of_le (by omega : (insert (e j).1 B).card ≤ d), Finset.card_singleton,
    Nat.add_sub_cancel, hins, eval_esymmSubset_eq_coeff_prod, eval_esymmSubset_eq_coeff_prod]
  suffices hprod : ∏ a ∈ ({j}ᶜ : Finset (Fin m)), (1 + Polynomial.C (x (e a).1) * Polynomial.X) =
      ∏ i ∈ (insert (e j).1 B)ᶜ, (1 + Polynomial.C (x i) * Polynomial.X) by rw [hprod]
  refine Finset.prod_bij (fun a _ => (e a).1) ?_ (fun _ _ _ _ h => e.injective (Subtype.ext h))
    ?_ (fun _ _ => rfl)
  · intro a ha
    simpa using ha
  · intro i hi
    have hi' : i ≠ (e j).1 ∧ i ∉ B := by simpa using hi
    refine ⟨e.symm ⟨i, Finset.mem_compl.mpr hi'.2⟩, ?_, by simp⟩
    simp only [Finset.mem_compl, Finset.mem_singleton]
    exact fun heq => hi'.1 (by simpa using congrArg (fun a => (e a).1) heq)

/-- Distinct coordinate bound (`main.tex:348-354`): for $2 \le q < d \le n$, every point of
$C_q(e_d)$ has at most $d - q$ distinct coordinate values. -/
theorem card_image_le_of_mem_derivLocus {K : Type*} [Field K] [DecidableEq K] {n d q : ℕ}
    (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n) {x : Fin n → K} (hx : x ∈ derivLocus K n d q) :
    (Finset.univ.image x).card ≤ d - q := by
  by_contra hlt; push Not at hlt
  obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq
    (by omega : d - q + 1 ≤ (Finset.univ.image x).card)
  have hex : ∀ v ∈ V, ∃ i : Fin n, x i = v := fun v hv =>
    let ⟨i, _, hi⟩ := Finset.mem_image.mp (hVsub hv); ⟨i, hi⟩
  let A : Finset (Fin n) := V.attach.image fun v => (hex v.1 v.2).choose
  have hA_inj : Function.Injective (fun v : {v // v ∈ V} => (hex v.1 v.2).choose) := fun v₁ v₂ h =>
    Subtype.ext (by
      dsimp only at h; rw [← (hex v₁.1 v₁.2).choose_spec, ← (hex v₂.1 v₂.2).choose_spec, h])
  have hAcard : A.card = d - q + 1 := by
    rw [Finset.card_image_of_injective _ hA_inj, Finset.card_attach, hVcard]
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_compl, Fintype.card_fin, hAcard]; omega : q - 1 ≤ Aᶜ.card)
  let e : Fin Bᶜ.card ≃ {i : Fin n // i ∈ Bᶜ} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Bᶜ)).symm
  let x' : Fin Bᶜ.card → K := fun j => x (e j).1
  have hx' : x' ∈ derivLocus K Bᶜ.card (d - q + 1) 1 := mem_derivLocus_iff.mpr fun I hI => by
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hI
    rw [eval_pderiv_esymm_reindex (by omega) hqd hBcard e x j]
    exact mem_derivLocus_iff.mp hx _
      (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp (e j).2), hBcard]; omega)
  have hle := card_image_le_of_mem_derivLocus_one (by omega : 1 ≤ d - q + 1) hx'
  have hV_sub_img : V ⊆ Finset.univ.image x' := fun v hv =>
    Finset.mem_image.mpr ⟨e.symm ⟨(hex v hv).choose, Finset.mem_compl.mpr fun haB =>
      (Finset.mem_compl.mp (hBsub haB))
        (Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩)⟩,
      Finset.mem_univ _, by simp [x', (hex v hv).choose_spec]⟩
  have := Finset.card_le_card hV_sub_img; omega

/-- Finite partition-space cover of $C_q(e_d)$ (`main.tex:270-273, 356-357`): for $1 \le q < d
\le n$, $C_q(e_d)$ is contained in the union of all $(d - q)$-block partition spaces. -/
theorem derivLocus_subset_iUnion_partitionSpace {K : Type*} [Field K] {n d q : ℕ}
    (hq : 1 ≤ q) (hqd : q < d) (hdn : d ≤ n) :
    derivLocus K n d q ⊆
      ⋃ π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = d - q},
        partitionSpace K π.1 := by
  classical
  by_cases hq1 : q = 1
  · subst hq1; exact derivLocus_one_subset_iUnion_partitionSpace (by omega) hdn
  · intro x hx
    obtain ⟨π, hπr, hxπ⟩ := exists_finpartition_of_card_image_le x
      (card_image_le_of_mem_derivLocus (by omega) hqd hdn hx) (by omega)
    exact Set.mem_iUnion.mpr ⟨⟨π, hπr⟩, hxπ⟩

/-- Finite partition-space cover of $Z_s(e_d)$ (`main.tex:356-357`): for $2 \le s \le d \le n$,
$Z_s(e_d)$ is contained in the union of all $(d - s + 1)$-block partition spaces. -/
theorem multLocus_subset_iUnion_partitionSpace {K : Type*} [Field K] {n d s : ℕ}
    (hs : 2 ≤ s) (hsd : s ≤ d) (hdn : d ≤ n) :
    multLocus K n d s ⊆
      ⋃ π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = d - s + 1},
        partitionSpace K π.1 := by
  have hsub : multLocus K n d s ⊆ derivLocus K n d (s - 1) := by
    have hs1 : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hs1]
    exact multLocus_subset_derivLocus K n d (s - 1)
  have hcov := derivLocus_subset_iUnion_partitionSpace (K := K) (n := n) (d := d) (q := s - 1)
    (by omega) (by omega) hdn
  rw [show d - (s - 1) = d - s + 1 by omega] at hcov
  exact hsub.trans hcov

/-! ## Part B: Capacity Transfer and Lemma 3.1 (`lem:oneblock`) -/

private lemma exists_feasible_allocation {ι : Type*} (c : ι → ℕ)
    (S : Finset ι) {t : ℕ} (ht : t ≤ ∑ i ∈ S, c i) :
    ∃ b : ι → ℕ, (∀ i, b i ≤ c i) ∧ (∀ i ∉ S, b i = 0) ∧ ∑ i ∈ S, b i = t := by
  classical
  induction S using Finset.induction_on generalizing t with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero] at ht
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl, by simp [ht]⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at ht
    let k := min t (c a)
    obtain ⟨b', hb'_le, hb'_out, hb'_sum⟩ := ih (t := t - k) (by omega)
    refine ⟨fun i => if i = a then k else b' i, fun i => ?_, fun i hi => ?_, ?_⟩
    · dsimp only; split_ifs with h
      · subst h; exact Nat.min_le_right t (c i)
      · exact hb'_le i
    · have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
      simp [hia, hb'_out i fun h => hi (Finset.mem_insert_of_mem h)]
    · rw [Finset.sum_insert ha, ite_eq_left_iff.mpr fun h => absurd rfl h]
      have hrest : ∑ i ∈ s, (if i = a then k else b' i) = ∑ i ∈ s, b' i :=
        Finset.sum_congr rfl fun i hi => by have : i ≠ a := fun h => ha (h ▸ hi); simp [this]
      rw [hrest, hb'_sum]; omega

/-- Capacity transfer lemma (`main.tex:379-386`): if $1 \le t < \sum_i c_i$, $P \ge 2$, and every
feasible vector $b \le c$ with $\sum_i b_i = t$ satisfies $P \mid (c_i - b_i)$ for all $i$, then
a unique index $i_0$ has positive capacity, with $c_{i_0} = \sum_i c_i$ and
$P \mid (c_{i_0} - t)$. -/
theorem capacity_transfer_unique_pos {ι : Type*} [Fintype ι]
    {c : ι → ℕ} {t P : ℕ} (ht1 : 1 ≤ t) (ht_lt : t < ∑ i, c i) (hP : 2 ≤ P)
    (hdiv : ∀ b : ι → ℕ, (∀ i, b i ≤ c i) → (∑ i, b i = t) → ∀ i, P ∣ (c i - b i)) :
    ∃ i₀ : ι, (∀ i, i ≠ i₀ → c i = 0) ∧ c i₀ = ∑ i, c i ∧ P ∣ (c i₀ - t) := by
  classical
  obtain ⟨b, hb_le, _, hb_sum⟩ := exists_feasible_allocation c Finset.univ (le_of_lt ht_lt)
  have ⟨j₁, hj₁⟩ : ∃ j₁ : ι, 0 < b j₁ := by
    by_contra h0; push Not at h0
    have : ∑ i, b i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h0 i); omega
  have ⟨j₂, hj₂⟩ : ∃ j₂ : ι, b j₂ < c j₂ := by
    by_contra h0; push Not at h0
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h0 i; omega
  have hno : ∀ a d : ι, 0 < b a → b d < c d → a = d := fun a d hba hbd => by
    by_contra had
    let b' : ι → ℕ := fun i => if i = a then b a - 1 else if i = d then b d + 1 else b i
    have hb'_le : ∀ i, b' i ≤ c i := fun i => by
      dsimp only [b']; split_ifs with h1 h2
      · subst h1; exact (Nat.sub_le _ _).trans (hb_le i)
      · subst h2; omega
      · exact hb_le i
    have hb'_sum : ∑ i, b' i = t := by
      have hs2 := Finset.sum_add_sum_compl ({a, d} : Finset ι) b'
      have hs3 := Finset.sum_add_sum_compl ({a, d} : Finset ι) b
      have hcompl : ∑ i ∈ ({a, d} : Finset ι)ᶜ, b' i = ∑ i ∈ ({a, d} : Finset ι)ᶜ, b i :=
        Finset.sum_congr rfl fun i hi => by
          have hni : i ≠ a ∧ i ≠ d := by simpa [not_or] using Finset.mem_compl.mp hi
          simp [b', hni.1, hni.2]
      rw [Finset.sum_pair had] at hs2 hs3
      rw [show b' a = b a - 1 by simp [b'], show b' d = b d + 1 by simp [b', Ne.symm had],
        hcompl] at hs2; omega
    have h2 := hdiv b' hb'_le hb'_sum a
    rw [show b' a = b a - 1 by simp [b'],
      show c a - (b a - 1) = (c a - b a) + 1 by have := hb_le a; omega] at h2
    have := Nat.le_of_dvd Nat.zero_lt_one ((Nat.dvd_add_right (hdiv b hb_le hb_sum a)).mp h2)
    omega
  have hj12 : j₁ = j₂ := hno j₁ j₂ hj₁ hj₂
  have hzero : ∀ i, i ≠ j₁ → c i = 0 := fun i hi => by
    have hbi0 : b i = 0 := by
      by_contra hne; exact hi ((hno i j₂ (Nat.pos_of_ne_zero hne) hj₂).trans hj12.symm)
    have hge : c i ≤ b i := by by_contra hlt; push Not at hlt; exact hi (hno j₁ i hj₁ hlt).symm
    omega
  have hcsum : c j₁ = ∑ i, c i := by
    rw [Finset.sum_eq_single j₁ (fun i _ hi => hzero i hi) (fun h => absurd (Finset.mem_univ j₁) h)]
  have hbsum : b j₁ = t := by
    rw [← hb_sum, Finset.sum_eq_single j₁
      (fun i _ hi => by have := hb_le i; have := hzero i hi; omega)
      (fun h => absurd (Finset.mem_univ j₁) h)]
  exact ⟨j₁, hzero, hcsum, hbsum ▸ hdiv b hb_le hb_sum j₁⟩

/-- Equivalence between `singleLargeBlockSpace` shape and block-size shape `(n - r + 1, 1, ..., 1)`
for an $r$-block partition of $[n]$ with $1 \le r < n$. -/
theorem exists_singleLargeBlockSpace_iff_blocks (K : Type*) [Field K] {n r : ℕ}
    (hr : 1 ≤ r) (hrn : r < n)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = r) :
    (∃ S : Finset (Fin n), S.card = r - 1 ∧ partitionSpace K π = singleLargeBlockSpace K S) ↔
      ∃ B₀ ∈ π.parts, B₀.card = n - r + 1 ∧ ∀ B ∈ π.parts, B ≠ B₀ → B.card = 1 := by
  constructor
  · rintro ⟨S, hScard, hπS⟩
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp
      (by rw [Finset.card_compl, Fintype.card_fin, hScard]; omega : 0 < Sᶜ.card)
    let B₀ := π.part i₀
    have hB₀_mem : B₀ ∈ π.parts := π.part_mem.mpr (Finset.mem_univ i₀)
    have hi₀B₀ : i₀ ∈ B₀ := π.mem_part_self.mpr (Finset.mem_univ i₀)
    have hsingle : ∀ a ∈ S, Pi.single a (1 : K) ∈ partitionSpace K π := fun a haS => by
      rw [hπS, mem_singleLargeBlockSpace_iff]; intro u hu v hv
      rw [Pi.single_eq_of_ne (fun h : u = a => hu (h ▸ haS)),
        Pi.single_eq_of_ne (fun h : v = a => hv (h ▸ haS))]
    have hB₀_eq : B₀ = Sᶜ := by
      ext j; refine ⟨fun hjB₀ => Finset.mem_compl.mpr fun hjS => ?_, fun hjSc => ?_⟩
      · have heq := mem_partitionSpace_iff.mp (hsingle j hjS) B₀ hB₀_mem j hjB₀ i₀ hi₀B₀
        have hij : i₀ ≠ j := fun h => (Finset.mem_compl.mp hi₀) (h ▸ hjS)
        simp [Pi.single_eq_of_ne hij] at heq
      · let x : Fin n → K := fun k => if k ∈ B₀ then 1 else 0
        have hx : x ∈ singleLargeBlockSpace K S := by
          rw [← hπS, mem_partitionSpace_iff]; intro B hB a ha b hb
          by_cases hBB₀ : B = B₀
          · subst hBB₀; simp [x, ha, hb]
          · have hd : Disjoint B B₀ := π.supIndep.pairwiseDisjoint hB hB₀_mem hBB₀
            simp [x, Finset.disjoint_left.mp hd ha, Finset.disjoint_left.mp hd hb]
        have heq := mem_singleLargeBlockSpace_iff.mp hx j (Finset.mem_compl.mp hjSc) i₀
          (Finset.mem_compl.mp hi₀)
        simp only [x, hi₀B₀, ↓reduceIte] at heq; by_contra hjB₀; simp [hjB₀] at heq
    refine ⟨B₀, hB₀_mem, by rw [hB₀_eq, Finset.card_compl, Fintype.card_fin, hScard]; omega,
      fun B hB hne => ?_⟩
    obtain ⟨a, haB⟩ := π.nonempty_of_mem_parts hB
    have haS : a ∈ S := by
      have hd : Disjoint B B₀ := π.supIndep.pairwiseDisjoint hB hB₀_mem hne
      have : a ∉ Sᶜ := hB₀_eq ▸ Finset.disjoint_left.mp hd haB; simpa using this
    have hBeq : B = {a} := by
      ext b; simp only [Finset.mem_singleton]
      refine ⟨fun hbB => ?_, fun h => h ▸ haB⟩
      have heq := mem_partitionSpace_iff.mp (hsingle a haS) B hB b hbB a haB
      by_contra hba; simp [Pi.single_eq_of_ne hba] at heq
    rw [hBeq, Finset.card_singleton]
  · rintro ⟨B₀, hB₀, hB₀card, hones⟩
    refine ⟨B₀ᶜ, by rw [Finset.card_compl, Fintype.card_fin, hB₀card]; omega, ?_⟩
    ext x; rw [mem_partitionSpace_iff, mem_singleLargeBlockSpace_iff]
    refine ⟨fun h i hi j hj => h B₀ hB₀ i (by simpa using hi) j (by simpa using hj),
      fun h B hB i hi j hj => ?_⟩
    by_cases hBB₀ : B = B₀
    · subst hBB₀; exact h i (by simp [hi]) j (by simp [hj])
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hones B hB hBB₀)
      rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]

private lemma exists_induced_partition_of_removal {K : Type*} [Field K] {n d q : ℕ}
    (hq : 2 ≤ q) (hqd : q < d)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - q)
    (hsub : partitionSpace K π ⊆ derivLocus K n d q)
    (b : π.parts → ℕ) (hb_le : ∀ B : π.parts, b B ≤ B.1.card - 1)
    (hb_sum : ∑ B : π.parts, b B = q - 1) :
    ∃ (m : ℕ) (π' : Finpartition (Finset.univ : Finset (Fin m))),
      π'.parts.card = d - q ∧ partitionSpace K π' ⊆ derivLocus K m (d - q + 1) 1 ∧
      ∀ B : π.parts, ∃ B' ∈ π'.parts, B'.card = B.1.card - b B := by
  have hex_rem : ∀ B : π.parts, ∃ T ⊆ B.1, T.card = b B := fun B =>
    Finset.exists_subset_card_eq ((hb_le B).trans (Nat.sub_le _ _))
  let rem : π.parts → Finset (Fin n) := fun B => (hex_rem B).choose
  have hrem_sub : ∀ B, rem B ⊆ B.1 := fun B => (hex_rem B).choose_spec.1
  have hrem_card : ∀ B, (rem B).card = b B := fun B => (hex_rem B).choose_spec.2
  let Rset : Finset (Fin n) := Finset.univ.biUnion rem
  have hRset_card : Rset.card = q - 1 := by
    rw [Finset.card_biUnion fun B₁ _ B₂ _ h => (π.supIndep.pairwiseDisjoint B₁.2 B₂.2
      (fun h' => h (Subtype.ext h'))).mono (hrem_sub B₁) (hrem_sub B₂)]
    simp_rw [hrem_card]; exact hb_sum
  have hB_sdiff_card : ∀ B : π.parts, (B.1 \ Rset).card = B.1.card - b B := fun B => by
    have heq : B.1 \ Rset = B.1 \ rem B := by
      ext i; simp only [Finset.mem_sdiff, Rset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine and_congr_right fun hiB => not_congr ⟨fun ⟨C, hiC⟩ => ?_, fun h => ⟨B, h⟩⟩
      exact (Subtype.ext (π.eq_of_mem_parts C.2 B.2 (hrem_sub C hiC) hiB) : C = B) ▸ hiC
    rw [heq, Finset.card_sdiff_of_subset (hrem_sub B), hrem_card B]
  let m := Rsetᶜ.card
  let e : Fin m ≃ {i : Fin n // i ∈ Rsetᶜ} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Rsetᶜ)).symm
  let imgBlk : π.parts → Finset (Fin m) := fun B => Finset.univ.filter fun j => (e j).1 ∈ B.1
  have himg_card : ∀ B : π.parts, (imgBlk B).card = B.1.card - b B := fun B => by
    rw [← hB_sdiff_card B]
    refine Finset.card_bij (fun j _ => (e j).1)
      (fun j hj => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj).2, Finset.mem_compl.mp (e j).2⟩)
      (fun _ _ _ _ h => e.injective (Subtype.ext h)) fun i hi =>
      let ⟨hiB, hiR⟩ := Finset.mem_sdiff.mp hi
      ⟨e.symm ⟨i, Finset.mem_compl.mpr hiR⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hiB⟩, by simp⟩
  have himg_ne : ∀ B : π.parts, (imgBlk B).Nonempty := fun B => by
    have := Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2); have := hb_le B
    exact Finset.card_pos.mp (by rw [himg_card B]; omega)
  have himg_inj : Function.Injective imgBlk := fun B₁ B₂ h => by
    obtain ⟨j, hj⟩ := himg_ne B₁; have hj₂ : j ∈ imgBlk B₂ := h ▸ hj
    exact Subtype.ext (π.eq_of_mem_parts B₁.2 B₂.2
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hj₂).2)
  let π' : Finpartition (Finset.univ : Finset (Fin m)) :=
    { parts := Finset.univ.image imgBlk
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun X hX Y hY hXY => by
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hX hY
        obtain ⟨B₁, rfl⟩ := hX; obtain ⟨B₂, rfl⟩ := hY
        exact Finset.disjoint_left.mpr fun j hj₁ hj₂ => hXY (congrArg imgBlk (Subtype.ext
          (π.eq_of_mem_parts B₁.2 B₂.2 (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2)))
      sup_parts := by
        ext j; simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, iff_true,
          id_eq]
        exact ⟨imgBlk (partBlk π (e j).1), ⟨partBlk π (e j).1, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, mem_partBlk π (e j).1⟩⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun B h => (himg_ne B).ne_empty h }
  refine ⟨m, π', by simp [π', Finset.card_image_of_injective _ himg_inj, hπ], fun x' hx' => ?_,
    fun B => ⟨imgBlk B, Finset.mem_image.mpr ⟨B, Finset.mem_univ B, rfl⟩, himg_card B⟩⟩
  let y : π.parts → K := fun B => x' (himg_ne B).choose
  let x : Fin n → K := fun i => y (partBlk π i)
  have hxe : x' = fun a => x (e a).1 := funext fun a => by
    let B := partBlk π (e a).1
    exact mem_partitionSpace_iff.mp hx' (imgBlk B)
      (Finset.mem_image.mpr ⟨B, Finset.mem_univ B, rfl⟩) a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, mem_partBlk π (e a).1⟩) _ (himg_ne B).choose_spec
  rw [mem_derivLocus_iff]; intro I hI
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hI
  rw [hxe, eval_pderiv_esymm_reindex (by omega) hqd hRset_card e x j]
  exact mem_derivLocus_iff.mp (hsub (blockPoint_mem π y)) _
    (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp (e j).2), hRset_card]; omega)

private lemma coeff_one_add_C_mul_X_pow_char_pow {K : Type*} [CommRing K] {p : ℕ}
    [CharP K p] [Fact p.Prime] (b : K) (k u m : ℕ) (hm1 : 1 ≤ m) (hmp : m < p ^ k) :
    ((1 + Polynomial.C b * Polynomial.X) ^ (p ^ k * u)).coeff m = 0 := by
  rw [pow_mul, add_pow_char_pow, one_pow, mul_pow, ← map_pow, add_comm, add_pow,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hterm : (Polynomial.C (b ^ p ^ k) * Polynomial.X ^ p ^ k) ^ j *
      (1 : Polynomial K) ^ (u - j) * ((u.choose j : ℕ) : Polynomial K) =
      Polynomial.C ((b ^ p ^ k) ^ j * (u.choose j : K)) * Polynomial.X ^ (j * p ^ k) := by
    rw [one_pow, mul_one, mul_pow, ← map_pow, ← pow_mul, mul_comm (p ^ k) j,
      ← Polynomial.C_eq_natCast, map_mul]; ring
  rw [hterm, Polynomial.coeff_C_mul_X_pow]
  have hne : m ≠ j * p ^ k := by
    cases j with
    | zero => simp; omega
    | succ j =>
      have : p ^ k ≤ (j + 1) * p ^ k := Nat.le_mul_of_pos_left _ (Nat.succ_pos j); omega
  simp [hne]

private lemma eval_pderivFinset_esymm_eq_zero_on_singleLargeBlockSpace {K : Type*} [Field K]
    {p : ℕ} [CharP K p] [Fact p.Prime] {n d q k : ℕ} (hq : 1 ≤ q) (hqd : q < d) (hdn : d ≤ n)
    {S : Finset (Fin n)} (hScard : S.card = d - q - 1)
    {I : Finset (Fin n)} (hIq : I.card ≤ q) (hPk : d - I.card < p ^ k)
    (hdvd : p ^ k ∣ paramL n d) {x : Fin n → K} (hx : x ∈ singleLargeBlockSpace K S) :
    MvPolynomial.eval x (pderivFinset I (MvPolynomial.esymm (Fin n) K d)) = 0 := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp
    (by rw [Finset.card_compl, Fintype.card_fin, hScard]; omega : 0 < Sᶜ.card)
  let b : K := x j₀
  have hxb : ∀ j ∈ Sᶜ, x j = b := fun j hj =>
    mem_singleLargeBlockSpace_iff.mp hx j (Finset.mem_compl.mp hj) j₀ (Finset.mem_compl.mp hj₀)
  rw [pderivFinset_esymm_of_le (by omega : I.card ≤ d), eval_esymmSubset_eq_coeff_prod]
  have hsplit : Iᶜ = (S \ I) ∪ (Sᶜ \ I) := by
    ext j; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (S \ I) (Sᶜ \ I) := Finset.disjoint_left.mpr fun j h1 h2 =>
    (Finset.mem_compl.mp (Finset.mem_sdiff.mp h2).1) (Finset.mem_sdiff.mp h1).1
  have hprod_b : ∏ j ∈ Sᶜ \ I, (1 + Polynomial.C (x j) * Polynomial.X) =
      (1 + Polynomial.C b * Polynomial.X) ^ (Sᶜ \ I).card :=
    (Finset.prod_congr rfl fun j hj => by rw [hxb j (Finset.mem_sdiff.mp hj).1]).trans
      (Finset.prod_const _)
  rw [hsplit, Finset.prod_union hdisj, hprod_b]
  let a := (I ∩ S).card
  have haS : a ≤ S.card := Finset.card_le_card Finset.inter_subset_right
  have haI : a ≤ I.card := Finset.card_le_card Finset.inter_subset_left
  have hSI_card : (S \ I).card = S.card - a := by rw [Finset.card_sdiff]
  have hISc : (I ∩ Sᶜ).card + a = I.card := by
    rw [show I ∩ Sᶜ = I \ S by ext j; simp [Finset.mem_sdiff, Finset.mem_compl],
      Finset.card_sdiff_add_card_inter]
  have hSc_card : Sᶜ.card = paramL n d + q := by
    rw [Finset.card_compl, Fintype.card_fin, hScard, paramL_def]; omega
  have hScI_card : (Sᶜ \ I).card = (q - I.card + a) + paramL n d := by
    rw [Finset.card_sdiff, hSc_card]; omega
  obtain ⟨u, hu⟩ := hdvd
  rw [hScI_card, hu, pow_add, ← mul_assoc, Polynomial.coeff_mul]
  let A : Polynomial K := (∏ j ∈ S \ I, (1 + Polynomial.C (x j) * Polynomial.X)) *
    (1 + Polynomial.C b * Polynomial.X) ^ (q - I.card + a)
  have hA_deg : A.natDegree < d - I.card := by
    have h1 := natDegree_prod_one_add_C_mul_X_le (S \ I) x
    have h2 : ((1 + Polynomial.C b * Polynomial.X) ^ (q - I.card + a)).natDegree ≤
        q - I.card + a := Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left _ (natDegree_one_add_C_mul_X_le b)).trans_eq (mul_one _))
    exact lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h2)) (by omega)
  refine Finset.sum_eq_zero fun ab hab => ?_
  have hsum := Finset.mem_antidiagonal.mp hab
  by_cases hb0 : ab.2 = 0
  · rw [show ab.1 = d - I.card by omega]
    exact mul_eq_zero_of_left (Polynomial.coeff_eq_zero_of_natDegree_lt hA_deg) _
  · rw [coeff_one_add_C_mul_X_pow_char_pow b k u ab.2 (by omega) (by omega), mul_zero]

/-- Lemma 3.1 (`lem:oneblock`, `main.tex:362-401`), `singleLargeBlockSpace` form: in
characteristic $p > 0$ with $2 \le q < d \le n$ and $r = d - q$, an $r$-block partition space
$D_\pi$ lies in $C_q(e_d)$ iff it is a single-large-block space with $r - 1$ singleton blocks
and $P_r \mid L$. -/
theorem partitionSpace_subset_derivLocus_iff_charP {K : Type*} [Field K] [Infinite K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - q) :
    partitionSpace K π ⊆ derivLocus K n d q ↔
      (∃ S : Finset (Fin n), S.card = d - q - 1 ∧
        partitionSpace K π = singleLargeBlockSpace K S) ∧
        smallestPPowGt p (d - q) ∣ paramL n d := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hsub
    have hrem : ∀ b : π.parts → ℕ, (∀ B : π.parts, b B ≤ B.1.card - 1) →
        (∑ B : π.parts, b B = q - 1) →
        ∀ B : π.parts, smallestPPowGt p (d - q) ∣ ((B.1.card - 1) - b B) := by
      intro b hb_le hb_sum B
      obtain ⟨m, π', hπ'_card, hπ'_sub, hblk⟩ :=
        exists_induced_partition_of_removal hq hqd hπ hsub b hb_le hb_sum
      have hmod := (partitionSpace_subset_derivLocus_one_iff_charP (p := p)
        (by omega : 2 ≤ d - q + 1) (by simpa using hπ'_card)).mp hπ'_sub
      obtain ⟨B', hB'mem, hB'card⟩ := hblk B
      have hB'mod := hmod B' hB'mem
      rw [hB'card, smallestPPowGe_succ hp.one_lt (by omega : 0 < d - q)] at hB'mod
      have := Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2); have := hb_le B
      have hdvd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ B.1.card - b B)).mp hB'mod.symm
      rwa [show B.1.card - b B - 1 = (B.1.card - 1) - b B by omega] at hdvd
    have hsum_c := sum_card_sub_one hπ
    have hP : 2 ≤ smallestPPowGt p (d - q) := by
      have := lt_smallestPPowGt hp.one_lt (d - q); omega
    obtain ⟨B₀, hzero, hB₀c, hdvd⟩ := capacity_transfer_unique_pos (c := fun B : π.parts =>
      B.1.card - 1) (t := q - 1) (P := smallestPPowGt p (d - q)) (by omega) (by omega) hP hrem
    rw [hsum_c] at hB₀c
    have := Finset.card_pos.mpr (π.nonempty_of_mem_parts B₀.2)
    have hB₀card : B₀.1.card = n - (d - q) + 1 := by omega
    rw [show (B₀.1.card - 1) - (q - 1) = paramL n d by rw [paramL_def]; omega] at hdvd
    refine ⟨(exists_singleLargeBlockSpace_iff_blocks K (by omega) (by omega) hπ).mpr
      ⟨B₀.1, B₀.2, hB₀card, fun B hB hne => ?_⟩, hdvd⟩
    have := Finset.card_pos.mpr (π.nonempty_of_mem_parts hB)
    have h0 := hzero ⟨B, hB⟩ (fun h => hne (congrArg Subtype.val h)); dsimp only at h0; omega
  · rintro ⟨⟨S, hScard, hπS⟩, hdvd⟩
    rw [hπS]; intro x hx; rw [mem_derivLocus_iff]; intro I hI
    rw [smallestPPowGt_def] at hdvd
    exact eval_pderivFinset_esymm_eq_zero_on_singleLargeBlockSpace (p := p) (by omega) hqd hdn
      hScard (by omega) (by rw [hI]; exact Nat.lt_pow_succ_log_self hp.one_lt (d - q)) hdvd hx

/-- Lemma 3.1 (`lem:oneblock`, `main.tex:362-367`), block-size form: in characteristic $p > 0$
with $2 \le q < d \le n$ and $r = d - q$, an $r$-block partition space $D_\pi$ lies in $C_q(e_d)$
iff $\pi$ has $r - 1$ singleton blocks and one block of size $L + q$, with $P_r \mid L$. -/
theorem partitionSpace_subset_derivLocus_iff_blocks_charP {K : Type*} [Field K] [Infinite K]
    {p : ℕ} [CharP K p] [Fact p.Prime] {n d q : ℕ} (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - q) :
    partitionSpace K π ⊆ derivLocus K n d q ↔
      (∃ B₀ ∈ π.parts, B₀.card = paramL n d + q ∧ ∀ B ∈ π.parts, B ≠ B₀ → B.card = 1) ∧
        smallestPPowGt p (d - q) ∣ paramL n d := by
  rw [partitionSpace_subset_derivLocus_iff_charP hq hqd hdn hπ,
    exists_singleLargeBlockSpace_iff_blocks K (by omega) (by omega) hπ,
    show n - (d - q) + 1 = paramL n d + q by rw [paramL_def]; omega]

/-- Characteristic-zero nonexistence (`main.tex:403-405`): for $2 \le q < d \le n$, no
$(d - q)$-block partition space lies in $C_q(e_d)$. -/
theorem not_partitionSpace_subset_derivLocus_charZero {K : Type*} [Field K] [CharZero K]
    {n d q : ℕ} (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - q) :
    ¬ partitionSpace K π ⊆ derivLocus K n d q := fun hsub => by
  have hsum_c := sum_card_sub_one hπ
  obtain ⟨b, hb_le, _, hb_sum⟩ := exists_feasible_allocation (fun B : π.parts => B.1.card - 1)
    Finset.univ (t := q - 1) (by omega)
  obtain ⟨m, π', hπ'_card, hπ'_sub, hblk⟩ :=
    exists_induced_partition_of_removal hq hqd hπ hsub b hb_le hb_sum
  have hones := (partitionSpace_subset_derivLocus_one_iff_charZero
    (by omega : 2 ≤ d - q + 1) (by simpa using hπ'_card)).mp hπ'_sub
  have hsum_eq : ∑ B : π.parts, (B.1.card - 1) = ∑ B : π.parts, b B :=
    Finset.sum_congr rfl fun B _ => by
      obtain ⟨B', hB'mem, hB'card⟩ := hblk B
      have := hones B' hB'mem; have := hb_le B; omega
  omega

private lemma mem_extremalComponents_singleLargeBlock_iff {K : Type*} [Field K] [Infinite K]
    {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) {Z T : Set (Fin n → K)} {P : Prop}
    (hZ : @IsClosed (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n)) Z)
    (hcov : Z ⊆ ⋃ π : {π : Finpartition (Finset.univ : Finset (Fin n)) // π.parts.card = r},
      partitionSpace K π.1)
    (hcrit : ∀ π : Finpartition (Finset.univ : Finset (Fin n)), π.parts.card = r →
      (partitionSpace K π ⊆ Z ↔
        (∃ S : Finset (Fin n), S.card = r - 1 ∧
          partitionSpace K π = singleLargeBlockSpace K S) ∧ P)) :
    (T ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents Z ∧
        affineDim T = (r : WithBot ℕ∞)) ↔
      P ∧ ∃ S : Finset (Fin n), S.card = r - 1 ∧ T = singleLargeBlockSpace K S := by
  rw [mem_extremalComponents_iff_of_subset_iUnion_partitionSpace hZ hcov]
  refine ⟨fun ⟨π, hπr, hπsub, hT⟩ =>
    let ⟨⟨S, hScard, hπS⟩, hP⟩ := (hcrit π hπr).mp hπsub; ⟨hP, S, hScard, hT.trans hπS⟩,
    fun ⟨hP, S, hScard, hT⟩ => ?_⟩
  have hS := ne_univ_of_card_lt (by omega : S.card < n)
  let π := singleLargeBlockPartition S hS
  have hπr : π.parts.card = r := by rw [card_parts_singleLargeBlockPartition S hS, hScard]; omega
  have hπS := partitionSpace_singleLargeBlockPartition K S hS
  exact ⟨π, hπr, (hcrit π hπr).mpr ⟨⟨S, hScard, hπS⟩, hP⟩, hT.trans hπS.symm⟩

private lemma exists_partition_subset_iff_of_singleLargeBlock {K : Type*}
    {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) {Z : Set (Fin n → K)} {P : Prop}
    (hcrit : ∀ π : Finpartition (Finset.univ : Finset (Fin n)), π.parts.card = r →
      (partitionSpace K π ⊆ Z ↔
        (∃ S : Finset (Fin n), S.card = r - 1 ∧
          partitionSpace K π = singleLargeBlockSpace K S) ∧ P)) :
    (∃ π : Finpartition (Finset.univ : Finset (Fin n)),
      π.parts.card = r ∧ partitionSpace K π ⊆ Z) ↔ P := by
  refine ⟨fun ⟨π, hπr, hπsub⟩ => ((hcrit π hπr).mp hπsub).2, fun hP => ?_⟩
  obtain ⟨S, hScard⟩ := exists_finset_card (n := n) (k := r - 1) (by omega)
  have hS := ne_univ_of_card_lt (by omega : S.card < n)
  let π := singleLargeBlockPartition S hS
  have hπr : π.parts.card = r := by rw [card_parts_singleLargeBlockPartition S hS, hScard]; omega
  exact ⟨π, hπr, (hcrit π hπr).mpr ⟨⟨S, hScard, partitionSpace_singleLargeBlockPartition K S hS⟩,
    hP⟩⟩

/-- Extremal $(d - q)$-dimensional components of $C_q(e_d)$ for $q \ge 2$ (`main.tex:406-407`). -/
theorem mem_extremalComponents_derivLocus_iff_charP {K : Type*} [Field K] [Infinite K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n)
    {T : Set (Fin n → K)} :
    (T ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (derivLocus K n d q) ∧
        affineDim T = ((d - q : ℕ) : WithBot ℕ∞)) ↔
      smallestPPowGt p (d - q) ∣ paramL n d ∧
        ∃ S : Finset (Fin n), S.card = d - q - 1 ∧ T = singleLargeBlockSpace K S :=
  mem_extremalComponents_singleLargeBlock_iff (by omega) (by omega) (isClosed_derivLocus n d q)
    (derivLocus_subset_iUnion_partitionSpace (by omega) hqd hdn)
    (fun _ hπ => partitionSpace_subset_derivLocus_iff_charP hq hqd hdn hπ)

/-! ## Part C: Higher Multiplicity Criterion for $Z_{q+1}(e_d)$ -/

/-- Characteristic-$p$ binomial congruence (`main.tex:422-426`): if $R = p^k$ satisfies
$1 \le r < R$ and $R \mid L$, then $\binom{L + R - r}{R} \equiv L / R \pmod p$. -/
theorem choose_add_sub_eq_div_charP {K : Type*} [Field K] {p : ℕ} [CharP K p] [Fact p.Prime]
    {L r k : ℕ} (hr : 1 ≤ r) (hrR : r < p ^ k) (hRL : p ^ k ∣ L) :
    ((Nat.choose (L + p ^ k - r) (p ^ k) : ℕ) : K) = ((L / p ^ k : ℕ) : K) := by
  let R := p ^ k; let u := L / R
  have hRpos : 0 < R := by dsimp [R]; omega
  have hRu : R * u = L := Nat.mul_div_cancel' hRL
  have hexp : L + R - r = R * u + (R - r) := by dsimp only [R] at hrR hRu ⊢; omega
  rw [← Polynomial.coeff_one_add_X_pow (R := K) (L + R - r) R, hexp, pow_add,
    Polynomial.coeff_mul, Finset.sum_eq_single (R, 0)]
  · rw [show ((1 + Polynomial.X : Polynomial K) ^ (R - r)).coeff 0 = 1 by
      rw [Polynomial.coeff_zero_eq_eval_zero]; simp, mul_one, pow_mul, add_pow_char_pow, one_pow,
      add_comm, add_pow, Polynomial.finsetSum_coeff]
    by_cases hu0 : u = 0
    · rw [hu0]; simp [Polynomial.coeff_one, show R ≠ 0 by omega, show L / p ^ k = 0 from hu0]
    · have hu_pos : 0 < u := Nat.pos_of_ne_zero hu0
      rw [Finset.sum_eq_single 1]
      · simp [Nat.choose_one_right, R, u]
      · intro j _ hj1
        have hterm : (Polynomial.X ^ R) ^ j * (1 : Polynomial K) ^ (u - j) *
            ((u.choose j : ℕ) : Polynomial K) =
            Polynomial.C ((u.choose j : ℕ) : K) * Polynomial.X ^ (j * R) := by
          rw [one_pow, mul_one, ← pow_mul, mul_comm R j, ← Polynomial.C_eq_natCast]; ring
        rw [hterm, Polynomial.coeff_C_mul_X_pow]
        simp [show R ≠ j * R from fun h =>
          hj1 (Nat.eq_of_mul_eq_mul_right hRpos (by simpa using h)).symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro ab hab hne
    have hsum := Finset.mem_antidiagonal.mp hab
    by_cases ha0 : ab.1 = 0
    · rw [show ((1 + Polynomial.X : Polynomial K) ^ (R - r)).coeff ab.2 = 0 by
        rw [show ab.2 = R by omega, Polynomial.coeff_one_add_X_pow,
          Nat.choose_eq_zero_of_lt (by dsimp only [R] at hrR ⊢; omega), Nat.cast_zero], mul_zero]
    · have haR : ab.1 < R := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      have h1 : ((1 + Polynomial.X : Polynomial K) ^ (R * u)).coeff ab.1 = 0 := by
        simpa using coeff_one_add_C_mul_X_pow_char_pow (K := K) (p := p) (1 : K) k u ab.1
          (by omega) haR
      rw [h1, zero_mul]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero R)) h

/-- Higher multiplicity partition criterion (`main.tex:409-443`): in characteristic $p > 0$ with
$2 \le q < d \le n$ and $r = d - q$, an $r$-block partition space $D_\pi$ lies in $Z_{q+1}(e_d)$
iff it is a single-large-block space with $r - 1$ singleton blocks and $P_+(d) \mid L$. -/
theorem partitionSpace_subset_multLocus_iff_charP {K : Type*} [Field K] [Infinite K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n)
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.parts.card = d - q) :
    partitionSpace K π ⊆ multLocus K n d (q + 1) ↔
      (∃ S : Finset (Fin n), S.card = d - q - 1 ∧
        partitionSpace K π = singleLargeBlockSpace K S) ∧
        smallestPPowGt p d ∣ paramL n d := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hsub
    obtain ⟨⟨S, hScard, hπS⟩, hPr⟩ :=
      (partitionSpace_subset_derivLocus_iff_charP hq hqd hdn hπ).mp
        (hsub.trans (multLocus_subset_derivLocus K n d q))
    have hSsub : singleLargeBlockSpace K S ⊆ multLocus K n d (q + 1) := hπS ▸ hsub
    have hstep : ∀ k : ℕ, d - q < p ^ k → p ^ k ≤ d → p ^ k ∣ paramL n d →
        p ^ (k + 1) ∣ paramL n d := fun k hrR hRd hRL => by
      let R := p ^ k; let h := d - R
      have hSc_card : Sᶜ.card = paramL n d + q := by
        rw [Finset.card_compl, Fintype.card_fin, hScard, paramL_def]; omega
      obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (s := Sᶜ) (n := h) (by omega)
      let x : Fin n → K := fun i => if i ∈ S then 0 else 1
      have heval0 : MvPolynomial.eval x (pderivFinset I (MvPolynomial.esymm (Fin n) K d)) = 0 :=
        mem_multLocus_iff.mp (hSsub (mem_singleLargeBlockSpace_iff.mpr fun i hi j hj => by
          simp [x, hi, hj])) I (by omega)
      rw [pderivFinset_esymm_of_le (by omega : I.card ≤ d),
        eval_esymmSubset_eq_coeff_prod] at heval0
      have hsplit : Iᶜ = S ∪ (Sᶜ \ I) := by
        ext j; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
        refine ⟨fun hj => by by_cases hjS : j ∈ S <;> simp [hjS, hj], ?_⟩
        rintro (hjS | ⟨_, hjI⟩)
        · exact fun hjI => (Finset.mem_compl.mp (hIsub hjI)) hjS
        · exact hjI
      have hdisj : Disjoint S (Sᶜ \ I) := Finset.disjoint_left.mpr fun j hjS hj =>
        (Finset.mem_compl.mp (Finset.mem_sdiff.mp hj).1) hjS
      have hprodSc : ∏ j ∈ Sᶜ \ I, (1 + Polynomial.C (x j) * Polynomial.X) =
          (1 + Polynomial.X) ^ (Sᶜ \ I).card :=
        (Finset.prod_congr rfl fun j hj => by
          have : j ∉ S := Finset.mem_compl.mp (Finset.mem_sdiff.mp hj).1; simp [x, this]).trans
          (Finset.prod_const _)
      rw [hsplit, Finset.prod_union hdisj, Finset.prod_eq_one fun j hj => by simp [x, hj],
        one_mul, hprodSc, Finset.card_sdiff_of_subset hIsub, hSc_card, hIcard,
        show d - h = R by omega, show paramL n d + q - h = paramL n d + R - (d - q) by omega,
        Polynomial.coeff_one_add_X_pow, choose_add_sub_eq_div_charP (by omega) hrR hRL] at heval0
      rw [pow_succ, ← Nat.mul_div_cancel' hRL]
      exact mul_dvd_mul_left R ((CharP.cast_eq_zero_iff K p _).mp heval0)
    let k₀ := Nat.log p (d - q) + 1; let k₁ := Nat.log p d + 1
    have hk01 : k₀ ≤ k₁ := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hind : ∀ m : ℕ, k₀ + m ≤ k₁ → p ^ (k₀ + m) ∣ paramL n d := fun m => by
      induction m with
      | zero => intro _; simpa [k₀, smallestPPowGt_def] using hPr
      | succ m ih =>
        intro hle
        exact hstep (k₀ + m)
          (lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt (d - q))
            (Nat.pow_le_pow_right hp.pos (by omega)))
          ((Nat.pow_le_pow_right hp.pos (by omega : k₀ + m ≤ Nat.log p d)).trans
            (Nat.pow_log_le_self p (by omega)))
          (ih (by omega))
    refine ⟨⟨S, hScard, hπS⟩, ?_⟩
    rw [smallestPPowGt_def]; simpa [k₁, Nat.add_sub_of_le hk01] using hind (k₁ - k₀) (by omega)
  · rintro ⟨⟨S, hScard, hπS⟩, hdvd⟩
    rw [hπS]; intro x hx; rw [mem_multLocus_iff]; intro I hI
    rw [smallestPPowGt_def] at hdvd
    exact eval_pderivFinset_esymm_eq_zero_on_singleLargeBlockSpace (p := p) (by omega) hqd hdn
      hScard (by omega)
      (lt_of_le_of_lt (Nat.sub_le d I.card) (Nat.lt_pow_succ_log_self hp.one_lt d)) hdvd hx

/-- Extremal $(d - q)$-dimensional components of $Z_{q+1}(e_d)$ for $q \ge 2$
(`main.tex:441-443`). -/
theorem mem_extremalComponents_multLocus_iff_charP {K : Type*} [Field K] [Infinite K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n)
    {T : Set (Fin n → K)} :
    (T ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (multLocus K n d (q + 1)) ∧
        affineDim T = ((d - q : ℕ) : WithBot ℕ∞)) ↔
      smallestPPowGt p d ∣ paramL n d ∧
        ∃ S : Finset (Fin n), S.card = d - q - 1 ∧ T = singleLargeBlockSpace K S :=
  mem_extremalComponents_singleLargeBlock_iff (by omega) (by omega) (isClosed_multLocus n d (q + 1))
    ((multLocus_subset_derivLocus K n d q).trans
      (derivLocus_subset_iUnion_partitionSpace (by omega) hqd hdn))
    (fun _ hπ => partitionSpace_subset_multLocus_iff_charP hq hqd hdn hπ)

/-! ## Part D: Theorem 1.1 (`thm:dimensions`) and Corollary 1.2 (`cor:criterion`) -/

/-- Exact dimension of $C_q(e_d)$ over any infinite field of characteristic $p > 0$
(`eq:Cdim`, `main.tex:137`). -/
theorem affineDim_derivLocus_charP {K : Type*} [Field K] [Infinite K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) (hq : 1 ≤ q)
    (hqd : q ≤ d - 1) :
    affineDim (derivLocus K n d q) =
      ((d - q - 1 + if d - q < paramQ p n d then 1 else 0 : ℕ) : WithBot ℕ∞) := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hq1 : q = 1
  · subst hq1; rw [affineDim_derivLocus_one_charP hd hdn]
    have hiff : smallestPPowGe p d ∣ paramL n d ↔ d - 1 < paramQ p n d :=
      (smallestPPowGe_dvd_paramL_iff hp n d hd).trans (by omega)
    by_cases h : d - 1 < paramQ p n d
    · simp only [hiff.mpr h, h, ↓reduceIte]; rw [show d - 1 - 1 + 1 = d - 1 by omega]
    · simp only [mt hiff.mp h, h, ↓reduceIte, add_zero]; rw [show d - 1 - 1 = d - 2 by omega]
  · obtain ⟨S, hScard⟩ := exists_finset_card (n := n) (k := d - q - 1) (by omega)
    have hsub1 : d - q - 1 + 1 = d - q := by omega
    have hdim := affineDim_eq_of_subset_iUnion_partitionSpace (K := K) (r := d - q) (by omega)
      (isClosed_derivLocus n d q) (derivLocus_subset_iUnion_partitionSpace hq (by omega) hdn)
      ⟨S, hScard, coordSubspace_subset_derivLocus (by omega)⟩
    have hiff : (∃ π : Finpartition (Finset.univ : Finset (Fin n)),
        π.parts.card = d - q ∧ partitionSpace K π ⊆ derivLocus K n d q) ↔
        d - q < paramQ p n d :=
      (exists_partition_subset_iff_of_singleLargeBlock (by omega) (by omega)
        fun _ hπ => partitionSpace_subset_derivLocus_iff_charP (by omega) (by omega) hdn hπ).trans
        (smallestPPowGt_dvd_paramL_iff hp n d (by omega : 0 < d - q))
    rw [hdim]
    by_cases h : d - q < paramQ p n d
    · simp only [h, hiff.mpr h, ↓reduceIte, hsub1]
    · simp only [h, mt hiff.mp h, ↓reduceIte, add_zero]

/-- Exact dimension of $Z_s(e_d)$ over any infinite field of characteristic $p > 0$
(`eq:Zdim`, `main.tex:138`). -/
theorem affineDim_multLocus_charP {K : Type*} [Field K] [Infinite K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d s : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) (hs : 2 ≤ s)
    (hsd : s ≤ d) :
    affineDim (multLocus K n d s) =
      ((d - s + if d < paramQ p n d then 1 else 0 : ℕ) : WithBot ℕ∞) := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hs2 : s = 2
  · subst hs2; rw [affineDim_multLocus_two_charP hd hdn]
    have hiff := smallestPPowGt_dvd_paramL_iff hp n d (by omega : 0 < d)
    by_cases h : d < paramQ p n d
    · simp only [hiff.mpr h, h, ↓reduceIte]; rw [show d - 2 + 1 = d - 1 by omega]
    · simp only [mt hiff.mp h, h, ↓reduceIte, add_zero]
  · let q := s - 1; have hsq : s = q + 1 := by omega
    obtain ⟨S, hScard⟩ := exists_finset_card (n := n) (k := d - s) (by omega)
    have hdim := affineDim_eq_of_subset_iUnion_partitionSpace (K := K) (r := d - s + 1) (by omega)
      (isClosed_multLocus n d s) (multLocus_subset_iUnion_partitionSpace hs hsd hdn)
      ⟨S, by omega, by rw [hsq]; exact coordSubspace_subset_multLocus (by omega)⟩
    have hiff : (∃ π : Finpartition (Finset.univ : Finset (Fin n)),
        π.parts.card = d - s + 1 ∧ partitionSpace K π ⊆ multLocus K n d s) ↔
        d < paramQ p n d :=
      (exists_partition_subset_iff_of_singleLargeBlock (by omega) (by omega) fun π hπ => by
        rw [show d - s + 1 - 1 = d - q - 1 by omega, hsq]
        exact partitionSpace_subset_multLocus_iff_charP (q := q) (by omega) (by omega) hdn
          (by omega : π.parts.card = d - q)).trans
        (smallestPPowGt_dvd_paramL_iff hp n d (by omega : 0 < d))
    rw [hdim, Nat.add_sub_cancel]
    by_cases h : d < paramQ p n d
    · simp only [h, hiff.mpr h, ↓reduceIte]
    · simp only [h, mt hiff.mp h, ↓reduceIte, add_zero]

/-- Exact dimension of $C_q(e_d)$ over any field of characteristic zero (`main.tex:140`). -/
theorem affineDim_derivLocus_charZero {K : Type*} [Field K] [CharZero K] {n d q : ℕ}
    (hd : 2 ≤ d) (hdn : d ≤ n) (hq : 1 ≤ q) (hqd : q ≤ d - 1) :
    affineDim (derivLocus K n d q) = ((d - q - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  by_cases hq1 : q = 1
  · subst hq1
    simpa [show d - 1 - 1 = d - 2 by omega] using affineDim_derivLocus_one_charZero (K := K) hd hdn
  · obtain ⟨S, hScard⟩ := exists_finset_card (n := n) (k := d - q - 1) (by omega)
    have hdim := affineDim_eq_of_subset_iUnion_partitionSpace (K := K) (r := d - q) (by omega)
      (isClosed_derivLocus n d q) (derivLocus_subset_iUnion_partitionSpace hq (by omega) hdn)
      ⟨S, hScard, coordSubspace_subset_derivLocus (by omega)⟩
    have hno : ¬ ∃ π : Finpartition (Finset.univ : Finset (Fin n)),
        π.parts.card = d - q ∧ partitionSpace K π ⊆ derivLocus K n d q := fun ⟨π, hπr, hπsub⟩ =>
      not_partitionSpace_subset_derivLocus_charZero (by omega) (by omega) hdn hπr hπsub
    rw [hdim]; simp only [hno, ↓reduceIte]

/-- Exact dimension of $Z_s(e_d)$ over any field of characteristic zero (`main.tex:140`). -/
theorem affineDim_multLocus_charZero {K : Type*} [Field K] [CharZero K] {n d s : ℕ}
    (hd : 2 ≤ d) (hdn : d ≤ n) (hs : 2 ≤ s) (hsd : s ≤ d) :
    affineDim (multLocus K n d s) = ((d - s : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  obtain ⟨S, hScard⟩ := exists_finset_card (n := n) (k := d - s) (by omega)
  have hs1 : s = (s - 1) + 1 := by omega
  refine le_antisymm ?_ ?_
  · have hsub : multLocus K n d s ⊆ derivLocus K n d (s - 1) := by
      conv_lhs => rw [hs1]
      exact multLocus_subset_derivLocus K n d (s - 1)
    have hle := (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le
    change affineDim (multLocus K n d s) ≤ affineDim (derivLocus K n d (s - 1)) at hle
    rwa [affineDim_derivLocus_charZero hd hdn (by omega) (by omega),
      show d - (s - 1) - 1 = d - s by omega] at hle
  · have hsub : coordSubspace K S ⊆ multLocus K n d s := by
      rw [hs1]; exact coordSubspace_subset_multLocus (by omega)
    have hge := (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le
    change affineDim (coordSubspace K S) ≤ affineDim (multLocus K n d s) at hge
    rwa [affineDim_coordSubspace, hScard] at hge

/-- Theorem 1.1 (`thm:dimensions`, `eq:Cdim`, `main.tex:129-137`): exact dimension of $C_q(e_d)$
over an algebraically closed field of characteristic $p > 0$. -/
theorem exact_dimensions_derivLocus_charP {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d q : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) (hq : 1 ≤ q)
    (hqd : q ≤ d - 1) :
    affineDim (derivLocus K n d q) =
      ((d - q - 1 + if d - q < paramQ p n d then 1 else 0 : ℕ) : WithBot ℕ∞) :=
  affineDim_derivLocus_charP hd hdn hq hqd

/-- Theorem 1.1 (`thm:dimensions`, `eq:Zdim`, `main.tex:129-138`): exact dimension of $Z_s(e_d)$
over an algebraically closed field of characteristic $p > 0$. -/
theorem exact_dimensions_multLocus_charP {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d s : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) (hs : 2 ≤ s)
    (hsd : s ≤ d) :
    affineDim (multLocus K n d s) =
      ((d - s + if d < paramQ p n d then 1 else 0 : ℕ) : WithBot ℕ∞) :=
  affineDim_multLocus_charP hd hdn hs hsd

/-- Theorem 1.1 (`thm:dimensions`, `main.tex:140-141`): exact dimension of $C_q(e_d)$ in
characteristic zero. -/
theorem exact_dimensions_derivLocus_charZero {K : Type*} [Field K] [CharZero K]
    {n d q : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) (hq : 1 ≤ q) (hqd : q ≤ d - 1) :
    affineDim (derivLocus K n d q) = ((d - q - 1 : ℕ) : WithBot ℕ∞) :=
  affineDim_derivLocus_charZero hd hdn hq hqd

/-- Theorem 1.1 (`thm:dimensions`, `main.tex:140-141`): exact dimension of $Z_s(e_d)$ in
characteristic zero. -/
theorem exact_dimensions_multLocus_charZero {K : Type*} [Field K] [CharZero K]
    {n d s : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) (hs : 2 ≤ s) (hsd : s ≤ d) :
    affineDim (multLocus K n d s) = ((d - s : ℕ) : WithBot ℕ∞) :=
  affineDim_multLocus_charZero hd hdn hs hsd

/-- Corollary 1.2 (`cor:criterion`, `main.tex:148-155`): $\dim C_1(e_d) = d - 1$ iff
$P_-(d) \mid n - d + 1$. -/
theorem order_two_criterion_derivLocus {K : Type*} [Field K] [Infinite K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    affineDim (derivLocus K n d 1) = ((d - 1 : ℕ) : WithBot ℕ∞) ↔
      smallestPPowGe p d ∣ paramL n d := by
  have hp : p.Prime := Fact.out
  rw [affineDim_derivLocus_charP hd hdn le_rfl (by omega), smallestPPowGe_dvd_paramL_iff hp n d hd]
  by_cases h : d - 1 < paramQ p n d
  · simp only [h, ↓reduceIte, show d ≤ paramQ p n d by omega, iff_true]
    rw [show d - 1 - 1 + 1 = d - 1 by omega]
  · simp only [h, ↓reduceIte, add_zero, show ¬ d ≤ paramQ p n d by omega, iff_false]
    intro heq
    have hnat : d - 1 - 1 = d - 1 := by exact_mod_cast heq
    omega

/-- Corollary 1.2 (`cor:criterion`, `main.tex:148-155`): $\dim Z_2(e_d) = d - 1$ iff
$P_+(d) \mid n - d + 1$. -/
theorem order_two_criterion_multLocus {K : Type*} [Field K] [Infinite K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) :
    affineDim (multLocus K n d 2) = ((d - 1 : ℕ) : WithBot ℕ∞) ↔
      smallestPPowGt p d ∣ paramL n d := by
  have hp : p.Prime := Fact.out
  rw [affineDim_multLocus_charP hd hdn le_rfl hd,
    smallestPPowGt_dvd_paramL_iff hp n d (by omega : 0 < d)]
  by_cases h : d < paramQ p n d
  · simp only [h, ↓reduceIte, iff_true]; rw [show d - 2 + 1 = d - 1 by omega]
  · simp only [h, ↓reduceIte, add_zero, iff_false]
    intro heq
    have hnat : d - 2 = d - 1 := by exact_mod_cast heq
    omega

/-- Corollary 1.2 (`cor:criterion`, `main.tex:156`): when $P_-(d) \nmid n - d + 1$,
$\dim C_1(e_d) = d - 2$. -/
theorem order_two_dim_derivLocus_of_not_dvd {K : Type*} [Field K] [Infinite K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n)
    (hndvd : ¬ smallestPPowGe p d ∣ paramL n d) :
    affineDim (derivLocus K n d 1) = ((d - 2 : ℕ) : WithBot ℕ∞) := by
  simp [affineDim_derivLocus_one_charP hd hdn, hndvd]

/-- Corollary 1.2 (`cor:criterion`, `main.tex:156`): when $P_+(d) \nmid n - d + 1$,
$\dim Z_2(e_d) = d - 2$. -/
theorem order_two_dim_multLocus_of_not_dvd {K : Type*} [Field K] [Infinite K] {p : ℕ}
    [CharP K p] [Fact p.Prime] {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n)
    (hndvd : ¬ smallestPPowGt p d ∣ paramL n d) :
    affineDim (multLocus K n d 2) = ((d - 2 : ℕ) : WithBot ℕ∞) := by
  simp [affineDim_multLocus_two_charP hd hdn, hndvd]

end Papers.arxiv_2610_00259
