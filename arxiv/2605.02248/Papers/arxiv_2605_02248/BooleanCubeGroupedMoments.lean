module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A. Herman, Stephen Doro,
   "Statistics of a multi-factor function from its Fourier transform", arXiv:2605.02248,
   https://arxiv.org/abs/2605.02248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02248.BooleanCubeMoments

import Mathlib.Tactic.FinCases

/-!
# Boolean Cube Grouped Central Moments (`mu4`–`mu6`), Remark 6, and `Eq:mu6_f_Z2n` Repair

Formalizes the second half of Section 4.2 (`\label{Sec:CentralMoments_Z2n}`, lines 617–659) of
Matthew A. Herman and Stephen Doro, *Statistics of a multi-factor function from its Fourier
transform* (`arXiv:2605.02248`), under standard Lean axioms:

1. **Multinomial counting lemmas for higher-order annihilating tuples**: `sum_annih_odd_plus_two`
   (signature `(m - 2, 0)`), `sum_annih_odd_and_one_even` (signature `(m - 2, 1)`),
   `sum_annih_four_zero_two` (signature `(0, 2)` at $m = 4$), `sum_annih_six_zero_two`
   (signature `(0, 2)` at $m = 6$), and `sum_annih_six_zero_three` (signature `(0, 3)` at
   $m = 6$), together with the unordered-third-element equivalence
   `sum_strictNonDCTuples_three_sq_eq` ($90 \leftrightarrow 30$).
2. **Explicit grouped $\mathbb{Z}_2^n$ central moments (`Eq:mu4_f_Z2n`–`Eq:mu6_f_Z2n`)**:
   `centralMoment_four_booleanCube`, `centralMoment_five_booleanCube`, and the sharp
   `centralMoment_six_booleanCube` (with `IsFourierPair` wrappers).
3. **Counterexample to literal `Eq:mu6_f_Z2n` (line 645)**: `eqMu6LiteralRHS` records the
   literal paper RHS; `eq_mu6_z2n_literal_counterexample` constructs an explicit real-valued
   function on `BooleanCube 3` with $\mu_6 = 183 \neq 363$.
4. **Remark 6 recursive expansions (lines 655–659)**: squared-sum powers `sum_nonDC_sq_sq` and
   `sum_nonDC_sq_cube`, recursive $\mu_{m-2} \cdot \mu_2$ identities, and pair-extension map
   `annihTuples_append_pair`.

## Source correspondence (`Statistics_multi-factor_fnc_from_Fourier_transform_arXiv.tex`)

* Section 4.2 (`\label{Sec:CentralMoments_Z2n}`, lines 617–659):
  - `\label{Eq:mu4_f_Z2n}`: `centralMoment_four_booleanCube`,
    `IsFourierPair.centralMoment_four_booleanCube`.
  - `\label{Eq:mu5_f_Z2n}`: `centralMoment_five_booleanCube`,
    `IsFourierPair.centralMoment_five_booleanCube`.
  - `\label{Eq:mu6_f_Z2n}`: `centralMoment_six_booleanCube`,
    `IsFourierPair.centralMoment_six_booleanCube`, `sum_strictNonDCTuples_three_sq_eq`,
    `eqMu6LiteralRHS`, `eq_mu6_z2n_literal_counterexample`.
  - Remark 6 (lines 655–659): `sum_nonDC_sq_sq`, `sum_nonDC_sq_cube`,
    `centralMoment_four_eq_mu2_sq_add`, `centralMoment_five_eq_mu3_mul_mu2_add`,
    `centralMoment_six_eq_mu2_cube_add`, `annihTuples_append_pair`.

## Formalization Notes

* In Section 4.2, `\label{Eq:mu6_f_Z2n}` (line 645), the third term writes
  $90 \sum_{p \neq l, m \in \mathbb{Z}_2^n \setminus 0,\, l < m}
  \hat{f}_l^2 \hat{f}_m^2 \hat{f}_p^2$, overcounting by a factor of $3$ because each unordered
  triple $\{l, m, p\}$ is visited three times (choosing each element as $p$); the sharp
  coefficient is $30$ for free $p \notin \{l, m\}$, or $90$ for $l < m < p$. Verified on
  `BooleanCube 3` (`eq_mu6_z2n_literal_counterexample`: $\mu_6 = 183 \neq 363$).
-/

public section

namespace Papers.arxiv_2605_02248

open scoped BigOperators BooleanCubeOrder

/-! ### Higher-Order Multinomial Counting Lemmas -/

section HigherCounting

private lemma sum_annihSubsets_eq_sum_annihStrict {n k : ℕ}
    (G : Finset (BooleanCube n) → ℂ) :
    (∑ S ∈ Finset.univ.filter
        (fun S : Finset (BooleanCube n) ↦ 0 ∉ S ∧ S.card = k ∧ ∑ x ∈ S, x = 0), G S) =
      ∑ t ∈ annihStrictTuples n k, G (Finset.univ.image t) := by
  rw [sum_nonDCSubsets_eq_sum_strict (fun S ↦ ∑ x ∈ S, x = 0) G]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext t
  simp only [Finset.mem_filter, mem_strictNonDCTuples, mem_annihStrictTuples]
  constructor
  · rintro ⟨⟨hne, hst⟩, hsum⟩
    rw [Finset.sum_image (fun a _ b _ h ↦ hst.injective h)] at hsum
    exact ⟨hne, hst, hsum⟩
  · rintro ⟨hne, hst, hsum⟩
    exact ⟨⟨hne, hst⟩, (Finset.sum_image (fun a _ b _ h ↦ hst.injective h)).trans hsum⟩

private lemma sum_strictSubsets_eq {n k : ℕ} (G : Finset (BooleanCube n) → ℂ) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (BooleanCube n) ↦ 0 ∉ S ∧ S.card = k), G S) =
      ∑ t ∈ strictNonDCTuples n k, G (Finset.univ.image t) := by
  simpa using sum_nonDCSubsets_eq_sum_strict (n := n) (k := k) (fun _ ↦ True) G

private lemma mem_tupleSupp_iff {α : Type*} [DecidableEq α] {m : ℕ}
    {j : Fin m → α} {x : α} : x ∈ tupleSupp j ↔ ∃ q, j q = x := by
  rw [tupleSupp_def, Finset.mem_image]
  exact ⟨fun ⟨q, _, h⟩ ↦ ⟨q, h⟩, fun ⟨q, h⟩ ↦ ⟨q, Finset.mem_univ q, h⟩⟩

private lemma j_mem_tupleSupp {α : Type*} [DecidableEq α] {m : ℕ}
    (j : Fin m → α) (q : Fin m) : j q ∈ tupleSupp j :=
  mem_tupleSupp_iff.mpr ⟨q, rfl⟩

private lemma mem_tupleOddSupp_iff {α : Type*} [DecidableEq α] {m : ℕ}
    {j : Fin m → α} {x : α} :
    x ∈ tupleOddSupp j ↔ x ∈ tupleSupp j ∧ tupleMult j x % 2 = 1 := by
  rw [tupleOddSupp_def, Finset.mem_filter]

private lemma mem_tupleEvenSupp_iff {α : Type*} [DecidableEq α] {m : ℕ}
    {j : Fin m → α} {x : α} :
    x ∈ tupleEvenSupp j ↔ x ∈ tupleSupp j ∧ tupleMult j x % 2 = 0 := by
  rw [tupleEvenSupp_def, Finset.mem_filter]

private lemma tupleMult_pos_of_mem_supp {α : Type*} [DecidableEq α] {m : ℕ}
    {j : Fin m → α} {x : α} (hx : x ∈ tupleSupp j) : 1 ≤ tupleMult j x :=
  (mem_tupleSupp_iff_pos_mult j x).mp hx

private lemma tupleSupp_eq_of_insert_mult {α : Type*} [DecidableEq α] {m k : ℕ}
    (hk : 1 ≤ k) {j : Fin m → α} {r : α} {S : Finset α}
    (hrng : ∀ q, j q ∈ insert r S) (hmr : tupleMult j r = k)
    (hmS : ∀ x ∈ S, tupleMult j x = 1) :
    tupleSupp j = insert r S := by
  ext x
  constructor
  · intro hx
    rcases mem_tupleSupp_iff.mp hx with ⟨q, rfl⟩
    exact hrng q
  · intro hx
    rw [mem_tupleSupp_iff_pos_mult]
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · omega
    · rw [hmS x hxS]; omega

private lemma maps_tupleOddSupp_of_mem_annih {n m k : ℕ} :
    ∀ j ∈ (annihTuples n m).filter
      (fun j ↦ (tupleOddSupp j).card = m - 2 ∧ (tupleEvenSupp j).card = k),
      tupleOddSupp j ∈ Finset.univ.filter fun S : Finset (BooleanCube n) ↦
        0 ∉ S ∧ S.card = m - 2 ∧ ∑ x ∈ S, x = 0 := fun j hj ↦ by
  have hj' := Finset.mem_filter.mp hj
  have hja := (mem_annihTuples j).mp hj'.1
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ ?_, hj'.2.1, ?_⟩
  · rcases mem_tupleSupp_iff.mp (mem_tupleOddSupp_iff.mp h0).1 with ⟨q, hq⟩
    exact hja.1 q hq
  · rw [← sum_booleanCube_eq_sum_tupleOddSupp, hja.2]

private lemma maps_tupleEvenSupp_of_odd_zero {n m k : ℕ} :
    ∀ j ∈ (annihTuples n m).filter
      (fun j ↦ (tupleOddSupp j).card = 0 ∧ (tupleEvenSupp j).card = k),
      tupleEvenSupp j ∈ Finset.univ.filter fun S : Finset (BooleanCube n) ↦
        0 ∉ S ∧ S.card = k := fun j hj ↦ by
  have hj' := Finset.mem_filter.mp hj
  have hja := (mem_annihTuples j).mp hj'.1
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ ?_, hj'.2.2⟩
  rcases mem_tupleSupp_iff.mp (mem_tupleEvenSupp_iff.mp h0).1 with ⟨q, hq⟩
  exact hja.1 q hq

private lemma annih_of_even_mults {n m : ℕ} {S : Finset (BooleanCube n)} (hS0 : 0 ∉ S)
    {j : Fin m → BooleanCube n} (hrng : ∀ q, j q ∈ S)
    (hm_pos : ∀ x ∈ S, 1 ≤ tupleMult j x) (hm_even : ∀ x ∈ S, tupleMult j x % 2 = 0) :
    j ∈ annihTuples n m ∧ tupleOddSupp j = ∅ ∧ tupleEvenSupp j = S := by
  have hsupp : tupleSupp j = S := Finset.Subset.antisymm
    (fun x hx ↦ by rcases mem_tupleSupp_iff.mp hx with ⟨q, rfl⟩; exact hrng q)
    (fun x hx ↦ (mem_tupleSupp_iff_pos_mult j x).mpr (hm_pos x hx))
  have hne : ∀ q, j q ≠ 0 := fun q hq0 ↦ hS0 (hq0 ▸ hrng q)
  have hodd : tupleOddSupp j = ∅ := by
    rw [tupleOddSupp_def, Finset.filter_eq_empty_iff, hsupp]
    intro x hx; rw [hm_even x hx]; decide
  have heven : tupleEvenSupp j = S := by
    rw [tupleEvenSupp_def, hsupp, Finset.filter_eq_self.mpr (fun x hx ↦ hm_even x hx)]
  have hsum : ∑ q, j q = 0 := by
    rw [sum_booleanCube_eq_sum_tupleOddSupp, hodd, Finset.sum_empty]
  exact ⟨(mem_annihTuples j).mpr ⟨hne, hsum⟩, hodd, heven⟩

private lemma mult_eq_two_of_odd_zero_card {n m k : ℕ} (hm : m = 2 * k)
    {S : Finset (BooleanCube n)} (hSc : S.card = k) {j : Fin m → BooleanCube n}
    (hc0 : (tupleOddSupp j).card = 0) (hev : tupleEvenSupp j = S) :
    ∀ x ∈ S, tupleMult j x = 2 := by
  have hodd : tupleOddSupp j = ∅ := Finset.card_eq_zero.mp hc0
  have hsupp : tupleSupp j = S := by
    rw [tupleSupp_eq_odd_union_even, hodd, hev, Finset.empty_union]
  have hm_sum : ∑ x ∈ S, tupleMult j x = 2 * S.card := by
    rw [hSc, ← hm, ← hsupp, sum_tupleMult_eq]
  refine eq_of_le_sum_eq_mul_card (fun x hx ↦ ?_) hm_sum
  have hx_ev : x ∈ tupleEvenSupp j := hev ▸ hx
  have hp := tupleMult_pos_of_mem_supp (mem_tupleEvenSupp_iff.mp hx_ev).1
  have he := (mem_tupleEvenSupp_iff.mp hx_ev).2
  omega

/-- Pattern `[3, 1, ..., 1]`: tuples in `annihTuples n m` ($m \ge 3$) having $m - 2$ odd-support
elements and $0$ even-support elements sum to
$\binom{m}{3}(m-3)! \sum_{t \in \mathrm{annihStrictTuples}\ n\ (m-2)}
\sum_{q \in \mathrm{im}(t)} g(q)^2 \prod_i g(t_i)$. -/
theorem sum_annih_odd_plus_two {n m : ℕ} (hm : 3 ≤ m) (g : BooleanCube n → ℂ) :
    (∑ j ∈ (annihTuples n m).filter
        (fun j ↦ (tupleOddSupp j).card = m - 2 ∧ (tupleEvenSupp j).card = 0),
      ∏ q : Fin m, g (j q)) =
      ((Nat.choose m 3 * (m - 3).factorial : ℕ) : ℂ) *
        ∑ t ∈ annihStrictTuples n (m - 2),
          ∑ q ∈ Finset.univ.image t, g q ^ 2 * ∏ i : Fin (m - 2), g (t i) := by
  let F := (annihTuples n m).filter
    (fun j ↦ (tupleOddSupp j).card = m - 2 ∧ (tupleEvenSupp j).card = 0)
  let T : Finset (Finset (BooleanCube n)) :=
    Finset.univ.filter fun S ↦ 0 ∉ S ∧ S.card = m - 2 ∧ ∑ x ∈ S, x = 0
  rw [← Finset.sum_fiberwise_of_maps_to (maps_tupleOddSupp_of_mem_annih (n := n) (m := m) (k := 0))]
  have hfib : ∀ S ∈ T,
      (∑ j ∈ F.filter (fun j ↦ tupleOddSupp j = S), ∏ q : Fin m, g (j q)) =
        ((Nat.choose m 3 * (m - 3).factorial : ℕ) : ℂ) *
          ∑ q ∈ S, g q ^ 2 * ∏ x ∈ S, g x := fun S hS ↦ by
    have hS' := (Finset.mem_filter.mp hS).2
    let piece : BooleanCube n → Finset (Fin m → BooleanCube n) := fun r ↦
      Finset.univ.filter fun j : Fin m → BooleanCube n ↦
        (∀ q, j q ∈ insert r (S.erase r)) ∧ tupleMult j r = 3 ∧
          ∀ x ∈ S.erase r, tupleMult j x = 1
    have hdisj : (S : Set (BooleanCube n)).PairwiseDisjoint piece := by
      intro r₁ hr₁ r₂ hr₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      have hm1 := (Finset.mem_filter.mp hj₁).2.2.1
      have hm2 := (Finset.mem_filter.mp hj₂).2.2.2 r₁ (Finset.mem_erase.mpr ⟨hne, hr₁⟩)
      omega
    have hpart : F.filter (fun j ↦ tupleOddSupp j = S) = S.biUnion piece := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, F, piece,
        mem_annihTuples]
      constructor
      · rintro ⟨⟨⟨hne, _⟩, hc1, hc2⟩, rfl⟩
        have heven : tupleEvenSupp j = ∅ := Finset.card_eq_zero.mp hc2
        have hsupp : tupleSupp j = tupleOddSupp j := by
          rw [tupleSupp_eq_odd_union_even, heven, Finset.union_empty]
        have hsum_m := sum_tupleMult_eq j
        rw [hsupp] at hsum_m
        rcases exists_unique_three_of_odd_sum
            (fun x hx ↦ ⟨tupleMult_pos_of_mem_supp (hsupp ▸ hx), (mem_tupleOddSupp_iff.mp hx).2⟩)
            (by omega : ∑ x ∈ tupleOddSupp j, tupleMult j x = (tupleOddSupp j).card + 2) with
          ⟨r, hr, hr3, hrest⟩
        refine ⟨r, hr, fun q ↦ ?_, hr3, hrest⟩
        rw [Finset.insert_erase hr, ← hsupp]
        exact j_mem_tupleSupp j q
      · rintro ⟨r, hrS, hrng, hr3, hrest⟩
        have hsupp : tupleSupp j = S := by
          rw [tupleSupp_eq_of_insert_mult (by omega) hrng hr3 hrest, Finset.insert_erase hrS]
        have hodd : tupleOddSupp j = S := by
          ext x; simp only [tupleOddSupp_def, Finset.mem_filter, hsupp]
          refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
          by_cases hxr : x = r
          · subst hxr; rw [hr3]
          · rw [hrest x (Finset.mem_erase.mpr ⟨hxr, hx⟩)]
        have heven : tupleEvenSupp j = ∅ := by
          rw [tupleEvenSupp_def, Finset.filter_eq_empty_iff, hsupp]
          intro x hx
          by_cases hxr : x = r
          · subst hxr; rw [hr3]; decide
          · rw [hrest x (Finset.mem_erase.mpr ⟨hxr, hx⟩)]; decide
        exact ⟨⟨⟨fun q hq0 ↦ hS'.1 (hsupp ▸ hq0 ▸ j_mem_tupleSupp j q), by
            rw [sum_booleanCube_eq_sum_tupleOddSupp, hodd, hS'.2.2]⟩,
          by rw [hodd, hS'.2.1], by rw [heven, Finset.card_empty]⟩, hodd⟩
    rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hrS ↦ ?_
    have hcard : (piece r).card = Nat.choose m 3 * (m - 3).factorial := by
      refine card_filter_single_mult_and_distinct hm r (S.erase r) (Finset.notMem_erase r S) ?_
      rw [Finset.card_erase_of_mem hrS, hS'.2.1]; omega
    have hprod : ∀ j ∈ piece r, ∏ q : Fin m, g (j q) = g r ^ 2 * ∏ x ∈ S, g x := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      have hsupp : tupleSupp j = insert r (S.erase r) :=
        tupleSupp_eq_of_insert_mult (by omega) hj'.1 hj'.2.1 hj'.2.2
      rw [prod_eq_prod_pow_tupleMult, hsupp, Finset.prod_insert (Finset.notMem_erase r S),
        hj'.2.1, Finset.prod_congr rfl fun x hx ↦ by rw [hj'.2.2 x hx, pow_one],
        ← Finset.mul_prod_erase S g hrS]
      ring
    rw [Finset.sum_congr rfl hprod, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
  congr 1
  rw [sum_annihSubsets_eq_sum_annihStrict fun S ↦ ∑ q ∈ S, g q ^ 2 * ∏ x ∈ S, g x]
  refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.prod_image (fun a _ b _ h ↦ ((mem_annihStrictTuples t).mp ht).2.1.injective h)]

/-- Pattern `[2, 1, ..., 1]`: tuples in `annihTuples n m` ($m \ge 2$) having $m - 2$ odd-support
elements and $1$ even-support element sum to
$\binom{m}{2}(m-2)! \sum_{t \in \mathrm{annihStrictTuples}\ n\ (m-2)}
\sum_{q \in \mathrm{nonDC}(n) \setminus \mathrm{im}(t)} g(q)^2 \prod_i g(t_i)$. -/
theorem sum_annih_odd_and_one_even {n m : ℕ} (hm : 2 ≤ m) (g : BooleanCube n → ℂ) :
    (∑ j ∈ (annihTuples n m).filter
        (fun j ↦ (tupleOddSupp j).card = m - 2 ∧ (tupleEvenSupp j).card = 1),
      ∏ q : Fin m, g (j q)) =
      ((Nat.choose m 2 * (m - 2).factorial : ℕ) : ℂ) *
        ∑ t ∈ annihStrictTuples n (m - 2),
          ∑ q ∈ nonDC n \ Finset.univ.image t, g q ^ 2 * ∏ i : Fin (m - 2), g (t i) := by
  let F := (annihTuples n m).filter
    (fun j ↦ (tupleOddSupp j).card = m - 2 ∧ (tupleEvenSupp j).card = 1)
  let T : Finset (Finset (BooleanCube n)) :=
    Finset.univ.filter fun S ↦ 0 ∉ S ∧ S.card = m - 2 ∧ ∑ x ∈ S, x = 0
  rw [← Finset.sum_fiberwise_of_maps_to (maps_tupleOddSupp_of_mem_annih (n := n) (m := m) (k := 1))]
  have hfib : ∀ S ∈ T,
      (∑ j ∈ F.filter (fun j ↦ tupleOddSupp j = S), ∏ q : Fin m, g (j q)) =
        ((Nat.choose m 2 * (m - 2).factorial : ℕ) : ℂ) *
          ∑ q ∈ nonDC n \ S, g q ^ 2 * ∏ x ∈ S, g x := fun S hS ↦ by
    have hS' := (Finset.mem_filter.mp hS).2
    let piece : BooleanCube n → Finset (Fin m → BooleanCube n) := fun r ↦
      Finset.univ.filter fun j : Fin m → BooleanCube n ↦
        (∀ p, j p ∈ insert r S) ∧ tupleMult j r = 2 ∧ ∀ x ∈ S, tupleMult j x = 1
    have hdisj : ((nonDC n \ S : Finset (BooleanCube n)) : Set (BooleanCube n)).PairwiseDisjoint
        piece := by
      intro r₁ hr₁ r₂ hr₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      have hm1 := (Finset.mem_filter.mp hj₁).2.2.1
      have hj₂' := (Finset.mem_filter.mp hj₂).2
      have hsupp2 := tupleSupp_eq_of_insert_mult (by omega) hj₂'.1 hj₂'.2.1 hj₂'.2.2
      have hmem1 : r₁ ∈ insert r₂ S := hsupp2 ▸ (mem_tupleSupp_iff_pos_mult j r₁).mpr (by omega)
      rcases Finset.mem_insert.mp hmem1 with rfl | hr1S
      · exact hne rfl
      · exact (Finset.mem_sdiff.mp hr₁).2 hr1S
    have hpart : F.filter (fun j ↦ tupleOddSupp j = S) = (nonDC n \ S).biUnion piece := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, F, piece,
        mem_annihTuples]
      constructor
      · rintro ⟨⟨⟨hne, _⟩, hc1, hc2⟩, rfl⟩
        rcases Finset.card_eq_one.mp hc2 with ⟨r, hr_eq⟩
        have hr_ev : r ∈ tupleEvenSupp j := hr_eq ▸ Finset.mem_singleton_self r
        have hr_supp : r ∈ tupleSupp j := (mem_tupleEvenSupp_iff.mp hr_ev).1
        have hr_ne0 : r ≠ 0 := by
          rcases mem_tupleSupp_iff.mp hr_supp with ⟨p, rfl⟩; exact hne p
        have hr_not_odd : r ∉ tupleOddSupp j := fun h ↦
          Finset.disjoint_left.mp (disjoint_tupleOddSupp_evenSupp j) h hr_ev
        have hmr_ge : 2 ≤ tupleMult j r := by
          have hp := tupleMult_pos_of_mem_supp hr_supp
          have he := (mem_tupleEvenSupp_iff.mp hr_ev).2; omega
        have hsum_all : ∑ x ∈ tupleOddSupp j, tupleMult j x + tupleMult j r = m := by
          have hdis : Disjoint (tupleOddSupp j) ({r} : Finset (BooleanCube n)) :=
            hr_eq ▸ disjoint_tupleOddSupp_evenSupp j
          have hm_eq := sum_tupleMult_eq j
          rw [tupleSupp_eq_odd_union_even, hr_eq, Finset.sum_union hdis, Finset.sum_singleton]
            at hm_eq
          exact hm_eq
        have hodd_ge : (tupleOddSupp j).card ≤ ∑ x ∈ tupleOddSupp j, tupleMult j x := by
          simpa using Finset.sum_le_sum fun x hx ↦
            tupleMult_pos_of_mem_supp (mem_tupleOddSupp_iff.mp hx).1
        have hmr2 : tupleMult j r = 2 := by omega
        have hodd1 : ∀ x ∈ tupleOddSupp j, tupleMult j x = 1 :=
          eq_of_le_sum_eq_mul_card
            (fun x hx ↦ tupleMult_pos_of_mem_supp (mem_tupleOddSupp_iff.mp hx).1)
            (by rw [one_mul]; omega)
        refine ⟨r, Finset.mem_sdiff.mpr ⟨(mem_nonDC r).mpr hr_ne0, hr_not_odd⟩, fun p ↦ ?_,
          hmr2, hodd1⟩
        have hp_supp := j_mem_tupleSupp j p
        rwa [tupleSupp_eq_odd_union_even, hr_eq, Finset.union_comm, Finset.singleton_union]
          at hp_supp
      · rintro ⟨r, hr_sdiff, hrng, hr2, hmS⟩
        have hr_ne0 : r ≠ 0 := (mem_nonDC r).mp (Finset.mem_sdiff.mp hr_sdiff).1
        have hsupp := tupleSupp_eq_of_insert_mult (by omega) hrng hr2 hmS
        have hne : ∀ p, j p ≠ 0 := fun p hp0 ↦ by
          have h0_mem : (0 : BooleanCube n) ∈ insert r S :=
            hsupp ▸ hp0 ▸ j_mem_tupleSupp j p
          rcases Finset.mem_insert.mp h0_mem with h0r | h0S
          · exact hr_ne0 h0r.symm
          · exact hS'.1 h0S
        have hodd : tupleOddSupp j = S := by
          ext x; simp only [tupleOddSupp_def, Finset.mem_filter, hsupp, Finset.mem_insert]
          exact ⟨fun ⟨h, hm⟩ ↦ h.elim (fun hxr ↦ by subst hxr; omega) id,
            fun hx ↦ ⟨Or.inr hx, by rw [hmS x hx]⟩⟩
        have heven : tupleEvenSupp j = {r} := by
          ext x
          simp only [tupleEvenSupp_def, Finset.mem_filter, hsupp, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun ⟨h, hm⟩ ↦ h.elim id (fun hx ↦ by rw [hmS x hx] at hm; omega),
            fun hx ↦ ⟨Or.inl hx, by rw [hx, hr2]⟩⟩
        exact ⟨⟨⟨hne, by rw [sum_booleanCube_eq_sum_tupleOddSupp, hodd, hS'.2.2]⟩,
          by rw [hodd, hS'.2.1], by rw [heven, Finset.card_singleton]⟩, hodd⟩
    rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr_sdiff ↦ ?_
    have hrS : r ∉ S := (Finset.mem_sdiff.mp hr_sdiff).2
    have hcard := card_filter_single_mult_and_distinct hm r S hrS hS'.2.1
    have hprod : ∀ j ∈ piece r, ∏ p : Fin m, g (j p) = g r ^ 2 * ∏ x ∈ S, g x := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      rw [prod_eq_prod_pow_tupleMult,
        tupleSupp_eq_of_insert_mult (by omega) hj'.1 hj'.2.1 hj'.2.2,
        Finset.prod_insert hrS, hj'.2.1]
      congr 1
      exact Finset.prod_congr rfl fun x hx ↦ by rw [hj'.2.2 x hx, pow_one]
    rw [Finset.sum_congr rfl hprod, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
  congr 1
  rw [sum_annihSubsets_eq_sum_annihStrict fun S ↦ ∑ q ∈ nonDC n \ S, g q ^ 2 * ∏ x ∈ S, g x]
  refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.prod_image (fun a _ b _ h ↦ ((mem_annihStrictTuples t).mp ht).2.1.injective h)]

private lemma card_two_vals_fiber_of_mem_even_two {n m : ℕ} (hm_even : m % 2 = 0)
    (a b : BooleanCube n) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (k : ℕ) (hk : 1 ≤ k)
    (hkm : k < m) (hk_even : k % 2 = 0) :
    ((annihTuples n m).filter (fun j ↦ (tupleOddSupp j).card = 0 ∧
        tupleEvenSupp j = {a, b} ∧ tupleMult j a = k)).card = Nat.choose m k := by
  have hS0 : (0 : BooleanCube n) ∉ ({a, b} : Finset (BooleanCube n)) := by
    simp [ha0.symm, hb0.symm]
  have heq : (annihTuples n m).filter (fun j ↦ (tupleOddSupp j).card = 0 ∧
        tupleEvenSupp j = {a, b} ∧ tupleMult j a = k) =
      Finset.univ.filter (fun j : Fin m → BooleanCube n ↦
        (∀ q, j q = a ∨ j q = b) ∧ tupleMult j a = k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hc0, hev, hma⟩
      have hsupp : tupleSupp j = {a, b} := by
        rw [tupleSupp_eq_odd_union_even, Finset.card_eq_zero.mp hc0, hev, Finset.empty_union]
      refine ⟨fun q ↦ ?_, hma⟩
      have hmem := j_mem_tupleSupp j q
      rwa [hsupp, Finset.mem_insert, Finset.mem_singleton] at hmem
    · rintro ⟨hrng, hma⟩
      have hrngS : ∀ q, j q ∈ ({a, b} : Finset (BooleanCube n)) := fun q ↦ by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hrng q
      have hsupp_sub : tupleSupp j ⊆ {a, b} := fun x hx ↦ by
        rcases mem_tupleSupp_iff.mp hx with ⟨q, rfl⟩; exact hrngS q
      have hm_sum : tupleMult j a + tupleMult j b = m := by
        rw [← Finset.sum_pair hab, ← Finset.sum_subset hsupp_sub fun x _ hx ↦ by
          by_contra h0; exact hx ((mem_tupleSupp_iff_pos_mult j x).mpr (by omega)),
          sum_tupleMult_eq]
      have hmb : tupleMult j b = m - k := by omega
      have hpos : ∀ x ∈ ({a, b} : Finset (BooleanCube n)), 1 ≤ tupleMult j x := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · omega
        · rw [Finset.mem_singleton.mp hx']; omega
      have hev : ∀ x ∈ ({a, b} : Finset (BooleanCube n)), tupleMult j x % 2 = 0 := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · omega
        · rw [Finset.mem_singleton.mp hx']; omega
      rcases annih_of_even_mults hS0 hrngS hpos hev with ⟨hja, hodd, heven⟩
      exact ⟨hja, by rw [hodd, Finset.card_empty], heven, hma⟩
  rw [heq]
  exact card_filter_two_vals (by omega) hab

private lemma prod_even_two_vals {n m k : ℕ} {a b : BooleanCube n} (hab : a ≠ b)
    {j : Fin m → BooleanCube n} (hc0 : (tupleOddSupp j).card = 0)
    (hev : tupleEvenSupp j = {a, b}) (hma : tupleMult j a = k) (g : BooleanCube n → ℂ) :
    ∏ q : Fin m, g (j q) = g a ^ k * g b ^ (m - k) := by
  have hsupp : tupleSupp j = {a, b} := by
    rw [tupleSupp_eq_odd_union_even, Finset.card_eq_zero.mp hc0, hev, Finset.empty_union]
  have hm_sum : tupleMult j a + tupleMult j b = m := by
    rw [← Finset.sum_pair hab, ← hsupp, sum_tupleMult_eq]
  rw [prod_eq_prod_pow_tupleMult, hsupp, Finset.prod_pair hab, hma,
    show tupleMult j b = m - k by omega]

/-- Pattern `[2, 2]` at $m = 4$: tuples in `annihTuples n 4` having $0$ odd-support elements and
$2$ even-support elements sum to
$6 \sum_{t \in \mathrm{strictNonDCTuples}\ n\ 2} g(t_0)^2 g(t_1)^2$. -/
theorem sum_annih_four_zero_two {n : ℕ} (g : BooleanCube n → ℂ) :
    (∑ j ∈ (annihTuples n 4).filter
        (fun j ↦ (tupleOddSupp j).card = 0 ∧ (tupleEvenSupp j).card = 2),
      ∏ q : Fin 4, g (j q)) =
      6 * ∑ t ∈ strictNonDCTuples n 2, g (t 0) ^ 2 * g (t 1) ^ 2 := by
  let F := (annihTuples n 4).filter
    (fun j ↦ (tupleOddSupp j).card = 0 ∧ (tupleEvenSupp j).card = 2)
  let T : Finset (Finset (BooleanCube n)) := Finset.univ.filter fun S ↦ 0 ∉ S ∧ S.card = 2
  rw [← Finset.sum_fiberwise_of_maps_to (maps_tupleEvenSupp_of_odd_zero (n := n) (m := 4) (k := 2))]
  have hfib : ∀ S ∈ T,
      (∑ j ∈ F.filter (fun j ↦ tupleEvenSupp j = S), ∏ q : Fin 4, g (j q)) =
        6 * ∏ x ∈ S, g x ^ 2 := fun S hS ↦ by
    have hS' := (Finset.mem_filter.mp hS).2
    rcases Finset.card_eq_two.mp hS'.2 with ⟨a, b, hab, rfl⟩
    have ha0 : a ≠ 0 := fun h ↦ hS'.1 (h ▸ Finset.mem_insert_self a {b})
    have hb0 : b ≠ 0 := fun h ↦ hS'.1 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hfeq : F.filter (fun j ↦ tupleEvenSupp j = {a, b}) =
        (annihTuples n 4).filter (fun j ↦ (tupleOddSupp j).card = 0 ∧
          tupleEvenSupp j = {a, b} ∧ tupleMult j a = 2) := by
      ext j; simp only [Finset.mem_filter, F]
      exact ⟨fun ⟨⟨hja, hc0, _⟩, hev⟩ ↦ ⟨hja, hc0, hev,
          mult_eq_two_of_odd_zero_card rfl (Finset.card_pair hab) hc0 hev a
            (Finset.mem_insert_self a {b})⟩,
        fun ⟨hja, hc0, hev, _⟩ ↦ ⟨⟨hja, hc0, hev ▸ Finset.card_pair hab⟩, hev⟩⟩
    rw [hfeq]
    have hcard : ((annihTuples n 4).filter (fun j ↦ (tupleOddSupp j).card = 0 ∧
        tupleEvenSupp j = {a, b} ∧ tupleMult j a = 2)).card = 6 :=
      (card_two_vals_fiber_of_mem_even_two (m := 4) (by decide) a b ha0 hb0 hab 2
        (by decide) (by decide) (by decide)).trans (by decide)
    have hprod : ∀ j ∈ (annihTuples n 4).filter (fun j ↦ (tupleOddSupp j).card = 0 ∧
        tupleEvenSupp j = {a, b} ∧ tupleMult j a = 2),
        ∏ q : Fin 4, g (j q) = ∏ x ∈ ({a, b} : Finset (BooleanCube n)), g x ^ 2 := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      rw [prod_even_two_vals hab hj'.1 hj'.2.1 hj'.2.2, Finset.prod_pair hab]
    rw [Finset.sum_congr rfl hprod, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, sum_strictSubsets_eq]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.prod_image (fun a _ b _ h ↦ ((mem_strictNonDCTuples t).mp ht).2.injective h),
    Fin.prod_univ_two]

/-- Pattern `[4, 2]` / `[2, 4]` at $m = 6$: tuples in `annihTuples n 6` having $0$ odd-support
elements and $2$ even-support elements sum to
$15 \sum_{t \in \mathrm{strictNonDCTuples}\ n\ 2} \sum_{p \in \mathrm{im}(t)}
g(t_0)^2 g(t_1)^2 g(p)^2$. -/
theorem sum_annih_six_zero_two {n : ℕ} (g : BooleanCube n → ℂ) :
    (∑ j ∈ (annihTuples n 6).filter
        (fun j ↦ (tupleOddSupp j).card = 0 ∧ (tupleEvenSupp j).card = 2),
      ∏ q : Fin 6, g (j q)) =
      15 * ∑ t ∈ strictNonDCTuples n 2,
        ∑ p ∈ Finset.univ.image t, g (t 0) ^ 2 * g (t 1) ^ 2 * g p ^ 2 := by
  let F := (annihTuples n 6).filter
    (fun j ↦ (tupleOddSupp j).card = 0 ∧ (tupleEvenSupp j).card = 2)
  let T : Finset (Finset (BooleanCube n)) := Finset.univ.filter fun S ↦ 0 ∉ S ∧ S.card = 2
  rw [← Finset.sum_fiberwise_of_maps_to (maps_tupleEvenSupp_of_odd_zero (n := n) (m := 6) (k := 2))]
  have hfib : ∀ S ∈ T,
      (∑ j ∈ F.filter (fun j ↦ tupleEvenSupp j = S), ∏ q : Fin 6, g (j q)) =
        15 * ∑ p ∈ S, (∏ x ∈ S, g x ^ 2) * g p ^ 2 := fun S hS ↦ by
    have hS' := (Finset.mem_filter.mp hS).2
    rcases Finset.card_eq_two.mp hS'.2 with ⟨a, b, hab, rfl⟩
    have ha0 : a ≠ 0 := fun h ↦ hS'.1 (h ▸ Finset.mem_insert_self a {b})
    have hb0 : b ≠ 0 := fun h ↦ hS'.1 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    let F4 := (annihTuples n 6).filter (fun j ↦ (tupleOddSupp j).card = 0 ∧
      tupleEvenSupp j = {a, b} ∧ tupleMult j a = 4)
    let F2 := (annihTuples n 6).filter (fun j ↦ (tupleOddSupp j).card = 0 ∧
      tupleEvenSupp j = {a, b} ∧ tupleMult j a = 2)
    have hdisj : Disjoint F4 F2 := Finset.disjoint_left.mpr fun j h4 h2 ↦ by
      have hm4 := (Finset.mem_filter.mp h4).2.2.2
      have hm2 := (Finset.mem_filter.mp h2).2.2.2
      omega
    have hpart : F.filter (fun j ↦ tupleEvenSupp j = {a, b}) = F4 ∪ F2 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_union, F, F4, F2]
      constructor
      · rintro ⟨⟨hja, hc0, _⟩, hev⟩
        have hsupp : tupleSupp j = {a, b} := by
          rw [tupleSupp_eq_odd_union_even, Finset.card_eq_zero.mp hc0, hev, Finset.empty_union]
        have hm_sum : tupleMult j a + tupleMult j b = 6 := by
          rw [← Finset.sum_pair hab, ← hsupp, sum_tupleMult_eq]
        have ha_ev : a ∈ tupleEvenSupp j := hev ▸ Finset.mem_insert_self a {b}
        have hb_ev : b ∈ tupleEvenSupp j :=
          hev ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have hpa := tupleMult_pos_of_mem_supp (mem_tupleEvenSupp_iff.mp ha_ev).1
        have hpb := tupleMult_pos_of_mem_supp (mem_tupleEvenSupp_iff.mp hb_ev).1
        have hea := (mem_tupleEvenSupp_iff.mp ha_ev).2
        have heb := (mem_tupleEvenSupp_iff.mp hb_ev).2
        rcases (by omega : tupleMult j a = 4 ∨ tupleMult j a = 2) with hm4 | hm2
        · exact Or.inl ⟨hja, hc0, hev, hm4⟩
        · exact Or.inr ⟨hja, hc0, hev, hm2⟩
      · rintro (⟨hja, hc0, hev, _⟩ | ⟨hja, hc0, hev, _⟩) <;>
          exact ⟨⟨hja, hc0, hev ▸ Finset.card_pair hab⟩, hev⟩
    have hc4 : F4.card = 15 :=
      (card_two_vals_fiber_of_mem_even_two (m := 6) (by decide) a b ha0 hb0 hab 4
        (by decide) (by decide) (by decide)).trans (by decide)
    have hc2 : F2.card = 15 :=
      (card_two_vals_fiber_of_mem_even_two (m := 6) (by decide) a b ha0 hb0 hab 2
        (by decide) (by decide) (by decide)).trans (by decide)
    have hp4 : ∀ j ∈ F4, ∏ q : Fin 6, g (j q) = g a ^ 4 * g b ^ 2 := fun j hj ↦
      have hj' := (Finset.mem_filter.mp hj).2; prod_even_two_vals hab hj'.1 hj'.2.1 hj'.2.2 g
    have hp2 : ∀ j ∈ F2, ∏ q : Fin 6, g (j q) = g a ^ 2 * g b ^ 4 := fun j hj ↦
      have hj' := (Finset.mem_filter.mp hj).2; prod_even_two_vals hab hj'.1 hj'.2.1 hj'.2.2 g
    rw [hpart, Finset.sum_union hdisj, Finset.sum_congr rfl hp4, Finset.sum_congr rfl hp2,
      Finset.sum_const, Finset.sum_const, hc4, hc2, nsmul_eq_mul, nsmul_eq_mul,
      Finset.sum_pair hab, Finset.prod_pair hab]
    push_cast; ring
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, sum_strictSubsets_eq]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.prod_image (fun a _ b _ h ↦ ((mem_strictNonDCTuples t).mp ht).2.injective h),
    Fin.prod_univ_two]

private lemma card_filter_three_vals_two {α : Type*} [Fintype α] [DecidableEq α]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ.filter fun j : Fin 6 → α ↦
      (∀ q, j q = a ∨ j q = b ∨ j q = c) ∧ tupleMult j a = 2 ∧ tupleMult j b = 2).card = 90 := by
  classical
  let U : Finset (Fin 6) := Finset.univ
  let P : Finset (Σ A : Finset (Fin 6), Finset (Fin 6)) :=
    (U.powersetCard 2).sigma fun A ↦ (U \ A).powersetCard 2
  have hP : P.card = 90 := by
    have hsub : ∀ A ∈ U.powersetCard 2, ((U \ A).powersetCard 2).card = 6 := fun A hA ↦ by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hA).2]; decide
    rw [Finset.card_sigma, Finset.sum_congr rfl hsub, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; decide
  have heq_ab : ∀ {A B : Finset (Fin 6)}, Disjoint A B →
      (U.filter fun q ↦ (if q ∈ A then a else if q ∈ B then b else c) = a) = A ∧
      (U.filter fun q ↦ (if q ∈ A then a else if q ∈ B then b else c) = b) = B := by
    intro A B hdisj
    constructor <;> ext q <;>
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] <;>
      split_ifs with h1 h2
    · simp [h1]
    · exact iff_of_false hab.symm h1
    · exact iff_of_false hac.symm h1
    · exact ⟨fun h ↦ absurd h hab, fun hq ↦ absurd hq (Finset.disjoint_left.mp hdisj h1)⟩
    · simp [h2]
    · exact iff_of_false hbc.symm h2
  refine (Finset.card_bij'
    (fun j _ ↦ ⟨U.filter fun q ↦ j q = a, U.filter fun q ↦ j q = b⟩)
    (fun p _ q ↦ if q ∈ p.1 then a else if q ∈ p.2 then b else c)
    ?_ ?_ ?_ ?_).trans hP
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_powersetCard.mpr ⟨fun q hq ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, ?_⟩, ?_⟩⟩
    · rw [← tupleMult_def]; exact hj'.2.1
    · intro hqa
      exact hab ((Finset.mem_filter.mp hqa).2.symm.trans (Finset.mem_filter.mp hq).2)
    · rw [← tupleMult_def]; exact hj'.2.2
  · intro p hp
    have hp' := Finset.mem_sigma.mp hp
    have hpA := Finset.mem_powersetCard.mp hp'.1
    have hpB := Finset.mem_powersetCard.mp hp'.2
    have hdisj : Disjoint p.1 p.2 := Finset.disjoint_left.mpr fun q hqA hqB ↦
      (Finset.mem_sdiff.mp (hpB.1 hqB)).2 hqA
    obtain ⟨ha_eq, hb_eq⟩ := heq_ab hdisj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q ↦ ?_, ?_, ?_⟩
    · dsimp only; split_ifs <;> tauto
    · rw [tupleMult_def, ha_eq]; exact hpA.2
    · rw [tupleMult_def, hb_eq]; exact hpB.2
  · intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    funext q; dsimp only
    rcases hj'.1 q with h | h | h
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩) hn),
        h]
    · have h1 : q ∉ U.filter (fun q ↦ j q = a) := fun hmem ↦
        hab ((Finset.mem_filter.mp hmem).2.symm.trans h)
      have h2 : q ∈ U.filter (fun q ↦ j q = b) := Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩
      simp [h1, h2, h]
    · have h1 : q ∉ U.filter (fun q ↦ j q = a) := fun hmem ↦
        hac ((Finset.mem_filter.mp hmem).2.symm.trans h)
      have h2 : q ∉ U.filter (fun q ↦ j q = b) := fun hmem ↦
        hbc ((Finset.mem_filter.mp hmem).2.symm.trans h)
      simp [h1, h2, h]
  · intro p hp
    have hpB := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2).1
    have hdisj : Disjoint p.1 p.2 := Finset.disjoint_left.mpr fun q hqA hqB ↦
      (Finset.mem_sdiff.mp (hpB hqB)).2 hqA
    obtain ⟨ha_eq, hb_eq⟩ := heq_ab hdisj
    exact Sigma.ext ha_eq (heq_of_eq hb_eq)

private lemma triple_mult_two_of_eq {n : ℕ} {a b c : BooleanCube n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {j : Fin 6 → BooleanCube n}
    (hrng : ∀ q, j q = a ∨ j q = b ∨ j q = c) (hma : tupleMult j a = 2)
    (hmb : tupleMult j b = 2) : tupleMult j c = 2 ∧ tupleSupp j = {a, b, c} := by
  have hsupp_sub : tupleSupp j ⊆ {a, b, c} := fun x hx ↦ by
    rcases mem_tupleSupp_iff.mp hx with ⟨q, rfl⟩; simpa using hrng q
  have hm_sum : tupleMult j a + tupleMult j b + tupleMult j c = 6 := by
    have hsum_3 : ∑ x ∈ ({a, b, c} : Finset (BooleanCube n)), tupleMult j x =
        tupleMult j a + tupleMult j b + tupleMult j c := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
    rw [← hsum_3, ← Finset.sum_subset hsupp_sub fun x _ hx ↦ by
      by_contra h0; exact hx ((mem_tupleSupp_iff_pos_mult j x).mpr (by omega)), sum_tupleMult_eq]
  have hmc : tupleMult j c = 2 := by omega
  refine ⟨hmc, Finset.Subset.antisymm hsupp_sub fun x hx ↦ ?_⟩
  rw [mem_tupleSupp_iff_pos_mult]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> omega

/-- Pattern `[2, 2, 2]` at $m = 6$: tuples in `annihTuples n 6` having $0$ odd-support
elements and $3$ even-support elements sum to
$90 \sum_{t \in \mathrm{strictNonDCTuples}\ n\ 3} g(t_0)^2 g(t_1)^2 g(t_2)^2$. -/
theorem sum_annih_six_zero_three {n : ℕ} (g : BooleanCube n → ℂ) :
    (∑ j ∈ (annihTuples n 6).filter
        (fun j ↦ (tupleOddSupp j).card = 0 ∧ (tupleEvenSupp j).card = 3),
      ∏ q : Fin 6, g (j q)) =
      90 * ∑ t ∈ strictNonDCTuples n 3, g (t 0) ^ 2 * g (t 1) ^ 2 * g (t 2) ^ 2 := by
  let F := (annihTuples n 6).filter
    (fun j ↦ (tupleOddSupp j).card = 0 ∧ (tupleEvenSupp j).card = 3)
  let T : Finset (Finset (BooleanCube n)) := Finset.univ.filter fun S ↦ 0 ∉ S ∧ S.card = 3
  rw [← Finset.sum_fiberwise_of_maps_to (maps_tupleEvenSupp_of_odd_zero (n := n) (m := 6) (k := 3))]
  have hfib : ∀ S ∈ T,
      (∑ j ∈ F.filter (fun j ↦ tupleEvenSupp j = S), ∏ q : Fin 6, g (j q)) =
        90 * ∏ x ∈ S, g x ^ 2 := fun S hS ↦ by
    have hS' := (Finset.mem_filter.mp hS).2
    rcases Finset.card_eq_three.mp hS'.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hcard3 : ({a, b, c} : Finset (BooleanCube n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    let F' := Finset.univ.filter fun j : Fin 6 → BooleanCube n ↦
      (∀ q, j q = a ∨ j q = b ∨ j q = c) ∧ tupleMult j a = 2 ∧ tupleMult j b = 2
    have hfeq : F.filter (fun j ↦ tupleEvenSupp j = {a, b, c}) = F' := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, F']
      constructor
      · rintro ⟨⟨_, hc0, _⟩, hev⟩
        have hm2 := mult_eq_two_of_odd_zero_card rfl hcard3 hc0 hev
        have hsupp : tupleSupp j = {a, b, c} := by
          rw [tupleSupp_eq_odd_union_even, Finset.card_eq_zero.mp hc0, hev, Finset.empty_union]
        exact ⟨fun q ↦ by simpa [hsupp] using j_mem_tupleSupp j q,
          hm2 a (by simp), hm2 b (by simp)⟩
      · rintro ⟨hrng, hma, hmb⟩
        rcases triple_mult_two_of_eq hab hac hbc hrng hma hmb with ⟨hmc, _⟩
        have hm2 : ∀ x ∈ ({a, b, c} : Finset (BooleanCube n)), tupleMult j x = 2 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        rcases annih_of_even_mults hS'.1 (fun q ↦ by simpa using hrng q)
            (fun x hx ↦ by rw [hm2 x hx]; decide) (fun x hx ↦ by rw [hm2 x hx]) with
          ⟨hja, hodd, heven⟩
        exact ⟨⟨hja, by rw [hodd, Finset.card_empty], by rw [heven, hcard3]⟩, heven⟩
    have hcard : F'.card = 90 := card_filter_three_vals_two hab hac hbc
    have hprod : ∀ j ∈ F',
        ∏ q : Fin 6, g (j q) = ∏ x ∈ ({a, b, c} : Finset (BooleanCube n)), g x ^ 2 := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      rcases triple_mult_two_of_eq hab hac hbc hj'.1 hj'.2.1 hj'.2.2 with ⟨hmc, hsupp⟩
      rw [prod_eq_prod_pow_tupleMult, hsupp]
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hj'.2.1, hj'.2.2, hmc]
    rw [hfeq, Finset.sum_congr rfl hprod, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, sum_strictSubsets_eq]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.prod_image (fun a _ b _ h ↦ ((mem_strictNonDCTuples t).mp ht).2.injective h),
    Fin.prod_univ_three, mul_assoc]

/-- Equivalence between strictly ordered triples $l < m < p$ (coefficient $90$) and ordered
pairs $l < m$ paired with any third element $p \in (\mathbb{Z}_2^n \setminus 0) \setminus \{l, m\}$
(coefficient $30$): explains the factor-of-$3$ multiplicity error in literal `Eq:mu6_f_Z2n`. -/
theorem sum_strictNonDCTuples_three_sq_eq {n : ℕ} (g : BooleanCube n → ℂ) :
    90 * ∑ t ∈ strictNonDCTuples n 3, g (t 0) ^ 2 * g (t 1) ^ 2 * g (t 2) ^ 2 =
      30 * ∑ t ∈ strictNonDCTuples n 2,
        ∑ p ∈ nonDC n \ Finset.univ.image t, g (t 0) ^ 2 * g (t 1) ^ 2 * g p ^ 2 := by
  let T2 : Finset (Finset (BooleanCube n)) := Finset.univ.filter fun S ↦ 0 ∉ S ∧ S.card = 2
  let T3 : Finset (Finset (BooleanCube n)) := Finset.univ.filter fun S ↦ 0 ∉ S ∧ S.card = 3
  let P : Finset (Σ _ : Finset (BooleanCube n), BooleanCube n) :=
    T2.sigma fun A ↦ nonDC n \ A
  have hmaps : ∀ z ∈ P, insert z.2 z.1 ∈ T3 := fun z hz ↦ by
    have hz' := Finset.mem_sigma.mp hz
    have hA := (Finset.mem_filter.mp hz'.1).2
    have hp := Finset.mem_sdiff.mp hz'.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp h0 with h | h
      · exact (mem_nonDC z.2).mp hp.1 h.symm
      · exact hA.1 h
    · rw [Finset.card_insert_of_notMem hp.2, hA.2]
  have hP_sum :
      (∑ t ∈ strictNonDCTuples n 2,
          ∑ p ∈ nonDC n \ Finset.univ.image t, g (t 0) ^ 2 * g (t 1) ^ 2 * g p ^ 2) =
        ∑ z ∈ P, (∏ x ∈ z.1, g x ^ 2) * g z.2 ^ 2 := by
    conv_rhs => dsimp only [P]; rw [Finset.sum_sigma]
    rw [sum_strictSubsets_eq]
    refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_image (fun a _ b _ h ↦ ((mem_strictNonDCTuples t).mp ht).2.injective h),
      Fin.prod_univ_two]
  have hP_eq : ∑ z ∈ P, (∏ x ∈ z.1, g x ^ 2) * g z.2 ^ 2 =
      3 * ∑ S ∈ T3, ∏ x ∈ S, g x ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS' := (Finset.mem_filter.mp hS).2
    have hfib : (∑ z ∈ P.filter (fun z ↦ insert z.2 z.1 = S),
        (∏ x ∈ z.1, g x ^ 2) * g z.2 ^ 2) = ∑ _p ∈ S, ∏ x ∈ S, g x ^ 2 := by
      refine Finset.sum_bij' (fun z _ ↦ z.2) (fun p _ ↦ ⟨S.erase p, p⟩) ?_ ?_ ?_ ?_ ?_
      · intro z hz; rw [← (Finset.mem_filter.mp hz).2]; exact Finset.mem_insert_self _ _
      · intro p hp
        have hA : S.erase p ∈ T2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h ↦ hS'.1 (Finset.mem_of_mem_erase h), by rw [Finset.card_erase_of_mem hp, hS'.2]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hA, Finset.mem_sdiff.mpr
          ⟨(mem_nonDC p).mpr (fun h ↦ hS'.1 (h ▸ hp)), Finset.notMem_erase p S⟩⟩,
          Finset.insert_erase hp⟩
      · intro z hz
        have hzf := Finset.mem_filter.mp hz
        have hzp := Finset.mem_sdiff.mp (Finset.mem_sigma.mp hzf.1).2
        ext <;> dsimp only
        · rw [← hzf.2, Finset.erase_insert hzp.2]
        · rfl
      · intro _ _; rfl
      · intro z hz
        have hzf := Finset.mem_filter.mp hz
        have hzp := Finset.mem_sdiff.mp (Finset.mem_sigma.mp hzf.1).2
        rw [← hzf.2, Finset.prod_insert hzp.2]; ring
    rw [hfib, Finset.sum_const, hS'.2, nsmul_eq_mul]; norm_num
  have hT3_eq : ∑ S ∈ T3, ∏ x ∈ S, g x ^ 2 =
      ∑ t ∈ strictNonDCTuples n 3, g (t 0) ^ 2 * g (t 1) ^ 2 * g (t 2) ^ 2 := by
    rw [sum_strictSubsets_eq]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.prod_image (fun a _ b _ h ↦ ((mem_strictNonDCTuples t).mp ht).2.injective h),
      Fin.prod_univ_three, mul_assoc]
  rw [hP_sum, hP_eq, hT3_eq]
  ring

end HigherCounting

/-! ### Explicit Grouped Central Moments (`Eq:mu4_f_Z2n`–`Eq:mu6_f_Z2n`) -/

section GroupedHigherCentralMoments

private lemma annihTuples_sig_bounds {n m : ℕ} (hm : 1 ≤ m) {j : Fin m → BooleanCube n}
    (hj : j ∈ annihTuples n m) :
    (tupleOddSupp j).card % 2 = m % 2 ∧
      (tupleOddSupp j).card + 2 * (tupleEvenSupp j).card ≤ m ∧
      (tupleOddSupp j).card ≠ 1 ∧ (tupleOddSupp j).card ≠ 2 ∧
      0 < (tupleOddSupp j).card + (tupleEvenSupp j).card := by
  have hja := (mem_annihTuples j).mp hj
  have hne12 := tupleOddSupp_card_ne_one_two hja.1 hja.2
  have hpos : 0 < (tupleSupp j).card :=
    Finset.card_pos.mpr ⟨j ⟨0, hm⟩, j_mem_tupleSupp j ⟨0, hm⟩⟩
  have hsum : (tupleSupp j).card = (tupleOddSupp j).card + (tupleEvenSupp j).card := by
    rw [tupleSupp_eq_odd_union_even,
      Finset.card_union_of_disjoint (disjoint_tupleOddSupp_evenSupp j)]
  exact ⟨tupleOddSupp_card_mod_two j, card_tupleOddSupp_add_two_mul_evenSupp_le j,
    hne12.1, hne12.2, hsum ▸ hpos⟩

private lemma sum_annihTuples_fiberwise {n m : ℕ} (hm : 1 ≤ m) (f : BooleanCube n → ℂ)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ j ∈ annihTuples n m, ((tupleOddSupp j).card, (tupleEvenSupp j).card) ∈ P) :
    centralMoment m f =
      ∑ p ∈ P, ∑ j ∈ (annihTuples n m).filter
          (fun j ↦ (tupleOddSupp j).card = p.1 ∧ (tupleEvenSupp j).card = p.2),
        ∏ q : Fin m, forwardDFT f (j q) := by
  rw [centralMoment_eq_sum_annihTuples hm f, ← Finset.sum_fiberwise_of_maps_to hP]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [Prod.ext_iff]

/-- Explicit grouped fourth central moment on $\mathbb{Z}_2^n$ (`Eq:mu4_f_Z2n`):
$\mu_4(\boldsymbol{f}) = \sum_{j \neq 0} \hat{f}_j^4 +
6 \sum_{l < m \in \mathbb{Z}_2^n \setminus 0} \hat{f}_l^2 \hat{f}_m^2 +
24 \sum_{l \oplus m \oplus p \oplus q = 0,\, l < m < p < q \in \mathbb{Z}_2^n \setminus 0}
\hat{f}_l \hat{f}_m \hat{f}_p \hat{f}_q$. -/
theorem centralMoment_four_booleanCube {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 4 f =
      (∑ j ∈ nonDC n, forwardDFT f j ^ 4) +
        6 * ∑ t ∈ strictNonDCTuples n 2, forwardDFT f (t 0) ^ 2 * forwardDFT f (t 1) ^ 2 +
        24 * ∑ t ∈ annihStrictTuples n 4,
          forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) * forwardDFT f (t 3) := by
  let P : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (4, 0)}
  have hP : ∀ j ∈ annihTuples n 4, ((tupleOddSupp j).card, (tupleEvenSupp j).card) ∈ P := by
    intro j hj
    rcases annihTuples_sig_bounds (by decide : 1 ≤ 4) hj with ⟨hmod, hle, _, hne2, hpos⟩
    simp only [P, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [sum_annihTuples_fiberwise (by decide : 1 ≤ 4) f P hP]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only
  rw [sum_annih_zero_one (by decide : 1 ≤ 4) (by decide : 4 % 2 = 0),
    sum_annih_four_zero_two, sum_annih_all_odd, show (Nat.factorial 4 : ℂ) = 24 by norm_num,
    ← add_assoc]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by rw [Fin.prod_univ_four]

/-- Fourier-pair form of `centralMoment_four_booleanCube`. -/
theorem IsFourierPair.centralMoment_four_booleanCube {n : ℕ} {f fHat : BooleanCube n → ℂ}
    (hpair : IsFourierPair f fHat) :
    centralMoment 4 f =
      (∑ j ∈ nonDC n, fHat j ^ 4) +
        6 * ∑ t ∈ strictNonDCTuples n 2, fHat (t 0) ^ 2 * fHat (t 1) ^ 2 +
        24 * ∑ t ∈ annihStrictTuples n 4,
          fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) := by
  rw [(isFourierPair_iff f fHat).mp hpair]
  exact Papers.arxiv_2605_02248.centralMoment_four_booleanCube f

/-- Explicit grouped fifth central moment on $\mathbb{Z}_2^n$ (`Eq:mu5_f_Z2n`):
$\mu_5(\boldsymbol{f}) =
20 \sum_{l \oplus m \oplus p = 0,\, l < m < p,\, q \in \{l, m, p\}}
\hat{f}_l \hat{f}_m \hat{f}_p \hat{f}_q^2 +
60 \sum_{l \oplus m \oplus p = 0,\, l < m < p,\, q \notin \{l, m, p\}}
\hat{f}_l \hat{f}_m \hat{f}_p \hat{f}_q^2 +
120 \sum_{l \oplus m \oplus p \oplus q \oplus r = 0,\, l < m < p < q < r}
\hat{f}_l \hat{f}_m \hat{f}_p \hat{f}_q \hat{f}_r$. -/
theorem centralMoment_five_booleanCube {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 5 f =
      20 * ∑ t ∈ annihStrictTuples n 3,
          ∑ q ∈ Finset.univ.image t,
            forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) * forwardDFT f q ^ 2 +
        60 * ∑ t ∈ annihStrictTuples n 3,
          ∑ q ∈ nonDC n \ Finset.univ.image t,
            forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) * forwardDFT f q ^ 2 +
        120 * ∑ t ∈ annihStrictTuples n 5, ∏ i : Fin 5, forwardDFT f (t i) := by
  let P : Finset (ℕ × ℕ) := {(3, 0), (3, 1), (5, 0)}
  have hP : ∀ j ∈ annihTuples n 5, ((tupleOddSupp j).card, (tupleEvenSupp j).card) ∈ P := by
    intro j hj
    rcases annihTuples_sig_bounds (by decide : 1 ≤ 5) hj with ⟨hmod, hle, hne1, _, _⟩
    simp only [P, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [sum_annihTuples_fiberwise (by decide : 1 ≤ 5) f P hP]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only
  rw [sum_annih_odd_plus_two (m := 5) (by decide),
    sum_annih_odd_and_one_even (m := 5) (by decide), sum_annih_all_odd]
  have hc1 : ((Nat.choose 5 3 * (5 - 3).factorial : ℕ) : ℂ) = 20 :=
    congrArg (Nat.cast (R := ℂ)) (by decide : Nat.choose 5 3 * (5 - 3).factorial = 20)
  have hc2 : ((Nat.choose 5 2 * (5 - 2).factorial : ℕ) : ℂ) = 60 :=
    congrArg (Nat.cast (R := ℂ)) (by decide : Nat.choose 5 2 * (5 - 2).factorial = 60)
  have hc3 : (Nat.factorial 5 : ℂ) = 120 := by norm_num
  rw [hc1, hc2, hc3, ← add_assoc]
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Fin.prod_univ_three, mul_comm]
  · congr 1
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Fin.prod_univ_three, mul_comm]

/-- Fourier-pair form of `centralMoment_five_booleanCube`. -/
theorem IsFourierPair.centralMoment_five_booleanCube {n : ℕ} {f fHat : BooleanCube n → ℂ}
    (hpair : IsFourierPair f fHat) :
    centralMoment 5 f =
      20 * ∑ t ∈ annihStrictTuples n 3,
          ∑ q ∈ Finset.univ.image t,
            fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat q ^ 2 +
        60 * ∑ t ∈ annihStrictTuples n 3,
          ∑ q ∈ nonDC n \ Finset.univ.image t,
            fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat q ^ 2 +
        120 * ∑ t ∈ annihStrictTuples n 5, ∏ i : Fin 5, fHat (t i) := by
  rw [(isFourierPair_iff f fHat).mp hpair]
  exact Papers.arxiv_2605_02248.centralMoment_five_booleanCube f

/-- Sharp grouped sixth central moment on $\mathbb{Z}_2^n$ (`Eq:mu6_f_Z2n`):
replaces the factor-of-$3$ overcount on the third term in the source formula (line 645) by the
strictly ordered triple sum $90 \sum_{l < m < p \in \mathbb{Z}_2^n \setminus 0}
\hat{f}_l^2 \hat{f}_m^2 \hat{f}_p^2$ (equivalently $30$ for unordered $p \notin \{l, m\}$). -/
theorem centralMoment_six_booleanCube {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 6 f =
      (∑ j ∈ nonDC n, forwardDFT f j ^ 6) +
        15 * ∑ t ∈ strictNonDCTuples n 2,
          ∑ p ∈ Finset.univ.image t,
            forwardDFT f (t 0) ^ 2 * forwardDFT f (t 1) ^ 2 * forwardDFT f p ^ 2 +
        90 * ∑ t ∈ strictNonDCTuples n 3,
          forwardDFT f (t 0) ^ 2 * forwardDFT f (t 1) ^ 2 * forwardDFT f (t 2) ^ 2 +
        120 * ∑ t ∈ annihStrictTuples n 4,
          ∑ r ∈ Finset.univ.image t,
            forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) *
              forwardDFT f (t 3) * forwardDFT f r ^ 2 +
        360 * ∑ t ∈ annihStrictTuples n 4,
          ∑ r ∈ nonDC n \ Finset.univ.image t,
            forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) *
              forwardDFT f (t 3) * forwardDFT f r ^ 2 +
        720 * ∑ t ∈ annihStrictTuples n 6, ∏ i : Fin 6, forwardDFT f (t i) := by
  let P : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (0, 3), (4, 0), (4, 1), (6, 0)}
  have hP : ∀ j ∈ annihTuples n 6, ((tupleOddSupp j).card, (tupleEvenSupp j).card) ∈ P := by
    intro j hj
    rcases annihTuples_sig_bounds (by decide : 1 ≤ 6) hj with ⟨hmod, hle, _, hne2, hpos⟩
    simp only [P, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [sum_annihTuples_fiberwise (by decide : 1 ≤ 6) f P hP]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only
  rw [sum_annih_zero_one (by decide : 1 ≤ 6) (by decide : 6 % 2 = 0),
    sum_annih_six_zero_two, sum_annih_six_zero_three,
    sum_annih_odd_plus_two (m := 6) (by decide),
    sum_annih_odd_and_one_even (m := 6) (by decide), sum_annih_all_odd]
  have hc1 : ((Nat.choose 6 3 * (6 - 3).factorial : ℕ) : ℂ) = 120 :=
    congrArg (Nat.cast (R := ℂ)) (by decide : Nat.choose 6 3 * (6 - 3).factorial = 120)
  have hc2 : ((Nat.choose 6 2 * (6 - 2).factorial : ℕ) : ℂ) = 360 :=
    congrArg (Nat.cast (R := ℂ)) (by decide : Nat.choose 6 2 * (6 - 2).factorial = 360)
  have hc3 : (Nat.factorial 6 : ℂ) = 720 := by norm_num
  rw [hc1, hc2, hc3]
  have hr4 : ∀ S : (Fin 4 → BooleanCube n) → Finset (BooleanCube n),
      (∑ t ∈ annihStrictTuples n 4, ∑ r ∈ S t,
        forwardDFT f r ^ 2 * ∏ i : Fin 4, forwardDFT f (t i)) =
      ∑ t ∈ annihStrictTuples n 4, ∑ r ∈ S t,
        forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) *
          forwardDFT f (t 3) * forwardDFT f r ^ 2 := fun S ↦
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      rw [Fin.prod_univ_four, mul_comm]
  rw [hr4 _, hr4 _]
  ring

/-- Fourier-pair form of `centralMoment_six_booleanCube`. -/
theorem IsFourierPair.centralMoment_six_booleanCube {n : ℕ} {f fHat : BooleanCube n → ℂ}
    (hpair : IsFourierPair f fHat) :
    centralMoment 6 f =
      (∑ j ∈ nonDC n, fHat j ^ 6) +
        15 * ∑ t ∈ strictNonDCTuples n 2,
          ∑ p ∈ Finset.univ.image t,
            fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat p ^ 2 +
        90 * ∑ t ∈ strictNonDCTuples n 3,
          fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat (t 2) ^ 2 +
        120 * ∑ t ∈ annihStrictTuples n 4,
          ∑ r ∈ Finset.univ.image t,
            fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) * fHat r ^ 2 +
        360 * ∑ t ∈ annihStrictTuples n 4,
          ∑ r ∈ nonDC n \ Finset.univ.image t,
            fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) * fHat r ^ 2 +
        720 * ∑ t ∈ annihStrictTuples n 6, ∏ i : Fin 6, fHat (t i) := by
  rw [(isFourierPair_iff f fHat).mp hpair]
  exact Papers.arxiv_2605_02248.centralMoment_six_booleanCube f

end GroupedHigherCentralMoments

/-! ### Literal `Eq:mu6_f_Z2n` Formula and Counterexample -/

section LiteralCounterexample

/-- If a spectrum on $\mathbb{Z}_2^n$ is real-valued ($\overline{\hat{\boldsymbol{f}}} =
\hat{\boldsymbol{f}}$), then its inverse DFT $\mathcal{F}^{-1}(\hat{\boldsymbol{f}})$ is
real-valued. -/
theorem star_inverseDFT_eq_self_of_star_eq {n : ℕ} {fHat : BooleanCube n → ℂ}
    (hstar : star fHat = fHat) : star (inverseDFT fHat) = inverseDFT fHat := by
  have hfwd : forwardDFT (star (inverseDFT fHat)) = forwardDFT (inverseDFT fHat) := by
    calc forwardDFT (star (inverseDFT fHat))
        = negOrder (star (forwardDFT (inverseDFT fHat))) := forwardDFT_star _
      _ = star (forwardDFT (inverseDFT fHat)) := negOrder_eq_self _
      _ = fHat := by rw [forwardDFT_inverseDFT, hstar]
      _ = forwardDFT (inverseDFT fHat) := (forwardDFT_inverseDFT fHat).symm
  calc star (inverseDFT fHat)
      = inverseDFT (forwardDFT (star (inverseDFT fHat))) := (inverseDFT_forwardDFT _).symm
    _ = inverseDFT (forwardDFT (inverseDFT fHat)) := by rw [hfwd]
    _ = inverseDFT fHat := inverseDFT_forwardDFT _

/-- Characterization of degree-$1$ elements in $\mathbb{Z}_2^n$:
$\deg(j) = 1$ iff $j = \boldsymbol{e}_\ell$ is a single-factor indicator vector. -/
theorem interactionDeg_eq_one_iff {n : ℕ} (j : BooleanCube n) :
    interactionDeg j = 1 ↔ ∃ ℓ : Fin n, j = Pi.single ℓ 1 := by
  rw [interactionDeg_def, Finset.card_eq_one]
  refine exists_congr fun ℓ ↦ ?_
  rw [← lociEquiv_single (n := n) ℓ, (lociEquiv n).injective.eq_iff]

/-- The degree-$1$ elements of $\mathbb{Z}_2^n$ are the image of `Fin n` under `Pi.single · 1`. -/
theorem filter_interactionDeg_eq_one (n : ℕ) :
    Finset.univ.filter (fun j : BooleanCube n ↦ interactionDeg j = 1) =
      Finset.univ.image (fun ℓ : Fin n ↦ Pi.single ℓ (1 : ZMod 2)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    interactionDeg_eq_one_iff]
  exact ⟨fun ⟨ℓ, h⟩ ↦ ⟨ℓ, h.symm⟩, fun ⟨ℓ, h⟩ ↦ ⟨ℓ, h.symm⟩⟩

/-- Exactly $n$ elements of $\mathbb{Z}_2^n$ have interaction degree $1$. -/
theorem card_filter_interactionDeg_eq_one (n : ℕ) :
    (Finset.univ.filter (fun j : BooleanCube n ↦ interactionDeg j = 1)).card = n := by
  have hinj : Function.Injective (fun ℓ : Fin n ↦ Pi.single ℓ (1 : ZMod 2)) := by
    intro ℓ₁ ℓ₂ heq
    by_contra hne
    have h1 := congr_fun heq ℓ₁
    simp [Pi.single_eq_of_ne hne] at h1
  rw [filter_interactionDeg_eq_one, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

/-- Literal right-hand side of `Eq:mu6_f_Z2n` in the source (lines 643–651), which places
coefficient $90$ (instead of $30$) in front of the unordered $p \neq l, m$ sum. -/
def eqMu6LiteralRHS {n : ℕ} (fHat : BooleanCube n → ℂ) : ℂ :=
  (∑ j ∈ nonDC n, fHat j ^ 6) +
    15 * ∑ t ∈ strictNonDCTuples n 2,
      ∑ p ∈ Finset.univ.image t, fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat p ^ 2 +
    90 * ∑ t ∈ strictNonDCTuples n 2,
      ∑ p ∈ nonDC n \ Finset.univ.image t, fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat p ^ 2 +
    120 * ∑ t ∈ annihStrictTuples n 4,
      ∑ r ∈ Finset.univ.image t,
        fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) * fHat r ^ 2 +
    360 * ∑ t ∈ annihStrictTuples n 4,
      ∑ r ∈ nonDC n \ Finset.univ.image t,
        fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) * fHat r ^ 2 +
    720 * ∑ t ∈ annihStrictTuples n 6, ∏ i : Fin 6, fHat (t i)

theorem eqMu6LiteralRHS_def {n : ℕ} (fHat : BooleanCube n → ℂ) :
    eqMu6LiteralRHS fHat =
      (∑ j ∈ nonDC n, fHat j ^ 6) +
        15 * ∑ t ∈ strictNonDCTuples n 2,
          ∑ p ∈ Finset.univ.image t, fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat p ^ 2 +
        90 * ∑ t ∈ strictNonDCTuples n 2,
          ∑ p ∈ nonDC n \ Finset.univ.image t, fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat p ^ 2 +
        120 * ∑ t ∈ annihStrictTuples n 4,
          ∑ r ∈ Finset.univ.image t,
            fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) * fHat r ^ 2 +
        360 * ∑ t ∈ annihStrictTuples n 4,
          ∑ r ∈ nonDC n \ Finset.univ.image t,
            fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) * fHat r ^ 2 +
        720 * ∑ t ∈ annihStrictTuples n 6, ∏ i : Fin 6, fHat (t i) := by rfl

/-- Exact discrepancy between literal `Eq:mu6_f_Z2n` and the true sixth central moment:
`eqMu6LiteralRHS fHat - centralMoment 6 f = 180 * ∑ l < m < p, fHat l^2 fHat m^2 fHat p^2`. -/
theorem eqMu6LiteralRHS_sub_centralMoment_six {n : ℕ} {f fHat : BooleanCube n → ℂ}
    (hpair : IsFourierPair f fHat) :
    eqMu6LiteralRHS fHat - centralMoment 6 f =
      180 * ∑ t ∈ strictNonDCTuples n 3, fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat (t 2) ^ 2 := by
  rw [eqMu6LiteralRHS_def, hpair.centralMoment_six_booleanCube]
  have h3 := sum_strictNonDCTuples_three_sq_eq fHat
  linear_combination -3 * h3

/-- Explicit counterexample on $\mathbb{Z}_2^3$ to the literal formula in `Eq:mu6_f_Z2n`
(line 645): setting $\hat{f}_j = 1$ for $\deg(j) = 1$ and $0$ otherwise yields a real-valued
function $f = \mathcal{F}^{-1}(\hat{f})$ with $\mu_6(f) = 183$ while the literal RHS evaluates
to $363 \neq 183$. -/
theorem eq_mu6_z2n_literal_counterexample :
    let fHat : BooleanCube 3 → ℂ := fun j ↦ if interactionDeg j = 1 then 1 else 0
    let f : BooleanCube 3 → ℂ := inverseDFT fHat
    IsFourierPair f fHat ∧ star f = f ∧
      centralMoment 6 f = 183 ∧ eqMu6LiteralRHS fHat = 363 ∧
      centralMoment 6 f ≠ eqMu6LiteralRHS fHat := by
  dsimp only
  let fHat : BooleanCube 3 → ℂ := fun j ↦ if interactionDeg j = 1 then 1 else 0
  let f : BooleanCube 3 → ℂ := inverseDFT fHat
  have hpair : IsFourierPair f fHat :=
    (isFourierPair_iff f fHat).mpr (forwardDFT_inverseDFT fHat).symm
  have hstar : star f = f := by
    refine star_inverseDFT_eq_self_of_star_eq ?_
    ext j; simp only [Pi.star_apply, fHat]; split_ifs <;> simp
  let S₁ : Finset (BooleanCube 3) := Finset.univ.filter fun j ↦ interactionDeg j = 1
  have hS₁0 : (0 : BooleanCube 3) ∉ S₁ := by simp [S₁, interactionDeg_zero]
  have hS₁_sub : S₁ ⊆ nonDC 3 := fun j hj ↦ (mem_nonDC j).mpr fun h0 ↦ hS₁0 (h0 ▸ hj)
  have hS₁_card : S₁.card = 3 := card_filter_interactionDeg_eq_one 3
  have hfHat_mem : ∀ j, fHat j = if j ∈ S₁ then 1 else 0 := fun j ↦ by simp [fHat, S₁]
  have ht1 : ∑ j ∈ nonDC 3, fHat j ^ 6 = 3 := by
    have hcongr : ∑ j ∈ nonDC 3, fHat j ^ 6 = ∑ j ∈ nonDC 3, if j ∈ S₁ then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hfHat_mem]; split_ifs <;> norm_num
    rw [hcongr, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS₁_sub, Finset.sum_const,
      hS₁_card, nsmul_eq_mul, mul_one]
    norm_num
  have ht2 :
      (∑ t ∈ strictNonDCTuples 3 2,
        ∑ p ∈ Finset.univ.image t, fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat p ^ 2) = 6 := by
    have hterm : ∀ t ∈ strictNonDCTuples 3 2,
        (∑ p ∈ Finset.univ.image t, fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat p ^ 2) =
          if ∀ i : Fin 2, t i ∈ S₁ then 2 else 0 := fun t ht ↦ by
      have hst := ((mem_strictNonDCTuples t).mp ht).2
      split_ifs with hall
      · have hp1 : ∀ p ∈ Finset.univ.image t, fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat p ^ 2 = 1 :=
          fun p hp ↦ by rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; simp [hfHat_mem, hall _]
        rw [Finset.sum_congr rfl hp1, Finset.sum_const,
          Finset.card_image_of_injective _ hst.injective, Finset.card_fin, nsmul_eq_mul]; norm_num
      · refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [Fin.forall_fin_two] at hall
        by_cases h0 : t 0 ∈ S₁ <;> by_cases h1 : t 1 ∈ S₁
        · exact absurd ⟨h0, h1⟩ hall
        all_goals simp [hfHat_mem, h0, h1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, card_strictNonDCTuples_subset S₁ hS₁0, hS₁_card]
    norm_num [show Nat.choose 3 2 = 3 by decide]
  have ht3 :
      (∑ t ∈ strictNonDCTuples 3 3, fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat (t 2) ^ 2) = 1 := by
    have hterm : ∀ t ∈ strictNonDCTuples 3 3,
        fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat (t 2) ^ 2 =
          if ∀ i : Fin 3, t i ∈ S₁ then 1 else 0 := fun t _ ↦ by
      split_ifs with hall
      · simp [hfHat_mem, hall 0, hall 1, hall 2]
      · by_cases h0 : t 0 ∈ S₁ <;> by_cases h1 : t 1 ∈ S₁ <;> by_cases h2 : t 2 ∈ S₁
        · exact absurd (fun i ↦ by fin_cases i <;> assumption) hall
        all_goals simp [hfHat_mem, h0, h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, card_strictNonDCTuples_subset S₁ hS₁0, hS₁_card]
    norm_num [show Nat.choose 3 3 = 1 by decide]
  have hnot_in : ∀ {k : ℕ}, 4 ≤ k → ∀ t ∈ annihStrictTuples 3 k, ∃ i : Fin k, t i ∉ S₁ := by
    intro k hk t ht
    by_contra hno
    push Not at hno
    have hst := ((mem_annihStrictTuples t).mp ht).2.1
    have hle := Finset.card_le_card (show Finset.univ.image t ⊆ S₁ from fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hno i)
    rw [Finset.card_image_of_injective _ hst.injective, Finset.card_fin, hS₁_card] at hle
    omega
  have ht4_zero : ∀ t ∈ annihStrictTuples 3 4,
      fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) = 0 := fun t ht ↦ by
    rcases hnot_in (by decide : 4 ≤ 4) t ht with ⟨i, hi⟩
    rw [← Fin.prod_univ_four (fun k ↦ fHat (t k))]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hfHat_mem, hi])
  have ht4a : (∑ t ∈ annihStrictTuples 3 4, ∑ r ∈ Finset.univ.image t,
      fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) * fHat r ^ 2) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun r _ ↦ by rw [ht4_zero t ht, zero_mul]
  have ht4b : (∑ t ∈ annihStrictTuples 3 4, ∑ r ∈ nonDC 3 \ Finset.univ.image t,
      fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) * fHat r ^ 2) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun r _ ↦ by rw [ht4_zero t ht, zero_mul]
  have ht6 : (∑ t ∈ annihStrictTuples 3 6, ∏ i : Fin 6, fHat (t i)) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rcases hnot_in (by decide : 4 ≤ 6) t ht with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hfHat_mem, hi])
  have hmu6 : centralMoment 6 f = 183 := by
    rw [hpair.centralMoment_six_booleanCube, ht1, ht2, ht3, ht4a, ht4b, ht6]; norm_num
  have hlit : eqMu6LiteralRHS fHat = 363 := by
    have hdiff := eqMu6LiteralRHS_sub_centralMoment_six hpair
    rw [hmu6, ht3] at hdiff
    linear_combination hdiff
  exact ⟨hpair, hstar, hmu6, hlit, by rw [hmu6, hlit]; norm_num⟩

end LiteralCounterexample

/-! ### Remark 6: Recursive Central Moment Expansions -/

section Remark6

private lemma sum_nonDC_mul_sum_nonDC {n : ℕ} (a b : BooleanCube n → ℂ) :
    (∑ x ∈ nonDC n, a x) * (∑ y ∈ nonDC n, b y) =
      (∑ j ∈ nonDC n, a j * b j) +
        ∑ t ∈ strictNonDCTuples n 2, (a (t 0) * b (t 1) + a (t 1) * b (t 0)) := by
  rw [Finset.sum_mul_sum]
  have hsplit : ∀ x ∈ nonDC n,
      (∑ y ∈ nonDC n, a x * b y) = a x * b x + ∑ y ∈ (nonDC n).erase x, a x * b y :=
    fun x hx ↦ (Finset.add_sum_erase (nonDC n) (fun y ↦ a x * b y) hx).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  let P : Finset (Σ x : BooleanCube n, BooleanCube n) :=
    (nonDC n).sigma fun x ↦ (nonDC n).erase x
  let T2 : Finset (Finset (BooleanCube n)) := Finset.univ.filter fun S ↦ 0 ∉ S ∧ S.card = 2
  have hP_eq : (∑ x ∈ nonDC n, ∑ y ∈ (nonDC n).erase x, a x * b y) = ∑ z ∈ P, a z.1 * b z.2 := by
    dsimp only [P]; rw [Finset.sum_sigma]
  have hmaps : ∀ z ∈ P, ({z.1, z.2} : Finset (BooleanCube n)) ∈ T2 := fun z hz ↦ by
    have hz' := Finset.mem_sigma.mp hz
    have hy' := Finset.mem_erase.mp hz'.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ ?_, Finset.card_pair hy'.1.symm⟩
    rcases Finset.mem_insert.mp h0 with h | h
    · exact (mem_nonDC z.1).mp hz'.1 h.symm
    · exact (mem_nonDC z.2).mp hy'.2 (Finset.mem_singleton.mp h).symm
  rw [hP_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ S ∈ T2,
      (∑ z ∈ P.filter (fun z ↦ ({z.1, z.2} : Finset (BooleanCube n)) = S), a z.1 * b z.2) =
        ∑ x ∈ S, ∑ y ∈ S.erase x, a x * b y := fun S hS ↦ by
    have hS' := (Finset.mem_filter.mp hS).2
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun z _ ↦ z) (fun z _ ↦ z) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
    · intro z hz
      have hzf := Finset.mem_filter.mp hz
      have hne : z.1 ≠ z.2 := (Finset.mem_erase.mp (Finset.mem_sigma.mp hzf.1).2).1.symm
      rw [Finset.mem_sigma, Finset.mem_erase]
      refine ⟨?_, hne.symm, ?_⟩ <;> rw [← hzf.2]
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro z hz
      have hzs := Finset.mem_sigma.mp hz
      have hze := Finset.mem_erase.mp hzs.2
      have hsub : ({z.1, z.2} : Finset (BooleanCube n)) ⊆ S := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hzs.1
        · rw [Finset.mem_singleton.mp hw']; exact hze.2
      have heq : ({z.1, z.2} : Finset (BooleanCube n)) = S :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hze.1.symm, hS'.2])
      exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨(mem_nonDC z.1).mpr
        (fun h ↦ hS'.1 (h ▸ hzs.1)), Finset.mem_erase.mpr ⟨hze.1, (mem_nonDC z.2).mpr
          (fun h ↦ hS'.1 (h ▸ hze.2))⟩⟩, heq⟩
  rw [Finset.sum_congr rfl hfib, sum_strictSubsets_eq]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hne : t 0 ≠ t 1 := ((mem_strictNonDCTuples t).mp ht).2.injective.ne (by decide)
  have himg : Finset.univ.image t = {t 0, t 1} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.exists_fin_two, eq_comm]
  have h01 : ({t 0, t 1} : Finset (BooleanCube n)).erase (t 1) = {t 0} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx1, hx01⟩ ↦ hx01.elim id (fun h ↦ absurd h hx1), fun h ↦ ⟨h ▸ hne, Or.inl h⟩⟩
  rw [himg, Finset.sum_insert (by simp [hne]), Finset.sum_singleton,
    Finset.erase_insert (by simp [hne] : t 0 ∉ ({t 1} : Finset (BooleanCube n))),
    Finset.sum_singleton, h01, Finset.sum_singleton]

private lemma sum_split_image {n k : ℕ} {t : Fin k → BooleanCube n} (ht : ∀ i, t i ≠ 0)
    (c : ℂ) (g : BooleanCube n → ℂ) :
    c * ∑ p ∈ nonDC n, g p =
      (∑ p ∈ Finset.univ.image t, c * g p) + ∑ p ∈ nonDC n \ Finset.univ.image t, c * g p := by
  have ht_sub : Finset.univ.image t ⊆ nonDC n := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact (mem_nonDC _).mpr (ht i)
  rw [Finset.mul_sum, ← Finset.sum_sdiff ht_sub, add_comm]

/-- Algebraic expansion of $(\sum_{j \neq 0} g(j)^2)^2$ into diagonal fourth powers and
ordered pairs (`Remark 6`, $m = 4$). -/
theorem sum_nonDC_sq_sq {n : ℕ} (g : BooleanCube n → ℂ) :
    (∑ j ∈ nonDC n, g j ^ 2) ^ 2 =
      (∑ j ∈ nonDC n, g j ^ 4) +
        2 * ∑ t ∈ strictNonDCTuples n 2, g (t 0) ^ 2 * g (t 1) ^ 2 := by
  rw [sq, sum_nonDC_mul_sum_nonDC, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Algebraic expansion of $(\sum_{j \neq 0} g(j)^2)^3$ into sixth powers, ordered pairs with
an element from the pair, and ordered triples (`Remark 6`, $m = 6$). -/
theorem sum_nonDC_sq_cube {n : ℕ} (g : BooleanCube n → ℂ) :
    (∑ j ∈ nonDC n, g j ^ 2) ^ 3 =
      (∑ j ∈ nonDC n, g j ^ 6) +
        3 * ∑ t ∈ strictNonDCTuples n 2,
          ∑ p ∈ Finset.univ.image t, g (t 0) ^ 2 * g (t 1) ^ 2 * g p ^ 2 +
        6 * ∑ t ∈ strictNonDCTuples n 3, g (t 0) ^ 2 * g (t 1) ^ 2 * g (t 2) ^ 2 := by
  have h1 : (∑ j ∈ nonDC n, g j ^ 4) * (∑ p ∈ nonDC n, g p ^ 2) =
      (∑ j ∈ nonDC n, g j ^ 6) +
        ∑ t ∈ strictNonDCTuples n 2,
          ∑ p ∈ Finset.univ.image t, g (t 0) ^ 2 * g (t 1) ^ 2 * g p ^ 2 := by
    rw [sum_nonDC_mul_sum_nonDC]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [sum_image_strictNonDCTuples_two ht]; ring
  have h2 : (∑ t ∈ strictNonDCTuples n 2, g (t 0) ^ 2 * g (t 1) ^ 2) *
      (∑ p ∈ nonDC n, g p ^ 2) =
      (∑ t ∈ strictNonDCTuples n 2,
        ∑ p ∈ Finset.univ.image t, g (t 0) ^ 2 * g (t 1) ^ 2 * g p ^ 2) +
      3 * ∑ t ∈ strictNonDCTuples n 3, g (t 0) ^ 2 * g (t 1) ^ 2 * g (t 2) ^ 2 := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun t ht ↦
      sum_split_image ((mem_strictNonDCTuples t).mp ht).1 (g (t 0) ^ 2 * g (t 1) ^ 2)
        (fun p ↦ g p ^ 2), Finset.sum_add_distrib]
    congr 1
    have h3 := sum_strictNonDCTuples_three_sq_eq g
    linear_combination -h3 / 30
  calc (∑ j ∈ nonDC n, g j ^ 2) ^ 3
      = (∑ j ∈ nonDC n, g j ^ 2) ^ 2 * ∑ p ∈ nonDC n, g p ^ 2 := by ring
    _ = (∑ j ∈ nonDC n, g j ^ 4) * (∑ p ∈ nonDC n, g p ^ 2) +
          2 * ((∑ t ∈ strictNonDCTuples n 2, g (t 0) ^ 2 * g (t 1) ^ 2) *
            ∑ p ∈ nonDC n, g p ^ 2) := by rw [sum_nonDC_sq_sq]; ring
    _ = _ := by rw [h1, h2]; ring

/-- Remark 6 ($m = 2$): $\mu_2 = \mu_0 \cdot \sum_{q \neq 0} \hat{f}_q^2$. -/
theorem centralMoment_two_eq_mu0_mul_mu2 {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 2 f = centralMoment 0 f * ∑ q ∈ nonDC n, forwardDFT f q ^ 2 := by
  rw [centralMoment_zero_booleanCube, one_mul, centralMoment_two_booleanCube]

/-- Remark 6 ($m = 3$): $\mu_3 = \mu_1 \cdot \sum_{q \neq 0} \hat{f}_q^2 +
6 \sum_{k \oplus l \oplus m = 0,\, k < l < m} \hat{f}_k \hat{f}_l \hat{f}_m$. -/
theorem centralMoment_three_eq_mu1_mul_mu2_add {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 3 f =
      centralMoment 1 f * ∑ q ∈ nonDC n, forwardDFT f q ^ 2 +
        6 * ∑ t ∈ annihStrictTuples n 3,
          forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) := by
  rw [centralMoment_one_booleanCube, zero_mul, zero_add, centralMoment_three_booleanCube]

/-- Remark 6 ($m = 4$): expresses $\mu_4$ via $\mu_2^2$, ordered pairs, and linear $4$-tuples. -/
theorem centralMoment_four_eq_mu2_sq_add {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 4 f =
      centralMoment 2 f ^ 2 +
        4 * ∑ t ∈ strictNonDCTuples n 2, forwardDFT f (t 0) ^ 2 * forwardDFT f (t 1) ^ 2 +
        24 * ∑ t ∈ annihStrictTuples n 4,
          forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) * forwardDFT f (t 3) := by
  rw [centralMoment_four_booleanCube, centralMoment_two_booleanCube, sum_nonDC_sq_sq]
  ring

/-- Fourier-pair form of `centralMoment_four_eq_mu2_sq_add`. -/
theorem IsFourierPair.centralMoment_four_eq_mu2_sq_add {n : ℕ} {f fHat : BooleanCube n → ℂ}
    (hpair : IsFourierPair f fHat) :
    centralMoment 4 f =
      centralMoment 2 f ^ 2 +
        4 * ∑ t ∈ strictNonDCTuples n 2, fHat (t 0) ^ 2 * fHat (t 1) ^ 2 +
        24 * ∑ t ∈ annihStrictTuples n 4,
          fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) := by
  rw [Papers.arxiv_2605_02248.centralMoment_four_eq_mu2_sq_add f,
    ← (isFourierPair_iff f fHat).mp hpair]

/-- Remark 6 ($m = 5$): separates $\mu_3 \cdot \mu_2$ from the remaining multiplicity crossings and
the linear $5$-tuples. -/
theorem centralMoment_five_eq_mu3_mul_mu2_add {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 5 f =
      centralMoment 3 f * centralMoment 2 f +
        14 * ∑ t ∈ annihStrictTuples n 3,
          ∑ q ∈ Finset.univ.image t,
            forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) * forwardDFT f q ^ 2 +
        54 * ∑ t ∈ annihStrictTuples n 3,
          ∑ q ∈ nonDC n \ Finset.univ.image t,
            forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) * forwardDFT f q ^ 2 +
        120 * ∑ t ∈ annihStrictTuples n 5, ∏ i : Fin 5, forwardDFT f (t i) := by
  have hprod : centralMoment 3 f * centralMoment 2 f =
      6 * (∑ t ∈ annihStrictTuples n 3, ∑ q ∈ Finset.univ.image t,
          forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) * forwardDFT f q ^ 2) +
        6 * ∑ t ∈ annihStrictTuples n 3, ∑ q ∈ nonDC n \ Finset.univ.image t,
          forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) * forwardDFT f q ^ 2 := by
    rw [centralMoment_three_booleanCube, centralMoment_two_booleanCube, mul_assoc, Finset.sum_mul,
      Finset.sum_congr rfl fun t ht ↦ sum_split_image ((mem_annihStrictTuples t).mp ht).1
        (forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2))
        (fun q ↦ forwardDFT f q ^ 2),
      Finset.sum_add_distrib, mul_add]
  rw [centralMoment_five_booleanCube, hprod]
  ring

/-- Fourier-pair form of `centralMoment_five_eq_mu3_mul_mu2_add`. -/
theorem IsFourierPair.centralMoment_five_eq_mu3_mul_mu2_add {n : ℕ} {f fHat : BooleanCube n → ℂ}
    (hpair : IsFourierPair f fHat) :
    centralMoment 5 f =
      centralMoment 3 f * centralMoment 2 f +
        14 * ∑ t ∈ annihStrictTuples n 3,
          ∑ q ∈ Finset.univ.image t,
            fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat q ^ 2 +
        54 * ∑ t ∈ annihStrictTuples n 3,
          ∑ q ∈ nonDC n \ Finset.univ.image t,
            fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat q ^ 2 +
        120 * ∑ t ∈ annihStrictTuples n 5, ∏ i : Fin 5, fHat (t i) := by
  rw [Papers.arxiv_2605_02248.centralMoment_five_eq_mu3_mul_mu2_add f,
    ← (isFourierPair_iff f fHat).mp hpair]

/-- Remark 6 ($m = 6$): expresses $\mu_6$ via $\mu_2^3$ with residual coefficients $12$ on
paired terms, $84$ on ordered triples, and the $4$- and $6$-tuple terms. -/
theorem centralMoment_six_eq_mu2_cube_add {n : ℕ} (f : BooleanCube n → ℂ) :
    centralMoment 6 f =
      centralMoment 2 f ^ 3 +
        12 * ∑ t ∈ strictNonDCTuples n 2,
          ∑ p ∈ Finset.univ.image t,
            forwardDFT f (t 0) ^ 2 * forwardDFT f (t 1) ^ 2 * forwardDFT f p ^ 2 +
        84 * ∑ t ∈ strictNonDCTuples n 3,
          forwardDFT f (t 0) ^ 2 * forwardDFT f (t 1) ^ 2 * forwardDFT f (t 2) ^ 2 +
        120 * ∑ t ∈ annihStrictTuples n 4,
          ∑ r ∈ Finset.univ.image t,
            forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) *
              forwardDFT f (t 3) * forwardDFT f r ^ 2 +
        360 * ∑ t ∈ annihStrictTuples n 4,
          ∑ r ∈ nonDC n \ Finset.univ.image t,
            forwardDFT f (t 0) * forwardDFT f (t 1) * forwardDFT f (t 2) *
              forwardDFT f (t 3) * forwardDFT f r ^ 2 +
        720 * ∑ t ∈ annihStrictTuples n 6, ∏ i : Fin 6, forwardDFT f (t i) := by
  rw [centralMoment_six_booleanCube, centralMoment_two_booleanCube, sum_nonDC_sq_cube]
  ring

/-- Fourier-pair form of `centralMoment_six_eq_mu2_cube_add`. -/
theorem IsFourierPair.centralMoment_six_eq_mu2_cube_add {n : ℕ} {f fHat : BooleanCube n → ℂ}
    (hpair : IsFourierPair f fHat) :
    centralMoment 6 f =
      centralMoment 2 f ^ 3 +
        12 * ∑ t ∈ strictNonDCTuples n 2,
          ∑ p ∈ Finset.univ.image t,
            fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat p ^ 2 +
        84 * ∑ t ∈ strictNonDCTuples n 3,
          fHat (t 0) ^ 2 * fHat (t 1) ^ 2 * fHat (t 2) ^ 2 +
        120 * ∑ t ∈ annihStrictTuples n 4,
          ∑ r ∈ Finset.univ.image t,
            fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) * fHat r ^ 2 +
        360 * ∑ t ∈ annihStrictTuples n 4,
          ∑ r ∈ nonDC n \ Finset.univ.image t,
            fHat (t 0) * fHat (t 1) * fHat (t 2) * fHat (t 3) * fHat r ^ 2 +
        720 * ∑ t ∈ annihStrictTuples n 6, ∏ i : Fin 6, fHat (t i) := by
  rw [Papers.arxiv_2605_02248.centralMoment_six_eq_mu2_cube_add f,
    ← (isFourierPair_iff f fHat).mp hpair]

/-- Appending a repeated non-DC pair `(q, q)` embeds `(j, q) ∈ annihTuples n k × nonDC n`
injectively into `annihTuples n (k + 2)` and multiplies the tuple product by `g q ^ 2`
(combinatorial mechanism behind Remark 6). -/
theorem annihTuples_append_pair {n k : ℕ} (j : Fin k → BooleanCube n) (q : BooleanCube n)
    (hj : j ∈ annihTuples n k) (hq : q ∈ nonDC n) (g : BooleanCube n → ℂ) :
    Fin.snoc (α := fun _ ↦ BooleanCube n)
        (Fin.snoc (α := fun _ ↦ BooleanCube n) j q) q ∈ annihTuples n (k + 2) ∧
      (∏ i : Fin (k + 2), g (Fin.snoc (α := fun _ ↦ BooleanCube n)
        (Fin.snoc (α := fun _ ↦ BooleanCube n) j q) q i)) =
        (∏ i : Fin k, g (j i)) * g q ^ 2 := by
  have hja := (mem_annihTuples j).mp hj
  have hq0 : q ≠ 0 := (mem_nonDC q).mp hq
  refine ⟨(mem_annihTuples _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun i₁ ↦ Fin.lastCases ?_ (fun i₀ ↦ ?_) i₁) i
    · rw [Fin.snoc_last]; exact hq0
    · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hq0
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hja.1 i₀
  · rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hja.2, zero_add]
    exact funext fun i ↦ CharTwo.add_self_eq_zero (q i)
  · rw [Fin.prod_univ_castSucc, Fin.snoc_last, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring

/-- Injectivity of the pair-extension map `(j, q) ↦ Fin.snoc (Fin.snoc j q) q`. -/
theorem snoc_pair_injective {α : Type*} {k : ℕ} {j₁ j₂ : Fin k → α} {q₁ q₂ : α}
    (heq : Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) j₁ q₁) q₁ =
      Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) j₂ q₂) q₂) :
    j₁ = j₂ ∧ q₁ = q₂ := by
  have hq : q₁ = q₂ := by
    have h := congr_fun heq (Fin.last (k + 1))
    simpa [Fin.snoc_last] using h
  refine ⟨funext fun i ↦ ?_, hq⟩
  have h := congr_fun heq i.castSucc.castSucc
  simpa [Fin.snoc_castSucc] using h

end Remark6

end Papers.arxiv_2605_02248
