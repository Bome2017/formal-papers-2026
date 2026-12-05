module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter P. Pálfy, Alex D. Simonyi, "Finite
   groups with large sum of element orders compared to cyclic groups", arXiv:2610.27846,
   https://arxiv.org/abs/2610.27846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27846.Preliminaries

import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.Positivity

/-!
# First Steps: Cyclic-Index Bounds and Normal Sylow Reduction for `arXiv:2610.27846`

Formalization of Section 3 of Pálfy--Simonyi, "Finite groups with large sum of
element orders compared to cyclic groups" (`arXiv:2610.27846`), establishing the upper bound on
the minimum index `minCyclicIndex G` of a cyclic subgroup, the ten exceptional cases when
$\psi'(G) \ge 1/3$, and Proposition 1 reducing to either a cyclic normal Sylow subgroup for the
largest prime divisor of $|G|$ or one of the first five exceptional cases (i)--(v).

## Main declarations

* `Papers.arxiv_2610_27846.c_bound`: Eq. `\label{c-bound}`, strict upper bound on
  `minCyclicIndex G` in terms of `1 / Group.normalizedElementOrderSum G` and
  $\prod_{q \mid |G|} \frac{q + 1}{q}$.
* `Papers.arxiv_2610_27846.lemma3_exceptions`: Lemma 3, when
  $\psi'(G) \ge 1/3$, either `minCyclicIndex G < (Nat.card G).maxPrimeFac` or one of cases
  (i)--(x) holds.
* `Papers.arxiv_2610_27846.prop1_normal_sylow_or_cases`: Proposition 1, under
  `NoCyclicSylowInCenter G` and $\psi'(G) \ge 1/3$, either the Sylow $p$-subgroup for the largest
  prime divisor $p \mid |G|$ is cyclic and normal or one of cases (i)--(v) holds.

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Lines 304--308 (Eq. `\label{c-bound}`): `c_bound`.
* Lines 284--315: `lemma3_exceptions`.
* Lines 317--353: `prop1_normal_sylow_or_cases`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27846

/-! ### Minimum Cyclic-Index Bound and Lemma 3 -/

section LemmaThree

/-- Equation `\label{c-bound}` (`Largesum.tex:307`): for every finite nontrivial group $G$,
$c(G) < \frac{1}{\psi'(G)} \prod_{q \in \pi(|G|)} \frac{q + 1}{q}$. -/
theorem c_bound {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    (minCyclicIndex G : ℚ) <
      (1 / Group.normalizedElementOrderSum G) *
        ∏ q ∈ (Nat.card G).primeFactors, (((q : ℚ) + 1) / (q : ℚ)) := by
  set n := Nat.card G; set c := minCyclicIndex G
  have hn_gt : 1 < n := Finite.one_lt_card
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hord_g₀ : 1 < orderOf g₀ :=
    lt_of_le_of_ne (orderOf_pos g₀) (Ne.symm (mt orderOf_eq_one_iff.mp hg₀))
  have hc_lt_n : c < n := by have := orderOf_mul_minCyclicIndex_le_card g₀; nlinarith
  let _ := Fintype.ofFinite G
  have hmul_lt : Monoid.elementOrderSum G * c < n ^ 2 := by
    rw [Monoid.elementOrderSum_eq_sum, Finset.sum_mul,
      ← (by simp [Nat.card_eq_fintype_card, n, sq] : ∑ _g : G, n = n ^ 2)]
    exact Finset.sum_lt_sum (fun g _ ↦ orderOf_mul_minCyclicIndex_le_card g)
      ⟨1, Finset.mem_univ 1, by simpa only [orderOf_one, one_mul] using hc_lt_n⟩
  set P : ℚ := ∏ q ∈ n.primeFactors, (q : ℚ) / ((q : ℚ) + 1)
  set Q : ℚ := ∏ q ∈ n.primeFactors, ((q : ℚ) + 1) / (q : ℚ)
  have hP_pos : 0 < P := Finset.prod_pos fun q hq ↦ by
    have := (Nat.prime_of_mem_primeFactors hq).pos; positivity
  have hQ_pos : 0 < Q := Finset.prod_pos fun q hq ↦ by
    have := (Nat.prime_of_mem_primeFactors hq).pos; positivity
  have hPQ : P * Q = 1 := by
    dsimp [P, Q]; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun q hq ↦ ?_
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
    have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hq0, hq1]
  have hsum_pos : (0 : ℚ) < Monoid.elementOrderSum G :=
    Nat.cast_pos.mpr (Monoid.elementOrderSum_pos G)
  have h3 : (Monoid.elementOrderSum G : ℚ) * (c : ℚ) * P < (Nat.cyclicElementOrderSum n : ℚ) :=
    lt_trans (mul_lt_mul_of_pos_right (by exact_mod_cast hmul_lt) hP_pos)
      (div_mul_sq_lt_cyclicElementOrderSum_prod hn_gt)
  have h4 : (Monoid.elementOrderSum G : ℚ) * (c : ℚ) < (Nat.cyclicElementOrderSum n : ℚ) * Q := by
    calc (Monoid.elementOrderSum G : ℚ) * (c : ℚ)
        = (Monoid.elementOrderSum G : ℚ) * (c : ℚ) * P * Q := by rw [mul_assoc, hPQ, mul_one]
      _ < (Nat.cyclicElementOrderSum n : ℚ) * Q := mul_lt_mul_of_pos_right h3 hQ_pos
  rw [Group.normalizedElementOrderSum_def]
  change (c : ℚ) < (1 / ((Monoid.elementOrderSum G : ℚ) / (Nat.cyclicElementOrderSum n : ℚ))) * Q
  rw [one_div_div, div_mul_eq_mul_div, lt_div_iff₀ hsum_pos]; linarith

private lemma prod_ico_add_one_div (p : ℕ) (hp : 11 ≤ p) :
    ∏ t ∈ Finset.Ico 11 (p + 1), (((t : ℚ) + 1) / (t : ℚ)) = ((p : ℚ) + 1) / 11 := by
  induction p, hp using Nat.le_induction with
  | base => rw [show (11 : ℕ) + 1 = 12 by rfl]; norm_num [Finset.prod_Ico_succ_top]
  | succ k _hk ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 11 ≤ k + 1), ih]
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hk1]

private lemma one_le_prod_rat (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ q ∈ s, 1 ≤ f q) :
    1 ≤ ∏ q ∈ s, f q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := hf a (Finset.mem_insert_self a s)
    have hs1 := ih fun q hq ↦ hf q (Finset.mem_insert_of_mem hq)
    nlinarith

private lemma prod_add_one_div_le_of_subset {s t : Finset ℕ} (hst : s ⊆ t) (ht : ∀ q ∈ t, 0 < q) :
    ∏ q ∈ s, (((q : ℚ) + 1) / (q : ℚ)) ≤ ∏ q ∈ t, (((q : ℚ) + 1) / (q : ℚ)) := by
  have hs_pos : 0 ≤ ∏ q ∈ s, (((q : ℚ) + 1) / (q : ℚ)) := Finset.prod_nonneg fun q hq ↦ by
    have : (0 : ℚ) < q := Nat.cast_pos.mpr (ht q (hst hq)); positivity
  have hdiff : 1 ≤ ∏ q ∈ t \ s, (((q : ℚ) + 1) / (q : ℚ)) :=
    one_le_prod_rat (t \ s) _ fun q hq ↦ by
      have hq_pos : (0 : ℚ) < q := Nat.cast_pos.mpr (ht q (Finset.sdiff_subset hq))
      rw [one_le_div hq_pos]; linarith
  rw [← Finset.prod_sdiff hst]; exact le_mul_of_one_le_left hs_pos hdiff

private lemma small_exceptions_decide :
    ∀ S ∈ ({2, 3, 5, 7} : Finset ℕ).powerset, ∀ c ∈ Finset.Icc 1 8, S.Nonempty →
      c * (∏ q ∈ S, q) < 3 * (∏ q ∈ S, (q + 1)) →
      (∀ q ∈ ({2, 3, 5, 7} : Finset ℕ), q ∣ c → q ∈ S) →
      c < S.sup id ∨ (c = 2 ∧ S = {2}) ∨ (c = 3 ∧ S = {3}) ∨ (c = 3 ∧ S = {2, 3}) ∨
        (c = 4 ∧ S = {2}) ∨ (c = 4 ∧ S = {2, 3}) ∨ (c = 5 ∧ S = {2, 5}) ∨
        (c = 5 ∧ S = {2, 3, 5}) ∨ (c = 6 ∧ S = {2, 3, 5}) ∨
        (c = 7 ∧ S = {2, 3, 5, 7}) ∨ (c = 8 ∧ S = {2, 3, 5, 7}) := by
  decide

private lemma mem_small_primes_pos {q : ℕ} (hq : q ∈ ({2, 3, 5, 7} : Finset ℕ)) : 0 < q := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega

private lemma small_exceptions_cases {S : Finset ℕ} (hS_ne : S.Nonempty)
    (hS_sub : S ⊆ ({2, 3, 5, 7} : Finset ℕ)) {c : ℕ} (hc1 : 1 ≤ c)
    (hc_lt : (c : ℚ) < 3 * ∏ q ∈ S, (((q : ℚ) + 1) / (q : ℚ)))
    (hdvd : ∀ q ∈ ({2, 3, 5, 7} : Finset ℕ), q ∣ c → q ∈ S) :
    c < S.max' hS_ne ∨ (c = 2 ∧ S = {2}) ∨ (c = 3 ∧ S = {3}) ∨ (c = 3 ∧ S = {2, 3}) ∨
      (c = 4 ∧ S = {2}) ∨ (c = 4 ∧ S = {2, 3}) ∨ (c = 5 ∧ S = {2, 5}) ∨
      (c = 5 ∧ S = {2, 3, 5}) ∨ (c = 6 ∧ S = {2, 3, 5}) ∨
      (c = 7 ∧ S = {2, 3, 5, 7}) ∨ (c = 8 ∧ S = {2, 3, 5, 7}) := by
  have hprod_le := prod_add_one_div_le_of_subset hS_sub fun _ hq ↦ mem_small_primes_pos hq
  have hprod_eval : ∏ q ∈ ({2, 3, 5, 7} : Finset ℕ), (((q : ℚ) + 1) / (q : ℚ)) = 96 / 35 := by
    norm_num [Finset.prod_insert]
  have hc_le8 : c ≤ 8 := Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (c : ℚ) < 9) : c < 9)
  have hprod_pos : (0 : ℚ) < ∏ q ∈ S, (q : ℚ) :=
    Finset.prod_pos fun q hq ↦ Nat.cast_pos.mpr (mem_small_primes_pos (hS_sub hq))
  have hc_nat : c * (∏ q ∈ S, q) < 3 * (∏ q ∈ S, (q + 1)) := by
    rw [Finset.prod_div_distrib, mul_div_assoc', lt_div_iff₀ hprod_pos] at hc_lt
    exact_mod_cast (show ((c * ∏ q ∈ S, q : ℕ) : ℚ) < ((3 * ∏ q ∈ S, (q + 1) : ℕ) : ℚ) by
      push_cast; linarith)
  have hsup : S.sup id = S.max' hS_ne := le_antisymm
    (Finset.sup_le fun x hx ↦ Finset.le_max' S x hx)
    (Finset.max'_le S hS_ne _ fun x hx ↦ Finset.le_sup (f := id) hx)
  rw [← hsup]
  exact small_exceptions_decide S (Finset.mem_powerset.mpr hS_sub) c
    (Finset.mem_Icc.mpr ⟨hc1, hc_le8⟩) hS_ne hc_nat hdvd

/-- **Lemma 3** (`\label{exceptions}`, `Largesum.tex:284-299`): if $\psi'(G) \ge 1/3$, then
either $c(G) < p$ where $p$ is the largest prime divisor of $|G|$, or one of the ten cases
(i)--(x) occurs. -/
theorem lemma3_exceptions {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hpsi : 1 / 3 ≤ Group.normalizedElementOrderSum G) :
    let p := (Nat.card G).maxPrimeFac; let c := minCyclicIndex G
    c < p ∨ (c = 2 ∧ (Nat.card G).primeFactors = {2}) ∨
      (c = 3 ∧ (Nat.card G).primeFactors = {3}) ∨ (c = 3 ∧ (Nat.card G).primeFactors = {2, 3}) ∨
      (c = 4 ∧ (Nat.card G).primeFactors = {2}) ∨ (c = 4 ∧ (Nat.card G).primeFactors = {2, 3}) ∨
      (c = 5 ∧ (Nat.card G).primeFactors = {2, 5}) ∨
      (c = 5 ∧ (Nat.card G).primeFactors = {2, 3, 5}) ∨
      (c = 6 ∧ (Nat.card G).primeFactors = {2, 3, 5}) ∨
      (c = 7 ∧ (Nat.card G).primeFactors = {2, 3, 5, 7}) ∨
      (c = 8 ∧ (Nat.card G).primeFactors = {2, 3, 5, 7}) := by
  intro p c
  have hn_gt : 1 < Nat.card G := Finite.one_lt_card
  have hprod_pos : 0 < ∏ q ∈ (Nat.card G).primeFactors, (((q : ℚ) + 1) / (q : ℚ)) :=
    Finset.prod_pos fun q hq ↦ by have := (Nat.prime_of_mem_primeFactors hq).pos; positivity
  have hinv_le : 1 / Group.normalizedElementOrderSum G ≤ 3 := by
    rw [div_le_iff₀ (Group.normalizedElementOrderSum_pos G)]; linarith
  have hc_lt : (c : ℚ) < 3 * ∏ q ∈ (Nat.card G).primeFactors, (((q : ℚ) + 1) / (q : ℚ)) :=
    lt_of_lt_of_le (c_bound (G := G)) (mul_le_mul_of_nonneg_right hinv_le hprod_pos.le)
  by_cases hp11 : 11 ≤ p
  · left
    have hsub : (Nat.card G).primeFactors ⊆
        ({2, 3, 5, 7} : Finset ℕ) ∪ Finset.Ico 11 (p + 1) := fun q hq ↦ by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqle : q ≤ p := Nat.le_maxPrimeFac (by omega) hqp (Nat.dvd_of_mem_primeFactors hq)
      by_cases h11 : q < 11
      · refine Finset.mem_union_left _ ?_
        have := hqp.two_le; interval_cases q <;> first | exact absurd hqp (by decide) | simp
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hdisj : Disjoint ({2, 3, 5, 7} : Finset ℕ) (Finset.Ico 11 (p + 1)) := by
      rw [Finset.disjoint_left]; intro q hq1 hq2
      have := (Finset.mem_Ico.mp hq2).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq1; omega
    have hprod_le := prod_add_one_div_le_of_subset hsub fun q hq ↦ by
      rcases Finset.mem_union.mp hq with h | h
      · exact mem_small_primes_pos h
      · have := (Finset.mem_Ico.mp h).1; omega
    rw [Finset.prod_union hdisj, prod_ico_add_one_div p hp11, show ∏ q ∈ ({2, 3, 5, 7} : Finset ℕ),
      (((q : ℚ) + 1) / (q : ℚ)) = 96 / 35 by norm_num [Finset.prod_insert]] at hprod_le
    have hpQ : (11 : ℚ) ≤ p := by exact_mod_cast hp11
    have hbound : (c : ℚ) < (288 / 385) * ((p : ℚ) + 1) := by
      have := mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℚ) ≤ 3); linarith
    exact_mod_cast lt_trans hbound (by linarith : (288 / 385 : ℚ) * ((p : ℚ) + 1) < (p : ℚ))
  · have hsub : (Nat.card G).primeFactors ⊆ ({2, 3, 5, 7} : Finset ℕ) := fun q hq ↦ by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqle : q ≤ p := Nat.le_maxPrimeFac (by omega) hqp (Nat.dvd_of_mem_primeFactors hq)
      have hq_lt11 : q < 11 := by omega
      have := hqp.two_le; interval_cases q <;> first | exact absurd hqp (by decide) | simp
    have hne : (Nat.card G).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn_gt
    have hp_eq : p = (Nat.card G).primeFactors.max' hne := le_antisymm
      (Finset.le_max' _ _ (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_maxPrimeFac_of_one_lt hn_gt, Nat.maxPrimeFac_dvd, by omega⟩))
      (by obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp (Finset.max'_mem _ hne)
          exact Nat.le_maxPrimeFac (by omega) hq hd)
    have hdvd_mem : ∀ q ∈ ({2, 3, 5, 7} : Finset ℕ), q ∣ c → q ∈ (Nat.card G).primeFactors :=
      fun q hq hqc ↦ by
        have hqp : q.Prime := by
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact Nat.prime_two
          · rcases Finset.mem_insert.mp hq with rfl | hq
            · exact Nat.prime_three
            · rcases Finset.mem_insert.mp hq with rfl | hq
              · decide
              · rw [Finset.mem_singleton.mp hq]; decide
        exact Nat.mem_primeFactors.mpr
          ⟨hqp, dvd_trans hqc (minCyclicIndex_dvd_card G), Nat.card_pos.ne'⟩
    simpa only [← hp_eq] using
      small_exceptions_cases hne hsub (minCyclicIndex_pos G) hc_lt hdvd_mem

end LemmaThree

/-! ### Proposition 1: Normal Cyclic Sylow or Cases (i)--(v) -/

section PropositionOne

private lemma maxPrimeFac_eq_of_primeFactors_subset {n p : ℕ} (hn : 1 < n)
    (hp : p ∈ n.primeFactors) (hle : ∀ q ∈ n.primeFactors, q ≤ p) : n.maxPrimeFac = p :=
  le_antisymm (hle _ (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_maxPrimeFac_of_one_lt hn, Nat.maxPrimeFac_dvd, by omega⟩))
    (Nat.le_maxPrimeFac (by omega)
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))

private lemma sylow_le_of_isCyclic_of_not_dvd_index {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {C : Subgroup G} (hC : IsCyclic C) (hndvd : ¬ p ∣ C.index) :
    ∃ P : Sylow p G, (P : Subgroup G) ≤ C ∧ IsCyclic P := by
  let Q : Sylow p C := default
  let P₀ : Subgroup G := (Q : Subgroup C).map C.subtype
  have hP₀_le : P₀ ≤ C := Subgroup.map_subtype_le (Q : Subgroup C)
  have hcard_Q : Nat.card P₀ = Nat.card Q := Nat.card_congr
    (Subgroup.equivMapOfInjective (Q : Subgroup C) C.subtype C.subtype_injective).symm.toEquiv
  have hP₀_idx : P₀.index = Q.index * C.index := by
    have h1 := P₀.card_mul_index; have h2 := Q.card_mul_index; have h3 := C.card_mul_index
    have hpos : 0 < Nat.card P₀ := Nat.card_pos; nlinarith
  have hP₀_ndvd : ¬ p ∣ P₀.index :=
    hP₀_idx ▸ (Fact.out : p.Prime).not_dvd_mul Q.not_dvd_index hndvd
  exact ⟨(Q.isPGroup.map C.subtype).toSylow hP₀_ndvd, hP₀_le,
    isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hP₀_le)
      (Subgroup.subgroupOfEquivOfLe hP₀_le).surjective⟩

private lemma sylow_normal_of_le_cyclic_of_index_dvd {G : Type*} [Group G] [Finite G]
    {q : ℕ} [Fact q.Prime] (Q : Sylow q G) {C : Subgroup G} [IsCyclic C]
    (hQC : (Q : Subgroup G) ≤ C) (hmod : ∀ d : ℕ, d ∣ C.index → d ≡ 1 [MOD q] → d = 1) :
    (Q : Subgroup G).Normal := by
  have hC_norm : C ≤ Subgroup.normalizer ((Q : Subgroup G) : Set G) := by
    refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    let _ : CommGroup C := ‹IsCyclic C›.commGroup
    intro c hc x hx; exact congrArg Subtype.val (mul_comm (⟨x, hQC hx⟩ : C) ⟨c, hc⟩)
  have hdvd : Nat.card (Sylow q G) ∣ C.index :=
    Q.card_eq_index_normalizer ▸ Subgroup.index_dvd_of_le hC_norm
  have : Subsingleton (Sylow q G) :=
    Finite.card_le_one_iff_subsingleton.mp (hmod _ hdvd (card_sylow_modEq_one q G)).le
  exact Q.normal_of_subsingleton

private lemma sylow_le_center_of_le_cyclic_of_normal_of_coprime {G : Type*} [Group G] [Finite G]
    {q : ℕ} [Fact q.Prime] (Q : Sylow q G) [(Q : Subgroup G).Normal] {C : Subgroup G} [IsCyclic C]
    [IsCyclic Q] (hQC : (Q : Subgroup G) ≤ C)
    (hcop1 : C.index.Coprime q) (hcop2 : C.index.Coprime (q - 1)) :
    (Q : Subgroup G) ≤ Subgroup.center G := by
  let φ : G →* MulAut Q :=
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨g * (x : G) * g⁻¹, ‹(Q : Subgroup G).Normal›.conj_mem _ x.2 g⟩
          invFun := fun x ↦ ⟨g⁻¹ * (x : G) * g, by
            have := ‹(Q : Subgroup G).Normal›.conj_mem _ x.2 g⁻¹; simpa using this⟩
          left_inv := fun x ↦ Subtype.ext (by group)
          right_inv := fun x ↦ Subtype.ext (by group)
          map_mul' := fun x y ↦ Subtype.ext (by
            change g * ((x : G) * (y : G)) * g⁻¹ = (g * (x : G) * g⁻¹) * (g * (y : G) * g⁻¹)
            group) }
      map_one' := by ext x; simp
      map_mul' := fun g h ↦ by ext x; simp [mul_assoc] }
  have hC_ker : C ≤ φ.ker := fun c hc ↦ by
    ext x
    let _ : CommGroup C := ‹IsCyclic C›.commGroup
    have hcomm : c * (x : G) = (x : G) * c :=
      congrArg Subtype.val (mul_comm (⟨c, hc⟩ : C) ⟨(x : G), hQC x.2⟩)
    change c * (x : G) * c⁻¹ = (x : G); rw [hcomm, mul_inv_cancel_right]
  have hker_dvd_aut : φ.ker.index ∣ (Nat.card Q).totient := by
    rw [← IsCyclic.card_mulAut, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
    exact Subgroup.card_subgroup_dvd_card φ.range
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup
  have hcop_tot : C.index.Coprime (Nat.card Q).totient := by
    rw [hk]; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · rw [Nat.totient_prime_pow Fact.out hk_pos]; exact (hcop1.pow_right _).mul_right hcop2
  have hker_top : φ.ker = ⊤ := Subgroup.index_eq_one.mp
    (Nat.eq_one_of_dvd_coprimes hcop_tot (Subgroup.index_dvd_of_le hC_ker) hker_dvd_aut)
  intro x hx; rw [Subgroup.mem_center_iff]; intro g
  have heq : g * x * g⁻¹ = x :=
    congrArg Subtype.val (DFunLike.congr_fun (hker_top ▸ Subgroup.mem_top g : g ∈ φ.ker) ⟨x, hx⟩)
  exact mul_inv_eq_iff_eq_mul.mp heq

private lemma sylow_center_absurd_of_prime_index {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) {r q : ℕ} (hq : q.Prime) (hq_dvd : q ∣ Nat.card G)
    (hndvd : ¬ q ∣ r) (hcop1 : r.Coprime q) (hcop2 : r.Coprime (q - 1))
    (hmod : ∀ d : ℕ, d ∣ r → d ≡ 1 [MOD q] → d = 1) (hc : minCyclicIndex G = r) : False := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨C, hC_cyc, hC_idx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
  have hCr : C.index = r := hC_idx.trans hc
  obtain ⟨Q, hQ_le, hQ_cyc⟩ := sylow_le_of_isCyclic_of_not_dvd_index (p := q) hC_cyc (hCr ▸ hndvd)
  have hQ_norm : (Q : Subgroup G).Normal :=
    sylow_normal_of_le_cyclic_of_index_dvd Q hQ_le fun d hd ↦ hmod d (hCr ▸ hd)
  have hQ_cent := sylow_le_center_of_le_cyclic_of_normal_of_coprime Q hQ_le
    (hCr ▸ hcop1) (hCr ▸ hcop2)
  rw [noCyclicSylowInCenter_iff] at hZ
  exact hZ q hq hq_dvd Q hQ_cyc hQ_cent

private lemma card_sup_of_normal_disjoint {G : Type*} [Group G]
    (N K : Subgroup G) [N.Normal] (hdisj : Disjoint N K) :
    Nat.card ↥(N ⊔ K) = Nat.card N * Nat.card K := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (K ⊔ N))
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf K)
  have hc1 : Nat.card (N.subgroupOf (K ⊔ N)) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  have hsub_bot : N.subgroupOf K = ⊥ := by
    ext x; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot]
    exact ⟨fun hx ↦ Subtype.ext (Subgroup.mem_bot.mp ((disjoint_iff.mp hdisj) ▸
      (⟨hx, x.2⟩ : (x : G) ∈ N ⊓ K))), fun hx ↦ hx ▸ N.one_mem⟩
  have hq := Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient K N).toEquiv
  rw [hc1] at h1; rw [hq] at h2; rw [hsub_bot, Subgroup.card_bot, mul_one] at h2
  rw [sup_comm N K, h1, h2, mul_comm]

private lemma normal_of_le_normal_of_subsingleton_sylow {G : Type*} [Group G]
    {p : ℕ} {K : Subgroup G} [K.Normal] [Subsingleton (Sylow p K)]
    (P : Sylow p G) (hPK : (P : Subgroup G) ≤ K) : (P : Subgroup G).Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  have hg_le : ((g • P : Sylow p G) : Subgroup G) ≤ K := fun z hz ↦ by
    have hz' : z ∈ ((g • P : Sylow p G) : Set G) := hz
    rw [Sylow.coe_smul] at hz'
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hz'
    exact ‹K.Normal›.conj_mem _ (hPK hy) g
  have hconj := Sylow.subtype_injective (Subsingleton.elim ((g • P).subtype hg_le) (P.subtype hPK))
  exact (Subgroup.mem_normalizer_iff.mp (Sylow.smul_eq_iff_mem_normalizer.mp hconj) x).mp hx

private lemma sylow_eq_of_le_normalizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {P Q : Sylow p G}
    (hPQ : (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G)) : P = Q := by
  let N := Subgroup.normalizer (Q : Set G)
  have hQ_le : (Q : Subgroup G) ≤ N := Subgroup.le_normalizer
  have hQ_norm : (Q.subtype hQ_le : Subgroup N).Normal := by
    rw [Sylow.coe_subtype]; exact Subgroup.normal_in_normalizer
  have : Unique (Sylow p N) := Sylow.unique_of_normal _ hQ_norm
  exact Sylow.subtype_injective (Subsingleton.elim (P.subtype hPQ) (Q.subtype hQ_le))

private lemma case_vi_normal_sylow_or_absurd {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hpsi : 1 / 3 ≤ Group.normalizedElementOrderSum G)
    (hc : minCyclicIndex G = 5) (hpf : (Nat.card G).primeFactors = {2, 5}) :
    ∃ P : Sylow (Nat.card G).maxPrimeFac G, IsCyclic P ∧ (P : Subgroup G).Normal := by
  classical
  have hn_gt : 1 < Nat.card G := Finite.one_lt_card
  set n := Nat.card G
  rw [maxPrimeFac_eq_of_primeFactors_subset (p := 5) hn_gt (by rw [hpf]; simp) fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega]
  have ha1 : 1 ≤ n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by omega)
    (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  have hb1 : 1 ≤ n.factorization 5 := (by decide : Nat.Prime 5).factorization_pos_of_dvd (by omega)
    (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  set a := n.factorization 2; set b := n.factorization 5
  have hn_eq : n = 2 ^ a * 5 ^ b := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0), hpf]
    rw [Finset.prod_pair (by decide)]
  have hn_eq' : Nat.card G = 2 ^ a * 5 ^ b := hn_eq
  have hmin2 : n.minFac = 2 := le_antisymm
    (Nat.minFac_le_of_dvd le_rfl (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)))
    (Nat.minFac_prime (by omega)).two_le
  obtain ⟨C, hC_cyc, hC_idx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
  have hC_idx5 : C.index = 5 := hC_idx.trans hc
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨R, _, hR_cyc⟩ :=
    sylow_le_of_isCyclic_of_not_dvd_index (p := 2) hC_cyc (by rw [hC_idx5]; decide)
  have hcompl := IsCyclic.isComplement' hmin2 hR_cyc
  set P_ker : Subgroup G := (MonoidHom.transferSylow R (hR_cyc.normalizer_le_centralizer hmin2)).ker
  have hP_ker_norm : P_ker.Normal := MonoidHom.normal_ker _
  have hR_card : Nat.card (R : Subgroup G) = 2 ^ a := R.card_eq_multiplicity
  have hP_ker_card : Nat.card P_ker = 5 ^ b := by
    have hmul := hcompl.card_mul_card; rw [hR_card, hn_eq'] at hmul
    exact Nat.mul_right_cancel (pow_pos two_pos a) (hmul.trans (mul_comm _ _))
  have hP_ker_pg : IsPGroup 5 P_ker := IsPGroup.iff_card.mpr ⟨b, hP_ker_card⟩
  have hP_ker_ndvd : ¬ 5 ∣ P_ker.index := by
    have hidx : P_ker.index = 2 ^ a := by
      have hmul := P_ker.card_mul_index; rw [hP_ker_card, hn_eq'] at hmul
      exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 5) b) (hmul.trans (mul_comm _ _))
    rw [hidx]
    exact (by decide : Nat.Prime 5).coprime_iff_not_dvd.mp
      ((by decide : Nat.Coprime 5 2).pow_right a)
  let P : Sylow 5 G := hP_ker_pg.toSylow hP_ker_ndvd
  by_cases hP_cyc : IsCyclic P
  · exact ⟨P, hP_cyc, hP_ker_norm⟩
  · exfalso
    have hb2 : 2 ≤ b := by
      by_contra hlt; exact hP_cyc (isCyclic_of_prime_card (by
        change Nat.card P_ker = 5; rw [hP_ker_card, (by omega : b = 1), pow_one]))
    obtain ⟨R', hR'_card⟩ := exists_subgroup_card_eq_of_isCyclic
      (hR_card ▸ Nat.pow_dvd_pow 2 (by omega : a - 1 ≤ a))
    let R'_G : Subgroup G := R'.map (R : Subgroup G).subtype
    have hR'_G_card : Nat.card R'_G = 2 ^ (a - 1) := by
      rw [← hR'_card]
      exact Nat.card_congr (Subgroup.equivMapOfInjective R' (R : Subgroup G).subtype
        (Subgroup.subtype_injective _)).symm.toEquiv
    let H : Subgroup G := P_ker ⊔ R'_G
    have hH_card : Nat.card H = 5 ^ b * 2 ^ (a - 1) := by
      rw [card_sup_of_normal_disjoint P_ker R'_G
        (hcompl.disjoint.mono_right (Subgroup.map_subtype_le R')), hP_ker_card, hR'_G_card]
    set m := 2 ^ (a - 1) * 5 ^ (b - 1)
    have hm_pos : 0 < m := by positivity
    have hpow_a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', show a - 1 + 1 = a by omega]
    have hpow_b : 5 ^ b = 5 * 5 ^ (b - 1) := by rw [← pow_succ', show b - 1 + 1 = b by omega]
    have hn_10m : n = 10 * m := by rw [hn_eq, hpow_a, hpow_b]; dsimp [m]; ring
    have hH_5m : Nat.card H = 5 * m := by rw [hH_card, hpow_b]; dsimp [m]; ring
    let π := QuotientGroup.mk' P_ker
    have hH_map_card : Nat.card (H.map π) = 2 ^ (a - 1) := by
      let f := π.domRestrict H
      have hker_f : f.ker = P_ker.subgroupOf H := by ext x; simp [f, π]
      have hker_card : Nat.card f.ker = 5 ^ b := by
        rw [hker_f, Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv, hP_ker_card]
      have hrange_eq : f.range = H.map π := by ext q; simp [f, Subgroup.mem_map]
      have hlag := f.ker.card_mul_index
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,
        hker_card, hrange_eq, hH_card] at hlag
      exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 5) b) hlag
    have hQ_card : Nat.card (G ⧸ P_ker) = 2 ^ a := by
      have := P_ker.card_mul_index; rw [Subgroup.index_eq_card, hP_ker_card, hn_eq'] at this
      exact Nat.mul_left_cancel (pow_pos (by decide : 0 < 5) b) (this.trans (mul_comm _ _))
    have hord_gen : ∀ g : G, orderOf g ≤ if g ∈ H then m else 2 * m := fun g ↦ by
      let S := Subgroup.zpowers g
      have hSP_lt : S ⊓ P_ker < P_ker := lt_of_le_of_ne inf_le_right fun heq ↦
        hP_cyc (isCyclic_of_surjective
          (Subgroup.subgroupOfEquivOfLe (heq ▸ inf_le_left : P_ker ≤ S))
          (Subgroup.subgroupOfEquivOfLe (heq ▸ inf_le_left : P_ker ≤ S)).surjective)
      have hSP_card_lt : Nat.card ↥(S ⊓ P_ker) < 5 ^ b := by
        rw [← hP_ker_card]
        exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le inf_le_right))
          fun heq ↦ hSP_lt.ne (Subgroup.eq_of_le_of_card_ge inf_le_right heq.ge)
      obtain ⟨r, -, hr_eq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
        (hP_ker_card ▸ Subgroup.card_dvd_of_le (inf_le_right : S ⊓ P_ker ≤ P_ker))
      have hr_lt : r < b := by
        by_contra hge; have := Nat.pow_le_pow_right (by decide : 1 ≤ 5) (by omega : b ≤ r); omega
      have hSP_dvd : Nat.card ↥(S ⊓ P_ker) ∣ 5 ^ (b - 1) := hr_eq ▸ Nat.pow_dvd_pow 5 (by omega)
      let ψ := π.domRestrict S
      have hker_ψ : ψ.ker = (S ⊓ P_ker).subgroupOf S := by
        ext x
        change QuotientGroup.mk' P_ker (x : G) = 1 ↔ (x : G) ∈ S ∧ (x : G) ∈ P_ker
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact ⟨fun hxP ↦ ⟨x.2, hxP⟩, fun hx ↦ hx.2⟩
      have hord_mul : orderOf g = Nat.card ↥(S ⊓ P_ker) * Nat.card ψ.range := by
        have hlag := ψ.ker.card_mul_index
        rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv,
          hker_ψ, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv,
          Nat.card_zpowers] at hlag
        exact hlag.symm
      split_ifs with hgH
      · have hrange_le : ψ.range ≤ H.map π := by
          rintro _ ⟨x, rfl⟩; exact ⟨(x : G), Subgroup.zpowers_le.mpr hgH x.2, rfl⟩
        exact Nat.le_of_dvd hm_pos (by
          rw [hord_mul, mul_comm]; dsimp [m]
          exact mul_dvd_mul (hH_map_card ▸ Subgroup.card_dvd_of_le hrange_le) hSP_dvd)
      · exact Nat.le_of_dvd (by positivity) (by
          rw [hord_mul, show 2 * m = 5 ^ (b - 1) * 2 ^ a by rw [hpow_a]; dsimp [m]; ring]
          exact mul_dvd_mul hSP_dvd (hQ_card ▸ Subgroup.card_subgroup_dvd_card ψ.range))
    let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H
    have hH_fcard : (Finset.univ.filter (fun g : G ↦ g ∈ H)).card = 5 * m := by
      rw [← hH_5m, Nat.card_eq_fintype_card]
      exact Finset.card_bij (fun g hg ↦ (⟨g, (Finset.mem_filter.mp hg).2⟩ : H))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
    have hHc_fcard : (Finset.univ.filter (fun g : G ↦ g ∉ H)).card = 5 * m := by
      have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G)
        (fun g : G ↦ g ∈ H) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        ← Nat.card_eq_fintype_card] at htot
      rw [hH_fcard, show Nat.card G = 10 * m from hn_10m] at htot; omega
    have hsum_le : Monoid.elementOrderSum G ≤ 15 * m ^ 2 := by
      rw [Monoid.elementOrderSum_eq_sum,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G) (fun g : G ↦ g ∈ H)]
      have h1 : ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∈ H), orderOf g ≤ 5 * m ^ 2 :=
        (Finset.sum_le_sum fun g hg ↦ by
          simpa [(Finset.mem_filter.mp hg).2] using hord_gen g).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul, hH_fcard]; ring)
      have h2 : ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∉ H), orderOf g ≤ 10 * m ^ 2 :=
        (Finset.sum_le_sum fun g hg ↦ by
          simpa [(Finset.mem_filter.mp hg).2] using hord_gen g).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul, hHc_fcard]; ring)
      omega
    have hcyc_gt : (5 / 9 : ℚ) * (n : ℚ) ^ 2 < (Nat.cyclicElementOrderSum n : ℚ) := by
      have h := div_mul_sq_lt_cyclicElementOrderSum_prod hn_gt
      have hp59 : ∏ q ∈ n.primeFactors, ((q : ℚ) / ((q : ℚ) + 1)) = 5 / 9 := by
        rw [hpf, Finset.prod_pair (by decide)]; norm_num
      rw [hp59, mul_comm] at h; exact h
    have hsum_ge :
        (1 / 3 : ℚ) * (Nat.cyclicElementOrderSum n : ℚ) ≤ (Monoid.elementOrderSum G : ℚ) := by
      rw [Group.normalizedElementOrderSum_def] at hpsi
      exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (by omega)))).mp hpsi
    have hsum_leQ : (Monoid.elementOrderSum G : ℚ) ≤ 15 * (m : ℚ) ^ 2 := by exact_mod_cast hsum_le
    have hnQ : (n : ℚ) = 10 * (m : ℚ) := by exact_mod_cast hn_10m
    have hmQ : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
    rw [hnQ] at hcyc_gt; nlinarith

private lemma card_sylow_eq_prime_of_dvd_of_not_sq_dvd {H : Type*} [Group H] [Finite H]
    {q : ℕ} [Fact q.Prime] (hq_dvd : q ∣ Nat.card H) (hnsq : ¬ q ^ 2 ∣ Nat.card H)
    (S : Sylow q H) : Nat.card S = q := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp S.isPGroup
  have hdvd : q ^ k ∣ Nat.card H := hk ▸ Subgroup.card_subgroup_dvd_card (S : Subgroup H)
  have h1 : 1 ≤ k := by
    by_contra h0; have hmul := S.card_mul_index
    rw [hk, (by omega : k = 0), pow_zero, one_mul] at hmul; exact S.not_dvd_index (hmul ▸ hq_dvd)
  have hlt : k < 2 := by
    by_contra h2; exact hnsq (dvd_trans (Nat.pow_dvd_pow q (by omega : 2 ≤ k)) hdvd)
  rw [hk, show k = 1 by omega, pow_one]

private lemma card_elements_orderOf_eq_of_card_sylow_eq_prime {H : Type*} [Group H] [Fintype H]
    {q : ℕ} [Fact q.Prime] (hq_card : ∀ Q : Sylow q H, Nat.card Q = q) :
    Nat.card (Sylow q H) * (q - 1) ≤ (Finset.univ.filter fun x : H ↦ orderOf x = q).card := by
  classical
  let _ := Fintype.ofFinite (Sylow q H)
  let f : Sylow q H → Finset H :=
    fun Q ↦ Finset.univ.filter fun x : H ↦ x ∈ (Q : Subgroup H) ∧ x ≠ 1
  have hord_of : ∀ Q : Sylow q H, ∀ x ∈ (Q : Subgroup H), x ≠ 1 → orderOf x = q :=
    fun Q x hx h1 ↦ by
      have hdvd : orderOf (⟨x, hx⟩ : (Q : Subgroup H)) ∣ q :=
        dvd_trans (orderOf_dvd_natCard _) (dvd_of_eq (hq_card Q))
      rw [← Subgroup.orderOf_coe (⟨x, hx⟩ : (Q : Subgroup H))] at hdvd
      exact ((Nat.dvd_prime (Fact.out : q.Prime)).mp hdvd).resolve_left fun he ↦
        h1 (orderOf_eq_one_iff.mp he)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow q H)) f := by
    intro Q₁ _ Q₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
    have hcard : q ≤ Nat.card ↥((Q₁ : Subgroup H) ⊓ (Q₂ : Subgroup H)) := by
      have hdvd := Subgroup.card_dvd_of_le
        (le_inf (Subgroup.zpowers_le.mpr h1.1) (Subgroup.zpowers_le.mpr h2.1))
      rw [Nat.card_zpowers, hord_of Q₁ x h1.1 h1.2] at hdvd; exact Nat.le_of_dvd Nat.card_pos hdvd
    exact hne (Sylow.ext
      ((Subgroup.eq_of_le_of_card_ge inf_le_left (le_trans (hq_card Q₁).le hcard)).symm.trans
        (Subgroup.eq_of_le_of_card_ge inf_le_right (le_trans (hq_card Q₂).le hcard))))
  have hsub : Finset.univ.biUnion f ⊆ Finset.univ.filter fun x : H ↦ orderOf x = q := fun x hx ↦ by
    obtain ⟨Q, _, hxQ⟩ := Finset.mem_biUnion.mp hx; have h := (Finset.mem_filter.mp hxQ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord_of Q x h.1 h.2⟩
  have hcard_f : ∀ Q : Sylow q H, (f Q).card = q - 1 := fun Q ↦ by
    let _ := Fintype.ofFinite Q
    have hQ_fc : (Finset.univ.filter fun x : H ↦ x ∈ (Q : Subgroup H)).card = q := by
      refine (Finset.card_bij (fun x hx ↦ (⟨x, (Finset.mem_filter.mp hx).2⟩ : Q))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)).trans ?_
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact hq_card Q
    have heq : f Q = (Finset.univ.filter fun x : H ↦ x ∈ (Q : Subgroup H)).erase 1 := by
      ext x; simp only [f, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q.one_mem⟩), hQ_fc]
  have hbi : (Finset.univ.biUnion f).card = Nat.card (Sylow q H) * (q - 1) := by
    rw [Finset.card_biUnion hdisj]
    simp only [hcard_f, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  exact hbi ▸ Finset.card_le_card hsub

private lemma normal_sylow_five_of_card_thirty {H : Type*} [Group H] [Finite H]
    (hcard : Nat.card H = 30) (Q₅ : Sylow 5 H) : (Q₅ : Subgroup H).Normal := by
  classical
  let _ := Fintype.ofFinite H
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_contra hnot
  have hQ₅_c : ∀ S : Sylow 5 H, Nat.card S = 5 :=
    card_sylow_eq_prime_of_dvd_of_not_sq_dvd (by rw [hcard]; decide) (by rw [hcard]; decide)
  have hQ₃_c : ∀ S : Sylow 3 H, Nat.card S = 3 :=
    card_sylow_eq_prime_of_dvd_of_not_sq_dvd (by rw [hcard]; decide) (by rw [hcard]; decide)
  have hn5_dvd : Nat.card (Sylow 5 H) ∣ 6 := by
    rw [Q₅.card_eq_index_normalizer]
    have hidx5 : Q₅.index = 6 := by have := Q₅.card_mul_index; rw [hQ₅_c Q₅, hcard] at this; omega
    exact hidx5 ▸ Subgroup.index_dvd_of_le Subgroup.le_normalizer
  have hn5_ne1 : Nat.card (Sylow 5 H) ≠ 1 := fun h1 ↦
    hnot (have : Subsingleton (Sylow 5 H) := Finite.card_le_one_iff_subsingleton.mp h1.le
      Q₅.normal_of_subsingleton)
  have hn5_eq : Nat.card (Sylow 5 H) = 6 := by
    have hmod : Nat.card (Sylow 5 H) % 5 = 1 := by
      simpa [Nat.ModEq] using card_sylow_modEq_one 5 H
    have hle := Nat.le_of_dvd (by omega) hn5_dvd; have := Nat.card_pos (α := Sylow 5 H)
    interval_cases h : Nat.card (Sylow 5 H) <;> simp_all
  let Q₃ : Sylow 3 H := default
  have hn3_dvd : Nat.card (Sylow 3 H) ∣ 10 := by
    rw [Q₃.card_eq_index_normalizer]
    have hidx3 : Q₃.index = 10 := by have := Q₃.card_mul_index; rw [hQ₃_c Q₃, hcard] at this; omega
    exact hidx3 ▸ Subgroup.index_dvd_of_le Subgroup.le_normalizer
  have hn3_eq1 : Nat.card (Sylow 3 H) = 1 := by
    have hmod : Nat.card (Sylow 3 H) % 3 = 1 := by
      simpa [Nat.ModEq] using card_sylow_modEq_one 3 H
    have hle := Nat.le_of_dvd (by omega) hn3_dvd; have := Nat.card_pos (α := Sylow 3 H)
    interval_cases h : Nat.card (Sylow 3 H) <;> try contradiction
    · rfl
    · exfalso
      have h5 := card_elements_orderOf_eq_of_card_sylow_eq_prime hQ₅_c
      have h3 := card_elements_orderOf_eq_of_card_sylow_eq_prime hQ₃_c
      rw [hn5_eq] at h5; rw [h] at h3
      have hdisj : Disjoint (Finset.univ.filter fun x : H ↦ orderOf x = 5)
          (Finset.univ.filter fun x : H ↦ orderOf x = 3) := by
        rw [Finset.disjoint_filter]; intro x _ a b; omega
      have hsum : (Finset.univ.filter fun x : H ↦ orderOf x = 5).card +
          (Finset.univ.filter fun x : H ↦ orderOf x = 3).card ≤ Fintype.card H := by
        rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
      rw [← Nat.card_eq_fintype_card, hcard] at hsum; omega
  have : Subsingleton (Sylow 3 H) := Finite.card_le_one_iff_subsingleton.mp hn3_eq1.le
  have : (Q₃ : Subgroup H).Normal := Q₃.normal_of_subsingleton
  let M : Subgroup H := (Q₃ : Subgroup H) ⊔ (Q₅ : Subgroup H)
  have hdisj35 : Disjoint (Q₃ : Subgroup H) (Q₅ : Subgroup H) := by
    rw [disjoint_iff]; refine (Subgroup.eq_bot_iff_card _).mpr ?_
    have hd3 : Nat.card ↥((Q₃ : Subgroup H) ⊓ (Q₅ : Subgroup H)) ∣ 3 :=
      dvd_trans (Subgroup.card_dvd_of_le inf_le_left) (dvd_of_eq (hQ₃_c Q₃))
    have hd5 : Nat.card ↥((Q₃ : Subgroup H) ⊓ (Q₅ : Subgroup H)) ∣ 5 :=
      dvd_trans (Subgroup.card_dvd_of_le inf_le_right) (dvd_of_eq (hQ₅_c Q₅))
    exact Nat.eq_one_of_dvd_coprimes (by decide) hd3 hd5
  have hM_card : Nat.card M = 15 := by
    rw [card_sup_of_normal_disjoint _ _ hdisj35, hQ₃_c Q₃, hQ₅_c Q₅]
  have hM_idx : M.index = 2 := by have := M.card_mul_index; rw [hM_card, hcard] at this; omega
  have : M.Normal := Subgroup.normal_of_index_eq_two hM_idx
  have : Subsingleton (Sylow 5 M) := by
    let Q₅M : Sylow 5 M := default
    have hQ₅M_c : Nat.card Q₅M = 5 :=
      card_sylow_eq_prime_of_dvd_of_not_sq_dvd (by rw [hM_card]; decide)
        (by rw [hM_card]; decide) Q₅M
    have hdvd : Nat.card (Sylow 5 M) ∣ 3 := by
      rw [Q₅M.card_eq_index_normalizer]
      have hidx : Q₅M.index = 3 := by
        have := Q₅M.card_mul_index; rw [hQ₅M_c, hM_card] at this; omega
      exact hidx ▸ Subgroup.index_dvd_of_le Subgroup.le_normalizer
    have hmod : Nat.card (Sylow 5 M) % 5 = 1 := by
      simpa [Nat.ModEq] using card_sylow_modEq_one 5 M
    have hle := Nat.le_of_dvd (by omega) hdvd; have := Nat.card_pos (α := Sylow 5 M)
    have heq1 : Nat.card (Sylow 5 M) = 1 := by
      interval_cases h : Nat.card (Sylow 5 M) <;> omega
    exact Finite.card_le_one_iff_subsingleton.mp heq1.le
  have hQ₅_le_M : (Q₅ : Subgroup H) ≤ M := le_sup_right
  exact hnot (normal_of_le_normal_of_subsingleton_sylow Q₅ hQ₅_le_M)

private lemma case_viii_normal_sylow_or_absurd {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hc : minCyclicIndex G = 6) (hpf : (Nat.card G).primeFactors = {2, 3, 5}) :
    ∃ P : Sylow (Nat.card G).maxPrimeFac G, IsCyclic P ∧ (P : Subgroup G).Normal := by
  have hn_gt : 1 < Nat.card G := Finite.one_lt_card
  rw [maxPrimeFac_eq_of_primeFactors_subset (p := 5) hn_gt (by rw [hpf]; simp) fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨C, hC_cyc, hC_idx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
  have hC_idx6 : C.index = 6 := hC_idx.trans hc
  obtain ⟨P, hP_le, hP_cyc⟩ :=
    sylow_le_of_isCyclic_of_not_dvd_index (p := 5) hC_cyc (by rw [hC_idx6]; decide)
  by_cases hP_norm : (P : Subgroup G).Normal
  · exact ⟨P, hP_cyc, hP_norm⟩
  · exfalso
    have hC_norm_P : C ≤ Subgroup.normalizer (P : Set G) := by
      refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
      let _ : CommGroup C := hC_cyc.commGroup
      intro c hc x hx; exact congrArg Subtype.val (mul_comm (⟨x, hP_le hx⟩ : C) ⟨c, hc⟩)
    have hn5_dvd : Nat.card (Sylow 5 G) ∣ 6 :=
      P.card_eq_index_normalizer ▸ hC_idx6 ▸ Subgroup.index_dvd_of_le hC_norm_P
    have hn5_ne1 : Nat.card (Sylow 5 G) ≠ 1 := fun h1 ↦
      hP_norm (have : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
        P.normal_of_subsingleton)
    have hn5_eq : Nat.card (Sylow 5 G) = 6 := by
      have hmod : Nat.card (Sylow 5 G) % 5 = 1 := by
        simpa [Nat.ModEq] using card_sylow_modEq_one 5 G
      have hle := Nat.le_of_dvd (by omega) hn5_dvd; have := Nat.card_pos (α := Sylow 5 G)
      interval_cases h : Nat.card (Sylow 5 G) <;> simp_all
    have hC_eq_norm : C = Subgroup.normalizer (P : Set G) := by
      have hidx_eq : (Subgroup.normalizer (P : Set G)).index = C.index := by
        rw [← P.card_eq_index_normalizer, hn5_eq, hC_idx6]
      have hcard_eq : Nat.card C = Nat.card (Subgroup.normalizer (P : Set G)) := by
        have h1 := C.card_mul_index; have h2 := (Subgroup.normalizer (P : Set G)).card_mul_index
        rw [hidx_eq] at h2; exact Nat.mul_right_cancel (by rw [hC_idx6]; omega) (h1.trans h2.symm)
      exact Subgroup.eq_of_le_of_card_ge hC_norm_P hcard_eq.ge
    let φ : G →* Equiv.Perm (Sylow 5 G) := MulAction.toPermHom G (Sylow 5 G)
    have hker_le : φ.ker ≤ C := fun g hg ↦
      hC_eq_norm ▸ Sylow.smul_eq_iff_mem_normalizer.mp (DFunLike.congr_fun hg P)
    have hP_not_le_ker : ¬ (P : Subgroup G) ≤ φ.ker := fun hle ↦ by
      have hsub : Subsingleton (Sylow 5 G) := ⟨fun Q₁ Q₂ ↦
        (sylow_eq_of_le_normalizer fun x hx ↦
          Sylow.smul_eq_iff_mem_normalizer.mp (DFunLike.congr_fun (hle hx) Q₁)).symm.trans
        (sylow_eq_of_le_normalizer fun x hx ↦
          Sylow.smul_eq_iff_mem_normalizer.mp (DFunLike.congr_fun (hle hx) Q₂))⟩
      have := Finite.card_le_one_iff_subsingleton.mpr hsub; omega
    let H := φ.range; let φ' : G →* H := φ.rangeRestrict
    let P_H : Subgroup H := (P : Subgroup G).map φ'; let C_H : Subgroup H := C.map φ'
    have hP_H_le_C_H : P_H ≤ C_H := Subgroup.map_mono hP_le
    have hP_H_pg : IsPGroup 5 P_H := P.isPGroup.map φ'
    have hP_H_ne_bot : P_H ≠ ⊥ := fun hbot ↦ hP_not_le_ker fun x hx ↦
      Subtype.ext_iff.mp (show φ' x = 1 by rw [← Subgroup.mem_bot, ← hbot]; exact ⟨x, hx, rfl⟩)
    obtain ⟨r, hr_eq⟩ := IsPGroup.iff_card.mp hP_H_pg
    have hr_pos : 1 ≤ r := by
      by_contra h0; rw [(by omega : r = 0), pow_zero] at hr_eq
      exact hP_H_ne_bot ((Subgroup.eq_bot_iff_card _).mpr hr_eq)
    have hP_H_dvd_perm : Nat.card P_H ∣ 720 := by
      have hperm : Nat.card (Equiv.Perm (Sylow 5 G)) = 720 := by
        rw [Nat.card_perm, hn5_eq]; decide
      exact hperm ▸ dvd_trans (Subgroup.card_subgroup_dvd_card P_H)
        (Subgroup.card_subgroup_dvd_card H)
    have hr_eq1 : r = 1 := by
      by_contra hrne
      have : 25 ∣ 720 := dvd_trans (Nat.pow_dvd_pow 5 (by omega : 2 ≤ r)) (hr_eq ▸ hP_H_dvd_perm)
      omega
    have hP_H_card : Nat.card P_H = 5 := by rw [hr_eq, hr_eq1, pow_one]
    have hfix_P : ∀ σ ∈ C_H, (σ : Equiv.Perm (Sylow 5 G)) P = P := by
      rintro σ ⟨c, hcC, rfl⟩; exact Sylow.smul_eq_iff_mem_normalizer.mpr (hC_eq_norm ▸ hcC)
    have : Nontrivial (Sylow 5 G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨Q₀, hQ₀_ne⟩ := exists_ne P
    let S' := {Q' : Sylow 5 G // Q' ≠ P}
    let _ := Fintype.ofFinite (Sylow 5 G); let _ := Fintype.ofFinite P_H
    let _ := Fintype.ofFinite S'
    let act : P_H → S' := fun τ ↦ ⟨((τ : H) : Equiv.Perm (Sylow 5 G)) Q₀, fun heq ↦
      hQ₀_ne (((τ : H) : Equiv.Perm (Sylow 5 G)).injective
        (heq.trans (hfix_P (τ : H) (hP_H_le_C_H τ.2)).symm))⟩
    have hact_inj : Function.Injective act := fun τ₁ τ₂ hτ ↦ by
      have hfix : (((τ₁⁻¹ * τ₂ : P_H) : H) : Equiv.Perm (Sylow 5 G)) Q₀ = Q₀ := by
        have hval : ((τ₁ : H) : Equiv.Perm (Sylow 5 G)) Q₀ =
            ((τ₂ : H) : Equiv.Perm (Sylow 5 G)) Q₀ := congrArg Subtype.val hτ
        change (((τ₁ : H) : Equiv.Perm (Sylow 5 G))⁻¹ *
          ((τ₂ : H) : Equiv.Perm (Sylow 5 G))) Q₀ = Q₀
        rw [Equiv.Perm.mul_apply, ← hval, ← Equiv.Perm.mul_apply, inv_mul_cancel,
          Equiv.Perm.one_apply]
      by_contra hne; let δ : P_H := τ₁⁻¹ * τ₂
      have hδ_ne : δ ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1)
      have hdvd_δ : orderOf δ ∣ 5 := dvd_trans (orderOf_dvd_natCard δ) (dvd_of_eq hP_H_card)
      have hord_δ : orderOf δ = 5 :=
        ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd_δ).resolve_left
          fun h1 ↦ hδ_ne (orderOf_eq_one_iff.mp h1)
      have hzpow_top : Subgroup.zpowers δ = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_δ, hP_H_card])
      have hpow_fix : ∀ k : ℕ, (((δ ^ k : P_H) : H) : Equiv.Perm (Sylow 5 G)) Q₀ = Q₀ := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ, Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, hfix, ih]
      have hP_Q₀ : (P : Subgroup G) ≤ Subgroup.normalizer (Q₀ : Set G) := fun x hx ↦ by
        obtain ⟨k, hk⟩ : ∃ k : ℕ, δ ^ k = ⟨φ' x, ⟨x, hx, rfl⟩⟩ := by
          have hmem : (⟨φ' x, ⟨x, hx, rfl⟩⟩ : P_H) ∈ Subgroup.zpowers δ :=
            hzpow_top ▸ Subgroup.mem_top _
          rw [Subgroup.mem_zpowers_iff] at hmem
          obtain ⟨z, hz⟩ := hmem
          have hpos : (0 : ℤ) < orderOf δ := Nat.cast_pos.mpr (orderOf_pos δ)
          refine ⟨(z % (orderOf δ : ℤ)).toNat, ?_⟩
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne'),
            zpow_mod_orderOf, hz]
        have hfx : (φ x) Q₀ = Q₀ := by have h := hpow_fix k; rw [hk] at h; exact h
        exact Sylow.smul_eq_iff_mem_normalizer.mp hfx
      exact hQ₀_ne (sylow_eq_of_le_normalizer hP_Q₀).symm
    have hS'_card : Fintype.card S' = 5 := by
      have hcs : Fintype.card (Sylow 5 G) = 6 := by rw [← Nat.card_eq_fintype_card, hn5_eq]
      rw [Fintype.card_subtype_compl, hcs, Fintype.card_unique]
    have hact_surj : Function.Surjective act := ((Fintype.bijective_iff_injective_and_card act).mpr
      ⟨hact_inj, by rw [← Nat.card_eq_fintype_card, hP_H_card, hS'_card]⟩).2
    have hC_H_cyc : IsCyclic C_H :=
      isCyclic_of_surjective (φ'.subgroupMap C) (φ'.subgroupMap_surjective C)
    have hC_H_eq : C_H = P_H := by
      refine le_antisymm (fun σ hσ ↦ ?_) hP_H_le_C_H
      have hσ_ne : (σ : Equiv.Perm (Sylow 5 G)) Q₀ ≠ P := fun heq ↦
        hQ₀_ne ((σ : Equiv.Perm (Sylow 5 G)).injective (heq.trans (hfix_P σ hσ).symm))
      obtain ⟨τ, hτ⟩ := hact_surj ⟨(σ : Equiv.Perm (Sylow 5 G)) Q₀, hσ_ne⟩
      have hτ_Q₀ : (((τ : H) : Equiv.Perm (Sylow 5 G)) Q₀) = (σ : Equiv.Perm (Sylow 5 G)) Q₀ :=
        congrArg Subtype.val hτ
      have hσ_eq : σ = (τ : H) := by
        ext Q'
        by_cases hQ' : Q' = P
        · rw [hQ', hfix_P σ hσ, hfix_P (τ : H) (hP_H_le_C_H τ.2)]
        · obtain ⟨π, hπ⟩ := hact_surj ⟨Q', hQ'⟩
          have hπ_Q₀ : (((π : H) : Equiv.Perm (Sylow 5 G)) Q₀) = Q' := congrArg Subtype.val hπ
          let _ : CommGroup C_H := hC_H_cyc.commGroup
          have hcomm_σπ : σ * (π : H) = (π : H) * σ :=
            congrArg Subtype.val (mul_comm (⟨σ, hσ⟩ : C_H) ⟨(π : H), hP_H_le_C_H π.2⟩)
          have hcomm_τπ : (τ : H) * (π : H) = (π : H) * (τ : H) :=
            congrArg Subtype.val
              (mul_comm (⟨(τ : H), hP_H_le_C_H τ.2⟩ : C_H) ⟨(π : H), hP_H_le_C_H π.2⟩)
          rw [← hπ_Q₀, ← Equiv.Perm.mul_apply, ← Subgroup.coe_mul, hcomm_σπ, Subgroup.coe_mul,
            Equiv.Perm.mul_apply, ← hτ_Q₀, ← Equiv.Perm.mul_apply, ← Subgroup.coe_mul,
            ← hcomm_τπ, Subgroup.coe_mul, Equiv.Perm.mul_apply]
      exact hσ_eq ▸ τ.2
    have hC_comap : C = C_H.comap φ' := by
      ext g; simp only [Subgroup.mem_comap, C_H, Subgroup.mem_map]
      refine ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨c, hc, hce⟩ ↦ ?_⟩
      have hmem_ker : c⁻¹ * g ∈ φ.ker := by
        change φ (c⁻¹ * g) = 1; rw [map_mul, map_inv, inv_mul_eq_one]
        exact congrArg Subtype.val hce
      simpa using C.mul_mem hc (hker_le hmem_ker)
    have hC_H_idx : C_H.index = 6 :=
      hC_idx6 ▸ hC_comap ▸ (Subgroup.index_comap_of_surjective C_H φ.rangeRestrict_surjective).symm
    have hH_card : Nat.card H = 30 := by
      have := C_H.card_mul_index; rw [hC_H_idx, hC_H_eq, hP_H_card] at this; exact this.symm
    have hP_H_ndvd : ¬ 5 ∣ P_H.index := by rw [← hC_H_eq, hC_H_idx]; decide
    have hQ₅_norm : P_H.Normal :=
      normal_sylow_five_of_card_thirty hH_card (hP_H_pg.toSylow hP_H_ndvd)
    have hP_le_all :
        ∀ Q' : Sylow 5 G, (P : Subgroup G) ≤ Subgroup.normalizer (Q' : Set G) := by
      intro Q'; obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q'; intro x hx
      obtain ⟨x', hx', hx'eq⟩ := hQ₅_norm.conj_mem _ ⟨x, hx, rfl⟩ (φ' g)⁻¹
      have hy : g * x' * g⁻¹ ∈ (g • P : Sylow 5 G) := by
        change g * x' * g⁻¹ ∈ ((g • P : Sylow 5 G) : Set G)
        rw [Sylow.coe_smul]; exact Set.mem_smul_set.mpr ⟨x', hx', rfl⟩
      have hφ_eq : φ (g * x' * g⁻¹) = φ x := congrArg Subtype.val (by
        change φ' (g * x' * g⁻¹) = φ' x; rw [map_mul, map_mul, map_inv, hx'eq]; group)
      have hsmul_gx : (g * x' * g⁻¹) • (g • P) = g • P :=
        Sylow.smul_eq_iff_mem_normalizer.mpr
          (by rw [← Sylow.coe_coe]; exact Subgroup.le_normalizer hy)
      have hsmul_x : x • (g • P) = g • P := by
        have hact := DFunLike.congr_fun hφ_eq (g • P)
        change (g * x' * g⁻¹) • (g • P) = x • (g • P) at hact
        exact hact.symm.trans hsmul_gx
      exact Sylow.smul_eq_iff_mem_normalizer.mp hsmul_x
    have hsub : Subsingleton (Sylow 5 G) := ⟨fun Q₁ Q₂ ↦
      (sylow_eq_of_le_normalizer (hP_le_all Q₁)).symm.trans
        (sylow_eq_of_le_normalizer (hP_le_all Q₂))⟩
    have := Finite.card_le_one_iff_subsingleton.mpr hsub; omega

private lemma case_x_normal_sylow {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hZ : NoCyclicSylowInCenter G)
    (hc : minCyclicIndex G = 8) (hpf : (Nat.card G).primeFactors = {2, 3, 5, 7}) :
    ∃ P : Sylow (Nat.card G).maxPrimeFac G, IsCyclic P ∧ (P : Subgroup G).Normal := by
  have hn_gt : 1 < Nat.card G := Finite.one_lt_card
  rw [maxPrimeFac_eq_of_primeFactors_subset (p := 7) hn_gt (by rw [hpf]; simp) fun q hq ↦ by
    rw [hpf] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; omega]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨C, hC_cyc, hC_idx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
  have hC_idx8 : C.index = 8 := hC_idx.trans hc
  obtain ⟨Q, hQ_le, hQ_cyc⟩ :=
    sylow_le_of_isCyclic_of_not_dvd_index (p := 5) hC_cyc (by rw [hC_idx8]; decide)
  obtain ⟨P, hP_le, hP_cyc⟩ :=
    sylow_le_of_isCyclic_of_not_dvd_index (p := 7) hC_cyc (by rw [hC_idx8]; decide)
  have hQ_norm : (Q : Subgroup G).Normal := sylow_normal_of_le_cyclic_of_index_dvd Q hQ_le
    fun d hd hmod ↦ by
      rw [hC_idx8] at hd; have := Nat.le_of_dvd (by omega) hd
      have := Nat.pos_of_dvd_of_pos hd (by omega)
      have : d % 5 = 1 := by simpa [Nat.ModEq] using hmod
      interval_cases d <;> simp_all
  let K : Subgroup G := Subgroup.centralizer ((Q : Subgroup G) : Set G)
  have : K.Normal := ⟨fun g hg x q hq ↦ by
    have hcomm : g * (x⁻¹ * q * x) = (x⁻¹ * q * x) * g := (hg _ (hQ_norm.conj_mem' q hq x)).symm
    calc q * (x * g * x⁻¹) = x * ((x⁻¹ * q * x) * g) * x⁻¹ := by group
      _ = x * (g * (x⁻¹ * q * x)) * x⁻¹ := by rw [← hcomm]
      _ = (x * g * x⁻¹) * q := by group⟩
  have hC_le_K : C ≤ K := fun c hc q hq ↦ by
    let _ : CommGroup C := hC_cyc.commGroup
    exact congrArg Subtype.val (mul_comm (⟨q, hQ_le hq⟩ : C) ⟨c, hc⟩)
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
    have h5dvd : 5 ∣ Nat.card G := Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp)
    rw [noCyclicSylowInCenter_iff] at hZ
    exact hZ 5 (by decide) h5dvd Q hQ_cyc fun q hq ↦
      Subgroup.mem_center_iff.mpr fun g ↦ ((htop ▸ Subgroup.mem_top g : g ∈ K) q hq).symm
  have hK_idx_dvd : K.index ∣ 8 := hC_idx8 ▸ Subgroup.index_dvd_of_le hC_le_K
  have hK_idx_gt1 : 1 < K.index := by
    by_contra hle; have h0 : 0 < K.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
    exact hK_ne_top (Subgroup.index_eq_one.mp (by omega))
  let C_K : Subgroup K := C.subgroupOf K
  have : IsCyclic C_K := isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hC_le_K).symm
    (Subgroup.subgroupOfEquivOfLe hC_le_K).symm.surjective
  have hC_K_idx_dvd4 : C_K.index ∣ 4 := by
    have hmul1 := C_K.card_mul_index; have hmul2 := K.card_mul_index; have hmul3 := C.card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hC_le_K).toEquiv] at hmul1
    have hprod : C_K.index * K.index = 8 := by
      have hpos : 0 < Nat.card C := Nat.card_pos
      have h4 : Nat.card C * (C_K.index * K.index) = Nat.card C * 8 := by
        calc Nat.card C * (C_K.index * K.index) = (Nat.card C * C_K.index) * K.index := by ring
          _ = Nat.card G := by rw [hmul1, hmul2]
          _ = Nat.card C * 8 := by rw [← hC_idx8, hmul3]
      exact Nat.mul_left_cancel hpos h4
    have hK_le8 := Nat.le_of_dvd (by omega) hK_idx_dvd
    interval_cases h : K.index <;> try exact absurd hK_idx_dvd (by decide)
    · have : C_K.index = 4 := by omega
      rw [this]
    · have : C_K.index = 2 := by omega
      rw [this]; decide
    · have : C_K.index = 1 := by omega
      rw [this]; exact one_dvd 4
  have hP_le_K : (P : Subgroup G) ≤ K := le_trans hP_le hC_le_K
  let P_K : Sylow 7 K := P.subtype hP_le_K
  have hP_K_norm : (P_K : Subgroup K).Normal := sylow_normal_of_le_cyclic_of_index_dvd P_K
    (C := C_K) (by rw [Sylow.coe_subtype]; intro x hx; exact hP_le hx)
    fun d hd hmod ↦ by
      have hd4 := dvd_trans hd hC_K_idx_dvd4
      have := Nat.le_of_dvd (by omega) hd4; have := Nat.pos_of_dvd_of_pos hd4 (by omega)
      have : d % 7 = 1 := by simpa [Nat.ModEq] using hmod
      interval_cases d <;> simp_all
  have : Unique (Sylow 7 K) := Sylow.unique_of_normal P_K hP_K_norm
  have : Subsingleton (Sylow 7 K) := inferInstance
  exact ⟨P, hP_cyc, normal_of_le_normal_of_subsingleton_sylow P hP_le_K⟩

/-- **Proposition 1** (`\label{Prop1}`, `Largesum.tex:317-323`): if $G$ is a finite nontrivial
group with no cyclic Sylow subgroup in $Z(G)$ and $\psi'(G) \ge 1/3$, then either the Sylow
$p$-subgroup for the largest prime divisor $p$ of $|G|$ is cyclic and normal, or one of cases
(i)--(v) from Lemma 3 occurs. -/
theorem prop1_normal_sylow_or_cases {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hZ : NoCyclicSylowInCenter G)
    (hpsi : 1 / 3 ≤ Group.normalizedElementOrderSum G) :
    let p := (Nat.card G).maxPrimeFac
    let c := minCyclicIndex G
    (∃ P : Sylow p G, IsCyclic P ∧ (P : Subgroup G).Normal) ∨
      (c = 2 ∧ (Nat.card G).primeFactors = {2}) ∨
      (c = 3 ∧ (Nat.card G).primeFactors = {3}) ∨
      (c = 3 ∧ (Nat.card G).primeFactors = {2, 3}) ∨
      (c = 4 ∧ (Nat.card G).primeFactors = {2}) ∨
      (c = 4 ∧ (Nat.card G).primeFactors = {2, 3}) := by
  intro p c
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt Finite.one_lt_card
  have : Fact p.Prime := ⟨hp⟩
  rcases lemma3_exceptions hpsi with hlt | h1 | h2 | h3 | h4 | h5 | ⟨hc5, hpf25⟩ |
      ⟨hc5, hpf235⟩ | ⟨hc6, hpf235⟩ | ⟨hc7, hpf2357⟩ | ⟨hc8, hpf2357⟩
  · obtain ⟨C, hC_cyc, hC_idx⟩ := exists_isCyclic_index_eq_minCyclicIndex G
    have hC_pos : 0 < C.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
    have hC_lt : C.index < p := hC_idx.symm ▸ hlt
    obtain ⟨P, hP_le, hP_cyc⟩ :=
      sylow_le_of_isCyclic_of_not_dvd_index (p := p) hC_cyc (Nat.not_dvd_of_pos_of_lt hC_pos hC_lt)
    refine Or.inl ⟨P, hP_cyc, sylow_normal_of_le_cyclic_of_index_dvd P hP_le fun d hd hmod ↦ ?_⟩
    have hd_lt : d < p := lt_of_le_of_lt (Nat.le_of_dvd hC_pos hd) hC_lt
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt hp.one_lt] at hmod
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
  · exact Or.inl (case_vi_normal_sylow_or_absurd hpsi hc5 hpf25)
  · exact absurd (sylow_center_absurd_of_prime_index hZ Nat.prime_three
      (Nat.dvd_of_mem_primeFactors (by rw [hpf235]; simp)) (by decide) (by decide) (by decide)
      (fun d hd hmod ↦ by
        have := Nat.le_of_dvd (by omega) hd; have := Nat.pos_of_dvd_of_pos hd (by omega)
        have : d % 3 = 1 := by simpa [Nat.ModEq] using hmod
        interval_cases d <;> simp_all) hc5) False.elim
  · exact Or.inl (case_viii_normal_sylow_or_absurd hc6 hpf235)
  · exact absurd (sylow_center_absurd_of_prime_index hZ (by decide : Nat.Prime 5)
      (Nat.dvd_of_mem_primeFactors (by rw [hpf2357]; simp)) (by decide) (by decide) (by decide)
      (fun d hd hmod ↦ by
        have := Nat.le_of_dvd (by omega) hd; have := Nat.pos_of_dvd_of_pos hd (by omega)
        have : d % 5 = 1 := by simpa [Nat.ModEq] using hmod
        interval_cases d <;> simp_all) hc7) False.elim
  · exact Or.inl (case_x_normal_sylow hZ hc8 hpf2357)

end PropositionOne

end Papers.arxiv_2610_27846
