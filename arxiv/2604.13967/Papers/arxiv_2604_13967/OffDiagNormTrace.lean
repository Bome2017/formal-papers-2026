module

public import Papers.arxiv_2604_13967.QuadricCharSum
public import Papers.arxiv_2604_13967.UniformityBound

/-!
# Off-Diagonal $\xi$-Parameterization, Norm-Trace Reduction, and Odd-$m$ Single Sum

This module formalizes the characterization, cardinality, and translation symmetry of
$\Xi = \mathrm{offDiagXiFinset}\;F\;q$, the relative norm-trace fiber cardinality
$|\{\xi \in F : T(\xi) = T \land N_1(\xi) = N_1\}| = 1 - \psi_q(N_1 / T^2)$ reducing character
sums over $\Xi$ to $\mathbb{F}_q$, and the odd-$m$ single-invariant evaluation
$\sum_{\xi \in \Xi} \psi_q(v_1(\xi)) = q - 2$ for Lemma 4 of Haode Yan and
Kangquan Li, *A class of locally differentially $4$-uniform power functions with Niho exponents*
(`arXiv:2604.13967v1`).

## Main declarations

- `Papers.arxiv_2604_13967.mem_offDiagXiFinset_iff_pow_ne_one`: simplified characterization
  $\xi \in \Xi \iff \xi^{q+1} \ne 1 \land (\xi + 1)^{q+1} \ne 1$.
- `Papers.arxiv_2604_13967.card_offDiagXiFinset_of_even`,
  `Papers.arxiv_2604_13967.card_offDiagXiFinset_of_odd`: exact cardinality of $\Xi$
  ($q^2 - 2q - 2$ for even $m$ and $q^2 - 2q$ for odd $m$).
- `Papers.arxiv_2604_13967.sum_offDiagXiFinset_v2Xi_eq_v1Xi`: translation symmetry
  $\xi \mapsto \xi + 1$ identifying
  $\sum_{\xi \in \Xi} \psi_q(v_2(\xi)) = \sum_{\xi \in \Xi} \psi_q(v_1(\xi))$.
- `Papers.arxiv_2604_13967.card_filter_xiTrace_and_xiNorm1_eq`,
  `Papers.arxiv_2604_13967.sum_offDiagXiFinset_xiTraceNorm`: relative norm-trace fiber
  cardinality and reduction of $\Xi$-sums to $\mathbb{F}_q$.
- `Papers.arxiv_2604_13967.sum_v1Pair_of_odd`: odd-$m$ single-invariant character sum over
  $\mathbb{F}_q$.

## Source correspondence

- `locally4.tex`, Section 2.3 (lines 456–482): off-diagonal
  $\xi$-parameterization and evaluation of $n_4$ in Lemma 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13967

open Finset

/-! ### Section 1: Simplified characterization, cardinality, and involution symmetry of $\Xi$ -/

section OffDiagXiCardAndSymmetry

variable {F : Type*} [Field F] [Fintype F] {q m : ℕ}

/-- Over a finite field $F$ of cardinality $q^2$ with $q = 2^m$ ($m \ge 1$), the conditions
$\xi \ne 0$, $\xi \ne 1$, and $\xi + \xi^{2q} \ne 0$ in `offDiagXiFinset F q` are implied by
$\xi^{q+1} \ne 1 \land (\xi + 1)^{q+1} \ne 1$. -/
theorem mem_offDiagXiFinset_iff_pow_ne_one [DecidableEq F]
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) {ξ : F} :
    ξ ∈ offDiagXiFinset F q ↔ ξ ^ (q + 1) ≠ 1 ∧ (ξ + 1) ^ (q + 1) ≠ 1 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard; rw [mem_offDiagXiFinset_iff]
  refine ⟨fun h ↦ ⟨h.2.2.2.1, h.2.2.2.2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hξ0 : ξ ≠ 0 := by rintro rfl; rw [zero_add, one_pow] at h2; exact h2 rfl
  have hξ1 : ξ ≠ 1 := by rintro rfl; rw [one_pow] at h1; exact h1 rfl
  refine ⟨hξ0, hξ1, fun hsum ↦ h1 ?_, h1, h2⟩
  have h2q : ξ ^ (2 * q) = ξ := (CharTwo.add_eq_zero.mp hsum).symm
  have hq_sq : ξ ^ q = ξ ^ 2 := by
    calc ξ ^ q = (ξ ^ (2 * q)) ^ q := by rw [h2q]
      _ = (ξ ^ (q ^ 2)) ^ 2 := by ring
      _ = ξ ^ 2 := by rw [pow_card_eq_self hcard ξ]
  have h3 : ξ ^ 3 = 1 := mul_right_cancel₀ hξ0 (by
    calc ξ ^ 3 * ξ = ξ ^ 4 := by ring
      _ = 1 * ξ := by rw [pow_four_eq_self_of_pow_q_eq_sq hcard hq_sq, one_mul])
  calc ξ ^ (q + 1) = ξ ^ q * ξ := pow_succ ξ q
    _ = ξ ^ 3 := by rw [hq_sq]; ring
    _ = 1 := h3

/-- Expansion of $N_2(\xi) = (\xi + 1)^{q+1}$ in terms of $N_1(\xi) = \xi^{q+1}$ and
$T(\xi) = \xi^q + \xi$. -/
lemma xiNorm2_eq_xiNorm1_add_xiTrace_add_one
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    xiNorm2 q ξ = xiNorm1 q ξ + xiTrace q ξ + 1 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [xiNorm2_def, xiNorm1_def, xiTrace_def, pow_succ, add_pow_q hq hm hcard, one_pow, pow_succ]
  ring

/-- In characteristic $2$, every $\xi \in F$ satisfies $\xi^2 + T(\xi)\xi + N_1(\xi) = 0$. -/
lemma sq_add_xiTrace_mul_add_xiNorm1
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    ξ ^ 2 + xiTrace q ξ * ξ + xiNorm1 q ξ = 0 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard; rw [xiTrace_def, xiNorm1_def, pow_succ ξ q]
  calc ξ ^ 2 + (ξ ^ q + ξ) * ξ + ξ ^ q * ξ = (ξ ^ 2 + ξ ^ 2) + (ξ ^ q * ξ + ξ ^ q * ξ) := by ring
    _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

private lemma card_filter_add_one_pow_q_add_one_eq_one [DecidableEq F]
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) :
    (Finset.univ.filter fun ξ : F ↦ (ξ + 1) ^ (q + 1) = 1).card = q + 1 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  refine Eq.trans ?_ (card_unitCircleFinset hcard); rw [unitCircleFinset_def]
  refine Finset.card_bij (fun ξ _ ↦ ξ + 1)
    (fun ξ hξ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hξ).2⟩)
    (fun _ _ _ _ h ↦ add_right_cancel h) fun y hy ↦ ?_
  have hadd : y + 1 + 1 = y := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  exact ⟨y + 1,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadd.symm ▸ (Finset.mem_filter.mp hy).2⟩, hadd⟩

private lemma mem_unitCircle_and_shift_iff
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) {ξ : F} :
    (ξ ^ (q + 1) = 1 ∧ (ξ + 1) ^ (q + 1) = 1) ↔ (ξ ^ q = ξ ^ 2 ∧ ξ ≠ 0 ∧ ξ ≠ 1) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hN2 := xiNorm2_eq_xiNorm1_add_xiTrace_add_one hq hm hcard ξ
  rw [xiNorm2_def, xiNorm1_def, xiTrace_def] at hN2; constructor
  · rintro ⟨h1, h2⟩
    have hξ0 : ξ ≠ 0 := by
      rintro rfl; rw [zero_pow (Nat.succ_ne_zero q)] at h1; exact zero_ne_one h1
    have hξ1 : ξ ≠ 1 := by
      rintro rfl; rw [CharTwo.add_self_eq_zero, zero_pow (Nat.succ_ne_zero q)] at h2
      exact zero_ne_one h2
    have htr : ξ ^ q + ξ = 1 := by
      have hsum : (1 : F) = 1 + (ξ ^ q + ξ) + 1 := h2.symm.trans (hN2.trans (by rw [h1]))
      apply CharTwo.add_eq_zero.mp
      calc (ξ ^ q + ξ) + 1 = (1 + (ξ ^ q + ξ) + 1) + 1 := by
              rw [add_right_comm (1 : F) (ξ ^ q + ξ) 1, CharTwo.add_self_eq_zero, zero_add]
        _ = 0 := by rw [← hsum, CharTwo.add_self_eq_zero]
    have hq_eq : ξ ^ q = ξ + 1 := CharTwo.add_eq_zero.mp (by
      calc ξ ^ q + (ξ + 1) = (ξ ^ q + ξ) + 1 := by ring
        _ = 0 := by rw [htr, CharTwo.add_self_eq_zero])
    have hsq_eq : ξ ^ 2 = ξ + 1 := CharTwo.add_eq_zero.mp (by
      have hmul : (ξ + 1) * ξ = 1 := by rw [← hq_eq, ← pow_succ, h1]
      calc ξ ^ 2 + (ξ + 1) = (ξ + 1) * ξ + 1 := by ring
        _ = 0 := by rw [hmul, CharTwo.add_self_eq_zero])
    exact ⟨hq_eq.trans hsq_eq.symm, hξ0, hξ1⟩
  · rintro ⟨hq_sq, hξ0, hξ1⟩
    have h3 : ξ ^ 3 = 1 := mul_right_cancel₀ hξ0 (by
      calc ξ ^ 3 * ξ = ξ ^ 4 := by ring
        _ = 1 * ξ := by rw [pow_four_eq_self_of_pow_q_eq_sq hcard hq_sq, one_mul])
    have h1 : ξ ^ (q + 1) = 1 := by
      calc ξ ^ (q + 1) = ξ ^ q * ξ := pow_succ ξ q
        _ = ξ ^ 3 := by rw [hq_sq]; ring
        _ = 1 := h3
    have hfac : (ξ + 1) * (ξ ^ 2 + ξ + 1) = 0 := by
      calc (ξ + 1) * (ξ ^ 2 + ξ + 1) = (ξ ^ 3 + 1) + (ξ ^ 2 + ξ ^ 2) + (ξ + ξ) := by ring
        _ = 0 := by
          rw [h3, CharTwo.add_self_eq_zero (1 : F), CharTwo.add_self_eq_zero (ξ ^ 2),
            CharTwo.add_self_eq_zero ξ, add_zero, add_zero]
    have hquad : ξ ^ 2 + ξ + 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (fun h ↦ hξ1 (CharTwo.add_eq_zero.mp h))
    refine ⟨h1, ?_⟩; rw [hN2, h1, hq_sq]
    calc 1 + (ξ ^ 2 + ξ) + 1 = (ξ ^ 2 + ξ + 1) + 1 := by ring
      _ = 1 := by rw [hquad, zero_add]

/-- For even $m \ge 1$, the off-diagonal parameter set $\Xi = \mathrm{offDiagXiFinset}\;F\;q$ has
cardinality $q^2 - 2q - 2$. -/
theorem card_offDiagXiFinset_of_even [DecidableEq F]
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m) (hcard : Fintype.card F = q ^ 2) :
    ((offDiagXiFinset F q).card : ℂ) = (q : ℂ) ^ 2 - 2 * (q : ℂ) - 2 := by
  let A := unitCircleFinset F q; let B := Finset.univ.filter fun ξ : F ↦ (ξ + 1) ^ (q + 1) = 1
  have hcompl : offDiagXiFinset F q = Finset.univ \ (A ∪ B) := by
    ext ξ; rw [mem_offDiagXiFinset_iff_pow_ne_one hq hm hcard, Finset.mem_sdiff, Finset.mem_union,
      mem_unitCircleFinset_iff, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, not_or]
  have hinter : A ∩ B = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro ξ hξ
    rw [Finset.mem_inter, mem_unitCircleFinset_iff, Finset.mem_filter,
      and_iff_right (Finset.mem_univ _), mem_unitCircle_and_shift_iff hq hm hcard,
      pow_q_eq_sq_iff_of_even hq hm heven hcard] at hξ
    rcases hξ with ⟨rfl | rfl, h0, h1⟩
    · exact h0 rfl
    · exact h1 rfl
  have hcard_union : (A ∪ B).card = 2 * q + 2 := by
    have h := Finset.card_union_add_card_inter A B
    rw [hinter, Finset.card_empty, add_zero, card_unitCircleFinset hcard,
      card_filter_add_one_pow_q_add_one_eq_one hq hm hcard] at h; omega
  have hm2 : 2 ≤ m := by rcases heven with ⟨k, rfl⟩; omega
  have hq4 : 4 ≤ q := hq ▸ (Nat.pow_le_pow_right (by decide) hm2 : 2 ^ 2 ≤ 2 ^ m)
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
    hcard_union, Nat.cast_sub (by nlinarith)]; push_cast; ring

/-- For odd $m \ge 1$, the off-diagonal parameter set $\Xi = \mathrm{offDiagXiFinset}\;F\;q$ has
cardinality $q^2 - 2q$. -/
theorem card_offDiagXiFinset_of_odd [DecidableEq F]
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m) (hcard : Fintype.card F = q ^ 2) :
    ((offDiagXiFinset F q).card : ℂ) = (q : ℂ) ^ 2 - 2 * (q : ℂ) := by
  let A := unitCircleFinset F q; let B := Finset.univ.filter fun ξ : F ↦ (ξ + 1) ^ (q + 1) = 1
  have hcompl : offDiagXiFinset F q = Finset.univ \ (A ∪ B) := by
    ext ξ; rw [mem_offDiagXiFinset_iff_pow_ne_one hq hm hcard, Finset.mem_sdiff, Finset.mem_union,
      mem_unitCircleFinset_iff, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, not_or]
  let S := Finset.univ.filter fun ξ : F ↦ ξ ^ q = ξ ^ 2
  have hinter : A ∩ B = (S.erase 0).erase 1 := by
    ext ξ; rw [Finset.mem_inter, mem_unitCircleFinset_iff, Finset.mem_filter,
      and_iff_right (Finset.mem_univ _), mem_unitCircle_and_shift_iff hq hm hcard,
      Finset.mem_erase, Finset.mem_erase, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    tauto
  have hq2 : 2 ≤ q := two_le_of_card_eq_sq hcard
  have h0S : (0 : F) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [zero_pow (by omega), zero_pow (by decide)]⟩
  have h1S : (1 : F) ∈ S.erase 0 :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hcard_inter : (A ∩ B).card = 2 := by
    rw [hinter, Finset.card_erase_of_mem h1S, Finset.card_erase_of_mem h0S,
      card_filter_pow_q_eq_sq_of_odd hq hm hodd hcard]
  have hcard_union : (A ∪ B).card = 2 * q := by
    have h := Finset.card_union_add_card_inter A B
    rw [hcard_inter, card_unitCircleFinset hcard,
      card_filter_add_one_pow_q_add_one_eq_one hq hm hcard] at h; omega
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
    hcard_union, Nat.cast_sub (by nlinarith)]; push_cast; ring

/-- Translation properties of $T(\xi)$, $N_1(\xi)$, $N_2(\xi)$, $v_1(\xi)$, and $v_2(\xi)$ under
$\xi \mapsto \xi + 1$. -/
lemma xiTrace_add_one (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    xiTrace q (ξ + 1) = xiTrace q ξ := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [xiTrace_def, xiTrace_def, add_pow_q hq hm hcard, one_pow]
  calc (ξ ^ q + 1) + (ξ + 1) = (ξ ^ q + ξ) + (1 + 1) := by ring
    _ = ξ ^ q + ξ := by rw [CharTwo.add_self_eq_zero, add_zero]

omit [Fintype F] in
lemma xiNorm1_add_one (ξ : F) : xiNorm1 q (ξ + 1) = xiNorm2 q ξ := by rw [xiNorm1_def, xiNorm2_def]

lemma xiNorm2_add_one (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    xiNorm2 q (ξ + 1) = xiNorm1 q ξ := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [xiNorm2_def, xiNorm1_def, add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma v1XiVal_add_one (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    v1XiVal q (ξ + 1) = v2XiVal q ξ := by
  rw [v1XiVal_def, v2XiVal_def, xiNorm1_add_one, xiNorm2_add_one hq hm hcard,
    xiTrace_add_one hq hm hcard, mul_comm (xiNorm2 q ξ) (xiNorm1 q ξ)]

lemma v1Xi_add_one (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    v1Xi hq hm hcard (ξ + 1) = v2Xi hq hm hcard ξ := by
  apply Subtype.ext
  rw [v1Xi_coe, v2Xi_coe]
  exact v1XiVal_add_one hq hm hcard ξ

/-- By the involution $\xi \mapsto \xi + 1$ on $\Xi = \mathrm{offDiagXiFinset}\;F\;q$,
$\sum_{\xi \in \Xi} \psi_q(v_2(\xi)) = \sum_{\xi \in \Xi} \psi_q(v_1(\xi))$. -/
theorem sum_offDiagXiFinset_v2Xi_eq_v1Xi [DecidableEq F]
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) :
    (∑ ξ ∈ offDiagXiFinset F q, stdAddChar₂ (fqSubfield F q m hq hm hcard) (v2Xi hq hm hcard ξ)) =
    (∑ ξ ∈ offDiagXiFinset F q,
      stdAddChar₂ (fqSubfield F q m hq hm hcard) (v1Xi hq hm hcard ξ)) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  refine Finset.sum_bij (fun ξ _ ↦ ξ + 1) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    (fun ξ _ ↦ by rw [v1Xi_add_one hq hm hcard ξ])
  · intro ξ hξ; rw [mem_offDiagXiFinset_iff_pow_ne_one hq hm hcard] at hξ ⊢
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]; exact ⟨hξ.2, hξ.1⟩
  · intro y hy; have hadd : y + 1 + 1 = y := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    refine ⟨y + 1, ?_, hadd⟩
    rw [mem_offDiagXiFinset_iff_pow_ne_one hq hm hcard] at hy ⊢; rw [hadd]; exact ⟨hy.2, hy.1⟩

end OffDiagXiCardAndSymmetry

/-! ### Section 2: Norm-trace fiber cardinality and reduction from $F$ to $\mathbb{F}_q$ -/

section NormTraceFiber

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q m : ℕ}

/-- The relative trace-norm map
$\xi \mapsto (T(\xi), N_1(\xi)) \in \mathbb{F}_q \times \mathbb{F}_q$. -/
def xiTraceNorm (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    fqSubfield F q m hq hm hcard × fqSubfield F q m hq hm hcard :=
  (⟨xiTrace q ξ, xiTrace_mem_fqSubfield hq hm hcard ξ⟩,
   ⟨xiNorm1 q ξ, xiNorm1_mem_fqSubfield hq hm hcard ξ⟩)

private lemma filter_xiTrace_and_xiNorm1_eq_pair
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    {T N₁ : fqSubfield F q m hq hm hcard} {ξ₀ : F}
    (hT₀ : xiTrace q ξ₀ = (T : F)) (hN₀ : xiNorm1 q ξ₀ = (N₁ : F)) :
    (Finset.univ.filter fun ξ : F ↦ xiTrace q ξ = (T : F) ∧ xiNorm1 q ξ = (N₁ : F)) =
      {ξ₀, ξ₀ + (T : F)} := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  ext ξ; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hT, hN⟩
    have hq1 := sq_add_xiTrace_mul_add_xiNorm1 hq hm hcard ξ
    have hq0 := sq_add_xiTrace_mul_add_xiNorm1 hq hm hcard ξ₀
    rw [hT, hN] at hq1; rw [hT₀, hN₀] at hq0
    have hfac : (ξ + ξ₀) * (ξ + ξ₀ + (T : F)) = 0 := by
      calc (ξ + ξ₀) * (ξ + ξ₀ + (T : F)) = (ξ + ξ₀) ^ 2 + (T : F) * (ξ + ξ₀) := by ring
        _ = (ξ ^ 2 + (T : F) * ξ) + (ξ₀ ^ 2 + (T : F) * ξ₀) := by rw [add_sq_charTwo]; ring
        _ = 0 := by
          rw [CharTwo.add_eq_zero.mp hq1, CharTwo.add_eq_zero.mp hq0, CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (CharTwo.add_eq_zero.mp h1)
    · exact Or.inr (CharTwo.add_eq_zero.mp (by simpa [add_assoc] using h2))
  · rintro (rfl | rfl)
    · exact ⟨hT₀, hN₀⟩
    · have hTq : (T : F) ^ q = (T : F) := (mem_fqSubfield_iff hq hm hcard).mp T.2
      refine ⟨?_, ?_⟩
      · rw [xiTrace_def, add_pow_q hq hm hcard, hTq]
        calc (ξ₀ ^ q + (T : F)) + (ξ₀ + (T : F)) = (ξ₀ ^ q + ξ₀) + ((T : F) + (T : F)) := by ring
          _ = (T : F) := by rw [← xiTrace_def, hT₀, CharTwo.add_self_eq_zero, add_zero]
      · rw [xiNorm1_def, pow_succ, add_pow_q hq hm hcard, hTq]
        calc (ξ₀ ^ q + (T : F)) * (ξ₀ + (T : F))
            = ξ₀ ^ (q + 1) + (T : F) * (ξ₀ ^ q + ξ₀) + (T : F) ^ 2 := by rw [pow_succ]; ring
          _ = (N₁ : F) + ((T : F) ^ 2 + (T : F) ^ 2) := by
            rw [← xiNorm1_def, hN₀, ← xiTrace_def, hT₀]; ring
          _ = (N₁ : F) := by rw [CharTwo.add_self_eq_zero, add_zero]

private lemma filter_xiTrace_and_xiNorm1_eq_empty_of_stdAddChar₂_eq_one
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    {T N₁ : fqSubfield F q m hq hm hcard} (hT : T ≠ 0)
    (hψ : stdAddChar₂ (fqSubfield F q m hq hm hcard) (N₁ / T ^ 2) = 1) :
    (Finset.univ.filter fun ξ : F ↦ xiTrace q ξ = (T : F) ∧ xiNorm1 q ξ = (N₁ : F)) = ∅ := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rcases (stdAddChar₂_eq_one_iff_exists_sq_add_self (N₁ / T ^ 2)).mp hψ with ⟨y₀, hy₀⟩
  rw [Finset.filter_eq_empty_iff]; rintro ξ _ ⟨hTξ, hNξ⟩
  have hT_ne : (T : F) ≠ 0 := fun h ↦ hT (Subtype.ext h)
  let x₀ : fqSubfield F q m hq hm hcard := T * y₀
  have hy₀_F : (x₀ : F) ^ 2 + (T : F) * (x₀ : F) = (N₁ : F) := by
    have h1 : T ^ 2 * (y₀ ^ 2 + y₀) = N₁ := by rw [hy₀, mul_div_cancel₀ N₁ (pow_ne_zero 2 hT)]
    have h1F := congrArg (Subtype.val : fqSubfield F q m hq hm hcard → F) h1
    change (T : F) ^ 2 * ((y₀ : F) ^ 2 + (y₀ : F)) = (N₁ : F) at h1F
    calc (x₀ : F) ^ 2 + (T : F) * (x₀ : F) = (T : F) ^ 2 * ((y₀ : F) ^ 2 + (y₀ : F)) := by
          change ((T : F) * (y₀ : F)) ^ 2 + (T : F) * ((T : F) * (y₀ : F)) = _; ring
      _ = (N₁ : F) := h1F
  have hqξ := sq_add_xiTrace_mul_add_xiNorm1 hq hm hcard ξ; rw [hTξ, hNξ] at hqξ
  have hfac : (ξ + (x₀ : F)) * (ξ + (x₀ : F) + (T : F)) = 0 := by
    calc (ξ + (x₀ : F)) * (ξ + (x₀ : F) + (T : F))
        = (ξ + (x₀ : F)) ^ 2 + (T : F) * (ξ + (x₀ : F)) := by ring
      _ = (ξ ^ 2 + (T : F) * ξ) + ((x₀ : F) ^ 2 + (T : F) * (x₀ : F)) := by
        rw [add_sq_charTwo]; ring
      _ = 0 := by rw [CharTwo.add_eq_zero.mp hqξ, hy₀_F, CharTwo.add_self_eq_zero]
  have hmem : ξ ∈ fqSubfield F q m hq hm hcard := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [CharTwo.add_eq_zero.mp h1]; exact x₀.2
    · rw [CharTwo.add_eq_zero.mp (by simpa [add_assoc] using h2 : ξ + ((x₀ : F) + (T : F)) = 0)]
      exact (fqSubfield F q m hq hm hcard).add_mem x₀.2 T.2
  have htr0 : xiTrace q ξ = 0 := by
    rw [xiTrace_def, (mem_fqSubfield_iff hq hm hcard).mp hmem, CharTwo.add_self_eq_zero]
  exact hT_ne (hTξ.symm.trans htr0)

omit [DecidableEq F] in
private lemma stdAddChar₂_xiTraceNorm_eq_neg_one
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) {ξ : F}
    (hT0 : (xiTraceNorm hq hm hcard ξ).1 ≠ 0) :
    stdAddChar₂ (fqSubfield F q m hq hm hcard)
      ((xiTraceNorm hq hm hcard ξ).2 / (xiTraceNorm hq hm hcard ξ).1 ^ 2) = -1 := by
  classical
  rcases stdAddChar₂_apply_eq_one_or_neg_one
    ((xiTraceNorm hq hm hcard ξ).2 / (xiTraceNorm hq hm hcard ξ).1 ^ 2) with h1 | h2
  · exfalso
    have hemp := filter_xiTrace_and_xiNorm1_eq_empty_of_stdAddChar₂_eq_one hq hm hcard hT0 h1
    have hmem_fib : ξ ∈ Finset.univ.filter (fun ξ' : F ↦
        xiTrace q ξ' = ((xiTraceNorm hq hm hcard ξ).1 : F) ∧
          xiNorm1 q ξ' = ((xiTraceNorm hq hm hcard ξ).2 : F)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
    rw [hemp] at hmem_fib; exact Finset.notMem_empty ξ hmem_fib
  · exact h2

/-- **Relative Norm-Trace Fiber-Cardinality Formula**: for every $T, N_1 \in \mathbb{F}_q$ with
$T \ne 0$, $|\{\xi \in F : T(\xi) = T \land N_1(\xi) = N_1\}| = 1 - \psi_q(N_1 / T^2)$ in
$\mathbb{C}$. -/
theorem card_filter_xiTrace_and_xiNorm1_eq
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    {T N₁ : fqSubfield F q m hq hm hcard} (hT : T ≠ 0) :
    ((Finset.univ.filter fun ξ : F ↦ xiTrace q ξ = (T : F) ∧ xiNorm1 q ξ = (N₁ : F)).card : ℂ) =
      1 - stdAddChar₂ (fqSubfield F q m hq hm hcard) (N₁ / T ^ 2) := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard; let E_q := fqSubfield F q m hq hm hcard
  let fib (p : E_q × E_q) : Finset F :=
    Finset.univ.filter fun ξ : F ↦ xiTrace q ξ = (p.1 : F) ∧ xiNorm1 q ξ = (p.2 : F)
  by_cases hψ1 : stdAddChar₂ E_q (N₁ / T ^ 2) = 1
  · rw [filter_xiTrace_and_xiNorm1_eq_empty_of_stdAddChar₂_eq_one hq hm hcard hT hψ1,
      Finset.card_empty, Nat.cast_zero, hψ1, sub_self]
  · have hψ_neg : stdAddChar₂ E_q (N₁ / T ^ 2) = -1 :=
      (stdAddChar₂_apply_eq_one_or_neg_one (N₁ / T ^ 2)).resolve_left hψ1
    let P : Finset (E_q × E_q) := (Finset.univ.erase 0) ×ˢ Finset.univ
    let P_neg : Finset (E_q × E_q) :=
      P.filter fun p : E_q × E_q ↦ stdAddChar₂ E_q (p.2 / p.1 ^ 2) = -1
    have hfib_le : ∀ p ∈ P_neg, (fib p).card ≤ 2 := by
      intro p hp
      have hp1 : p.1 ≠ 0 :=
        (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
      by_cases hne : (fib p).Nonempty
      · rcases hne with ⟨ξ₀, hξ₀⟩; rcases (Finset.mem_filter.mp hξ₀).2 with ⟨hT₀, hN₀⟩
        dsimp [fib]; rw [filter_xiTrace_and_xiNorm1_eq_pair hq hm hcard hT₀ hN₀, Finset.card_pair]
        exact fun heq ↦ hp1 (Subtype.ext (add_left_cancel (heq.symm.trans (add_zero ξ₀).symm)))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; decide
    have hsum_P_neg_two : ∑ p ∈ P_neg, 2 = (q - 1) * q := by
      have hC : ((∑ p ∈ P_neg, 2 : ℕ) : ℂ) = (((q - 1) * q : ℕ) : ℂ) := by
        have h1 : ((∑ p ∈ P_neg, 2 : ℕ) : ℂ) = ∑ p ∈ P, (1 - stdAddChar₂ E_q (p.2 / p.1 ^ 2)) := by
          rw [← Finset.sum_filter_add_sum_filter_not P
            (fun p : E_q × E_q ↦ stdAddChar₂ E_q (p.2 / p.1 ^ 2) = -1)]
          have hpos : ∑ p ∈ P.filter (fun p : E_q × E_q ↦ ¬stdAddChar₂ E_q (p.2 / p.1 ^ 2) = -1),
              (1 - stdAddChar₂ E_q (p.2 / p.1 ^ 2)) = 0 :=
            Finset.sum_eq_zero fun p hp ↦ by
              rw [(stdAddChar₂_apply_eq_one_or_neg_one _).resolve_right
                (Finset.mem_filter.mp hp).2, sub_self]
          rw [hpos, add_zero, Nat.cast_sum]
          exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]; norm_num
        have h2 : ∑ p ∈ P, (1 - stdAddChar₂ E_q (p.2 / p.1 ^ 2)) = (((q - 1) * q : ℕ) : ℂ) := by
          dsimp [P]; rw [Finset.sum_product]
          have hinner : ∀ t ∈ Finset.univ.erase (0 : E_q),
              ∑ n : E_q, (1 - stdAddChar₂ E_q (n / t ^ 2)) = (q : ℂ) := by
            intro t ht; have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              card_fqSubfield hq hm hcard, nsmul_eq_mul, mul_one]
            have hzero : ∑ n : E_q, stdAddChar₂ E_q (n / t ^ 2) = 0 := by
              rw [← sum_stdAddChar₂ (E_q := E_q)]
              refine Fintype.sum_bijective (fun n : E_q ↦ n / t ^ 2)
                ⟨fun n₁ n₂ h ↦ (div_left_inj₀ (pow_ne_zero 2 ht0)).mp h,
                 fun y ↦ ⟨y * t ^ 2, mul_div_cancel_right₀ y (pow_ne_zero 2 ht0)⟩⟩
                _ _ (fun _ ↦ rfl)
            rw [hzero, sub_zero]
          rw [Finset.sum_congr rfl hinner, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            card_fqSubfield hq hm hcard, nsmul_eq_mul, Nat.cast_mul]
        exact h1.trans h2
      exact_mod_cast hC
    have hsum_fib : ∑ p ∈ P_neg, (fib p).card = (q - 1) * q := by
      let S : Finset F := Finset.univ \ fqFinset F q
      have hS_card : S.card = (q - 1) * q := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
          card_fqFinset hcard, sq, ← Nat.sub_one_mul]
      rw [← hS_card]
      have hmaps : ∀ ξ ∈ S, xiTraceNorm hq hm hcard ξ ∈ P_neg := by
        intro ξ hξ; have hnot : ξ ^ q ≠ ξ := (Finset.mem_sdiff.mp hξ).2 ∘ mem_fqFinset_iff.mpr
        have hT0 : (xiTraceNorm hq hm hcard ξ).1 ≠ 0 := fun h0 ↦
          hnot (CharTwo.add_eq_zero.mp (by rw [← xiTrace_def]; exact congrArg Subtype.val h0))
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_erase.mpr ⟨hT0, Finset.mem_univ _⟩, Finset.mem_univ _⟩,
          stdAddChar₂_xiTraceNorm_eq_neg_one hq hm hcard hT0⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp1 : p.1 ≠ 0 :=
        (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
      congr 1; ext ξ; dsimp [fib, S]
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_sdiff, mem_fqFinset_iff]
      simp only [Finset.mem_univ, true_and]
      have hpeq : xiTraceNorm hq hm hcard ξ = p ↔
          xiTrace q ξ = (p.1 : F) ∧ xiNorm1 q ξ = (p.2 : F) := by
        rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]; rfl
      rw [hpeq]; refine ⟨fun ⟨hTξ, hNξ⟩ ↦ ⟨?_, hTξ, hNξ⟩, fun ⟨_, h⟩ ↦ h⟩
      intro hξq; apply hp1; ext
      have h0 : xiTrace q ξ = 0 := by rw [xiTrace_def, hξq, CharTwo.add_self_eq_zero]
      exact hTξ.symm.trans h0
    have hmem_neg : (T, N₁) ∈ P_neg := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hT, Finset.mem_univ _⟩, Finset.mem_univ _⟩,
          hψ_neg⟩
    have hall : ∀ p ∈ P_neg, (fib p).card = 2 :=
      (Finset.sum_eq_sum_iff_of_le hfib_le).mp (hsum_fib.trans hsum_P_neg_two.symm)
    have hcard2 : (fib (T, N₁)).card = 2 := hall (T, N₁) hmem_neg
    dsimp [fib] at hcard2; rw [hcard2, hψ_neg]; norm_num

/-- The first rational invariant $v_1(T, N_1) = (N_1(N_1 + T + 1) + T^3) / (N_1(N_1 + 1)^2)$ as a
function on $E_q \times E_q$. -/
def v1Pair {E_q : Type*} [Field E_q] (p : E_q × E_q) : E_q :=
  (p.2 * (p.2 + p.1 + 1) + p.1 ^ 3) / (p.2 * (p.2 + 1) ^ 2)

lemma v1Pair_def {E_q : Type*} [Field E_q] (p : E_q × E_q) :
    v1Pair p = (p.2 * (p.2 + p.1 + 1) + p.1 ^ 3) / (p.2 * (p.2 + 1) ^ 2) := by rfl

/-- The second rational invariant
$v_2(T, N_1) = (N_1(N_1 + T + 1) + T^3) / ((N_1 + T + 1)(N_1 + T)^2)$ as a function on
$E_q \times E_q$. -/
def v2Pair {E_q : Type*} [Field E_q] (p : E_q × E_q) : E_q :=
  (p.2 * (p.2 + p.1 + 1) + p.1 ^ 3) / ((p.2 + p.1 + 1) * (p.2 + p.1) ^ 2)

lemma v2Pair_def {E_q : Type*} [Field E_q] (p : E_q × E_q) :
    v2Pair p = (p.2 * (p.2 + p.1 + 1) + p.1 ^ 3) / ((p.2 + p.1 + 1) * (p.2 + p.1) ^ 2) := by rfl

/-- The finset of valid nonzero-trace pairs $(T, N_1) \in E_q \times E_q$ arising from
$\xi \in \mathrm{offDiagXiFinset}\;F\;q \setminus \mathbb{F}_q$. -/
noncomputable def offDiagPairs (E_q : Type*) [Field E_q] [Fintype E_q] [DecidableEq E_q]
    [CharP E_q 2] : Finset (E_q × E_q) :=
  Finset.univ.filter fun p : E_q × E_q ↦
    p.1 ≠ 0 ∧ p.2 ≠ 1 ∧ p.2 ≠ p.1 ∧ stdAddChar₂ E_q (p.2 / p.1 ^ 2) = -1

@[simp]
lemma mem_offDiagPairs_iff {E_q : Type*} [Field E_q] [Fintype E_q] [DecidableEq E_q]
    [CharP E_q 2] {p : E_q × E_q} :
    p ∈ offDiagPairs E_q ↔
      p.1 ≠ 0 ∧ p.2 ≠ 1 ∧ p.2 ≠ p.1 ∧ stdAddChar₂ E_q (p.2 / p.1 ^ 2) = -1 := by
  simp [offDiagPairs]

omit [DecidableEq F] in
lemma v1Pair_xiTraceNorm_eq (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    v1Pair (xiTraceNorm hq hm hcard ξ) = v1Xi hq hm hcard ξ := by
  apply Subtype.ext
  rw [v1Xi_coe]
  change (xiNorm1 q ξ * (xiNorm1 q ξ + xiTrace q ξ + 1) + (xiTrace q ξ) ^ 3) /
    (xiNorm1 q ξ * (xiNorm1 q ξ + 1) ^ 2) = v1XiVal q ξ
  rw [v1XiVal_def, xiNorm2_eq_xiNorm1_add_xiTrace_add_one hq hm hcard]

omit [DecidableEq F] in
lemma v2Pair_xiTraceNorm_eq (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) (ξ : F) :
    v2Pair (xiTraceNorm hq hm hcard ξ) = v2Xi hq hm hcard ξ := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  apply Subtype.ext
  rw [v2Xi_coe]
  change (xiNorm1 q ξ * (xiNorm1 q ξ + xiTrace q ξ + 1) + (xiTrace q ξ) ^ 3) /
    ((xiNorm1 q ξ + xiTrace q ξ + 1) * (xiNorm1 q ξ + xiTrace q ξ) ^ 2) = v2XiVal q ξ
  rw [v2XiVal_def, xiNorm2_eq_xiNorm1_add_xiTrace_add_one hq hm hcard,
    add_assoc (xiNorm1 q ξ + xiTrace q ξ) 1 1, CharTwo.add_self_eq_zero, add_zero]

lemma mem_offDiagXiFinset_iff_xiTraceNorm
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2) {ξ : F} :
    ξ ∈ offDiagXiFinset F q ↔ (xiTraceNorm hq hm hcard ξ).2 ≠ 1 ∧
        (xiTraceNorm hq hm hcard ξ).2 ≠ (xiTraceNorm hq hm hcard ξ).1 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  rw [mem_offDiagXiFinset_iff_pow_ne_one hq hm hcard, ← xiNorm1_def, ← xiNorm2_def,
    xiNorm2_eq_xiNorm1_add_xiTrace_add_one hq hm hcard]
  refine and_congr ⟨fun h h1 ↦ h (congrArg Subtype.val h1), fun h h1 ↦ h (Subtype.ext h1)⟩ ?_
  have heq : xiNorm1 q ξ + xiTrace q ξ + 1 = 1 ↔ xiNorm1 q ξ = xiTrace q ξ :=
    ⟨fun h ↦ CharTwo.add_eq_zero.mp (add_right_cancel (h.trans (zero_add 1).symm)),
     fun h ↦ by rw [h, CharTwo.add_self_eq_zero, zero_add]⟩
  rw [ne_eq, heq, ← ne_eq]
  exact ⟨fun h h1 ↦ h (congrArg Subtype.val h1), fun h h1 ↦ h (Subtype.ext h1)⟩

/-- Any sum over $\xi \in \mathrm{offDiagXiFinset}\;F\;q$ depending only on $(T(\xi), N_1(\xi))$
splits into the $\mathbb{F}_q \setminus \{0, 1\}$ contribution ($T = 0, N_1 = x^2$) and $2$ times
the sum over `offDiagPairs`. -/
theorem sum_offDiagXiFinset_xiTraceNorm
    (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard : Fintype.card F = q ^ 2)
    (g : fqSubfield F q m hq hm hcard × fqSubfield F q m hq hm hcard → ℂ) :
    ∑ ξ ∈ offDiagXiFinset F q, g (xiTraceNorm hq hm hcard ξ) =
      (∑ x ∈ (Finset.univ.erase (0 : fqSubfield F q m hq hm hcard)).erase 1, g (0, x ^ 2)) +
        ∑ p ∈ offDiagPairs (fqSubfield F q m hq hm hcard), 2 * g p := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard; let E_q := fqSubfield F q m hq hm hcard
  rw [← Finset.sum_filter_add_sum_filter_not (offDiagXiFinset F q)
    (fun ξ : F ↦ (xiTraceNorm hq hm hcard ξ).1 = 0)]
  congr 1
  · symm
    refine Finset.sum_bij (fun x : E_q ↦ fun _ ↦ (x : F)) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
    · intro x hx
      have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hxq : (x : F) ^ q = (x : F) := (mem_fqSubfield_iff hq hm hcard).mp x.2
      have htr0 : (xiTraceNorm hq hm hcard (x : F)).1 = 0 := Subtype.ext (by
        change xiTrace q (x : F) = 0; rw [xiTrace_def, hxq, CharTwo.add_self_eq_zero])
      have hN1 : (xiTraceNorm hq hm hcard (x : F)).2 = x ^ 2 := Subtype.ext (by
        change xiNorm1 q (x : F) = (x : F) ^ 2; rw [xiNorm1_def, pow_succ, hxq, sq])
      refine Finset.mem_filter.mpr ⟨(mem_offDiagXiFinset_iff_xiTraceNorm hq hm hcard).mpr ?_, htr0⟩
      rw [hN1, htr0]; refine ⟨fun h ↦ hx1 ?_, fun h ↦ hx0 (sq_eq_zero_iff.mp h)⟩
      have h0 : (x + 1) ^ 2 = 0 := by rw [add_sq_charTwo, h, one_pow, CharTwo.add_self_eq_zero]
      exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · intro ξ hξ; rcases Finset.mem_filter.mp hξ with ⟨hξ_mem, htr0⟩
      rcases (mem_offDiagXiFinset_iff_xiTraceNorm hq hm hcard).mp hξ_mem with ⟨hN1, hNT⟩
      have hξq : ξ ^ q = ξ := by
        have h0 : xiTrace q ξ = 0 := congrArg Subtype.val htr0
        rw [xiTrace_def] at h0; exact CharTwo.add_eq_zero.mp h0
      let x : E_q := ⟨ξ, (mem_fqSubfield_iff hq hm hcard).mpr hξq⟩
      have hN1_x : (xiTraceNorm hq hm hcard ξ).2 = x ^ 2 :=
        Subtype.ext (by change xiNorm1 q ξ = ξ ^ 2; rw [xiNorm1_def, pow_succ, hξq, sq])
      have hx1 : x ≠ 1 := fun h ↦ hN1 (by rw [hN1_x, h, one_pow])
      have hx0 : x ≠ 0 := fun h ↦ hNT (by rw [hN1_x, htr0, h, zero_pow (by decide)])
      exact ⟨x, Finset.mem_erase.mpr ⟨hx1, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩⟩, rfl⟩
    · intro x _
      have hxq : (x : F) ^ q = (x : F) := (mem_fqSubfield_iff hq hm hcard).mp x.2; congr 1; ext
      · change 0 = xiTrace q (x : F); rw [xiTrace_def, hxq, CharTwo.add_self_eq_zero]
      · change (x : F) ^ 2 = xiNorm1 q (x : F); rw [xiNorm1_def, pow_succ (x : F) q, hxq, sq]
  · have hmaps : ∀ ξ ∈ (offDiagXiFinset F q).filter (fun ξ ↦ ¬(xiTraceNorm hq hm hcard ξ).1 = 0),
        xiTraceNorm hq hm hcard ξ ∈ offDiagPairs E_q := by
      intro ξ hξ; rcases Finset.mem_filter.mp hξ with ⟨hξ_mem, hT0⟩
      rcases (mem_offDiagXiFinset_iff_xiTraceNorm hq hm hcard).mp hξ_mem with ⟨hN1, hNT⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hT0, hN1, hNT, stdAddChar₂_xiTraceNorm_eq_neg_one hq hm hcard hT0⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2_1, hp2_T, hp_ψ⟩
    have hfib_eq :
        ((offDiagXiFinset F q).filter (fun ξ ↦ ¬(xiTraceNorm hq hm hcard ξ).1 = 0)).filter
          (fun ξ ↦ xiTraceNorm hq hm hcard ξ = p) =
        Finset.univ.filter (fun ξ : F ↦ xiTrace q ξ = (p.1 : F) ∧ xiNorm1 q ξ = (p.2 : F)) := by
      ext ξ; rw [Finset.mem_filter, Finset.mem_filter,
        mem_offDiagXiFinset_iff_xiTraceNorm hq hm hcard, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      have hpeq : xiTraceNorm hq hm hcard ξ = p ↔
          xiTrace q ξ = (p.1 : F) ∧ xiNorm1 q ξ = (p.2 : F) := by
        rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]; rfl
      refine ⟨fun ⟨_, h⟩ ↦ hpeq.mp h, fun h ↦ ?_⟩
      rw [hpeq.mpr h]; exact ⟨⟨⟨hp2_1, hp2_T⟩, hp1⟩, rfl⟩
    refine Eq.trans (Finset.sum_congr rfl fun ξ hξ ↦ by rw [(Finset.mem_filter.mp hξ).2]) ?_
    rw [hfib_eq, Finset.sum_const, nsmul_eq_mul,
      card_filter_xiTrace_and_xiNorm1_eq hq hm hcard hp1, hp_ψ]; ring

end NormTraceFiber

/-! ### Section 3: Odd-$m$ evaluation of $\sum_{\xi \in \Xi} \psi_q(v_1(\xi)) = q - 2$ -/

section OddV1Sum

variable {E_q : Type*} [Field E_q] [Fintype E_q] [DecidableEq E_q] [CharP E_q 2]

/-- Summing $\psi_q$ over $E_q \setminus \{0, 1\}$ yields $-1 - \psi_q(1)$. -/
lemma sum_erase_zero_one_stdAddChar₂ :
    ∑ x ∈ (Finset.univ.erase (0 : E_q)).erase 1, stdAddChar₂ E_q x = -1 - stdAddChar₂ E_q 1 := by
  have h1 : (1 : E_q) ∈ Finset.univ.erase (0 : E_q) :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
  have h := Finset.add_sum_erase (Finset.univ.erase (0 : E_q)) (fun x ↦ stdAddChar₂ E_q x) h1
  rw [sum_erase_zero_stdAddChar₂] at h; linear_combination h

omit [CharP E_q 2] in
/-- Cardinality of $E_q \setminus \{0, 1\}$ cast to $\mathbb{C}$. -/
lemma card_erase_zero_one {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (hcard_q : Fintype.card E_q = q) :
    (((Finset.univ.erase (0 : E_q)).erase 1).card : ℂ) = (q : ℂ) - 2 := by
  have hq2 : 2 ≤ q := hq ▸ (Nat.pow_le_pow_right (by decide) hm : 2 ^ 1 ≤ 2 ^ m)
  have h1 : (1 : E_q) ∈ Finset.univ.erase (0 : E_q) :=
    Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, hcard_q, Nat.sub_sub, Nat.cast_sub hq2]; norm_num

omit [Fintype E_q] [DecidableEq E_q] in
/-- Bijectivity of the squaring map $x \mapsto x^2$ on a finite field $E_q$ of characteristic
$2$. -/
lemma sq_bijective [Finite E_q] : Function.Bijective (fun x : E_q ↦ x ^ 2) := by
  let _ : Fintype E_q := Fintype.ofFinite E_q
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x₁ x₂ h ↦ ?_, rfl⟩
  dsimp only at h
  have h0 : (x₁ + x₂) ^ 2 = 0 := by rw [add_sq_charTwo, h, CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp h0)

omit [Fintype E_q] [DecidableEq E_q] in
lemma sum_filter_stdAddChar₂_eq_neg_one {α : Type*}
    (s : Finset α) (f : α → E_q) (g : α → ℂ) :
    ∑ x ∈ s.filter (fun x ↦ stdAddChar₂ E_q (f x) = -1), 2 * g x =
      ∑ x ∈ s, (1 - stdAddChar₂ E_q (f x)) * g x := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun x ↦ stdAddChar₂ E_q (f x) = -1)]
  have h0 : ∑ x ∈ s.filter (fun x ↦ ¬stdAddChar₂ E_q (f x) = -1),
      (1 - stdAddChar₂ E_q (f x)) * g x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [(stdAddChar₂_apply_eq_one_or_neg_one (f x)).resolve_right
        (Finset.mem_filter.mp hx).2, sub_self, zero_mul]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]; ring

omit [CharP E_q 2] in
private lemma mem_erase_zero_one_iff {x : E_q} :
    x ∈ (Finset.univ.erase (0 : E_q)).erase 1 ↔ x ≠ 1 ∧ x ≠ 0 := by
  rw [Finset.mem_erase, Finset.mem_erase, and_iff_left (Finset.mem_univ _)]

omit [Fintype E_q] [DecidableEq E_q] in
/-- For $x \in E_q \setminus \{0, 1\}$, $v_1(0, x^2) = ((x + 1)^{-1})^2$. -/
lemma v1Pair_zero_sq {x : E_q} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    v1Pair ((0 : E_q), x ^ 2) = ((x + 1)⁻¹) ^ 2 := by
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (CharTwo.add_eq_zero.mp h)
  have hsq1 : x ^ 2 + 1 = (x + 1) ^ 2 := by rw [add_sq_charTwo, one_pow]
  dsimp [v1Pair]
  rw [add_zero, zero_pow (by decide), add_zero, hsq1, inv_pow, sq ((x + 1) ^ 2), ← mul_assoc,
    div_mul_eq_div_div, div_self (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hx1')), one_div]

/-- Summing $\psi_q(v_1(0, x^2))$ over $x \in E_q \setminus \{0, 1\}$ yields $-1 - \psi_q(1)$. -/
lemma sum_erase_zero_one_v1Pair_zero :
    ∑ x ∈ (Finset.univ.erase (0 : E_q)).erase 1, stdAddChar₂ E_q (v1Pair (0, x ^ 2)) =
      -1 - stdAddChar₂ E_q 1 := by
  rw [← sum_erase_zero_one_stdAddChar₂ (E_q := E_q)]
  refine Finset.sum_bij (fun x _ ↦ (x + 1)⁻¹) ?_
    (fun _ _ _ _ h ↦ add_right_cancel (inv_injective h)) ?_ ?_
  · intro x hx; rcases mem_erase_zero_one_iff.mp hx with ⟨hx1, hx0⟩
    exact mem_erase_zero_one_iff.mpr
      ⟨fun h ↦ hx0 (add_right_cancel ((inv_eq_one.mp h).trans (zero_add 1).symm)),
       inv_ne_zero (fun h ↦ hx1 (CharTwo.add_eq_zero.mp h))⟩
  · intro y hy; rcases mem_erase_zero_one_iff.mp hy with ⟨hy1, hy0⟩
    refine ⟨y⁻¹ + 1, mem_erase_zero_one_iff.mpr
      ⟨fun h ↦ hy0 (inv_eq_zero.mp (add_right_cancel (h.trans (zero_add 1).symm))),
       fun h ↦ hy1 (inv_eq_one.mp (CharTwo.add_eq_zero.mp h))⟩, ?_⟩
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, inv_inv]
  · intro x hx; rcases mem_erase_zero_one_iff.mp hx with ⟨hx1, hx0⟩
    rw [v1Pair_zero_sq hx0 hx1, stdAddChar₂_sq]

variable (E_q) in
/-- Parameter finset $\{(r, \eta) \in E_q \times E_q : \psi_q(r) = -1 \land \eta \notin \{0, 1\}
\land (r + 1)\eta \ne r\}$ for the odd-$m$ $v_1$ sum. -/
noncomputable def v1ParamPairs : Finset (E_q × E_q) :=
  Finset.univ.filter fun q : E_q × E_q ↦
    stdAddChar₂ E_q q.1 = -1 ∧ q.2 ≠ 0 ∧ q.2 ≠ 1 ∧ (q.1 + 1) * q.2 ≠ q.1

omit [Fintype E_q] [DecidableEq E_q] [CharP E_q 2] in
/-- Rational parameterization
$(r, \eta) \mapsto (T, N_1) = (r^{-1}(\eta + 1)/\eta, ((\eta + 1)/\eta)^2)$. -/
def v1ParamMap (q : E_q × E_q) : E_q × E_q := (q.1⁻¹ * ((q.2 + 1) / q.2), ((q.2 + 1) / q.2) ^ 2)

omit [Fintype E_q] [DecidableEq E_q] in
/-- Exact cubic-quartic polynomial identity for $v_1(T, N_1)$ under `v1ParamMap`:
$v_1(r^{-1}(\eta + 1)/\eta, ((\eta + 1)/\eta)^2) = \eta^2 + (r^{-1} + r^{-3})(\eta^4 + \eta^3)$. -/
lemma v1Pair_v1ParamMap {r η : E_q} (hη0 : η ≠ 0) (hη1 : η ≠ 1) :
    v1Pair (v1ParamMap (r, η)) = η ^ 2 + (r⁻¹ + (r⁻¹) ^ 3) * (η ^ 4 + η ^ 3) := by
  let u : E_q := (η + 1) / η
  have hu0 : u ≠ 0 := div_ne_zero (fun h ↦ hη1 (CharTwo.add_eq_zero.mp h)) hη0
  have hηu : η * u = η + 1 := mul_div_cancel₀ (η + 1) hη0
  have hu1 : η ^ 2 * (u ^ 2 + 1) = 1 := by
    calc η ^ 2 * (u ^ 2 + 1) = (η * u) ^ 2 + η ^ 2 := by ring
      _ = (η ^ 2 + η ^ 2) + 1 := by rw [hηu, add_sq_charTwo, one_pow]; ring
      _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
  have hden_ne : u ^ 2 * (u ^ 2 + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hu0) (pow_ne_zero 2 (right_ne_zero_of_mul (hu1.symm ▸ one_ne_zero)))
  dsimp [v1Pair, v1ParamMap]
  change (u ^ 2 * (u ^ 2 + r⁻¹ * u + 1) + (r⁻¹ * u) ^ 3) / (u ^ 2 * (u ^ 2 + 1) ^ 2) = _
  rw [div_eq_iff hden_ne]
  have hterm1 : η ^ 2 * (u ^ 2 * (u ^ 2 + 1) ^ 2) = u ^ 2 * (u ^ 2 + 1) := by
    rw [show η ^ 2 * (u ^ 2 * (u ^ 2 + 1) ^ 2) = u ^ 2 * (η ^ 2 * (u ^ 2 + 1)) * (u ^ 2 + 1)
      by ring, hu1, mul_one]
  have hterm2 : (η ^ 4 + η ^ 3) * (u ^ 2 * (u ^ 2 + 1) ^ 2) = u ^ 3 := by
    calc (η ^ 4 + η ^ 3) * (u ^ 2 * (u ^ 2 + 1) ^ 2)
        = η ^ 3 * (η + 1) * (u ^ 2 * (u ^ 2 + 1) ^ 2) := by ring
      _ = u ^ 3 * (η ^ 2 * (u ^ 2 + 1)) ^ 2 := by rw [← hηu]; ring
      _ = u ^ 3 := by rw [hu1, one_pow, mul_one]
  calc u ^ 2 * (u ^ 2 + r⁻¹ * u + 1) + (r⁻¹ * u) ^ 3
      = u ^ 2 * (u ^ 2 + 1) + (r⁻¹ + (r⁻¹) ^ 3) * u ^ 3 := by ring
    _ = (η ^ 2 + (r⁻¹ + (r⁻¹) ^ 3) * (η ^ 4 + η ^ 3)) * (u ^ 2 * (u ^ 2 + 1) ^ 2) := by
        rw [← hterm1, ← hterm2]; ring

omit [Fintype E_q] [DecidableEq E_q] in
/-- At the excluded value $\eta = r / (r + 1)$ (for $r \notin \{0, 1\}$), the cubic-quartic
polynomial evaluates to $1$. -/
lemma v1Poly_at_div_add_one {r : E_q} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    (r / (r + 1)) ^ 2 + (r⁻¹ + (r⁻¹) ^ 3) * ((r / (r + 1)) ^ 4 + (r / (r + 1)) ^ 3) = 1 := by
  have hr1' : r + 1 ≠ 0 := fun h ↦ hr1 (CharTwo.add_eq_zero.mp h); let η : E_q := r / (r + 1)
  have hη0 : η ≠ 0 := div_ne_zero hr0 hr1'
  have hη1 : η ≠ 1 := fun h ↦ one_ne_zero (add_left_cancel (a := r)
    (((div_eq_one_iff_eq hr1').mp h).symm.trans (add_zero r).symm))
  rw [← v1Pair_v1ParamMap (r := r) hη0 hη1]
  have hu : (η + 1) / η = r⁻¹ := by
    dsimp [η]; rw [div_add_one hr1', div_div_div_cancel_right₀ hr1', ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add, one_div]
  dsimp [v1Pair, v1ParamMap]; rw [hu, ← sq]
  have hr2_0 : (r⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hr0)
  have hr2_1 : (r⁻¹) ^ 2 + 1 ≠ 0 := fun h ↦ hr1 (inv_eq_one.mp (CharTwo.add_eq_zero.mp
    (sq_eq_zero_iff.mp (by rw [add_sq_charTwo, one_pow, h]))))
  have hnum : (r⁻¹) ^ 2 * ((r⁻¹) ^ 2 + (r⁻¹) ^ 2 + 1) + ((r⁻¹) ^ 2) ^ 3 =
      (r⁻¹) ^ 2 * ((r⁻¹) ^ 2 + 1) ^ 2 := by
    rw [CharTwo.add_self_eq_zero, zero_add, add_sq_charTwo, one_pow]; ring
  rw [hnum, div_self (mul_ne_zero hr2_0 (pow_ne_zero 2 hr2_1))]

/-- Bijection between `v1ParamPairs E_q` and `offDiagPairs E_q` via `v1ParamMap`. -/
lemma sum_offDiagPairs_eq_sum_v1ParamPairs (f : E_q × E_q → ℂ) :
    ∑ p ∈ offDiagPairs E_q, f p = ∑ q ∈ v1ParamPairs E_q, f (v1ParamMap q) := by
  symm; refine Finset.sum_bij (fun q _ ↦ v1ParamMap q) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro q hq; rcases (Finset.mem_filter.mp hq).2 with ⟨hr_ψ, hη0, hη1, hηr⟩
    have hr0 : q.1 ≠ 0 := fun h0 ↦ by rw [h0, stdAddChar₂_zero] at hr_ψ; norm_num at hr_ψ
    let u : E_q := (q.2 + 1) / q.2
    have hu0 : u ≠ 0 := div_ne_zero (fun h ↦ hη1 (CharTwo.add_eq_zero.mp h)) hη0
    have hu1 : u ≠ 1 := fun h ↦ one_ne_zero (add_left_cancel (a := q.2)
      (((div_eq_one_iff_eq hη0).mp h).trans (add_zero q.2).symm))
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero hr0) hu0, ?_, ?_, ?_⟩
    · intro (h : u ^ 2 = 1)
      have h0 : (u + 1) ^ 2 = 0 := by rw [add_sq_charTwo, h, one_pow, CharTwo.add_self_eq_zero]
      exact hu1 (CharTwo.add_eq_zero.mp (sq_eq_zero_iff.mp h0))
    · intro h; apply hηr
      have hur : u = q.1⁻¹ := mul_right_cancel₀ hu0 ((sq u).symm.trans h)
      have hmul : q.1 * (q.2 + 1) = q.2 := by
        calc q.1 * (q.2 + 1) = (q.1 * q.1⁻¹) * q.2 := by
              rw [← div_mul_cancel₀ (q.2 + 1) hη0, ← mul_assoc, ← hur]
          _ = q.2 := by rw [mul_inv_cancel₀ hr0, one_mul]
      exact CharTwo.add_eq_zero.mp (by rw [show (q.1 + 1) * q.2 + q.1 = q.1 * (q.2 + 1) + q.2
        by ring, hmul, CharTwo.add_self_eq_zero])
    · dsimp [v1ParamMap]
      have hdiv : u ^ 2 / (q.1⁻¹ * u) ^ 2 = q.1 ^ 2 := by
        rw [mul_pow, inv_pow, div_mul_eq_div_div_swap, div_self (pow_ne_zero 2 hu0), one_div,
          inv_inv]
      rw [hdiv, stdAddChar₂_sq, hr_ψ]
  · intro q₁ hq₁ q₂ hq₂ h; rcases (Finset.mem_filter.mp hq₁).2 with ⟨_, hη₁0, hη₁1, _⟩
    rcases (Finset.mem_filter.mp hq₂).2 with ⟨_, hη₂0, hη₂1, _⟩
    have hu_eq : (q₁.2 + 1) / q₁.2 = (q₂.2 + 1) / q₂.2 :=
      sq_bijective.injective (congrArg Prod.snd h)
    have hη_eq : q₁.2 = q₂.2 := by
      have h1 : 1 + q₁.2⁻¹ = 1 + q₂.2⁻¹ := by
        calc 1 + q₁.2⁻¹ = (q₁.2 + 1) / q₁.2 := by rw [add_div, div_self hη₁0, one_div]
          _ = 1 + q₂.2⁻¹ := by rw [hu_eq, add_div, div_self hη₂0, one_div]
      exact inv_injective (add_left_cancel h1)
    have hu0 : (q₂.2 + 1) / q₂.2 ≠ 0 := div_ne_zero (fun h0 ↦ hη₂1 (CharTwo.add_eq_zero.mp h0)) hη₂0
    have hT_eq : q₁.1⁻¹ * ((q₁.2 + 1) / q₁.2) = q₂.1⁻¹ * ((q₂.2 + 1) / q₂.2) := congrArg Prod.fst h
    rw [hη_eq] at hT_eq; exact Prod.ext (inv_injective (mul_right_cancel₀ hu0 hT_eq)) hη_eq
  · intro p hp; rcases (Finset.mem_filter.mp hp).2 with ⟨hT0, hN1_1, hNT, hψ⟩
    rcases sq_bijective.surjective p.2 with ⟨u, hu⟩; dsimp only at hu
    have hu0 : u ≠ 0 := by
      rintro rfl; rw [← hu, zero_pow (by decide), zero_div, stdAddChar₂_zero] at hψ; norm_num at hψ
    have hu1 : u ≠ 1 := fun h ↦ hN1_1 (hu.symm.trans (by rw [h, one_pow]))
    have hu1' : u + 1 ≠ 0 := fun h ↦ hu1 (CharTwo.add_eq_zero.mp h); let r : E_q := u / p.1
    let η : E_q := (u + 1)⁻¹; have hη0 : η ≠ 0 := inv_ne_zero hu1'
    have hη1 : η ≠ 1 := fun h ↦ hu0 (add_right_cancel ((inv_eq_one.mp h).trans (zero_add 1).symm))
    have hu_η : (η + 1) / η = u := by
      calc (η + 1) / η = (u + 1)⁻¹ * (u + 1) + (u + 1) := by
              dsimp [η]; rw [div_inv_eq_mul, add_mul, one_mul]
        _ = u := by rw [inv_mul_cancel₀ hu1', ← add_assoc, add_right_comm 1 u 1,
          CharTwo.add_self_eq_zero, zero_add]
    have hmap : v1ParamMap (r, η) = p := by
      dsimp [v1ParamMap]; rw [hu_η, hu]; ext
      · dsimp [r]; rw [inv_div, div_mul_cancel₀ _ hu0]
      · rfl
    refine ⟨(r, η), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hη0, hη1, ?_⟩, hmap⟩
    · have hr2 : r ^ 2 = p.2 / p.1 ^ 2 := by dsimp [r]; rw [div_pow, hu]
      rw [← stdAddChar₂_sq, hr2, hψ]
    · intro (h : (r + 1) * η = r); apply hNT
      have hmul : r * (η + 1) = η := CharTwo.add_eq_zero.mp (by
        rw [show r * (η + 1) + η = (r + 1) * η + r by ring, h, CharTwo.add_self_eq_zero])
      have hru : r * u = 1 := mul_right_cancel₀ hη0 (by
        rw [← hu_η, mul_assoc, div_mul_cancel₀ _ hη0, hmul, one_mul])
      rw [← hu]; dsimp [r] at hru
      calc u ^ 2 = (u / p.1 * u) * p.1 := by rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hT0, sq]
        _ = p.1 := by rw [hru, one_mul]

/-- For odd $m \ge 1$ ($|E_q| = q = 2^m$), the off-diagonal $v_1$ sum over $E_q$ evaluates to
$q - 2$. -/
theorem sum_v1Pair_of_odd {q m : ℕ} (hq : q = 2 ^ m) (hm : 1 ≤ m) (hodd : Odd m)
    (hcard_q : Fintype.card E_q = q) :
    (∑ x ∈ (Finset.univ.erase (0 : E_q)).erase 1, stdAddChar₂ E_q (v1Pair (0, x ^ 2))) +
      (∑ p ∈ offDiagPairs E_q, 2 * stdAddChar₂ E_q (v1Pair p)) = (q : ℂ) - 2 := by
  have hψ1 : stdAddChar₂ E_q 1 = -1 := stdAddChar₂_one_of_odd hq hodd hcard_q
  rw [sum_erase_zero_one_v1Pair_zero, hψ1]; have h0 : (-1 : ℂ) - -1 = 0 := by ring
  rw [h0, zero_add, sum_offDiagPairs_eq_sum_v1ParamPairs]
  let R : Finset E_q := Finset.univ.filter fun r : E_q ↦ stdAddChar₂ E_q r = -1
  let H (r : E_q) : Finset E_q :=
    ((Finset.univ.erase (0 : E_q)).erase 1).filter fun η : E_q ↦ (r + 1) * η ≠ r
  let F_sum (r : E_q) : ℂ :=
    2 * ∑ η ∈ H r, stdAddChar₂ E_q (η ^ 2 + (r⁻¹ + (r⁻¹) ^ 3) * (η ^ 4 + η ^ 3))
  have hmaps : ∀ p ∈ v1ParamPairs E_q, p.1 ∈ R :=
    fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ r ∈ R, (∑ p ∈ (v1ParamPairs E_q).filter (fun p ↦ p.1 = r),
        2 * stdAddChar₂ E_q (v1Pair (v1ParamMap p))) = F_sum r := by
    intro r hr; have hr_ψ : stdAddChar₂ E_q r = -1 := (Finset.mem_filter.mp hr).2
    dsimp [F_sum]; rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p _ ↦ p.2) ?_
      (fun p₁ hp₁ p₂ hp₂ h ↦
        Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h) ?_ ?_
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hp_mem, rfl⟩
      rcases (Finset.mem_filter.mp hp_mem).2 with ⟨_, hη0, hη1, hηr⟩
      exact Finset.mem_filter.mpr ⟨mem_erase_zero_one_iff.mpr ⟨hη1, hη0⟩, hηr⟩
    · intro η hη; rcases Finset.mem_filter.mp hη with ⟨hη_er, hηr⟩
      rcases mem_erase_zero_one_iff.mp hη_er with ⟨hη1, hη0⟩
      exact ⟨(r, η), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_ψ, hη0, hη1, hηr⟩, rfl⟩, rfl⟩
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hp_mem, rfl⟩
      rcases (Finset.mem_filter.mp hp_mem).2 with ⟨_, hη0, hη1, _⟩; rw [v1Pair_v1ParamMap hη0 hη1]
  rw [Finset.sum_congr rfl hfib]
  have hsum_er01 : ∀ r : E_q, ∑ η ∈ (Finset.univ.erase (0 : E_q)).erase 1,
        stdAddChar₂ E_q (η ^ 2 + (r⁻¹ + (r⁻¹) ^ 3) * (η ^ 4 + η ^ 3)) = 0 := by
    intro r; let g (η : E_q) : ℂ := stdAddChar₂ E_q (η ^ 2 + (r⁻¹ + (r⁻¹) ^ 3) * (η ^ 4 + η ^ 3))
    have htot : ∑ η : E_q, g η = 0 :=
      sum_stdAddChar₂_sq_add_mul_pow_four_add_pow_three_of_odd hq hm hodd hcard_q (r⁻¹ + (r⁻¹) ^ 3)
    have ha0 := Finset.add_sum_erase (Finset.univ : Finset E_q) g (Finset.mem_univ 0)
    have ha1 := Finset.add_sum_erase (Finset.univ.erase (0 : E_q)) g
      (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ 1⟩)
    have hg0 : g 0 = 1 := by
      dsimp [g]; rw [zero_pow (by decide), zero_pow (by decide), zero_pow (by decide), add_zero,
        mul_zero, add_zero, stdAddChar₂_zero]
    have hg1 : g 1 = -1 := by
      dsimp [g]; rw [one_pow, one_pow, one_pow, CharTwo.add_self_eq_zero, mul_zero, add_zero, hψ1]
    rw [hg0, htot] at ha0; rw [hg1] at ha1; linear_combination ha0 + ha1
  rw [← Finset.add_sum_erase R F_sum (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hψ1⟩)]
  have hr1_zero : F_sum 1 = 0 := by
    have hH1 : H 1 = (Finset.univ.erase (0 : E_q)).erase 1 := by
      ext η; rw [Finset.mem_filter, CharTwo.add_self_eq_zero, zero_mul, and_iff_left zero_ne_one]
    dsimp [F_sum]; rw [hH1, hsum_er01 1, mul_zero]
  rw [hr1_zero, zero_add]
  have hr_ne1 : ∀ r ∈ R.erase 1, F_sum r = 2 * 1 := by
    intro r hr; have hr1 : r ≠ 1 := (Finset.mem_erase.mp hr).1
    have hr_ψ : stdAddChar₂ E_q r = -1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
    have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0, stdAddChar₂_zero] at hr_ψ; norm_num at hr_ψ
    have hr1' : r + 1 ≠ 0 := fun h ↦ hr1 (CharTwo.add_eq_zero.mp h); let η₀ : E_q := r / (r + 1)
    have hη₀_mem : η₀ ∈ (Finset.univ.erase (0 : E_q)).erase 1 := mem_erase_zero_one_iff.mpr
      ⟨fun h ↦ one_ne_zero (add_left_cancel (a := r)
        (((div_eq_one_iff_eq hr1').mp h).symm.trans (add_zero r).symm)),
       div_ne_zero hr0 hr1'⟩
    have hH_eq : H r = ((Finset.univ.erase (0 : E_q)).erase 1).erase η₀ := by
      symm; ext η; dsimp [H]; rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun ⟨hne, hmem⟩ ↦ ⟨hmem, fun h ↦ hne ((eq_div_iff hr1').mpr (by rw [mul_comm, h]))⟩,
        fun ⟨hmem, hne⟩ ↦ ⟨fun h ↦ hne (by rw [h]; exact mul_div_cancel₀ r hr1'), hmem⟩⟩
    have hadd := Finset.add_sum_erase ((Finset.univ.erase (0 : E_q)).erase 1)
      (fun η : E_q ↦ stdAddChar₂ E_q (η ^ 2 + (r⁻¹ + (r⁻¹) ^ 3) * (η ^ 4 + η ^ 3))) hη₀_mem
    rw [hsum_er01 r, v1Poly_at_div_add_one hr0 hr1, hψ1] at hadd
    dsimp [F_sum]; rw [hH_eq]; linear_combination 2 * hadd
  rw [Finset.sum_congr rfl hr_ne1]
  have hsub : R.erase 1 =
      ((Finset.univ.erase (0 : E_q)).erase 1).filter (fun r : E_q ↦ stdAddChar₂ E_q r = -1) := by
    ext r; rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter, mem_erase_zero_one_iff]
    simp only [Finset.mem_univ, true_and]
    refine ⟨fun ⟨hr1, hr_ψ⟩ ↦ ⟨⟨hr1, fun h0 ↦ ?_⟩, hr_ψ⟩, fun ⟨⟨hr1, _⟩, hr_ψ⟩ ↦ ⟨hr1, hr_ψ⟩⟩
    rw [h0, stdAddChar₂_zero] at hr_ψ; norm_num at hr_ψ
  rw [hsub, sum_filter_stdAddChar₂_eq_neg_one ((Finset.univ.erase (0 : E_q)).erase 1)
    (fun r ↦ r) (fun _ ↦ 1)]
  simp only [mul_one]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    card_erase_zero_one hq hm hcard_q, mul_one, sum_erase_zero_one_stdAddChar₂, hψ1]; ring

end OddV1Sum

end Papers.arxiv_2604_13967

end
