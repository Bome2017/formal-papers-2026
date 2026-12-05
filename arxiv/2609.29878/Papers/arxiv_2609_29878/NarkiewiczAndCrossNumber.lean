module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Disproving Conjectures on the Davenport and Narkiewicz Constants",
arXiv:2609.29878v5, https://arxiv.org/abs/2609.29878v5.
Original paper copyright (c) 2026 Guoqing Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.GroupTheory.FiniteAbelian.ZeroSumInvariants
public import Papers.arxiv_2609_29878.Conjectures
public import Papers.arxiv_2609_29878.RankFiveBounds

import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disproofs of the Narkiewicz–Śliwa and Girard Cross-Number Conjectures (`arXiv:2609.29878`)

Formalizes Sections 4 and 5 of Guoqing Wang,
*Disproving Conjectures on the Davenport and Narkiewicz Constants* (`arXiv:2609.29878`):
- the implication from the Narkiewicz–Śliwa conjecture (`\label{conj:narkiewicz-sliwa}`) to the
  Gao–Geroldinger upper-bound conjecture (`\label{conj:upper-bound}`),
- the quantitative lower bound $\mathsf{N}_1(F_{m,r}) - d^*(F_{m,r}) - r(F_{m,r}) \ge m - r + 1$,
  unboundedness in every fixed rank $r \ge 5$, and refutation of the Narkiewicz–Śliwa conjecture
  (`\label{cor:narkiewicz}`),
- the prime-product cyclic sequence construction $R$ over $\mathbb{Z}/m\mathbb{Z}$ with
  $m = \prod_{i=1}^d p_i$, $\ell = \sum_{i=1}^d (p_i - 1) \le m - 1$, and cross number
  $\mathsf{k}(R) = \sum_{i=1}^d (1 - 1/p_i) \ge d / 2$,
- the fixed-rank unbounded cross-number theorem at prescribed length $|S| = d^*(G)$ in every
  rank $r \ge 6$ and refutation of Girard's cross-number conjecture (`\label{thm:cross}`,
  `\label{conj:girard}`), and
- the threshold-free unboundedness of cross numbers above $d^*(G) + L$
  (`\label{rem:cross-threshold}`).

## Main declarations

- `Papers.«arxiv-2609.29878».narkiewiczSliwaConjecture_imp_gaoGeroldingerConjecture`
  (Section 4, `line 1086`).
- `Papers.«arxiv-2609.29878».narkiewiczConstant_one_wangGroupF_ge`,
  `Papers.«arxiv-2609.29878».unbounded_narkiewiczConstant_sub_of_rank_ge_five`,
  `Papers.«arxiv-2609.29878».not_narkiewiczSliwaConjecture`,
  `Papers.«arxiv-2609.29878».exists_rank_eq_and_narkiewiczConstant_one_ne_sum`
  (`\label{cor:narkiewicz}`).
- `Papers.«arxiv-2609.29878».exists_isZeroSumFreeSeq_card_eq_and_lt_crossNumber`,
  `Papers.«arxiv-2609.29878».not_girardConjecture` (`\label{thm:cross}`).
- `Papers.«arxiv-2609.29878».exists_isZeroSumFreeSeq_excess_gt_and_lt_crossNumber`,
  `Papers.«arxiv-2609.29878».not_exists_crossNumber_threshold_bound`
  (`\label{rem:cross-threshold}`).

## Source correspondence

`arXiv:2609.29878`
(`Disproving_Conjectures_on_the_Davenport_and_Narkiewicz_Constants-for_Arxiv-11-2.tex`):
- Section 4 (`lines 1086–1113`):
  - Line 1086: `narkiewiczSliwaConjecture_imp_gaoGeroldingerConjecture`.
  - `\label{cor:narkiewicz}`: `narkiewiczConstant_one_wangGroupF_ge`,
    `unbounded_narkiewiczConstant_sub_of_rank_ge_five`, `not_narkiewiczSliwaConjecture`,
    `exists_rank_eq_and_narkiewiczConstant_one_ne_sum`.
- Section 5 (`lines 1135–1182`):
  - `\label{thm:cross}`: `exists_isZeroSumFreeSeq_card_eq_and_lt_crossNumber`,
    `not_girardConjecture`.
  - `\label{rem:cross-threshold}`: `exists_isZeroSumFreeSeq_excess_gt_and_lt_crossNumber`,
    `not_exists_crossNumber_threshold_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_29878

open AddCommGroup AddCommMonoid

/-! ### 1. Section 4: Refutation of the Narkiewicz–Śliwa conjecture (`\label{cor:narkiewicz}`) -/

/-- The Narkiewicz–Śliwa conjecture (`\label{conj:narkiewicz-sliwa}`) implies the
Gao–Geroldinger upper-bound conjecture (`\label{conj:upper-bound}`) via
$D(G) \le \mathsf{N}_1(G)$ and $\sum_{i=1}^r n_i = d^*(G) + r(G)$ (Section 4, `line 1086`). -/
theorem narkiewiczSliwaConjecture_imp_gaoGeroldingerConjecture :
    NarkiewiczSliwaConjecture → GaoGeroldingerConjecture := by
  rw [narkiewiczSliwaConjecture_def, gaoGeroldingerConjecture_def]
  intro hNS G _ _ _
  have hN1 : narkiewiczConstant G 1 = smallInvariantFactorBound G + AddGroup.rank G :=
    (hNS G).trans (sum_invariantFactors_eq_smallInvariantFactorBound_add_rank G)
  have hD : davenportConstant G ≤ smallInvariantFactorBound G + AddGroup.rank G :=
    hN1 ▸ davenportConstant_le_narkiewiczConstant_one
  have hDstar := invariantFactorDavenportBound_eq_smallInvariantFactorBound_add_one G
  omega

/-- Quantitative Narkiewicz lower bound for $F_{m,r}$ (`\label{cor:narkiewicz}`):
for $r \ge 5$ and $m \ge 2$, $\mathsf{N}_1(F_{m,r}) \ge (r + 12)m - r + 1$ and
$\mathsf{N}_1(F_{m,r}) - d^*(F_{m,r}) - r(F_{m,r}) \ge m - r + 1$. -/
theorem narkiewiczConstant_one_wangGroupF_ge {m r : ℕ} [NeZero m] (hr : 5 ≤ r) (hm : 2 ≤ m) :
    (r + 12) * m - r + 1 ≤ narkiewiczConstant (WangGroupF m r) 1 ∧
      (m : ℤ) - (r : ℤ) + 1 ≤
        (narkiewiczConstant (WangGroupF m r) 1 : ℤ) -
          (smallInvariantFactorBound (WangGroupF m r) : ℤ) -
          (AddGroup.rank (WangGroupF m r) : ℤ) := by
  have hm1 : 1 ≤ m := by omega
  have hr4 : 4 ≤ r := by omega
  have hnt : Nontrivial (WangGroupF m r) := by
    refine ⟨⟨0, (0, 0, (1 : ZMod (6 * m))), fun h0 ↦ ?_⟩⟩
    have h1 : (0 : ZMod (6 * m)) = 1 := congrArg (fun x : WangGroupF m r ↦ x.2.2) h0
    have : Fact (1 < 6 * m) := ⟨by omega⟩
    exact zero_ne_one h1
  have hexcess : m ≤ davenportExcess (WangGroupF m r) := by
    rw [davenportExcess_def]
    exact davenportExcess_wangGroupF hr hm1
  have hdstar := invariantFactorDavenportBound_wangGroupF hr4 hm1
  have hD_ge : (r + 12) * m - r + 1 ≤ davenportConstant (WangGroupF m r) := by
    rw [davenportExcess_def] at hexcess
    have hle := invariantFactorDavenportBound_le_davenportConstant (WangGroupF m r)
    have hmul : (r + 12) * m = (r + 11) * m + m := by ring
    omega
  have hN1_ge : (r + 12) * m - r + 1 ≤ narkiewiczConstant (WangGroupF m r) 1 :=
    hD_ge.trans davenportConstant_le_narkiewiczConstant_one
  have hd_small : smallInvariantFactorBound (WangGroupF m r) = (r + 11) * m - r := by
    have h1 := invariantFactorDavenportBound_eq_smallInvariantFactorBound_add_one (WangGroupF m r)
    omega
  have hrk : AddGroup.rank (WangGroupF m r) = r := rank_wangGroupF hr4 hm
  refine ⟨hN1_ge, ?_⟩
  have hN1Z : (((r + 12) * m - r + 1 : ℕ) : ℤ) ≤ (narkiewiczConstant (WangGroupF m r) 1 : ℤ) :=
    by exact_mod_cast hN1_ge
  rw [hd_small, hrk]
  have hsub1 : (((r + 12) * m - r + 1 : ℕ) : ℤ) =
      ((r : ℤ) + 12) * (m : ℤ) - (r : ℤ) + 1 := by
    have hle : r ≤ (r + 12) * m := by nlinarith
    rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add]
    push_cast; ring
  have hsub2 : (((r + 11) * m - r : ℕ) : ℤ) = ((r : ℤ) + 11) * (m : ℤ) - (r : ℤ) := by
    have hle : r ≤ (r + 11) * m := by nlinarith
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add]
    push_cast; ring
  linarith

/-- Fixed-rank unboundedness for the Narkiewicz constant (`\label{cor:narkiewicz}`, part 1):
for every fixed integer $r \ge 5$, $\mathsf{N}_1(G) - d^*(G) - r(G)$ is unbounded over
nontrivial finite abelian groups of rank $r$. -/
theorem unbounded_narkiewiczConstant_sub_of_rank_ge_five {r : ℕ} (hr : 5 ≤ r) (M : ℕ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G),
      AddGroup.rank G = r ∧
        M + smallInvariantFactorBound G + AddGroup.rank G < narkiewiczConstant G 1 := by
  let m := M + r
  have hm : 2 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  have hr4 : 4 ≤ r := by omega
  refine ⟨WangGroupF m r, inferInstance, inferInstance, ?_, rank_wangGroupF hr4 hm, ?_⟩
  · refine ⟨⟨0, (0, 0, (1 : ZMod (6 * m))), fun h0 ↦ ?_⟩⟩
    have h1 : (0 : ZMod (6 * m)) = 1 := congrArg (fun x : WangGroupF m r ↦ x.2.2) h0
    have : Fact (1 < 6 * m) := ⟨by omega⟩
    exact zero_ne_one h1
  · obtain ⟨hN1_ge, _⟩ := narkiewiczConstant_one_wangGroupF_ge (m := m) hr hm
    have hdstar := invariantFactorDavenportBound_wangGroupF (m := m) hr4 (by omega)
    have hd_small : smallInvariantFactorBound (WangGroupF m r) = (r + 11) * m - r := by
      have h1 := invariantFactorDavenportBound_eq_smallInvariantFactorBound_add_one (WangGroupF m r)
      omega
    rw [hd_small, rank_wangGroupF hr4 hm]
    have hle1 : r ≤ (r + 11) * m := by nlinarith
    have hle2 : r ≤ (r + 12) * m := by nlinarith
    have hmul : (r + 12) * m = (r + 11) * m + m := by ring
    omega

/-- Refutation of the Narkiewicz–Śliwa conjecture (`\label{cor:narkiewicz}`, part 2;
`\label{conj:narkiewicz-sliwa}`). -/
theorem not_narkiewiczSliwaConjecture : ¬ NarkiewiczSliwaConjecture := by
  rw [narkiewiczSliwaConjecture_def]
  intro hNS
  obtain ⟨G, _, _, _, hrk, hlt⟩ :=
    unbounded_narkiewiczConstant_sub_of_rank_ge_five (r := 5) le_rfl 0
  have h1 := (hNS G).trans (sum_invariantFactors_eq_smallInvariantFactorBound_add_rank G)
  omega

/-- Fixed-rank refutation of the Narkiewicz–Śliwa equality (`\label{cor:narkiewicz}`):
for every integer $r \ge 5$, there exists a nontrivial finite abelian group $G$ of rank $r$
with $\mathsf{N}_1(G) \ne \sum_{i=1}^r n_i$. -/
theorem exists_rank_eq_and_narkiewiczConstant_one_ne_sum {r : ℕ} (hr : 5 ≤ r) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G),
      AddGroup.rank G = r ∧ narkiewiczConstant G 1 ≠ (invariantFactors G).sum := by
  obtain ⟨G, instG, finG, ntG, hrk, hgt⟩ :=
    unbounded_narkiewiczConstant_sub_of_rank_ge_five hr 0
  refine ⟨G, instG, finG, ntG, hrk, fun heq ↦ ?_⟩
  have hsum := heq.trans (sum_invariantFactors_eq_smallInvariantFactorBound_add_rank G)
  omega

/-! ### 2. Section 5: Prime-product cyclic sequence and refutation of Girard's conjecture -/

private lemma sum_sub_one_le_prod_sub_one {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℕ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    ∑ i ∈ s, (f i - 1) ≤ (∏ i ∈ s, f i) - 1 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hs1 : ∀ i ∈ s, 1 ≤ f i := fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hih := ih hs1
    have hprod_pos : 1 ≤ ∏ i ∈ s, f i := Finset.one_le_prod hs1
    have hquad : (f a - 1) + ((∏ i ∈ s, f i) - 1) ≤ f a * (∏ i ∈ s, f i) - 1 := by
      zify [ha1, hprod_pos, show 1 ≤ f a * ∏ i ∈ s, f i by nlinarith]
      nlinarith
    omega

private lemma prime_product_sequence (d : ℕ) (hd : 1 ≤ d) :
    let p : Fin d → ℕ := fun i ↦ Nat.nth Nat.Prime i.1
    let m : ℕ := ∏ i : Fin d, p i
    let ℓ : ℕ := ∑ i : Fin d, (p i - 1)
    let κ : ℝ := ∑ i : Fin d, (1 - 1 / (p i : ℝ))
    2 ≤ m ∧ d ≤ ℓ ∧ ℓ ≤ m - 1 ∧ (d : ℝ) / 2 ≤ κ ∧
      ∃ R : Multiset (ZMod m),
        IsZeroSumFreeSeq R ∧ R.card = ℓ ∧ crossNumber R = κ := by
  intro p m ℓ κ
  have hp_prime : ∀ i : Fin d, (p i).Prime := fun i ↦
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1
  have hp_two : ∀ i : Fin d, 2 ≤ p i := fun i ↦ (hp_prime i).two_le
  have hp_inj : Function.Injective p := fun i j hij ↦
    Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime hij)
  have hu_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hm_ge2 : 2 ≤ m := by
    calc 2 ≤ p ⟨0, hd⟩ := hp_two ⟨0, hd⟩
      _ ≤ ∏ i : Fin d, p i :=
        Finset.single_le_prod (fun i _ ↦ by have := hp_two i; omega) (Finset.mem_univ _)
  have hell_ge : d ≤ ℓ := by
    calc d = ∑ _i : Fin d, 1 := by simp
      _ ≤ ∑ i : Fin d, (p i - 1) :=
        Finset.sum_le_sum fun i _ ↦ by have := hp_two i; omega
  have hell_le : ℓ ≤ m - 1 :=
    sum_sub_one_le_prod_sub_one Finset.univ hu_ne p (fun i _ ↦ by have := hp_two i; omega)
  have hκ_ge : (d : ℝ) / 2 ≤ κ := by
    have hterm : ∀ i : Fin d, (1 / 2 : ℝ) ≤ 1 - 1 / (p i : ℝ) := fun i ↦ by
      have hpR : (2 : ℝ) ≤ (p i : ℝ) := by exact_mod_cast hp_two i
      have hp_pos : (0 : ℝ) < (p i : ℝ) := by linarith
      have hdiv : 1 / (p i : ℝ) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two hpR
      linarith
    calc (d : ℝ) / 2 = ∑ _i : Fin d, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ κ := Finset.sum_le_sum fun i _ ↦ hterm i
  refine ⟨hm_ge2, hell_ge, hell_le, hκ_ge, ?_⟩
  have hm_ne : m ≠ 0 := by omega
  have : NeZero m := ⟨hm_ne⟩
  let x : Fin d → ZMod m := fun i ↦ ((m / p i : ℕ) : ZMod m)
  have hp_dvd_m : ∀ i : Fin d, p i ∣ m := fun i ↦
    Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  have hx_ord : ∀ i : Fin d, addOrderOf (x i) = p i := fun i ↦ by
    dsimp [x]
    rw [ZMod.addOrderOf_coe _ hm_ne]
    have hmul : (m / p i) * p i = m := Nat.div_mul_cancel (hp_dvd_m i)
    have hgcd : m.gcd (m / p i) = m / p i :=
      Nat.gcd_eq_right ⟨p i, hmul.symm⟩
    rw [hgcd]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
    have hpos : 0 < m / p i := Nat.div_pos (Nat.le_of_dvd hm_pos (hp_dvd_m i)) (hp_prime i).pos
    exact Nat.div_eq_of_eq_mul_right hpos hmul.symm
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    have hord := congrArg addOrderOf hij
    rw [hx_ord i, hx_ord j] at hord
    exact hp_inj hord
  let R : Multiset (ZMod m) := ∑ i : Fin d, Multiset.replicate (p i - 1) (x i)
  have hR_card : R.card = ℓ := by
    simp [R, ℓ, Multiset.card_sum]
  have hR_cross : crossNumber R = κ := by
    have hsum_cross : ∀ s : Finset (Fin d),
        crossNumber (∑ i ∈ s, Multiset.replicate (p i - 1) (x i)) =
          ∑ i ∈ s, (1 - 1 / (p i : ℝ)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [crossNumber_def]
      | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, crossNumber_add, ih]
          congr 1
          simp only [crossNumber_def, Multiset.map_replicate, Multiset.sum_replicate,
            nsmul_eq_mul, hx_ord]
          have hp1 : 1 ≤ p i := by have := hp_two i; omega
          have hpR : (p i : ℝ) ≠ 0 := by exact_mod_cast (hp_prime i).ne_zero
          rw [Nat.cast_sub hp1, Nat.cast_one]
          field_simp [hpR]
    exact hsum_cross Finset.univ
  have hR_free : IsZeroSumFreeSeq R := by
    rw [isZeroSumFreeSeq_def]
    intro T hTR hTne hTsum
    let c : Fin d → ℕ := fun i ↦ T.count (x i)
    have hc_le : ∀ i : Fin d, c i ≤ p i - 1 := fun i ↦ by
      dsimp only [c]
      have hle := Multiset.count_le_of_le (x i) hTR
      have hRcnt : R.count (x i) = p i - 1 := by
        simp only [R, Multiset.count_sum', Multiset.count_replicate]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have hne : x j ≠ x i := fun h ↦ hji (hx_inj h)
          simp [hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      omega
    have hT_eq : T = ∑ i : Fin d, Multiset.replicate (c i) (x i) := by
      ext z
      rw [Multiset.count_sum']
      by_cases hz : ∃ i : Fin d, x i = z
      · obtain ⟨i₀, rfl⟩ := hz
        rw [Finset.sum_eq_single i₀]
        · simp [c]
        · intro j _ hji
          have hne : x j ≠ x i₀ := fun h ↦ hji (hx_inj h)
          simp [Multiset.count_replicate, hne]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      · have hT0 : T.count z = 0 := by
          have hR0 : R.count z = 0 := by
            simp only [R, Multiset.count_sum', Multiset.count_replicate]
            exact Finset.sum_eq_zero fun j _ ↦ by
              have hne : x j ≠ z := fun h ↦ hz ⟨j, h⟩
              simp [hne]
          have := Multiset.count_le_of_le z hTR
          omega
        rw [hT0]
        symm
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hne : x j ≠ z := fun h ↦ hz ⟨j, h⟩
          simp [Multiset.count_replicate, hne]
    have hsum_eq : ∑ i : Fin d, c i • x i = 0 := by
      have h1 := congrArg Multiset.sum hT_eq
      simp only [Multiset.sum_sum, Multiset.sum_replicate] at h1
      exact h1.symm.trans hTsum
    have hc_zero : ∀ j : Fin d, c j = 0 := fun j ↦ by
      let Mj : ℕ := ∏ i ∈ Finset.univ.erase j, p i
      have hmul0 : Mj • ∑ i : Fin d, c i • x i = 0 := by rw [hsum_eq, smul_zero]
      rw [Finset.smul_sum] at hmul0
      have hsingle : ∑ i : Fin d, Mj • (c i • x i) = (Mj * c j) • x j := by
        rw [Finset.sum_eq_single j]
        · rw [mul_nsmul, smul_comm]
        · intro i _ hij
          have hp_dvd_Mj : p i ∣ Mj :=
            Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
          have hxi0 : Mj • x i = 0 := by
            rw [← hx_ord i] at hp_dvd_Mj
            exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hp_dvd_Mj
          rw [smul_comm Mj (c i), hxi0, smul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsingle] at hmul0
      have hdvd_prod : p j ∣ Mj * c j := by
        rw [← hx_ord j]
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmul0
      have hnot_dvd : ¬ p j ∣ Mj := by
        have haux : ∀ s : Finset (Fin d), j ∉ s → ¬ p j ∣ ∏ i ∈ s, p i := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => intro _; exact (hp_prime j).not_dvd_one
          | @insert i s hi ih =>
              intro hj_not
              rw [Finset.prod_insert hi, (hp_prime j).dvd_mul]
              rintro (hpji | hpjs)
              · have heq : p j = p i :=
                  (Nat.prime_dvd_prime_iff_eq (hp_prime j) (hp_prime i)).mp hpji
                rw [hp_inj heq] at hj_not
                exact hj_not (Finset.mem_insert_self i s)
              · exact ih (fun hjs ↦ hj_not (Finset.mem_insert_of_mem hjs)) hpjs
        exact haux (Finset.univ.erase j) (Finset.notMem_erase j _)
      have hp_dvd_cj : p j ∣ c j := ((hp_prime j).dvd_mul.mp hdvd_prod).resolve_left hnot_dvd
      have hcj_le := hc_le j
      have hpj_pos : 0 < p j := (hp_prime j).pos
      by_contra hcj_ne
      have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hcj_ne) hp_dvd_cj
      omega
    apply hTne
    rw [hT_eq]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hc_zero j]
  exact ⟨R, hR_free, hR_card, hR_cross⟩

private def wangGroupFSplitEquiv (m r : ℕ) (hr : 6 ≤ r) :
    WangGroupF m r ≃+ WangGroupF m (r - 1) × ZMod m :=
  have hsub : (r - 1 - 4) + 1 = r - 4 := by omega
  let e1 := (splitSumPiAddEquiv (M := ZMod m) hsub).symm.prodCongr (AddEquiv.refl _)
  let e2 :
      ((Fin (r - 1 - 4) → ZMod m) × (Fin 1 → ZMod m)) ×
        ((Fin 3 → ZMod (3 * m)) × ZMod (6 * m)) ≃+
      WangGroupF m (r - 1) × ZMod m :=
    { toFun := fun x ↦ ((x.1.1, x.2), x.1.2 0)
      invFun := fun y ↦ ((y.1.1, fun _ ↦ y.2), y.1.2)
      left_inv := fun x ↦ by
        ext <;> simp [Fin.eq_zero]
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  e1.trans e2

private lemma le_map_exists {α β : Type*} (f : α → β) (U : Multiset β) (S : Multiset α)
    (h : U ≤ S.map f) : ∃ U' : Multiset α, U' ≤ S ∧ U'.map f = U := by
  classical
  induction U using Multiset.induction_on generalizing S with
  | empty => exact ⟨0, Multiset.zero_le _, rfl⟩
  | @cons b U ih =>
      have hb_mem : b ∈ S.map f := Multiset.mem_of_le h (Multiset.mem_cons_self b U)
      obtain ⟨a, haS, rfl⟩ := Multiset.mem_map.mp hb_mem
      have hU_le : U ≤ (S.erase a).map f := by
        have h1 : f a ::ₘ U ≤ f a ::ₘ (S.erase a).map f := by
          rw [← Multiset.map_cons, Multiset.cons_erase haS]; exact h
        exact (Multiset.cons_le_cons_iff (f a)).mp h1
      obtain ⟨U', hU'S, hU'map⟩ := ih (S.erase a) hU_le
      refine ⟨a ::ₘ U', ?_, by rw [Multiset.map_cons, hU'map]⟩
      rw [← Multiset.cons_erase haS]
      exact (Multiset.cons_le_cons_iff a).mpr hU'S

private lemma exists_le_of_card_le {α : Type*} (S : Multiset α) {k : ℕ} (hk : k ≤ S.card) :
    ∃ V : Multiset α, V ≤ S ∧ V.card = k := by
  induction S using Multiset.induction_on generalizing k with
  | empty =>
      simp only [Multiset.card_zero, Nat.le_zero] at hk
      subst hk
      exact ⟨0, le_rfl, rfl⟩
  | @cons a S ih =>
      cases k with
      | zero => exact ⟨0, Multiset.zero_le _, rfl⟩
      | succ k =>
          simp only [Multiset.card_cons, Nat.succ_le_succ_iff] at hk
          obtain ⟨V, hVS, hVcard⟩ := ih hk
          exact ⟨a ::ₘ V, (Multiset.cons_le_cons_iff a).mpr hVS, by simp [hVcard]⟩

private lemma isZeroSumFreeSeq_inl_add_inr {H K : Type*} [AddCommGroup H] [AddCommGroup K]
    {V : Multiset H} {R : Multiset K} (hV : IsZeroSumFreeSeq V) (hR : IsZeroSumFreeSeq R) :
    IsZeroSumFreeSeq (V.map (AddMonoidHom.inl H K) + R.map (AddMonoidHom.inr H K)) := by
  classical
  have hsplit : ∀ (U : Multiset (H × K)) (A B : Multiset (H × K)),
      U ≤ A + B → ∃ U₁ U₂ : Multiset (H × K), U₁ ≤ A ∧ U₂ ≤ B ∧ U = U₁ + U₂ := by
    intro U
    induction U using Multiset.induction_on with
    | empty => intro A B _; exact ⟨0, 0, Multiset.zero_le _, Multiset.zero_le _, rfl⟩
    | @cons a U ih =>
        intro A B hle
        have ha_mem : a ∈ A + B := Multiset.mem_of_le hle (Multiset.mem_cons_self a U)
        rcases Multiset.mem_add.mp ha_mem with haA | haB
        · have hU_le : U ≤ A.erase a + B := by
            have h1 : a ::ₘ U ≤ a ::ₘ (A.erase a + B) := by
              rw [← Multiset.cons_add, Multiset.cons_erase haA]; exact hle
            exact (Multiset.cons_le_cons_iff a).mp h1
          obtain ⟨U₁, U₂, hU₁, hU₂, rfl⟩ := ih (A.erase a) B hU_le
          refine ⟨a ::ₘ U₁, U₂, ?_, hU₂, (Multiset.cons_add a U₁ U₂).symm⟩
          rw [← Multiset.cons_erase haA]
          exact (Multiset.cons_le_cons_iff a).mpr hU₁
        · have hU_le : U ≤ A + B.erase a := by
            have h1 : a ::ₘ U ≤ a ::ₘ (A + B.erase a) := by
              rw [← Multiset.add_cons, Multiset.cons_erase haB]; exact hle
            exact (Multiset.cons_le_cons_iff a).mp h1
          obtain ⟨U₁, U₂, hU₁, hU₂, rfl⟩ := ih A (B.erase a) hU_le
          refine ⟨U₁, a ::ₘ U₂, hU₁, ?_, (Multiset.add_cons a U₁ U₂).symm⟩
          rw [← Multiset.cons_erase haB]
          exact (Multiset.cons_le_cons_iff a).mpr hU₂
  rw [isZeroSumFreeSeq_def] at hV hR ⊢
  intro U hU hUne hUsum
  obtain ⟨U₁, U₂, hU₁, hU₂, rfl⟩ := hsplit U _ _ hU
  obtain ⟨V', hV', rfl⟩ := le_map_exists (AddMonoidHom.inl H K) U₁ V hU₁
  obtain ⟨R', hR', rfl⟩ := le_map_exists (AddMonoidHom.inr H K) U₂ R hU₂
  rw [Multiset.sum_add, ← AddMonoidHom.map_multiset_sum, ← AddMonoidHom.map_multiset_sum] at hUsum
  have h1 : V'.sum = 0 := by simpa using congrArg Prod.fst hUsum
  have h2 : R'.sum = 0 := by simpa using congrArg Prod.snd hUsum
  by_cases hV'0 : V' = 0
  · subst hV'0
    have hR'ne : R' ≠ 0 := fun h0 ↦ hUne (by simp [h0])
    exact hR R' hR' hR'ne h2
  · exact hV V' hV' hV'0 h1

private lemma crossNumber_inl_add_inr {H K : Type*} [AddCommGroup H] [AddCommGroup K]
    (V : Multiset H) (R : Multiset K) :
    crossNumber (V.map (AddMonoidHom.inl H K) + R.map (AddMonoidHom.inr H K)) =
      crossNumber V + crossNumber R := by
  rw [crossNumber_add,
    crossNumber_map_of_injective V (AddMonoidHom.inl H K) (fun _ _ h ↦ congrArg Prod.fst h),
    crossNumber_map_of_injective R (AddMonoidHom.inr H K) (fun _ _ h ↦ congrArg Prod.snd h)]

/-- Unbounded cross number at threshold $|S| = d^*(G)$ (`\label{thm:cross}`, part 1): for every
fixed integer $r \ge 6$ and every real number $M > 0$, there exist a nontrivial finite abelian
group $G$ of rank $r$ and a zero-sum-free sequence $S$ over $G$ with $|S| = d^*(G)$ and
$\mathsf{k}(S) > M$. -/
theorem exists_isZeroSumFreeSeq_card_eq_and_lt_crossNumber {r : ℕ} (hr : 6 ≤ r) (M : ℝ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G) (S : Multiset G),
      AddGroup.rank G = r ∧ IsZeroSumFreeSeq S ∧ S.card = smallInvariantFactorBound G ∧
        M < crossNumber S := by
  let d : ℕ := max 1 (Nat.floor (max 0 (2 * M)) + 1)
  have hd1 : 1 ≤ d := le_max_left _ _
  have hd_gt : 2 * M < (d : ℝ) := by
    have h1 : max 0 (2 * M) < (Nat.floor (max 0 (2 * M)) + 1 : ℕ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have h2 : ((Nat.floor (max 0 (2 * M)) + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.floor (max 0 (2 * M)) + 1)
    linarith [le_max_right (0 : ℝ) (2 * M)]
  obtain ⟨hm2, hell_ge, hell_le, hκ_ge, R, hR_free, hR_card, hR_cross⟩ :=
    prime_product_sequence d hd1
  let m : ℕ := ∏ i : Fin d, Nat.nth Nat.Prime i.1
  dsimp only [m] at hm2
  have hm_ne : m ≠ 0 := by omega
  have : NeZero m := ⟨hm_ne⟩
  have hr4 : 4 ≤ r := by omega
  have hr1_5 : 5 ≤ r - 1 := by omega
  have hr1_4 : 4 ≤ r - 1 := by omega
  let H := WangGroupF m (r - 1)
  have hexcessH : m ≤ davenportExcess (WangGroupF m (r - 1)) := by
    rw [davenportExcess_def]
    exact davenportExcess_wangGroupF hr1_5 (by omega)
  have hdstarH := invariantFactorDavenportBound_wangGroupF (m := m) hr1_4 (by omega)
  have hd_smallH : smallInvariantFactorBound (WangGroupF m (r - 1)) =
      (r - 1 + 11) * m - (r - 1) := by
    have h1 := invariantFactorDavenportBound_eq_smallInvariantFactorBound_add_one
      (WangGroupF m (r - 1))
    omega
  have hlt_D : smallInvariantFactorBound H + m < davenportConstant H := by
    dsimp only [H]
    rw [davenportExcess_def] at hexcessH
    have hle := invariantFactorDavenportBound_le_davenportConstant (WangGroupF m (r - 1))
    omega
  obtain ⟨T, hT_free, hT_card⟩ := lt_davenportConstant_iff_exists_isZeroSumFreeSeq.mp hlt_D
  dsimp only [H] at hT_card
  let k : ℕ := smallInvariantFactorBound (WangGroupF m (r - 1)) + m - 1 - R.card
  have hk_le : k ≤ T.card := by
    dsimp only [k]
    omega
  obtain ⟨V, hVT, hV_card⟩ := exists_le_of_card_le T hk_le
  have hV_free : IsZeroSumFreeSeq V := by
    rw [isZeroSumFreeSeq_def] at hT_free ⊢
    intro U hUV hUne hUsum
    exact hT_free U (hUV.trans hVT) hUne hUsum
  let Sprod : Multiset (H × ZMod m) :=
    V.map (AddMonoidHom.inl H (ZMod m)) + R.map (AddMonoidHom.inr H (ZMod m))
  have hSprod_free : IsZeroSumFreeSeq Sprod := isZeroSumFreeSeq_inl_add_inr hV_free hR_free
  have hSprod_card : Sprod.card = smallInvariantFactorBound (WangGroupF m (r - 1)) + m - 1 := by
    rw [Multiset.card_add, Multiset.card_map, Multiset.card_map, hV_card, hR_card]
    dsimp only [k] at *
    omega
  have hSprod_cross : M < crossNumber Sprod := by
    rw [crossNumber_inl_add_inr, hR_cross]
    linarith [crossNumber_nonneg V]
  let e := wangGroupFSplitEquiv m r hr
  let S : Multiset (WangGroupF m r) := Sprod.map e.symm
  have hS_free : IsZeroSumFreeSeq S := e.symm.isZeroSumFreeSeq_map_iff.mpr hSprod_free
  have hdstarG := invariantFactorDavenportBound_wangGroupF (m := m) hr4 (by omega)
  have hd_smallG : smallInvariantFactorBound (WangGroupF m r) =
      smallInvariantFactorBound (WangGroupF m (r - 1)) + m - 1 := by
    have h1 := invariantFactorDavenportBound_eq_smallInvariantFactorBound_add_one (WangGroupF m r)
    rw [hd_smallH]
    have hmul : (r + 11) * m = (r - 1 + 11) * m + m := by
      have : r + 11 = (r - 1 + 11) + 1 := by omega
      rw [this, add_mul, one_mul]
    have hle1 : r - 1 ≤ (r - 1 + 11) * m :=
      (by omega : r - 1 ≤ r - 1 + 11).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hle2 : r ≤ (r + 11) * m :=
      (by omega : r ≤ r + 11).trans (Nat.le_mul_of_pos_right _ (by omega))
    omega
  refine ⟨WangGroupF m r, inferInstance, inferInstance, ?_, S,
    rank_wangGroupF hr4 hm2, hS_free, ?_, ?_⟩
  · refine ⟨⟨0, (0, 0, (1 : ZMod (6 * m))), fun h0 ↦ ?_⟩⟩
    have h1 : (0 : ZMod (6 * m)) = 1 := congrArg (fun x : WangGroupF m r ↦ x.2.2) h0
    have : Fact (1 < 6 * m) := ⟨by omega⟩
    exact zero_ne_one h1
  · rw [Multiset.card_map, hSprod_card, hd_smallG]
  · rw [crossNumber_map_addEquiv]
    exact hSprod_cross

/-- Refutation of Girard's cross-number conjecture (`\label{thm:cross}`, part 2;
`\label{conj:girard}`). -/
theorem not_girardConjecture : ¬ GirardConjecture := by
  rw [girardConjecture_def]
  intro hGir
  obtain ⟨G, _, _, _, S, hrk, hS_free, hS_card, hS_cross⟩ :=
    exists_isZeroSumFreeSeq_card_eq_and_lt_crossNumber (r := 6) le_rfl 6
  have hle := (hGir G S hS_free (by omega)).trans_lt (sum_invariantFactors_sub_one_div_lt_rank G)
  rw [hrk] at hle
  norm_num at hle
  linarith

/-! ### 3. Threshold-free unboundedness (`\label{rem:cross-threshold}`) -/

/-- Threshold-free cross-number unboundedness (`\label{rem:cross-threshold}`, part 1): for every
fixed integer $r \ge 6$, every $L \in \mathbb{N}$, and every $M \in \mathbb{R}$, there exist a
nontrivial finite abelian group $G$ of rank $r$ and a zero-sum-free sequence $S$ over $G$ with
$|S| - d^*(G) > L$ and $\mathsf{k}(S) > M$. -/
theorem exists_isZeroSumFreeSeq_excess_gt_and_lt_crossNumber {r : ℕ} (hr : 6 ≤ r) (L : ℕ) (M : ℝ) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (_ : Nontrivial G) (S : Multiset G),
      AddGroup.rank G = r ∧ IsZeroSumFreeSeq S ∧
        L + smallInvariantFactorBound G < S.card ∧ M < crossNumber S := by
  let d : ℕ := max (L + 1) (Nat.floor (max 0 (2 * M)) + 1)
  have hd1 : 1 ≤ d := (by omega : 1 ≤ L + 1).trans (le_max_left _ _)
  have hd_L : L + 1 ≤ d := le_max_left _ _
  have hd_gt : 2 * M < (d : ℝ) := by
    have h1 : max 0 (2 * M) < (Nat.floor (max 0 (2 * M)) + 1 : ℕ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have h2 : ((Nat.floor (max 0 (2 * M)) + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_max_right (L + 1) (Nat.floor (max 0 (2 * M)) + 1)
    linarith [le_max_right (0 : ℝ) (2 * M)]
  obtain ⟨hm2, hell_ge, _, hκ_ge, R, hR_free, hR_card, hR_cross⟩ :=
    prime_product_sequence d hd1
  let m : ℕ := ∏ i : Fin d, Nat.nth Nat.Prime i.1
  dsimp only [m] at hm2
  have hm_ne : m ≠ 0 := by omega
  have : NeZero m := ⟨hm_ne⟩
  have hr4 : 4 ≤ r := by omega
  have hr1_5 : 5 ≤ r - 1 := by omega
  have hr1_4 : 4 ≤ r - 1 := by omega
  let H := WangGroupF m (r - 1)
  have hexcessH : m ≤ davenportExcess (WangGroupF m (r - 1)) := by
    rw [davenportExcess_def]
    exact davenportExcess_wangGroupF hr1_5 (by omega)
  have hdstarH := invariantFactorDavenportBound_wangGroupF (m := m) hr1_4 (by omega)
  have hd_smallH : smallInvariantFactorBound (WangGroupF m (r - 1)) =
      (r - 1 + 11) * m - (r - 1) := by
    have h1 := invariantFactorDavenportBound_eq_smallInvariantFactorBound_add_one
      (WangGroupF m (r - 1))
    omega
  have hlt_D : smallInvariantFactorBound H + m < davenportConstant H := by
    dsimp only [H]
    rw [davenportExcess_def] at hexcessH
    have hle := invariantFactorDavenportBound_le_davenportConstant (WangGroupF m (r - 1))
    omega
  obtain ⟨T, hT_free, hT_card⟩ := lt_davenportConstant_iff_exists_isZeroSumFreeSeq.mp hlt_D
  dsimp only [H] at hT_card
  let Sprod : Multiset (H × ZMod m) :=
    T.map (AddMonoidHom.inl H (ZMod m)) + R.map (AddMonoidHom.inr H (ZMod m))
  have hSprod_free : IsZeroSumFreeSeq Sprod := isZeroSumFreeSeq_inl_add_inr hT_free hR_free
  have hSprod_cross : M < crossNumber Sprod := by
    rw [crossNumber_inl_add_inr, hR_cross]
    linarith [crossNumber_nonneg T]
  let e := wangGroupFSplitEquiv m r hr
  let S : Multiset (WangGroupF m r) := Sprod.map e.symm
  have hS_free : IsZeroSumFreeSeq S := e.symm.isZeroSumFreeSeq_map_iff.mpr hSprod_free
  have hdstarG := invariantFactorDavenportBound_wangGroupF (m := m) hr4 (by omega)
  have hd_smallG : smallInvariantFactorBound (WangGroupF m r) =
      smallInvariantFactorBound (WangGroupF m (r - 1)) + m - 1 := by
    have h1 := invariantFactorDavenportBound_eq_smallInvariantFactorBound_add_one (WangGroupF m r)
    rw [hd_smallH]
    have hmul : (r + 11) * m = (r - 1 + 11) * m + m := by
      have : r + 11 = (r - 1 + 11) + 1 := by omega
      rw [this, add_mul, one_mul]
    have hle1 : r - 1 ≤ (r - 1 + 11) * m :=
      (by omega : r - 1 ≤ r - 1 + 11).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hle2 : r ≤ (r + 11) * m :=
      (by omega : r ≤ r + 11).trans (Nat.le_mul_of_pos_right _ (by omega))
    omega
  refine ⟨WangGroupF m r, inferInstance, inferInstance, ?_, S,
    rank_wangGroupF hr4 hm2, hS_free, ?_, ?_⟩
  · refine ⟨⟨0, (0, 0, (1 : ZMod (6 * m))), fun h0 ↦ ?_⟩⟩
    have h1 : (0 : ZMod (6 * m)) = 1 := congrArg (fun x : WangGroupF m r ↦ x.2.2) h0
    have : Fact (1 < 6 * m) := ⟨by omega⟩
    exact zero_ne_one h1
  · rw [Multiset.card_map, Multiset.card_add, Multiset.card_map, Multiset.card_map,
      hT_card, hR_card, hd_smallG]
    omega
  · rw [crossNumber_map_addEquiv]
    exact hSprod_cross

/-- Impossibility of a threshold cross-number bound (`\label{rem:cross-threshold}`, part 2):
no functions $f, h : \mathbb{N} \to \mathbb{R}$ ensure $\mathsf{k}(S) \le h(r(G))$ for every
nontrivial finite abelian group $G$ and every zero-sum-free sequence $S$ satisfying
$|S| \ge d^*(G) + f(r(G))$. -/
theorem not_exists_crossNumber_threshold_bound :
    ¬ ∃ f h : ℕ → ℝ,
      ∀ (G : Type) [AddCommGroup G] [Finite G] [Nontrivial G] (S : Multiset G),
        IsZeroSumFreeSeq S →
        (smallInvariantFactorBound G : ℝ) + f (AddGroup.rank G) ≤ (S.card : ℝ) →
        crossNumber S ≤ h (AddGroup.rank G) := by
  rintro ⟨f, h, hbound⟩
  let L : ℕ := Nat.floor (max 0 (f 6)) + 1
  obtain ⟨G, _, _, _, S, hrk, hS_free, hS_card, hS_cross⟩ :=
    exists_isZeroSumFreeSeq_excess_gt_and_lt_crossNumber (r := 6) le_rfl L (h 6)
  have hf_le : f 6 ≤ (L : ℝ) := by
    have h1 : max 0 (f 6) < (L : ℝ) := by
      dsimp [L]; push_cast; exact Nat.lt_floor_add_one _
    linarith [le_max_right (0 : ℝ) (f 6)]
  have hcard_ge : (smallInvariantFactorBound G : ℝ) + f (AddGroup.rank G) ≤ (S.card : ℝ) := by
    rw [hrk]
    have hcardR : (L : ℝ) + (smallInvariantFactorBound G : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast hS_card.le
    linarith
  have hle := hbound G S hS_free hcard_ge
  rw [hrk] at hle
  linarith

end Papers.arxiv_2609_29878

end
