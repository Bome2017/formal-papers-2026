module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_16323.OddCaseTuples

/-!
# Odd-Arity Disproof of Ramaekers's Conjecture ($n \ge 5$ Odd)

This module completes the formalization of Section 4.1 of Jeremy Tan, *A Lean
formalisation of the disproof of Ramaekers's conjecture* (`arXiv:2610.16323v1`), proving Theorem
1.13 of Hölzl, Kleine, and Stephan (2025): for every odd integer $n \ge 5$ and every finite set
$F \subseteq \mathbb{N}$ disjoint from $\{0, 1, 2, 5, 10\}$, the factor-free set
`DiophantineQuality.factorFreeTuples F n` has set quality at least $5 / 3$, refuting
`DiophantineQuality.RamaekersConjecture n` for all odd $n \ge 5$.

## Main declarations

* `Papers.arxiv_2610_16323.OddCase.strongSSC_tup`,
  `Papers.arxiv_2610_16323.OddCase.tup_mem_factorFreeTuples`: strong subsum property via tail
  subsum-block contraction onto `vwTup` and membership in
  `DiophantineQuality.factorFreeTuples F (n + 5)`.
* `Papers.arxiv_2610_16323.OddCase.pellST`, `Papers.arxiv_2610_16323.OddCase.pellS`,
  `Papers.arxiv_2610_16323.OddCase.pellT`, `Papers.arxiv_2610_16323.OddCase.pell_eq`:
  Pell-type sequence solving $(y s_k)^2 + 1 = (y^2 + 1) t_k^2$ so that $\mathrm{rad}(x_k^2 + 1)$
  drops to degree $1$ along $x_k = s_k y$.
* `Papers.arxiv_2610_16323.quality_factorFreeTuples_ge_of_odd_of_disjoint`,
  `Papers.arxiv_2610_16323.not_ramaekersConjecture_of_odd`: main odd-arity quality bound
  $5 / 3 \le \mathrm{quality}(U(F, n))$ and disproof of Ramaekers's conjecture for odd $n \ge 5$.

## Source correspondence

* Section 4 and Subsection 4.1 (`\label{disproof}`, lines 469–510 of
  `main.tex`, `arXiv:2610.16323v1`):
  * Lemma `OddCase.strongSSC_tup` (lines 469–486):
    `Papers.arxiv_2610_16323.OddCase.strongSSC_tup`,
    `Papers.arxiv_2610_16323.OddCase.tup_mem_factorFreeTuples`.
  * Pell evaluation sequence (lines 488–493): `Papers.arxiv_2610_16323.OddCase.pellST`,
    `Papers.arxiv_2610_16323.OddCase.pellS`, `Papers.arxiv_2610_16323.OddCase.pellT`,
    `Papers.arxiv_2610_16323.OddCase.pell_eq`.
  * Theorem `quality_factorFreeTuples_ge_of_odd_of_disjoint` (lines 495–505):
    `Papers.arxiv_2610_16323.quality_factorFreeTuples_ge_of_odd_of_disjoint`,
    `Papers.arxiv_2610_16323.not_ramaekersConjecture_of_odd`.

## Formalization Notes

None.
-/

public section

open DiophantineQuality UniqueFactorizationMonoid

namespace Papers.arxiv_2610_16323

namespace OddCase

/-! ### 1. Strong Subsum Property (`OddCase.strongSSC_tup`) -/

private lemma twenty_one_mul_pow_four_le_sub_one_pow_five {a : ℤ} (ha : 30 ≤ a) :
    21 * a ^ 4 ≤ (a - 1) ^ 5 := by
  set t : ℤ := a - 30
  have ht : 0 ≤ t := by omega
  have ha1_eq : a - 1 = t + 29 := by omega
  have ha_eq : a = t + 30 := by omega
  rw [ha1_eq, ha_eq]
  have hdiff : (t + 29) ^ 5 - 21 * (t + 30) ^ 4 =
      t ^ 5 + 124 * t ^ 4 + 5890 * t ^ 3 + 130490 * t ^ 2 + 1268405 * t + 3501149 := by ring
  have hpos : 0 ≤ t ^ 5 + 124 * t ^ 4 + 5890 * t ^ 3 + 130490 * t ^ 2 + 1268405 * t + 3501149 := by
    positivity
  linarith

private lemma ten_mul_sq_add_one_sq_le_twenty_mul_pow_four {x : ℤ} (hx : 3 ≤ |x|) :
    10 * (x ^ 2 + 1) ^ 2 ≤ 20 * |x| ^ 4 := by
  have hx2 : 9 ≤ x ^ 2 := by
    have h := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 3) hx
    simpa [sq] using h
  have h4 : |x| ^ 4 = x ^ 4 := by
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [hsq]
      _ = x ^ 4 := by ring
  rw [h4]
  have hident : 20 * x ^ 4 - 10 * (x ^ 2 + 1) ^ 2 = 10 * ((x ^ 2 - 1) ^ 2 - 2) := by ring
  nlinarith

private lemma abs_le_abs_signed_sum_pos {u A B C M4 : ℤ} (hu : 1530 ≤ u) (hM4 : u ≤ M4)
    (hABC : A + B + C = 8) (hA : 21 * M4 ≤ A) (hB_lo : 10 * M4 ≤ B) (hB_hi : B ≤ 20 * M4)
    (hC : C ≤ -21 * M4) (b : Fin 3 → SignType) (hnot : ¬(b 0 = b 1 ∧ b 1 = b 2)) :
    u ≤ ((b 0 : ℤ) * A + (b 1 : ℤ) * B + (b 2 : ℤ) * C).natAbs := by
  have h1530_M4 : 1530 ≤ M4 := le_trans hu hM4
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2
  all_goals simp only [hb0, hb1, hb2, not_true_eq_false, and_self] at hnot
  all_goals
    simp only [SignType.neg_eq_neg_one, SignType.zero_eq_zero, SignType.pos_eq_one,
      SignType.coe_neg_one, SignType.coe_zero, SignType.coe_one]
    omega

private lemma abs_le_abs_signed_sum_neg {u A B C M4 : ℤ} (hu : 1530 ≤ u) (hM4 : u ≤ M4)
    (hABC : A + B + C = 8) (hA : A ≤ -21 * M4) (hB_lo : 10 * M4 ≤ B) (hB_hi : B ≤ 20 * M4)
    (hC : 21 * M4 ≤ C) (b : Fin 3 → SignType) (hnot : ¬(b 0 = b 1 ∧ b 1 = b 2)) :
    u ≤ ((b 0 : ℤ) * A + (b 1 : ℤ) * B + (b 2 : ℤ) * C).natAbs := by
  have h1530_M4 : 1530 ≤ M4 := le_trans hu hM4
  cases hb0 : b 0 <;> cases hb1 : b 1 <;> cases hb2 : b 2
  all_goals simp only [hb0, hb1, hb2, not_true_eq_false, and_self] at hnot
  all_goals
    simp only [SignType.neg_eq_neg_one, SignType.zero_eq_zero, SignType.pos_eq_one,
      SignType.coe_neg_one, SignType.coe_zero, SignType.coe_one]
    omega

private lemma sum_le_prod_of_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 2 ≤ f i) : ∑ i ∈ s, f i ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have ha2 : 2 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht_le : ∑ i ∈ t, f i ≤ ∏ i ∈ t, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rcases t.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have hb2 : 2 ≤ f b := hf b (Finset.mem_insert_of_mem hb)
      have hprod2 : 2 ≤ ∏ i ∈ t, f i := by
        rw [← Finset.mul_prod_erase t f hb]
        have herase : 1 ≤ ∏ i ∈ t.erase b, f i :=
          Finset.one_le_prod fun i hi ↦ le_trans (by decide : 1 ≤ 2)
            (hf i (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hi)))
        nlinarith
      nlinarith

private lemma sum_head_lt_Y (n : ℕ) (F : Finset ℕ) :
    (∑ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i) + (VW n F).v + (VW n F).w < Y n F := by
  rw [Y_def]
  set P := ∏ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i
  have hsum_le_P : ∑ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i ≤ P :=
    sum_le_prod_of_two_le _ _ fun i _ ↦ le_trans (by decide : 2 ≤ 11) (eleven_le_primeChain F i)
  have hP1 : 1 ≤ P := Finset.one_le_prod fun i _ ↦ primeChain_pos _ i
  have hF1 : 1 ≤ (F.erase 0).prod id :=
    Finset.one_le_prod fun f hf ↦ Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hf)
  have hv := nine_le_v n F
  have hw := seventeen_le_w n F
  have h10F : 10 ≤ 10 * (F.erase 0).prod id := by omega
  have hFP : 10 * P ≤ 10 * (F.erase 0).prod id * P := Nat.mul_le_mul_right P h10F
  have hFPv : 10 * P * (VW n F).v ≤ 10 * (F.erase 0).prod id * P * (VW n F).v :=
    Nat.mul_le_mul_right _ hFP
  have hFPvw : 10 * P * (VW n F).v * (VW n F).w ≤
      10 * (F.erase 0).prod id * P * (VW n F).v * (VW n F).w :=
    Nat.mul_le_mul_right _ hFPv
  have hPv : P ≤ P * (VW n F).v := by nlinarith
  have hPvw : P * (VW n F).v ≤ P * (VW n F).v * (VW n F).w := by nlinarith
  nlinarith

private def congrVWPair {u₁ u₂ m : ℕ} (hu : u₁ = u₂) (P : VWPair u₁ m) : VWPair u₂ m where
  v := P.v
  w := P.w
  eq_add := hu ▸ P.eq_add
  m_lt_v := P.m_lt_v
  w_odd := P.w_odd
  not_dvd := P.not_dvd

/-- Whenever `Y n F ≤ |x|`, the $(n + 5)$-tuple `tup n F x` satisfies the strong subsum condition.
-/
theorem strongSSC_tup {n : ℕ} {F : Finset ℕ} {x : ℤ} (hx : (Y n F : ℤ) ≤ |x|) :
    StrongSSC (tup n F x) := by
  let head : Fin (n + 2) → ℤ :=
    Fin.addCases (fun j : Fin n ↦ (primeChain (max 8 (F.sup id)) j.1 : ℤ))
      ![(VW n F).v, -((VW n F).w : ℤ)]
  let tail : Fin 3 → ℤ := ![(x - 1) ^ 5, 10 * (x ^ 2 + 1) ^ 2, -(x + 1) ^ 5]
  let e : Fin ((n + 2) + 3) ≃ Fin (n + 5) := finCongr (Nat.add_assoc n 2 3)
  have hcomp : tup n F x ∘ e = Fin.addCases head tail := by
    ext idx
    refine Fin.addCases (m := n + 2) (n := 3) (fun i ↦ ?_) (fun r ↦ ?_) idx
    · refine Fin.addCases (m := n) (n := 2) (fun j ↦ ?_) (fun s ↦ ?_) i
      · have hj : e (Fin.castAdd 3 (Fin.castAdd 2 j)) = Fin.castAdd 5 j := by
          ext
          rfl
        simp [Function.comp_apply, hj, head]
      · fin_cases s
        · have h0 : e (Fin.castAdd 3 (Fin.natAdd n (0 : Fin 2))) = Fin.natAdd n 0 := by
            ext
            simp [e]
          simp [Function.comp_apply, h0, head]
        · have h1 : e (Fin.castAdd 3 (Fin.natAdd n (1 : Fin 2))) = Fin.natAdd n 1 := by
            ext
            simp [e]
          simp [Function.comp_apply, h1, head]
    · fin_cases r
      · have h2 : e (Fin.natAdd (n + 2) (0 : Fin 3)) = Fin.natAdd n 2 := by
          ext
          simp [e]
        simp [Function.comp_apply, h2, tail]
      · have h3 : e (Fin.natAdd (n + 2) (1 : Fin 3)) = Fin.natAdd n 3 := by
          ext
          simp [e]
        simp [Function.comp_apply, h3, tail]
      · have h4 : e (Fin.natAdd (n + 2) (2 : Fin 3)) = Fin.natAdd n 4 := by
          ext
          simp [e]
        simp [Function.comp_apply, h4, tail]
  have hhead_sum : ∑ i : Fin (n + 2), (head i).natAbs =
      (∑ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i) + (VW n F).v + (VW n F).w := by
    rw [Fin.sum_univ_add, Fin.sum_univ_two]
    simp only [head, Fin.addCases_left, Fin.addCases_right, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.natAbs_natCast, Int.natAbs_neg]
    rw [Fin.sum_univ_eq_sum_range (primeChain (max 8 (F.sup id))) n, add_assoc]
  have hx1530 : (1530 : ℤ) ≤ |x| := le_trans (by exact_mod_cast le_Y n F) hx
  have htail_dom : ∀ b : Fin 3 → SignType, (¬∃ d, ∀ j, b j = d) →
      |x| ≤ ((∑ j : Fin 3, (b j : ℤ) * tail j).natAbs : ℤ) := by
    intro b hnb
    have hnot_all : ¬(b 0 = b 1 ∧ b 1 = b 2) := by
      rintro ⟨h01, h12⟩
      refine hnb ⟨b 0, fun j ↦ ?_⟩
      fin_cases j
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    set A : ℤ := (x - 1) ^ 5
    set B : ℤ := 10 * (x ^ 2 + 1) ^ 2
    set C : ℤ := -(x + 1) ^ 5
    set M4 : ℤ := |x| ^ 4
    have hABC : A + B + C = 8 := by simp only [A, B, C]; ring
    have hM4_ge : |x| ≤ M4 := by
      have h1 : 1 ≤ |x| ^ 3 := one_le_pow₀ (by omega : (1 : ℤ) ≤ |x|)
      calc |x| = |x| * 1 := (mul_one _).symm
        _ ≤ |x| * |x| ^ 3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
        _ = M4 := by simp [M4]; ring
    have hB_lo : 10 * M4 ≤ B := by
      have h4 : M4 = x ^ 4 := by
        have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = (x ^ 2) ^ 2 := by rw [hsq]
          _ = x ^ 4 := by ring
      have hxp : 0 ≤ 2 * x ^ 2 + 1 := by positivity
      have hexp : (x ^ 2 + 1) ^ 2 = x ^ 4 + (2 * x ^ 2 + 1) := by ring
      simp only [B]
      linarith
    have hB_hi : B ≤ 20 * M4 := ten_mul_sq_add_one_sq_le_twenty_mul_pow_four (by omega)
    rw [Fin.sum_univ_three]
    change |x| ≤ (((b 0 : ℤ) * A + (b 1 : ℤ) * B + (b 2 : ℤ) * C).natAbs : ℤ)
    rcases le_or_gt 0 x with hx_nonneg | hx_neg
    · have hax : |x| = x := abs_of_nonneg hx_nonneg
      have hA_ge : 21 * M4 ≤ A := by
        have h := twenty_one_mul_pow_four_le_sub_one_pow_five (a := x) (by omega)
        simpa [M4, hax, A] using h
      have hC_le : C ≤ -21 * M4 := by linarith
      exact abs_le_abs_signed_sum_pos hx1530 hM4_ge hABC hA_ge hB_lo hB_hi hC_le b hnot_all
    · have hax : |x| = -x := abs_of_neg hx_neg
      have hC_ge : 21 * M4 ≤ C := by
        have h := twenty_one_mul_pow_four_le_sub_one_pow_five (a := -x) (by omega)
        have heq : (-x - 1) ^ 5 = -(x + 1) ^ 5 := by ring
        simpa [M4, hax, C, heq] using h
      have hA_le : A ≤ -21 * M4 := by linarith
      exact abs_le_abs_signed_sum_neg hx1530 hM4_ge hABC hA_le hB_lo hB_hi hC_ge b hnot_all
  have hblock : IsSubsumBlock (Fin.addCases head tail)
      (Finset.univ.map (Fin.natAddEmb (n + 2))) := by
    refine IsSubsumBlock.of_sum_natAbs_lt fun b hnb ↦ ?_
    have hlt_Y : ∑ i : Fin (n + 2), (head i).natAbs < Y n F := by
      rw [hhead_sum]
      exact sum_head_lt_Y n F
    have hY_le : Y n F ≤ (∑ j : Fin 3, (b j : ℤ) * tail j).natAbs :=
      Int.ofNat_le.mp (le_trans hx (htail_dom b hnb))
    exact lt_of_lt_of_le hlt_Y hY_le
  let Pvw : VWPair (8 + ∑ i ∈ Finset.range n, primeChain (max 8 (F.sup id)) i)
      (max (U n F) (F.sup id)) :=
    congrVWPair (U_def n F) (VW n F)
  let e' : Fin (n + 3) ≃ Fin ((n + 2) + 1) := (finCongr (Nat.add_assoc n 2 1)).symm
  have hsnoc : Fin.snoc head (∑ r : Fin 3, tail r) ∘ e' =
      vwTup n 8 (max 8 (F.sup id)) (max (U n F) (F.sup id)) Pvw := by
    have htail_sum : ∑ r : Fin 3, tail r = 8 := by
      rw [Fin.sum_univ_three]
      change (x - 1) ^ 5 + 10 * (x ^ 2 + 1) ^ 2 + -(x + 1) ^ 5 = 8
      ring
    rw [htail_sum]
    ext idx
    refine Fin.addCases (m := n) (n := 3) (fun j ↦ ?_) (fun r ↦ ?_) idx
    · have hj : e' (Fin.castAdd 3 j) = (Fin.castAdd 2 j).castSucc := by
        ext
        rfl
      rw [Function.comp_apply, hj, Fin.snoc_castSucc, vwTup_castAdd]
      simp [head]
    · obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by
        rcases r with ⟨_ | _ | _ | r, hr⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · omega
      · have h0 : e' (Fin.natAdd n 0) = (Fin.natAdd n (0 : Fin 2)).castSucc := by
          ext
          simp [e']
        rw [Function.comp_apply, h0, Fin.snoc_castSucc, vwTup_natAdd_zero]
        simp [head, Pvw, congrVWPair]
      · have h1 : e' (Fin.natAdd n 1) = (Fin.natAdd n (1 : Fin 2)).castSucc := by
          ext
          simp [e']
        rw [Function.comp_apply, h1, Fin.snoc_castSucc, vwTup_natAdd_one]
        simp [head, Pvw, congrVWPair]
      · have h2 : e' (Fin.natAdd n 2) = Fin.last (n + 2) := by
          ext
          simp [e']
        rw [Function.comp_apply, h2, Fin.snoc_last, vwTup_natAdd_two]
        simp
  rw [← strongSSC_comp_equiv_iff e, hcomp]
  apply strongSSC_addCases_of_isSubsumBlock hblock
  rw [← strongSSC_comp_equiv_iff e', hsnoc]
  exact strongSSC_vwTup (by decide) (le_max_left 8 _)
    (le_trans (U_def n F).symm.le (le_max_left (U n F) (F.sup id))) Pvw

/-- Whenever `n` is even, `F` is disjoint from `{0, 1, 2, 5, 10}`, and `x` is a nonzero multiple
of `Y n F`, the tuple `tup n F x` belongs to `factorFreeTuples F (n + 5)`. -/
theorem tup_mem_factorFreeTuples {n : ℕ} {F : Finset ℕ} {x : ℤ} (hn : Even n)
    (hF : Disjoint F {0, 1, 2, 5, 10}) (hx0 : x ≠ 0) (hdvd : (Y n F : ℤ) ∣ x) :
    tup n F x ∈ factorFreeTuples F (n + 5) := by
  have hx_le : (Y n F : ℤ) ≤ |x| := by
    have hdvd_nat : Y n F ∣ x.natAbs := Int.ofNat_dvd_left.mp hdvd
    have hle_nat : Y n F ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd_nat
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hle_nat
  exact mem_factorFreeTuples_iff.mpr
    ⟨sum_tup n F x, strongSSC_tup hx_le, pairwiseCoprime_tup hn hdvd,
      fun f hf i ↦ not_dvd_tup hF hdvd hf i⟩

/-! ### 2. Pell Evaluation Sequence -/

/-- Auxiliary Pell pair `(s_k, t_k)` solving `(y s_k)^2 + 1 = (y^2 + 1) t_k^2`. -/
def pellST (y : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let p := pellST y k
    ((2 * y ^ 2 + 1) * p.1 + (2 * y ^ 2 + 2) * p.2,
      2 * y ^ 2 * p.1 + (2 * y ^ 2 + 1) * p.2)

/-- First coordinate $s_k$ of the Pell-type sequence associated with parameter `y`. -/
def pellS (y k : ℕ) : ℕ :=
  (pellST y k).1

/-- Second coordinate $t_k$ of the Pell-type sequence associated with parameter `y`. -/
def pellT (y k : ℕ) : ℕ :=
  (pellST y k).2

@[simp]
theorem pellS_zero (y : ℕ) : pellS y 0 = 1 := by
  rfl

@[simp]
theorem pellT_zero (y : ℕ) : pellT y 0 = 1 := by
  rfl

@[simp]
theorem pellS_succ (y k : ℕ) :
    pellS y (k + 1) = (2 * y ^ 2 + 1) * pellS y k + (2 * y ^ 2 + 2) * pellT y k := by
  rfl

@[simp]
theorem pellT_succ (y k : ℕ) :
    pellT y (k + 1) = 2 * y ^ 2 * pellS y k + (2 * y ^ 2 + 1) * pellT y k := by
  rfl

/-- Pell-type identity $(y s_k)^2 + 1 = (y^2 + 1) t_k^2$ for all `y, k : ℕ`. -/
theorem pell_eq (y k : ℕ) : (y * pellS y k) ^ 2 + 1 = (y ^ 2 + 1) * pellT y k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ihZ : ((y : ℤ) * pellS y k) ^ 2 + 1 = ((y : ℤ) ^ 2 + 1) * (pellT y k : ℤ) ^ 2 := by
      exact_mod_cast ih
    have hstep : ((y : ℤ) * pellS y (k + 1)) ^ 2 + 1 =
        ((y : ℤ) ^ 2 + 1) * (pellT y (k + 1) : ℤ) ^ 2 := by
      simp only [pellS_succ, pellT_succ]
      push_cast
      linear_combination ihZ
    exact_mod_cast hstep

/-- Positivity $0 < t_k$ for all `y, k : ℕ`. -/
theorem pellT_pos (y k : ℕ) : 0 < pellT y k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pellT_succ]
    have h1 : 1 ≤ 2 * y ^ 2 + 1 := by omega
    nlinarith

/-- Comparison $t_k \le s_k$ for all `y, k : ℕ`. -/
theorem pellT_le_pellS (y k : ℕ) : pellT y k ≤ pellS y k := by
  induction k with
  | zero => simp
  | succ k _ =>
    rw [pellS_succ, pellT_succ]
    nlinarith

/-- Strict growth $k < s_k$ whenever `0 < y`. -/
theorem lt_pellS_of_pos {y : ℕ} (hy : 0 < y) (k : ℕ) : k < pellS y k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pellS_succ]
    have hy2 : 1 ≤ y ^ 2 := by nlinarith
    have ht : 1 ≤ pellT y k := pellT_pos y k
    nlinarith

end OddCase

/-! ### 3. Main Odd-Arity Quality Bound and Disproof of Ramaekers's Conjecture -/

/-- **Theorem 1.13 of Hölzl, Kleine, and Stephan (2025)**: for every odd integer $n \ge 5$ and
every finite set $F \subseteq \mathbb{N}$ disjoint from $\{0, 1, 2, 5, 10\}$, the set quality of
`factorFreeTuples F n` is at least $5 / 3$. -/
theorem quality_factorFreeTuples_ge_of_odd_of_disjoint {n : ℕ} {F : Finset ℕ}
    (hn_odd : Odd n) (hn5 : 5 ≤ n) (hF : Disjoint F {0, 1, 2, 5, 10}) :
    (5 / 3 : ENNReal) ≤ quality (factorFreeTuples F n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 5 := by
    obtain ⟨r, rfl⟩ := hn_odd
    exact ⟨r - 2, by omega⟩
  have hm_even : Even (2 * m) := ⟨m, by ring⟩
  set y : ℕ := OddCase.Y (2 * m) F
  have hy1530 : 1530 ≤ y := OddCase.le_Y (2 * m) F
  have hy_pos : 0 < y := by omega
  let xN : ℕ → ℕ := fun k ↦ OddCase.pellS y k * y
  let xZ : ℕ → ℤ := fun k ↦ (xN k : ℤ)
  let xR : ℕ → ℝ := fun k ↦ (xN k : ℝ)
  let seq : ℕ → Fin (2 * m + 5) → ℤ := fun k ↦ OddCase.tup (2 * m) F (xZ k)
  have hxR_tendsto : Filter.Tendsto xR Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun k : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    have hk : k ≤ xN k := by
      have hs := OddCase.lt_pellS_of_pos hy_pos k
      dsimp only [xN]
      nlinarith
    change (k : ℝ) ≤ ((xN k : ℕ) : ℝ)
    exact_mod_cast hk
  have hxZ_ge : ∀ k, (1530 : ℤ) ≤ xZ k := fun k ↦ by
    have hs : 1 ≤ OddCase.pellS y k :=
      le_trans (OddCase.pellT_pos y k) (OddCase.pellT_le_pellS y k)
    have hN : 1530 ≤ xN k := by dsimp only [xN]; nlinarith
    exact Int.ofNat_le.mpr hN
  have hmem : ∀ᶠ k in Filter.atTop, seq k ∈ factorFreeTuples F (2 * m + 5) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hx0 : xZ k ≠ 0 := by have := hxZ_ge k; omega
    have hdvd : (y : ℤ) ∣ xZ k := ⟨OddCase.pellS y k, by simp [xZ, xN, mul_comm]⟩
    exact OddCase.tup_mem_factorFreeTuples hm_even hF hx0 hdvd
  have hprod : ∀ᶠ k in Filter.atTop, 1 < (∏ i, seq k i).natAbs := by
    refine hmem.mono fun k hk ↦ ?_
    have hssc : SSC (seq k) := (mem_factorFreeTuples_iff.mp hk).2.1.ssc
    have hne : ∀ i, seq k i ≠ 0 := fun i ↦ hssc.entry_ne_zero (by omega) i
    set idx4 : Fin (2 * m + 5) := Fin.natAdd (2 * m) 4
    have h4_gt : 1 < (seq k idx4).natAbs := by
      have hx_ge := hxZ_ge k
      have hval : seq k idx4 = -(xZ k + 1) ^ 5 := OddCase.tup_natAdd_four (2 * m) F (xZ k)
      have hpos : (2 : ℤ) ≤ (xZ k + 1) ^ 5 := by
        calc (2 : ℤ) ≤ xZ k + 1 := by omega
          _ = (xZ k + 1) ^ 1 := (pow_one _).symm
          _ ≤ (xZ k + 1) ^ 5 := pow_le_pow_right₀ (by omega) (by decide)
      rw [hval, Int.natAbs_neg]
      have hnat : (((xZ k + 1) ^ 5).natAbs : ℤ) = (xZ k + 1) ^ 5 :=
        Int.natAbs_of_nonneg (by omega)
      omega
    have hprod_nat : (∏ i, seq k i).natAbs = ∏ i, (seq k i).natAbs := by
      have : ∀ (r : ℕ) (f : Fin r → ℤ), (∏ i, f i).natAbs = ∏ i, (f i).natAbs := by
        intro r f
        induction r with
        | zero => simp
        | succ r ih => rw [Fin.prod_univ_succ, Int.natAbs_mul, ih, Fin.prod_univ_succ]
      exact this _ _
    rw [hprod_nat, ← Finset.mul_prod_erase Finset.univ (fun i ↦ (seq k i).natAbs)
      (Finset.mem_univ idx4)]
    have herase : 1 ≤ ∏ i ∈ Finset.univ.erase idx4, (seq k i).natAbs :=
      Finset.one_le_prod fun i _ ↦ Int.natAbs_pos.mpr (hne i)
    nlinarith
  have hmax : ∀ᶠ k in Filter.atTop, xR k ^ (5 : ℝ) ≤ (maxAbs (seq k) : ℝ) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    set idx4 : Fin (2 * m + 5) := Fin.natAdd (2 * m) 4
    have hx_ge := hxZ_ge k
    have hle_max : (seq k idx4).natAbs ≤ maxAbs (seq k) := natAbs_le_maxAbs (seq k) idx4
    have hval : ((seq k idx4).natAbs : ℤ) = (xZ k + 1) ^ 5 := by
      rw [show seq k idx4 = -(xZ k + 1) ^ 5 from OddCase.tup_natAdd_four (2 * m) F (xZ k),
        Int.natAbs_neg]
      exact Int.natAbs_of_nonneg (pow_nonneg (by omega) 5)
    have hpow_le : xN k ^ 5 ≤ (seq k idx4).natAbs := by
      have hZ : ((xN k ^ 5 : ℕ) : ℤ) ≤ ((seq k idx4).natAbs : ℤ) := by
        rw [hval, Nat.cast_pow]
        change (xZ k) ^ 5 ≤ (xZ k + 1) ^ 5
        exact pow_le_pow_left₀ (by omega) (by omega) 5
      exact Int.ofNat_le.mp hZ
    have hN_le : xN k ^ 5 ≤ maxAbs (seq k) := le_trans hpow_le hle_max
    change ((xN k : ℝ) ^ 5) ≤ (maxAbs (seq k) : ℝ)
    exact_mod_cast hN_le
  set P_head : ℤ := (∏ j : Fin (2 * m), (primeChain (max 8 (F.sup id)) j.1 : ℤ)) *
    ((OddCase.VW (2 * m) F).v : ℤ) * (-((OddCase.VW (2 * m) F).w : ℤ))
  set K_const : ℤ := -10 * P_head * ((y : ℤ) ^ 2 + 1) ^ 2
  set C : ℝ := ((2 * radical K_const : ℤ) : ℝ)
  have hC_pos : 0 < C := by
    have hradK : 0 < radical K_const := Int.radical_pos K_const
    exact Int.cast_pos.mpr (by omega)
  have hrad : ∀ᶠ k in Filter.atTop,
      ((radical (∏ i, seq k i) : ℤ) : ℝ) ≤ C * xR k ^ (3 : ℝ) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hx_ge := hxZ_ge k
    have hpell : (xZ k) ^ 2 + 1 = ((y : ℤ) ^ 2 + 1) * (OddCase.pellT y k : ℤ) ^ 2 := by
      have hN := OddCase.pell_eq y k
      have hmul : y * OddCase.pellS y k = xN k := mul_comm _ _
      rw [hmul] at hN
      have hZ := congrArg (Nat.cast (R := ℤ)) hN
      push_cast at hZ
      exact hZ
    have hprod_eq : ∏ i, seq k i =
        K_const * (xZ k - 1) ^ 5 * (OddCase.pellT y k : ℤ) ^ 4 * (xZ k + 1) ^ 5 := by
      dsimp only [seq]
      rw [Fin.prod_univ_add, Fin.prod_univ_five]
      simp only [OddCase.tup_castAdd, OddCase.tup_natAdd_zero, OddCase.tup_natAdd_one,
        OddCase.tup_natAdd_two, OddCase.tup_natAdd_three, OddCase.tup_natAdd_four, hpell]
      simp only [K_const, P_head]
      ring
    have hrad_Z : radical (∏ i, seq k i) ≤ 2 * radical K_const * (xZ k) ^ 3 := by
      rw [hprod_eq]
      set A1 := (xZ k - 1) ^ 5
      set A2 := (OddCase.pellT y k : ℤ) ^ 4
      set A3 := (xZ k + 1) ^ 5
      have h1 := Int.radical_mul_le (K_const * A1 * A2) A3
      have h2 := Int.radical_mul_le (K_const * A1) A2
      have h3 := Int.radical_mul_le K_const A1
      have hrA1 : radical A1 ≤ xZ k := by
        dsimp only [A1]
        rw [Int.radical_pow_eq _ (by decide)]
        have hle := Int.radical_le_natAbs (show xZ k - 1 ≠ 0 by omega)
        have hn := Int.natAbs_of_nonneg (show 0 ≤ xZ k - 1 by omega)
        omega
      have hrA2 : radical A2 ≤ xZ k := by
        dsimp only [A2]
        rw [Int.radical_pow_eq _ (by decide)]
        have ht_pos : 0 < OddCase.pellT y k := OddCase.pellT_pos y k
        have hle := Int.radical_le_natAbs (show (OddCase.pellT y k : ℤ) ≠ 0 by omega)
        have hn : (OddCase.pellT y k : ℤ).natAbs = OddCase.pellT y k :=
          Int.natAbs_natCast _
        have ht_le_x : OddCase.pellT y k ≤ xN k := by
          have hts := OddCase.pellT_le_pellS y k
          dsimp only [xN]
          nlinarith
        have ht_le_Z : (OddCase.pellT y k : ℤ) ≤ xZ k := Int.ofNat_le.mpr ht_le_x
        omega
      have hrA3 : radical A3 ≤ 2 * xZ k := by
        dsimp only [A3]
        rw [Int.radical_pow_eq _ (by decide)]
        have hle := Int.radical_le_natAbs (show xZ k + 1 ≠ 0 by omega)
        have hn := Int.natAbs_of_nonneg (show 0 ≤ xZ k + 1 by omega)
        omega
      have hpK : 0 ≤ radical K_const := (Int.radical_pos K_const).le
      have hp1 : 0 ≤ radical A1 := (Int.radical_pos A1).le
      have hp2 : 0 ≤ radical A2 := (Int.radical_pos A2).le
      have hp3 : 0 ≤ radical A3 := (Int.radical_pos A3).le
      have hstep1 : radical (K_const * A1) ≤ radical K_const * xZ k :=
        le_trans h3 (mul_le_mul_of_nonneg_left hrA1 hpK)
      have hstep2 : radical (K_const * A1 * A2) ≤ radical K_const * xZ k * xZ k :=
        le_trans h2 (mul_le_mul hstep1 hrA2 hp2 (mul_nonneg hpK (by omega)))
      have hstep3 : radical (K_const * A1 * A2 * A3) ≤
          radical K_const * xZ k * xZ k * (2 * xZ k) :=
        le_trans h1 (mul_le_mul hstep2 hrA3 hp3
          (mul_nonneg (mul_nonneg hpK (by omega)) (by omega)))
      calc radical (K_const * A1 * A2 * A3)
          ≤ radical K_const * xZ k * xZ k * (2 * xZ k) := hstep3
        _ = 2 * radical K_const * (xZ k) ^ 3 := by ring
    have hcast : (((2 * radical K_const * (xZ k) ^ 3 : ℤ)) : ℝ) = C * xR k ^ 3 := by
      simp [C, xZ, xR]
    rw [← hcast]
    exact_mod_cast hrad_Z
  have hseq := div_le_quality_of_seq_bound seq xR hxR_tendsto
    (c := 5) (d := 3) (C := C) (by norm_num) (by norm_num) hC_pos hmem hprod hmax hrad
  have hofReal : ENNReal.ofReal ((5 : ℝ) / 3) = (5 / 3 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rwa [hofReal] at hseq

/-- **Disproof of Ramaekers's conjecture for odd arities $n \ge 5$**: for every odd integer
$n \ge 5$, `DiophantineQuality.RamaekersConjecture n` is false. -/
theorem not_ramaekersConjecture_of_odd {n : ℕ} (hn_odd : Odd n) (hn5 : 5 ≤ n) :
    ¬RamaekersConjecture n := by
  intro hR
  have hge : (5 / 3 : ENNReal) ≤ quality (ramaekersTuples n) :=
    le_trans (quality_factorFreeTuples_ge_of_odd_of_disjoint hn_odd hn5
      (Finset.disjoint_empty_left _))
      (quality_factorFreeTuples_le_ramaekersTuples ∅ n)
  rw [(ramaekersConjecture_def n).mp hR] at hge
  have hofReal : ENNReal.ofReal ((5 : ℝ) / 3) ≤ ENNReal.ofReal 1 := by
    have h53 : ENNReal.ofReal ((5 : ℝ) / 3) = (5 / 3 : ENNReal) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    rwa [h53, ENNReal.ofReal_one]
  have hreal : (5 : ℝ) / 3 ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hofReal
  linarith

end Papers.arxiv_2610_16323
