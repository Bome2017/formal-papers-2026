module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyotishka Ray Choudhury, Kabir Aladin
   Verchand, Richard J. Samworth, Ashwin Pananjady, "Assumption-lean logistic regression with
   missing covariates", arXiv:2610.07292 (v1), https://arxiv.org/abs/2610.07292. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import Papers.arxiv_2610_07292.Model

/-!
# Odd-Hypercube Majority Function, Walsh–Fourier Cancellation, and Dual Coefficients

Pure Boolean hypercube Walsh–Fourier analysis underlying the regime-dependent minimax lower bound
(`arXiv:2610.07292v1`, Section 4.2.1 and Appendix D.1):

- Sign bridges between `CommunicationComplexity.boolSign` (`false ↦ 1`, `true ↦ -1`) and
  `Papers.arxiv_2610_07292.respSign` (`true ↦ 1`, `false ↦ -1`), together with the coordinate
  bit-negation involution `cubeNeg`.
- Odd-hypercube majority function $\mathrm{Maj}_{2r+1}$ (`majorityCube`), its exact Walsh–Fourier
  coefficient representation and Parseval identity (Lemma 17, ),
  and the subcube Fourier cancellation identity (Lemma 18, ).
- Upper-sum coefficients $h_U = \sum_{W \supseteq U} g_W$ (`dualCoeffH`) and their exact closed
  form (Lemma 19, ).
- Uniform conditional expectation (`condCubeExpect`), its Walsh–Fourier expansion, and uniform
  conditional Parseval identity (`cubeExpect_condCubeExpect_sq`).

The biased Rademacher null law $\mathbb{P}_0$, Boolean hiding function $J_{r, \lambda}$,
Lemma 10(a), Lemma 20, and missingness moment bound  are established in
`Papers.arxiv_2610_07292.BooleanMomentBound`.

## Main declarations

- `Papers.arxiv_2610_07292.cubeNeg`, `Papers.arxiv_2610_07292.cubeNegEquiv`
- `Papers.arxiv_2610_07292.majorityCube`,
  `Papers.arxiv_2610_07292.fourierCoeff_majorityCube_of_even`,
  `Papers.arxiv_2610_07292.fourierCoeff_majorityCube_of_odd`,
  `Papers.arxiv_2610_07292.fourierCoeff_majorityCube_eq`,
  `Papers.arxiv_2610_07292.sum_fourierCoeff_majorityCube_sq`
- `Papers.arxiv_2610_07292.sum_fourierCoeff_majorityCube_inter_eq`,
  `Papers.arxiv_2610_07292.sum_odd_fourierCoeff_majorityCube_inter_eq`
- `Papers.arxiv_2610_07292.dualCoeffH`, `Papers.arxiv_2610_07292.dualCoeffH_eq`
- `Papers.arxiv_2610_07292.condCubeExpect`,
  `Papers.arxiv_2610_07292.condCubeExpect_eq_sum_fourierCoeff`,
  `Papers.arxiv_2610_07292.cubeExpect_condCubeExpect_sq`

## Source correspondence

- `main.tex` (`arXiv:2610.07292v1`):
  - Section 4.2.1: `majorityCube`.
  - Appendix D.1:
    `fourierCoeff_majorityCube_of_even`, `fourierCoeff_majorityCube_of_odd`,
    `fourierCoeff_majorityCube_eq`, `sum_fourierCoeff_majorityCube_sq`,
    `sum_fourierCoeff_majorityCube_inter_eq`, `sum_odd_fourierCoeff_majorityCube_inter_eq`,
    `dualCoeffH`, `dualCoeffH_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07292

open Set
open BooleanFunction (cubeExpect cubeInner walshChar fourierCoeff fourier_inversion parseval
  IsBoolValued boolSupport boolSupportOrderIso)
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not)
open scoped BigOperators

/-! ### Sign convention bridges (`boolSign` vs. `respSign`) and bitwise negation -/

private lemma boolSign_not_eq_respSign (b : Bool) : boolSign (!b) = respSign b := by
  cases b <;> rfl

/-- Negating a `Bool` swaps `respSign` with `CommunicationComplexity.boolSign`. -/
@[grind =] lemma respSign_not_eq_boolSign (b : Bool) : respSign (!b) = boolSign b := by
  cases b <;> rfl

/-- `CommunicationComplexity.boolSign` is the exact negation of `respSign`. -/
lemma boolSign_eq_neg_respSign (b : Bool) : boolSign b = -respSign b := by
  cases b <;> simp

/-- `respSign` is the exact negation of `CommunicationComplexity.boolSign`. -/
lemma respSign_eq_neg_boolSign (b : Bool) : respSign b = -boolSign b := by
  cases b <;> simp

/-- Coordinatewise bit negation $t \mapsto -t$ on `Fin m → Bool`. -/
def cubeNeg {m : ℕ} (t : Fin m → Bool) : Fin m → Bool := fun j ↦ !(t j)

@[simp, grind =] lemma cubeNeg_apply {m : ℕ} (t : Fin m → Bool) (j : Fin m) :
    cubeNeg t j = !(t j) := rfl

@[simp, grind =] lemma cubeNeg_cubeNeg {m : ℕ} (t : Fin m → Bool) :
    cubeNeg (cubeNeg t) = t := by
  ext j; simp

/-- Self-inverse equivalence induced by coordinatewise bit negation on `Fin m → Bool`. -/
def cubeNegEquiv (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun := cubeNeg
  invFun := cubeNeg
  left_inv := cubeNeg_cubeNeg
  right_inv := cubeNeg_cubeNeg

@[simp] lemma cubeNegEquiv_apply {m : ℕ} (t : Fin m → Bool) :
    cubeNegEquiv m t = fun j ↦ !(t j) := rfl

private lemma walshChar_neg {m : ℕ} (U : Finset (Fin m)) (t : Fin m → Bool) :
    walshChar U (fun j ↦ !(t j)) = (-1 : ℝ) ^ U.card * walshChar U t := by
  simp only [BooleanFunction.walshChar_def, boolSign_not]
  conv_lhs =>
    arg 2; ext j
    rw [show -boolSign (t j) = (-1 : ℝ) * boolSign (t j) by ring]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

@[simp] lemma walshChar_cubeNeg {m : ℕ} (U : Finset (Fin m)) (t : Fin m → Bool) :
    walshChar U (cubeNeg t) = (-1 : ℝ) ^ U.card * walshChar U t :=
  walshChar_neg U t

/-- Bridge between products of `respSign` and `BooleanFunction.walshChar`. -/
@[simp] lemma prod_respSign_eq_walshChar_neg {m : ℕ} (U : Finset (Fin m)) (t : Fin m → Bool) :
    (∏ j ∈ U, respSign (t j)) = walshChar U (fun j ↦ !(t j)) := by
  rw [BooleanFunction.walshChar_def]
  simp only [boolSign_not_eq_respSign]

private lemma walshChar_eq_neg_one_pow_boolSupport_inter {m : ℕ} (U : Finset (Fin m))
    (t : Fin m → Bool) :
    walshChar U t = (-1 : ℝ) ^ (boolSupport t ∩ U).card := by
  rw [BooleanFunction.walshChar_def]
  have hsplit : U = (boolSupport t ∩ U) ∪ (U \ boolSupport t) := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  conv_lhs => rw [hsplit]
  rw [Finset.prod_union (by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).1)]
  have h1 : (∏ j ∈ boolSupport t ∩ U, boolSign (t j)) = (-1 : ℝ) ^ (boolSupport t ∩ U).card := by
    rw [Finset.prod_congr rfl fun j hj ↦ by
      rw [(BooleanFunction.mem_boolSupport_iff.mp (Finset.mem_inter.mp hj).1), boolSign_true]]
    exact Finset.prod_const (-1 : ℝ)
  have h2 : (∏ j ∈ U \ boolSupport t, boolSign (t j)) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hnot : t j ≠ true := by
      simpa [BooleanFunction.mem_boolSupport_iff] using (Finset.mem_sdiff.mp hj).2
    cases htj : t j
    · exact boolSign_false
    · exact absurd htj hnot
  rw [h1, h2, mul_one]

/-! ### Majority function on odd hypercubes $m = 2r + 1$ -/

/-- Majority function $\mathrm{Maj}_{2r+1}(t) = \mathrm{sgn}(\sum_{j=1}^{2r+1} \sigma(t_j))
\in \{-1, +1\}$ on the odd Boolean hypercube `Fin (2 * r + 1) → Bool`, equal to $+1$ iff at least
$r + 1$ coordinates are `false` ($\sigma(t_j) = +1$). -/
def majorityCube (r : ℕ) (t : Fin (2 * r + 1) → Bool) : ℝ :=
  if r + 1 ≤ (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ t j = false).card then 1 else -1

lemma majorityCube_def (r : ℕ) (t : Fin (2 * r + 1) → Bool) :
    majorityCube r t =
      if r + 1 ≤ (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ t j = false).card then 1 else -1 :=
  rfl

private lemma card_false_add_card_boolSupport {m : ℕ} (t : Fin m → Bool) :
    (Finset.univ.filter fun j : Fin m ↦ t j = false).card + (boolSupport t).card = m := by
  rw [BooleanFunction.boolSupport_def]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun j : Fin m ↦ t j = false)
  simpa [Bool.not_eq_false] using h

/-- Support-size characterization: $\mathrm{Maj}_{2r+1}(t) = 1$ if $|C(t)| \le r$ and $-1$
otherwise. -/
lemma majorityCube_eq_ite_boolSupport (r : ℕ) (t : Fin (2 * r + 1) → Bool) :
    majorityCube r t = if (boolSupport t).card ≤ r then 1 else -1 := by
  rw [majorityCube_def]
  have hsum := card_false_add_card_boolSupport t
  have hiff : r + 1 ≤ (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ t j = false).card ↔
      (boolSupport t).card ≤ r := by omega
  simp [hiff]

/-- Coordinate-sum sign characterization $\mathrm{Maj}_{2r+1}(t) = \mathrm{sgn}(\sum_{j=1}^m
\sigma(t_j))$. -/
lemma majorityCube_eq_ite_sum_boolSign (r : ℕ) (t : Fin (2 * r + 1) → Bool) :
    majorityCube r t =
      if 0 < ∑ j : Fin (2 * r + 1), boolSign (t j) then 1 else -1 := by
  rw [majorityCube_eq_ite_boolSupport]
  have hsum_card := card_false_add_card_boolSupport t
  have hsum_sign : (∑ j : Fin (2 * r + 1), boolSign (t j)) =
      ((Finset.univ.filter fun j : Fin (2 * r + 1) ↦ t j = false).card : ℝ) -
        ((boolSupport t).card : ℝ) := by
    rw [BooleanFunction.boolSupport_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * r + 1) ↦ t j = false)]
    have hfalse : (∑ j ∈ Finset.univ.filter (fun j ↦ t j = false), boolSign (t j)) =
        ((Finset.univ.filter fun j : Fin (2 * r + 1) ↦ t j = false).card : ℝ) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, boolSign_false]]
      simp
    have htrue : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬t j = false), boolSign (t j)) =
        -((Finset.univ.filter fun j : Fin (2 * r + 1) ↦ t j = true).card : ℝ) := by
      simp only [Bool.not_eq_false]
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, boolSign_true]]
      simp
    linarith
  have hcast : ((Finset.univ.filter fun j : Fin (2 * r + 1) ↦ t j = false).card : ℝ) +
      ((boolSupport t).card : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hsum_card
  have hiff : (boolSupport t).card ≤ r ↔ 0 < ∑ j : Fin (2 * r + 1), boolSign (t j) := by
    rw [hsum_sign]
    constructor
    · intro hle
      have hle' : ((boolSupport t).card : ℝ) ≤ r := by exact_mod_cast hle
      linarith
    · intro hpos
      have hlt : ((boolSupport t).card : ℝ) < (r : ℝ) + 1 / 2 := by linarith
      have hlt_nat : (boolSupport t).card < r + 1 := by
        by_contra! hge
        have hge' : (r : ℝ) + 1 ≤ (boolSupport t).card := by exact_mod_cast hge
        linarith
      omega
  simp [hiff]

lemma majorityCube_mem_pair (r : ℕ) (t : Fin (2 * r + 1) → Bool) :
    majorityCube r t ∈ ({-1, 1} : Set ℝ) := by
  rw [majorityCube_def]
  split_ifs <;> simp

lemma isBoolValued_majorityCube (r : ℕ) : IsBoolValued (majorityCube r) := by
  intro t
  rw [majorityCube_def]
  split_ifs <;> simp

@[simp, grind =] lemma majorityCube_sq (r : ℕ) (t : Fin (2 * r + 1) → Bool) :
    majorityCube r t ^ 2 = 1 :=
  (isBoolValued_majorityCube r).sq_eq_one t

@[simp, grind =] lemma majorityCube_mul_self (r : ℕ) (t : Fin (2 * r + 1) → Bool) :
    majorityCube r t * majorityCube r t = 1 := by
  rw [← sq, majorityCube_sq]

@[simp, grind =] lemma abs_majorityCube (r : ℕ) (t : Fin (2 * r + 1) → Bool) :
    |majorityCube r t| = 1 := by
  rw [majorityCube_def]
  split_ifs <;> norm_num

/-- Oddness of the majority function: $\mathrm{Maj}_{2r+1}(-t) = -\mathrm{Maj}_{2r+1}(t)$. -/
@[simp] lemma majorityCube_neg (r : ℕ) (t : Fin (2 * r + 1) → Bool) :
    majorityCube r (fun j ↦ !(t j)) = -majorityCube r t := by
  rw [majorityCube_def, majorityCube_def]
  have hfilt : (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ (!t j) = false) = boolSupport t := by
    ext j; simp [BooleanFunction.mem_boolSupport_iff]
  rw [hfilt]
  have hsum := card_false_add_card_boolSupport t
  by_cases h : r + 1 ≤ (Finset.univ.filter fun j : Fin (2 * r + 1) ↦ t j = false).card
  · have hnot : ¬ (r + 1 ≤ (boolSupport t).card) := by omega
    simp [h, hnot]
  · have hle : r + 1 ≤ (boolSupport t).card := by omega
    simp [h, hle]

@[simp] lemma majorityCube_cubeNeg (r : ℕ) (t : Fin (2 * r + 1) → Bool) :
    majorityCube r (cubeNeg t) = -majorityCube r t :=
  majorityCube_neg r t

@[simp] lemma majorityCube_const_false (r : ℕ) :
    majorityCube r (fun _ ↦ false) = 1 := by
  rw [majorityCube_eq_ite_boolSupport, BooleanFunction.boolSupport_const_false]
  simp

@[simp] lemma majorityCube_const_true (r : ℕ) :
    majorityCube r (fun _ ↦ true) = -1 := by
  simp [majorityCube_def]

/-! ### Majority Fourier spectrum (Lemma 17) and subcube cancellation (Lemma 18) -/

/-- Every even-cardinality Walsh–Fourier coefficient of `majorityCube r` vanishes. -/
theorem fourierCoeff_majorityCube_of_even (r : ℕ) {U : Finset (Fin (2 * r + 1))}
    (hU : Even U.card) :
    fourierCoeff (majorityCube r) U = 0 := by
  rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def]
  have hinv := BooleanFunction.cubeExpect_comp_equiv (cubeNegEquiv (2 * r + 1))
    (fun t ↦ majorityCube r t * walshChar U t)
  simp only [cubeNegEquiv_apply, majorityCube_neg, walshChar_neg, hU.neg_one_pow, one_mul,
    neg_mul, BooleanFunction.cubeExpect_neg] at hinv
  linarith

/-- Odd-degree Walsh–Fourier coefficient of `majorityCube r`: for odd $|U|$,
$g_U = 2^{-2r} \sum_{C \subseteq [2r+1],\, |C| \le r} (-1)^{|C \cap U|}$. -/
theorem fourierCoeff_majorityCube_of_odd (r : ℕ) {U : Finset (Fin (2 * r + 1))}
    (hU : Odd U.card) :
    fourierCoeff (majorityCube r) U =
      (1 / (2 : ℝ) ^ (2 * r)) *
        ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin (2 * r + 1)) ↦ C.card ≤ r),
          (-1 : ℝ) ^ (C ∩ U).card := by
  rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
    BooleanFunction.cubeExpect_def, Fintype.card_fin]
  let e := (boolSupportOrderIso (Fin (2 * r + 1))).toEquiv
  have huniv : (∑ t : Fin (2 * r + 1) → Bool, majorityCube r t * walshChar U t) =
      ∑ C : Finset (Fin (2 * r + 1)),
        (if C.card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ (C ∩ U).card := by
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
      (e.sum_comp (fun C : Finset (Fin (2 * r + 1)) ↦
        (if C.card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ (C ∩ U).card))
    simp only [majorityCube_eq_ite_boolSupport, walshChar_eq_neg_one_pow_boolSupport_inter]
    rfl
  have h1 : (@Finset.univ (Fin (2 * r + 1) → Bool) BooleanFunction.instFintypeBoolCube).sum
      (fun t ↦ majorityCube r t * walshChar U t) =
      ∑ C : Finset (Fin (2 * r + 1)),
        (if C.card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ (C ∩ U).card := by
    rw [← huniv]
    exact Finset.sum_congr (by ext t; simp [@Finset.mem_univ _ Pi.instFintype]) fun _ _ ↦ rfl
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun C : Finset (Fin (2 * r + 1)) ↦ C.card ≤ r)]
  have hleft : (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin (2 * r + 1)) ↦ C.card ≤ r),
      (if C.card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ (C ∩ U).card) =
      ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin (2 * r + 1)) ↦ C.card ≤ r),
        (-1 : ℝ) ^ (C ∩ U).card :=
    Finset.sum_congr rfl fun C hC ↦ by simp [(Finset.mem_filter.mp hC).2]
  have hright : (∑ C ∈ Finset.univ.filter (fun C : Finset (Fin (2 * r + 1)) ↦ ¬C.card ≤ r),
      (if C.card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ (C ∩ U).card) =
      ∑ D ∈ Finset.univ.filter (fun D : Finset (Fin (2 * r + 1)) ↦ D.card ≤ r),
        (-1 : ℝ) ^ (D ∩ U).card := by
    refine Finset.sum_bij (fun C _ ↦ Cᶜ) ?_ ?_ ?_ ?_
    · intro C hC
      have hnot := (Finset.mem_filter.mp hC).2
      have hcardC : Cᶜ.card = 2 * r + 1 - C.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro C₁ _ C₂ _ hEq
      exact compl_inj_iff.mp hEq
    · intro D hD
      refine ⟨Dᶜ, ?_, compl_compl D⟩
      have hleD := (Finset.mem_filter.mp hD).2
      have hcardD : Dᶜ.card = 2 * r + 1 - D.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      have hleC : D.card ≤ 2 * r + 1 := by
        simpa [Fintype.card_fin] using D.card_le_univ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro C hC
      have hnot := (Finset.mem_filter.mp hC).2
      simp only [hnot, ↓reduceIte, neg_one_mul]
      have hpart : (Cᶜ ∩ U) ∪ (C ∩ U) = U := by
        ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
        by_cases hj : j ∈ C <;> simp [hj]
      have hdisj : Disjoint (Cᶜ ∩ U) (C ∩ U) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp hj1).1) (Finset.mem_inter.mp hj2).1
      have hcardU : (Cᶜ ∩ U).card + (C ∩ U).card = U.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hpart]
      have hpow : (-1 : ℝ) ^ (Cᶜ ∩ U).card * (-1 : ℝ) ^ (C ∩ U).card = -1 := by
        rw [← pow_add, hcardU, hU.neg_one_pow]
      have hpm : (-1 : ℝ) ^ (C ∩ U).card * (-1 : ℝ) ^ (C ∩ U).card = 1 := by
        rw [← pow_add, ← two_mul]; simp
      linear_combination -((-1 : ℝ) ^ (C ∩ U).card) * hpow +
        ((-1 : ℝ) ^ (Cᶜ ∩ U).card) * hpm
  rw [hleft, hright, ← two_mul, pow_succ]
  ring

/-- Complete piecewise representation of the Walsh–Fourier coefficients of `majorityCube r`. -/
theorem fourierCoeff_majorityCube_eq (r : ℕ) (U : Finset (Fin (2 * r + 1))) :
    fourierCoeff (majorityCube r) U =
      if Even U.card then 0
      else (1 / (2 : ℝ) ^ (2 * r)) *
        ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin (2 * r + 1)) ↦ C.card ≤ r),
          (-1 : ℝ) ^ (C ∩ U).card := by
  split_ifs with hEven
  · exact fourierCoeff_majorityCube_of_even r hEven
  · exact fourierCoeff_majorityCube_of_odd r (Nat.not_even_iff_odd.mp hEven)

/-- Parseval identity for `majorityCube r`: $\sum_{U \subseteq [2r+1]} g_U^2 = 1$. -/
theorem sum_fourierCoeff_majorityCube_sq (r : ℕ) :
    (∑ U : Finset (Fin (2 * r + 1)), fourierCoeff (majorityCube r) U ^ 2) = 1 := by
  rw [← parseval, (isBoolValued_majorityCube r).cubeExpect_sq]

/-- Subcube restriction setting coordinates outside `S` to `false` ($\sigma = +1$). -/
private def restrictFalse {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) : Fin m → Bool :=
  fun j ↦ if j ∈ S then x j else false

private lemma boolSupport_restrictFalse {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) :
    boolSupport (restrictFalse S x) = boolSupport x ∩ S := by
  ext j
  simp only [BooleanFunction.mem_boolSupport_iff, restrictFalse, Finset.mem_inter]
  by_cases hj : j ∈ S <;> simp [hj]

private lemma walshChar_restrictFalse {m : ℕ} (U S : Finset (Fin m)) (x : Fin m → Bool) :
    walshChar U (restrictFalse S x) = walshChar (U ∩ S) x := by
  rw [walshChar_eq_neg_one_pow_boolSupport_inter, boolSupport_restrictFalse,
    walshChar_eq_neg_one_pow_boolSupport_inter]
  congr 2
  ext j; simp only [Finset.mem_inter]; tauto

private lemma majorityCube_restrictFalse_of_card_le (r : ℕ) {S : Finset (Fin (2 * r + 1))}
    (hSr : S.card ≤ r) (x : Fin (2 * r + 1) → Bool) :
    majorityCube r (restrictFalse S x) = 1 := by
  rw [majorityCube_eq_ite_boolSupport, boolSupport_restrictFalse]
  have hle : (boolSupport x ∩ S).card ≤ r :=
    (Finset.card_le_card Finset.inter_subset_right).trans hSr
  simp [hle]

/-- Unfiltered subcube Walsh–Fourier cancellation: for $|S| \le r$ and $C \subseteq S$,
$\sum_{U : U \cap S = C} g_U = \mathbf{1}_{C = \emptyset}$. -/
theorem sum_fourierCoeff_majorityCube_inter_eq (r : ℕ) {S C : Finset (Fin (2 * r + 1))}
    (hSr : S.card ≤ r) (hCS : C ⊆ S) :
    (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin (2 * r + 1)) ↦ U ∩ S = C),
      fourierCoeff (majorityCube r) U) = if C = ∅ then 1 else 0 := by
  have hfun : (fun _ : Fin (2 * r + 1) → Bool ↦ (1 : ℝ)) =
      fun x ↦ ∑ C' ∈ S.powerset,
        (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin (2 * r + 1)) ↦ U ∩ S = C'),
          fourierCoeff (majorityCube r) U) * walshChar C' x := by
    funext x
    rw [← majorityCube_restrictFalse_of_card_le r hSr x, fourier_inversion (majorityCube r)]
    simp_rw [walshChar_restrictFalse]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun U : Finset (Fin (2 * r + 1)) ↦ U ∩ S)
      (fun U _ ↦ Finset.mem_powerset.mpr (Finset.inter_subset_right (s₁ := U) (s₂ := S)))]
    refine Finset.sum_congr rfl fun C' _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_filter.mp hU).2]
  have hcoeff := congrArg (fun h ↦ fourierCoeff h C) hfun
  simp only [BooleanFunction.fourierCoeff_const] at hcoeff
  rw [BooleanFunction.fourierCoeff_sum] at hcoeff
  simp_rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar] at hcoeff
  rw [Finset.sum_eq_single C
    (fun C' _ hne ↦ by simp [hne])
    (fun hnot ↦ absurd (Finset.mem_powerset.mpr hCS) hnot)] at hcoeff
  simp only [↓reduceIte, mul_one] at hcoeff
  by_cases hC : C = ∅
  · subst hC; simpa using hcoeff.symm
  · have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hC
    simpa [hC, hne] using hcoeff.symm

/-- Odd-degree subcube Walsh–Fourier cancellation: for every $S \subseteq [2r+1]$ with $|S| \le r$
and every $C \subseteq S$,
$\sum_{U \subseteq [2r+1],\, |U|\text{ odd},\, U \cap S = C} g_U = \mathbf{1}_{C = \emptyset}$. -/
theorem sum_odd_fourierCoeff_majorityCube_inter_eq (r : ℕ) {S C : Finset (Fin (2 * r + 1))}
    (hSr : S.card ≤ r) (hCS : C ⊆ S) :
    (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin (2 * r + 1)) ↦ Odd U.card ∧ U ∩ S = C),
      fourierCoeff (majorityCube r) U) = if C = ∅ then 1 else 0 := by
  rw [← sum_fourierCoeff_majorityCube_inter_eq r hSr hCS]
  refine Finset.sum_subset (fun U hU ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ U,
    (Finset.mem_filter.mp hU).2.2⟩) fun U hU hnot ↦ ?_
  have hnot_odd : ¬ Odd U.card := fun ho ↦
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ U, ho, (Finset.mem_filter.mp hU).2⟩)
  exact fourierCoeff_majorityCube_of_even r (Nat.not_odd_iff_even.mp hnot_odd)

/-! ### Upper-sum coefficients $h_U$ (`dualCoeffH`) -/

/-- Upper-sum majority Fourier coefficient $h_U := \sum_{W \supseteq U} g_W$. -/
noncomputable def dualCoeffH (r : ℕ) (U : Finset (Fin (2 * r + 1))) : ℝ :=
  ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin (2 * r + 1)) ↦ U ⊆ W),
    fourierCoeff (majorityCube r) W

lemma dualCoeffH_def (r : ℕ) (U : Finset (Fin (2 * r + 1))) :
    dualCoeffH r U =
      ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin (2 * r + 1)) ↦ U ⊆ W),
        fourierCoeff (majorityCube r) W := rfl

private lemma sum_range_alt_choose_succ (k' : ℕ) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * (Nat.choose (k' + 1) j : ℝ)) =
      (-1 : ℝ) ^ n * (Nat.choose k' n : ℝ)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_alt_choose_succ k' n, Nat.choose_succ_succ k' n]
    push_cast
    rw [pow_succ (-1 : ℝ) n]
    ring

/-- Closed-form expression for $h_U = \sum_{W \supseteq U} g_W$ in terms of $k = |U|$. -/
theorem dualCoeffH_eq (r : ℕ) (U : Finset (Fin (2 * r + 1))) :
    dualCoeffH r U =
      if U.card = 0 then 1
      else if U.card ≤ r then 0
      else (-1 : ℝ) ^ r * (Nat.choose (U.card - 1) r : ℝ) / (2 : ℝ) ^ (U.card - 1) := by
  have hrestrict : dualCoeffH r U =
      fourierCoeff (fun x ↦ majorityCube r (restrictFalse U x)) U := by
    have hfun : (fun x ↦ majorityCube r (restrictFalse U x)) =
        fun x ↦ ∑ W : Finset (Fin (2 * r + 1)),
          fourierCoeff (majorityCube r) W * walshChar (W ∩ U) x := by
      funext x
      rw [fourier_inversion (majorityCube r) (restrictFalse U x)]
      simp_rw [walshChar_restrictFalse]
    rw [hfun, BooleanFunction.fourierCoeff_sum]
    simp_rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar,
      Finset.inter_eq_right, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, dualCoeffH_def]
  have hpowerset : dualCoeffH r U =
      (1 / (2 : ℝ) ^ U.card) * ∑ A ∈ U.powerset,
        (if A.card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ A.card := by
    rw [hrestrict, BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
      BooleanFunction.cubeExpect_def, Fintype.card_fin]
    let e := (boolSupportOrderIso (Fin (2 * r + 1))).toEquiv
    have huniv : (∑ x : Fin (2 * r + 1) → Bool,
        majorityCube r (restrictFalse U x) * walshChar U x) =
        ∑ B : Finset (Fin (2 * r + 1)),
          (if (B ∩ U).card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ (B ∩ U).card := by
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
        (e.sum_comp (fun B : Finset (Fin (2 * r + 1)) ↦
          (if (B ∩ U).card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ (B ∩ U).card))
      simp only [majorityCube_eq_ite_boolSupport, boolSupport_restrictFalse,
        walshChar_eq_neg_one_pow_boolSupport_inter]
      rfl
    have h1 : (@Finset.univ (Fin (2 * r + 1) → Bool) BooleanFunction.instFintypeBoolCube).sum
        (fun x ↦ majorityCube r (restrictFalse U x) * walshChar U x) =
        ∑ B : Finset (Fin (2 * r + 1)),
          (if (B ∩ U).card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ (B ∩ U).card := by
      rw [← huniv]
      exact Finset.sum_congr (by ext x; simp [@Finset.mem_univ _ Pi.instFintype]) fun _ _ ↦ rfl
    rw [h1]
    have hprod : (∑ B : Finset (Fin (2 * r + 1)),
        (if (B ∩ U).card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ (B ∩ U).card) =
        ∑ p ∈ U.powerset ×ˢ Uᶜ.powerset,
          (if p.1.card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ p.1.card := by
      refine Finset.sum_bij (fun B _ ↦ (B ∩ U, B \ U)) ?_ ?_ ?_ ?_
      · intro B _
        exact Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr (Finset.inter_subset_right (s₁ := B) (s₂ := U)),
            Finset.mem_powerset.mpr (by intro j hj; simp [(Finset.mem_sdiff.mp hj).2])⟩
      · intro B₁ _ B₂ _ hEq
        have hEq1 := congrArg Prod.fst hEq
        have hEq2 := congrArg Prod.snd hEq
        dsimp only at hEq1 hEq2
        ext j
        by_cases hj : j ∈ U
        · have := Finset.ext_iff.mp hEq1 j; simpa [hj] using this
        · have := Finset.ext_iff.mp hEq2 j; simpa [hj] using this
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have hsub1 := Finset.mem_powerset.mp hp1
        have hsub2 := Finset.mem_powerset.mp hp2
        refine ⟨p.1 ∪ p.2, Finset.mem_univ _, Prod.ext ?_ ?_⟩
        · ext j
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hj1 | hj2, hjU⟩
            · exact hj1
            · exact absurd hjU (Finset.mem_compl.mp (hsub2 hj2))
          · intro hj1; exact ⟨Or.inl hj1, hsub1 hj1⟩
        · ext j
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hj1 | hj2, hjU⟩
            · exact absurd (hsub1 hj1) hjU
            · exact hj2
          · intro hj2; exact ⟨Or.inr hj2, Finset.mem_compl.mp (hsub2 hj2)⟩
      · intro B _; rfl
    rw [hprod, Finset.sum_product]
    have Dinner : ∀ A ∈ U.powerset,
        (∑ _D ∈ Uᶜ.powerset, (if A.card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ A.card) =
          ((if A.card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ A.card) *
            ((2 : ℝ) ^ Uᶜ.card) := by
      intro A _
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [Finset.sum_congr rfl Dinner, ← Finset.sum_mul]
    have hcard : U.card + Uᶜ.card = 2 * r + 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.add_sub_of_le (by simpa [Fintype.card_fin] using U.card_le_univ)
    have hpow2 : (2 : ℝ) ^ (2 * r + 1) = (2 : ℝ) ^ U.card * (2 : ℝ) ^ Uᶜ.card := by
      rw [← pow_add, hcard]
    have h2 : ((2 : ℝ) ^ Uᶜ.card) / (2 : ℝ) ^ (2 * r + 1) = 1 / (2 : ℝ) ^ U.card := by
      rw [hpow2]
      field_simp
    rw [mul_div_assoc, h2, mul_comm]
  have hbinom : (∑ A ∈ U.powerset,
      (if A.card ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ A.card) =
      ∑ j ∈ Finset.range (U.card + 1),
        (if j ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ j * (Nat.choose U.card j : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun A hA ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hA))))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpc : U.powerset.filter (fun A ↦ A.card = j) = U.powersetCard j := by
      ext A; simp [Finset.mem_powersetCard, Finset.mem_powerset]
    rw [Finset.sum_congr hpc fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2],
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    ring
  rw [hpowerset, hbinom]
  cases hk : U.card with
  | zero => simp
  | succ k' =>
    have hsplit : (∑ j ∈ Finset.range (k' + 1 + 1),
        (if j ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ j * (Nat.choose (k' + 1) j : ℝ)) =
        2 * (∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (Nat.choose (k' + 1) j : ℝ)) -
          ∑ j ∈ Finset.range (k' + 1 + 1), (-1 : ℝ) ^ j * (Nat.choose (k' + 1) j : ℝ) := by
      have hite : ∀ j : ℕ, (if j ≤ r then (1 : ℝ) else -1) * (-1 : ℝ) ^ j *
          (Nat.choose (k' + 1) j : ℝ) =
          2 * (if j ≤ r then (-1 : ℝ) ^ j * (Nat.choose (k' + 1) j : ℝ) else 0) -
            (-1 : ℝ) ^ j * (Nat.choose (k' + 1) j : ℝ) := fun j ↦ by
        split_ifs <;> ring
      simp_rw [hite, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2
      have hsub1 : (∑ j ∈ Finset.range (k' + 1 + 1),
          if j ≤ r then (-1 : ℝ) ^ j * (Nat.choose (k' + 1) j : ℝ) else 0) =
          ∑ j ∈ Finset.range (min (k' + 2) (r + 1)),
            (-1 : ℝ) ^ j * (Nat.choose (k' + 1) j : ℝ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have hsub2 : (∑ j ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ j * (Nat.choose (k' + 1) j : ℝ)) =
          ∑ j ∈ Finset.range (min (k' + 2) (r + 1)),
            (-1 : ℝ) ^ j * (Nat.choose (k' + 1) j : ℝ) := by
        symm
        refine Finset.sum_subset (fun j hj ↦ by
          simp only [Finset.mem_range] at hj ⊢; omega) fun j hj hnot ↦ ?_
        simp only [Finset.mem_range] at hj hnot
        rw [Nat.choose_eq_zero_of_lt (by omega : k' + 1 < j)]
        simp
      rw [hsub1, hsub2]
    have hfull0 : (∑ j ∈ Finset.range (k' + 1 + 1),
        (-1 : ℝ) ^ j * (Nat.choose (k' + 1) j : ℝ)) = 0 := by
      rw [sum_range_alt_choose_succ k' (k' + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k')]
      simp
    rw [hsplit, sum_range_alt_choose_succ k' r, hfull0, sub_zero]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    split_ifs with hle
    · rw [Nat.choose_eq_zero_of_lt (by omega : k' < r)]
      simp
    · rw [pow_succ' (2 : ℝ) k']
      ring

@[simp] lemma dualCoeffH_empty (r : ℕ) : dualCoeffH r ∅ = 1 := by
  simp [dualCoeffH_eq]

lemma dualCoeffH_eq_zero_of_card_le (r : ℕ) {U : Finset (Fin (2 * r + 1))}
    (h0 : U.Nonempty) (hle : U.card ≤ r) :
    dualCoeffH r U = 0 := by
  rw [dualCoeffH_eq]
  simp [Finset.card_ne_zero.mpr h0, hle]

lemma dualCoeffH_of_gt (r : ℕ) {U : Finset (Fin (2 * r + 1))} (hgt : r < U.card) :
    dualCoeffH r U =
      (-1 : ℝ) ^ r * (Nat.choose (U.card - 1) r : ℝ) / (2 : ℝ) ^ (U.card - 1) := by
  rw [dualCoeffH_eq]
  have hne : U.card ≠ 0 := by omega
  have hnot : ¬ (U.card ≤ r) := by omega
  simp [hne, hnot]

/-! ### Uniform conditional expectation `condCubeExpect` -/

/-- Uniform conditional expectation $\mathbb{E}[f(U) \mid U_S = t_S]$ on `Fin m → Bool`, averaging
over coordinates outside `S`. -/
noncomputable def condCubeExpect {m : ℕ} (S : Finset (Fin m))
    (f : (Fin m → Bool) → ℝ) (t : Fin m → Bool) : ℝ :=
  cubeExpect (fun u ↦ f (fun j ↦ if j ∈ S then t j else u j))

lemma condCubeExpect_def {m : ℕ} (S : Finset (Fin m))
    (f : (Fin m → Bool) → ℝ) (t : Fin m → Bool) :
    condCubeExpect S f t = cubeExpect (fun u ↦ f (fun j ↦ if j ∈ S then t j else u j)) := rfl

private lemma walshChar_splice {m : ℕ} (U S : Finset (Fin m)) (t u : Fin m → Bool) :
    walshChar U (fun j ↦ if j ∈ S then t j else u j) =
      walshChar (U ∩ S) t * walshChar (U \ S) u := by
  rw [BooleanFunction.walshChar_def, BooleanFunction.walshChar_def, BooleanFunction.walshChar_def]
  have hpart : (U ∩ S) ∪ (U \ S) = U := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (U ∩ S) (U \ S) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
  conv_lhs => rw [← hpart]
  rw [Finset.prod_union hdisj]
  congr 1
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_inter.mp hj).2]
  · exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]

lemma condCubeExpect_walshChar {m : ℕ} (S U : Finset (Fin m)) (t : Fin m → Bool) :
    condCubeExpect S (walshChar U) t = if U ⊆ S then walshChar U t else 0 := by
  rw [condCubeExpect_def]
  simp_rw [walshChar_splice U S t]
  rw [BooleanFunction.cubeExpect_smul, BooleanFunction.cubeExpect_walshChar]
  by_cases hUS : U ⊆ S
  · have hempty : ¬ (U \ S).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset]
      exact hUS
    simp [hUS, hempty]
  · have hne : (U \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      exact hUS
    simp [hUS, hne]

/-- Walsh–Fourier expansion of uniform conditional expectation:
$\mathbb{E}[f(U) \mid U_S = t_S] = \sum_{U \subseteq S} \widehat{f}(U) \chi_U(t)$. -/
theorem condCubeExpect_eq_sum_fourierCoeff {m : ℕ} (S : Finset (Fin m))
    (f : (Fin m → Bool) → ℝ) (t : Fin m → Bool) :
    condCubeExpect S f t = ∑ U ∈ S.powerset, fourierCoeff f U * walshChar U t := by
  rw [condCubeExpect_def]
  conv_lhs =>
    arg 1; ext u
    rw [fourier_inversion f (fun j ↦ if j ∈ S then t j else u j)]
  rw [BooleanFunction.cubeExpect_sum]
  simp_rw [BooleanFunction.cubeExpect_smul, ← condCubeExpect_def, condCubeExpect_walshChar,
    mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext U; simp [Finset.mem_powerset]) fun _ _ ↦ rfl

/-- Uniform conditional Parseval identity:
$\mathbb{E}[\mathbb{E}[f(U) \mid U_S]^2] = \sum_{U \subseteq S} \widehat{f}(U)^2$. -/
theorem cubeExpect_condCubeExpect_sq {m : ℕ} (S : Finset (Fin m)) (f : (Fin m → Bool) → ℝ) :
    cubeExpect (fun t ↦ (condCubeExpect S f t) ^ 2) =
      ∑ U ∈ S.powerset, (fourierCoeff f U) ^ 2 := by
  rw [parseval]
  have hcoeff : ∀ V : Finset (Fin m),
      (fourierCoeff (condCubeExpect S f) V) ^ 2 =
        if V ∈ S.powerset then (fourierCoeff f V) ^ 2 else 0 := by
    intro V
    rw [show condCubeExpect S f = fun t ↦ ∑ U ∈ S.powerset, fourierCoeff f U * walshChar U t
      from funext (condCubeExpect_eq_sum_fourierCoeff S f),
      BooleanFunction.fourierCoeff_sum]
    simp_rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar]
    split_ifs with hV
    · rw [Finset.sum_eq_single V (fun U _ hUV ↦ by simp [hUV])
        (fun hnot ↦ absurd hV hnot)]
      simp
    · rw [Finset.sum_eq_zero fun U hU ↦ by simp [show U ≠ V from fun h ↦ hV (h ▸ hU)]]
      simp
  simp_rw [hcoeff]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end Papers.arxiv_2610_07292

