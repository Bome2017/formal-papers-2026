module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Li, Li Tie, Peng Wang, Zihan Liu, "An
   algebraic proof of Colombo's difference-power determinant conjecture", arXiv:2608.28274 (v1),
   https://arxiv.org/abs/2608.28274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28274.Defs
public import Papers.arxiv_2608_28274.ProjectiveFactors

import Papers.arxiv_2608_28274.Apolarity
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Reznick's Cyclic Sign-Variation Bound and the Sylvester–Reznick Theorem

Complete unconditional formalization of Reznick's cyclic sign-variation bound
`\tau(F) \le \sigma_d(c)` (Reznick 2013, Theorem 3.2), Theorem 2.4 (`thm:reznick`,
Sylvester–Reznick inequality `\tau(F) \le L_{\mathbb{R}}(F)`), and the counterexample to the
unscaled literal phrasing of Theorem 2.4 (`F = -X^2`) in `arXiv:2608.28274v1`.

## Main declarations

- `Papers.«arxiv-2608.28274».twistedSign`, `Papers.«arxiv-2608.28274».cyclicSignVar`:
  Reznick's cyclic sign sequence and cyclic sign-variation count `\sigma_d(c)`.
- `Papers.«arxiv-2608.28274».cyclicSignVar_le`,
  `Papers.«arxiv-2608.28274».cyclicSignVar_le_pred_of_even_of_odd`,
  `Papers.«arxiv-2608.28274».strictAlternating_of_cyclicSignVar_eq_of_even`:
  combinatorial bounds and strict-alternation rigidity for `\sigma_d(c)`.
- `Papers.«arxiv-2608.28274».realFactorCount_sum_affineLinearForm_pow_le_cyclicSignVar`:
  Reznick's sharp cyclic sign-variation bound `\tau(\sum c_j L_{x_j}^d) \le \sigma_d(c)`.
- `Papers.«arxiv-2608.28274».realWaringLength_eq_sInf_nonzero`,
  `Papers.«arxiv-2608.28274».exists_minimal_waringDecomp_nonzero`:
  equivalence of `realWaringLength` with nonzero-coefficient minimal decompositions into pairwise
  nonproportional linear forms.
- `Papers.«arxiv-2608.28274».sylvester_reznick`: Theorem 2.4 (`thm:reznick`),
  `\tau(F) \le L_{\mathbb{R}}(F)` whenever `F \ne 0` is not a scalar multiple `c L^d`.
- `Papers.«arxiv-2608.28274».counterexample_thm_reznick_neg_sq`: counterexample to the
  unscaled phrasing `F \ne L^d` for `F = -X^2`.

## Source correspondence

`main.tex` (`arXiv:2608.28274v1`, Section 2):
- Equation `\eqref{eq:real-waring-length}`: `realWaringLength_eq_sInf_nonzero`.
- Theorem `\label{thm:reznick}`: `sylvester_reznick`,
  `realFactorCount_sum_affineLinearForm_pow_le_cyclicSignVar`, and
  `counterexample_thm_reznick_neg_sq` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2608_28274

open MvPolynomial

/-! ### 1. Twisted Sign Sequence and Cyclic Sign Variations -/

/-- Reznick's twisted sign sequence `\mathrm{sgn}(c_{j \bmod r}) (-1)^{d \lfloor j/r \rfloor}`
with values in `\{-1, 1\}`. -/
noncomputable def twistedSign (d r : ℕ) (c : Fin r → ℝ) (j : ℤ) : ℤ :=
  if hr : r = 0 then 1
  else
    let q : ℤ := j / (r : ℤ)
    let rem : ℕ := (j % (r : ℤ)).toNat
    have hrem : rem < r := by
      have hr0 : (0 : ℤ) < r := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hr)
      have hnonneg : 0 ≤ j % (r : ℤ) := Int.emod_nonneg j (Int.ne_of_gt hr0)
      have hlt : j % (r : ℤ) < r := Int.emod_lt_of_pos j hr0
      omega
    (if 0 < c ⟨rem, hrem⟩ then 1 else -1) * (if Even d ∨ Even q then 1 else -1)

/-- Definitional unfolding of `twistedSign`. -/
theorem twistedSign_def (d r : ℕ) (c : Fin r → ℝ) (j : ℤ) :
    twistedSign d r c j =
      if hr : r = 0 then 1
      else
        let q : ℤ := j / (r : ℤ)
        let rem : ℕ := (j % (r : ℤ)).toNat
        have hrem : rem < r := by
          have hr0 : (0 : ℤ) < r := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hr)
          have hnonneg : 0 ≤ j % (r : ℤ) := Int.emod_nonneg j (Int.ne_of_gt hr0)
          have hlt : j % (r : ℤ) < r := Int.emod_lt_of_pos j hr0
          omega
        (if 0 < c ⟨rem, hrem⟩ then 1 else -1) * (if Even d ∨ Even q then 1 else -1) := (rfl)

/-- Reznick's cyclic sign-variation count `\sigma_d(c)`. -/
noncomputable def cyclicSignVar (d r : ℕ) (c : Fin r → ℝ) : ℕ :=
  ∑ j : Fin r, if twistedSign d r c j ≠ twistedSign d r c (j + 1) then 1 else 0

/-- Definitional unfolding of `cyclicSignVar`. -/
theorem cyclicSignVar_def (d r : ℕ) (c : Fin r → ℝ) :
    cyclicSignVar d r c =
      ∑ j : Fin r, if twistedSign d r c j ≠ twistedSign d r c (j + 1) then 1 else 0 := (rfl)

private lemma twistedSign_eq_one_or_neg_one (d r : ℕ) (c : Fin r → ℝ) (j : ℤ) :
    twistedSign d r c j = 1 ∨ twistedSign d r c j = -1 := by
  rw [twistedSign_def]
  by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, ↓reduceDIte]
    split_ifs <;> norm_num

private lemma twistedSign_of_nat {d r : ℕ} (c : Fin r → ℝ) (j : Fin r) :
    twistedSign d r c j = if 0 < c j then 1 else -1 := by
  have hr : r ≠ 0 := Nat.ne_of_gt (Fin.pos j)
  rw [twistedSign_def]
  simp only [hr, ↓reduceDIte]
  have hq : (j.1 : ℤ) / (r : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr j.2)
  have hrem : ((j.1 : ℤ) % (r : ℤ)).toNat = j.1 := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr j.2)]
    simp
  have hjfin : (⟨((j.1 : ℤ) % (r : ℤ)).toNat, by
      have hr0 : (0 : ℤ) < r := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hr)
      have hnonneg : 0 ≤ (j.1 : ℤ) % (r : ℤ) := Int.emod_nonneg _ (Int.ne_of_gt hr0)
      have hlt : (j.1 : ℤ) % (r : ℤ) < r := Int.emod_lt_of_pos _ hr0
      omega⟩ : Fin r) = j := Fin.ext hrem
  rw [hjfin, hq]
  simp

private lemma twistedSign_nat_of_lt {d r k : ℕ} (hk : k < r) (c : Fin r → ℝ) :
    twistedSign d r c (k : ℤ) = if 0 < c ⟨k, hk⟩ then 1 else -1 :=
  twistedSign_of_nat c ⟨k, hk⟩

private lemma twistedSign_add_natCast {d r : ℕ} (hr : 0 < r) (c : Fin r → ℝ) (j : ℤ) :
    twistedSign d r c (j + r) = (if Even d then 1 else -1) * twistedSign d r c j := by
  have hrne : r ≠ 0 := hr.ne'
  have hr0 : (0 : ℤ) < r := Int.natCast_pos.mpr hr
  rw [twistedSign_def, twistedSign_def]
  simp only [hrne, ↓reduceDIte]
  have hq : (j + r) / (r : ℤ) = j / (r : ℤ) + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl (r : ℤ)), Int.ediv_self (Int.ne_of_gt hr0)]
  have hrem : (j + r) % (r : ℤ) = j % (r : ℤ) := Int.add_emod_right j r
  have hrem_lt : (j % (r : ℤ)).toNat < r := by
    have hnonneg : 0 ≤ j % (r : ℤ) := Int.emod_nonneg j (Int.ne_of_gt hr0)
    have hlt : j % (r : ℤ) < r := Int.emod_lt_of_pos j hr0
    omega
  have hfin : ∀ h₁, (⟨((j + r) % (r : ℤ)).toNat, h₁⟩ : Fin r) =
      ⟨(j % (r : ℤ)).toNat, hrem_lt⟩ := fun _ ↦ Fin.ext (by simp [hrem])
  rw [hfin _, hq]
  by_cases hd : Even d <;> by_cases hq_even : Even (j / (r : ℤ))
  · have hq1 : ¬Even (j / (r : ℤ) + 1) := by simpa [Int.even_add_one] using hq_even
    by_cases hc : 0 < c ⟨(j % (r : ℤ)).toNat, hrem_lt⟩ <;> simp [hd, hq_even, hq1, hc]
  · have hq1 : Even (j / (r : ℤ) + 1) := by simpa [Int.even_add_one] using hq_even
    by_cases hc : 0 < c ⟨(j % (r : ℤ)).toNat, hrem_lt⟩ <;> simp [hd, hq_even, hq1, hc]
  · have hq1 : ¬Even (j / (r : ℤ) + 1) := by simpa [Int.even_add_one] using hq_even
    by_cases hc : 0 < c ⟨(j % (r : ℤ)).toNat, hrem_lt⟩ <;> simp [hd, hq_even, hq1, hc]
  · have hq1 : Even (j / (r : ℤ) + 1) := by simpa [Int.even_add_one] using hq_even
    by_cases hc : 0 < c ⟨(j % (r : ℤ)).toNat, hrem_lt⟩ <;> simp [hd, hq_even, hq1, hc]

private lemma twistedSign_natCast_self {d r : ℕ} (hr : 0 < r) (c : Fin r → ℝ) :
    twistedSign d r c (r : ℤ) = (if Even d then 1 else -1) * twistedSign d r c 0 := by
  simpa using twistedSign_add_natCast hr c 0

/-- The cyclic sign-variation count satisfies `\sigma_d(c) \le r`. -/
theorem cyclicSignVar_le (d r : ℕ) (c : Fin r → ℝ) : cyclicSignVar d r c ≤ r := by
  rw [cyclicSignVar_def]
  calc
    ∑ j : Fin r, (if twistedSign d r c j ≠ twistedSign d r c (j + 1) then 1 else 0) ≤
        ∑ _j : Fin r, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> decide
    _ = r := by simp

private lemma neg_one_pow_sum_diff (f : ℕ → ℤ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    ∀ k : ℕ, (-1 : ℤ) ^ (∑ j : Fin k, if f j.1 ≠ f (j.1 + 1) then 1 else 0) = f 0 * f k
  | 0 => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero]
    rcases hf 0 with h | h <;> simp [h]
  | k + 1 => by
    rw [Fin.sum_univ_castSucc, pow_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [neg_one_pow_sum_diff f hf k]
    rcases hf 0 with h0 | h0 <;> rcases hf k with hk | hk <;>
      rcases hf (k + 1) with hk1 | hk1 <;> simp [h0, hk, hk1]

private lemma neg_one_pow_eq_one_iff_even (k : ℕ) : (-1 : ℤ) ^ k = 1 ↔ Even k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h : m + m = 2 * m := by ring
    rw [h, pow_mul]
    simp
  · rw [pow_add, pow_mul]
    simp

private lemma neg_one_pow_cyclicSignVar {d r : ℕ} (hr : 0 < r) (c : Fin r → ℝ) :
    (-1 : ℤ) ^ cyclicSignVar d r c = if Even d then 1 else -1 := by
  let f : ℕ → ℤ := fun k ↦ twistedSign d r c (k : ℤ)
  have hf : ∀ i, f i = 1 ∨ f i = -1 := fun i ↦ twistedSign_eq_one_or_neg_one d r c (i : ℤ)
  have hsum : cyclicSignVar d r c = ∑ j : Fin r, if f j.1 ≠ f (j.1 + 1) then 1 else 0 := by
    rw [cyclicSignVar_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f]
  rw [hsum, neg_one_pow_sum_diff f hf r]
  dsimp [f]
  rw [twistedSign_natCast_self hr]
  rcases twistedSign_eq_one_or_neg_one d r c 0 with h0 | h0 <;> by_cases hd : Even d <;>
    simp [h0, hd]

/-- For `r > 0`, the parity of `\sigma_d(c)` matches the parity of `d`. -/
theorem even_cyclicSignVar_iff {d r : ℕ} (hr : 0 < r) (c : Fin r → ℝ) :
    Even (cyclicSignVar d r c) ↔ Even d := by
  rw [← neg_one_pow_eq_one_iff_even, neg_one_pow_cyclicSignVar hr]
  by_cases hd : Even d <;> simp [hd]

/-- When `r` is even (`r > 0`) and `d` is odd, `\sigma_d(c) \le r - 1`. -/
theorem cyclicSignVar_le_pred_of_even_of_odd {d r : ℕ} (hr : 0 < r) (hrev : Even r)
    (hd : Odd d) (c : Fin r → ℝ) : cyclicSignVar d r c ≤ r - 1 := by
  have hle : cyclicSignVar d r c ≤ r := cyclicSignVar_le d r c
  have hodd : Odd (cyclicSignVar d r c) := by
    rw [← Nat.not_even_iff_odd, even_cyclicSignVar_iff hr]
    exact Nat.not_even_iff_odd.mpr hd
  have hne : cyclicSignVar d r c ≠ r := by
    intro heq
    rw [heq] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) hrev
  omega

/-- If `r > 0`, `d` is even, all `c_j` are nonzero, and `\sigma_d(c) = r`, then `r` is even and
the entries `c_0, \dots, c_{r-1}` strictly alternate in sign. -/
theorem strictAlternating_of_cyclicSignVar_eq_of_even {d r : ℕ} (hr : 0 < r) (hd : Even d)
    {c : Fin r → ℝ} (hc : ∀ j : Fin r, c j ≠ 0) (heq : cyclicSignVar d r c = r) :
    Even r ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ j : Fin r, 0 < s * (-1 : ℝ) ^ (j : ℕ) * c j := by
  have hrev : Even r := by
    rw [← heq, even_cyclicSignVar_iff hr]
    exact hd
  refine ⟨hrev, ?_⟩
  have hall : ∀ j : Fin r, twistedSign d r c j ≠ twistedSign d r c (j + 1) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j₀, hj₀⟩ := hnot
    have hlt : cyclicSignVar d r c < r := by
      rw [cyclicSignVar_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hterm0 : (if twistedSign d r c j₀ ≠ twistedSign d r c (j₀ + 1) then 1 else 0) = 0 := by
        simp [hj₀]
      have hrest :
          ∑ j ∈ Finset.univ.erase j₀,
            (if twistedSign d r c j ≠ twistedSign d r c (j + 1) then 1 else 0) ≤
            ∑ _j ∈ Finset.univ.erase j₀, 1 :=
        Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> decide
      have hcard : (Finset.univ.erase j₀ : Finset (Fin r)).card = r - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hrest
      omega
    omega
  have hflip : ∀ (k : ℕ) (hk : k < r),
      (if 0 < c ⟨k, hk⟩ then (1 : ℝ) else -1) =
        (-1 : ℝ) ^ k * (if 0 < c ⟨0, hr⟩ then (1 : ℝ) else -1) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have hk' : k < r := by omega
      have hdiff := hall ⟨k, hk'⟩
      have h1 : twistedSign d r c (k : ℕ) = if 0 < c ⟨k, hk'⟩ then 1 else -1 :=
        twistedSign_nat_of_lt hk' c
      have h2 : twistedSign d r c ((k : ℕ) + 1) = if 0 < c ⟨k + 1, hk⟩ then 1 else -1 := by
        have hcast : ((k : ℕ) : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        exact twistedSign_nat_of_lt hk c
      have hne : (if 0 < c ⟨k, hk'⟩ then (1 : ℤ) else -1) ≠
          (if 0 < c ⟨k + 1, hk⟩ then (1 : ℤ) else -1) := by
        have hdiff' : twistedSign d r c (k : ℕ) ≠ twistedSign d r c ((k : ℕ) + 1) := hdiff
        rwa [h1, h2] at hdiff'
      have hneg : (if 0 < c ⟨k + 1, hk⟩ then (1 : ℝ) else -1) =
          -(if 0 < c ⟨k, hk'⟩ then (1 : ℝ) else -1) := by
        by_cases ha : 0 < c ⟨k, hk'⟩ <;> by_cases hb : 0 < c ⟨k + 1, hk⟩
        · simp [ha, hb] at hne
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb] at hne
      rw [hneg, ih hk', pow_succ]
      ring
  let s : ℝ := if 0 < c ⟨0, hr⟩ then 1 else -1
  refine ⟨s, by by_cases h0 : 0 < c ⟨0, hr⟩ <;> simp [s, h0], fun j ↦ ?_⟩
  have hjk := hflip j.1 j.2
  have hsq : (-1 : ℝ) ^ j.1 * (-1 : ℝ) ^ j.1 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hsgn : s * (-1 : ℝ) ^ j.1 = if 0 < c j then 1 else -1 := by
    calc
      s * (-1 : ℝ) ^ j.1 = (-1 : ℝ) ^ j.1 * s := by ring
      _ = if 0 < c ⟨j.1, j.2⟩ then 1 else -1 := hjk.symm
      _ = if 0 < c j then 1 else -1 := rfl
  rw [hsgn]
  by_cases hcj : 0 < c j
  · simp [hcj]
  · have hlt : c j < 0 := lt_of_le_of_ne (not_lt.mp hcj) (hc j)
    simp [hcj, hlt]

/-! ### 2. Reznick's Cyclic Sign-Variation Bound `\tau(F) \le \sigma_d(c)` -/

private lemma realFactorCount_le_pderiv_zero_succ {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous (d + 1)) (hpF : pderiv 0 F ≠ 0) :
    realFactorCount F ≤ realFactorCount (pderiv 0 F) + 1 := by
  have hF_ne : F ≠ 0 := fun h0 ↦ hpF (by simp [h0])
  have hp_hom : (pderiv 0 F).IsHomogeneous d := hF.pderiv
  have hq'_ne : (dehomogenizeY F).derivative ≠ 0 := by
    rw [← dehomogenizeY_pderiv_zero]
    exact dehomogenizeY_ne_zero_of_isHomogeneous hp_hom hpF
  have hq_pos : 1 ≤ (dehomogenizeY F).natDegree :=
    Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero (Polynomial.derivative_ne_zero.mp hq'_ne))
  have hq_le : (dehomogenizeY F).natDegree ≤ d + 1 := natDegree_dehomogenizeY_le hF
  rw [realFactorCount_eq_of_isHomogeneous hF hF_ne,
    realFactorCount_eq_of_isHomogeneous hp_hom hpF,
    dehomogenizeY_pderiv_zero, Polynomial.natDegree_derivative]
  have hrolle := Polynomial.card_roots_le_derivative (dehomogenizeY F)
  omega

private lemma pderiv_zero_affineLinearForm_pow (x : ℝ) (d : ℕ) :
    pderiv 0 (affineLinearForm x ^ (d + 1)) =
      C ((d + 1 : ℕ) : ℝ) * affineLinearForm x ^ d := by
  rw [pderiv_pow, Nat.add_sub_cancel, affineLinearForm_eq, map_add, pderiv_X_self,
    pderiv_C_mul, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero, map_natCast]
  ring

private lemma isHomogeneous_sum_affineLinearForm_pow {r : ℕ} (d : ℕ)
    (c x : Fin r → ℝ) :
    (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ d).IsHomogeneous d := by
  refine IsHomogeneous.sum Finset.univ _ d fun j _ ↦ ?_
  simpa using (isHomogeneous_affineLinearForm_pow (x j) d).C_mul (c j)

private lemma sum_affineLinearForm_pow_ne_zero_of_cyclicSignVar_le {d r : ℕ} (hr : 0 < r)
    {x c : Fin r → ℝ} (hx : StrictMono x) (hc : ∀ j : Fin r, c j ≠ 0)
    (hle : cyclicSignVar d r c ≤ d) :
    ∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ d ≠ 0 := by
  let S_aff : Finset (Fin r) := Finset.univ.filter fun j ↦
    ∃ hj : (j : ℕ) + 1 < r, (0 < c j) ≠ (0 < c ⟨j.1 + 1, hj⟩)
  have hS_le : S_aff.card ≤ cyclicSignVar d r c := by
    have hsub : S_aff.card = ∑ _j ∈ S_aff, (1 : ℕ) := by simp
    rw [hsub, cyclicSignVar_def]
    have hle_sum : ∑ _j ∈ S_aff, (1 : ℕ) ≤
        ∑ j ∈ S_aff, if twistedSign d r c j ≠ twistedSign d r c (j + 1) then 1 else 0 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      obtain ⟨hj_lt, hdiff⟩ := (Finset.mem_filter.mp hj).2
      have h1 : twistedSign d r c j = if 0 < c j then 1 else -1 := twistedSign_of_nat c j
      have h2 : twistedSign d r c (j + 1) = if 0 < c ⟨j.1 + 1, hj_lt⟩ then 1 else -1 := by
        have hcast : ((j : ℤ) + 1) = ((j.1 + 1 : ℕ) : ℤ) := by omega
        rw [hcast]
        exact twistedSign_nat_of_lt hj_lt c
      have hne : twistedSign d r c j ≠ twistedSign d r c (j + 1) := by
        rw [h1, h2]
        by_cases ha : 0 < c j <;> by_cases hb : 0 < c ⟨j.1 + 1, hj_lt⟩
        · exact absurd (propext (iff_of_true ha hb)) hdiff
        · simp [ha, hb]
        · simp [ha, hb]
        · exact absurd (propext (iff_of_false ha hb)) hdiff
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, le_refl]
    exact hle_sum.trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  let mid : Fin r → ℝ := fun j ↦
    if hj : (j : ℕ) + 1 < r then (x j + x ⟨j.1 + 1, hj⟩) / 2 else 0
  let q : Polynomial ℝ := ∏ k ∈ S_aff, (Polynomial.X - Polynomial.C (mid k))
  have hq_deg : q.natDegree ≤ d := by
    have h1 : q.natDegree ≤ ∑ k ∈ S_aff, (Polynomial.X - Polynomial.C (mid k)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h2 : ∑ _k ∈ S_aff, (Polynomial.X - Polynomial.C (mid _k)).natDegree = S_aff.card := by
      simp
    omega
  have hstep : ∀ (j : ℕ) (hj : j + 1 < r),
      0 < (c ⟨j, by omega⟩ * q.eval (x ⟨j, by omega⟩)) *
        (c ⟨j + 1, hj⟩ * q.eval (x ⟨j + 1, hj⟩)) := by
    intro j hj
    let j0 : Fin r := ⟨j, by omega⟩
    let j1 : Fin r := ⟨j + 1, hj⟩
    have hj0v : j0.1 = j := rfl
    have hj1v : j1.1 = j + 1 := rfl
    have hprod_eq : q.eval (x j0) * q.eval (x j1) =
        ∏ k ∈ S_aff, ((x j0 - mid k) * (x j1 - mid k)) := by
      simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Finset.prod_mul_distrib]
    have hmid_lt : ∀ k ∈ S_aff, k ≠ j0 → 0 < (x j0 - mid k) * (x j1 - mid k) := by
      intro k hk hne
      obtain ⟨hk_lt, _⟩ := (Finset.mem_filter.mp hk).2
      have hk_def : mid k = (x k + x ⟨k.1 + 1, hk_lt⟩) / 2 := by
        simp only [mid, hk_lt, ↓reduceDIte]
      have hkx : x k < mid k ∧ mid k < x ⟨k.1 + 1, hk_lt⟩ := by
        have hxk : x k < x ⟨k.1 + 1, hk_lt⟩ := hx (Fin.lt_def.mpr (by simp))
        rw [hk_def]
        exact ⟨by linarith, by linarith⟩
      have hne_val : k.1 ≠ j := fun heq ↦ hne (Fin.ext heq)
      have hkv : (⟨k.1 + 1, hk_lt⟩ : Fin r).1 = k.1 + 1 := rfl
      rcases lt_or_gt_of_ne hne_val with hkj | hjk
      · have hj0_ge : (⟨k.1 + 1, hk_lt⟩ : Fin r) ≤ j0 := Fin.le_def.mpr (by omega)
        have hj1_ge : (⟨k.1 + 1, hk_lt⟩ : Fin r) ≤ j1 := Fin.le_def.mpr (by omega)
        have hpos0 : 0 < x j0 - mid k := by linarith [hx.monotone hj0_ge, hkx.2]
        have hpos1 : 0 < x j1 - mid k := by linarith [hx.monotone hj1_ge, hkx.2]
        exact mul_pos hpos0 hpos1
      · have hj0_le : j0 ≤ k := Fin.le_def.mpr (by omega)
        have hj1_le : j1 ≤ k := Fin.le_def.mpr (by omega)
        have hneg0 : x j0 - mid k < 0 := by linarith [hx.monotone hj0_le, hkx.1]
        have hneg1 : x j1 - mid k < 0 := by linarith [hx.monotone hj1_le, hkx.1]
        exact mul_pos_of_neg_of_neg hneg0 hneg1
    by_cases hjmem : j0 ∈ S_aff
    · have hc_opp : c j0 * c j1 < 0 := by
        obtain ⟨w, hdiff⟩ := (Finset.mem_filter.mp hjmem).2
        have hw_eq : (⟨j0.1 + 1, w⟩ : Fin r) = j1 := Fin.ext rfl
        rw [hw_eq] at hdiff
        by_cases h0 : 0 < c j0 <;> by_cases h1 : 0 < c j1
        · exact absurd (propext (iff_of_true h0 h1)) hdiff
        · exact mul_neg_of_pos_of_neg h0 (lt_of_le_of_ne (not_lt.mp h1) (hc j1))
        · exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.mp h0) (hc j0)) h1
        · exact absurd (propext (iff_of_false h0 h1)) hdiff
      have hj0_lt : (j0 : ℕ) + 1 < r := hj
      have hmid_j : mid j0 = (x j0 + x j1) / 2 := by
        simp only [mid, hj0_lt, ↓reduceDIte]
        rfl
      have hxj01 : x j0 < x j1 := hx (Fin.lt_def.mpr (by simp [j0, j1]))
      have hjfac : (x j0 - mid j0) * (x j1 - mid j0) < 0 := by
        rw [hmid_j]
        exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have hrest : 0 < ∏ k ∈ S_aff.erase j0, ((x j0 - mid k) * (x j1 - mid k)) :=
        Finset.prod_pos fun k hk ↦
          hmid_lt k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
      have hq_neg : q.eval (x j0) * q.eval (x j1) < 0 := by
        rw [hprod_eq, ← Finset.mul_prod_erase S_aff _ hjmem]
        exact mul_neg_of_neg_of_pos hjfac hrest
      calc
        0 < (c j0 * c j1) * (q.eval (x j0) * q.eval (x j1)) :=
          mul_pos_of_neg_of_neg hc_opp hq_neg
        _ = (c j0 * q.eval (x j0)) * (c j1 * q.eval (x j1)) := by ring
    · have hc_same : 0 < c j0 * c j1 := by
        have hno : ¬ ((0 < c j0) ↔ (0 < c j1)) → False := by
          intro hnot
          apply hjmem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, by simpa using hnot⟩
        by_cases h0 : 0 < c j0 <;> by_cases h1 : 0 < c j1
        · exact mul_pos h0 h1
        · exact absurd (fun h ↦ h1 (h.mp h0)) hno
        · exact absurd (fun h ↦ h0 (h.mpr h1)) hno
        · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp h0) (hc j0))
            (lt_of_le_of_ne (not_lt.mp h1) (hc j1))
      have hq_pos : 0 < q.eval (x j0) * q.eval (x j1) := by
        rw [hprod_eq]
        exact Finset.prod_pos fun k hk ↦ hmid_lt k hk (fun heq ↦ hjmem (heq ▸ hk))
      calc
        0 < (c j0 * c j1) * (q.eval (x j0) * q.eval (x j1)) := mul_pos hc_same hq_pos
        _ = (c j0 * q.eval (x j0)) * (c j1 * q.eval (x j1)) := by ring
  have hsame : ∀ (k : ℕ) (hk : k < r),
      0 < (c ⟨0, hr⟩ * q.eval (x ⟨0, hr⟩)) * (c ⟨k, hk⟩ * q.eval (x ⟨k, hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hq0 : q.eval (x ⟨0, hr⟩) ≠ 0 := by
        simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, Finset.prod_ne_zero_iff]
        intro m hm
        obtain ⟨hm_lt, _⟩ := (Finset.mem_filter.mp hm).2
        have hm_def : mid m = (x m + x ⟨m.1 + 1, hm_lt⟩) / 2 := by
          simp only [mid, hm_lt, ↓reduceDIte]
        have hxm : x m < x ⟨m.1 + 1, hm_lt⟩ := hx (Fin.lt_def.mpr (by simp))
        have hx0_le : x ⟨0, hr⟩ ≤ x m := hx.monotone (Fin.le_def.mpr (by simp))
        linarith
      exact mul_self_pos.mpr (mul_ne_zero (hc ⟨0, hr⟩) hq0)
    | succ k ih =>
      intro hk
      have hk' : k < r := by omega
      have h1 := ih hk'
      have h2 := hstep k hk
      let a := c ⟨0, hr⟩ * q.eval (x ⟨0, hr⟩)
      let b := c ⟨k, hk'⟩ * q.eval (x ⟨k, hk'⟩)
      let d_val := c ⟨k + 1, hk⟩ * q.eval (x ⟨k + 1, hk⟩)
      have hmul : 0 < (a * b) * (b * d_val) := mul_pos h1 h2
      have hsq : b ^ 2 > 0 := by
        by_cases hb : b = 0
        · exfalso
          have h1' : a * b > 0 := h1
          rw [hb, mul_zero] at h1'
          exact lt_irrefl 0 h1'
        · exact sq_pos_of_ne_zero hb
      have hrew : (a * b) * (b * d_val) = b ^ 2 * (a * d_val) := by ring
      rw [hrew] at hmul
      exact pos_of_mul_pos_right hmul hsq.le
  have hsum_pos : 0 < (c ⟨0, hr⟩ * q.eval (x ⟨0, hr⟩)) * ∑ j : Fin r, c j * q.eval (x j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_pos (fun j _ ↦ hsame j.1 j.2) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  intro hF0
  have hpow_zero : ∀ a ≤ d, ∑ j : Fin r, c j * x j ^ a = 0 := by
    intro a had
    have hcoeff := congrArg (binNormCoeff d a) hF0
    rw [binNormCoeff_zero] at hcoeff
    have hsum_coeff :
        binNormCoeff d a (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ d) =
          ∑ j : Fin r, c j * x j ^ a := by
      have hlin :
          binNormCoeff d a (∑ j : Fin r, c j • (affineLinearForm (x j) ^ d)) =
            ∑ j : Fin r, c j * binNormCoeff d a (affineLinearForm (x j) ^ d) := by
        induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
        | empty => simp
        | insert j s hj ih => simp [Finset.sum_insert hj, ih]
      have hsmul_eq :
          (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ d) =
            ∑ j : Fin r, c j • (affineLinearForm (x j) ^ d) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [hsmul_eq, hlin]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [binNormCoeff_affineLinearForm_pow (x j) had]
    linarith
  have hq_sum : ∑ j : Fin r, c j * q.eval (x j) = 0 := by
    have hq_exp : ∀ t : ℝ, q.eval t = ∑ a ∈ Finset.range (d + 1), q.coeff a * t ^ a := fun t ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg)]
    simp_rw [hq_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have had : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hfact : ∑ j : Fin r, c j * (q.coeff a * x j ^ a) =
        q.coeff a * ∑ j : Fin r, c j * x j ^ a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfact, hpow_zero a had, mul_zero]
  rw [hq_sum, mul_zero] at hsum_pos
  exact lt_irrefl 0 hsum_pos

private lemma cyclicSignVar_dirDerivX_step {d r : ℕ} {x c : Fin r → ℝ}
    (hx : StrictMono x) (hc : ∀ j : Fin r, c j ≠ 0) (j₀ : Fin r) (hj₀ : j₀.1 + 1 < r)
    (hsig : twistedSign (d + 1) r c j₀ ≠ twistedSign (d + 1) r c (j₀ + 1)) :
    let t := (x j₀ + x ⟨j₀.1 + 1, hj₀⟩) / 2
    let c' := fun j ↦ c j * ((d + 1 : ℕ) : ℝ) * (x j - t)
    (∀ j, c' j ≠ 0) ∧
    dirDerivX t (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ (d + 1)) =
      ∑ j : Fin r, C (c' j) * affineLinearForm (x j) ^ d ∧
    cyclicSignVar d r c' + 1 = cyclicSignVar (d + 1) r c := by
  intro t c'
  have hlt_j : x j₀ < t ∧ t < x ⟨j₀.1 + 1, hj₀⟩ := by
    have hxj : x j₀ < x ⟨j₀.1 + 1, hj₀⟩ := hx (Fin.lt_def.mpr (by simp))
    dsimp [t]
    exact ⟨by linarith, by linarith⟩
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hc' : ∀ j, c' j ≠ 0 := by
    intro j
    refine mul_ne_zero (mul_ne_zero (hc j) hd_pos.ne') ?_
    rcases le_or_gt j.1 j₀.1 with hle | hgt
    · have hxle : x j ≤ x j₀ := hx.monotone (Fin.le_def.mpr hle)
      linarith [hlt_j.1]
    · have hj_ge : (⟨j₀.1 + 1, hj₀⟩ : Fin r) ≤ j := Fin.le_def.mpr (by simp; omega)
      have hxge : x ⟨j₀.1 + 1, hj₀⟩ ≤ x j := hx.monotone hj_ge
      linarith [hlt_j.2]
  have hderiv : dirDerivX t (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ (d + 1)) =
      ∑ j : Fin r, C (c' j) * affineLinearForm (x j) ^ d := by
    rw [dirDerivX_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dirDerivX_C_mul, dirDerivX_affineLinearForm_pow]
    dsimp [c']
    rw [map_mul, map_mul]
    ring
  have hsgn_k : ∀ k : ℕ, k ≤ r →
      twistedSign d r c' (k : ℤ) =
        if k ≤ j₀.1 then -twistedSign (d + 1) r c (k : ℤ) else twistedSign (d + 1) r c (k : ℤ) := by
    intro k hk
    rcases lt_or_eq_of_le hk with hkr | hk_eq
    · have h1 := twistedSign_nat_of_lt hkr (d := d) c'
      have h2 := twistedSign_nat_of_lt hkr (d := d + 1) c
      rw [h1, h2]
      by_cases hkj : k ≤ j₀.1
      · simp only [hkj, ↓reduceIte]
        have hxneg : x ⟨k, hkr⟩ - t < 0 := by
          have hxle : x ⟨k, hkr⟩ ≤ x j₀ := hx.monotone (Fin.le_def.mpr hkj)
          linarith [hlt_j.1]
        have hc_opp : 0 < c' ⟨k, hkr⟩ ↔ ¬ (0 < c ⟨k, hkr⟩) := by
          dsimp [c']
          constructor
          · intro hp hcpos
            have : c ⟨k, hkr⟩ * ((d + 1 : ℕ) : ℝ) * (x ⟨k, hkr⟩ - t) < 0 :=
              mul_neg_of_pos_of_neg (mul_pos hcpos hd_pos) hxneg
            linarith
          · intro hnp
            have hcneg : c ⟨k, hkr⟩ < 0 := lt_of_le_of_ne (not_lt.mp hnp) (hc _)
            exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hcneg hd_pos) hxneg
        by_cases hcpos : 0 < c ⟨k, hkr⟩
        · have hnot' : ¬ (0 < c' ⟨k, hkr⟩) := fun h ↦ hc_opp.mp h hcpos
          simp only [hcpos, ↓reduceIte, hnot']
        · have hpos' : 0 < c' ⟨k, hkr⟩ := hc_opp.mpr hcpos
          simp only [hcpos, ↓reduceIte, hpos']
          norm_num
      · simp only [hkj, ↓reduceIte]
        have hkj_gt : j₀.1 + 1 ≤ k := by omega
        have hxpos : 0 < x ⟨k, hkr⟩ - t := by
          have hxge : x ⟨j₀.1 + 1, hj₀⟩ ≤ x ⟨k, hkr⟩ := hx.monotone (Fin.le_def.mpr hkj_gt)
          linarith [hlt_j.2]
        have hc_same : 0 < c' ⟨k, hkr⟩ ↔ 0 < c ⟨k, hkr⟩ := by
          dsimp [c']
          constructor
          · intro hp
            by_contra hnp
            have hcneg : c ⟨k, hkr⟩ < 0 := lt_of_le_of_ne (not_lt.mp hnp) (hc _)
            have : c ⟨k, hkr⟩ * ((d + 1 : ℕ) : ℝ) * (x ⟨k, hkr⟩ - t) < 0 :=
              mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcneg hd_pos) hxpos
            linarith
          · intro hcpos
            exact mul_pos (mul_pos hcpos hd_pos) hxpos
        by_cases hcpos : 0 < c ⟨k, hkr⟩
        · have hpos' : 0 < c' ⟨k, hkr⟩ := hc_same.mpr hcpos
          simp only [hcpos, hpos', ↓reduceIte]
        · have hnot' : ¬ (0 < c' ⟨k, hkr⟩) := fun h ↦ hcpos (hc_same.mp h)
          simp only [hcpos, hnot', ↓reduceIte]
    · have hnot : ¬ (k ≤ j₀.1) := by omega
      simp only [hnot, ↓reduceIte]
      rw [hk_eq]
      have hr_pos : 0 < r := by omega
      rw [twistedSign_natCast_self hr_pos (d := d) c',
        twistedSign_natCast_self hr_pos (d := d + 1) c]
      have h0 : twistedSign d r c' (0 : ℤ) = -twistedSign (d + 1) r c (0 : ℤ) := by
        have h1 := twistedSign_nat_of_lt hr_pos (d := d) c'
        have h2 := twistedSign_nat_of_lt hr_pos (d := d + 1) c
        rw [Int.natCast_zero] at h1 h2
        rw [h1, h2]
        have hxneg : x ⟨0, hr_pos⟩ - t < 0 := by
          have hxle : x ⟨0, hr_pos⟩ ≤ x j₀ := hx.monotone (Fin.le_def.mpr (Nat.zero_le _))
          linarith [hlt_j.1]
        by_cases hcpos : 0 < c ⟨0, hr_pos⟩
        · have hneg : ¬ (0 < c' ⟨0, hr_pos⟩) := by
            dsimp [c']
            have : c ⟨0, hr_pos⟩ * ((d + 1 : ℕ) : ℝ) * (x ⟨0, hr_pos⟩ - t) < 0 :=
              mul_neg_of_pos_of_neg (mul_pos hcpos hd_pos) hxneg
            linarith
          simp [hcpos, hneg]
        · have hcneg : c ⟨0, hr_pos⟩ < 0 := lt_of_le_of_ne (not_lt.mp hcpos) (hc _)
          have hpos : 0 < c' ⟨0, hr_pos⟩ := by
            dsimp [c']
            exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hcneg hd_pos) hxneg
          simp [hcpos, hpos]
      rw [h0]
      by_cases hd_even : Even d
      · have hd1 : ¬ Even (d + 1) := by simpa [Nat.even_add_one] using hd_even
        simp [hd_even, hd1]
      · have hd1 : Even (d + 1) := by simpa [Nat.even_add_one] using hd_even
        simp [hd_even, hd1]
  have hsum_eq : cyclicSignVar d r c' + 1 = cyclicSignVar (d + 1) r c := by
    rw [cyclicSignVar_def, cyclicSignVar_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have h0_left : (if twistedSign d r c' j₀ ≠ twistedSign d r c' (j₀ + 1) then 1 else 0) = 0 := by
      have ha := hsgn_k j₀.1 j₀.2.le
      have hb := hsgn_k (j₀.1 + 1) hj₀.le
      have hnot : ¬ (j₀.1 + 1 ≤ j₀.1) := by omega
      simp only [Nat.le_refl, ↓reduceIte, hnot] at ha hb
      have hcast : ((j₀ : ℤ) + 1) = ((j₀.1 + 1 : ℕ) : ℤ) := by omega
      rw [hcast, ha, hb]
      rcases twistedSign_eq_one_or_neg_one (d + 1) r c j₀ with h1 | h1 <;>
        rcases twistedSign_eq_one_or_neg_one (d + 1) r c ((j₀ : ℤ) + 1) with h2 | h2
      · exact absurd (h1.trans h2.symm) hsig
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (h1.trans h2.symm) hsig
    have h1_right :
        (if twistedSign (d + 1) r c j₀ ≠ twistedSign (d + 1) r c (j₀ + 1) then 1 else 0) = 1 := by
      simp only [hsig, ne_eq, not_false_eq_true, ↓reduceIte]
    have hrest :
        ∑ k ∈ Finset.univ.erase j₀,
          (if twistedSign d r c' k ≠ twistedSign d r c' (k + 1) then 1 else 0) =
        ∑ k ∈ Finset.univ.erase j₀,
          (if twistedSign (d + 1) r c k ≠ twistedSign (d + 1) r c (k + 1) then 1 else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkne : k ≠ j₀ := Finset.ne_of_mem_erase hk
      have ha := hsgn_k k.1 k.2.le
      have hb := hsgn_k (k.1 + 1) k.2
      have hcast : ((k : ℤ) + 1) = ((k.1 + 1 : ℕ) : ℤ) := by omega
      rw [hcast, ha, hb]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkne) with hlt | hgt
      · have h1 : k.1 ≤ j₀.1 := hlt.le
        have h2 : k.1 + 1 ≤ j₀.1 := hlt
        simp [h1, h2]
      · have h1 : ¬ (k.1 ≤ j₀.1) := by omega
        have h2 : ¬ (k.1 + 1 ≤ j₀.1) := by omega
        simp [h1, h2]
    rw [h0_left, h1_right, hrest]
    omega
  exact ⟨hc', hderiv, hsum_eq⟩

private lemma cyclicSignVar_pderiv_zero_step {d r : ℕ} (hr : 0 < r) {x c : Fin r → ℝ}
    (hc : ∀ j : Fin r, c j ≠ 0) (j₀ : Fin r) (hj₀ : j₀.1 + 1 = r)
    (hsig : twistedSign (d + 1) r c j₀ ≠ twistedSign (d + 1) r c (j₀ + 1)) :
    let c' := fun j ↦ c j * ((d + 1 : ℕ) : ℝ)
    (∀ j, c' j ≠ 0) ∧
    pderiv 0 (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ (d + 1)) =
      ∑ j : Fin r, C (c' j) * affineLinearForm (x j) ^ d ∧
    cyclicSignVar d r c' + 1 = cyclicSignVar (d + 1) r c := by
  intro c'
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hc' : ∀ j, c' j ≠ 0 := fun j ↦ mul_ne_zero (hc j) hd_pos.ne'
  have hderiv : pderiv 0 (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ (d + 1)) =
      ∑ j : Fin r, C (c' j) * affineLinearForm (x j) ^ d := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pderiv_C_mul, pderiv_zero_affineLinearForm_pow]
    dsimp [c']
    rw [map_mul]
    ring
  have hsgn_k : ∀ k : ℕ, k ≤ r →
      twistedSign d r c' (k : ℤ) =
        if k < r then twistedSign (d + 1) r c (k : ℤ) else -twistedSign (d + 1) r c (k : ℤ) := by
    intro k hk
    rcases lt_or_eq_of_le hk with hkr | hk_eq
    · simp only [hkr, ↓reduceIte]
      rw [twistedSign_nat_of_lt hkr (d := d) c', twistedSign_nat_of_lt hkr (d := d + 1) c]
      have hsgn_same : 0 < c' ⟨k, hkr⟩ ↔ 0 < c ⟨k, hkr⟩ := by
        dsimp [c']
        exact mul_pos_iff_of_pos_right hd_pos
      by_cases hcpos : 0 < c ⟨k, hkr⟩
      · have hpos' : 0 < c' ⟨k, hkr⟩ := hsgn_same.mpr hcpos
        simp only [hcpos, hpos', ↓reduceIte]
      · have hnot' : ¬ (0 < c' ⟨k, hkr⟩) := fun h ↦ hcpos (hsgn_same.mp h)
        simp only [hcpos, hnot', ↓reduceIte]
    · subst hk_eq
      have hnot_lt : ¬ (k < k) := lt_irrefl k
      simp only [hnot_lt, ↓reduceIte]
      rw [twistedSign_natCast_self hr (d := d) c',
        twistedSign_natCast_self hr (d := d + 1) c]
      have h0 : twistedSign d k c' 0 = twistedSign (d + 1) k c 0 := by
        have h1 := twistedSign_nat_of_lt hr (d := d) c'
        have h2 := twistedSign_nat_of_lt hr (d := d + 1) c
        rw [Int.natCast_zero] at h1 h2
        rw [h1, h2]
        have hsgn_same : 0 < c' ⟨0, hr⟩ ↔ 0 < c ⟨0, hr⟩ := by
          dsimp [c']
          exact mul_pos_iff_of_pos_right hd_pos
        by_cases hcpos : 0 < c ⟨0, hr⟩
        · have hpos' : 0 < c' ⟨0, hr⟩ := hsgn_same.mpr hcpos
          simp only [hcpos, hpos', ↓reduceIte]
        · have hnot' : ¬ (0 < c' ⟨0, hr⟩) := fun h ↦ hcpos (hsgn_same.mp h)
          simp only [hcpos, hnot', ↓reduceIte]
      rw [h0]
      by_cases hd_even : Even d
      · have hd1 : ¬ Even (d + 1) := by simpa [Nat.even_add_one] using hd_even
        simp [hd_even, hd1]
      · have hd1 : Even (d + 1) := by simpa [Nat.even_add_one] using hd_even
        simp [hd_even, hd1]
  have hsum_eq : cyclicSignVar d r c' + 1 = cyclicSignVar (d + 1) r c := by
    rw [cyclicSignVar_def, cyclicSignVar_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have h0_left : (if twistedSign d r c' j₀ ≠ twistedSign d r c' (j₀ + 1) then 1 else 0) = 0 := by
      have ha := hsgn_k j₀.1 j₀.2.le
      have hb := hsgn_k (j₀.1 + 1) (by omega)
      have hnot : ¬ (j₀.1 + 1 < r) := by omega
      simp only [j₀.2, ↓reduceIte, hnot] at ha hb
      have hcast : ((j₀ : ℤ) + 1) = ((j₀.1 + 1 : ℕ) : ℤ) := by omega
      rw [hcast, ha, hb]
      rcases twistedSign_eq_one_or_neg_one (d + 1) r c j₀ with h1 | h1 <;>
        rcases twistedSign_eq_one_or_neg_one (d + 1) r c ((j₀ : ℤ) + 1) with h2 | h2
      · exact absurd (h1.trans h2.symm) hsig
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (h1.trans h2.symm) hsig
    have h1_right :
        (if twistedSign (d + 1) r c j₀ ≠ twistedSign (d + 1) r c (j₀ + 1) then 1 else 0) = 1 := by
      simp only [hsig, ne_eq, not_false_eq_true, ↓reduceIte]
    have hrest :
        ∑ k ∈ Finset.univ.erase j₀,
          (if twistedSign d r c' k ≠ twistedSign d r c' (k + 1) then 1 else 0) =
        ∑ k ∈ Finset.univ.erase j₀,
          (if twistedSign (d + 1) r c k ≠ twistedSign (d + 1) r c (k + 1) then 1 else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkne : k ≠ j₀ := Finset.ne_of_mem_erase hk
      have hk1 : k.1 + 1 < r := by
        have hklt : k.1 < r := k.2
        have hval : k.1 ≠ j₀.1 := Fin.val_ne_of_ne hkne
        omega
      have ha := hsgn_k k.1 k.2.le
      have hb := hsgn_k (k.1 + 1) hk1.le
      have hcast : ((k : ℤ) + 1) = ((k.1 + 1 : ℕ) : ℤ) := by omega
      rw [hcast, ha, hb]
      simp only [k.2, hk1, ↓reduceIte]
    rw [h0_left, h1_right, hrest]
    omega
  exact ⟨hc', hderiv, hsum_eq⟩

private lemma realFactorCount_sum_affineLinearForm_pow_of_cyclicSignVar_zero {d r : ℕ}
    (hr : 2 ≤ r) {x c : Fin r → ℝ} (hx : StrictMono x) (hc : ∀ j : Fin r, c j ≠ 0)
    (h0 : cyclicSignVar d r c = 0) :
    realFactorCount (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ d) = 0 := by
  have hrpos : 0 < r := by omega
  have heven : Even d := (even_cyclicSignVar_iff hrpos c).mp (by simp [h0])
  have hall : ∀ k : ℕ, k ≤ r → twistedSign d r c (k : ℤ) = twistedSign d r c 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hkr : k < r := by omega
      have hzero : (if twistedSign d r c ((⟨k, hkr⟩ : Fin r) : ℤ) ≠
          twistedSign d r c (((⟨k, hkr⟩ : Fin r) : ℤ) + 1) then 1 else 0) = 0 := by
        by_contra hne
        have hpos : 0 < cyclicSignVar d r c := by
          rw [cyclicSignVar_def]
          exact Finset.sum_pos' (fun _ _ ↦ by positivity)
            ⟨⟨k, hkr⟩, Finset.mem_univ _, by split_ifs at hne ⊢ <;> omega⟩
        omega
      have hstep : twistedSign d r c ((⟨k, hkr⟩ : Fin r) : ℤ) =
          twistedSign d r c (((⟨k, hkr⟩ : Fin r) : ℤ) + 1) := by
        by_contra hdiff
        simp [hdiff] at hzero
      have hcast : ((⟨k, hkr⟩ : Fin r) : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by
        simp
      rw [hcast] at hstep
      exact hstep.symm.trans (ih hkr.le)
  have hsgn_same : ∀ j : Fin r, (0 < c j ↔ 0 < c ⟨0, hrpos⟩) := by
    intro j
    have heq := hall j.1 j.2.le
    rw [twistedSign_of_nat c j, ← Int.natCast_zero, twistedSign_nat_of_lt hrpos c] at heq
    by_cases ha : 0 < c j <;> by_cases hb : 0 < c ⟨0, hrpos⟩
    · exact iff_of_true ha hb
    · simp [ha, hb] at heq
    · simp [ha, hb] at heq
    · exact iff_of_false ha hb
  let s : ℝ := if 0 < c ⟨0, hrpos⟩ then 1 else -1
  have hsc : ∀ j : Fin r, 0 < s * c j := by
    intro j
    by_cases hpos : 0 < c ⟨0, hrpos⟩
    · have hj : 0 < c j := (hsgn_same j).mpr hpos
      simpa [s, hpos]
    · have hnj : c j < 0 := lt_of_le_of_ne (not_lt.mp ((hsgn_same j).not.mpr hpos)) (hc j)
      simpa [s, hpos] using neg_pos.mpr hnj
  let F := ∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ d
  have hF_hom : F.IsHomogeneous d := isHomogeneous_sum_affineLinearForm_pow d c x
  have hF_eval : ∀ w : Fin 2 → ℝ, w ≠ 0 → eval w F ≠ 0 := by
    intro w hw hFw
    have hw_or : eval w (affineLinearForm (x ⟨0, hrpos⟩)) ≠ 0 ∨
        eval w (affineLinearForm (x ⟨1, hr⟩)) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have h0_eq : w 0 + x ⟨0, hrpos⟩ * w 1 = 0 := by
        simpa [affineLinearForm_eq, eval_add, eval_mul, eval_C, eval_X] using hboth.1
      have h1_eq : w 0 + x ⟨1, hr⟩ * w 1 = 0 := by
        simpa [affineLinearForm_eq, eval_add, eval_mul, eval_C, eval_X] using hboth.2
      have hne_x : x ⟨0, hrpos⟩ ≠ x ⟨1, hr⟩ :=
        (hx (Fin.lt_def.mpr (by simp))).ne
      have hw1 : w 1 = 0 := by
        have hsub : (x ⟨0, hrpos⟩ - x ⟨1, hr⟩) * w 1 = 0 := by linarith
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne_x)
      have hw0 : w 0 = 0 := by
        rw [hw1, mul_zero, add_zero] at h0_eq
        exact h0_eq
      apply hw
      ext i
      fin_cases i <;> simp [hw0, hw1]
    have hnonneg : ∀ j : Fin r, 0 ≤ s * (c j * eval w (affineLinearForm (x j)) ^ d) := by
      intro j
      have hpow : 0 ≤ eval w (affineLinearForm (x j)) ^ d := heven.pow_nonneg _
      have hmul : s * (c j * eval w (affineLinearForm (x j)) ^ d) =
          (s * c j) * eval w (affineLinearForm (x j)) ^ d := by ring
      rw [hmul]
      exact mul_nonneg (hsc j).le hpow
    have hpos_term : ∃ j : Fin r, 0 < s * (c j * eval w (affineLinearForm (x j)) ^ d) := by
      rcases hw_or with h0_ne | h1_ne
      · refine ⟨⟨0, hrpos⟩, ?_⟩
        have hpow : 0 < eval w (affineLinearForm (x ⟨0, hrpos⟩)) ^ d :=
          heven.pow_pos h0_ne
        have hmul : s * (c ⟨0, hrpos⟩ * eval w (affineLinearForm (x ⟨0, hrpos⟩)) ^ d) =
            (s * c ⟨0, hrpos⟩) * eval w (affineLinearForm (x ⟨0, hrpos⟩)) ^ d := by ring
        rw [hmul]
        exact mul_pos (hsc ⟨0, hrpos⟩) hpow
      · refine ⟨⟨1, hr⟩, ?_⟩
        have hpow : 0 < eval w (affineLinearForm (x ⟨1, hr⟩)) ^ d :=
          heven.pow_pos h1_ne
        have hmul : s * (c ⟨1, hr⟩ * eval w (affineLinearForm (x ⟨1, hr⟩)) ^ d) =
            (s * c ⟨1, hr⟩) * eval w (affineLinearForm (x ⟨1, hr⟩)) ^ d := by ring
        rw [hmul]
        exact mul_pos (hsc ⟨1, hr⟩) hpow
    have hsF : 0 < s * eval w F := by
      simp only [F, eval_sum, eval_mul, eval_C, eval_pow, Finset.mul_sum]
      exact Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨hpos_term.choose, Finset.mem_univ _,
        hpos_term.choose_spec⟩
    rw [hFw, mul_zero] at hsF
    exact lt_irrefl 0 hsF
  have hfac := realFactorCount_eq_of_factorization (k := 0) (v := Fin.elim0)
    (fun i ↦ i.elim0) hF_hom hF_eval
  simpa using hfac

/-- **Reznick's cyclic sign-variation bound** (Reznick 2013, Theorem 3.2): for `r \ge 2`,
strictly increasing shifts `x_0 < \dots < x_{r-1}`, and nonzero coefficients `c_j`,
`\tau(\sum_{j=0}^{r-1} c_j (X + x_j Y)^d) \le \sigma_d(c)`. -/
theorem realFactorCount_sum_affineLinearForm_pow_le_cyclicSignVar (d : ℕ) {r : ℕ} (hr : 2 ≤ r)
    {x : Fin r → ℝ} (hx : StrictMono x) (c : Fin r → ℝ) (hc : ∀ j : Fin r, c j ≠ 0) :
    realFactorCount (∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ d) ≤ cyclicSignVar d r c := by
  induction d generalizing c with
  | zero =>
    let F := ∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ 0
    by_cases h0 : F = 0
    · change realFactorCount F ≤ cyclicSignVar 0 r c
      rw [h0, realFactorCount_zero]
      exact Nat.zero_le _
    · exact (realFactorCount_le_totalDegree (isHomogeneous_sum_affineLinearForm_pow 0 c x)
        h0).trans (Nat.zero_le _)
  | succ d ih =>
    let F := ∑ j : Fin r, C (c j) * affineLinearForm (x j) ^ (d + 1)
    by_cases hge : d + 1 ≤ cyclicSignVar (d + 1) r c
    · by_cases h0 : F = 0
      · change realFactorCount F ≤ cyclicSignVar (d + 1) r c
        rw [h0, realFactorCount_zero]
        exact Nat.zero_le _
      · exact (realFactorCount_le_totalDegree (isHomogeneous_sum_affineLinearForm_pow (d + 1) c x)
          h0).trans hge
    · rw [not_le] at hge
      by_cases hsig0 : cyclicSignVar (d + 1) r c = 0
      · rw [hsig0]
        exact (realFactorCount_sum_affineLinearForm_pow_of_cyclicSignVar_zero hr hx hc hsig0).le
      · have hpos : 0 < cyclicSignVar (d + 1) r c := Nat.pos_of_ne_zero hsig0
        have hex : ∃ j₀ : Fin r, twistedSign (d + 1) r c j₀ ≠ twistedSign (d + 1) r c (j₀ + 1) := by
          by_contra hnone
          push Not at hnone
          have h0 : cyclicSignVar (d + 1) r c = 0 := by
            rw [cyclicSignVar_def]
            exact Finset.sum_eq_zero fun j _ ↦ by simp [hnone j]
          exact hsig0 h0
        obtain ⟨j₀, hj₀_sig⟩ := hex
        have hrpos : 0 < r := by omega
        by_cases hjlt : j₀.1 + 1 < r
        · obtain ⟨hc', hderiv, hvar⟩ := cyclicSignVar_dirDerivX_step hx hc j₀ hjlt hj₀_sig
          dsimp only at hc' hderiv hvar
          have hvar_le : cyclicSignVar d r (fun j ↦ c j * ((d + 1 : ℕ) : ℝ) *
              (x j - (x j₀ + x ⟨j₀.1 + 1, hjlt⟩) / 2)) ≤ d := by omega
          have hDF_ne : dirDerivX ((x j₀ + x ⟨j₀.1 + 1, hjlt⟩) / 2) F ≠ 0 := by
            rw [hderiv]
            exact sum_affineLinearForm_pow_ne_zero_of_cyclicSignVar_le hrpos hx hc' hvar_le
          have hrolle := realFactorCount_le_dirDerivX_succ
            (isHomogeneous_sum_affineLinearForm_pow (d + 1) c x) hDF_ne
          have hrec := ih _ hc'
          rw [hderiv] at hrolle
          omega
        · have hj_eq : j₀.1 + 1 = r := by
            have := j₀.2
            omega
          obtain ⟨hc', hderiv, hvar⟩ := cyclicSignVar_pderiv_zero_step hrpos hc j₀ hj_eq hj₀_sig
          dsimp only at hc' hderiv hvar
          have hvar_le : cyclicSignVar d r (fun j ↦ c j * ((d + 1 : ℕ) : ℝ)) ≤ d := by omega
          have hpF_ne : pderiv 0 F ≠ 0 := by
            rw [hderiv]
            exact sum_affineLinearForm_pow_ne_zero_of_cyclicSignVar_le hrpos hx hc' hvar_le
          have hrolle := realFactorCount_le_pderiv_zero_succ
            (isHomogeneous_sum_affineLinearForm_pow (d + 1) c x) hpF_ne
          have hrec := ih _ hc'
          rw [hderiv] at hrolle
          omega

/-! ### 3. Minimal Nonzero Decompositions and Sylvester–Reznick Theorem -/

/-- The real Waring length equals the infimum over decompositions with strictly nonzero
coefficients `c_j \in \mathbb{R} \setminus \{0\}`. -/
theorem realWaringLength_eq_sInf_nonzero {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    realWaringLength F d = sInf { r : ℕ | ∃ (c : Fin r → ℝ) (v : Fin r → (Fin 2 → ℝ)),
      (∀ j, c j ≠ 0) ∧ (∀ j, v j ≠ 0) ∧ F = ∑ j : Fin r, C (c j) * linearForm (v j) ^ d } := by
  let S₁ : Set ℕ := { r : ℕ | HasWaringDecomp F d r }
  let S₂ : Set ℕ := { r : ℕ | ∃ (c : Fin r → ℝ) (v : Fin r → (Fin 2 → ℝ)),
    (∀ j, c j ≠ 0) ∧ (∀ j, v j ≠ 0) ∧ F = ∑ j : Fin r, C (c j) * linearForm (v j) ^ d }
  have hS₂_sub : S₂ ⊆ S₁ := fun _ ⟨c, v, _, hv, hsum⟩ ↦ ⟨c, v, hv, hsum⟩
  have hmin_mem : ∀ r ∈ S₁, ∃ r' ∈ S₂, r' ≤ r := by
    rintro r ⟨c, v, hv, hsum⟩
    let supp : Finset (Fin r) := Finset.univ.filter fun j ↦ c j ≠ 0
    let e : Fin supp.card ≃ supp := (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
    refine ⟨supp.card, ⟨fun j ↦ c (e j).1, fun j ↦ v (e j).1,
      fun j ↦ (Finset.mem_filter.mp (e j).2).2, fun j ↦ hv (e j).1, ?_⟩, ?_⟩
    · rw [hsum]
      symm
      rw [Fintype.sum_equiv e (fun j ↦ C (c (e j).1) * linearForm (v (e j).1) ^ d)
          (fun j : supp ↦ C (c j.1) * linearForm (v j.1) ^ d) (fun _ ↦ rfl),
        Finset.sum_coe_sort supp (fun j ↦ C (c j) * linearForm (v j) ^ d)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      have hc0 : c j = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [hc0]
    · exact (Finset.card_filter_le _ _).trans_eq (by simp)
  obtain ⟨c₀, v₀, hv₀, hsum₀⟩ := hasWaringDecomp_realWaringLength hF
  obtain ⟨r₂, hr₂, hr₂_le⟩ := hmin_mem (realWaringLength F d) ⟨c₀, v₀, hv₀, hsum₀⟩
  rw [realWaringLength_def, waringRank_def] at hr₂_le ⊢
  change sInf S₁ = sInf S₂
  exact le_antisymm (Nat.sInf_le (hS₂_sub (Nat.sInf_mem ⟨r₂, hr₂⟩)))
    ((Nat.sInf_le hr₂).trans hr₂_le)

private lemma realWaringLength_min_nonzero_aux {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    ∃ (c : Fin (realWaringLength F d) → ℝ) (v : Fin (realWaringLength F d) → (Fin 2 → ℝ)),
      (∀ j, c j ≠ 0) ∧ (∀ j, v j ≠ 0) ∧
      (∀ i j, i ≠ j → v i 0 * v j 1 ≠ v j 0 * v i 1) ∧
      F = ∑ j : Fin (realWaringLength F d), C (c j) * linearForm (v j) ^ d := by
  obtain ⟨c, v, hv, hsum⟩ := hasWaringDecomp_realWaringLength hF
  let r := realWaringLength F d
  have hc : ∀ j : Fin r, c j ≠ 0 := by
    intro j hc0
    let rest := Finset.univ.erase j
    let e : Fin rest.card ≃ rest := (Fintype.equivFinOfCardEq (Fintype.card_coe rest)).symm
    have hcard : rest.card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have hle : r ≤ rest.card := by
      refine realWaringLength_le_of_sum (fun i ↦ c (e i).1) (fun i ↦ v (e i).1)
        (fun i ↦ hv (e i).1) ?_
      rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hc0, map_zero, zero_mul,
        zero_add]
      symm
      rw [Fintype.sum_equiv e (fun i ↦ C (c (e i).1) * linearForm (v (e i).1) ^ d)
          (fun x : rest ↦ C (c x.1) * linearForm (v x.1) ^ d) (fun _ ↦ rfl),
        Finset.sum_coe_sort rest (fun x ↦ C (c x) * linearForm (v x) ^ d)]
    have hr_pos : 0 < r := Fin.pos j
    omega
  have hpair : ∀ i j : Fin r, i ≠ j → v i 0 * v j 1 ≠ v j 0 * v i 1 := by
    intro i j hij hprop
    have hex_scale : ∃ a : ℝ, v j = a • v i := by
      by_cases hi0 : v i 0 = 0
      · have hi1 : v i 1 ≠ 0 := by
          intro hi1
          apply hv i
          ext k
          fin_cases k <;> simp [hi0, hi1]
        have hj0 : v j 0 = 0 := by
          have : v j 0 * v i 1 = 0 := by simpa [hi0] using hprop.symm
          exact (mul_eq_zero.mp this).resolve_right hi1
        refine ⟨v j 1 / v i 1, ?_⟩
        ext k
        fin_cases k
        · simp [hi0, hj0]
        · simp [div_mul_cancel₀ _ hi1]
      · refine ⟨v j 0 / v i 0, ?_⟩
        ext k
        fin_cases k
        · simp [div_mul_cancel₀ _ hi0]
        · have hvj1 : v j 1 = (v j 0 / v i 0) * v i 1 := by
            field_simp [hi0]
            linarith [hprop]
          simpa [Pi.smul_apply, smul_eq_mul] using hvj1
    obtain ⟨a, ha⟩ := hex_scale
    let rest := Finset.univ.erase j
    let e : Fin rest.card ≃ rest := (Fintype.equivFinOfCardEq (Fintype.card_coe rest)).symm
    have hcard : rest.card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have hle : r ≤ rest.card := by
      refine realWaringLength_le_of_sum
        (fun k ↦ if (e k).1 = i then c i + c j * a ^ d else c (e k).1)
        (fun k ↦ v (e k).1) (fun k ↦ hv (e k).1) ?_
      have hj_term : C (c j) * linearForm (v j) ^ d =
          C (c j * a ^ d) * linearForm (v i) ^ d := by
        rw [ha, linearForm_smul, mul_pow, ← map_pow, map_mul]
        ring
      have hi_mem : i ∈ rest := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase rest _ hi_mem, hj_term]
      have hcomb : C (c j * a ^ d) * linearForm (v i) ^ d +
          C (c i) * linearForm (v i) ^ d =
          C (c i + c j * a ^ d) * linearForm (v i) ^ d := by
        rw [map_add]
        ring
      rw [← add_assoc, hcomb]
      symm
      rw [Fintype.sum_equiv e
          (fun k ↦ C (if (e k).1 = i then c i + c j * a ^ d else c (e k).1) *
            linearForm (v (e k).1) ^ d)
          (fun x : rest ↦
            C (if x.1 = i then c i + c j * a ^ d else c x.1) * linearForm (v x.1) ^ d)
          (fun _ ↦ rfl),
        Finset.sum_coe_sort rest
          (fun x ↦ C (if x = i then c i + c j * a ^ d else c x) * linearForm (v x) ^ d),
        ← Finset.add_sum_erase rest _ hi_mem]
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [Finset.ne_of_mem_erase hk]
    have hr_pos : 0 < r := Fin.pos j
    omega
  exact ⟨c, v, hc, hv, hpair, hsum⟩

/-- Every nonzero degree-`d` homogeneous binary form admits a minimal real Waring decomposition of
length `L_{\mathbb{R}}(F)` with nonzero coefficients and pairwise nonproportional linear forms. -/
theorem exists_minimal_waringDecomp_nonzero {F : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    ∃ (c : Fin (realWaringLength F d) → ℝ) (v : Fin (realWaringLength F d) → (Fin 2 → ℝ)),
      (∀ j, c j ≠ 0) ∧ (∀ j, v j ≠ 0) ∧
      (∀ i j, i ≠ j → v i 0 * v j 1 ≠ v j 0 * v i 1) ∧
      F = ∑ j : Fin (realWaringLength F d), C (c j) * linearForm (v j) ^ d :=
  realWaringLength_min_nonzero_aux hF

/-- **Theorem 2.4 (Sylvester–Reznick inequality, sharp form)**: for any nonzero homogeneous binary
form `F \in \mathbb{R}[X, Y]_d` that is not a scalar multiple `c L^d` of a `d`-th power of a real
linear form, `\tau(F) \le L_{\mathbb{R}}(F)`. -/
theorem sylvester_reznick {d : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d)
    (hne : F ≠ 0) (hnot : ∀ (a : ℝ) (v : Fin 2 → ℝ), F ≠ C a * linearForm v ^ d) :
    realFactorCount F ≤ realWaringLength F d := by
  obtain ⟨c, v, hc, hv, hpair, hsum⟩ := exists_minimal_waringDecomp_nonzero hF
  let r := realWaringLength F d
  have hr : 2 ≤ r := by
    by_contra hlt
    rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
    · have h0 : F = 0 := by
        rw [hsum]
        exact Finset.sum_eq_zero fun j _ ↦ False.elim (by have := j.2; omega)
      exact hne h0
    · let e : Fin 1 ≃ Fin r := finCongr hr1.symm
      have h1 : F = C (c (e 0)) * linearForm (v (e 0)) ^ d := by
        rw [hsum]
        symm
        rw [← Fin.sum_univ_one (fun j ↦ C (c (e j)) * linearForm (v (e j)) ^ d),
          Fintype.sum_equiv e (fun j ↦ C (c (e j)) * linearForm (v (e j)) ^ d)
            (fun j ↦ C (c j) * linearForm (v j) ^ d) (fun _ ↦ rfl)]
      exact hnot (c (e 0)) (v (e 0)) h1
  let bad : Finset ℝ := Finset.univ.image fun j : Fin r ↦ -(v j 0 / v j 1)
  obtain ⟨k, _, hk⟩ := (Set.infinite_univ (α := ℝ)).exists_notMem_finset bad
  have hα : ∀ j : Fin r, v j 0 + k * v j 1 ≠ 0 := by
    intro j hzero
    by_cases hv1 : v j 1 = 0
    · apply hv j
      ext i
      fin_cases i
      · simpa [hv1] using hzero
      · exact hv1
    · apply hk
      refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
      field_simp [hv1]
      linarith
  let α : Fin r → ℝ := fun j ↦ v j 0 + k * v j 1
  let t : Fin r → ℝ := fun j ↦ v j 1 / α j
  have ht : Function.Injective t := by
    intro i j hij
    by_contra hne_ij
    have hcross : v i 1 * α j = v j 1 * α i := (div_eq_div_iff (hα i) (hα j)).mp hij
    dsimp [α] at hcross
    exact hpair i j hne_ij (by linarith)
  let σ : Equiv.Perm (Fin r) := Tuple.sort t
  have hx : StrictMono (t ∘ σ) :=
    (Tuple.monotone_sort t).strictMono_of_injective (ht.comp σ.injective)
  let c' : Fin r → ℝ := fun j ↦ c (σ j) * α (σ j) ^ d
  have hc' : ∀ j : Fin r, c' j ≠ 0 := fun j ↦
    mul_ne_zero (hc (σ j)) (pow_ne_zero d (hα (σ j)))
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then k else 1)
  have hF'_eq : linearSubst M F =
      ∑ j : Fin r, C (c' j) * affineLinearForm ((t ∘ σ) j) ^ d := by
    rw [hsum, map_sum]
    rw [Fintype.sum_equiv σ.symm
      (fun i ↦ linearSubst M (C (c i) * linearForm (v i) ^ d))
      (fun j ↦ linearSubst M (C (c (σ j)) * linearForm (v (σ j)) ^ d))
      (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, algHom_C, MvPolynomial.algebraMap_eq, map_pow]
    have hM00 : M 0 0 = 1 := by simp [M]
    have hM01 : M 0 1 = 0 := by simp [M]
    have hM10 : M 1 0 = k := by simp [M]
    have hM11 : M 1 1 = 1 := by simp [M]
    have hlin_eq : linearSubst M (linearForm (v (σ j))) =
        C (α (σ j)) * affineLinearForm (t (σ j)) := by
      simp only [linearForm_def, Fin.sum_univ_two, map_add, map_mul, algHom_C,
        MvPolynomial.algebraMap_eq, linearSubst_X, affineLinearForm_eq,
        hM00, hM01, hM10, hM11, map_one, one_mul, map_zero, zero_mul, add_zero]
      have hdiv : α (σ j) * t (σ j) = v (σ j) 1 := mul_div_cancel₀ _ (hα (σ j))
      have hC : (C (α (σ j)) : MvPolynomial (Fin 2) ℝ) * C (t (σ j)) = C (v (σ j) 1) := by
        rw [← map_mul, hdiv]
      have hαC :
          (C (α (σ j)) : MvPolynomial (Fin 2) ℝ) = C (v (σ j) 0) + C k * C (v (σ j) 1) := by
        dsimp only [α]
        simp only [map_add, map_mul]
      simp only [mul_add]
      rw [← mul_assoc (C (α (σ j))), hC, hαC]
      ring
    rw [hlin_eq, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    rfl
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [M]
  rw [← realFactorCount_linearSubst hdet hF, hF'_eq]
  exact (realFactorCount_sum_affineLinearForm_pow_le_cyclicSignVar d hr hx c' hc').trans
    (cyclicSignVar_le d r c')

/-- Counterexample to the literal unscaled phrasing of Theorem 2.4 (`thm:reznick`,
`main.tex:390`) where `F` is assumed only not to be a `d`-th power `L^d` rather than a scalar
multiple `c L^d`: for `F = -X^2 \in \mathbb{R}[X, Y]_2`, `F` is nonzero and is not `L^2` for any
real linear form `L`, yet `\tau(F) = 2 > 1 = L_{\mathbb{R}}(F)`. -/
theorem counterexample_thm_reznick_neg_sq :
    let F : MvPolynomial (Fin 2) ℝ := -(X 0 ^ 2)
    F.IsHomogeneous 2 ∧ F ≠ 0 ∧ (∀ v : Fin 2 → ℝ, F ≠ linearForm v ^ 2) ∧
      realFactorCount F = 2 ∧ realWaringLength F 2 = 1 ∧
      ¬ (realFactorCount F ≤ realWaringLength F 2) := by
  intro F
  have hF_hom : F.IsHomogeneous 2 := (isHomogeneous_X_pow (0 : Fin 2) 2).neg
  have hF_ne : F ≠ 0 := by
    intro h0
    have hev := congrArg (eval ![1, 0]) h0
    simp [F] at hev
  have hnot_pow : ∀ v : Fin 2 → ℝ, F ≠ linearForm v ^ 2 := by
    intro v heq
    have hev := congrArg (eval ![1, 0]) heq
    simp [F, linearForm_def, Fin.sum_univ_two] at hev
    nlinarith [sq_nonneg (v 0)]
  have hcount : realFactorCount F = 2 := by
    have hL0 : (linearForm ![1, 0] : MvPolynomial (Fin 2) ℝ) = X 0 := by
      simp [linearForm_def, Fin.sum_univ_two]
    have hv0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hX0_ne : (X 0 : MvPolynomial (Fin 2) ℝ) ≠ 0 := by
      rw [← hL0, ne_eq, linearForm_eq_zero_iff]
      exact hv0
    have hX0_hom : (X 0 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := isHomogeneous_X ℝ 0
    have hc1 : realFactorCount (X 0 : MvPolynomial (Fin 2) ℝ) = 1 := by
      rw [← hL0]
      exact realFactorCount_linearForm hv0
    dsimp [F]
    rw [realFactorCount_neg, sq, realFactorCount_mul hX0_hom hX0_hom hX0_ne hX0_ne, hc1]
  have hwaring : realWaringLength F 2 = 1 := by
    rw [realWaringLength_def]
    refine le_antisymm ?_ ((le_waringRank_iff hF_hom).mpr fun r ⟨_, _, _, heq⟩ ↦ ?_)
    · rw [← realWaringLength_def]
      refine realWaringLength_le_of_sum ![-1] ![![1, 0]]
        (fun i h ↦ by have h1 := congrFun h (0 : Fin 2); simp at h1) ?_
      simp [F, linearForm_def, Fin.sum_univ_two]
    · by_contra hlt
      obtain rfl : r = 0 := by omega
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at heq
      exact hF_ne heq
  refine ⟨hF_hom, hF_ne, hnot_pow, hcount, hwaring, ?_⟩
  omega

end Papers.arxiv_2608_28274
