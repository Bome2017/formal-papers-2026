module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28186.Defs
public import Papers.arxiv_2610_28186.SeriesTools
public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.CorePartition
public import PaperLib.Combinatorics.Young.CoreSeries
public import PaperLib.Combinatorics.Enumerative.Partition
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abacus Coordinates, Core–Quotient Charges, BG-Rank Decomposition, and Integer Crank

Abacus-coordinate infrastructure for Section 2.1 and Section 2.2 of `arXiv:2610.28186`, bridging
the paper's $1$-indexed $\beta$-set $\mathcal{B}_\lambda = \{\lambda_i - i : i \ge 1\}$ and
zero-sum $h$-runner charges $(c_0, \dots, c_{h-1})$ to `PaperLib.Combinatorics.Young.Abacus`.

## Main declarations

- `negOnePow`: total integer parity sign $(-1)^z \in \{1, -1\}$.
- `paperBetaSet`, `paperRunner`, `paperCharge`, `paperQuotient`, `paperCore`: paper $1$-indexed
  $\beta$-set, $h$-abacus runners, runner charges, $h$-quotient, and $h$-core.
- `ZeroSumCharge`, `coreChargeEquiv`, `paperCoreQuotientEquiv`: bijections between $h$-cores and
  zero-sum charge vectors, and between Young diagrams and
  `ZeroSumCharge h × (Fin h → YoungDiagram)`.
- `two_mul_card_core_eq`, `card_eq_core_add_mul_sum_paperQuotient`: core and partition size
  formulas (Equation `eq:core-size`).
- `two_mul_bgRank_eq_sum_beta`, `two_mul_bgRank_eq_finsum`, `sigmaCharge`, `betaCharge`,
  `bgRank_core_five`, `bgRank_five_decomposition`: BG-rank $\beta$-set formula and five-core
  BG-rank decomposition (Equations `eq:beta-bg`, `eq:sigma-beta`, `eq:bg-decomposition`).
- `bgPartitionCount`, `bgSeriesPlus`, `bgSeriesMinus`, `bipartitionTotalCount`,
  `bgPartitionCount_eq_pairs`, `bgSeriesPlus_eq`, `bgSeriesMinus_eq`: two-core BG-rank
  generating function and bipartition identity (Equations `eq:P-def`, `eq:bg-pairs`).
- `paperCharge_five_eq_contentCount_sub`, `fiveCoreCrank_eq_charges`,
  `fiveCoreCrank_eq_fiveCore`: content-count difference formula for runner charges and integer
  five-core crank identity (Equations `eq:residue-charges`, `eq:integer-crank`).

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 2.1
  and Section 2.2: Equations `eq:levels`, `eq:core-size`, `eq:beta-bg`, `eq:sigma-beta`,
  `eq:bg-decomposition`, `eq:P-def`, `eq:bg-pairs`, `eq:residue-charges`, and `eq:integer-crank`.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial

/-! ### Integer parity sign `negOnePow` -/

/-- The integer sign $(-1)^z \in \{1, -1\}$, returning $1$ for even $z$ and $-1$ for odd $z$. -/
def negOnePow (z : ℤ) : ℤ :=
  if Even z then 1 else -1

/-- Definitional formula for `negOnePow`. -/
lemma negOnePow_def (z : ℤ) : negOnePow z = if Even z then 1 else -1 := by rfl

@[simp] lemma negOnePow_zero : negOnePow 0 = 1 := by simp [negOnePow_def]
@[simp] lemma negOnePow_one : negOnePow 1 = -1 := by simp [negOnePow_def]

lemma negOnePow_even {z : ℤ} (hz : Even z) : negOnePow z = 1 := by simp [negOnePow_def, hz]

lemma negOnePow_odd {z : ℤ} (hz : Odd z) : negOnePow z = -1 := by
  simp [negOnePow_def, Int.not_even_iff_odd.mpr hz]

lemma negOnePow_eq_one_or_neg_one (z : ℤ) : negOnePow z = 1 ∨ negOnePow z = -1 := by
  rw [negOnePow_def]; split_ifs <;> simp

@[simp] lemma negOnePow_neg (z : ℤ) : negOnePow (-z) = negOnePow z := by simp [negOnePow_def]

@[simp]
lemma negOnePow_add (a b : ℤ) : negOnePow (a + b) = negOnePow a * negOnePow b := by
  simp only [negOnePow_def, Int.even_add]
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb]

@[simp]
lemma negOnePow_sub (a b : ℤ) : negOnePow (a - b) = negOnePow a * negOnePow b := by
  rw [sub_eq_add_neg, negOnePow_add, negOnePow_neg]

lemma negOnePow_mul_negOnePow (a b : ℤ) : negOnePow a * negOnePow b = negOnePow (a + b) :=
  (negOnePow_add a b).symm

@[simp]
lemma negOnePow_mul_self (z : ℤ) : negOnePow z * negOnePow z = 1 := by
  rcases negOnePow_eq_one_or_neg_one z with h | h <;> simp [h]

@[simp] lemma negOnePow_sq (z : ℤ) : negOnePow z ^ 2 = 1 := by rw [sq, negOnePow_mul_self]

@[simp]
lemma negOnePow_natCast (n : ℕ) : negOnePow (n : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, negOnePow_add, negOnePow_one, ih, pow_succ]

@[simp] lemma negOnePow_two_mul (z : ℤ) : negOnePow (2 * z) = 1 := negOnePow_even ⟨z, by ring⟩

lemma negOnePow_odd_mul {k : ℤ} (hk : Odd k) (z : ℤ) : negOnePow (k * z) = negOnePow z := by
  rcases hk with ⟨m, rfl⟩
  rw [show (2 * m + 1) * z = 2 * (m * z) + z by ring, negOnePow_add, negOnePow_two_mul, one_mul]

lemma negOnePow_eq_intNegOnePow (z : ℤ) : negOnePow z = (Int.negOnePow z : ℤ) := by
  rw [negOnePow_def]
  by_cases hz : Even z
  · simp [hz, Int.negOnePow_even _ hz]
  · simp [hz, Int.negOnePow_odd _ (Int.not_even_iff_odd.mp hz)]

lemma negOnePow_eq_zpow (z : ℤ) : negOnePow z = (((-1 : ℤˣ) ^ z : ℤˣ) : ℤ) := by
  rw [negOnePow_eq_intNegOnePow, Int.negOnePow_def]

lemma prod_negOnePow {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, negOnePow (f i) = negOnePow (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, negOnePow_add]

/-! ### Paper beta-set, runner charges, quotients, and cores -/

/-- The paper's $1$-indexed beta-set $\mathcal{B}_\mu = \{\mu_i - i : i \ge 1\}$ of a Young
diagram $\mu$, equal to `μ.shiftedBetaSet (-1)`. -/
def paperBetaSet (μ : YoungDiagram) : Set ℤ :=
  μ.shiftedBetaSet (-1)

/-- Definitional formula for `paperBetaSet`. -/
lemma paperBetaSet_def (μ : YoungDiagram) : paperBetaSet μ = μ.shiftedBetaSet (-1) := by rfl

/-- Membership characterization for `paperBetaSet`: $b \in \mathcal{B}_\mu$ iff
$b = \mu_i - (i + 1)$ for some $0$-indexed row $i \in \mathbb{N}$. -/
@[simp]
lemma mem_paperBetaSet_iff {μ : YoungDiagram} {b : ℤ} :
    b ∈ paperBetaSet μ ↔ ∃ i : ℕ, (μ.rowLen i : ℤ) - (i + 1 : ℤ) = b := by
  rw [paperBetaSet_def, YoungDiagram.mem_shiftedBetaSet_iff]
  refine exists_congr fun i ↦ ?_
  rw [YoungDiagram.intBetaNumber_apply]; omega

lemma paperBetaSet_bot : paperBetaSet ⊥ = {b : ℤ | b < 0} := by
  rw [paperBetaSet_def, YoungDiagram.shiftedBetaSet_bot]
  ext b; simp only [Set.mem_ofPred_eq]; omega

lemma paperBetaSet_inj {μ₁ μ₂ : YoungDiagram} :
    paperBetaSet μ₁ = paperBetaSet μ₂ ↔ μ₁ = μ₂ := by
  rw [paperBetaSet_def, paperBetaSet_def, YoungDiagram.shiftedBetaSet_inj]; simp

/-- Runner $r$ of the paper's $h$-abacus of $\mu$:
$B_r(\mu) = \{k \in \mathbb{Z} : r + h k \in \mathcal{B}_\mu\}$. -/
def paperRunner (h : ℕ) (μ : YoungDiagram) (r : Fin h) : Set ℤ :=
  {k : ℤ | (r.1 : ℤ) + (h : ℤ) * k ∈ paperBetaSet μ}

/-- Definitional formula for `paperRunner`. -/
lemma paperRunner_def (h : ℕ) (μ : YoungDiagram) (r : Fin h) :
    paperRunner h μ r = {k : ℤ | (r.1 : ℤ) + (h : ℤ) * k ∈ paperBetaSet μ} := by rfl

/-- Membership characterization for `paperRunner`. -/
@[simp]
lemma mem_paperRunner_iff {h : ℕ} {μ : YoungDiagram} {r : Fin h} {k : ℤ} :
    k ∈ paperRunner h μ r ↔ (r.1 : ℤ) + (h : ℤ) * k ∈ paperBetaSet μ := by exact Iff.rfl

private def shiftFin (h : ℕ) (hh : 1 ≤ h) : Fin h ≃ Fin h where
  toFun r := if hr : r.1 + 1 < h then ⟨r.1 + 1, hr⟩ else ⟨0, hh⟩
  invFun s := if hs : 0 < s.1 then ⟨s.1 - 1, by omega⟩ else ⟨h - 1, by omega⟩
  left_inv r := by
    rcases r with ⟨r, hr_lt⟩; dsimp only
    by_cases hr : r + 1 < h
    · simp [hr]
    · simp only [hr, ↓reduceDIte, lt_self_iff_false]
      exact Fin.ext (by dsimp; omega)
  right_inv s := by
    rcases s with ⟨s, hs_lt⟩; dsimp only
    by_cases hs : 0 < s
    · have hlt : s - 1 + 1 < h := by omega
      simp only [hs, ↓reduceDIte, hlt]
      exact Fin.ext (by dsimp; omega)
    · have hge : ¬ (h - 1 + 1 < h) := by omega
      simp only [hs, ↓reduceDIte, hge]
      exact Fin.ext (by dsimp; omega)

/-- The paper's $h$-abacus runner charge $c_r(\mu)$ ($0 \le r < h$), obtained by cyclically
shifting `YoungDiagram.pAbacusCharge`. -/
noncomputable def paperCharge (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) (r : Fin h) : ℤ :=
  if hr : r.1 + 1 < h then μ.pAbacusCharge h hh ⟨r.1 + 1, hr⟩ + 1
  else μ.pAbacusCharge h hh ⟨0, hh⟩

/-- Definitional formula for `paperCharge`. -/
lemma paperCharge_def (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) (r : Fin h) :
    paperCharge h hh μ r =
      if hr : r.1 + 1 < h then μ.pAbacusCharge h hh ⟨r.1 + 1, hr⟩ + 1
      else μ.pAbacusCharge h hh ⟨0, hh⟩ := by rfl

/-- The paper's $r$-th $h$-quotient partition $\mu_r$ ($0 \le r < h$), obtained by cyclically
shifting `YoungDiagram.pCoreQuotientEquiv`. -/
noncomputable def paperQuotient (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) (r : Fin h) :
    YoungDiagram :=
  if hr : r.1 + 1 < h then (YoungDiagram.pCoreQuotientEquiv h hh μ).2 ⟨r.1 + 1, hr⟩
  else (YoungDiagram.pCoreQuotientEquiv h hh μ).2 ⟨0, hh⟩

/-- Definitional formula for `paperQuotient`. -/
lemma paperQuotient_def (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) (r : Fin h) :
    paperQuotient h hh μ r =
      if hr : r.1 + 1 < h then (YoungDiagram.pCoreQuotientEquiv h hh μ).2 ⟨r.1 + 1, hr⟩
      else (YoungDiagram.pCoreQuotientEquiv h hh μ).2 ⟨0, hh⟩ := by rfl

private lemma paperQuotient_eq_shiftFin (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) (r : Fin h) :
    paperQuotient h hh μ r = (YoungDiagram.pCoreQuotientEquiv h hh μ).2 (shiftFin h hh r) := by
  simp only [paperQuotient_def, shiftFin, Equiv.coe_fn_mk]; split_ifs <;> rfl

/-- The $h$-core of a Young diagram $\mu$. -/
noncomputable def paperCore (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) :
    {κ : YoungDiagram // κ.IsCore h} :=
  (YoungDiagram.pCoreQuotientEquiv h hh μ).1

/-- Definitional formula for `paperCore`. -/
lemma paperCore_def (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) :
    paperCore h hh μ = (YoungDiagram.pCoreQuotientEquiv h hh μ).1 := by rfl

/-- Equation `eq:levels` (set form): runner $r$ of $\mu$ equals the $(c_r - 1)$-shifted
$\beta$-set of the $r$-th $h$-quotient diagram. -/
theorem paperRunner_eq_shiftedBetaSet (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) (r : Fin h) :
    paperRunner h μ r = (paperQuotient h hh μ r).shiftedBetaSet (paperCharge h hh μ r - 1) := by
  ext k
  rw [mem_paperRunner_iff, paperBetaSet_def, YoungDiagram.mem_shiftedBetaSet_iff,
    paperQuotient_def, paperCharge_def]
  split_ifs with hr
  · have hrun :=
      YoungDiagram.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv h hh μ ⟨r.1 + 1, hr⟩
    have hmem : k ∈ μ.abacusRunner h (r.1 + 1) ↔
        k ∈ ((YoungDiagram.pCoreQuotientEquiv h hh μ).2 ⟨r.1 + 1, hr⟩).shiftedBetaSet
          (μ.pAbacusCharge h hh ⟨r.1 + 1, hr⟩) := by rw [hrun]
    rw [add_sub_cancel_right, ← hmem, YoungDiagram.mem_abacusRunner_iff]
    exact exists_congr fun i ↦ by push_cast; omega
  · have hreq : (r.1 : ℤ) + 1 = (h : ℤ) := by omega
    have hrun := YoungDiagram.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv h hh μ ⟨0, hh⟩
    have hmem : k + 1 ∈ μ.abacusRunner h 0 ↔
        k + 1 ∈ ((YoungDiagram.pCoreQuotientEquiv h hh μ).2 ⟨0, hh⟩).shiftedBetaSet
          (μ.pAbacusCharge h hh ⟨0, hh⟩) := by rw [hrun]
    rw [YoungDiagram.mem_shiftedBetaSet_iff] at hmem ⊢
    rw [YoungDiagram.mem_abacusRunner_iff] at hmem
    have hleft : (∃ i : ℕ, μ.intBetaNumber i + (-1 : ℤ) = (r.1 : ℤ) + (h : ℤ) * k) ↔
        ∃ i : ℕ, μ.intBetaNumber i = (h : ℤ) * (k + 1) + (0 : ℕ) :=
      exists_congr fun i ↦ by
        simp only [Nat.cast_zero, add_zero]; constructor <;> intro <;> linarith
    rw [hleft, hmem]
    exact exists_congr fun i ↦ ⟨fun hi ↦ by linarith, fun hi ↦ by linarith⟩

/-- Equation `eq:levels` (explicit level form): the occupied levels on runner $r$ are
$k_{r, i} = c_r + \mu_{r, i} - i$ ($1$-indexed). -/
theorem mem_paperRunner_iff_levels (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) (r : Fin h) (k : ℤ) :
    k ∈ paperRunner h μ r ↔
      ∃ i : ℕ, k = paperCharge h hh μ r +
        ((paperQuotient h hh μ r).rowLen i : ℤ) - (i + 1 : ℤ) := by
  rw [paperRunner_eq_shiftedBetaSet h hh μ r, YoungDiagram.mem_shiftedBetaSet_iff]
  exact exists_congr fun i ↦ by rw [YoungDiagram.intBetaNumber_apply]; omega

/-- Interleaving the $h$ paper runners of $\mu$ recovers `paperBetaSet μ`. -/
lemma interleaveRunners_paperRunner {h : ℕ} (hh : 1 ≤ h) (μ : YoungDiagram) :
    Abacus.interleaveRunners h (paperRunner h μ) = paperBetaSet μ := by
  ext x
  rw [Abacus.mem_interleaveRunners_iff]
  refine ⟨fun ⟨r, k, hk, hxk⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [hxk, add_comm]; exact mem_paperRunner_iff.mp hk
  have hr0 : 0 ≤ x % (h : ℤ) := Int.emod_nonneg x (by omega)
  have hrlt : (x % (h : ℤ)).toNat < h := by
    have := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < h); omega
  have hdiv : (h : ℤ) * (x / (h : ℤ)) + ((x % (h : ℤ)).toNat : ℤ) = x := by
    rw [Int.toNat_of_nonneg hr0]; exact Int.mul_ediv_add_emod x (h : ℤ)
  exact ⟨⟨(x % (h : ℤ)).toNat, hrlt⟩, x / (h : ℤ),
    by rw [mem_paperRunner_iff, add_comm, hdiv]; exact hx, hdiv.symm⟩

private lemma paperRunner_bot (h : ℕ) (hh : 1 ≤ h) (r : Fin h) :
    paperRunner h ⊥ r = (⊥ : YoungDiagram).shiftedBetaSet (0 - 1) := by
  ext k
  rw [mem_paperRunner_iff, paperBetaSet_bot, YoungDiagram.shiftedBetaSet_bot]
  simp only [Set.mem_ofPred_eq, zero_sub]
  have hrlt : (r.1 : ℤ) < (h : ℤ) := by exact_mod_cast r.2
  refine ⟨fun hk ↦ ?_, fun hk ↦ by nlinarith⟩
  by_contra hge
  have : (0 : ℤ) ≤ (h : ℤ) * k := mul_nonneg (by omega) (by omega)
  omega

@[simp]
lemma paperCharge_bot (h : ℕ) (hh : 1 ≤ h) (r : Fin h) :
    paperCharge h hh ⊥ r = 0 := by
  have hc := (YoungDiagram.shiftedBetaSet_inj.mp
    ((paperRunner_eq_shiftedBetaSet h hh ⊥ r).symm.trans (paperRunner_bot h hh r))).1
  omega

@[simp]
lemma paperQuotient_bot (h : ℕ) (hh : 1 ≤ h) (r : Fin h) :
    paperQuotient h hh ⊥ r = ⊥ :=
  (YoungDiagram.shiftedBetaSet_inj.mp
    ((paperRunner_eq_shiftedBetaSet h hh ⊥ r).symm.trans (paperRunner_bot h hh r))).2

lemma paperCharge_core (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) (r : Fin h) :
    paperCharge h hh (paperCore h hh μ).1 r = paperCharge h hh μ r := by
  have hpab : ∀ s : Fin h,
      (paperCore h hh μ).1.pAbacusCharge h hh s = μ.pAbacusCharge h hh s := by
    intro s
    have h1 := YoungDiagram.abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot h hh μ s
    have h2 := YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore h hh
      (paperCore h hh μ).2 s
    rw [← paperCore_def] at h1
    exact (YoungDiagram.shiftedBetaSet_inj.mp (h2.symm.trans h1)).1
  rw [paperCharge_def, paperCharge_def]; split_ifs with hr
  · rw [hpab ⟨r.1 + 1, hr⟩]
  · rw [hpab ⟨0, hh⟩]

lemma paperQuotient_of_isCore (h : ℕ) (hh : 1 ≤ h) {κ : YoungDiagram} (hκ : κ.IsCore h)
    (r : Fin h) : paperQuotient h hh κ r = ⊥ := by
  rw [paperQuotient_eq_shiftFin]
  let s := shiftFin h hh r
  exact (YoungDiagram.shiftedBetaSet_inj.mp
    ((YoungDiagram.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv h hh κ s).symm.trans
      (YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore h hh hκ s))).2

lemma paperCore_of_isCore (h : ℕ) (hh : 1 ≤ h) {κ : YoungDiagram} (hκ : κ.IsCore h) :
    (paperCore h hh κ).1 = κ := by
  have heq : YoungDiagram.pCoreQuotientEquiv h hh κ = (⟨κ, hκ⟩, fun _ ↦ ⊥) := by
    rw [YoungDiagram.pCoreQuotientEquiv_eq_iff]
    exact ⟨κ.pAbacusCharge h hh,
      fun s ↦ YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore h hh hκ s,
      fun s ↦ YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore h hh hκ s⟩
  rw [paperCore_def, heq]

lemma paperRunner_of_isCore (h : ℕ) (hh : 1 ≤ h) {κ : YoungDiagram} (hκ : κ.IsCore h)
    (r : Fin h) :
    paperRunner h κ r = (⊥ : YoungDiagram).shiftedBetaSet (paperCharge h hh κ r - 1) := by
  rw [paperRunner_eq_shiftedBetaSet h hh κ r, paperQuotient_of_isCore h hh hκ r]

lemma mem_paperRunner_of_isCore_iff (h : ℕ) (hh : 1 ≤ h) {κ : YoungDiagram} (hκ : κ.IsCore h)
    (r : Fin h) (k : ℤ) : k ∈ paperRunner h κ r ↔ k < paperCharge h hh κ r := by
  rw [paperRunner_of_isCore h hh hκ r, YoungDiagram.shiftedBetaSet_bot]
  simp only [Set.mem_ofPred_eq]; omega

/-! ### Private Maya-cutoff summation machinery -/

private lemma sum_range_eq_of_zero_above {g : ℕ → ℤ} {n N : ℕ} (hn : n ≤ N)
    (hzero : ∀ i, n ≤ i → g i = 0) :
    ∑ i ∈ Finset.range N, g i = ∑ i ∈ Finset.range n, g i :=
  (Finset.sum_subset (Finset.range_mono hn) fun i _ hni ↦
    hzero i (by rw [Finset.mem_range] at hni; omega)).symm

private lemma mayaCutoffFinset_shiftedBetaSet_eq (d : ℤ) (μ : YoungDiagram) {M B : ℤ}
    (hM : M ≤ d - (μ.colLen 0 : ℤ)) (hB : (μ.rowLen 0 : ℤ) + d ≤ B) :
    Abacus.mayaCutoffFinset (μ.shiftedBetaSet d) M B =
      (Finset.range (d - M + 1).toNat).image (fun i : ℕ ↦ μ.intBetaNumber i + d) := by
  ext q
  simp only [Abacus.mem_mayaCutoffFinset, YoungDiagram.mem_shiftedBetaSet_iff,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hqM, _⟩, ⟨i, rfl⟩⟩
    refine ⟨i, ?_, rfl⟩
    by_contra hge; rw [μ.intBetaNumber_eq_neg_of_colLen_le (by omega)] at hqM; omega
  · rintro ⟨i, hi, rfl⟩
    have hle := μ.strictAnti_intBetaNumber.antitone (Nat.zero_le i)
    simp only [YoungDiagram.intBetaNumber_apply] at hle ⊢
    exact ⟨⟨by omega, by omega⟩, ⟨i, rfl⟩⟩

private lemma card_mayaCutoffFinset_shiftedBetaSet_eq (d : ℤ) (μ : YoungDiagram) {M B : ℤ}
    (hM : M ≤ d - (μ.colLen 0 : ℤ)) (hB : (μ.rowLen 0 : ℤ) + d ≤ B) :
    ((Abacus.mayaCutoffFinset (μ.shiftedBetaSet d) M B).card : ℤ) = d - M + 1 := by
  rw [mayaCutoffFinset_shiftedBetaSet_eq d μ hM hB,
    Finset.card_image_of_injective _
      (fun _ _ h ↦ μ.strictAnti_intBetaNumber.injective (by linarith)),
    Finset.card_range]; omega

private lemma sum_mayaCutoffFinset_shiftedBetaSet_sub_bot_fn (f : ℤ → ℤ) (d : ℤ)
    (μ : YoungDiagram) {M B : ℤ} (hM : M ≤ d - (μ.colLen 0 : ℤ))
    (hB : (μ.rowLen 0 : ℤ) + d ≤ B) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    (∑ x ∈ Abacus.mayaCutoffFinset (μ.shiftedBetaSet d) M B, f x) -
      (∑ x ∈ Abacus.mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet d) M B, f x) =
      ∑ i ∈ Finset.range N, (f (μ.intBetaNumber i + d) - f (-(i : ℤ) + d)) := by
  rw [mayaCutoffFinset_shiftedBetaSet_eq d μ hM hB,
    mayaCutoffFinset_shiftedBetaSet_eq d ⊥ (by rw [YoungDiagram.colLen_bot]; omega)
      (by rw [YoungDiagram.rowLen_bot]; omega),
    Finset.sum_image (fun _ _ _ _ h ↦ μ.strictAnti_intBetaNumber.injective (by linarith)),
    Finset.sum_image
      (fun _ _ _ _ h ↦ (⊥ : YoungDiagram).strictAnti_intBetaNumber.injective (by linarith)),
    ← Finset.sum_sub_distrib]
  simp only [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_bot, Nat.cast_zero, zero_sub]
  have hzero : ∀ i : ℕ, μ.colLen 0 ≤ i →
      f ((μ.rowLen i : ℤ) - (i : ℤ) + d) - f (-(i : ℤ) + d) = 0 := fun i hi ↦ by
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi]; simp
  rw [sum_range_eq_of_zero_above (n := μ.colLen 0) (by omega) hzero,
    ← sum_range_eq_of_zero_above (n := μ.colLen 0) hN hzero]

private lemma mul_add_fin_inj {h : ℕ} {x y : Σ _ : Fin h, ℤ}
    (heq : (h : ℤ) * x.2 + (x.1.1 : ℤ) = (h : ℤ) * y.2 + (y.1.1 : ℤ)) : x = y := by
  rcases x with ⟨r₁, q₁⟩; rcases y with ⟨r₂, q₂⟩; dsimp only at heq
  have hr₁ : r₁.1 < h := r₁.2; have hr₂ : r₂.1 < h := r₂.2
  have hmod := congrArg (· % (h : ℤ)) heq
  rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod
  obtain rfl : r₁ = r₂ := Fin.ext (by omega)
  exact Sigma.ext rfl (heq_of_eq (mul_left_cancel₀ (by omega : (h : ℤ) ≠ 0) (by linarith)))

private lemma mem_interleaveRunners_add_mul {h : ℕ} (S : Fin h → Set ℤ) (r : Fin h) (k : ℤ) :
    (r.1 : ℤ) + (h : ℤ) * k ∈ Abacus.interleaveRunners h S ↔ k ∈ S r := by
  rw [Abacus.mem_interleaveRunners_iff]
  refine ⟨fun ⟨r', k', hk', heq⟩ ↦ ?_, fun hk ↦ ⟨r, k, hk, by ring⟩⟩
  cases mul_add_fin_inj (x := ⟨r', k'⟩) (y := ⟨r, k⟩) (by linarith)
  exact hk'

private lemma mayaCutoffFinset_interleaveRunners_eq {h : ℕ} (S : Fin h → Set ℤ) (M B : ℤ) :
    Abacus.mayaCutoffFinset (Abacus.interleaveRunners h S) ((h : ℤ) * M)
        ((h : ℤ) * B + (h : ℤ) - 1) =
      (Finset.univ.sigma fun r : Fin h ↦ Abacus.mayaCutoffFinset (S r) M B).image
        (fun rq ↦ (h : ℤ) * rq.2 + (rq.1.1 : ℤ)) := by
  ext x
  simp only [Abacus.mem_mayaCutoffFinset, Abacus.mem_interleaveRunners_iff,
    Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨hxM, hxB⟩, ⟨r, q, hq, hx⟩⟩ ↦ ?_,
    fun ⟨⟨r, q⟩, ⟨⟨hqM, hqB⟩, hq⟩, hx⟩ ↦ ?_⟩ <;>
    subst hx <;> have : (r.1 : ℤ) < (h : ℤ) := by exact_mod_cast r.2
  · have hqM : M ≤ q := by
      by_contra hlt
      have := mul_le_mul_of_nonneg_left (by omega : q ≤ M - 1) (by omega : (0 : ℤ) ≤ h); linarith
    have hqB : q ≤ B := by
      by_contra hgt
      have := mul_le_mul_of_nonneg_left (by omega : B + 1 ≤ q) (by omega : (0 : ℤ) ≤ h); linarith
    exact ⟨⟨r, q⟩, ⟨⟨hqM, hqB⟩, hq⟩, rfl⟩
  · have := mul_le_mul_of_nonneg_left hqM (by omega : (0 : ℤ) ≤ h)
    have := mul_le_mul_of_nonneg_left hqB (by omega : (0 : ℤ) ≤ h)
    exact ⟨⟨by linarith, by linarith⟩, ⟨r, q, hq, rfl⟩⟩

private lemma card_mayaCutoffFinset_interleaveRunners_eq {h : ℕ} (S : Fin h → Set ℤ) (M B : ℤ) :
    (Abacus.mayaCutoffFinset (Abacus.interleaveRunners h S) ((h : ℤ) * M)
        ((h : ℤ) * B + (h : ℤ) - 1)).card =
      ∑ r : Fin h, (Abacus.mayaCutoffFinset (S r) M B).card := by
  rw [mayaCutoffFinset_interleaveRunners_eq,
    Finset.card_image_of_injective _ fun _ _ heq ↦ mul_add_fin_inj heq, Finset.card_sigma]

private lemma sum_mayaCutoffFinset_interleaveRunners_fn {h : ℕ} (f : ℤ → ℤ)
    (S : Fin h → Set ℤ) (M B : ℤ) :
    ∑ x ∈ Abacus.mayaCutoffFinset (Abacus.interleaveRunners h S) ((h : ℤ) * M)
        ((h : ℤ) * B + (h : ℤ) - 1), f x =
      ∑ r : Fin h, ∑ k ∈ Abacus.mayaCutoffFinset (S r) M B, f ((h : ℤ) * k + (r.1 : ℤ)) := by
  rw [mayaCutoffFinset_interleaveRunners_eq,
    Finset.sum_image fun _ _ _ _ heq ↦ mul_add_fin_inj heq, Finset.sum_sigma]

private lemma exists_cutoff_bounds {h : ℕ} (hh : 1 ≤ h) (c : Fin h → ℤ)
    (ν : Fin h → YoungDiagram) (d : ℤ) (μ : YoungDiagram) :
    ∃ M B : ℤ,
      (h : ℤ) * M ≤ d - (μ.colLen 0 : ℤ) ∧ (h : ℤ) * M ≤ -1 ∧
      (μ.rowLen 0 : ℤ) + d ≤ (h : ℤ) * B + (h : ℤ) - 1 ∧ (-1 : ℤ) ≤ (h : ℤ) * B + (h : ℤ) - 1 ∧
      (∀ r : Fin h, M ≤ (c r - 1) - ((ν r).colLen 0 : ℤ)) ∧ M ≤ -1 ∧
      (∀ r : Fin h, ((ν r).rowLen 0 : ℤ) + (c r - 1) ≤ B) ∧ (-1 : ℤ) ≤ B := by
  have hne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  let M : ℤ := min (Finset.univ.inf' hne fun r ↦ (c r - 1) - ((ν r).colLen 0 : ℤ))
    (min (d - (μ.colLen 0 : ℤ)) (-1))
  let B : ℤ := max (Finset.univ.sup' hne fun r ↦ ((ν r).rowLen 0 : ℤ) + (c r - 1))
    (max ((μ.rowLen 0 : ℤ) + d) 0)
  have hMneg : M ≤ -1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hBnonneg : 0 ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hhM : (h : ℤ) * M ≤ M := by nlinarith
  have hhB : B ≤ (h : ℤ) * B + (h : ℤ) - 1 := by nlinarith
  refine ⟨M, B, le_trans hhM (le_trans (min_le_right _ _) (min_le_left _ _)),
    le_trans hhM hMneg, le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hhB,
    le_trans (by omega) hhB,
    fun r ↦ le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ r)), hMneg,
    fun r ↦ le_trans
      (Finset.le_sup' (f := fun r ↦ ((ν r).rowLen 0 : ℤ) + (c r - 1)) (Finset.mem_univ r))
      (le_max_left _ _),
    by omega⟩

private lemma mayaCutoffFinset_bot_eq_range_image (a M B : ℤ) (hM : M ≤ a) (hB : a - 1 ≤ B) :
    Abacus.mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet (a - 1)) M B =
      (Finset.range (a - M).toNat).image (fun i : ℕ ↦ M + (i : ℤ)) := by
  ext q
  simp only [Abacus.mem_mayaCutoffFinset, YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq,
    Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨(q - M).toNat, by omega, by omega⟩,
    fun ⟨_, _, hq⟩ ↦ hq ▸ ⟨⟨by omega, by omega⟩, by omega⟩⟩

private lemma two_mul_sum_cutoff_bot_id (a M B : ℤ) (hM : M ≤ a) (hB : a - 1 ≤ B) :
    2 * ∑ k ∈ Abacus.mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet (a - 1)) M B, k =
      a * (a - 1) - M * (M - 1) := by
  have hrange : ∀ L : ℕ, 2 * ∑ i ∈ Finset.range L, (M + (i : ℤ)) =
      (L : ℤ) * (2 * M + (L : ℤ) - 1) := fun L ↦ by
    induction L with
    | zero => simp
    | succ L ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [mayaCutoffFinset_bot_eq_range_image a M B hM hB,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega), hrange, Int.toNat_of_nonneg (by omega)]
  ring

private lemma two_mul_sum_cutoff_bot_negOnePow (a M B : ℤ) (hM : M ≤ a) (hB : a - 1 ≤ B) :
    2 * ∑ k ∈ Abacus.mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet (a - 1)) M B,
        negOnePow k =
      negOnePow M - negOnePow a := by
  have hrange : ∀ L : ℕ, 2 * ∑ i ∈ Finset.range L, negOnePow (M + (i : ℤ)) =
      negOnePow M - negOnePow (M + (L : ℤ)) := fun L ↦ by
    induction L with
    | zero => simp
    | succ L ih =>
      have hstep : negOnePow (M + ((L + 1 : ℕ) : ℤ)) = -negOnePow (M + (L : ℤ)) := by
        rw [show M + ((L + 1 : ℕ) : ℤ) = (M + (L : ℤ)) + 1 by push_cast; ring,
          negOnePow_add, negOnePow_one]; ring
      rw [Finset.sum_range_succ, mul_add, ih, hstep]; ring
  rw [mayaCutoffFinset_bot_eq_range_image a M B hM hB,
    Finset.sum_image (fun _ _ _ _ h ↦ by omega), hrange, Int.toNat_of_nonneg (by omega),
    add_sub_cancel]

private lemma sum_paperBetaSet_sub_bot_eq_runners (h : ℕ) (hh : 1 ≤ h) (f : ℤ → ℤ)
    (μ : YoungDiagram) {M B : ℤ}
    (hMμ : (h : ℤ) * M ≤ -1 - (μ.colLen 0 : ℤ))
    (hBμ : (μ.rowLen 0 : ℤ) + (-1 : ℤ) ≤ (h : ℤ) * B + (h : ℤ) - 1)
    {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    ∑ i ∈ Finset.range N, (f ((μ.rowLen i : ℤ) - (i + 1 : ℤ)) - f (-(i + 1 : ℤ))) =
      ∑ r : Fin h,
        ((∑ k ∈ Abacus.mayaCutoffFinset (paperRunner h μ r) M B,
            f ((h : ℤ) * k + (r.1 : ℤ))) -
          ∑ k ∈ Abacus.mayaCutoffFinset (paperRunner h ⊥ r) M B,
            f ((h : ℤ) * k + (r.1 : ℤ))) := by
  have hsub := sum_mayaCutoffFinset_shiftedBetaSet_sub_bot_fn f (-1) μ hMμ hBμ hN
  rw [← paperBetaSet_def, ← paperBetaSet_def, ← interleaveRunners_paperRunner hh μ,
    ← interleaveRunners_paperRunner hh ⊥, sum_mayaCutoffFinset_interleaveRunners_fn,
    sum_mayaCutoffFinset_interleaveRunners_fn, ← Finset.sum_sub_distrib] at hsub
  rw [hsub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [YoungDiagram.intBetaNumber_apply]
  congr 1 <;> congr 1 <;> ring

/-! ### Zero-sum charges, core–charge equivalence, and size formulas (`eq:core-size`) -/

/-- The runner charges of any Young diagram sum to $0$. -/
theorem sum_paperCharge_eq_zero (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) :
    ∑ r : Fin h, paperCharge h hh μ r = 0 := by
  obtain ⟨M, B, hMμ, _, hBμ, _, hMr, _, hBr, _⟩ :=
    exists_cutoff_bounds hh (paperCharge h hh μ) (paperQuotient h hh μ) (-1) μ
  have hL := card_mayaCutoffFinset_shiftedBetaSet_eq (-1) μ hMμ hBμ
  rw [← paperBetaSet_def, ← interleaveRunners_paperRunner hh μ,
    card_mayaCutoffFinset_interleaveRunners_eq, Nat.cast_sum] at hL
  have hR : ∀ r : Fin h,
      ((Abacus.mayaCutoffFinset (paperRunner h μ r) M B).card : ℤ) =
        paperCharge h hh μ r - M := fun r ↦ by
    rw [paperRunner_eq_shiftedBetaSet h hh μ r,
      card_mayaCutoffFinset_shiftedBetaSet_eq _ _ (hMr r) (hBr r)]; ring
  simp_rw [hR, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hL
  linarith

/-- Zero-sum $h$-runner charge vectors $\{c \in \mathbb{Z}^h \mid \sum_{r=0}^{h-1} c_r = 0\}$. -/
abbrev ZeroSumCharge (h : ℕ) : Type :=
  {c : Fin h → ℤ // ∑ r : Fin h, c r = 0}

private lemma coreCharge_bijective (h : ℕ) (hh : 1 ≤ h) :
    Function.Bijective
      (fun κ : {κ : YoungDiagram // κ.IsCore h} ↦
        (⟨paperCharge h hh κ.1, sum_paperCharge_eq_zero h hh κ.1⟩ : ZeroSumCharge h)) := by
  refine ⟨fun κ₁ κ₂ heq ↦ ?_, fun c ↦ ?_⟩
  · have hc : paperCharge h hh κ₁.1 = paperCharge h hh κ₂.1 := congrArg Subtype.val heq
    have hrun : paperRunner h κ₁.1 = paperRunner h κ₂.1 := funext fun r ↦ by
      rw [paperRunner_of_isCore h hh κ₁.2 r, paperRunner_of_isCore h hh κ₂.2 r, hc]
    exact Subtype.ext (paperBetaSet_inj.mp (by
      rw [← interleaveRunners_paperRunner hh κ₁.1,
        ← interleaveRunners_paperRunner hh κ₂.1, hrun]))
  · let S : Fin h → Set ℤ := fun r ↦ (⊥ : YoungDiagram).shiftedBetaSet (c.1 r - 1)
    have hmaya : Abacus.IsMayaSet (Abacus.interleaveRunners h S) :=
      Abacus.isMayaSet_interleaveRunners hh fun r ↦ Abacus.isMayaSet_shiftedBetaSet (c.1 r - 1) ⊥
    obtain ⟨⟨d, κ⟩, hκd, _⟩ := hmaya.existsUnique_shiftedBetaSet
    dsimp only at hκd
    obtain ⟨M, B, hMκ, _, hBκ, _, hMr, _, hBr, _⟩ :=
      exists_cutoff_bounds hh c.1 (fun _ ↦ ⊥) d κ
    have hcard := card_mayaCutoffFinset_shiftedBetaSet_eq d κ hMκ hBκ
    rw [hκd, card_mayaCutoffFinset_interleaveRunners_eq, Nat.cast_sum] at hcard
    have hr_card : ∀ r : Fin h,
        ((Abacus.mayaCutoffFinset (S r) M B).card : ℤ) = c.1 r - M := fun r ↦ by
      rw [card_mayaCutoffFinset_shiftedBetaSet_eq _ _ (hMr r) (hBr r)]; ring
    simp_rw [hr_card, Finset.sum_sub_distrib, c.2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hcard
    obtain rfl : d = -1 := by linarith
    have hrun : ∀ r : Fin h, paperRunner h κ r = S r := fun r ↦ by
      ext k; rw [mem_paperRunner_iff, paperBetaSet_def, hκd, mem_interleaveRunners_add_mul]
    have hpair : ∀ r : Fin h, paperCharge h hh κ r = c.1 r ∧ paperQuotient h hh κ r = ⊥ :=
      fun r ↦ by
        have hinj := YoungDiagram.shiftedBetaSet_inj.mp
          ((paperRunner_eq_shiftedBetaSet h hh κ r).symm.trans (hrun r))
        exact ⟨by omega, hinj.2⟩
    have hisCore : κ.IsCore h := by
      rw [YoungDiagram.isCore_iff_abacusRunner_pred_mem hh]
      intro r hr q hq
      let s : Fin h := ⟨r, hr⟩
      have hqs : (YoungDiagram.pCoreQuotientEquiv h hh κ).2 s = ⊥ := by
        have := (hpair ((shiftFin h hh).symm s)).2
        rwa [paperQuotient_eq_shiftFin, Equiv.apply_symm_apply] at this
      have hab := YoungDiagram.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv h hh κ s
      rw [hqs, YoungDiagram.shiftedBetaSet_bot] at hab
      change q ∈ κ.abacusRunner h s.1 at hq; change q - 1 ∈ κ.abacusRunner h s.1
      rw [hab] at hq ⊢; simp only [Set.mem_ofPred_eq] at hq ⊢; omega
    exact ⟨⟨κ, hisCore⟩, Subtype.ext (funext fun r ↦ (hpair r).1)⟩

/-- Bijection between $h$-core Young diagrams and zero-sum charge vectors `ZeroSumCharge h`. -/
noncomputable def coreChargeEquiv (h : ℕ) (hh : 1 ≤ h) :
    {κ : YoungDiagram // κ.IsCore h} ≃ ZeroSumCharge h :=
  Equiv.ofBijective
    (fun κ ↦ ⟨paperCharge h hh κ.1, sum_paperCharge_eq_zero h hh κ.1⟩)
    (coreCharge_bijective h hh)

@[simp]
lemma coreChargeEquiv_apply_val (h : ℕ) (hh : 1 ≤ h) (κ : {κ : YoungDiagram // κ.IsCore h}) :
    (coreChargeEquiv h hh κ).1 = paperCharge h hh κ.1 :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ κ)

lemma coreChargeEquiv_apply (h : ℕ) (hh : 1 ≤ h) (κ : {κ : YoungDiagram // κ.IsCore h}) :
    coreChargeEquiv h hh κ = ⟨paperCharge h hh κ.1, sum_paperCharge_eq_zero h hh κ.1⟩ :=
  Equiv.ofBijective_apply _ _ κ

@[simp]
lemma paperCharge_coreChargeEquiv_symm (h : ℕ) (hh : 1 ≤ h) (c : ZeroSumCharge h) :
    paperCharge h hh ((coreChargeEquiv h hh).symm c).1 = c.1 := by
  have h1 := Equiv.apply_symm_apply (coreChargeEquiv h hh) c
  rw [← coreChargeEquiv_apply_val h hh ((coreChargeEquiv h hh).symm c), h1]

/-- Paper-convention $h$-core / $h$-quotient bijection
$\mathrm{YoungDiagram} \simeq \mathrm{ZeroSumCharge}\, h \times (\mathrm{Fin}\, h \to
\mathrm{YoungDiagram})$. -/
noncomputable def paperCoreQuotientEquiv (h : ℕ) (hh : 1 ≤ h) :
    YoungDiagram ≃ ZeroSumCharge h × (Fin h → YoungDiagram) :=
  (YoungDiagram.pCoreQuotientEquiv h hh).trans
    (Equiv.prodCongr (coreChargeEquiv h hh)
      (Equiv.arrowCongr (shiftFin h hh).symm (Equiv.refl YoungDiagram)))

@[simp]
lemma paperCoreQuotientEquiv_apply (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) :
    paperCoreQuotientEquiv h hh μ =
      (⟨paperCharge h hh μ, sum_paperCharge_eq_zero h hh μ⟩, paperQuotient h hh μ) := by
  refine Prod.ext (Subtype.ext (funext fun r ↦ ?_)) (funext fun r ↦ ?_)
  · change (coreChargeEquiv h hh (paperCore h hh μ)).1 r = paperCharge h hh μ r
    rw [coreChargeEquiv_apply_val, paperCharge_core]
  · change (YoungDiagram.pCoreQuotientEquiv h hh μ).2 ((shiftFin h hh).symm.symm r) =
      paperQuotient h hh μ r
    rw [Equiv.symm_symm, ← paperQuotient_eq_shiftFin]

@[simp]
lemma paperCharge_paperCoreQuotientEquiv_symm (h : ℕ) (hh : 1 ≤ h)
    (c : ZeroSumCharge h) (ν : Fin h → YoungDiagram) :
    paperCharge h hh ((paperCoreQuotientEquiv h hh).symm (c, ν)) = c.1 := by
  have h1 := Equiv.apply_symm_apply (paperCoreQuotientEquiv h hh) (c, ν)
  rw [paperCoreQuotientEquiv_apply] at h1
  exact congrArg (fun p ↦ p.1.1) h1

@[simp]
lemma paperQuotient_paperCoreQuotientEquiv_symm (h : ℕ) (hh : 1 ≤ h)
    (c : ZeroSumCharge h) (ν : Fin h → YoungDiagram) :
    paperQuotient h hh ((paperCoreQuotientEquiv h hh).symm (c, ν)) = ν := by
  have h1 := Equiv.apply_symm_apply (paperCoreQuotientEquiv h hh) (c, ν)
  rw [paperCoreQuotientEquiv_apply] at h1
  exact congrArg Prod.snd h1

@[simp]
lemma paperCore_paperCoreQuotientEquiv_symm (h : ℕ) (hh : 1 ≤ h)
    (c : ZeroSumCharge h) (ν : Fin h → YoungDiagram) :
    paperCore h hh ((paperCoreQuotientEquiv h hh).symm (c, ν)) =
      (coreChargeEquiv h hh).symm c := by
  apply (coreChargeEquiv h hh).injective
  refine Subtype.ext (funext fun r ↦ ?_)
  rw [coreChargeEquiv_apply_val, paperCharge_core, paperCharge_paperCoreQuotientEquiv_symm,
    Equiv.apply_symm_apply]

/-- Equation `eq:core-size` (first part): for any $h$-core $\kappa$ ($1 \le h$),
$2|\kappa| = h \sum_{r=0}^{h-1} c_r^2 + 2 \sum_{r=0}^{h-1} r c_r$. -/
theorem two_mul_card_core_eq (h : ℕ) (hh : 1 ≤ h) {κ : YoungDiagram} (hκ : κ.IsCore h) :
    2 * (κ.card : ℤ) =
      (h : ℤ) * ∑ r : Fin h, paperCharge h hh κ r ^ 2 +
        2 * ∑ r : Fin h, (r.1 : ℤ) * paperCharge h hh κ r := by
  obtain ⟨M, B, hMκ, _, hBκ, _, hMr, hMneg, hBr, hBneg⟩ :=
    exists_cutoff_bounds hh (paperCharge h hh κ) (fun _ ↦ ⊥) (-1) κ
  have hsum := sum_paperBetaSet_sub_bot_eq_runners h hh id κ hMκ hBκ (le_refl (κ.colLen 0))
  have hcard : ∑ i ∈ Finset.range (κ.colLen 0),
      (id ((κ.rowLen i : ℤ) - (i + 1 : ℤ)) - id (-(i + 1 : ℤ))) = (κ.card : ℤ) := by
    simp_rw [show ∀ i : ℕ, id ((κ.rowLen i : ℤ) - (i + 1 : ℤ)) - id (-(i + 1 : ℤ)) =
      (κ.rowLen i : ℤ) from fun _ ↦ by dsimp [id]; ring, ← Nat.cast_sum,
      ← κ.card_eq_sum_range_rowLen le_rfl]
  rw [hcard] at hsum
  have h2 := congrArg (2 * ·) hsum
  rw [Finset.mul_sum] at h2
  have hterm : ∀ r : Fin h,
      2 * ((∑ k ∈ Abacus.mayaCutoffFinset (paperRunner h κ r) M B,
          id ((h : ℤ) * k + (r.1 : ℤ))) -
        ∑ k ∈ Abacus.mayaCutoffFinset (paperRunner h ⊥ r) M B,
          id ((h : ℤ) * k + (r.1 : ℤ))) =
        (h : ℤ) * (paperCharge h hh κ r * (paperCharge h hh κ r - 1)) +
          2 * (r.1 : ℤ) * paperCharge h hh κ r := fun r ↦ by
    have hMr' : M ≤ paperCharge h hh κ r - 1 := by
      have := hMr r; rw [YoungDiagram.colLen_bot] at this; omega
    have hBr' : paperCharge h hh κ r - 1 ≤ B := by
      have := hBr r; rw [YoungDiagram.rowLen_bot] at this; omega
    rw [paperRunner_of_isCore h hh hκ r, paperRunner_bot h hh r]
    simp only [id, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hcardκ := card_mayaCutoffFinset_shiftedBetaSet_eq (M := M) (B := B)
      (paperCharge h hh κ r - 1) ⊥ (by rw [YoungDiagram.colLen_bot]; omega)
      (by rw [YoungDiagram.rowLen_bot]; omega)
    have hcard0 := card_mayaCutoffFinset_shiftedBetaSet_eq (M := M) (B := B)
      (0 - 1) ⊥ (by rw [YoungDiagram.colLen_bot]; omega) (by rw [YoungDiagram.rowLen_bot]; omega)
    have hsumκ := two_mul_sum_cutoff_bot_id (paperCharge h hh κ r) M B (by omega) hBr'
    have hsum0 := two_mul_sum_cutoff_bot_id 0 M B (by omega) (by omega)
    rw [hcardκ, hcard0]
    set Sκ := ∑ k ∈ Abacus.mayaCutoffFinset
      ((⊥ : YoungDiagram).shiftedBetaSet (paperCharge h hh κ r - 1)) M B, k
    set S0 := ∑ k ∈ Abacus.mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet (0 - 1)) M B, k
    calc 2 * ((h : ℤ) * Sκ + (paperCharge h hh κ r - 1 - M + 1) * (r.1 : ℤ) -
            ((h : ℤ) * S0 + (0 - 1 - M + 1) * (r.1 : ℤ)))
        = (h : ℤ) * (2 * Sκ - 2 * S0) + 2 * (r.1 : ℤ) * paperCharge h hh κ r := by ring
      _ = (h : ℤ) * (paperCharge h hh κ r * (paperCharge h hh κ r - 1)) +
            2 * (r.1 : ℤ) * paperCharge h hh κ r := by rw [hsumκ, hsum0]; ring
  simp_rw [hterm] at h2
  rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : ∑ r : Fin h, paperCharge h hh κ r * (paperCharge h hh κ r - 1) =
      ∑ r : Fin h, paperCharge h hh κ r ^ 2 := by
    simp_rw [show ∀ r : Fin h, paperCharge h hh κ r * (paperCharge h hh κ r - 1) =
      paperCharge h hh κ r ^ 2 - paperCharge h hh κ r from fun _ ↦ by ring,
      Finset.sum_sub_distrib, sum_paperCharge_eq_zero h hh κ, sub_zero]
  rw [hsq]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma two_mul_card_coreChargeEquiv_symm (h : ℕ) (hh : 1 ≤ h) (c : ZeroSumCharge h) :
    2 * (((coreChargeEquiv h hh).symm c).1.card : ℤ) =
      (h : ℤ) * ∑ r : Fin h, c.1 r ^ 2 + 2 * ∑ r : Fin h, (r.1 : ℤ) * c.1 r := by
  simpa only [paperCharge_coreChargeEquiv_symm] using
    two_mul_card_core_eq h hh ((coreChargeEquiv h hh).symm c).2

/-- Equation `eq:core-size` (second part): for every Young diagram $\mu$,
$|\mu| = |\kappa| + h \sum_{r=0}^{h-1} |\mu_r|$. -/
theorem card_eq_core_add_mul_sum_paperQuotient (h : ℕ) (hh : 1 ≤ h) (μ : YoungDiagram) :
    μ.card = (paperCore h hh μ).1.card + h * ∑ r : Fin h, (paperQuotient h hh μ r).card := by
  rw [YoungDiagram.card_eq_card_pCore_add_mul_sum_pQuotient h hh μ, paperCore_def]
  congr 2; simp_rw [paperQuotient_eq_shiftFin]
  exact (Equiv.sum_comp (shiftFin h hh)
    fun s ↦ ((YoungDiagram.pCoreQuotientEquiv h hh μ).2 s).card).symm

lemma card_paperCoreQuotientEquiv_symm (h : ℕ) (hh : 1 ≤ h)
    (c : ZeroSumCharge h) (ν : Fin h → YoungDiagram) :
    ((paperCoreQuotientEquiv h hh).symm (c, ν)).card =
      ((coreChargeEquiv h hh).symm c).1.card + h * ∑ r : Fin h, (ν r).card := by
  rw [card_eq_core_add_mul_sum_paperQuotient h hh, paperCore_paperCoreQuotientEquiv_symm,
    paperQuotient_paperCoreQuotientEquiv_symm]

/-! ### Row-wise cell summation, BG-rank $\beta$-set formula, and 5-core decomposition -/

private lemma sum_cells_eq_sum_range_rowLen (μ : YoungDiagram) {M : ℕ} (hM : μ.colLen 0 ≤ M)
    (g : ℕ × ℕ → ℤ) :
    ∑ c ∈ μ.cells, g c = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (μ.rowLen i), g (i, j) := by
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range M).sigma fun i ↦ Finset.range (μ.rowLen i)
  have hcells : μ.cells = S.image (fun x ↦ (x.1, x.2)) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_image, S, Finset.mem_sigma,
      Finset.mem_range, Prod.mk.injEq, Sigma.exists]
    refine ⟨fun hij ↦ ?_, fun ⟨_, _, ⟨_, hj⟩, hi, hj'⟩ ↦
      hi ▸ hj' ▸ YoungDiagram.mem_iff_lt_rowLen.mpr hj⟩
    have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hij
    have hi : i < μ.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    exact ⟨i, j, ⟨by omega, hj⟩, rfl, rfl⟩
  rw [hcells, Finset.sum_image (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl), Finset.sum_sigma]

private lemma two_mul_sum_row_checkerboard (i L : ℕ) :
    2 * ∑ j ∈ Finset.range L, (-1 : ℤ) ^ (i + j) =
      negOnePow ((L : ℤ) - (i + 1 : ℤ)) - negOnePow (-(i + 1 : ℤ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add, ih,
      show (-1 : ℤ) ^ (i + L) = negOnePow ((L : ℤ) - (i : ℤ)) by
        rw [← negOnePow_natCast, Nat.cast_add, negOnePow_add, negOnePow_sub, mul_comm],
      show ((L + 1 : ℕ) : ℤ) - (i + 1 : ℤ) = (L : ℤ) - (i : ℤ) by push_cast; ring,
      show (L : ℤ) - (i + 1 : ℤ) = ((L : ℤ) - (i : ℤ)) - 1 by ring,
      negOnePow_sub, negOnePow_one]
    ring

/-- Equation `eq:beta-bg` (finite-range form): for any $M \ge \mu'_0$,
$2 \, \mathrm{BG}(\mu) = \sum_{i = 0}^{M - 1} ((-1)^{\mu_i - (i + 1)} - (-1)^{-(i + 1)})$. -/
theorem two_mul_bgRank_eq_sum_beta (μ : YoungDiagram) {M : ℕ} (hM : μ.colLen 0 ≤ M) :
    2 * bgRank μ =
      ∑ i ∈ Finset.range M,
        (negOnePow ((μ.rowLen i : ℤ) - (i + 1 : ℤ)) - negOnePow (-(i + 1 : ℤ))) := by
  rw [bgRank_def, sum_cells_eq_sum_range_rowLen μ hM, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ two_mul_sum_row_checkerboard i (μ.rowLen i)

/-- Equation `eq:beta-bg` (`finsum` form):
$2 \, \mathrm{BG}(\mu) = \sum_{i \ge 0} ((-1)^{\mu_i - (i + 1)} - (-1)^{-(i + 1)})$. -/
theorem two_mul_bgRank_eq_finsum (μ : YoungDiagram) :
    2 * bgRank μ =
      ∑ᶠ i : ℕ, (negOnePow ((μ.rowLen i : ℤ) - (i + 1 : ℤ)) - negOnePow (-(i + 1 : ℤ))) := by
  rw [two_mul_bgRank_eq_sum_beta μ (le_refl (μ.colLen 0))]
  refine (finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_).symm
  rw [Function.mem_support] at hi; rw [Finset.coe_range, Set.mem_Iio]
  by_contra hge; push Not at hge
  exact hi (by rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hge]; simp)

/-- Runner sign $\sigma_r(c) = (-1)^{r + c_r}$ for $h = 5$ (Equation `eq:sigma-beta`). -/
def sigmaCharge (c : Fin 5 → ℤ) (r : Fin 5) : ℤ :=
  negOnePow ((r.1 : ℤ) + c r)

/-- Definitional formula for `sigmaCharge`. -/
lemma sigmaCharge_def (c : Fin 5 → ℤ) (r : Fin 5) :
    sigmaCharge c r = negOnePow ((r.1 : ℤ) + c r) := by rfl

lemma sigmaCharge_eq_one_or_neg_one (c : Fin 5 → ℤ) (r : Fin 5) :
    sigmaCharge c r = 1 ∨ sigmaCharge c r = -1 :=
  negOnePow_eq_one_or_neg_one _

/-- Five-core BG-rank formula $\beta(c) = (1 - \sum_{r=0}^4 \sigma_r(c)) / 4$
(Equation `eq:sigma-beta`). -/
def betaCharge (c : Fin 5 → ℤ) : ℤ :=
  (1 - ∑ r : Fin 5, sigmaCharge c r) / 4

/-- Definitional formula for `betaCharge`. -/
lemma betaCharge_def (c : Fin 5 → ℤ) :
    betaCharge c = (1 - ∑ r : Fin 5, sigmaCharge c r) / 4 := by rfl

/-- When $\sum_{r=0}^4 c_r = 0$, the five signs $\sigma_r(c)$ have product $1$. -/
theorem prod_sigmaCharge_eq_one {c : Fin 5 → ℤ} (hc : ∑ r : Fin 5, c r = 0) :
    ∏ r : Fin 5, sigmaCharge c r = 1 := by
  simp_rw [sigmaCharge_def]
  rw [prod_negOnePow, Finset.sum_add_distrib, hc, add_zero,
    show ∑ r : Fin 5, (r.1 : ℤ) = 10 by decide]
  exact negOnePow_even ⟨5, by norm_num⟩

private lemma one_sub_sum_sigmaCharge_mem {c : Fin 5 → ℤ} (hc : ∑ r : Fin 5, c r = 0) :
    1 - ∑ r : Fin 5, sigmaCharge c r ∈ ({-4, 0, 4} : Set ℤ) := by
  have hprod := prod_sigmaCharge_eq_one hc
  rw [Fin.prod_univ_five] at hprod; rw [Fin.sum_univ_five]
  rcases sigmaCharge_eq_one_or_neg_one c 0 with h0 | h0 <;>
  rcases sigmaCharge_eq_one_or_neg_one c 1 with h1 | h1 <;>
  rcases sigmaCharge_eq_one_or_neg_one c 2 with h2 | h2 <;>
  rcases sigmaCharge_eq_one_or_neg_one c 3 with h3 | h3 <;>
  rcases sigmaCharge_eq_one_or_neg_one c 4 with h4 | h4 <;>
  simp [h0, h1, h2, h3, h4] at hprod ⊢

/-- When $\sum_{r=0}^4 c_r = 0$, $1 - \sum_{r=0}^4 \sigma_r(c)$ is divisible by $4$ and equals
$4 \, \beta(c)$. -/
theorem four_mul_betaCharge {c : Fin 5 → ℤ} (hc : ∑ r : Fin 5, c r = 0) :
    4 * betaCharge c = 1 - ∑ r : Fin 5, sigmaCharge c r := by
  rw [betaCharge_def]
  have hmem := one_sub_sum_sigmaCharge_mem hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> rw [h] <;> decide

/-- When $\sum_{r=0}^4 c_r = 0$, $\beta(c) \in \{-1, 0, 1\}$. -/
theorem betaCharge_mem {c : Fin 5 → ℤ} (hc : ∑ r : Fin 5, c r = 0) :
    betaCharge c ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [betaCharge_def]
  have hmem := one_sub_sum_sigmaCharge_mem hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with h | h | h <;> rw [h] <;> decide

/-- Equation `eq:bg-decomposition`: for every Young diagram $\mu$,
$\mathrm{BG}(\mu) = \beta(c) + \sum_{r=0}^4 \sigma_r(c) \, \mathrm{BG}(\mu_r)$. -/
theorem bgRank_five_decomposition (μ : YoungDiagram) :
    bgRank μ =
      betaCharge (paperCharge 5 (by decide) μ) +
        ∑ r : Fin 5,
          sigmaCharge (paperCharge 5 (by decide) μ) r *
            bgRank (paperQuotient 5 (by decide) μ r) := by
  set c := paperCharge 5 (by decide) μ
  set ν := paperQuotient 5 (by decide) μ
  obtain ⟨M, B, hMμ, _, hBμ, _, hMr, hMneg, hBr, hBneg⟩ :=
    exists_cutoff_bounds (by decide : 1 ≤ 5) c ν (-1) μ
  have hsum := sum_paperBetaSet_sub_bot_eq_runners 5 (by decide) negOnePow μ hMμ hBμ
    (le_refl (μ.colLen 0))
  simp only [Nat.cast_ofNat] at hsum
  rw [← two_mul_bgRank_eq_sum_beta μ (le_refl (μ.colLen 0))] at hsum
  have h4 := congrArg (2 * ·) hsum
  rw [Finset.mul_sum] at h4
  have hrunner : ∀ r : Fin 5,
      2 * ((∑ k ∈ Abacus.mayaCutoffFinset (paperRunner 5 μ r) M B,
          negOnePow (5 * k + (r.1 : ℤ))) -
        ∑ k ∈ Abacus.mayaCutoffFinset (paperRunner 5 ⊥ r) M B,
          negOnePow (5 * k + (r.1 : ℤ))) =
        negOnePow (r.1 : ℤ) * (1 - negOnePow (c r)) +
          4 * (sigmaCharge c r * bgRank (ν r)) := fun r ↦ by
    have hsplit : ∀ k : ℤ, negOnePow (5 * k + (r.1 : ℤ)) =
        negOnePow (r.1 : ℤ) * negOnePow k := fun k ↦ by
      rw [negOnePow_add, negOnePow_odd_mul ⟨2, by norm_num⟩ k, mul_comm]
    simp_rw [hsplit, ← Finset.mul_sum]
    have hquot := sum_mayaCutoffFinset_shiftedBetaSet_sub_bot_fn negOnePow (c r - 1) (ν r)
      (hMr r) (hBr r) (le_refl ((ν r).colLen 0))
    have hquot_eq : ∑ i ∈ Finset.range ((ν r).colLen 0),
        (negOnePow ((ν r).intBetaNumber i + (c r - 1)) - negOnePow (-(i : ℤ) + (c r - 1))) =
        negOnePow (c r) * (2 * bgRank (ν r)) := by
      rw [two_mul_bgRank_eq_sum_beta (ν r) (le_refl ((ν r).colLen 0)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [YoungDiagram.intBetaNumber_apply, mul_sub,
        show ((ν r).rowLen i : ℤ) - (i : ℤ) + (c r - 1) =
          c r + (((ν r).rowLen i : ℤ) - (i + 1 : ℤ)) by ring,
        show -(i : ℤ) + (c r - 1) = c r + (-(i + 1 : ℤ)) by ring, negOnePow_add, negOnePow_add]
    rw [hquot_eq] at hquot
    have hbotc := two_mul_sum_cutoff_bot_negOnePow (c r) M B
      (by have := hMr r; omega) (by have := hBr r; omega)
    have hbot0 := two_mul_sum_cutoff_bot_negOnePow 0 M B (by omega) (by omega)
    rw [negOnePow_zero] at hbot0
    rw [paperRunner_eq_shiftedBetaSet 5 (by decide) μ r, paperRunner_bot 5 (by decide) r]
    have hdiff :
        2 * (∑ k ∈ Abacus.mayaCutoffFinset ((ν r).shiftedBetaSet (c r - 1)) M B, negOnePow k -
            ∑ k ∈ Abacus.mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet (0 - 1)) M B,
              negOnePow k) =
          (1 - negOnePow (c r)) + 4 * (negOnePow (c r) * bgRank (ν r)) := by linarith
    have hsig : negOnePow (r.1 : ℤ) * negOnePow (c r) = sigmaCharge c r := by
      rw [sigmaCharge_def, negOnePow_add]
    set Sμ := ∑ k ∈ Abacus.mayaCutoffFinset ((ν r).shiftedBetaSet (c r - 1)) M B, negOnePow k
    set S0 := ∑ k ∈ Abacus.mayaCutoffFinset ((⊥ : YoungDiagram).shiftedBetaSet (0 - 1)) M B,
      negOnePow k
    calc 2 * (negOnePow (r.1 : ℤ) * Sμ - negOnePow (r.1 : ℤ) * S0)
        = negOnePow (r.1 : ℤ) * (2 * (Sμ - S0)) := by ring
      _ = negOnePow (r.1 : ℤ) *
            ((1 - negOnePow (c r)) + 4 * (negOnePow (c r) * bgRank (ν r))) := by
            rw [hdiff]
      _ = negOnePow (r.1 : ℤ) * (1 - negOnePow (c r)) +
            4 * ((negOnePow (r.1 : ℤ) * negOnePow (c r)) * bgRank (ν r)) := by ring
      _ = negOnePow (r.1 : ℤ) * (1 - negOnePow (c r)) +
            4 * (sigmaCharge c r * bgRank (ν r)) := by rw [hsig]
  simp_rw [hrunner] at h4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  have hcore_sum : ∑ r : Fin 5, negOnePow (r.1 : ℤ) * (1 - negOnePow (c r)) =
      1 - ∑ r : Fin 5, sigmaCharge c r := by
    simp_rw [show ∀ r : Fin 5, negOnePow (r.1 : ℤ) * (1 - negOnePow (c r)) =
      negOnePow (r.1 : ℤ) - sigmaCharge c r from fun r ↦ by
        rw [mul_sub, mul_one, sigmaCharge_def, negOnePow_add], Finset.sum_sub_distrib]
    rw [show ∑ r : Fin 5, negOnePow (r.1 : ℤ) = 1 by decide]
  rw [hcore_sum, ← four_mul_betaCharge (sum_paperCharge_eq_zero 5 (by decide) μ)] at h4
  linarith

/-- For any five-core $\kappa$, $\mathrm{BG}(\kappa) = \beta(c(\kappa))$. -/
theorem bgRank_of_isCore_five {κ : YoungDiagram} (hκ : κ.IsCore 5) :
    bgRank κ = betaCharge (paperCharge 5 (by decide) κ) := by
  have h := bgRank_five_decomposition κ
  simp_rw [paperQuotient_of_isCore 5 (by decide) hκ, bgRank_bot, mul_zero,
    Finset.sum_const_zero, add_zero] at h
  exact h

/-- The BG-rank of the five-core of $\mu$ equals $\beta(c(\mu))$. -/
theorem bgRank_core_five (μ : YoungDiagram) :
    bgRank (paperCore 5 (by decide) μ).1 = betaCharge (paperCharge 5 (by decide) μ) := by
  rw [bgRank_of_isCore_five (paperCore 5 (by decide) μ).2]
  exact congrArg betaCharge (funext fun r ↦ paperCharge_core 5 (by decide) μ r)

lemma bgRank_paperCoreQuotientEquiv_symm_five (c : ZeroSumCharge 5) (ν : Fin 5 → YoungDiagram) :
    bgRank ((paperCoreQuotientEquiv 5 (by decide)).symm (c, ν)) =
      betaCharge c.1 + ∑ r : Fin 5, sigmaCharge c.1 r * bgRank (ν r) := by
  rw [bgRank_five_decomposition, paperCharge_paperCoreQuotientEquiv_symm,
    paperQuotient_paperCoreQuotientEquiv_symm]

/-! ### Two-core BG-rank formula and generating series (`eq:P-def`, `eq:bg-pairs`) -/

/-- For every Young diagram $\mu$, the $0$-th $2$-abacus runner charge equals $\mathrm{BG}(\mu)$.
-/
theorem paperCharge_two_zero (μ : YoungDiagram) :
    paperCharge 2 (by decide) μ 0 = bgRank μ := by
  set c := paperCharge 2 (by decide) μ
  set ν := paperQuotient 2 (by decide) μ
  obtain ⟨M, B, hMμ, _, hBμ, _, hMr, hMneg, hBr, hBneg⟩ :=
    exists_cutoff_bounds (by decide : 1 ≤ 2) c ν (-1) μ
  have hsum := sum_paperBetaSet_sub_bot_eq_runners 2 (by decide) negOnePow μ hMμ hBμ
    (le_refl (μ.colLen 0))
  simp only [Nat.cast_ofNat] at hsum
  rw [← two_mul_bgRank_eq_sum_beta μ (le_refl (μ.colLen 0))] at hsum
  have hrunner : ∀ r : Fin 2,
      (∑ k ∈ Abacus.mayaCutoffFinset (paperRunner 2 μ r) M B,
          negOnePow (2 * k + (r.1 : ℤ))) -
        ∑ k ∈ Abacus.mayaCutoffFinset (paperRunner 2 ⊥ r) M B,
          negOnePow (2 * k + (r.1 : ℤ)) =
        negOnePow (r.1 : ℤ) * c r := fun r ↦ by
    simp_rw [show ∀ k : ℤ, negOnePow (2 * k + (r.1 : ℤ)) = negOnePow (r.1 : ℤ) from
      fun k ↦ by rw [negOnePow_add, negOnePow_two_mul, one_mul], Finset.sum_const, nsmul_eq_mul]
    rw [paperRunner_eq_shiftedBetaSet 2 (by decide) μ r, paperRunner_bot 2 (by decide) r,
      card_mayaCutoffFinset_shiftedBetaSet_eq (c r - 1) (ν r) (hMr r) (hBr r),
      card_mayaCutoffFinset_shiftedBetaSet_eq (M := M) (B := B) (0 - 1) ⊥
        (by rw [YoungDiagram.colLen_bot]; omega) (by rw [YoungDiagram.rowLen_bot]; omega)]
    ring
  simp_rw [hrunner] at hsum
  rw [Fin.sum_univ_two] at hsum
  have hzero := sum_paperCharge_eq_zero 2 (by decide) μ
  rw [Fin.sum_univ_two] at hzero
  simp only [Fin.val_zero, Nat.cast_zero, negOnePow_zero, one_mul, Fin.val_one, Nat.cast_one,
    negOnePow_one, neg_mul] at hsum
  linarith

/-- For every Young diagram $\mu$, the $1$-st $2$-abacus runner charge equals $-\mathrm{BG}(\mu)$.
-/
theorem paperCharge_two_one (μ : YoungDiagram) :
    paperCharge 2 (by decide) μ 1 = -bgRank μ := by
  have hzero := sum_paperCharge_eq_zero 2 (by decide) μ
  rw [Fin.sum_univ_two, paperCharge_two_zero] at hzero; linarith

/-- The $2$-quotient preserves BG-rank: $\mathrm{BG}(\mu) = \mathrm{BG}(\mathrm{core}_2(\mu))$. -/
theorem bgRank_eq_bgRank_twoCore (μ : YoungDiagram) :
    bgRank μ = bgRank (paperCore 2 (by decide) μ).1 := by
  rw [← paperCharge_two_zero, ← paperCharge_two_zero, paperCharge_core]

/-- Size of a $2$-core in terms of its BG-rank: $|\kappa| = j(2j - 1)$ where
$j = \mathrm{BG}(\kappa)$. -/
theorem card_twoCore_eq {κ : YoungDiagram} (hκ : κ.IsCore 2) :
    (κ.card : ℤ) = bgRank κ * (2 * bgRank κ - 1) := by
  have h2 := two_mul_card_core_eq 2 (by decide) hκ
  rw [Fin.sum_univ_two, Fin.sum_univ_two, paperCharge_two_zero, paperCharge_two_one] at h2
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Fin.val_one, Nat.cast_one, one_mul,
    zero_add, Nat.cast_ofNat] at h2
  nlinarith

lemma card_twoCore_eq_toNat {κ : YoungDiagram} (hκ : κ.IsCore 2) :
    κ.card = (bgRank κ * (2 * bgRank κ - 1)).toNat := by
  have := card_twoCore_eq hκ; omega

/-- Number $p_j(N)$ of partitions of $N$ with BG-rank $j$. -/
def bgPartitionCount (N : ℕ) (j : ℤ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition N)).filter (fun p ↦ partBgRank p = j)).card

/-- Definitional formula for `bgPartitionCount`. -/
lemma bgPartitionCount_def (N : ℕ) (j : ℤ) :
    bgPartitionCount N j =
      ((Finset.univ : Finset (Nat.Partition N)).filter (fun p ↦ partBgRank p = j)).card := by rfl

/-- Equivalence between partitions of $N$ with BG-rank $j$ and Young diagrams of size $N$ with
BG-rank $j$. -/
def bgPartitionEquivYoungDiagram (N : ℕ) (j : ℤ) :
    {p : Nat.Partition N // partBgRank p = j} ≃
      {μ : YoungDiagram // μ.card = N ∧ bgRank μ = j} where
  toFun p := ⟨YoungDiagram.ofPartition p.1, YoungDiagram.card_ofPartition p.1,
    by rw [← partBgRank_def]; exact p.2⟩
  invFun μ := ⟨μ.1.toPartition μ.2.1,
    by rw [partBgRank_def, YoungDiagram.ofPartition_toPartition]; exact μ.2.2⟩
  left_inv _ := Subtype.ext YoungDiagram.toPartition_ofPartition
  right_inv μ := Subtype.ext (YoungDiagram.ofPartition_toPartition μ.2.1)

@[simp]
lemma bgPartitionEquivYoungDiagram_apply_val (N : ℕ) (j : ℤ)
    (p : {p : Nat.Partition N // partBgRank p = j}) :
    (bgPartitionEquivYoungDiagram N j p).1 = YoungDiagram.ofPartition p.1 := by rfl

@[simp]
lemma bgPartitionEquivYoungDiagram_symm_apply_val (N : ℕ) (j : ℤ)
    (μ : {μ : YoungDiagram // μ.card = N ∧ bgRank μ = j}) :
    ((bgPartitionEquivYoungDiagram N j).symm μ).1 = μ.1.toPartition μ.2.1 := by rfl

lemma bgPartitionCount_eq_card_subtype (N : ℕ) (j : ℤ) :
    bgPartitionCount N j = Fintype.card {p : Nat.Partition N // partBgRank p = j} := by
  rw [bgPartitionCount_def, ← Fintype.card_subtype]

lemma bgPartitionCount_eq_natCard_youngDiagram (N : ℕ) (j : ℤ) :
    bgPartitionCount N j = Nat.card {μ : YoungDiagram // μ.card = N ∧ bgRank μ = j} := by
  rw [bgPartitionCount_eq_card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (bgPartitionEquivYoungDiagram N j)]

/-- The ordinary BG-rank generating function
$\mathcal{P}_+(u, q) = \sum_\nu u^{\mathrm{BG}(\nu)} q^{|\nu|}$ (Equation `eq:P-def`). -/
noncomputable def bgSeriesPlus : SeriesUQ :=
  PowerSeries.mk fun N ↦ ∑ p : Nat.Partition N, LaurentPolynomial.T (partBgRank p)

/-- Definitional formula for `bgSeriesPlus`. -/
lemma bgSeriesPlus_def :
    bgSeriesPlus =
      PowerSeries.mk fun N ↦ ∑ p : Nat.Partition N, LaurentPolynomial.T (partBgRank p) := by rfl

/-- Coefficient extraction for `bgSeriesPlus`: $[q^N u^j] \mathcal{P}_+(u, q) = p_j(N)$. -/
lemma coeff_coeff_bgSeriesPlus (N : ℕ) (j : ℤ) :
    ((bgSeriesPlus.coeff N).coeff j) = (bgPartitionCount N j : ℤ) := by
  rw [bgSeriesPlus_def, PowerSeries.coeff_mk, laurent_coeff_sum_eq, bgPartitionCount_def]
  simp_rw [LaurentPolynomial.T_apply]
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- The inverted BG-rank generating function $\mathcal{P}_-(u, q) = \mathcal{P}_+(u^{-1}, q)$
(Equation `eq:P-def`). -/
noncomputable def bgSeriesMinus : SeriesUQ :=
  invertU bgSeriesPlus

/-- Definitional formula for `bgSeriesMinus`. -/
lemma bgSeriesMinus_def : bgSeriesMinus = invertU bgSeriesPlus := by rfl

lemma coeff_coeff_bgSeriesMinus (N : ℕ) (j : ℤ) :
    ((bgSeriesMinus.coeff N).coeff j) = (bgPartitionCount N (-j) : ℤ) := by
  rw [bgSeriesMinus_def, coeff_coeff_invertU, coeff_coeff_bgSeriesPlus]

/-- Number $p^{(2)}(m)$ of ordered pairs of partitions of total size $m$. -/
def bipartitionTotalCount (m : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (m + 1),
    Fintype.card (Nat.Partition a) * Fintype.card (Nat.Partition (m - a))

/-- Definitional formula for `bipartitionTotalCount`. -/
lemma bipartitionTotalCount_def (m : ℕ) :
    bipartitionTotalCount m =
      ∑ a ∈ Finset.range (m + 1),
        Fintype.card (Nat.Partition a) * Fintype.card (Nat.Partition (m - a)) := by rfl

lemma coeff_eulerEInv_sq (m : ℕ) :
    (eulerEInv ^ 2).coeff m = (bipartitionTotalCount m : ℤ) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    bipartitionTotalCount_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [eulerEInv_def, Nat.Partition.coeff_partitionSeries, Nat.Partition.coeff_partitionSeries,
    Nat.cast_mul]

private lemma sigma_partition_ext {m : ℕ} {a b : Fin (m + 1)}
    {p₀ : Nat.Partition a.1} {p₁ : Nat.Partition (m - a.1)}
    {q₀ : Nat.Partition b.1} {q₁ : Nat.Partition (m - b.1)}
    (h0 : YoungDiagram.ofPartition p₀ = YoungDiagram.ofPartition q₀)
    (h1 : YoungDiagram.ofPartition p₁ = YoungDiagram.ofPartition q₁) :
    (⟨a, (p₀, p₁)⟩ : Σ k : Fin (m + 1), Nat.Partition k.1 × Nat.Partition (m - k.1)) =
      ⟨b, (q₀, q₁)⟩ := by
  have hab : a = b := Fin.ext (by
    rw [← YoungDiagram.card_ofPartition p₀, h0, YoungDiagram.card_ofPartition q₀])
  subst hab; congr 1
  exact Prod.ext (YoungDiagram.ofPartition_injective h0) (YoungDiagram.ofPartition_injective h1)

/-- Equation `eq:bg-pairs` (supported case): if $N = j(2j - 1) + 2m$, then
$p_j(N) = p^{(2)}(m)$. -/
theorem bgPartitionCount_eq_pairs (N : ℕ) (j : ℤ) (m : ℕ)
    (hN : (N : ℤ) = j * (2 * j - 1) + 2 * (m : ℤ)) :
    bgPartitionCount N j = bipartitionTotalCount m := by
  let c₀ : ZeroSumCharge 2 := ⟨![j, -j], by simp [Fin.sum_univ_two]⟩
  have hcore_card : (((coreChargeEquiv 2 (by decide)).symm c₀).1.card : ℤ) =
      j * (2 * j - 1) := by
    have h2 := two_mul_card_coreChargeEquiv_symm 2 (by decide) c₀
    simp only [c₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Nat.cast_zero, zero_mul, Fin.val_one, Nat.cast_one, one_mul, zero_add,
      Nat.cast_ofNat] at h2
    nlinarith
  have hbij :
      {p : Nat.Partition N // partBgRank p = j} ≃
        Σ a : Fin (m + 1), Nat.Partition a.1 × Nat.Partition (m - a.1) :=
    { toFun := fun p ↦
        let μ := YoungDiagram.ofPartition p.1
        let ν₀ := paperQuotient 2 (by decide) μ 0
        let ν₁ := paperQuotient 2 (by decide) μ 1
        have hcore : ((paperCore 2 (by decide) μ).1.card : ℤ) = j * (2 * j - 1) := by
          rw [card_twoCore_eq (paperCore 2 (by decide) μ).2, ← bgRank_eq_bgRank_twoCore,
            ← partBgRank_def, p.2]
        have hcard : μ.card = (paperCore 2 (by decide) μ).1.card + 2 * (ν₀.card + ν₁.card) := by
          simpa only [Fin.sum_univ_two, ν₀, ν₁] using
            card_eq_core_add_mul_sum_paperQuotient 2 (by decide) μ
        have hsum : ν₀.card + ν₁.card = m := by
          have hμN : μ.card = N := YoungDiagram.card_ofPartition p.1
          omega
        ⟨⟨ν₀.card, by omega⟩, (ν₀.toPartition rfl, ν₁.toPartition (by dsimp only; omega))⟩
      invFun := fun ⟨a, p₀, p₁⟩ ↦
        let ν : Fin 2 → YoungDiagram :=
          ![YoungDiagram.ofPartition p₀, YoungDiagram.ofPartition p₁]
        let μ := (paperCoreQuotientEquiv 2 (by decide)).symm (c₀, ν)
        have hbg : bgRank μ = j := by
          rw [← paperCharge_two_zero, paperCharge_paperCoreQuotientEquiv_symm]; simp [c₀]
        have hcard : μ.card = N := by
          have h1 : μ.card = ((coreChargeEquiv 2 (by decide)).symm c₀).1.card +
              2 * ∑ r : Fin 2, (ν r).card :=
            card_paperCoreQuotientEquiv_symm 2 (by decide) c₀ ν
          simp only [Fin.sum_univ_two, ν, Matrix.cons_val_zero, Matrix.cons_val_one,
            YoungDiagram.card_ofPartition] at h1
          have ha : a.1 + (m - a.1) = m := Nat.add_sub_of_le (Nat.le_of_lt_succ a.2)
          omega
        ⟨μ.toPartition hcard, by
          rw [partBgRank_def, YoungDiagram.ofPartition_toPartition]; exact hbg⟩
      left_inv := fun p ↦ by
        apply Subtype.ext; apply YoungDiagram.ofPartition_injective
        rw [YoungDiagram.ofPartition_toPartition]
        apply (paperCoreQuotientEquiv 2 (by decide)).injective
        rw [Equiv.apply_symm_apply, paperCoreQuotientEquiv_apply]
        refine Prod.ext (Subtype.ext (funext fun r ↦ ?_)) (funext fun r ↦ ?_)
        · fin_cases r
          · simp only [c₀, Fin.zero_eta, Matrix.cons_val_zero]
            rw [paperCharge_two_zero, ← partBgRank_def, p.2]
          · simp only [c₀, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [paperCharge_two_one, ← partBgRank_def, p.2]
        · fin_cases r <;> simp [YoungDiagram.ofPartition_toPartition]
      right_inv := fun ⟨_, _, _⟩ ↦
        sigma_partition_ext (by simp [YoungDiagram.ofPartition_toPartition])
          (by simp [YoungDiagram.ofPartition_toPartition]) }
  rw [bgPartitionCount_def, ← Fintype.card_subtype, Fintype.card_congr hbij,
    Fintype.card_sigma, bipartitionTotalCount_def]
  simp_rw [Fintype.card_prod]
  exact Fin.sum_univ_eq_sum_range
    (fun a ↦ Fintype.card (Nat.Partition a) * Fintype.card (Nat.Partition (m - a))) (m + 1)

theorem bgPartitionCount_eq_coeff_eulerEInv_sq (N : ℕ) (j : ℤ) (m : ℕ)
    (hN : (N : ℤ) = j * (2 * j - 1) + 2 * (m : ℤ)) :
    (bgPartitionCount N j : ℤ) = (eulerEInv ^ 2).coeff m := by
  rw [bgPartitionCount_eq_pairs N j m hN, coeff_eulerEInv_sq]

/-- Equation `eq:bg-pairs` (unsupported case): if $N$ is not of the form $j(2j - 1) + 2m$ with
$m \in \mathbb{N}$, then $p_j(N) = 0$. -/
theorem bgPartitionCount_eq_zero_of_not_exists (N : ℕ) (j : ℤ)
    (h : ¬ ∃ m : ℕ, (N : ℤ) = j * (2 * j - 1) + 2 * (m : ℤ)) :
    bgPartitionCount N j = 0 := by
  rw [bgPartitionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp; apply h
  let μ := YoungDiagram.ofPartition p
  have hcore : ((paperCore 2 (by decide) μ).1.card : ℤ) = j * (2 * j - 1) := by
    rw [card_twoCore_eq (paperCore 2 (by decide) μ).2, ← bgRank_eq_bgRank_twoCore,
      ← partBgRank_def, hp]
  have hcard := card_eq_core_add_mul_sum_paperQuotient 2 (by decide) μ
  have hμN : μ.card = N := YoungDiagram.card_ofPartition p
  exact ⟨∑ r : Fin 2, (paperQuotient 2 (by decide) μ r).card, by omega⟩

/-- Equation `eq:P-def` (plus sign): $\mathcal{P}_+(u, q) = S(u, q) / D(q)^2$. -/
theorem bgSeriesPlus_eq : bgSeriesPlus = thetaS * eulerDInvUQ ^ 2 := by
  refine PowerSeries.ext fun N ↦ LaurentPolynomial.ext fun j ↦ ?_
  rw [coeff_coeff_bgSeriesPlus]
  have hrhs : ((thetaS * eulerDInvUQ ^ 2).coeff N).coeff j =
      (PowerSeries.X ^ (j * (2 * j - 1)).toNat * eulerDInv ^ 2).coeff N := by
    rw [← coeff_coeffU, eulerDInvUQ_def, ← map_pow, coeffU_mul_liftZToUQ, coeffU_thetaS]
  rw [hrhs, PowerSeries.coeff_X_pow_mul']
  have hnn : 0 ≤ j * (2 * j - 1) := by rcases le_or_gt j 0 with h | h <;> nlinarith
  have hexp : eulerDInv ^ 2 = PowerSeries.expand 2 (NeZero.ne 2) (eulerEInv ^ 2) := by
    rw [eulerDInv_def, map_pow]
  split_ifs with hle
  · rw [hexp]
    by_cases hdvd : 2 ∣ N - (j * (2 * j - 1)).toNat
    · obtain ⟨m, hm⟩ := hdvd
      rw [hm, PowerSeries.coeff_expand_mul]
      exact bgPartitionCount_eq_coeff_eulerEInv_sq N j m (by omega)
    · rw [PowerSeries.coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hdvd,
        bgPartitionCount_eq_zero_of_not_exists N j (fun ⟨m, hm⟩ ↦ hdvd ⟨m, by omega⟩),
        Nat.cast_zero]
  · rw [bgPartitionCount_eq_zero_of_not_exists N j (fun ⟨m, hm⟩ ↦ by omega), Nat.cast_zero]

/-- Equation `eq:P-def` (minus sign): $\mathcal{P}_-(u, q) = S(u^{-1}, q) / D(q)^2$. -/
theorem bgSeriesMinus_eq : bgSeriesMinus = thetaSInv * eulerDInvUQ ^ 2 := by
  rw [bgSeriesMinus_def, bgSeriesPlus_eq, map_mul, map_pow, ← thetaSInv_def, eulerDInvUQ_def,
    invertU_liftZToUQ]

lemma isNonnegUQ_bgSeriesPlus : IsNonnegUQ bgSeriesPlus :=
  isNonnegUQ_iff.mpr fun N j ↦ by rw [coeff_coeff_bgSeriesPlus]; exact Nat.cast_nonneg _

lemma isNonnegUQ_bgSeriesMinus : IsNonnegUQ bgSeriesMinus := by
  rw [bgSeriesMinus_def]; exact isNonnegUQ_invertU isNonnegUQ_bgSeriesPlus

/-! ### Content counts, five-core runner charges, and integer crank -/

private def modFiveInd (r : Fin 5) (x : ℤ) : ℤ :=
  if x % 5 = (r.1 : ℤ) then 1 else 0

private lemma modFiveInd_succ (r : Fin 5) (x : ℤ) :
    modFiveInd (r + 1) x = modFiveInd r (x - 1) := by
  simp only [modFiveInd]
  have hiff : x % 5 = ((r + 1 : Fin 5).1 : ℤ) ↔ (x - 1) % 5 = (r.1 : ℤ) := by
    fin_cases r <;> simp <;> omega
  simp [hiff]

private lemma sum_row_contentCount_sub (r : Fin 5) (i L : ℕ) :
    ∑ j ∈ Finset.range L,
        (modFiveInd r ((j : ℤ) - (i : ℤ)) - modFiveInd (r + 1) ((j : ℤ) - (i : ℤ))) =
      modFiveInd r ((L : ℤ) - (i + 1 : ℤ)) - modFiveInd r (-(i + 1 : ℤ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, modFiveInd_succ,
      show ((L + 1 : ℕ) : ℤ) - (i + 1 : ℤ) = (L : ℤ) - (i : ℤ) by push_cast; ring,
      show (L : ℤ) - (i : ℤ) - 1 = (L : ℤ) - (i + 1 : ℤ) by ring]
    ring

private lemma contentCount_cast_eq_sum (r : Fin 5) (μ : YoungDiagram) :
    (contentCount r μ : ℤ) = ∑ c ∈ μ.cells, modFiveInd r ((c.2 : ℤ) - (c.1 : ℤ)) := by
  rw [contentCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [modFiveInd]; split_ifs <;> simp

/-- Equation `eq:residue-charges`: for every Young diagram $\mu$ and $r \in \mathrm{Fin}\, 5$,
$c_r(\mu) = R_r(\mu) - R_{r+1}(\mu)$. -/
theorem paperCharge_five_eq_contentCount_sub (μ : YoungDiagram) (r : Fin 5) :
    paperCharge 5 (by decide) μ r =
      (contentCount r μ : ℤ) - (contentCount (r + 1) μ : ℤ) := by
  set c := paperCharge 5 (by decide) μ
  set ν := paperQuotient 5 (by decide) μ
  obtain ⟨M, B, hMμ, _, hBμ, _, hMr, hMneg, hBr, hBneg⟩ :=
    exists_cutoff_bounds (by decide : 1 ≤ 5) c ν (-1) μ
  have hsum := sum_paperBetaSet_sub_bot_eq_runners 5 (by decide) (modFiveInd r) μ hMμ hBμ
    (le_refl (μ.colLen 0))
  simp only [Nat.cast_ofNat] at hsum
  have hlhs :
      (contentCount r μ : ℤ) - (contentCount (r + 1) μ : ℤ) =
        ∑ i ∈ Finset.range (μ.colLen 0),
          (modFiveInd r ((μ.rowLen i : ℤ) - (i + 1 : ℤ)) - modFiveInd r (-(i + 1 : ℤ))) := by
    rw [contentCount_cast_eq_sum, contentCount_cast_eq_sum, ← Finset.sum_sub_distrib,
      sum_cells_eq_sum_range_rowLen μ (le_refl (μ.colLen 0))]
    exact Finset.sum_congr rfl fun i _ ↦ sum_row_contentCount_sub r i (μ.rowLen i)
  rw [hlhs, hsum, Finset.sum_eq_single r]
  · have hind : ∀ k : ℤ, modFiveInd r (5 * k + (r.1 : ℤ)) = 1 := fun k ↦ by
      simp only [modFiveInd, Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (by omega : 0 ≤ (r.1 : ℤ)) (by omega : (r.1 : ℤ) < 5), ↓reduceIte]
    simp_rw [hind, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [paperRunner_eq_shiftedBetaSet 5 (by decide) μ r, paperRunner_bot 5 (by decide) r,
      card_mayaCutoffFinset_shiftedBetaSet_eq (c r - 1) (ν r) (hMr r) (hBr r),
      card_mayaCutoffFinset_shiftedBetaSet_eq (M := M) (B := B) (0 - 1) ⊥
        (by rw [YoungDiagram.colLen_bot]; omega) (by rw [YoungDiagram.rowLen_bot]; omega)]
    ring
  · intro s _ hsr
    have hzero : ∀ k : ℤ, modFiveInd r (5 * k + (s.1 : ℤ)) = 0 := fun k ↦ by
      simp only [modFiveInd, Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (by omega : 0 ≤ (s.1 : ℤ)) (by omega : (s.1 : ℤ) < 5)]
      have hne : (s.1 : ℤ) ≠ (r.1 : ℤ) := fun h ↦ hsr (Fin.ext (by omega))
      simp [hne]
    simp_rw [hzero, Finset.sum_const_zero, sub_self]
  · intro h; exact False.elim (h (Finset.mem_univ r))

/-- Equation `eq:integer-crank` (first identity): for every Young diagram $\mu$,
$\mathrm{cc}(\mu) = 1 + c_1(\mu) + c_2(\mu) - 2 c_4(\mu)$. -/
theorem fiveCoreCrank_eq_charges (μ : YoungDiagram) :
    fiveCoreCrank μ =
      1 + paperCharge 5 (by decide) μ 1 + paperCharge 5 (by decide) μ 2 -
        2 * paperCharge 5 (by decide) μ 4 := by
  rw [fiveCoreCrank_def, paperCharge_five_eq_contentCount_sub μ 1,
    paperCharge_five_eq_contentCount_sub μ 2, paperCharge_five_eq_contentCount_sub μ 4,
    show (1 : Fin 5) + 1 = 2 by decide, show (2 : Fin 5) + 1 = 3 by decide,
    show (4 : Fin 5) + 1 = 0 by decide]
  ring

/-- The integer five-core crank depends only on the five-core of $\mu$. -/
theorem fiveCoreCrank_eq_fiveCore (μ : YoungDiagram) :
    fiveCoreCrank μ = fiveCoreCrank (paperCore 5 (by decide) μ).1 := by
  rw [fiveCoreCrank_eq_charges, fiveCoreCrank_eq_charges,
    paperCharge_core 5 (by decide) μ 1, paperCharge_core 5 (by decide) μ 2,
    paperCharge_core 5 (by decide) μ 4]

lemma fiveCoreCrank_paperCoreQuotientEquiv_symm (c : ZeroSumCharge 5) (ν : Fin 5 → YoungDiagram) :
    fiveCoreCrank ((paperCoreQuotientEquiv 5 (by decide)).symm (c, ν)) =
      1 + c.1 1 + c.1 2 - 2 * c.1 4 := by
  rw [fiveCoreCrank_eq_charges, paperCharge_paperCoreQuotientEquiv_symm]

end Papers.arxiv_2610_28186
