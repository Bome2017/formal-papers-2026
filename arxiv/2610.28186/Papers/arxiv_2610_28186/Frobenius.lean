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
public import PaperLib.Combinatorics.Young.FrobeniusSymbol
public import PaperLib.Combinatorics.Enumerative.Partition
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frobenius Coordinates for the Joint Generating Function

Formalization of Appendix B of `arXiv:2610.28186` under standard Lean axioms: the $5$-periodic
Frobenius weight sequence $\eta$ and content weight $\gamma$, the diagonal-hook specialization
formulas for partition size, BG-rank, and integer five-core crank (`lem:frobenius-weights`), the
constant-term infinite product identity for the full partition generating series
(`eq:frobenius-product`), its degree-$N$ finite truncation bound, and the $5n + 4$ specialization
to the joint generating series $\Psi$.

## Main declarations

- `frobeniusEta`, `crankContentWeight`: $5$-periodic Frobenius and content weight sequences, with
  `fiveCoreCrank_eq_one_add_sum_contentWeight`, `sum_crankContentWeight_arm`, and
  `sum_crankContentWeight_leg`.
- `frobenius_size`, `frobenius_size_sets`, `frobenius_bg`, `frobenius_bg_sets`,
  `frobenius_crank`, `frobenius_crank_sets`: Lemma `lem:frobenius-weights`
  (Equations `eq:frobenius-size`, `eq:frobenius-bg`, `eq:frobenius-crank`).
- `FrobCoeff`, `FrobSeries`, `allPartitionsSeries`, `armFactor`, `legFactor`,
  `frobeniusProdTrunc`, `frobeniusProd`, `coeffV0`: formal series and Frobenius product factors.
- `coeff_frobeniusProd_eq_trunc`, `frobeniusProd_eq_tprod`: stabilization and topological infinite
  product convergence in `PowerSeries.WithPiTopology`.
- `frobenius_product_identity`, `frobenius_truncation_eq`,
  `jointSeries_coeff_eq_allPartitionsSeries`: Equation `eq:frobenius-product`, the degree-$N$
  truncation remark, and the connection to `jointSeries`.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Appendix B
  (lines 3156–3247): Lemma `lem:frobenius-weights`, Equations `eq:frobenius-size`,
  `eq:frobenius-bg`, `eq:frobenius-crank`, `eq:frobenius-product`, and the degree-$N$ truncation
  remark.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial

/-! ### Periodic Frobenius weight sequence $\eta$ and content weight $\gamma$ -/

/-- The $5$-periodic Frobenius weight sequence $\eta$ taking values $(0, 1, 1, 0, -2)$ on residue
classes $0, 1, 2, 3, 4 \pmod 5$ (Appendix B). -/
def frobeniusEta (k : ℤ) : ℤ :=
  if k % 5 = 0 then 0
  else if k % 5 = 1 then 1
  else if k % 5 = 2 then 1
  else if k % 5 = 3 then 0
  else -2

/-- Definitional formula for `frobeniusEta`. -/
lemma frobeniusEta_def (k : ℤ) :
    frobeniusEta k =
      if k % 5 = 0 then 0
      else if k % 5 = 1 then 1
      else if k % 5 = 2 then 1
      else if k % 5 = 3 then 0
      else -2 := by rfl

@[simp] lemma frobeniusEta_zero : frobeniusEta 0 = 0 := by rfl
@[simp] lemma frobeniusEta_one : frobeniusEta 1 = 1 := by rfl
@[simp] lemma frobeniusEta_two : frobeniusEta 2 = 1 := by rfl
@[simp] lemma frobeniusEta_three : frobeniusEta 3 = 0 := by rfl
@[simp] lemma frobeniusEta_four : frobeniusEta 4 = -2 := by rfl
@[simp] lemma frobeniusEta_neg_one : frobeniusEta (-1) = -2 := by rfl

lemma frobeniusEta_add_five (k : ℤ) : frobeniusEta (k + 5) = frobeniusEta k := by
  simp only [frobeniusEta_def, Int.add_emod_right]

lemma frobeniusEta_emod (k : ℤ) : frobeniusEta (k % 5) = frobeniusEta k := by
  simp only [frobeniusEta_def, Int.emod_emod]

/-- The $5$-periodic content weight $\gamma_k = 2 - (k \bmod 5)$ taking values
$(2, 1, 0, -1, -2)$ on residue classes $0, 1, 2, 3, 4 \pmod 5$ (Appendix B). -/
def crankContentWeight (k : ℤ) : ℤ :=
  2 - k % 5

/-- Definitional formula for `crankContentWeight`. -/
lemma crankContentWeight_def (k : ℤ) : crankContentWeight k = 2 - k % 5 := by rfl

@[simp] lemma crankContentWeight_zero : crankContentWeight 0 = 2 := by rfl
@[simp] lemma crankContentWeight_one : crankContentWeight 1 = 1 := by rfl
@[simp] lemma crankContentWeight_two : crankContentWeight 2 = 0 := by rfl
@[simp] lemma crankContentWeight_three : crankContentWeight 3 = -1 := by rfl
@[simp] lemma crankContentWeight_four : crankContentWeight 4 = -2 := by rfl

lemma crankContentWeight_add_five (k : ℤ) :
    crankContentWeight (k + 5) = crankContentWeight k := by
  simp only [crankContentWeight_def, Int.add_emod_right]

/-- Telescoping difference identity $\eta_k - \eta_{k-1} = \gamma_k$ for all
$k \in \mathbb{Z}$. -/
lemma frobeniusEta_sub_pred (k : ℤ) :
    frobeniusEta k - frobeniusEta (k - 1) = crankContentWeight k := by
  have hr : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  rcases hr with h | h | h | h | h
  · have h1 : (k - 1) % 5 = 4 := by omega
    simp [frobeniusEta_def, crankContentWeight_def, h, h1]
  · have h1 : (k - 1) % 5 = 0 := by omega
    simp [frobeniusEta_def, crankContentWeight_def, h, h1]
  · have h1 : (k - 1) % 5 = 1 := by omega
    simp [frobeniusEta_def, crankContentWeight_def, h, h1]
  · have h1 : (k - 1) % 5 = 2 := by omega
    simp [frobeniusEta_def, crankContentWeight_def, h, h1]
  · have h1 : (k - 1) % 5 = 3 := by omega
    simp [frobeniusEta_def, crankContentWeight_def, h, h1]

/-- Expresses `fiveCoreCrank μ` as $1 + \sum_{c \in \mu} \gamma_{c_2 - c_1}$. -/
theorem fiveCoreCrank_eq_one_add_sum_contentWeight (μ : YoungDiagram) :
    fiveCoreCrank μ = 1 + ∑ c ∈ μ.cells, crankContentWeight ((c.2 : ℤ) - (c.1 : ℤ)) := by
  let f : ℕ × ℕ → Fin 5 := fun c ↦
    ⟨(((c.2 : ℤ) - (c.1 : ℤ)) % 5).toNat, by
      have h1 : 0 ≤ ((c.2 : ℤ) - (c.1 : ℤ)) % 5 := Int.emod_nonneg _ (by decide)
      have h2 : ((c.2 : ℤ) - (c.1 : ℤ)) % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
      omega⟩
  have hfib :
      ∑ r : Fin 5, ∑ c ∈ μ.cells.filter (fun c ↦ f c = r),
          crankContentWeight ((c.2 : ℤ) - (c.1 : ℤ)) =
        ∑ c ∈ μ.cells, crankContentWeight ((c.2 : ℤ) - (c.1 : ℤ)) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have hterm : ∀ r : Fin 5,
      ∑ c ∈ μ.cells.filter (fun c ↦ f c = r),
          crankContentWeight ((c.2 : ℤ) - (c.1 : ℤ)) =
        (contentCount r μ : ℤ) * (2 - (r.1 : ℤ)) := by
    intro r
    have hflt : μ.cells.filter (fun c ↦ f c = r) =
        μ.cells.filter (fun c ↦ ((c.2 : ℤ) - (c.1 : ℤ)) % 5 = (r.1 : ℤ)) := by
      refine Finset.filter_congr fun c _ ↦ ?_
      have h1 : 0 ≤ ((c.2 : ℤ) - (c.1 : ℤ)) % 5 := Int.emod_nonneg _ (by decide)
      have h2 : ((c.2 : ℤ) - (c.1 : ℤ)) % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
      simp only [f, Fin.ext_iff]
      omega
    rw [hflt]
    have hcongr :
        ∑ c ∈ μ.cells.filter (fun c ↦ ((c.2 : ℤ) - (c.1 : ℤ)) % 5 = (r.1 : ℤ)),
            crankContentWeight ((c.2 : ℤ) - (c.1 : ℤ)) =
          ∑ _c ∈ μ.cells.filter (fun c ↦ ((c.2 : ℤ) - (c.1 : ℤ)) % 5 = (r.1 : ℤ)),
            (2 - (r.1 : ℤ)) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [crankContentWeight_def, (Finset.mem_filter.mp hc).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, contentCount_def]
  rw [← hfib]
  simp_rw [hterm]
  rw [Fin.sum_univ_five, fiveCoreCrank_def]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Arm partial-sum identity $\sum_{r=0}^a \gamma_r = 2 + \eta_a$ (Appendix B). -/
theorem sum_crankContentWeight_arm (a : ℕ) :
    ∑ r ∈ Finset.range (a + 1), crankContentWeight (r : ℤ) = 2 + frobeniusEta (a : ℤ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep := frobeniusEta_sub_pred ((a + 1 : ℕ) : ℤ)
    have hsub : ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) := by push_cast; ring
    rw [hsub] at hstep
    linarith

/-- Leg partial-sum identity $\sum_{r=1}^b \gamma_{-r} = -2 - \eta_{-b-1}$, including $b = 0$
(Appendix B). -/
theorem sum_crankContentWeight_leg (b : ℕ) :
    ∑ r ∈ Finset.Icc 1 b, crankContentWeight (-(r : ℤ)) = -2 - frobeniusEta (-(b : ℤ) - 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ b + 1), ih]
    have hstep := frobeniusEta_sub_pred (-((b + 1 : ℕ) : ℤ))
    have h1 : -((b + 1 : ℕ) : ℤ) = -(b : ℤ) - 1 := by push_cast; ring
    rw [h1] at hstep ⊢
    linarith

/-! ### Diagonal hook decomposition and Lemma `lem:frobenius-weights` -/

private lemma sum_cells_eq_sum_frobenius_hooks {M : Type*} [AddCommMonoid M]
    (μ : YoungDiagram) (f : ℕ × ℕ → M) :
    ∑ c ∈ μ.cells, f c =
      ∑ i ∈ Finset.range μ.durfee,
        ((∑ r ∈ Finset.range (μ.frobeniusArm i + 1), f (i, i + r)) +
         (∑ r ∈ Finset.Icc 1 (μ.frobeniusLeg i), f (i + r, i))) := by
  rw [← Finset.sum_filter_add_sum_filter_not μ.cells (fun c ↦ c.1 ≤ c.2) f]
  have harm_eq :
      μ.cells.filter (fun c ↦ c.1 ≤ c.2) =
        (Finset.range μ.durfee).biUnion fun i ↦
          (Finset.range (μ.frobeniusArm i + 1)).image fun r ↦ (i, i + r) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hab_mem, hab⟩
      have haa : (a, a) ∈ μ := μ.up_left_mem le_rfl hab hab_mem
      have ha_lt : a < μ.durfee := YoungDiagram.lt_durfee_iff.mpr haa
      have ha_row : a < μ.rowLen a := YoungDiagram.mem_iff_lt_rowLen.mp haa
      have hb_row : b < μ.rowLen a := YoungDiagram.mem_iff_lt_rowLen.mp hab_mem
      have harm : μ.frobeniusArm a = μ.rowLen a - 1 - a :=
        YoungDiagram.frobeniusArm_eq_rowLen_sub μ a
      exact ⟨a, ha_lt, b - a, by omega, rfl, by omega⟩
    · rintro ⟨i, hi, r, hr, rfl, rfl⟩
      have hii : (i, i) ∈ μ := YoungDiagram.lt_durfee_iff.mp hi
      have hi_row : i < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hii
      have harm : μ.frobeniusArm i = μ.rowLen i - 1 - i :=
        YoungDiagram.frobeniusArm_eq_rowLen_sub μ i
      exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega), by omega⟩
  have hleg_eq :
      μ.cells.filter (fun c ↦ ¬ c.1 ≤ c.2) =
        (Finset.range μ.durfee).biUnion fun i ↦
          (Finset.Icc 1 (μ.frobeniusLeg i)).image fun r ↦ (i + r, i) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨hab_mem, hba⟩
      have hbb : (b, b) ∈ μ := μ.up_left_mem (by omega) le_rfl hab_mem
      have hb_lt : b < μ.durfee := YoungDiagram.lt_durfee_iff.mpr hbb
      have hb_col : b < μ.colLen b := YoungDiagram.mem_iff_lt_colLen.mp hbb
      have ha_col : a < μ.colLen b := YoungDiagram.mem_iff_lt_colLen.mp hab_mem
      have hleg : μ.frobeniusLeg b = μ.colLen b - 1 - b :=
        YoungDiagram.frobeniusLeg_eq_colLen_sub μ b
      exact ⟨b, hb_lt, a - b, ⟨by omega, by omega⟩, by omega, rfl⟩
    · rintro ⟨i, hi, r, ⟨hr1, hr2⟩, rfl, rfl⟩
      have hii : (i, i) ∈ μ := YoungDiagram.lt_durfee_iff.mp hi
      have hi_col : i < μ.colLen i := YoungDiagram.mem_iff_lt_colLen.mp hii
      have hleg : μ.frobeniusLeg i = μ.colLen i - 1 - i :=
        YoungDiagram.frobeniusLeg_eq_colLen_sub μ i
      exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega), by omega⟩
  have harm_sum :
      ∑ c ∈ μ.cells.filter (fun c ↦ c.1 ≤ c.2), f c =
        ∑ i ∈ Finset.range μ.durfee, ∑ r ∈ Finset.range (μ.frobeniusArm i + 1), f (i, i + r) := by
    rw [harm_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finset.sum_image fun _ _ _ _ h ↦ by injection h with _ h2; omega
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hc2
      exact hij (congrArg Prod.fst heq).symm
  have hleg_sum :
      ∑ c ∈ μ.cells.filter (fun c ↦ ¬ c.1 ≤ c.2), f c =
        ∑ i ∈ Finset.range μ.durfee, ∑ r ∈ Finset.Icc 1 (μ.frobeniusLeg i), f (i + r, i) := by
    rw [hleg_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finset.sum_image fun _ _ _ _ h ↦ by injection h with h1 _; omega
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hc1
      obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hc2
      exact hij (congrArg Prod.snd heq).symm
  rw [harm_sum, hleg_sum, ← Finset.sum_add_distrib]

private lemma sum_frobeniusTop_eq {M : Type*} [AddCommMonoid M]
    (μ : YoungDiagram) (g : ℕ → M) :
    ∑ a ∈ μ.frobeniusTop, g a = ∑ i ∈ Finset.range μ.durfee, g (μ.frobeniusArm i) := by
  rw [YoungDiagram.frobeniusTop_def]
  exact Finset.sum_image fun _ hi _ hj ↦
    μ.strictAntiOn_frobeniusArm.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

private lemma sum_frobeniusBot_eq {M : Type*} [AddCommMonoid M]
    (μ : YoungDiagram) (g : ℕ → M) :
    ∑ b ∈ μ.frobeniusBot, g b = ∑ i ∈ Finset.range μ.durfee, g (μ.frobeniusLeg i) := by
  rw [YoungDiagram.frobeniusBot_def]
  exact Finset.sum_image fun _ hi _ hj ↦
    μ.strictAntiOn_frobeniusLeg.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

private lemma sum_neg_one_pow_range_succ (a : ℕ) :
    ∑ r ∈ Finset.range (a + 1), (-1 : ℤ) ^ r = if Even a then 1 else 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases ha : Even a
    · have ha' : ¬ Even (a + 1) := by rw [Nat.even_add_one]; exact not_not.mpr ha
      have hpow : (-1 : ℤ) ^ (a + 1) = -1 := by
        rw [pow_succ, ha.neg_one_pow]; ring
      simp [ha, ha', hpow]
    · have ha' : Even (a + 1) := by rwa [Nat.even_add_one]
      have hpow : (-1 : ℤ) ^ (a + 1) = 1 := ha'.neg_one_pow
      simp [ha, ha', hpow]

private lemma sum_neg_one_pow_Icc (b : ℕ) :
    ∑ r ∈ Finset.Icc 1 b, (-1 : ℤ) ^ r = -(if Odd b then (1 : ℤ) else 0) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ b + 1), ih]
    by_cases hb : Odd b
    · have hb' : ¬ Odd (b + 1) := by
        rw [Nat.odd_iff] at hb ⊢; omega
      have hev : Even (b + 1) := by
        rw [Nat.even_iff]; rw [Nat.odd_iff] at hb; omega
      simp [hb, hb', hev.neg_one_pow]
    · have hb' : Odd (b + 1) := by
        rw [Nat.odd_iff] at hb ⊢; omega
      simp [hb, hb', hb'.neg_one_pow]

/-- **Lemma `lem:frobenius-weights` (size formula, Equation `eq:frobenius-size`)**:
$|\lambda| = \sum_{i=1}^d (\alpha_i + \beta_i + 1)$. -/
theorem frobenius_size (μ : YoungDiagram) :
    μ.card = ∑ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i + μ.frobeniusLeg i + 1) := by
  rw [YoungDiagram.card_eq_durfee_add_sum_frobenius]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

/-- Set form of the Frobenius size formula:
$|\lambda| = \sum_{a \in A} (a + 1) + \sum_{b \in B} b$. -/
theorem frobenius_size_sets (μ : YoungDiagram) :
    μ.card = (∑ a ∈ μ.frobeniusTop, (a + 1)) + ∑ b ∈ μ.frobeniusBot, b := by
  rw [frobenius_size, sum_frobeniusTop_eq, sum_frobeniusBot_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by omega

/-- **Lemma `lem:frobenius-weights` (BG-rank formula, Equation `eq:frobenius-bg`)**:
$\mathrm{BG}(\lambda) = \sum_{i=1}^d (\mathbf{1}_{\alpha_i\text{ even}} -
\mathbf{1}_{\beta_i\text{ odd}})$. -/
theorem frobenius_bg (μ : YoungDiagram) :
    bgRank μ =
      ∑ i ∈ Finset.range μ.durfee,
        ((if Even (μ.frobeniusArm i) then (1 : ℤ) else 0) -
          (if Odd (μ.frobeniusLeg i) then (1 : ℤ) else 0)) := by
  rw [bgRank_def, sum_cells_eq_sum_frobenius_hooks]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have harm :
      ∑ r ∈ Finset.range (μ.frobeniusArm i + 1), (-1 : ℤ) ^ (i + (i + r)) =
        if Even (μ.frobeniusArm i) then (1 : ℤ) else 0 := by
    have hcongr :
        ∑ r ∈ Finset.range (μ.frobeniusArm i + 1), (-1 : ℤ) ^ (i + (i + r)) =
          ∑ r ∈ Finset.range (μ.frobeniusArm i + 1), (-1 : ℤ) ^ r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show i + (i + r) = 2 * i + r by omega, pow_add, pow_mul]
      norm_num
    rw [hcongr, sum_neg_one_pow_range_succ]
  have hleg :
      ∑ r ∈ Finset.Icc 1 (μ.frobeniusLeg i), (-1 : ℤ) ^ (i + r + i) =
        -(if Odd (μ.frobeniusLeg i) then (1 : ℤ) else 0) := by
    have hcongr :
        ∑ r ∈ Finset.Icc 1 (μ.frobeniusLeg i), (-1 : ℤ) ^ (i + r + i) =
          ∑ r ∈ Finset.Icc 1 (μ.frobeniusLeg i), (-1 : ℤ) ^ r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show i + r + i = 2 * i + r by omega, pow_add, pow_mul]
      norm_num
    rw [hcongr, sum_neg_one_pow_Icc]
  rw [harm, hleg, sub_eq_add_neg]

/-- Set form of the Frobenius BG-rank formula:
$\mathrm{BG}(\lambda) = \sum_{a \in A} \mathbf{1}_{a\text{ even}} -
\sum_{b \in B} \mathbf{1}_{b\text{ odd}}$. -/
theorem frobenius_bg_sets (μ : YoungDiagram) :
    bgRank μ =
      (∑ a ∈ μ.frobeniusTop, if Even a then (1 : ℤ) else 0) -
        ∑ b ∈ μ.frobeniusBot, if Odd b then (1 : ℤ) else 0 := by
  rw [frobenius_bg, sum_frobeniusTop_eq, sum_frobeniusBot_eq, Finset.sum_sub_distrib]

/-- **Lemma `lem:frobenius-weights` (crank formula, Equation `eq:frobenius-crank`)**:
$\mathrm{cc}(\lambda) = 1 + \sum_{i=1}^d (\eta_{\alpha_i} - \eta_{-\beta_i-1})$. -/
theorem frobenius_crank (μ : YoungDiagram) :
    fiveCoreCrank μ =
      1 + ∑ i ∈ Finset.range μ.durfee,
        (frobeniusEta (μ.frobeniusArm i : ℤ) - frobeniusEta (-(μ.frobeniusLeg i : ℤ) - 1)) := by
  rw [fiveCoreCrank_eq_one_add_sum_contentWeight, sum_cells_eq_sum_frobenius_hooks]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have harm :
      ∑ r ∈ Finset.range (μ.frobeniusArm i + 1),
          crankContentWeight (((i + r : ℕ) : ℤ) - (i : ℤ)) =
        2 + frobeniusEta (μ.frobeniusArm i : ℤ) := by
    have hcongr :
        ∑ r ∈ Finset.range (μ.frobeniusArm i + 1),
            crankContentWeight (((i + r : ℕ) : ℤ) - (i : ℤ)) =
          ∑ r ∈ Finset.range (μ.frobeniusArm i + 1), crankContentWeight (r : ℤ) :=
      Finset.sum_congr rfl fun r _ ↦ by congr 1; push_cast; ring
    rw [hcongr, sum_crankContentWeight_arm]
  have hleg :
      ∑ r ∈ Finset.Icc 1 (μ.frobeniusLeg i),
          crankContentWeight ((i : ℤ) - ((i + r : ℕ) : ℤ)) =
        -2 - frobeniusEta (-(μ.frobeniusLeg i : ℤ) - 1) := by
    have hcongr :
        ∑ r ∈ Finset.Icc 1 (μ.frobeniusLeg i),
            crankContentWeight ((i : ℤ) - ((i + r : ℕ) : ℤ)) =
          ∑ r ∈ Finset.Icc 1 (μ.frobeniusLeg i), crankContentWeight (-(r : ℤ)) :=
      Finset.sum_congr rfl fun r _ ↦ by congr 1; push_cast; ring
    rw [hcongr, sum_crankContentWeight_leg]
  rw [harm, hleg]
  ring

/-- Set form of the Frobenius crank formula:
$\mathrm{cc}(\lambda) = 1 + \sum_{a \in A} \eta_a - \sum_{b \in B} \eta_{-b-1}$. -/
theorem frobenius_crank_sets (μ : YoungDiagram) :
    fiveCoreCrank μ =
      1 + (∑ a ∈ μ.frobeniusTop, frobeniusEta (a : ℤ)) -
        ∑ b ∈ μ.frobeniusBot, frobeniusEta (-(b : ℤ) - 1) := by
  rw [frobenius_crank, sum_frobeniusTop_eq, sum_frobeniusBot_eq, Finset.sum_sub_distrib]
  ring

/-! ### Constant-term infinite product identity (`eq:frobenius-product`) and truncation -/

/-- Coefficient ring $\mathbb{Z}[v^{\pm 1}, u^{\pm 1}, z^{\pm 1}]$ with outer variable $v$,
middle variable $u$, and inner variable $z$. -/
abbrev FrobCoeff : Type := LaurentPolynomial (LaurentPolynomial (LaurentPolynomial ℤ))

/-- Formal power series ring $\mathbb{Z}[v^{\pm 1}, u^{\pm 1}, z^{\pm 1}][[t]]$ for the
Frobenius constant-term identity. -/
abbrev FrobSeries : Type := PowerSeries FrobCoeff

/-- Full partition generating series
$\sum_{\lambda} t^{|\lambda|} u^{\mathrm{BG}(\lambda)} z^{\mathrm{cc}(\lambda)} \in
\mathbb{Z}[u^{\pm 1}, z^{\pm 1}][[t]]$ (left-hand side of Equation `eq:frobenius-product`). -/
noncomputable def allPartitionsSeries : SeriesUZQ :=
  PowerSeries.mk fun N ↦
    ∑ p : Nat.Partition N,
      LaurentPolynomial.T (partBgRank p) *
        LaurentPolynomial.C (LaurentPolynomial.T (partFiveCoreCrank p))

/-- Definitional formula for `allPartitionsSeries`. -/
lemma allPartitionsSeries_def :
    allPartitionsSeries =
      PowerSeries.mk fun N ↦
        ∑ p : Nat.Partition N,
          LaurentPolynomial.T (partBgRank p) *
            LaurentPolynomial.C (LaurentPolynomial.T (partFiveCoreCrank p)) := by rfl

@[simp]
lemma coeff_allPartitionsSeries (N : ℕ) :
    allPartitionsSeries.coeff N =
      ∑ p : Nat.Partition N,
        LaurentPolynomial.T (partBgRank p) *
          LaurentPolynomial.C (LaurentPolynomial.T (partFiveCoreCrank p)) := by
  simp [allPartitionsSeries_def]

/-- The $a$-th arm factor $1 + v u^{\mathbf{1}_{a\text{ even}}} z^{\eta_a} t^{a+1}$ of
Equation `eq:frobenius-product`. -/
noncomputable def armFactor (a : ℕ) : FrobSeries :=
  1 + PowerSeries.C
    (LaurentPolynomial.T 1 *
      LaurentPolynomial.C
        (LaurentPolynomial.T (if Even a then 1 else 0) *
          LaurentPolynomial.C (LaurentPolynomial.T (frobeniusEta (a : ℤ))))) *
    PowerSeries.X ^ (a + 1)

/-- Definitional formula for `armFactor`. -/
lemma armFactor_def (a : ℕ) :
    armFactor a =
      1 + PowerSeries.C
        (LaurentPolynomial.T 1 *
          LaurentPolynomial.C
            (LaurentPolynomial.T (if Even a then 1 else 0) *
              LaurentPolynomial.C (LaurentPolynomial.T (frobeniusEta (a : ℤ))))) *
        PowerSeries.X ^ (a + 1) := by rfl

/-- The $b$-th leg factor $1 + v^{-1} u^{-\mathbf{1}_{b\text{ odd}}} z^{-\eta_{-b-1}} t^b$ of
Equation `eq:frobenius-product`. -/
noncomputable def legFactor (b : ℕ) : FrobSeries :=
  1 + PowerSeries.C
    (LaurentPolynomial.T (-1) *
      LaurentPolynomial.C
        (LaurentPolynomial.T (if Odd b then -1 else 0) *
          LaurentPolynomial.C (LaurentPolynomial.T (-frobeniusEta (-(b : ℤ) - 1))))) *
    PowerSeries.X ^ b

/-- Definitional formula for `legFactor`. -/
lemma legFactor_def (b : ℕ) :
    legFactor b =
      1 + PowerSeries.C
        (LaurentPolynomial.T (-1) *
          LaurentPolynomial.C
            (LaurentPolynomial.T (if Odd b then -1 else 0) *
              LaurentPolynomial.C (LaurentPolynomial.T (-frobeniusEta (-(b : ℤ) - 1))))) *
        PowerSeries.X ^ b := by rfl

/-- Finite truncation $\prod_{0 \le a < M} \mathrm{armFactor}(a) \prod_{0 \le b < M}
\mathrm{legFactor}(b)$ of the Frobenius infinite product. -/
noncomputable def frobeniusProdTrunc (M : ℕ) : FrobSeries :=
  (∏ a ∈ Finset.range M, armFactor a) * (∏ b ∈ Finset.range M, legFactor b)

/-- Definitional formula for `frobeniusProdTrunc`. -/
lemma frobeniusProdTrunc_def (M : ℕ) :
    frobeniusProdTrunc M =
      (∏ a ∈ Finset.range M, armFactor a) * (∏ b ∈ Finset.range M, legFactor b) := by rfl

/-- The full Frobenius infinite product
$\prod_{a \ge 0} \mathrm{armFactor}(a) \prod_{b \ge 0} \mathrm{legFactor}(b)$ in
$\mathbb{Z}[v^{\pm 1}, u^{\pm 1}, z^{\pm 1}][[t]]$, defined via its stabilized degree-$N$
coefficients. -/
noncomputable def frobeniusProd : FrobSeries :=
  PowerSeries.mk fun N ↦ (frobeniusProdTrunc (N + 1)).coeff N

/-- Definitional formula for `frobeniusProd`. -/
lemma frobeniusProd_def :
    frobeniusProd = PowerSeries.mk fun N ↦ (frobeniusProdTrunc (N + 1)).coeff N := by rfl

/-- Extract the constant term $[v^0]$ degree by degree, mapping `FrobSeries` to `SeriesUZQ`. -/
noncomputable def coeffV0 (F : FrobSeries) : SeriesUZQ :=
  PowerSeries.mk fun n ↦ (F.coeff n).coeff 0

/-- Definitional formula for `coeffV0`. -/
lemma coeffV0_def (F : FrobSeries) :
    coeffV0 F = PowerSeries.mk fun n ↦ (F.coeff n).coeff 0 := by rfl

@[simp]
lemma coeff_coeffV0 (F : FrobSeries) (n : ℕ) :
    (coeffV0 F).coeff n = (F.coeff n).coeff 0 := by
  simp [coeffV0_def]

/-! #### Monomial expansion and stabilization helpers -/

private noncomputable def frobMonom (v u z : ℤ) (d : ℕ) : FrobSeries :=
  PowerSeries.C
    (LaurentPolynomial.T v *
      LaurentPolynomial.C
        (LaurentPolynomial.T u * LaurentPolynomial.C (LaurentPolynomial.T z))) *
    PowerSeries.X ^ d

private lemma frobMonom_zero : frobMonom 0 0 0 0 = 1 := by
  simp [frobMonom]

private lemma frobMonom_mul (v₁ u₁ z₁ v₂ u₂ z₂ : ℤ) (d₁ d₂ : ℕ) :
    frobMonom v₁ u₁ z₁ d₁ * frobMonom v₂ u₂ z₂ d₂ =
      frobMonom (v₁ + v₂) (u₁ + u₂) (z₁ + z₂) (d₁ + d₂) := by
  let c₁ : FrobCoeff :=
    LaurentPolynomial.T v₁ *
      LaurentPolynomial.C
        (LaurentPolynomial.T u₁ * LaurentPolynomial.C (LaurentPolynomial.T z₁))
  let c₂ : FrobCoeff :=
    LaurentPolynomial.T v₂ *
      LaurentPolynomial.C
        (LaurentPolynomial.T u₂ * LaurentPolynomial.C (LaurentPolynomial.T z₂))
  let c₁₂ : FrobCoeff :=
    LaurentPolynomial.T (v₁ + v₂) *
      LaurentPolynomial.C
        (LaurentPolynomial.T (u₁ + u₂) * LaurentPolynomial.C (LaurentPolynomial.T (z₁ + z₂)))
  have hC : c₁ * c₂ = c₁₂ := by
    simp only [c₁, c₂, c₁₂, LaurentPolynomial.T_add, map_mul]
    ring
  change (PowerSeries.C c₁ * PowerSeries.X ^ d₁) * (PowerSeries.C c₂ * PowerSeries.X ^ d₂) =
    PowerSeries.C c₁₂ * PowerSeries.X ^ (d₁ + d₂)
  rw [← hC, map_mul PowerSeries.C c₁ c₂, pow_add]
  ring

private lemma prod_frobMonom (S : Finset ℕ) (fv fu fz : ℕ → ℤ) (fd : ℕ → ℕ) :
    ∏ k ∈ S, frobMonom (fv k) (fu k) (fz k) (fd k) =
      frobMonom (∑ k ∈ S, fv k) (∑ k ∈ S, fu k) (∑ k ∈ S, fz k) (∑ k ∈ S, fd k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [frobMonom_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, frobMonom_mul, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.sum_insert ha, Finset.sum_insert ha]

private def sizeOfSets (A B : Finset ℕ) : ℕ :=
  (∑ a ∈ A, (a + 1)) + ∑ b ∈ B, b

private def bgOfSets (A B : Finset ℕ) : ℤ :=
  (∑ a ∈ A, if Even a then (1 : ℤ) else 0) - ∑ b ∈ B, if Odd b then (1 : ℤ) else 0

private def etaOfSets (A B : Finset ℕ) : ℤ :=
  (∑ a ∈ A, frobeniusEta (a : ℤ)) - ∑ b ∈ B, frobeniusEta (-(b : ℤ) - 1)

private lemma frobeniusProdTrunc_eq_sum (M : ℕ) :
    frobeniusProdTrunc M =
      ∑ p ∈ (Finset.range M).powerset ×ˢ (Finset.range M).powerset,
        frobMonom ((p.1.card : ℤ) - (p.2.card : ℤ))
          (bgOfSets p.1 p.2) (etaOfSets p.1 p.2) (sizeOfSets p.1 p.2) := by
  have harm :
      ∏ a ∈ Finset.range M, armFactor a =
        ∑ A ∈ (Finset.range M).powerset,
          frobMonom (A.card : ℤ)
            (∑ a ∈ A, if Even a then (1 : ℤ) else 0)
            (∑ a ∈ A, frobeniusEta (a : ℤ))
            (∑ a ∈ A, (a + 1)) := by
    have h1 : (fun a : ℕ ↦ armFactor a) =
        fun a : ℕ ↦
          1 + frobMonom 1 (if Even a then 1 else 0) (frobeniusEta (a : ℤ)) (a + 1) := by
      funext a; rfl
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [prod_frobMonom]
    simp
  have hleg :
      ∏ b ∈ Finset.range M, legFactor b =
        ∑ B ∈ (Finset.range M).powerset,
          frobMonom (-(B.card : ℤ))
            (-(∑ b ∈ B, if Odd b then (1 : ℤ) else 0))
            (-(∑ b ∈ B, frobeniusEta (-(b : ℤ) - 1)))
            (∑ b ∈ B, b) := by
    have h1 : (fun b : ℕ ↦ legFactor b) =
        fun b : ℕ ↦
          1 + frobMonom (-1) (if Odd b then -1 else 0) (-frobeniusEta (-(b : ℤ) - 1)) b := by
      funext b; rfl
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [prod_frobMonom]
    have hcard : ∑ _b ∈ B, (-1 : ℤ) = -(B.card : ℤ) := by simp
    have hodd :
        ∑ b ∈ B, (if Odd b then (-1 : ℤ) else 0) = -(∑ b ∈ B, if Odd b then (1 : ℤ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
    have heta :
        ∑ b ∈ B, -frobeniusEta (-(b : ℤ) - 1) = -(∑ b ∈ B, frobeniusEta (-(b : ℤ) - 1)) :=
      Finset.sum_neg_distrib _
    rw [hcard, hodd, heta]
  rw [frobeniusProdTrunc_def, harm, hleg, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [frobMonom_mul]
  simp only [sizeOfSets, bgOfSets, etaOfSets, sub_eq_add_neg]

private lemma coeff_frobeniusProdTrunc (M N : ℕ) :
    (frobeniusProdTrunc M).coeff N =
      ∑ p ∈ ((Finset.range M).powerset ×ˢ (Finset.range M).powerset).filter
          (fun p ↦ sizeOfSets p.1 p.2 = N),
        LaurentPolynomial.T ((p.1.card : ℤ) - (p.2.card : ℤ)) *
          LaurentPolynomial.C
            (LaurentPolynomial.T (bgOfSets p.1 p.2) *
              LaurentPolynomial.C (LaurentPolynomial.T (etaOfSets p.1 p.2))) := by
  rw [frobeniusProdTrunc_eq_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [frobMonom, PowerSeries.coeff_C_mul_X_pow]
  by_cases h : sizeOfSets p.1 p.2 = N
  · simp [h]
  · have h' : N ≠ sizeOfSets p.1 p.2 := fun heq ↦ h heq.symm
    simp [h, h']

private lemma coeff_coeff_frobeniusProdTrunc_zero (M N : ℕ) :
    ((frobeniusProdTrunc M).coeff N).coeff 0 =
      ∑ p ∈ ((Finset.range M).powerset ×ˢ (Finset.range M).powerset).filter
          (fun p ↦ sizeOfSets p.1 p.2 = N ∧ p.1.card = p.2.card),
        LaurentPolynomial.T (bgOfSets p.1 p.2) *
          LaurentPolynomial.C (LaurentPolynomial.T (etaOfSets p.1 p.2)) := by
  rw [coeff_frobeniusProdTrunc, laurent_coeff_sum_eq]
  have hflt :
      (((Finset.range M).powerset ×ˢ (Finset.range M).powerset).filter
          (fun p ↦ sizeOfSets p.1 p.2 = N)).filter (fun p ↦ p.1.card = p.2.card) =
        ((Finset.range M).powerset ×ˢ (Finset.range M).powerset).filter
          (fun p ↦ sizeOfSets p.1 p.2 = N ∧ p.1.card = p.2.card) := by
    ext p; simp [and_assoc]
  conv_rhs => rw [← hflt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [LaurentPolynomial.coeff_T_mul, LaurentPolynomial.C_apply]
  by_cases h : p.1.card = p.2.card
  · simp [h]
  · have hne : (p.2.card : ℤ) - (p.1.card : ℤ) ≠ 0 := by omega
    simp [h, hne]

/-- Degree-$N$ stabilization of the full product in $\mathbb{Z}[v^{\pm 1}, u^{\pm 1}, z^{\pm 1}]$:
for all $M \ge N + 1$, the $t^N$-coefficient of `frobeniusProd` agrees with
`frobeniusProdTrunc M`. -/
lemma coeff_frobeniusProd_eq_trunc {N M : ℕ} (hM : N + 1 ≤ M) :
    frobeniusProd.coeff N = (frobeniusProdTrunc M).coeff N := by
  rw [frobeniusProd_def, PowerSeries.coeff_mk, coeff_frobeniusProdTrunc, coeff_frobeniusProdTrunc]
  congr 1
  ext ⟨A, B⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.subset_iff,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨hA, hB⟩, hsize⟩
    exact ⟨⟨fun a ha ↦ lt_of_lt_of_le (hA ha) hM, fun b hb ↦ lt_of_lt_of_le (hB hb) hM⟩, hsize⟩
  · rintro ⟨⟨_, _⟩, hsize⟩
    refine ⟨⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, hsize⟩
    · have hle : a + 1 ≤ ∑ x ∈ A, (x + 1) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha
      have htot : ∑ x ∈ A, (x + 1) ≤ N := by rw [← hsize]; exact Nat.le_add_right _ _
      omega
    · have hle : b ≤ ∑ y ∈ B, y :=
        Finset.single_le_sum (f := fun y ↦ y) (fun _ _ ↦ Nat.zero_le _) hb
      have htot : ∑ y ∈ B, y ≤ N := by rw [← hsize]; exact Nat.le_add_left _ _
      omega

private lemma coeff_mul_prod_of_gt {N : ℕ} (t : Finset ℕ) (g : ℕ → FrobSeries)
    (hg : ∀ k ∈ t, ∀ F : FrobSeries, (F * g k).coeff N = F.coeff N) (F : FrobSeries) :
    (F * ∏ k ∈ t, g k).coeff N = F.coeff N := by
  classical
  induction t using Finset.induction_on generalizing F with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc, ih (fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)),
      hg a (Finset.mem_insert_self a s)]

private lemma coeff_mul_one_add_C_mul_X_pow_of_lt {N d : ℕ} (hd : N < d)
    (c : FrobCoeff) (F : FrobSeries) :
    (F * (1 + PowerSeries.C c * PowerSeries.X ^ d)).coeff N = F.coeff N := by
  rw [mul_add, mul_one, map_add, show F * (PowerSeries.C c * PowerSeries.X ^ d) =
      (F * PowerSeries.C c) * PowerSeries.X ^ d by ring, PowerSeries.coeff_mul_X_pow']
  have hnot : ¬ d ≤ N := by omega
  simp [hnot]

private lemma coeff_prod_armFactor_eq_range {N : ℕ} {s : Finset ℕ}
    (hs : Finset.range N ⊆ s) :
    (∏ a ∈ s, armFactor a).coeff N = (∏ a ∈ Finset.range N, armFactor a).coeff N := by
  have hsplit : s = Finset.range N ∪ (s \ Finset.range N) :=
    (Finset.union_sdiff_of_subset hs).symm
  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  refine coeff_mul_prod_of_gt (s \ Finset.range N) armFactor (fun a ha F ↦ ?_) _
  have hnot : ¬ a < N := by simpa [Finset.mem_range] using (Finset.mem_sdiff.mp ha).2
  rw [armFactor_def]
  exact coeff_mul_one_add_C_mul_X_pow_of_lt (by omega) _ F

private lemma coeff_prod_legFactor_eq_range {N : ℕ} {s : Finset ℕ}
    (hs : Finset.range (N + 1) ⊆ s) :
    (∏ b ∈ s, legFactor b).coeff N = (∏ b ∈ Finset.range (N + 1), legFactor b).coeff N := by
  have hsplit : s = Finset.range (N + 1) ∪ (s \ Finset.range (N + 1)) :=
    (Finset.union_sdiff_of_subset hs).symm
  rw [hsplit, Finset.prod_union Finset.disjoint_sdiff]
  refine coeff_mul_prod_of_gt (s \ Finset.range (N + 1)) legFactor (fun b hb F ↦ ?_) _
  have hnot : ¬ b < N + 1 := by simpa [Finset.mem_range] using (Finset.mem_sdiff.mp hb).2
  rw [legFactor_def]
  exact coeff_mul_one_add_C_mul_X_pow_of_lt (by omega) _ F

/-- Topological infinite product convergence of `frobeniusProd` in `PowerSeries.WithPiTopology`
with the discrete topology on `FrobCoeff`. -/
theorem frobeniusProd_eq_tprod :
    let _ : TopologicalSpace FrobCoeff := ⊥
    let _ := PowerSeries.WithPiTopology.instTopologicalSpace (R := FrobCoeff)
    frobeniusProd = (∏' a : ℕ, armFactor a) * (∏' b : ℕ, legFactor b) := by
  let _ : TopologicalSpace FrobCoeff := ⊥
  have _ : DiscreteTopology FrobCoeff := ⟨rfl⟩
  open PowerSeries.WithPiTopology in
  let A : FrobSeries := PowerSeries.mk fun N ↦ (∏ a ∈ Finset.range N, armFactor a).coeff N
  open PowerSeries.WithPiTopology in
  let B : FrobSeries := PowerSeries.mk fun N ↦ (∏ b ∈ Finset.range (N + 1), legFactor b).coeff N
  open PowerSeries.WithPiTopology in
  have hA : HasProd armFactor A := by
    rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro N
    refine tendsto_atTop_of_eventually_const (i₀ := Finset.range N) fun s hs ↦ ?_
    rw [PowerSeries.coeff_mk]
    exact coeff_prod_armFactor_eq_range hs
  open PowerSeries.WithPiTopology in
  have hB : HasProd legFactor B := by
    rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro N
    refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (N + 1)) fun s hs ↦ ?_
    rw [PowerSeries.coeff_mk]
    exact coeff_prod_legFactor_eq_range hs
  open PowerSeries.WithPiTopology in
  have hAB : (∏' a : ℕ, armFactor a) * (∏' b : ℕ, legFactor b) = A * B := by
    rw [hA.tprod_eq, hB.tprod_eq]
  change frobeniusProd =
    let _ := PowerSeries.WithPiTopology.instTopologicalSpace (R := FrobCoeff)
    (∏' a : ℕ, armFactor a) * (∏' b : ℕ, legFactor b)
  rw [hAB]
  refine PowerSeries.ext fun N ↦ ?_
  rw [frobeniusProd_def, PowerSeries.coeff_mk, frobeniusProdTrunc_def, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hsum : x.1 + x.2 = N := Finset.mem_antidiagonal.mp hx
  have h1 : (∏ a ∈ Finset.range (N + 1), armFactor a).coeff x.1 = A.coeff x.1 := by
    rw [PowerSeries.coeff_mk]
    exact coeff_prod_armFactor_eq_range (Finset.range_mono (by omega))
  have h2 : (∏ b ∈ Finset.range (N + 1), legFactor b).coeff x.2 = B.coeff x.2 := by
    rw [PowerSeries.coeff_mk]
    exact coeff_prod_legFactor_eq_range (Finset.range_mono (by omega))
  rw [h1, h2]

/-! #### Main identity `eq:frobenius-product` and degree-$N$ truncation -/

/-- **Degree-$N$ truncation remark** (Appendix B): for every $M \ge N$ (in particular, for every
$N \ge 1$ and $M \ge N$, retaining only arm and leg indices $0 \le a, b \le M - 1$), the finite
truncation computes the exact $t^N$-coefficient of the joint partition generating series. -/
theorem frobenius_truncation_eq {N M : ℕ} (hM : N ≤ M) :
    allPartitionsSeries.coeff N =
      (liftLaurentZToUZQ (LaurentPolynomial.T 1) * coeffV0 (frobeniusProdTrunc M)).coeff N := by
  rw [coeff_allPartitionsSeries, liftLaurentZToUZQ_def, RingHom.comp_apply,
    PowerSeries.coeff_C_mul, coeff_coeffV0, coeff_coeff_frobeniusProdTrunc_zero, Finset.mul_sum]
  refine Finset.sum_bij
    (fun p _ ↦ ((YoungDiagram.ofPartition p).frobeniusTop,
      (YoungDiagram.ofPartition p).frobeniusBot))
    (fun p _ ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ ?_)
    (fun q hq ↦ ?_)
    (fun p _ ↦ ?_)
  · set μ := YoungDiagram.ofPartition p
    have hcard : μ.card = N := YoungDiagram.card_ofPartition p
    have hsize : sizeOfSets μ.frobeniusTop μ.frobeniusBot = N := by
      rw [← hcard]; exact (frobenius_size_sets μ).symm
    have hAB : μ.frobeniusTop.card = μ.frobeniusBot.card := by
      rw [YoungDiagram.card_frobeniusTop, YoungDiagram.card_frobeniusBot]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.subset_iff,
      Finset.mem_range]
    refine ⟨⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, hsize, hAB⟩
    · have hle : a + 1 ≤ ∑ x ∈ μ.frobeniusTop, (x + 1) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha
      have htot : ∑ x ∈ μ.frobeniusTop, (x + 1) ≤ N := by
        rw [← hsize]; exact Nat.le_add_right _ _
      omega
    · have hpos : 0 < μ.frobeniusBot.card := Finset.card_pos.mpr ⟨b, hb⟩
      have hneA : μ.frobeniusTop.Nonempty := Finset.card_pos.mp (hAB.symm ▸ hpos)
      obtain ⟨a, ha⟩ := hneA
      have hleA : 1 ≤ ∑ x ∈ μ.frobeniusTop, (x + 1) := by
        have := Finset.single_le_sum (f := fun x ↦ x + 1) (fun _ _ ↦ Nat.zero_le _) ha
        omega
      have hleB : b ≤ ∑ y ∈ μ.frobeniusBot, y :=
        Finset.single_le_sum (f := fun y ↦ y) (fun _ _ ↦ Nat.zero_le _) hb
      have hsum : (∑ x ∈ μ.frobeniusTop, (x + 1)) + ∑ y ∈ μ.frobeniusBot, y = N := hsize
      omega
  · have htop : (YoungDiagram.ofPartition p₁).frobeniusTop =
        (YoungDiagram.ofPartition p₂).frobeniusTop := congrArg Prod.fst h
    have hbot : (YoungDiagram.ofPartition p₁).frobeniusBot =
        (YoungDiagram.ofPartition p₂).frobeniusBot := congrArg Prod.snd h
    exact YoungDiagram.ofPartition_injective
      (YoungDiagram.eq_of_frobeniusTop_eq_and_frobeniusBot_eq htop hbot)
  · rcases q with ⟨A, B⟩
    simp only [Finset.mem_filter] at hq
    obtain ⟨_, hsize, hAB⟩ := hq
    set μ := YoungDiagram.ofFrobeniusSets A B hAB
    have htop : μ.frobeniusTop = A := YoungDiagram.frobeniusTop_ofFrobeniusSets A B hAB
    have hbot : μ.frobeniusBot = B := YoungDiagram.frobeniusBot_ofFrobeniusSets A B hAB
    have hcard : μ.card = N := by
      rw [frobenius_size_sets μ, htop, hbot]
      exact hsize
    refine ⟨μ.toPartition hcard, Finset.mem_univ _, ?_⟩
    rw [YoungDiagram.ofPartition_toPartition, htop, hbot]
  · set μ := YoungDiagram.ofPartition p
    have hbg : partBgRank p = bgOfSets μ.frobeniusTop μ.frobeniusBot := by
      rw [partBgRank_def, frobenius_bg_sets μ]; rfl
    have hcrank : partFiveCoreCrank p = 1 + etaOfSets μ.frobeniusTop μ.frobeniusBot := by
      rw [partFiveCoreCrank_def, frobenius_crank_sets μ, etaOfSets]; ring
    rw [hbg, hcrank]
    let u := bgOfSets μ.frobeniusTop μ.frobeniusBot
    let e := etaOfSets μ.frobeniusTop μ.frobeniusBot
    change LaurentPolynomial.T u * LaurentPolynomial.C (LaurentPolynomial.T (1 + e)) =
      LaurentPolynomial.C (LaurentPolynomial.T 1) *
        (LaurentPolynomial.T u * LaurentPolynomial.C (LaurentPolynomial.T e))
    calc LaurentPolynomial.T u * LaurentPolynomial.C (LaurentPolynomial.T (1 + e))
        = LaurentPolynomial.T u *
            (LaurentPolynomial.C (LaurentPolynomial.T 1) *
              LaurentPolynomial.C (LaurentPolynomial.T e)) := by
            rw [← map_mul, ← LaurentPolynomial.T_add]
      _ = LaurentPolynomial.C (LaurentPolynomial.T 1) *
            (LaurentPolynomial.T u * LaurentPolynomial.C (LaurentPolynomial.T e)) := by ring

/-- **Equation `eq:frobenius-product`** (Appendix B):
$\sum_\lambda t^{|\lambda|} u^{\mathrm{BG}(\lambda)} z^{\mathrm{cc}(\lambda)} =
z [v^0] \left\{ \prod_{a \ge 0} (1 + v u^{\mathbf{1}_{a\text{ even}}} z^{\eta_a} t^{a+1})
\prod_{b \ge 0} (1 + v^{-1} u^{-\mathbf{1}_{b\text{ odd}}} z^{-\eta_{-b-1}} t^b) \right\}$. -/
theorem frobenius_product_identity :
    allPartitionsSeries = liftLaurentZToUZQ (LaurentPolynomial.T 1) * coeffV0 frobeniusProd := by
  ext N
  rw [frobenius_truncation_eq (Nat.le_succ N), liftLaurentZToUZQ_def, RingHom.comp_apply,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_coeffV0, coeff_coeffV0,
    coeff_frobeniusProd_eq_trunc le_rfl]

/-- Constant term check (Appendix B): $[t^0] \sum_\lambda t^{|\lambda|} u^{\mathrm{BG}(\lambda)}
z^{\mathrm{cc}(\lambda)} = z$, corresponding to the empty partition $\varnothing$. -/
lemma coeff_zero_allPartitionsSeries :
    allPartitionsSeries.coeff 0 = LaurentPolynomial.C (LaurentPolynomial.T 1) := by
  rw [frobenius_truncation_eq (le_refl 0), frobeniusProdTrunc_def]
  simp [liftLaurentZToUZQ_def]

/-- **Mod-$5$ extraction to $\Psi$** (Appendix B): for every $n \in \mathbb{N}$, the
$q^{n+1}$-coefficient of `jointSeries` equals the $t^{5n+4}$-coefficient of
`allPartitionsSeries`. -/
theorem jointSeries_coeff_eq_allPartitionsSeries (n : ℕ) :
    jointSeries.coeff (n + 1) = allPartitionsSeries.coeff (5 * n + 4) := by
  rw [jointSeries_def, PowerSeries.coeff_mk, coeff_allPartitionsSeries]
  refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

end Papers.arxiv_2610_28186
