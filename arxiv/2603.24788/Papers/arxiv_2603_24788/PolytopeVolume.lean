module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Itzhak Tamo, "Algebraic
   Expander Codes", arXiv:2603.24788 (v1), https://arxiv.org/abs/2603.24788. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Order.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Polytope Volumes and Riemann-Box Lattice Point Lower Bounds

Formalization of the continuous polytope volume formulas (Lemmas 4.5 and 5.6) and
multidimensional Riemann-box lattice-point lower bounds for *Algebraic Expander Codes*
(`arXiv:2603.24788v1`): standard half-open simplex volume `simplexSet`,
first and second instantiation polytopes (`firstPolytope`, `secondPolytope`), and finite-`p` /
`liminf` hypercube packing bounds (`gridBox`, `gridCorner`).

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_24788

open scoped BigOperators ENNReal
open MeasureTheory Set Filter

/-! ### 1. Standard Half-Open Simplex Volume -/

/-- The `k`-dimensional half-open simplex `{x : Fin k → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i < t}`
of side parameter `t`. -/
def simplexSet (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i < t}

/-- Membership characterization for `simplexSet`. -/
@[simp]
theorem mem_simplexSet_iff {k : ℕ} {t : ℝ} {x : Fin k → ℝ} :
    x ∈ simplexSet k t ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i < t := Iff.rfl

/-- Definitional unfolding lemma for `simplexSet`. -/
theorem simplexSet_def (k : ℕ) (t : ℝ) :
    simplexSet k t = {x : Fin k → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i < t} := by
  ext x; exact mem_simplexSet_iff

private theorem measurableSet_pi_nonneg (d : ℕ) :
    MeasurableSet {x : Fin d → ℝ | ∀ i, 0 ≤ x i} := by
  rw [show {x : Fin d → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i} by ext; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)

/-- `simplexSet k t` is Lebesgue measurable. -/
theorem measurableSet_simplexSet (k : ℕ) (t : ℝ) : MeasurableSet (simplexSet k t) := by
  rw [simplexSet_def]
  exact (measurableSet_pi_nonneg k).inter
    (measurableSet_lt (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
      measurable_const)

private theorem setLIntegral_ofReal_sub_pow_div_factorial (k : ℕ) {a t : ℝ} (ha : 0 ≤ a)
    (hat : a ≤ t) :
    (∫⁻ u in Ico 0 a, ENNReal.ofReal ((t - u) ^ k / (k.factorial : ℝ))) =
      ENNReal.ofReal ((t ^ (k + 1) - (t - a) ^ (k + 1)) / ((k + 1).factorial : ℝ)) := by
  have hCont : Continuous (fun u : ℝ ↦ (t - u) ^ k / (k.factorial : ℝ)) :=
    ((continuous_const.sub continuous_id).pow k).div_const _
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (hCont.intervalIntegrable 0 a).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
        div_nonneg (pow_nonneg (by linarith [hu.2]) _) (Nat.cast_nonneg _)),
    ← intervalIntegral.integral_of_le ha]
  congr 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ k)]
  simp only [sub_zero, integral_pow]
  rw [div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

private theorem volume_preimage_prod_slice {α : Type*} [MeasureSpace α]
    {d : ℕ} (e : α ≃ᵐ ℝ × (Fin d → ℝ))
    (hmp : MeasurePreserving e volume volume) {S : Set α} (hS : MeasurableSet S)
    {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c)
    (hSlice : ∀ (u : ℝ) (w : Fin d → ℝ),
      (u, w) ∈ e.symm ⁻¹' S ↔ u ∈ Ico 0 b ∧ w ∈ simplexSet d (c - u))
    (hVolSimplex : ∀ {s : ℝ}, 0 < s →
      volume (simplexSet d s) = ENNReal.ofReal (s ^ d / (d.factorial : ℝ))) :
    volume S = ENNReal.ofReal ((c ^ (d + 1) - (c - b) ^ (d + 1)) / ((d + 1).factorial : ℝ)) := by
  rw [← hmp.symm.measure_preimage_emb e.symm.measurableEmbedding S]
  have hMeasPre : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
  rw [← lintegral_indicator_one hMeasPre, Measure.volume_eq_prod]
  change ∫⁻ p, (e.symm ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂volume.prod volume = _
  rw [lintegral_prod _ (measurable_const.indicator hMeasPre).aemeasurable]
  simp_rw [fun u : ℝ ↦ show (∫⁻ w : Fin d → ℝ,
      (e.symm ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, w) ∂volume) =
      (Ico 0 b).indicator (fun u ↦ ENNReal.ofReal ((c - u) ^ d / (d.factorial : ℝ))) u by
    by_cases hu : u ∈ Ico 0 b
    · rw [indicator_of_mem hu,
        show (fun w : Fin d → ℝ ↦ (e.symm ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, w)) =
          (simplexSet d (c - u)).indicator 1 by
          ext w; by_cases hw : w ∈ simplexSet d (c - u) <;> simp [hw, hSlice u w, hu],
        lintegral_indicator_one (measurableSet_simplexSet d (c - u)),
        hVolSimplex (sub_pos.mpr (lt_of_lt_of_le hu.2 hbc))]
    · rw [indicator_of_notMem hu,
        show (fun w : Fin d → ℝ ↦ (e.symm ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, w)) =
          fun _ ↦ 0 by ext w; exact indicator_of_notMem (fun h ↦ hu ((hSlice u w).mp h).1) _,
        lintegral_zero]]
  rw [lintegral_indicator measurableSet_Ico, setLIntegral_ofReal_sub_pow_div_factorial d hb hbc]

/-- The Lebesgue measure of `simplexSet k t` for `t > 0` is `ENNReal.ofReal (t ^ k / k!)`. -/
theorem volume_simplexSet (k : ℕ) {t : ℝ} (ht : 0 < t) :
    volume (simplexSet k t) = ENNReal.ofReal (t ^ k / (k.factorial : ℝ)) := by
  induction k generalizing t with
  | zero =>
    rw [show simplexSet 0 t = univ by ext x; simp [ht], volume_pi, Measure.pi_of_empty]; simp
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hSlice : ∀ (u : ℝ) (y : Fin k → ℝ),
        (u, y) ∈ e.symm ⁻¹' simplexSet (k + 1) t ↔
          u ∈ Ico 0 t ∧ y ∈ simplexSet k (t - u) := fun u y ↦ by
      change e.symm (u, y) ∈ simplexSet (k + 1) t ↔ _
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons u y, mem_simplexSet_iff,
        Fin.forall_fin_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mem_Ico, mem_simplexSet_iff]
      constructor
      · rintro ⟨⟨hu0, hy0⟩, hsum⟩
        have hySum : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ ↦ hy0 i
        exact ⟨⟨hu0, by linarith⟩, hy0, by linarith⟩
      · rintro ⟨⟨hu0, _⟩, hy0, hsum⟩; exact ⟨⟨hu0, hy0⟩, by linarith⟩
    rw [volume_preimage_prod_slice e (volume_preserving_piFinSuccAbove _ 0)
      (measurableSet_simplexSet (k + 1) t) ht.le le_rfl hSlice (fun hs ↦ ih hs)]
    simp

/-- Real-valued Lebesgue volume of `simplexSet k t` for `t > 0`. -/
theorem volume_simplexSet_toReal (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (volume (simplexSet k t)).toReal = t ^ k / (k.factorial : ℝ) := by
  rw [volume_simplexSet k ht, ENNReal.toReal_ofReal]
  exact div_nonneg (pow_nonneg ht.le _) (Nat.cast_nonneg _)

/-! ### 2. Coordinate-Splitting Equivalences and First Instantiation Polytope -/

private def snocProdEquiv (k : ℕ) : (Fin (k + 1) → ℝ) ≃ᵐ (Fin k → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).trans
    MeasurableEquiv.prodComm

private theorem measurePreserving_snocProdEquiv (k : ℕ) :
    MeasurePreserving (snocProdEquiv k) volume volume := by
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).trans ?_
  rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap

private theorem snocProdEquiv_fst (k : ℕ) (x : Fin (k + 1) → ℝ) (j : Fin k) :
    (snocProdEquiv k x).1 j = x j.castSucc := by
  simp [snocProdEquiv, MeasurableEquiv.piFinSuccAbove_apply]; rfl

private theorem snocProdEquiv_snd (k : ℕ) (x : Fin (k + 1) → ℝ) :
    (snocProdEquiv k x).2 = x (Fin.last k) := rfl

/-- The polytope of Lemma 4.5 in `(Fin C → ℝ) × ℝ`:
`x i ≥ 0`, `z ≥ 0`, `(∑ i, x i) + z < r`, and `x ⟨C - 1, _⟩ < ρ` (for `1 ≤ C`). -/
def firstPolytope (C : ℕ) (r ρ : ℝ) : Set ((Fin C → ℝ) × ℝ) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2 ∧ (∑ i, p.1 i) + p.2 < r ∧
    ∀ (hC : 1 ≤ C), p.1 ⟨C - 1, Nat.sub_lt hC zero_lt_one⟩ < ρ}

/-- Membership characterization for `firstPolytope`. -/
@[simp]
theorem mem_firstPolytope_iff {C : ℕ} {r ρ : ℝ} {p : (Fin C → ℝ) × ℝ} :
    p ∈ firstPolytope C r ρ ↔
      (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2 ∧ (∑ i, p.1 i) + p.2 < r ∧
        ∀ (hC : 1 ≤ C), p.1 ⟨C - 1, Nat.sub_lt hC zero_lt_one⟩ < ρ := Iff.rfl

/-- Definitional unfolding lemma for `firstPolytope`. -/
theorem firstPolytope_def (C : ℕ) (r ρ : ℝ) :
    firstPolytope C r ρ =
      {p : (Fin C → ℝ) × ℝ | (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2 ∧ (∑ i, p.1 i) + p.2 < r ∧
        ∀ (hC : 1 ≤ C), p.1 ⟨C - 1, Nat.sub_lt hC zero_lt_one⟩ < ρ} := by
  ext p; exact mem_firstPolytope_iff

/-- `firstPolytope C r ρ` is Lebesgue measurable. -/
theorem measurableSet_firstPolytope (C : ℕ) (r ρ : ℝ) :
    MeasurableSet (firstPolytope C r ρ) := by
  rw [firstPolytope_def]
  have h1 : MeasurableSet {p : (Fin C → ℝ) × ℝ | ∀ i, 0 ≤ p.1 i} :=
    measurable_fst (measurableSet_pi_nonneg C)
  have h3 : MeasurableSet {p : (Fin C → ℝ) × ℝ | (∑ i, p.1 i) + p.2 < r} :=
    measurableSet_lt
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).comp measurable_fst).add measurable_snd) measurable_const
  have h4 : MeasurableSet
      {p : (Fin C → ℝ) × ℝ | ∀ (hC : 1 ≤ C), p.1 ⟨C - 1, Nat.sub_lt hC zero_lt_one⟩ < ρ} := by
    by_cases hC : 1 ≤ C
    · let lastIdx : Fin C := ⟨C - 1, Nat.sub_lt hC zero_lt_one⟩
      rw [show {p : (Fin C → ℝ) × ℝ |
          ∀ (h : 1 ≤ C), p.1 ⟨C - 1, Nat.sub_lt h zero_lt_one⟩ < ρ} =
          {p : (Fin C → ℝ) × ℝ | p.1 lastIdx < ρ} by ext p; exact ⟨fun h ↦ h hC, fun h _ ↦ h⟩]
      exact measurableSet_lt ((measurable_pi_apply lastIdx).comp measurable_fst) measurable_const
    · rw [show {p : (Fin C → ℝ) × ℝ |
          ∀ (h : 1 ≤ C), p.1 ⟨C - 1, Nat.sub_lt h zero_lt_one⟩ < ρ} = univ by ext p; simp [hC]]
      exact MeasurableSet.univ
  exact h1.inter ((measurableSet_le measurable_const measurable_snd).inter (h3.inter h4))

private def splitLastTailEquiv (C' : ℕ) :
    ((Fin (C' + 1) → ℝ) × ℝ) ≃ᵐ ℝ × (Fin (C' + 1) → ℝ) :=
  (snocProdEquiv (C' + 1)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (C' + 1 + 1) ↦ ℝ) (Fin.last C').castSucc)

private theorem measurePreserving_splitLastTailEquiv (C' : ℕ) :
    MeasurePreserving (splitLastTailEquiv C') volume volume :=
  (measurePreserving_snocProdEquiv (C' + 1)).symm.trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin (C' + 1 + 1) ↦ ℝ) (Fin.last C').castSucc)

private theorem splitLastTailEquiv_symm_mem_firstPolytope {C' : ℕ} {r ρ y : ℝ}
    {w : Fin (C' + 1) → ℝ} :
    (splitLastTailEquiv C').symm (y, w) ∈ firstPolytope (C' + 1) r ρ ↔
      y ∈ Ico 0 (min r ρ) ∧ w ∈ simplexSet (C' + 1) (r - y) := by
  let idxC : Fin (C' + 1 + 1) := (Fin.last C').castSucc
  let eC := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (C' + 1 + 1) ↦ ℝ) idxC
  have hAtIdxC : eC.symm (y, w) idxC = y := by
    simp [eC, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hAtSucc : ∀ i : Fin (C' + 1), eC.symm (y, w) (idxC.succAbove i) = w i := fun i ↦ by
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (C' + 1 + 1) ↦ ℝ) idxC y w i
  have hAtLast : eC.symm (y, w) (Fin.last (C' + 1)) = w (Fin.last C') := by
    rw [show Fin.last (C' + 1) = idxC.succAbove (Fin.last C') by ext; simp [idxC, Fin.succAbove]]
    exact hAtSucc (Fin.last C')
  have hAtCast : ∀ j : Fin C', eC.symm (y, w) j.castSucc.castSucc = w j.castSucc := fun j ↦ by
    rw [show j.castSucc.castSucc = idxC.succAbove j.castSucc by
      ext; simp [idxC, Fin.succAbove, Fin.lt_def, j.2]]
    exact hAtSucc j.castSucc
  have hIdx : ∀ hC : 1 ≤ C' + 1,
      (⟨C' + 1 - 1, Nat.sub_lt hC zero_lt_one⟩ : Fin (C' + 1)).castSucc = idxC :=
    fun _ ↦ by ext; simp [idxC]
  rw [show (splitLastTailEquiv C').symm (y, w) =
      (fun j : Fin (C' + 1) ↦ eC.symm (y, w) j.castSucc, eC.symm (y, w) (Fin.last (C' + 1))) by
      ext i <;> simp [splitLastTailEquiv, snocProdEquiv_fst, snocProdEquiv_snd, eC, idxC],
    mem_firstPolytope_iff]
  dsimp only; rw [Fin.forall_fin_succ', Fin.sum_univ_castSucc, hAtIdxC, hAtLast]
  simp only [hAtCast, mem_Ico, lt_min_iff, mem_simplexSet_iff]
  constructor
  · rintro ⟨⟨hwCast, hy0⟩, hwLast, hsum, hρ'⟩
    have hwAll : ∀ i : Fin (C' + 1), 0 ≤ w i := Fin.forall_fin_succ'.mpr ⟨hwCast, hwLast⟩
    have hwSum' := Fin.sum_univ_castSucc (f := w)
    have hwSum : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ ↦ hwAll i
    have hρ'' := hρ' (Nat.succ_pos C'); rw [hIdx (Nat.succ_pos C'), hAtIdxC] at hρ''
    exact ⟨⟨hy0, by linarith, hρ''⟩, hwAll, by linarith⟩
  · rintro ⟨⟨hy0, _, hρ''⟩, hwAll, hsum⟩
    have hwSplit := Fin.forall_fin_succ'.mp hwAll
    refine ⟨⟨hwSplit.1, hy0⟩, hwSplit.2, by linarith [Fin.sum_univ_castSucc (f := w)], fun hC ↦ ?_⟩
    rw [hIdx hC, hAtIdxC]; exact hρ''

private theorem sub_max_pow_div_factorial_nonneg (k : ℕ) {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    0 ≤ (r ^ k - (max 0 (r - ρ)) ^ k) / (k.factorial : ℝ) :=
  div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left 0 _) (max_le hr (by linarith)) _))
    (Nat.cast_nonneg _)

/-- Lemma 4.5 (volume in `ℝ≥0∞`): for `1 ≤ C`, `0 < r`, and `0 < ρ`,
`volume (firstPolytope C r ρ)` equals
`ENNReal.ofReal ((r ^ (C + 1) - (max 0 (r - ρ)) ^ (C + 1)) / (C + 1)!)`. -/
theorem volume_firstPolytope {C : ℕ} (hC : 1 ≤ C) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    volume (firstPolytope C r ρ) =
      ENNReal.ofReal ((r ^ (C + 1) - (max 0 (r - ρ)) ^ (C + 1)) / ((C + 1).factorial : ℝ)) := by
  obtain ⟨C', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hC)
  rw [volume_preimage_prod_slice (splitLastTailEquiv C') (measurePreserving_splitLastTailEquiv C')
    (measurableSet_firstPolytope (C' + 1) r ρ) (le_min hr.le hρ.le) (min_le_left r ρ)
    (fun _ _ ↦ splitLastTailEquiv_symm_mem_firstPolytope)
    (fun hs ↦ volume_simplexSet (C' + 1) hs)]
  congr 2; rcases le_total r ρ with h | h <;> simp [h]

/-- Lemma 4.5 (real-valued volume): for `1 ≤ C`, `0 < r`, and `0 < ρ`,
`(volume (firstPolytope C r ρ)).toReal = (r ^ (C + 1) - (max 0 (r - ρ)) ^ (C + 1)) / (C + 1)!`. -/
theorem volume_firstPolytope_toReal {C : ℕ} (hC : 1 ≤ C) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    (volume (firstPolytope C r ρ)).toReal =
      (r ^ (C + 1) - (max 0 (r - ρ)) ^ (C + 1)) / ((C + 1).factorial : ℝ) := by
  rw [volume_firstPolytope hC hr hρ, ENNReal.toReal_ofReal]
  exact sub_max_pow_div_factorial_nonneg (C + 1) hr.le hρ.le

/-! ### 3. Second Instantiation Polytope (Lemma 5.6) -/

/-- The polytope of Lemma 5.6 in `(Fin (2 * m + 1) → ℝ) × ℝ`:
`x i ≥ 0`, `0 ≤ z < r`, `∑ i, x i < r * γ`, and `x ⟨2 * m, _⟩ < ρ * γ`. -/
def secondPolytope (m : ℕ) (r ρ γ : ℝ) : Set ((Fin (2 * m + 1) → ℝ) × ℝ) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2 ∧ p.2 < r ∧ ∑ i, p.1 i < r * γ ∧
    p.1 ⟨2 * m, Nat.lt_succ_self (2 * m)⟩ < ρ * γ}

/-- Membership characterization for `secondPolytope`. -/
@[simp]
theorem mem_secondPolytope_iff {m : ℕ} {r ρ γ : ℝ} {p : (Fin (2 * m + 1) → ℝ) × ℝ} :
    p ∈ secondPolytope m r ρ γ ↔
      (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2 ∧ p.2 < r ∧ ∑ i, p.1 i < r * γ ∧
        p.1 ⟨2 * m, Nat.lt_succ_self (2 * m)⟩ < ρ * γ := Iff.rfl

/-- Definitional unfolding lemma for `secondPolytope`. -/
theorem secondPolytope_def (m : ℕ) (r ρ γ : ℝ) :
    secondPolytope m r ρ γ =
      {p : (Fin (2 * m + 1) → ℝ) × ℝ | (∀ i, 0 ≤ p.1 i) ∧ 0 ≤ p.2 ∧ p.2 < r ∧
        ∑ i, p.1 i < r * γ ∧ p.1 ⟨2 * m, Nat.lt_succ_self (2 * m)⟩ < ρ * γ} := by
  ext p; exact mem_secondPolytope_iff

private def secondPolytopeBase (m : ℕ) (r ρ γ : ℝ) : Set (Fin (2 * m + 1) → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i < r * γ ∧ x ⟨2 * m, Nat.lt_succ_self (2 * m)⟩ < ρ * γ}

private theorem measurableSet_secondPolytopeBase (m : ℕ) (r ρ γ : ℝ) :
    MeasurableSet (secondPolytopeBase m r ρ γ) := by
  let lastIdx : Fin (2 * m + 1) := ⟨2 * m, Nat.lt_succ_self (2 * m)⟩
  exact (measurableSet_pi_nonneg (2 * m + 1)).inter
    ((measurableSet_lt (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
      measurable_const).inter
      (measurableSet_lt (measurable_pi_apply lastIdx) measurable_const))

private theorem secondPolytope_eq_prod (m : ℕ) (r ρ γ : ℝ) :
    secondPolytope m r ρ γ = secondPolytopeBase m r ρ γ ×ˢ Ico 0 r := by
  ext ⟨x, z⟩; simp only [mem_secondPolytope_iff, secondPolytopeBase, mem_prod, mem_ofPred_eq,
    mem_Ico]; tauto

/-- `secondPolytope m r ρ γ` is Lebesgue measurable. -/
theorem measurableSet_secondPolytope (m : ℕ) (r ρ γ : ℝ) :
    MeasurableSet (secondPolytope m r ρ γ) := by
  rw [secondPolytope_eq_prod]
  exact (measurableSet_secondPolytopeBase m r ρ γ).prod measurableSet_Ico

private theorem volume_secondPolytopeBase (m : ℕ) {r ρ γ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hγ : 0 < γ) :
    volume (secondPolytopeBase m r ρ γ) =
      ENNReal.ofReal
        (((r * γ) ^ (2 * m + 1) - (max 0 (r * γ - ρ * γ)) ^ (2 * m + 1)) /
          ((2 * m + 1).factorial : ℝ)) := by
  let eLast := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 * m + 1) ↦ ℝ) (Fin.last (2 * m))
  have hPre : ∀ y : ℝ, ∀ w : Fin (2 * m) → ℝ,
      (y, w) ∈ eLast.symm ⁻¹' secondPolytopeBase m r ρ γ ↔
        y ∈ Ico 0 (min (r * γ) (ρ * γ)) ∧ w ∈ simplexSet (2 * m) (r * γ - y) := fun y w ↦ by
    change eLast.symm (y, w) ∈ secondPolytopeBase m r ρ γ ↔ _
    simp only [secondPolytopeBase, mem_ofPred_eq, Fin.forall_fin_succ',
      show eLast.symm (y, w) (Fin.last (2 * m)) = y by
        simp [eLast, MeasurableEquiv.piFinSuccAbove_symm_apply],
      show ∀ j : Fin (2 * m), eLast.symm (y, w) j.castSucc = w j from fun j ↦ by
        simp [eLast, MeasurableEquiv.piFinSuccAbove_symm_apply],
      Fin.sum_univ_castSucc,
      show (⟨2 * m, Nat.lt_succ_self (2 * m)⟩ : Fin (2 * m + 1)) = Fin.last (2 * m) by ext; rfl,
      mem_Ico, lt_min_iff, mem_simplexSet_iff]
    constructor
    · rintro ⟨⟨hw0, hy0⟩, hsum, hρ'⟩
      exact ⟨⟨hy0, by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hw0 j], hρ'⟩,
        hw0, by linarith⟩
    · rintro ⟨⟨hy0, _, hρ'⟩, hw0, hsum⟩
      exact ⟨⟨hw0, hy0⟩, by linarith, hρ'⟩
  rw [volume_preimage_prod_slice eLast (volume_preserving_piFinSuccAbove _ _)
    (measurableSet_secondPolytopeBase m r ρ γ) (le_min (mul_pos hr hγ).le (mul_pos hρ hγ).le)
    (min_le_left _ _) hPre (fun hs ↦ volume_simplexSet (2 * m) hs)]
  congr 2; rcases le_total (r * γ) (ρ * γ) with h | h <;> simp [h]

/-- Lemma 5.6 (volume in `ℝ≥0∞`): for `0 < r`, `0 < ρ`, and `0 < γ`,
`volume (secondPolytope m r ρ γ)` equals `ENNReal.ofReal` applied to
`γ ^ (2 * m + 1) * r * (r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) / (2 * m + 1)!`. -/
theorem volume_secondPolytope (m : ℕ) {r ρ γ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hγ : 0 < γ) :
    volume (secondPolytope m r ρ γ) =
      ENNReal.ofReal
        (γ ^ (2 * m + 1) * r * (r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
          ((2 * m + 1).factorial : ℝ)) := by
  rw [secondPolytope_eq_prod, Measure.volume_eq_prod, Measure.prod_prod,
    volume_secondPolytopeBase m hr hρ hγ, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_mul (sub_max_pow_div_factorial_nonneg (2 * m + 1)
      (mul_nonneg hr.le hγ.le) (mul_nonneg hρ.le hγ.le))]
  congr 1
  rw [show max 0 (r * γ - ρ * γ) = max 0 (r - ρ) * γ by
    rw [← sub_mul]; rcases le_total (r - ρ) 0 with h | h
    · simp [h, mul_nonpos_of_nonpos_of_nonneg h hγ.le]
    · simp [h, mul_nonneg h hγ.le], mul_pow, mul_pow]
  ring

/-- Lemma 5.6 (real-valued volume): for `0 < r`, `0 < ρ`, and `0 < γ`,
`(volume (secondPolytope m r ρ γ)).toReal` equals
`γ ^ (2 * m + 1) * r * (r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) / (2 * m + 1)!`. -/
theorem volume_secondPolytope_toReal (m : ℕ) {r ρ γ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hγ : 0 < γ) :
    (volume (secondPolytope m r ρ γ)).toReal =
      γ ^ (2 * m + 1) * r * (r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
        ((2 * m + 1).factorial : ℝ) := by
  rw [volume_secondPolytope m hr hρ hγ, ENNReal.toReal_ofReal]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg hγ.le _) hr.le)
      (sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left 0 _) (max_le hr.le (by linarith)) _)))
    (Nat.cast_nonneg _)

/-! ### 4. Riemann-Box Lattice Point Lower Bounds -/

/-- Half-open grid hypercube `∏ i, [k_i h_i, (k_i + 1) h_i)` in `Fin d → ℝ`. -/
def gridBox {d : ℕ} {N : Fin d → ℕ} (h : Fin d → ℝ) (k : ∀ i, Fin (N i)) :
    Set (Fin d → ℝ) :=
  univ.pi fun i ↦ Ico ((k i : ℝ) * h i) (((k i : ℕ) + 1 : ℝ) * h i)

/-- Lower-left corner `(k_i h_i)_i` of a grid hypercube in `Fin d → ℝ`. -/
@[expose] def gridCorner {d : ℕ} {N : Fin d → ℕ} (h : Fin d → ℝ) (k : ∀ i, Fin (N i)) :
    Fin d → ℝ :=
  fun i ↦ (k i : ℝ) * h i

/-- Membership characterization for `gridBox`. -/
@[simp]
theorem mem_gridBox_iff {d : ℕ} {N : Fin d → ℕ} {h : Fin d → ℝ} {k : ∀ i, Fin (N i)}
    {x : Fin d → ℝ} :
    x ∈ gridBox h k ↔
      ∀ i, (k i : ℝ) * h i ≤ x i ∧ x i < (((k i : ℕ) + 1 : ℝ) * h i) := by
  simp [gridBox]

/-- Evaluation of `gridCorner`. -/
@[simp]
theorem gridCorner_apply {d : ℕ} {N : Fin d → ℕ} (h : Fin d → ℝ) (k : ∀ i, Fin (N i))
    (i : Fin d) :
    gridCorner h k i = (k i : ℝ) * h i := rfl

/-- Definitional unfolding lemma for `gridBox`. -/
theorem gridBox_def {d : ℕ} {N : Fin d → ℕ} (h : Fin d → ℝ) (k : ∀ i, Fin (N i)) :
    gridBox h k = univ.pi fun i ↦ Ico ((k i : ℝ) * h i) (((k i : ℕ) + 1 : ℝ) * h i) := by
  ext x; simp [mem_gridBox_iff]

/-- Definitional unfolding lemma for `gridCorner`. -/
theorem gridCorner_def {d : ℕ} {N : Fin d → ℕ} (h : Fin d → ℝ) (k : ∀ i, Fin (N i)) :
    gridCorner h k = fun i ↦ (k i : ℝ) * h i := rfl

private theorem volume_gridBox {d : ℕ} {N : Fin d → ℕ} {h : Fin d → ℝ}
    (hh : ∀ i, 0 < h i) (k : ∀ i, Fin (N i)) :
    volume (gridBox h k) = ENNReal.ofReal (∏ i, h i) := by
  rw [gridBox_def, Real.volume_pi_Ico]
  simp_rw [show ∀ i : Fin d, (((k i : ℕ) + 1 : ℝ) * h i - (k i : ℝ) * h i) = h i from
    fun _ ↦ by ring]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hh i).le]

private theorem exists_gridBox_of_mem_Ico {d : ℕ} {N : Fin d → ℕ} {h : Fin d → ℝ}
    (hh : ∀ i, 0 < h i) {x : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < (N i : ℝ) * h i) :
    ∃ k : ∀ i, Fin (N i), x ∈ gridBox h k := by
  have hex : ∀ i : Fin d, ∃ a : Fin (N i),
      (a : ℝ) * h i ≤ x i ∧ x i < (((a : ℕ) + 1 : ℝ) * h i) := fun i ↦ by
    let n : ℕ := ⌊x i / h i⌋₊
    have hn_le : (n : ℝ) ≤ x i / h i := Nat.floor_le (div_nonneg (hx i).1 (hh i).le)
    have hn_lt : n < N i := by
      exact_mod_cast lt_of_le_of_lt hn_le ((div_lt_iff₀ (hh i)).mpr (hx i).2)
    exact ⟨⟨n, hn_lt⟩, (le_div_iff₀ (hh i)).mp hn_le,
      (div_lt_iff₀ (hh i)).mp (Nat.lt_floor_add_one (x i / h i))⟩
  choose k hk using hex
  exact ⟨k, mem_gridBox_iff.mpr hk⟩

/-- General Riemann-box lattice point lower bound: if `S_shrunk` is covered by the grid hypercubes
`gridBox h k` (`k : ∀ i, Fin (N i)`) and whenever `y ∈ S_shrunk` lies in `gridBox h k` its
lower-left corner `gridCorner h k` lies in `S`, then `(volume S_shrunk).toReal` is bounded above by
`(∏ i, h i) * #{k | gridCorner h k ∈ S}`. -/
theorem volume_le_card_gridBox {d : ℕ} {N : Fin d → ℕ} {h : Fin d → ℝ}
    (hh : ∀ i, 0 < h i) (S S_shrunk : Set (Fin d → ℝ))
    (hCover : S_shrunk ⊆ ⋃ k : (∀ i, Fin (N i)), gridBox h k)
    (hCorner : ∀ (y : Fin d → ℝ) (k : ∀ i, Fin (N i)),
      y ∈ S_shrunk → y ∈ gridBox h k → gridCorner h k ∈ S) :
    (volume S_shrunk).toReal ≤
      (∏ i, h i) *
        ((@Finset.filter _ (fun k : ∀ i, Fin (N i) ↦ gridCorner h k ∈ S)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) := by
  classical
  let F := @Finset.filter _ (fun k : ∀ i, Fin (N i) ↦ gridCorner h k ∈ S)
    (fun _ ↦ Classical.propDecidable _) Finset.univ
  have hSub : S_shrunk ⊆ ⋃ k ∈ F, gridBox h k := fun y hy ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hCover hy)
    exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hCorner y k hy hk⟩) hk
  have hVolLe : volume S_shrunk ≤ (F.card : ℝ≥0∞) * ENNReal.ofReal (∏ i, h i) := calc
    volume S_shrunk ≤ volume (⋃ k ∈ F, gridBox h k) := measure_mono hSub
    _ ≤ ∑ k ∈ F, volume (gridBox h k) := measure_biUnion_finset_le F _
    _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (∏ i, h i) := by simp [volume_gridBox hh]
  calc
    (volume S_shrunk).toReal ≤ ((F.card : ℝ≥0∞) * ENNReal.ofReal (∏ i, h i)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
        hVolLe
    _ = (∏ i, h i) * (F.card : ℝ) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ (hh i).le), mul_comm]

private theorem volume_preimage_snocProdEquiv_le_gridCard {k m p : ℕ} (hp : 1 ≤ p)
    (P : Set ((Fin k → ℝ) × ℝ))
    (hBound : ∀ q ∈ P, (∀ j, 0 ≤ q.1 j ∧ q.1 j < 1) ∧ 0 ≤ q.2 ∧ q.2 < 1)
    (hDown : ∀ q₁ q₂ : (Fin k → ℝ) × ℝ,
      (∀ j, 0 ≤ q₁.1 j ∧ q₁.1 j ≤ q₂.1 j) → 0 ≤ q₁.2 → q₁.2 ≤ q₂.2 → q₂ ∈ P → q₁ ∈ P) :
    (volume P).toReal ≤
      ((@Finset.filter _ (fun q : (Fin k → Fin p) × Fin (p ^ m) ↦
        ((fun i ↦ (q.1 i : ℝ) / (p : ℝ)), (q.2 : ℝ) / (p : ℝ) ^ m) ∈ P)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / ((p : ℝ) ^ (k + m)) := by
  classical
  let e := snocProdEquiv k
  let N : Fin (k + 1) → ℕ := Fin.snoc (fun _ : Fin k ↦ p) (p ^ m)
  let h : Fin (k + 1) → ℝ := Fin.snoc (fun _ : Fin k ↦ 1 / (p : ℝ)) (1 / (p : ℝ) ^ m)
  have hpPos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hp)
  have hh : ∀ i : Fin (k + 1), 0 < h i :=
    Fin.lastCases (by simp [h, pow_pos hpPos m]) (fun j ↦ by simp [h, hpPos])
  let S : Set (Fin (k + 1) → ℝ) := e ⁻¹' P
  have hCover : S ⊆ ⋃ c : (∀ i, Fin (N i)), gridBox h c := fun x hx ↦
    mem_iUnion.mpr (exists_gridBox_of_mem_Ico hh fun i ↦ by
      have hB := hBound (e x) hx
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [show (N (Fin.last k) : ℝ) * h (Fin.last k) = 1 by
          simp [N, h, mul_inv_cancel₀ (ne_of_gt (pow_pos hpPos m))]]
        simpa [e, snocProdEquiv_snd] using ⟨hB.2.1, hB.2.2⟩
      · rw [show (N j.castSucc : ℝ) * h j.castSucc = 1 by
          simp [N, h, mul_inv_cancel₀ (ne_of_gt hpPos)]]
        simpa [e, snocProdEquiv_fst] using hB.1 j)
  have hCorner : ∀ (y : Fin (k + 1) → ℝ) (c : ∀ i, Fin (N i)),
      y ∈ S → y ∈ gridBox h c → gridCorner h c ∈ S := fun y c hy hBox ↦
    hDown (e (gridCorner h c)) (e y)
      (fun j ↦ by
        simp only [e, snocProdEquiv_fst, gridCorner_apply]
        exact ⟨mul_nonneg (Nat.cast_nonneg _) (hh _).le, (mem_gridBox_iff.mp hBox _).1⟩)
      (by simp only [e, snocProdEquiv_snd, gridCorner_apply]
          exact mul_nonneg (Nat.cast_nonneg _) (hh _).le)
      (by simpa [e, snocProdEquiv_snd] using (mem_gridBox_iff.mp hBox (Fin.last k)).1) hy
  have hProd : (∏ i : Fin (k + 1), h i) = 1 / ((p : ℝ) ^ (k + m)) := by
    rw [Fin.prod_univ_castSucc]; simp [h, pow_add]; ring
  let equivIdx : (∀ i : Fin (k + 1), Fin (N i)) ≃ (Fin k → Fin p) × Fin (p ^ m) :=
    { toFun := fun c ↦
        (fun j ↦ (c j.castSucc).cast (by simp [N]), (c (Fin.last k)).cast (by simp [N]))
      invFun := fun q ↦
        Fin.lastCases (motive := fun i ↦ Fin (N i))
          ((q.2).cast (by simp [N])) (fun j ↦ (q.1 j).cast (by simp [N]))
      left_inv := fun c ↦ by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      right_inv := fun q ↦ by ext <;> simp }
  have hCardEq :
      (@Finset.filter _ (fun c : ∀ i, Fin (N i) ↦ gridCorner h c ∈ S)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card =
        (@Finset.filter _ (fun q : (Fin k → Fin p) × Fin (p ^ m) ↦
          ((fun i ↦ (q.1 i : ℝ) / (p : ℝ)), (q.2 : ℝ) / (p : ℝ) ^ m) ∈ P)
          (fun _ ↦ Classical.propDecidable _) Finset.univ).card := by
    refine Finset.card_equiv equivIdx fun c ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show ((fun i ↦ ((equivIdx c).1 i : ℝ) / (p : ℝ)), ((equivIdx c).2 : ℝ) / (p : ℝ) ^ m) =
        e (gridCorner h c) by
      ext i <;> simp [equivIdx, e, snocProdEquiv_fst, snocProdEquiv_snd, h, div_eq_mul_inv]]; rfl
  rw [← (measurePreserving_snocProdEquiv k).measure_preimage_emb e.measurableEmbedding P]
  calc (volume S).toReal ≤ (∏ i, h i) *
      ((@Finset.filter _ (fun c : ∀ i, Fin (N i) ↦ gridCorner h c ∈ S)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) :=
    volume_le_card_gridBox hh S S hCover hCorner
    _ = _ := by rw [hProd, hCardEq, one_div_mul_eq_div]

private theorem mem_Ico_zero_one_of_sum_lt {k : ℕ} {x : Fin k → ℝ} {B : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hSum : ∑ i, x i < B) (hB : B ≤ 1) (j : Fin k) :
    0 ≤ x j ∧ x j < 1 :=
  ⟨hx j, by linarith [Finset.single_le_sum (fun i _ ↦ hx i) (Finset.mem_univ j)]⟩

/-- Finite-`p` Riemann-box lower bound for `firstPolytope`: for `r' ≤ 1` and `1 ≤ p`,
the normalized number of integer grid points in `(Fin C → Fin p) × Fin (p ^ m)` falling inside
`firstPolytope C r' ρ'` is at least `(volume (firstPolytope C r' ρ')).toReal`. -/
theorem volume_firstPolytope_le_gridCard {m C p : ℕ} {r' ρ' : ℝ} (hr'1 : r' ≤ 1) (hp : 1 ≤ p) :
    (volume (firstPolytope C r' ρ')).toReal ≤
      ((@Finset.filter _ (fun k : (Fin C → Fin p) × Fin (p ^ m) ↦
        ((fun i ↦ (k.1 i : ℝ) / (p : ℝ)), (k.2 : ℝ) / (p : ℝ) ^ m) ∈ firstPolytope C r' ρ')
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / ((p : ℝ) ^ (C + m)) := by
  refine volume_preimage_snocProdEquiv_le_gridCard hp (firstPolytope C r' ρ') ?_ ?_
  · rintro ⟨x, z⟩ hMem; rw [mem_firstPolytope_iff] at hMem
    exact ⟨mem_Ico_zero_one_of_sum_lt hMem.1 (by linarith [hMem.2.2.1]) hr'1,
      hMem.2.1, by linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hMem.1 i, hMem.2.2.1]⟩
  · rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ hx hz0 hzle hMem; rw [mem_firstPolytope_iff] at hMem ⊢
    exact ⟨fun j ↦ (hx j).1, hz0,
      by linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hx j).2, hMem.2.2.1],
      fun hC' ↦ lt_of_le_of_lt (hx _).2 (hMem.2.2.2 hC')⟩

/-- Finite-`p` Riemann-box lower bound for `secondPolytope`: for `r' ≤ 1`,
`r' * γ' ≤ 1`, and `1 ≤ p`, the normalized number of integer grid points in
`(Fin (2 * m + 1) → Fin p) × Fin (p ^ m)` falling inside `secondPolytope m r' ρ' γ'` is at least
`(volume (secondPolytope m r' ρ' γ')).toReal`. -/
theorem volume_secondPolytope_le_gridCard {m p : ℕ} {r' ρ' γ' : ℝ}
    (hr'1 : r' ≤ 1) (hrγ'1 : r' * γ' ≤ 1) (hp : 1 ≤ p) :
    (volume (secondPolytope m r' ρ' γ')).toReal ≤
      ((@Finset.filter _ (fun k : (Fin (2 * m + 1) → Fin p) × Fin (p ^ m) ↦
        ((fun i ↦ (k.1 i : ℝ) / (p : ℝ)), (k.2 : ℝ) / (p : ℝ) ^ m) ∈ secondPolytope m r' ρ' γ')
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / ((p : ℝ) ^ (3 * m + 1)) := by
  rw [show 3 * m + 1 = (2 * m + 1) + m by omega]
  refine volume_preimage_snocProdEquiv_le_gridCard hp (secondPolytope m r' ρ' γ') ?_ ?_
  · rintro ⟨x, z⟩ hMem; rw [mem_secondPolytope_iff] at hMem
    exact ⟨mem_Ico_zero_one_of_sum_lt hMem.1 hMem.2.2.2.1 hrγ'1,
      hMem.2.1, lt_of_lt_of_le hMem.2.2.1 hr'1⟩
  · rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ hx hz0 hzle hMem; rw [mem_secondPolytope_iff] at hMem ⊢
    exact ⟨fun j ↦ (hx j).1, hz0, lt_of_le_of_lt hzle hMem.2.2.1,
      by linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hx j).2, hMem.2.2.2.1],
      lt_of_le_of_lt (hx _).2 hMem.2.2.2.2⟩

private theorem le_liminf_prod_gridCard {rem k m tot : ℕ} (hTot : tot = rem + (k + m))
    (P : Set ((Fin k → ℝ) × ℝ)) (B : ℝ)
    (hFin : ∀ p : ℕ, 1 ≤ p → B ≤
      ((@Finset.filter _ (fun q : (Fin k → Fin p) × Fin (p ^ m) ↦
        ((fun i ↦ (q.1 i : ℝ) / (p : ℝ)), (q.2 : ℝ) / (p : ℝ) ^ m) ∈ P)
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) / ((p : ℝ) ^ (k + m))) :
    ENNReal.ofReal B ≤
      Filter.liminf (fun p : ℕ ↦
        ENNReal.ofReal
          ((((@Finset.filter _ (fun q : (Fin rem → Fin p) × (Fin k → Fin p) × Fin (p ^ m) ↦
            ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈ P)
            (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
            ((p : ℝ) ^ tot)))) Filter.atTop := by
  classical
  refine Filter.le_liminf_of_le (h := ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with p hp
  refine ENNReal.ofReal_le_ofReal ?_
  have hpPos : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hp)
  have hFilt :
      @Finset.filter _ (fun q : (Fin rem → Fin p) × (Fin k → Fin p) × Fin (p ^ m) ↦
        ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈ P)
        (fun _ ↦ Classical.propDecidable _) Finset.univ =
      Finset.univ ×ˢ @Finset.filter _ (fun q : (Fin k → Fin p) × Fin (p ^ m) ↦
        ((fun i ↦ (q.1 i : ℝ) / (p : ℝ)), (q.2 : ℝ) / (p : ℝ) ^ m) ∈ P)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by ext ⟨a, b⟩; simp
  rw [hFilt, Finset.card_product, Finset.card_univ, Fintype.card_fun]
  simp only [Fintype.card_fin]
  rw [Nat.cast_mul, Nat.cast_pow, hTot, pow_add,
    mul_div_mul_left _ _ (ne_of_gt (pow_pos hpPos _))]
  exact hFin p hp

/-- Asymptotic `liminf` lower bound for the normalized grid count of `firstPolytope` as `p → ∞`,
including `m ^ 2 - C` unconstrained coordinates in `Fin p` (total denominator `p ^ (m ^ 2 + m)`). -/
theorem liminf_gridCard_firstPolytope_ge {m C : ℕ} (hCm : C ≤ m ^ 2) {r ρ : ℝ} (hr1 : r ≤ 1) :
    ENNReal.ofReal ((volume (firstPolytope C r ρ)).toReal) ≤
      Filter.liminf (fun p : ℕ ↦
        ENNReal.ofReal
          ((((@Finset.filter _ (fun k : (Fin (m ^ 2 - C) → Fin p) × (Fin C → Fin p) ×
              Fin (p ^ m) ↦
            ((fun i ↦ (k.2.1 i : ℝ) / (p : ℝ)), (k.2.2 : ℝ) / (p : ℝ) ^ m) ∈
              firstPolytope C r ρ)
            (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
            ((p : ℝ) ^ (m ^ 2 + m))))) Filter.atTop :=
  le_liminf_prod_gridCard (by omega) _ _ fun _ hp ↦ volume_firstPolytope_le_gridCard hr1 hp

/-- Asymptotic `liminf` lower bound for the normalized grid count of `secondPolytope` as `p → ∞`,
including `m ^ 2 - m` unconstrained coordinates in `Fin p` (total denominator
`p ^ (m ^ 2 + 2 * m + 1)`). -/
theorem liminf_gridCard_secondPolytope_ge {m : ℕ} (hm : 1 ≤ m) {r ρ γ : ℝ}
    (hr1 : r ≤ 1) (hrγ1 : r * γ ≤ 1) :
    ENNReal.ofReal ((volume (secondPolytope m r ρ γ)).toReal) ≤
      Filter.liminf (fun p : ℕ ↦
        ENNReal.ofReal
          ((((@Finset.filter _ (fun k : (Fin (m ^ 2 - m) → Fin p) ×
              (Fin (2 * m + 1) → Fin p) × Fin (p ^ m) ↦
            ((fun i ↦ (k.2.1 i : ℝ) / (p : ℝ)), (k.2.2 : ℝ) / (p : ℝ) ^ m) ∈
              secondPolytope m r ρ γ)
            (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
            ((p : ℝ) ^ (m ^ 2 + 2 * m + 1))))) Filter.atTop := by
  have hmm : m ≤ m ^ 2 := by nlinarith
  refine le_liminf_prod_gridCard (by omega) _ _ fun p hp ↦ ?_
  simpa [show (2 * m + 1) + m = 3 * m + 1 by omega] using
    volume_secondPolytope_le_gridCard (m := m) (ρ' := ρ) hr1 hrγ1 hp

end Papers.arxiv_2603_24788

end
