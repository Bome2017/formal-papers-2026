module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, Qinghong Zhao, "Gap spectra and
   densities of slow Fibonacci walks", arXiv:2608.19886, https://arxiv.org/abs/2608.19886.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19886.LayerCoding
public import Papers.arxiv_2608_19886.LayerVolume

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Basic

/-!
# Layer-Density Convergence and Uniform Grid Counting

Jordan-measurability / line-strip boundary estimates and uniform grid-counting convergence on
`S_t` for even layers `D_ℓ(m)` and right endpoints of odd layers `U_ℓ(m)` from Section 4 of
Yaping Mao and Qinghong Zhao, *Gap spectra and densities of slow Fibonacci walks*
(`Manuscript.tex`, `arXiv:2608.19886`). Main declarations:
`evenLayerCount`, `oddLayerRightCount`, `volume_lineStrip_le`, `card_grid_lineStrip_le`,
`volume_corner_le`, `card_grid_corner_le`, `badLines`, `goodCompact`, `isCompact_goodCompact`,
`even_layer_good_equiv`, `odd_layer_good_equiv`, `tendsto_evenLayerCount`,
`tendsto_oddLayerRightCount`, `tendstoUniformly_evenLayerCount`,
`tendstoUniformly_oddLayerRightCount` (`Manuscript.tex` Section 4, lines 828–871; errata: none;
standard Lean axioms).
-/

public section
namespace Papers.arxiv_2608_19886
open Filter Function MeasureTheory Set
open scoped Topology goldenRatio

/-! ### 1. Layer counts on `S_t` and basic monotonicity/constancy properties -/
section LayerCounts
private def layerPred (evenP : Bool) (ℓ m n : ℕ) : Prop :=
  if evenP then n ∈ downOccurrences ℓ m else m ≤ n ∧ n - m ∈ upOccurrences ℓ m
private noncomputable def layerCount (evenP : Bool) (ℓ m t : ℕ) (s : ℝ) : ℕ :=
  (canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2} ∩
    {n : ℕ | layerPred evenP ℓ m n}).ncard
/-- Count of elements of `S_t ∩ [1, s F_t^2]` belonging to `D_ℓ(m)`. -/
noncomputable def evenLayerCount (ℓ m t : ℕ) (s : ℝ) : ℕ :=
  (canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2} ∩ downOccurrences ℓ m).ncard
theorem evenLayerCount_def (ℓ m t : ℕ) (s : ℝ) : evenLayerCount ℓ m t s = (canonicalSet t ∩
    {n : ℕ | (n : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2} ∩ downOccurrences ℓ m).ncard := by rfl
/-- Count of elements `n ∈ S_t ∩ [1, s F_t^2]` that are right endpoints `n = u_k + m` of an
occurrence `u_k ∈ U_ℓ(m)`. -/
noncomputable def oddLayerRightCount (ℓ m t : ℕ) (s : ℝ) : ℕ :=
  (canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2} ∩
    {n : ℕ | m ≤ n ∧ n - m ∈ upOccurrences ℓ m}).ncard
theorem oddLayerRightCount_def (ℓ m t : ℕ) (s : ℝ) : oddLayerRightCount ℓ m t s =
    (canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2} ∩
      {n : ℕ | m ≤ n ∧ n - m ∈ upOccurrences ℓ m}).ncard := by rfl
private lemma layerCount_eq_even (ℓ m t : ℕ) (s : ℝ) :
    layerCount true ℓ m t s = evenLayerCount ℓ m t s := by
  simp [layerCount, layerPred, evenLayerCount]
private lemma layerCount_eq_odd (ℓ m t : ℕ) (s : ℝ) :
    layerCount false ℓ m t s = oddLayerRightCount ℓ m t s := by
  simp [layerCount, layerPred, oddLayerRightCount]
private lemma layerCount_mono_aux (t : ℕ) (P : Set ℕ) : Monotone
    (fun s : ℝ ↦ (canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2} ∩ P).ncard) :=
  fun _ _ hs ↦ ncard_le_ncard (fun _ ⟨⟨hS, hle⟩, hP⟩ ↦
    ⟨⟨hS, hle.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))⟩, hP⟩)
    ((finite_Iic (Nat.fib t * Nat.fib t + Nat.fib t * Nat.fib (t - 1))).subset fun _ hx ↦ by
      have hn := hx.1.1; rw [canonicalSet_def] at hn; rcases hn with ⟨_, _, _, hab, hb, rfl⟩
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (hab.trans hb)) (Nat.mul_le_mul_right _ hb))
theorem evenLayerCount_mono (ℓ m t : ℕ) : Monotone (evenLayerCount ℓ m t) :=
  layerCount_mono_aux t _
theorem oddLayerRightCount_mono (ℓ m t : ℕ) : Monotone (oddLayerRightCount ℓ m t) :=
  layerCount_mono_aux t _
private lemma layerCount_eq_zero_of_neg {t : ℕ} {s : ℝ} (hs : s < 0) (P : Set ℕ) :
    (canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2} ∩ P).ncard = 0 := by
  suffices canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2} ∩ P = ∅ by
    rw [this, ncard_empty]
  refine eq_empty_of_forall_notMem fun n ⟨⟨hnS, hn_le⟩, _⟩ ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [canonicalSet_def] at hnS; rcases hnS with ⟨_, _, _, _, hb, _⟩; simp at hb; omega
  · have hF : (0 : ℝ) < (Nat.fib t : ℝ) ^ 2 := by
      have := Nat.fib_pos.mpr (Nat.pos_of_ne_zero ht0); positivity
    have hle : (n : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2 := hn_le
    linarith [mul_neg_of_neg_of_pos hs hF, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
theorem evenLayerCount_eq_zero_of_neg {ℓ m t : ℕ} {s : ℝ} (hs : s < 0) :
    evenLayerCount ℓ m t s = 0 := layerCount_eq_zero_of_neg hs _
theorem oddLayerRightCount_eq_zero_of_neg {ℓ m t : ℕ} {s : ℝ} (hs : s < 0) :
    oddLayerRightCount ℓ m t s = 0 := layerCount_eq_zero_of_neg hs _
private lemma layerCount_eq_of_two_le_aux {t : ℕ} (ht : 2 ≤ t) {s : ℝ} (hs : 2 ≤ s) (P : Set ℕ) :
    (canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2} ∩ P).ncard =
      (canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ 2 * (Nat.fib t : ℝ) ^ 2} ∩ P).ncard := by
  congr 1; ext n; simp only [mem_inter_iff, mem_ofPred_eq]
  refine and_congr_left fun _ ↦ and_congr_right fun hnS ↦ ⟨fun _ ↦ ?_,
    fun hn2 ↦ hn2.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))⟩
  rw [canonicalSet_def] at hnS; rcases hnS with ⟨a, b, _, hab, hb, rfl⟩
  have := Nat.mul_le_mul_right (Nat.fib t) (hab.trans hb)
  have := Nat.mul_le_mul hb (Nat.fib_mono (by omega : t - 1 ≤ t))
  exact_mod_cast (by rw [sq]; omega : a * Nat.fib t + b * Nat.fib (t - 1) ≤ 2 * (Nat.fib t) ^ 2)
theorem evenLayerCount_eq_of_two_le {ℓ m t : ℕ} (ht : 2 ≤ t) {s : ℝ} (hs : 2 ≤ s) :
    evenLayerCount ℓ m t s = evenLayerCount ℓ m t 2 := layerCount_eq_of_two_le_aux ht hs _
theorem oddLayerRightCount_eq_of_two_le {ℓ m t : ℕ} (ht : 2 ≤ t) {s : ℝ} (hs : 2 ≤ s) :
    oddLayerRightCount ℓ m t s = oddLayerRightCount ℓ m t 2 := layerCount_eq_of_two_le_aux ht hs _
end LayerCounts
/-! ### 2. Line-strip area, grid-point bounds, and corner estimates -/
section LineStripAndCorner
private lemma measurableSet_lineStrip (a b c δ : ℝ) : MeasurableSet
    {p : ℝ × ℝ | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ |a * p.1 + b * p.2 - c| ≤ δ} :=
  (measurableSet_Icc.prod measurableSet_Icc).inter (isClosed_le (by
    fun_prop : Continuous fun p : ℝ × ℝ ↦ |a * p.1 + b * p.2 - c|) continuous_const).measurableSet
private lemma volume_strip_unitSquare_of_fst {a b c δ : ℝ} (ha : a ≠ 0) : volume {p : ℝ × ℝ |
    p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ |a * p.1 + b * p.2 - c| ≤ δ} ≤
      ENNReal.ofReal (2 * δ / |a|) := by
  let S : Set (ℝ × ℝ) := {p | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ |a * p.1 + b * p.2 - c| ≤ δ}
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (measurableSet_lineStrip a b c δ)]
  refine (lintegral_mono fun y ↦ ?_).trans_eq (by rw [lintegral_indicator measurableSet_Icc,
    setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one])
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hy]
    refine (measure_mono (fun x hx ↦ ?_ : (fun x : ℝ ↦ (x, y)) ⁻¹' S ⊆
        Icc ((c - b * y) / a - δ / |a|) ((c - b * y) / a + δ / |a|))).trans_eq
      (by rw [Real.volume_Icc]; congr 1; ring)
    have hle := hx.2; rw [← show a * (x - (c - b * y) / a) = a * x + b * y - c by
      field_simp [ha]; ring, abs_mul] at hle
    rcases abs_sub_le_iff.mp ((le_div_iff₀' (abs_pos.mpr ha)).mpr hle) with ⟨_, _⟩
    exact ⟨by linarith, by linarith⟩
  · rw [indicator_of_notMem hy, show (fun x : ℝ ↦ (x, y)) ⁻¹' S = ∅ from
      eq_empty_of_forall_notMem fun _ hx ↦ hy hx.1.2, measure_empty]
private lemma fst_or_snd_ne_zero {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (a ≠ 0 ∧ |b| ≤ |a|) ∨ (b ≠ 0 ∧ |a| ≤ |b|) :=
  (le_total |b| |a|).elim (fun h ↦ Or.inl ⟨hab.elim id fun _ _ ↦ by simp_all, h⟩)
    (fun h ↦ Or.inr ⟨hab.elim (fun _ _ ↦ by simp_all) id, h⟩)
/-- Area bound for a `δ`-neighborhood of a non-degenerate line in `[0, 1]^2`. -/
theorem volume_lineStrip_le {a b c δ : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (_hδ : 0 ≤ δ) : volume
    {p : ℝ × ℝ | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ |a * p.1 + b * p.2 - c| ≤ δ} ≤
      ENNReal.ofReal (2 * δ / max |a| |b|) := by
  rcases fst_or_snd_ne_zero hab with ⟨ha, hba⟩ | ⟨hb, hab'⟩
  · rw [max_eq_left hba]; exact volume_strip_unitSquare_of_fst ha
  · have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := by
      rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    rw [max_eq_right hab', show {p : ℝ × ℝ | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
        |a * p.1 + b * p.2 - c| ≤ δ} = Prod.swap ⁻¹' {p : ℝ × ℝ |
        p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ |b * p.1 + a * p.2 - c| ≤ δ} by
      ext ⟨_, _⟩; simp [add_comm, and_comm, and_assoc],
      hmp.measure_preimage (measurableSet_lineStrip b a c δ).nullMeasurableSet]
    exact volume_strip_unitSquare_of_fst hb
private lemma card_grid_strip_of_fst {a b c δ : ℝ} (ha : a ≠ 0) (_ : 0 ≤ δ) {N : ℕ}
    (hN : 1 ≤ N) : (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun ij : ℕ × ℕ ↦
        |a * ((ij.1 : ℝ) / N) + b * ((ij.2 : ℝ) / N) - c| ≤ δ).card : ℝ) ≤
      (2 * δ / |a|) * (N : ℝ) ^ 2 + (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Finset.card_filter, Finset.sum_product_right]; push_cast
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring :
    (∑ _j ∈ Finset.Icc 1 N, (2 * δ * (N : ℝ) / |a| + 1)) = _)
  set S := (Finset.Icc 1 N).filter fun i : ℕ ↦ |a * ((i : ℝ) / N) + b * ((j : ℝ) / N) - c| ≤ δ
  rw [show (∑ i ∈ Finset.Icc 1 N, (if |a * ((i : ℝ) / N) + b * ((j : ℝ) / N) - c| ≤ δ
      then (1 : ℝ) else 0)) = (S.card : ℝ) by rw [Finset.card_filter]; push_cast; rfl]
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty, Nat.cast_zero]; positivity
  · have hm_le : S.min' hS ≤ S.max' hS := S.min'_le _ (S.max'_mem hS)
    have hdiff : |(a / N) * ((S.max' hS : ℝ) - S.min' hS)| ≤ 2 * δ := by
      rw [show (a / N) * ((S.max' hS : ℝ) - S.min' hS) = (a * ((S.max' hS : ℝ) / N) +
        b * ((j : ℝ) / N) - c) - (a * ((S.min' hS : ℝ) / N) + b * ((j : ℝ) / N) - c) by ring]
      exact (abs_sub _ _).trans (by linarith [(Finset.mem_filter.mp (S.min'_mem hS)).2,
        (Finset.mem_filter.mp (S.max'_mem hS)).2])
    rw [abs_mul, abs_div, abs_of_pos hNpos,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm_le))] at hdiff
    have hm_bd := ((le_div_iff₀' (div_pos (abs_pos.mpr ha) hNpos)).mpr hdiff).trans_eq
      (div_div_eq_mul_div _ _ _)
    have hle' := Nat.cast_le (α := ℝ).mpr ((Finset.card_le_card fun i hi ↦ Finset.mem_Icc.mpr
      ⟨S.min'_le i hi, S.le_max' i hi⟩).trans_eq (Nat.card_Icc (S.min' hS) (S.max' hS)))
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hle'; linarith
/-- Grid-point bound for a `δ`-neighborhood of a non-degenerate line in `[1, N]^2 / N`. -/
theorem card_grid_lineStrip_le {a b c δ : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (hδ : 0 ≤ δ) {N : ℕ}
    (hN : 1 ≤ N) : (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun ij : ℕ × ℕ ↦
        |a * ((ij.1 : ℝ) / N) + b * ((ij.2 : ℝ) / N) - c| ≤ δ).card : ℝ) ≤
      (2 * δ / max |a| |b|) * (N : ℝ) ^ 2 + (N : ℝ) := by
  rcases fst_or_snd_ne_zero hab with ⟨ha, hba⟩ | ⟨hb, hab'⟩
  · rw [max_eq_left hba]; exact card_grid_strip_of_fst ha hδ hN
  · rw [max_eq_right hab']
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn Prod.swap (fun ⟨_, _⟩ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, by simpa [add_comm] using h.2⟩)
      fun _ _ _ _ h ↦ Prod.swap_injective h)) (card_grid_strip_of_fst hb hδ hN)
private lemma corner_coords_le {p : ℝ × ℝ} {η : ℝ} (hp : p ∈ Tcal) (hu : (LLimit p).1 < η) :
    p.1 ≤ Real.goldenRatio * η ∧ p.2 ≤ Real.goldenRatio * η := by
  have hc := mem_Tcal_iff_coords.mp hp; rw [LLimit_def] at hu; dsimp only at hu
  have h3 := mul_lt_mul_of_pos_left ((le_add_of_nonneg_left hc.1).trans_lt hu)
    Real.goldenRatio_pos
  rw [← mul_assoc, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_mul] at h3
  exact ⟨hc.2.1.trans h3.le, h3.le⟩
/-- Area bound for the corner `{p ∈ Tcal | (LLimit p).1 < η}`. -/
theorem volume_corner_le {η : ℝ} (hη : 0 < η) : volume {p ∈ Tcal | (LLimit p).1 < η} ≤
    ENNReal.ofReal ((Real.goldenRatio * η) ^ 2) :=
  (measure_mono (fun _ ⟨hp, hu⟩ ↦ let hc := mem_Tcal_iff_coords.mp hp
    let hbd := corner_coords_le hp hu; ⟨⟨hc.1, hbd.1⟩, ⟨hc.1.trans hc.2.1, hbd.2⟩⟩ :
      {p ∈ Tcal | (LLimit p).1 < η} ⊆ Icc (0 : ℝ) (φ * η) ×ˢ Icc (0 : ℝ) (φ * η))).trans_eq
    (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
          ← ENNReal.ofReal_mul (mul_nonneg Real.goldenRatio_pos.le hη.le), sq])
/-- Grid-point bound for the corner `{p ∈ Tcal | (LLimit p).1 < η}`. -/
theorem card_grid_corner_le {η : ℝ} (hη : 0 < η) {N : ℕ} (hN : 1 ≤ N) :
    ((({ij ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N | let p : ℝ × ℝ := ((ij.1 : ℝ) / N, (ij.2 : ℝ) / N)
        0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧ (LLimit p).1 < η} : Finset (ℕ × ℕ)).card : ℝ)) ≤
      (Real.goldenRatio * η * (N : ℝ) + 1) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : ({ij ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N |
      let p : ℝ × ℝ := ((ij.1 : ℝ) / N, (ij.2 : ℝ) / N)
      0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧ (LLimit p).1 < η} : Finset (ℕ × ℕ)).card ≤
        ⌊φ * η * N⌋₊ ^ 2 :=
    (Finset.card_le_card fun ⟨_, _⟩ hij ↦ by
      rw [Finset.mem_filter, Finset.mem_product] at hij
      have hbd := corner_coords_le (mem_Tcal_iff_coords.mpr ⟨hij.2.1, hij.2.2.1, hij.2.2.2.1⟩)
        hij.2.2.2.2
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hij.1.1).1,
        Nat.le_floor ((div_le_iff₀ hNpos).mp hbd.1)⟩, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hij.1.2).1, Nat.le_floor ((div_le_iff₀ hNpos).mp hbd.2)⟩⟩).trans_eq
      (by rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, ← sq])
  exact ((Nat.cast_le (α := ℝ).mpr hcard).trans_eq (Nat.cast_pow _ 2)).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.floor_le (by positivity)).trans (by linarith)) 2)
end LineStripAndCorner
/-! ### 3. Finite exceptional line family, compact good locus, and uniform coding -/
section GoodCompact
private lemma tendsto_parity_atTop (evenP : Bool) :
    Tendsto (fun k ↦ if evenP then 2 * k else 2 * k + 1) atTop atTop :=
  tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨B, fun _ hk ↦ by split_ifs <;> omega⟩
/-- Integer lower bound `R(η)` such that `φ ^ (-4 * R - 3) < η` whenever `0 < η`. -/
noncomputable def etaIndex (η : ℝ) : ℤ :=
  max 0 ⌈(-Real.log η / Real.log Real.goldenRatio - 3) / 4⌉ + 1
private lemma phi_zpow_etaIndex_lt {η : ℝ} (hη : 0 < η) :
    Real.goldenRatio ^ (-4 * etaIndex η - 3) < η := by
  have hlog : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hge : (-Real.log η / Real.log φ - 3) / 4 < (etaIndex η : ℝ) := by
    rw [etaIndex]; push_cast; linarith [Int.le_ceil ((-Real.log η / Real.log φ - 3) / 4),
      show (⌈(-Real.log η / Real.log φ - 3) / 4⌉ : ℝ) ≤ max 0 _ by
        exact_mod_cast le_max_right 0 _]
  rw [← Real.log_lt_log_iff (zpow_pos Real.goldenRatio_pos _) hη, Real.log_zpow]
  have hm := mul_lt_mul_of_pos_right (by linarith : -Real.log η / Real.log φ - 3 < 4 * etaIndex η)
    hlog
  rw [sub_mul, div_mul_cancel₀ _ hlog.ne'] at hm; push_cast; linarith
/-- Explicit finite set of non-degenerate lines `(a, b, c)` representing `a x + b y = c`
covering `∂Tcal`, the cutoff `u = s`, branch boundaries of `Θ`, and exceptional phase lines
`{z + h φ⁻¹} ∈ {0, Θ(u)}` for `0 ≤ h ≤ m` on `Tcal ∩ {u ≥ η}`. -/
noncomputable def badLines (m : ℕ) (s η : ℝ) : Finset (ℝ × ℝ × ℝ) :=
  let rs := Finset.Icc 0 (etaIndex η); let ks := Finset.Icc (-1 : ℤ) ((m : ℤ) + 2)
  let hs := Finset.range (m + 1)
  ({(1, 0, 0), (1, -1, 0), (0, 1, 1), (1, φ⁻¹, s)} : Finset (ℝ × ℝ × ℝ)) ∪
    (rs.biUnion fun r ↦ {(1, φ⁻¹, φ ^ (-3 - 4 * r)), (1, φ⁻¹, φ ^ (-1 - 4 * r))}) ∪
    (hs.biUnion fun h ↦ ks.image fun k : ℤ ↦ (-1 / √5, φ / √5, (k : ℝ) - h * φ⁻¹)) ∪
    (rs.biUnion fun r ↦ hs.biUnion fun h ↦ ks.image fun k : ℤ ↦
      (-1 / √5 - φ ^ (4 * r + 2) / √5, φ / √5 - φ ^ (4 * r + 1) / √5, (k : ℝ) - h * φ⁻¹)) ∪
    (rs.biUnion fun r ↦ hs.biUnion fun h ↦ ks.image fun k : ℤ ↦
      (-1 / √5 + φ ^ (4 * r) / √5, φ / √5 + φ ^ (4 * r - 1) / √5, 1 + (k : ℝ) - h * φ⁻¹))
private lemma badLines_nondeg {m : ℕ} {s η : ℝ} {L : ℝ × ℝ × ℝ} (hL : L ∈ badLines m s η) :
    L.1 ≠ 0 ∨ L.2.1 ≠ 0 := by
  have hphi := Real.goldenRatio_pos; have hp5 : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  simp only [badLines, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_image] at hL; rcases hL with ((((h | h) | h) | h) | h)
  · rcases h with rfl | rfl | rfl | rfl <;> [left; left; right; left] <;> norm_num
  · rcases h with ⟨_, _, rfl | rfl⟩ <;> left <;> norm_num
  · rcases h with ⟨_, _, _, _, rfl⟩; left; positivity
  · rcases h with ⟨r, _, _, _, _, _, rfl⟩; left; dsimp only; rw [neg_div]
    linarith [div_pos (zpow_pos hphi (4 * r + 2)) hp5, (by positivity : (0 : ℝ) < 1 / √5)]
  · rcases h with ⟨r, _, _, _, _, _, rfl⟩; right; dsimp only
    linarith [div_pos (zpow_pos hphi (4 * r - 1)) hp5, (by positivity : (0 : ℝ) < φ / √5)]
/-- Good compact locus obtained by removing `{u < η}` and `δ`-strips around `badLines m s η`
from `Tcal`. -/
def goodCompact (m : ℕ) (s η δ : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ Tcal | η ≤ (LLimit p).1 ∧ ∀ L ∈ badLines m s η, δ ≤ |L.1 * p.1 + L.2.1 * p.2 - L.2.2|}
theorem goodCompact_def (m : ℕ) (s η δ : ℝ) : goodCompact m s η δ = {p ∈ Tcal |
    η ≤ (LLimit p).1 ∧ ∀ L ∈ badLines m s η, δ ≤ |L.1 * p.1 + L.2.1 * p.2 - L.2.2|} := by rfl
theorem goodCompact_subset_Tcal (m : ℕ) (s η δ : ℝ) : goodCompact m s η δ ⊆ Tcal := fun _ h ↦ h.1
private lemma not_mem_goodCompact {m : ℕ} {s η δ : ℝ} {p : ℝ × ℝ} (hpT : p ∈ Tcal)
    (hpNot : p ∉ goodCompact m s η δ) :
    (LLimit p).1 < η ∨ ∃ L ∈ badLines m s η, |L.1 * p.1 + L.2.1 * p.2 - L.2.2| < δ := by
  by_contra h; push Not at h; exact hpNot ⟨hpT, h.1, h.2⟩
private lemma continuous_LLimit : Continuous LLimit :=
  (show LLimit = fun p ↦ LLimitEquiv p from funext fun p ↦ (LLimitEquiv_apply p).symm) ▸
    LLimitEquiv.continuous
theorem isCompact_goodCompact (m : ℕ) (s η δ : ℝ) : IsCompact (goodCompact m s η δ) := by
  rw [show goodCompact m s η δ = Tcal ∩ ({p : ℝ × ℝ | η ≤ (LLimit p).1} ∩ ⋂ L ∈ badLines m s η,
      {p : ℝ × ℝ | δ ≤ |L.1 * p.1 + L.2.1 * p.2 - L.2.2|}) by ext p; simp [goodCompact_def]]
  exact isCompact_Tcal.inter_right ((isClosed_le continuous_const
    (continuous_fst.comp continuous_LLimit)).inter (isClosed_biInter fun _ _ ↦
      isClosed_le continuous_const (continuous_abs.comp (by fun_prop))))
theorem goodCompact_mono_delta {m : ℕ} {s η δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    goodCompact m s η δ₂ ⊆ goodCompact m s η δ₁ :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, fun L hL ↦ hδ.trans (hp.2.2 L hL)⟩
private lemma bdy_mem_badLines (m : ℕ) (s η : ℝ) :
    (1, 0, 0) ∈ badLines m s η ∧ (1, -1, 0) ∈ badLines m s η ∧
      (0, 1, 1) ∈ badLines m s η ∧ (1, φ⁻¹, s) ∈ badLines m s η := by
  unfold badLines; refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
private lemma mem_TcalOpen_of_good {m : ℕ} {s η δ : ℝ} {p : ℝ × ℝ}
    (hδ : 0 < δ) (hp : p ∈ goodCompact m s η δ) : p ∈ TcalOpen := by
  have hc := mem_Tcal_iff_coords.mp hp.1; have hb := bdy_mem_badLines m s η
  have h1 := hδ.trans_le (hp.2.2 _ hb.1); have h2 := hδ.trans_le (hp.2.2 _ hb.2.1)
  have h3 := hδ.trans_le (hp.2.2 _ hb.2.2.1); dsimp only at h1 h2 h3
  exact mem_TcalOpen_iff_coords.mpr
    ⟨lt_of_le_of_ne hc.1 fun h0 ↦ by rw [← h0] at h1; norm_num at h1,
     lt_of_le_of_ne hc.2.1 fun h0 ↦ by rw [h0] at h2; ring_nf at h2; norm_num at h2,
     lt_of_le_of_ne hc.2.2 fun h0 ↦ by rw [h0] at h3; norm_num at h3⟩
private lemma u_ne_s_of_good {m : ℕ} {s η δ : ℝ} {p : ℝ × ℝ}
    (hδ : 0 < δ) (hp : p ∈ goodCompact m s η δ) : (LLimit p).1 ≠ s := fun heq ↦ by
  have h := hδ.trans_le (hp.2.2 _ (bdy_mem_badLines m s η).2.2.2); rw [LLimit_def] at heq
  dsimp only at h heq; rw [one_mul, heq, sub_self, abs_zero] at h; linarith
private lemma thetaShift_mem_of_bounds {η u : ℝ}
    (hu_gt : φ ^ (-4 * etaIndex η - 3) < u) (_ : u < φ) :
    thetaShift u ∈ Finset.Icc 0 (etaIndex η) := by
  have hxi := thetaXi_mem_Ico (lt_trans (zpow_pos Real.goldenRatio_pos _) hu_gt)
  have hpow : 0 < φ ^ (-(4 * thetaShift u)) := zpow_pos Real.goldenRatio_pos _
  have hcancel : φ ^ (-(4 * thetaShift u)) * (φ ^ (4 * thetaShift u) * u) = u := by
    rw [← mul_assoc, ← zpow_add₀ Real.goldenRatio_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  have hlo : φ ^ (-3 - 4 * thetaShift u) ≤ u := by
    rw [show (-3 - 4 * thetaShift u : ℤ) = -(4 * thetaShift u) + -3 by ring,
      zpow_add₀ Real.goldenRatio_ne_zero]
    exact (mul_le_mul_of_nonneg_left (by simpa [thetaXi_def] using hxi.1) hpow.le).trans_eq
      hcancel
  have hhi : u < φ ^ (1 - 4 * thetaShift u) := by
    rw [show (1 - 4 * thetaShift u : ℤ) = -(4 * thetaShift u) + 1 by ring,
      zpow_add₀ Real.goldenRatio_ne_zero, zpow_one]
    exact hcancel.symm.trans_lt (mul_lt_mul_of_pos_left (by simpa [thetaXi_def] using hxi.2) hpow)
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩ <;> by_contra hbad <;> push Not at hbad
  · have := (zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr
      (by omega : (1 : ℤ) ≤ -3 - 4 * thetaShift u); rw [zpow_one] at this; linarith
  · linarith [(zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr
      (by omega : 1 - 4 * thetaShift u ≤ -4 * etaIndex η - 3)]
private lemma z_mem_Ioo_of_TcalOpen {p : ℝ × ℝ} (hp : p ∈ TcalOpen) :
    (LLimit p).2 ∈ Ioo (0 : ℝ) 1 := by
  have hv := (mem_TcalOpen_iff_verticalSection p).mp hp
  have hmem := hv.2.2; rw [verticalSection_of_mem hv.1 hv.2.1, mem_Ioo] at hmem
  exact ⟨lt_trans (by positivity [hv.1, zpow_pos Real.goldenRatio_pos (-2)]) hmem.1,
    hmem.2.trans_le ((min_le_right _ _).trans
      (by linarith [div_nonneg hv.1.le (by positivity : (0 : ℝ) ≤ √5)]))⟩
private lemma fract_avoid_of_bounds {m : ℕ} {s η ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hpOpen : p ∈ TcalOpen) (hu_gt : φ ^ (-4 * etaIndex η - 3) < (LLimit p).1)
    (hline_all : ∀ L ∈ badLines m s η, ε ≤ |L.1 * p.1 + L.2.1 * p.2 - L.2.2|)
    {h : ℕ} (hh : h ≤ m) :
    Int.fract ((LLimit p).2 + (h : ℝ) * Real.goldenRatio⁻¹) ≠ 0 ∧
      Int.fract ((LLimit p).2 + (h : ℝ) * Real.goldenRatio⁻¹) ≠ thetaFn (LLimit p).1 := by
  have hv := (mem_TcalOpen_iff_verticalSection p).mp hpOpen
  have hz := z_mem_Ioo_of_TcalOpen hpOpen; set k : ℤ := ⌊(LLimit p).2 + (h : ℝ) * φ⁻¹⌋
  have hm : (h : ℝ) * φ⁻¹ ≤ (m : ℝ) := (mul_le_mul (by exact_mod_cast hh)
    (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le (by positivity) (by positivity)).trans_eq
    (mul_one _)
  have h0h : 0 ≤ (h : ℝ) * φ⁻¹ := by positivity
  have hk_mem : k ∈ Finset.Icc (-1 : ℤ) ((m : ℤ) + 2) := Finset.mem_Icc.mpr
    ⟨Int.le_floor.mpr (by push_cast; linarith [hz.1]), (Int.cast_lt.mp (by
      push_cast; linarith [Int.floor_le ((LLimit p).2 + (h : ℝ) * φ⁻¹), hz.2] :
        (k : ℝ) < (((m : ℤ) + 2 : ℤ) : ℝ))).le⟩
  have hLz : (-1 / √5) * p.1 + (φ / √5) * p.2 = (LLimit p).2 := by rw [LLimit_def]; dsimp; ring
  have hLu : p.1 + φ⁻¹ * p.2 = (LLimit p).1 := by rw [LLimit_def]
  have hbad (L : ℝ × ℝ × ℝ) (hL : L ∈ badLines m s η)
      (hz0 : L.1 * p.1 + L.2.1 * p.2 - L.2.2 = 0) : False := by
    have := hε.trans_le (hline_all L hL); rw [hz0, abs_zero] at this; linarith
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rcases Int.fract_eq_zero_iff.mp h0 with ⟨k', hk'⟩
    refine hbad (-1 / √5, φ / √5, (k' : ℝ) - h * φ⁻¹) ?_ (by dsimp; rw [hLz, hk']; ring)
    simp only [badLines, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    exact Or.inl <| Or.inl <| Or.inr ⟨h, Nat.lt_succ_of_le hh, k',
      (show k' = k by dsimp [k]; rw [← hk', Int.floor_intCast]) ▸ hk_mem, rfl⟩
  · set r : ℤ := thetaShift (LLimit p).1; have hrm := thetaShift_mem_of_bounds hu_gt hv.2.1
    have h4r (c : ℤ) : φ ^ (4 * r + c) * p.1 + φ ^ (4 * r + c - 1) * p.2 =
        φ ^ c * (φ ^ (4 * r) * (LLimit p).1) := by
      rw [show φ ^ (4 * r + c - 1) = φ ^ (4 * r + c) * φ⁻¹ by
          rw [← zpow_neg_one, ← zpow_add₀ Real.goldenRatio_ne_zero]; ring_nf,
        show φ ^ (4 * r + c) = φ ^ c * φ ^ (4 * r) by
          rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; ring, ← hLu]; ring
    rw [thetaFn_eq_ite]; split_ifs <;> intro heq
    · have h4 := h4r 2; rw [show (4 * r + 2 - 1 : ℤ) = 4 * r + 1 by ring, zpow_two] at h4
      refine hbad _ (by simp only [badLines, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_range]; exact Or.inl <| Or.inr ⟨r, hrm, h,
        Nat.lt_succ_of_le hh, k, hk_mem, rfl⟩) (by
          rw [show (-1 / √5 - φ ^ (4 * r + 2) / √5) * p.1 + (φ / √5 - φ ^ (4 * r + 1) / √5) *
            p.2 - ((k : ℝ) - h * φ⁻¹) = Int.fract ((LLimit p).2 + h * φ⁻¹) -
            φ ^ 2 * thetaXi (LLimit p).1 / √5 from by
              rw [Int.fract, thetaXi_def]; dsimp only [r]; linear_combination hLz - h4 / √5,
            heq, sub_self])
    · have h4 := h4r 0; rw [add_zero, zpow_zero, one_mul] at h4
      refine hbad _ (by simp only [badLines, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_range]; exact Or.inr ⟨r, hrm, h,
        Nat.lt_succ_of_le hh, k, hk_mem, rfl⟩) (by
          rw [show (-1 / √5 + φ ^ (4 * r) / √5) * p.1 + (φ / √5 + φ ^ (4 * r - 1) / √5) * p.2 -
            (1 + (k : ℝ) - h * φ⁻¹) = Int.fract ((LLimit p).2 + h * φ⁻¹) -
            (1 - thetaXi (LLimit p).1 / √5) from by
              rw [Int.fract, thetaXi_def]; dsimp only [r]; linear_combination hLz + h4 / √5,
            heq, sub_self])
private noncomputable def badCoeffBound (η : ℝ) : ℝ :=
  (1 + φ ^ (4 * etaIndex η + 2) / √5) + (φ / √5 + φ ^ (4 * etaIndex η + 1) / √5) + 2
private lemma badLines_coeff_bound (m : ℕ) (s η : ℝ) :
    2 ≤ badCoeffBound η ∧ ∀ L ∈ badLines m s η, |L.1| + |L.2.1| ≤ badCoeffBound η := by
  have h1s : (1 : ℝ) / √5 ≤ 1 :=
    div_le_one_of_le₀ (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 5)).le (by positivity)
  have hinv : φ⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le
  have hpow (e c : ℤ) (he : e ≤ 4 * etaIndex η + c) :
      φ ^ e / √5 ≤ φ ^ (4 * etaIndex η + c) / √5 :=
    div_le_div_of_nonneg_right ((zpow_le_zpow_iff_right₀ Real.one_lt_goldenRatio).mpr he)
      (by positivity)
  have hnn : 0 ≤ φ ^ (4 * etaIndex η + 2) / √5 ∧ 0 ≤ φ ^ (4 * etaIndex η + 1) / √5 ∧
      0 ≤ φ / √5 := ⟨by positivity, by positivity, by positivity⟩
  refine ⟨by unfold badCoeffBound; linarith, fun L hL ↦ ?_⟩
  simp only [badLines, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, Finset.mem_range] at hL
  rcases hL with ((((h | h) | h) | h) | h) <;> unfold badCoeffBound
  · rcases h with rfl | rfl | rfl | rfl <;>
      simp only [abs_one, abs_zero, abs_neg, abs_of_pos (inv_pos.mpr Real.goldenRatio_pos)] <;>
      linarith
  · rcases h with ⟨_, _, rfl | rfl⟩ <;>
      simp only [abs_one, abs_of_pos (inv_pos.mpr Real.goldenRatio_pos)] <;> linarith
  · rcases h with ⟨_, _, _, _, rfl⟩; dsimp only
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hnn.2.2]; linarith
  · rcases h with ⟨r, _, _, _, _, _, rfl⟩; dsimp only
    have ha := (abs_sub (-1 / √5) (φ ^ (4 * r + 2) / √5)).trans_eq (by
      rw [neg_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    have hb := (abs_sub (φ / √5) (φ ^ (4 * r + 1) / √5)).trans_eq (by
      rw [abs_of_nonneg hnn.2.2, abs_of_nonneg (by positivity)])
    linarith [hpow (4 * r + 2) 2 (by omega), hpow (4 * r + 1) 1 (by omega)]
  · rcases h with ⟨r, _, _, _, _, _, rfl⟩; dsimp only
    have ha := (abs_add_le (-1 / √5) (φ ^ (4 * r) / √5)).trans_eq (by
      rw [neg_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    have hb := (abs_add_le (φ / √5) (φ ^ (4 * r - 1) / √5)).trans_eq (by
      rw [abs_of_nonneg hnn.2.2, abs_of_nonneg (by positivity)])
    linarith [hpow (4 * r) 2 (by omega), hpow (4 * r - 1) 1 (by omega)]
private lemma ivt_lt_iff_of_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) : f 1 < 0 ↔ f 0 < 0 := by
  constructor <;> intro h <;> by_contra hge <;> push Not at hge
  · have ⟨t, ht, h0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hf ⟨h.le, hge⟩
    exact hne t ht h0
  · have ⟨t, ht, h0⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf ⟨h.le, hge⟩
    exact hne t ht h0
private lemma abs_line_sub_ge {L : ℝ × ℝ × ℝ} {p q : ℝ × ℝ} {M r d δ : ℝ}
    (hL : |L.1| + |L.2.1| ≤ M) (hp : d ≤ |L.1 * p.1 + L.2.1 * p.2 - L.2.2|) (hM : 0 < M)
    (hq1 : |q.1 - p.1| ≤ r) (hq2 : |q.2 - p.2| ≤ r) (hr : r ≤ δ / M) :
    d - δ ≤ |L.1 * q.1 + L.2.1 * q.2 - L.2.2| := by
  have hdiff : |(L.1 * q.1 + L.2.1 * q.2 - L.2.2) - (L.1 * p.1 + L.2.1 * p.2 - L.2.2)| ≤ δ := by
    rw [show (L.1 * q.1 + L.2.1 * q.2 - L.2.2) - (L.1 * p.1 + L.2.1 * p.2 - L.2.2) =
      L.1 * (q.1 - p.1) + L.2.1 * (q.2 - p.2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]; refine (add_le_add (mul_le_mul_of_nonneg_left hq1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hq2 (abs_nonneg _))).trans ?_
    rw [← add_mul]; exact (mul_le_mul hL hr ((abs_nonneg _).trans hq1) hM.le).trans_eq
      (mul_div_cancel₀ δ hM.ne')
  linarith [(abs_sub_abs_le_abs_sub (L.1 * p.1 + L.2.1 * p.2 - L.2.2)
    (L.1 * q.1 + L.2.1 * q.2 - L.2.2)).trans_eq (abs_sub_comm _ _)]
private lemma mem_omegaSet_slice_ball_const {ℓ m : ℕ} {s η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ r₀ > 0, ∀ p ∈ goodCompact m s η δ, ∀ q ∈ Metric.ball p r₀,
      ((LLimit q).1 ≤ s ∧ q ∈ omegaSet ℓ m) ↔ ((LLimit p).1 ≤ s ∧ p ∈ omegaSet ℓ m) := by
  obtain ⟨hM2, hL_bd⟩ := badLines_coeff_bound m s η; have hM : 0 < badCoeffBound η := by linarith
  have hphi_lt := phi_zpow_etaIndex_lt hη
  let r₀ := min (δ / (2 * badCoeffBound η)) ((η - φ ^ (-4 * etaIndex η - 3)) / 4)
  refine ⟨r₀, lt_min (div_pos hδ (by positivity)) (by linarith), fun p hp q hq ↦ ?_⟩
  have hball : ∀ q' ∈ Metric.ball p r₀,
      q' ∈ TcalOpen ∧ φ ^ (-4 * etaIndex η - 3) < (LLimit q').1 ∧
      ∀ L ∈ badLines m s η, δ / 2 ≤ |L.1 * q'.1 + L.2.1 * q'.2 - L.2.2| := fun q' hq' ↦ by
    have hdist : max |q'.1 - p.1| |q'.2 - p.2| < r₀ := by
      simpa [Prod.dist_eq, Real.dist_eq] using hq'
    have hq1 := (le_max_left _ _).trans_lt hdist; have hq2 := (le_max_right _ _).trans_lt hdist
    have hr4 : r₀ ≤ δ / 4 := (min_le_left _ _).trans
      (div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith))
    have hc := mem_TcalOpen_iff_coords.mp (mem_TcalOpen_of_good hδ hp)
    have hb := bdy_mem_badLines m s η
    have hx0 : δ ≤ p.1 := by simpa [abs_of_pos hc.1] using hp.2.2 _ hb.1
    have hxy0 : δ ≤ p.2 - p.1 := (hp.2.2 _ hb.2.1).trans_eq (by
      dsimp; rw [show 1 * p.1 + -1 * p.2 - 0 = -(p.2 - p.1) by ring, abs_neg,
        abs_of_pos (sub_pos.mpr hc.2.1)])
    have hy0 : δ ≤ 1 - p.2 := by
      simpa [abs_sub_comm p.2 1, abs_of_pos (sub_pos.mpr hc.2.2)] using hp.2.2 _ hb.2.2.1
    have hdiff : |(LLimit q').1 - (LLimit p).1| ≤ (η - φ ^ (-4 * etaIndex η - 3)) / 2 := by
      rw [LLimit_def, LLimit_def, show q'.1 + φ⁻¹ * q'.2 - (p.1 + φ⁻¹ * p.2) =
        (q'.1 - p.1) + φ⁻¹ * (q'.2 - p.2) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (inv_pos.mpr Real.goldenRatio_pos)]
      linarith [hq1.le, hq2.le, mul_le_mul_of_nonneg_right
        (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le (abs_nonneg (q'.2 - p.2)),
        (min_le_right _ _ : r₀ ≤ (η - φ ^ (-4 * etaIndex η - 3)) / 4)]
    exact ⟨mem_TcalOpen_iff_coords.mpr ⟨by linarith [(abs_lt.mp hq1).1],
      by linarith [(abs_lt.mp hq1).2, (abs_lt.mp hq2).1], by linarith [(abs_lt.mp hq2).2]⟩,
      by linarith [hp.2.1, (abs_le.mp hdiff).1], fun L hL ↦
        (by linarith : δ / 2 ≤ δ - δ / 2).trans (abs_line_sub_ge (hL_bd L hL) (hp.2.2 L hL) hM
          hq1.le hq2.le ((min_le_left _ _).trans_eq (by ring)))⟩
  let seg : ℝ → ℝ × ℝ := fun t ↦ ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)
  have ⟨hseg0, hseg1⟩ : seg 0 = p ∧ seg 1 = q := by constructor <;> ext <;> simp [seg]
  have hseg_prop (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hball (seg t) <| by
    simpa [Metric.mem_ball, Prod.dist_eq, seg, Real.dist_eq, show ∀ a b : ℝ,
      (1 - t) * a + t * b - a = t * (b - a) by intros; ring, abs_mul, abs_of_nonneg ht.1,
      mul_max_of_nonneg _ _ ht.1] using (mul_le_mul_of_nonneg_right ht.2
        (le_max_of_le_left (abs_nonneg (q.1 - p.1)))).trans_lt
        (by simpa [Prod.dist_eq, Real.dist_eq] using hq)
  have hc_seg : Continuous (fun t ↦ LLimit (seg t)) := continuous_LLimit.comp (by fun_prop)
  have hne_s : ∀ t ∈ Icc (0 : ℝ) 1, (LLimit (seg t)).1 - s ≠ 0 := fun t ht h0 ↦ by
    have hline := (hseg_prop t ht).2.2 _ (bdy_mem_badLines m s η).2.2.2; rw [LLimit_def] at h0
    dsimp only at h0 hline; rw [one_mul, sub_eq_zero.mp h0, sub_self, abs_zero] at hline; linarith
  have h_u_iff : (LLimit q).1 ≤ s ↔ (LLimit p).1 ≤ s := by
    have hpne : (LLimit p).1 ≠ s := fun he ↦ hne_s 0 ⟨le_rfl, zero_le_one⟩ (by simp [hseg0, he])
    have hqne : (LLimit q).1 ≠ s := fun he ↦ hne_s 1 ⟨zero_le_one, le_rfl⟩ (by simp [hseg1, he])
    simpa [hseg0, hseg1, sub_lt_zero, hpne.le_iff_lt, hqne.le_iff_lt] using ivt_lt_iff_of_ne_zero
      ((continuous_fst.comp hc_seg).sub continuous_const).continuousOn hne_s
  have hq_open := (hseg_prop 1 ⟨zero_le_one, le_rfl⟩).1; rw [hseg1] at hq_open
  have h_rot_iff (h : ℕ) (hh : h ≤ m) : (LLimit q).2 ∈ rotInterval h (thetaFn (LLimit q).1) ↔
      (LLimit p).2 ∈ rotInterval h (thetaFn (LLimit p).1) := by
    have hz_p := z_mem_Ioo_of_TcalOpen (mem_TcalOpen_of_good hδ hp)
    have hz_q := z_mem_Ioo_of_TcalOpen hq_open; rw [mem_rotInterval_iff, mem_rotInterval_iff]
    simp only [mem_Ico, hz_p.1.le, hz_p.2, hz_q.1.le, hz_q.2, and_self, true_and]
    simpa [hseg0, hseg1, sub_lt_zero] using ivt_lt_iff_of_ne_zero (fun t ht ↦ by
      have hp' := hseg_prop t ht
      exact (((continuousAt_fract fun hk ↦ by
        dsimp at hk; exact (fract_avoid_of_bounds (half_pos hδ) hp'.1 hp'.2.1 hp'.2.2 hh).1
          (by rw [hk, Int.fract_intCast])).comp (x := t)
        ((continuous_snd.comp hc_seg).add continuous_const).continuousAt).sub
        ((thetaFn_continuousOn.continuousAt (isOpen_Ioi.mem_nhds
          ((mem_TcalOpen_iff_verticalSection _).mp hp'.1).1)).comp (x := t)
          (continuous_fst.comp hc_seg).continuousAt)).continuousWithinAt) fun t ht h0 ↦
      (fract_avoid_of_bounds (half_pos hδ) (hseg_prop t ht).1 (hseg_prop t ht).2.1
        (hseg_prop t ht).2.2 hh).2 (sub_eq_zero.mp h0)
  refine and_congr h_u_iff <| by
    classical
    rw [mem_omegaSet_iff, mem_omegaSet_iff, mem_phaseEvent_iff, mem_phaseEvent_iff]
    simp only [hq_open, mem_TcalOpen_of_good hδ hp, true_and, h_rot_iff 0 (Nat.zero_le m),
      h_rot_iff m le_rfl]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ Eq.to_iff <| congrArg (· = ℓ + 1)
      (Finset.sum_congr rfl fun h hh ↦ by
        rw [indicator_apply, indicator_apply]
        exact if_congr (h_rot_iff h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))) rfl rfl)
private lemma canonical_pair_eq {a b t : ℕ} (ht : 2 ≤ t) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Nat.fib t) : let n := a * Nat.fib t + b * Nat.fib (t - 1)
    a = canonicalA n ∧ b = canonicalB n ∧ t = canonicalIndex n := by
  intro n; have hn2 := ((mem_canonicalSet_iff ht).mp (by
    rw [canonicalSet_def]; exact ⟨a, b, ha, hab, hb, rfl⟩ : n ∈ canonicalSet t)).1
  obtain ⟨_, _, huniq⟩ := existsUnique_canonicalRep hn2; have hs := canonicalRep_spec hn2
  have heq := (huniq (a, b, t) ⟨ht, ha, hab, hb, rfl⟩).trans (huniq (canonicalA n, canonicalB n,
    canonicalIndex n) ⟨two_le_canonicalIndex hn2, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩).symm
  exact ⟨congrArg Prod.fst heq, congrArg (fun x ↦ x.2.1) heq, congrArg (fun x ↦ x.2.2) heq⟩
private lemma layer_good_equiv_core (evenP : Bool) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    {s η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, let t := if evenP then 2 * k else 2 * k + 1
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ Nat.fib t →
        let p : ℝ × ℝ := ((a : ℝ) / Nat.fib t, (b : ℝ) / Nat.fib t)
        p ∈ goodCompact m s η δ → let n := a * Nat.fib t + b * Nat.fib (t - 1)
          ((n : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2 ∧ layerPred evenP ℓ m n) ↔
            ((LLimit p).1 ≤ s ∧ p ∈ omegaSet ℓ m) := by
  classical
  by_contra hnot; have hfreq := not_eventually.mp hnot
  simp only [not_forall, exists_prop] at hfreq
  obtain ⟨σ, hσ_mono, hσ⟩ := extraction_of_frequently_atTop hfreq
  choose a b ha hab hb hpGood hbad using hσ
  obtain ⟨p₀, hp₀, τ, hτ_mono, hp_lim⟩ := (isCompact_goodCompact m s η δ).tendsto_subseq hpGood
  let t' := fun i ↦ if evenP then 2 * σ (τ i) else 2 * σ (τ i) + 1
  let p' : ℕ → ℝ × ℝ := fun i ↦ ((a (τ i) : ℝ) / Nat.fib (t' i), (b (τ i) : ℝ) / Nat.fib (t' i))
  let n' := fun i ↦ a (τ i) * Nat.fib (t' i) + b (τ i) * Nat.fib (t' i - 1)
  have ht'_top : Tendsto t' atTop atTop :=
    (tendsto_parity_atTop evenP).comp (hσ_mono.tendsto_atTop.comp hτ_mono.tendsto_atTop)
  have ht'_ge2 := ht'_top.eventually_ge_atTop 2
  have hL_eval : ∀ᶠ i in atTop, LApprox (t' i) (p' i) =
      ((n' i : ℝ) / (Nat.fib (t' i) : ℝ) ^ 2, eSeq (t' i) (n' i)) := ht'_ge2.mono fun i hti ↦ by
    have hn2 := ((mem_canonicalSet_iff hti).mp (by
      rw [canonicalSet_def]
      exact ⟨a (τ i), b (τ i), ha (τ i), hab (τ i), hb (τ i), rfl⟩ : n' i ∈ canonicalSet _)).1
    obtain ⟨hA, hB, hT⟩ := canonical_pair_eq hti (ha (τ i)) (hab (τ i)) (hb (τ i))
    have hcand := LApprox_cand (show 1 ≤ t' i by omega) (n' i)
    rwa [← (congrArg (Nat.cast : ℕ → ℤ) hA).trans ((canonicalA_eq_aCand hn2).trans
      (congrArg (fun k ↦ aCand k (n' i)) hT.symm)), ← (congrArg (Nat.cast : ℕ → ℤ) hB).trans
      ((canonicalB_eq_bCand hn2).trans (congrArg (fun k ↦ bCand k (n' i)) hT.symm))] at hcand
  have hscale : Tendsto (fun i ↦ (n' i : ℝ) / (Nat.fib (t' i) : ℝ) ^ 2) atTop (𝓝 (LLimit p₀).1) :=
    (continuous_fst.continuousAt.tendsto.comp (tendsto_LApprox ht'_top hp_lim)).congr'
      (hL_eval.mono fun _ hi ↦ congrArg Prod.fst hi)
  have hphase_e : Tendsto (fun i ↦ eSeq (t' i) (n' i)) atTop (𝓝 (LLimit p₀).2) :=
    (continuous_snd.continuousAt.tendsto.comp (tendsto_LApprox ht'_top hp_lim)).congr'
      (hL_eval.mono fun _ hi ↦ congrArg Prod.snd hi)
  have hu_pos : 0 < (LLimit p₀).1 := lt_of_lt_of_le hη hp₀.2.1
  have hn_top := tendsto_nat_of_div_fib_sq ht'_top hu_pos hscale
  have hn_ge2 : ∀ᶠ i in atTop, 2 ≤ n' i :=
    (hn_top.eventually_ge_atTop 2).mono fun _ h ↦ by exact_mod_cast h
  have h_le_iff :
      ∀ᶠ i in atTop, ((n' i : ℝ) ≤ s * (Nat.fib (t' i) : ℝ) ^ 2) ↔ ((LLimit p₀).1 ≤ s) := by
    have hF_pos : ∀ᶠ i in atTop, (0 : ℝ) < (Nat.fib (t' i) : ℝ) ^ 2 :=
      ht'_ge2.mono fun i hti ↦ by have := Nat.fib_pos.mpr (by omega : 0 < t' i); positivity
    rcases lt_or_gt_of_ne (u_ne_s_of_good hδ hp₀) with hlt | hgt <;> filter_upwards [hF_pos,
        hscale.eventually (by first | exact gt_mem_nhds hlt | exact lt_mem_nhds hgt)] with _ hFp h
    · exact ⟨fun _ ↦ hlt.le, fun _ ↦ (div_le_iff₀ hFp).mp h.le⟩
    · exact ⟨fun hle ↦ absurd ((div_le_iff₀ hFp).mpr hle) (not_le_of_gt h),
        fun hle ↦ absurd hle (not_le_of_gt hgt)⟩
  have h_all_h : ∀ᶠ i in atTop, ∀ h ≤ m,
      (if evenP then n' i + h ∈ downSet else h + 2 ≤ n' i ∧ n' i - h ∈ upSet) ↔
        Int.fract ((LLimit p₀).2 + (h : ℝ) * φ⁻¹) < thetaFn (LLimit p₀).1 := by
    refine ((eventually_all_finset (Finset.range (m + 1))).mpr fun h hh ↦ ?_).mono
      fun i hi h hh ↦ hi h (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))
    have hav := fract_avoid_of_bounds hδ (mem_TcalOpen_of_good hδ hp₀)
      ((phi_zpow_etaIndex_lt hη).trans_le hp₀.2.1) hp₀.2.2
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))
    cases evenP
    · have hodd : ∀ i, Odd (t' i) := fun i ↦ ⟨σ (τ i), by dsimp [t']⟩
      filter_upwards [layer_coding_odd_sub_nat h ht'_top hodd hn_ge2 hu_pos hscale
        (hphase_e.congr' (hn_ge2.mono fun i hni ↦ eSeq_odd (hodd i) (by omega)))
        hav.1 hav.2] with i ⟨h1, h2⟩
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        ⟨fun ⟨_, hu⟩ ↦ h2.mp hu, fun hr ↦ ⟨h1, h2.mpr hr⟩⟩
    · have heven : ∀ i, Even (t' i) := fun i ↦ ⟨σ (τ i), by dsimp [t']; ring⟩
      simpa only [↓reduceIte] using layer_coding_even_nat h ht'_top heven hn_ge2 hu_pos hscale
        (hphase_e.congr fun i ↦ eSeq_even (heven i) (n' i)) hav.1 hav.2
  obtain ⟨r₀, hr₀, hball⟩ := mem_omegaSet_slice_ball_const (ℓ := ℓ) (m := m) (s := s) hη hδ
  obtain ⟨i, hi_le, hi_h, hi_ball, hi_gm⟩ := (h_le_iff.and (h_all_h.and
    ((hp_lim.eventually (Metric.ball_mem_nhds p₀ hr₀)).and
      ((hn_top.eventually_ge_atTop (m + 2 : ℕ)).mono fun _ h ↦ by exact_mod_cast h)))).exists
  have h_occ_iff : layerPred evenP ℓ m (n' i) ↔ p₀ ∈ omegaSet ℓ m := by
    have hp₀Open := mem_TcalOpen_of_good hδ hp₀; have hz_p0 := z_mem_Ioo_of_TcalOpen hp₀Open
    have hsum_ncard (a0 : ℕ) (E : Set ℕ) (g : ℕ → ℕ) (hg_le : ∀ h ≤ m, g h ≤ m)
        (hg_inv : ∀ h ≤ m, g (g h) = h) (hE : ∀ h ≤ m, a0 + h ∈ E ↔
          Int.fract ((LLimit p₀).2 + (g h : ℝ) * φ⁻¹) < thetaFn (LLimit p₀).1) :
        (E ∩ Icc a0 (a0 + m)).ncard = ∑ h ∈ Finset.range (m + 1),
          (rotInterval h (thetaFn (LLimit p₀).1)).indicator (fun _ ↦ (1 : ℕ)) (LLimit p₀).2 := by
      let F2 := (Finset.range (m + 1)).filter fun h ↦
        (LLimit p₀).2 ∈ rotInterval h (thetaFn (LLimit p₀).1)
      have hset : E ∩ Icc a0 (a0 + m) = (F2.image (fun h ↦ a0 + g h) : Set ℕ) := by
        ext x; simp only [mem_inter_iff, mem_Icc, Finset.mem_coe, Finset.mem_image,
          Finset.mem_filter, Finset.mem_range, F2, mem_rotInterval_iff, mem_Ico, hz_p0.1.le,
          hz_p0.2, true_and]
        exact ⟨fun ⟨hxE, hlo, _⟩ ↦ ⟨g (x - a0), ⟨Nat.lt_succ_of_le (hg_le _ (by omega)),
            (hE (x - a0) (by omega)).mp (by rwa [Nat.add_sub_cancel' hlo])⟩,
            by rw [hg_inv (x - a0) (by omega), Nat.add_sub_cancel' hlo]⟩,
          fun ⟨h, ⟨hh, _⟩, heq⟩ ↦ by subst heq; exact ⟨(hE _ (hg_le _ (by omega))).mpr
            (by rwa [hg_inv _ (by omega)]), by omega, by linarith [hg_le h (by omega : h ≤ m)]⟩⟩
      rw [hset, ncard_coe_finset, Finset.card_image_of_injOn fun h₁ hh₁ h₂ hh₂ heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, F2] at hh₁ hh₂
        rw [← hg_inv h₁ (by omega), ← hg_inv h₂ (by omega), Nat.add_left_cancel heq],
        Finset.card_filter]; simp only [indicator_apply]
    rw [mem_omegaSet_iff, mem_phaseEvent_iff, and_iff_right hp₀Open]
    simp only [mem_rotInterval_iff, mem_Ico, hz_p0.1.le, hz_p0.2, and_self, true_and]
    cases evenP
    · have hmn : m ≤ n' i := by omega
      have hup (h : ℕ) (hh : h ≤ m) : n' i - h ∈ upSet ↔
          Int.fract ((LLimit p₀).2 + (h : ℝ) * φ⁻¹) < thetaFn (LLimit p₀).1 := by
        simpa [Bool.false_eq_true, show h + 2 ≤ n' i by omega] using hi_h h hh
      simp only [layerPred, Bool.false_eq_true, ↓reduceIte, hmn, true_and,
        mem_upOccurrences_iff hℓ hm]
      have hcard := hsum_ncard (n' i - m) upSet (fun h ↦ m - h) (fun _ _ ↦ by omega)
        (fun _ _ ↦ by omega) fun h hh ↦ by
          rw [show n' i - m + h = n' i - (m - h) by omega]; exact hup (m - h) (by omega)
      rw [Nat.sub_add_cancel hmn] at hcard; rw [Nat.sub_add_cancel hmn, hup m le_rfl, hcard,
        show n' i ∈ upSet ↔ Int.fract ((LLimit p₀).2 + ((0 : ℕ) : ℝ) * φ⁻¹) <
          thetaFn (LLimit p₀).1 by simpa using hup 0 (Nat.zero_le m)]; tauto
    · simp only [layerPred, ↓reduceIte, mem_downOccurrences_iff hℓ hm]
      have hdn (h : ℕ) (hh : h ≤ m) : n' i + h ∈ downSet ↔
          Int.fract ((LLimit p₀).2 + (h : ℝ) * φ⁻¹) < thetaFn (LLimit p₀).1 := by
        simpa using hi_h h hh
      rw [hsum_ncard (n' i) downSet id (fun _ hh ↦ hh) (fun _ _ ↦ rfl) hdn, hdn m le_rfl,
        show n' i ∈ downSet ↔ Int.fract ((LLimit p₀).2 + ((0 : ℕ) : ℝ) * φ⁻¹) <
          thetaFn (LLimit p₀).1 by simpa using hdn 0 (Nat.zero_le m)]
  exact hbad (τ i) ((and_congr hi_le h_occ_iff).trans (hball p₀ hp₀ (p' i) hi_ball).symm)
theorem even_layer_good_equiv {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) {s η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) : ∀ᶠ k in atTop, ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ Nat.fib (2 * k) →
      let p : ℝ × ℝ := ((a : ℝ) / Nat.fib (2 * k), (b : ℝ) / Nat.fib (2 * k))
      p ∈ goodCompact m s η δ → let n := a * Nat.fib (2 * k) + b * Nat.fib (2 * k - 1)
        ((n : ℝ) ≤ s * (Nat.fib (2 * k) : ℝ) ^ 2 ∧ n ∈ downOccurrences ℓ m) ↔
          ((LLimit p).1 ≤ s ∧ p ∈ omegaSet ℓ m) := by
  simpa [layerPred] using layer_good_equiv_core true hℓ hm hη hδ
theorem odd_layer_good_equiv {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) {s η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) : ∀ᶠ k in atTop, ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ Nat.fib (2 * k + 1) →
      let p : ℝ × ℝ := ((a : ℝ) / Nat.fib (2 * k + 1), (b : ℝ) / Nat.fib (2 * k + 1))
      p ∈ goodCompact m s η δ → let n := a * Nat.fib (2 * k + 1) + b * Nat.fib (2 * k)
        ((n : ℝ) ≤ s * (Nat.fib (2 * k + 1) : ℝ) ^ 2 ∧ m ≤ n ∧ n - m ∈ upOccurrences ℓ m) ↔
          ((LLimit p).1 ≤ s ∧ p ∈ omegaSet ℓ m) := by
  simpa [layerPred] using layer_good_equiv_core false hℓ hm hη hδ
end GoodCompact
/-! ### 4. Grid-area comparison, pointwise convergence, and uniform convergence -/
section Convergence
private noncomputable def gridPt (N : ℕ) (ij : ℕ × ℕ) : ℝ × ℝ := ((ij.1 : ℝ) / N, (ij.2 : ℝ) / N)
private def gridNat (t : ℕ) (ij : ℕ × ℕ) : ℕ := ij.1 * Nat.fib t + ij.2 * Nat.fib (t - 1)
private noncomputable def unitCell (N : ℕ) (ij : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Ioc (((ij.1 : ℝ) - 1) / N) ((ij.1 : ℝ) / N) ×ˢ Ioc (((ij.2 : ℝ) - 1) / N) ((ij.2 : ℝ) / N)
private noncomputable def sliceA (ℓ m : ℕ) (s : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ omegaSet ℓ m | (LLimit p).1 ≤ s}
private lemma volume_biUnion_unitCell {N : ℕ} (hN : 1 ≤ N) (F : Finset (ℕ × ℕ)) :
    volume (⋃ ij ∈ F, unitCell N ij) = ENNReal.ofReal ((F.card : ℝ) / (N : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hIoc {a b : ℕ} (_ : a ≠ b) : Disjoint (Ioc (((a : ℝ) - 1) / N) ((a : ℝ) / N))
      (Ioc (((b : ℝ) - 1) / N) ((b : ℝ) / N)) := by
    rw [disjoint_left]; rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
    have hle (u v : ℕ) (hu : ((u : ℝ) - 1) / N < x) (hv : x ≤ (v : ℝ) / N) :
        (u : ℤ) < (v : ℤ) + 1 := Int.cast_lt (R := ℝ).mp (by
      push_cast; linarith [(div_lt_div_iff_of_pos_right hNpos).mp (hu.trans_le hv)])
    have := hle a b h1 h4; have := hle b a h3 h2; omega
  have hvol (ij : ℕ × ℕ) : volume (unitCell N ij) = ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
    rw [unitCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) hNpos.le))]
    congr 1; field_simp [hNpos.ne']; ring
  rw [measure_biUnion_finset (fun ⟨i₁, _⟩ _ ⟨i₂, _⟩ _ hne ↦ by
    simp only [Function.onFun, unitCell]; rcases ne_or_eq i₁ i₂ with hi | rfl
    · exact (hIoc hi).set_prod_left _ _
    · exact (hIoc fun hj ↦ hne (Prod.ext rfl hj)).set_prod_right _ _)
    fun _ _ ↦ by rw [unitCell]; exact measurableSet_Ioc.prod measurableSet_Ioc]
  simp only [hvol, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
private lemma dist_le_of_mem_unitCell {N : ℕ} (hN : 1 ≤ N) {ij : ℕ × ℕ} {q : ℝ × ℝ}
    (hq : q ∈ unitCell N ij) : dist q (gridPt N ij) ≤ 1 / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [unitCell, mem_prod, mem_Ioc, mem_Ioc] at hq; rw [Prod.dist_eq, gridPt]
  refine max_le ?_ ?_ <;> (rw [Real.dist_eq, abs_le]; constructor) <;>
    linarith [sub_div (ij.1 : ℝ) 1 N, sub_div (ij.2 : ℝ) 1 N, div_pos (zero_lt_one' ℝ) hNpos]
private lemma layerCount_eq_card_grid (evenP : Bool) {ℓ m t : ℕ} (ht : 2 ≤ t) (s : ℝ) :
    layerCount evenP ℓ m t s = by classical exact
      ((Finset.Icc 1 (Nat.fib t) ×ˢ Finset.Icc 1 (Nat.fib t)).filter fun ij : ℕ × ℕ ↦
        ij.1 ≤ ij.2 ∧ (gridNat t ij : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2 ∧
          layerPred evenP ℓ m (gridNat t ij)).card := by
  classical
  let F := (Finset.Icc 1 (Nat.fib t) ×ˢ Finset.Icc 1 (Nat.fib t)).filter fun ij : ℕ × ℕ ↦
    ij.1 ≤ ij.2 ∧ (gridNat t ij : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2 ∧
      layerPred evenP ℓ m (gridNat t ij)
  have hset : canonicalSet t ∩ {n : ℕ | (n : ℝ) ≤ s * (Nat.fib t : ℝ) ^ 2} ∩
      {n : ℕ | layerPred evenP ℓ m n} = (F.image (gridNat t) : Set ℕ) := by
    ext n; simp only [mem_inter_iff, mem_ofPred_eq, canonicalSet_def, Finset.mem_coe,
      Finset.mem_image]
    refine ⟨fun ⟨⟨⟨a, b, ha, hab, hb, heq⟩, hle⟩, hP⟩ ↦ ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, hab.trans hb⟩, Finset.mem_Icc.mpr
          ⟨ha.trans hab, hb⟩⟩, hab, by dsimp [gridNat]; rw [← heq]; exact ⟨hle, hP⟩⟩, heq.symm⟩,
      fun ⟨⟨a, b⟩, hij, heq⟩ ↦ ?_⟩
    rcases Finset.mem_filter.mp hij with ⟨hij', hab, hle, hP⟩
    rcases Finset.mem_product.mp hij' with ⟨ha', hb'⟩
    dsimp only [gridNat] at heq hle hP; rw [heq] at hle hP
    exact ⟨⟨⟨a, b, (Finset.mem_Icc.mp ha').1, hab, (Finset.mem_Icc.mp hb').2, heq.symm⟩, hle⟩, hP⟩
  have hinj : InjOn (gridNat t) (F : Set (ℕ × ℕ)) := fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, F] at h₁ h₂
    have c1 := canonical_pair_eq ht h₁.1.1.1 h₁.2.1 h₁.1.2.2
    have c2 := canonical_pair_eq ht h₂.1.1.1 h₂.2.1 h₂.1.2.2
    dsimp only [gridNat] at heq; rw [heq] at c1
    exact Prod.ext (c1.1.trans c2.1.symm) (c1.2.1.trans c2.2.1.symm)
  rw [layerCount, hset, ncard_coe_finset, Finset.card_image_of_injOn hinj]
private lemma volume_sliceA (ℓ m : ℕ) (s : ℝ) :
    volume (sliceA ℓ m s) = ENNReal.ofReal (layerVolume ℓ m s) := by
  have hsub : sliceA ℓ m s ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun _ hp ↦ by
    have hc := mem_TcalOpen_iff_coords.mp (omegaSet_subset_TcalOpen ℓ m hp.1)
    exact ⟨⟨hc.1, hc.2.1.trans hc.2.2⟩, ⟨hc.1.trans hc.2.1, hc.2.2⟩⟩
  rw [layerVolume_def]; exact (ENNReal.ofReal_toReal ((measure_mono hsub).trans_lt (by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; norm_num)).ne).symm
private lemma grid_bad_bound {m t : ℕ} {s η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (ht : 2 ≤ t) :
    by classical exact
    (((Finset.Icc 1 (Nat.fib t) ×ˢ Finset.Icc 1 (Nat.fib t)).filter fun ij : ℕ × ℕ ↦
        ij.1 ≤ ij.2 ∧ gridPt (Nat.fib t) ij ∉ goodCompact m s η δ).card : ℝ) ≤
      (φ * η * (Nat.fib t : ℝ) + 1) ^ 2 + ∑ L ∈ badLines m s η,
        ((2 * δ / max |L.1| |L.2.1|) * (Nat.fib t : ℝ) ^ 2 + (Nat.fib t : ℝ)) := by
  classical
  let N := Nat.fib t; have hN : 1 ≤ N := Nat.fib_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  let G := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  have hsub : (G.filter fun ij : ℕ × ℕ ↦ ij.1 ≤ ij.2 ∧ gridPt N ij ∉ goodCompact m s η δ) ⊆
      (G.filter fun ij : ℕ × ℕ ↦ 0 ≤ (gridPt N ij).1 ∧ (gridPt N ij).1 ≤ (gridPt N ij).2 ∧
        (gridPt N ij).2 ≤ 1 ∧ (LLimit (gridPt N ij)).1 < η) ∪ (badLines m s η).biUnion fun L ↦
        G.filter fun ij : ℕ × ℕ ↦
          |L.1 * ((ij.1 : ℝ) / N) + L.2.1 * ((ij.2 : ℝ) / N) - L.2.2| ≤ δ := by
    rintro ⟨i, j⟩ hij; rw [Finset.mem_filter] at hij
    have hc : 0 ≤ (gridPt N (i, j)).1 ∧ (gridPt N (i, j)).1 ≤ (gridPt N (i, j)).2 ∧
        (gridPt N (i, j)).2 ≤ 1 := ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
      div_le_div_of_nonneg_right (by exact_mod_cast hij.2.1) hNpos.le, (div_le_one hNpos).mpr
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_product.mp hij.1).2).2)⟩
    exact (not_mem_goodCompact (mem_Tcal_iff_coords.mpr hc) hij.2.2).elim
      (fun hu ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hij.1, hc.1, hc.2.1, hc.2.2, hu⟩))
      fun ⟨L, hL, hLlt⟩ ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_filter.mpr ⟨hij.1, hLlt.le⟩⟩)
  refine (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _)))).trans ?_
  push_cast; exact add_le_add (card_grid_corner_le hη hN)
    (Finset.sum_le_sum fun L hL ↦ card_grid_lineStrip_le (badLines_nondeg hL) hδ.le hN)
private lemma gridPt_mem_good_of_ceil {m : ℕ} {s η δ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {x y : ℝ} (hqc : 0 < x ∧ x < y ∧ y < 1) (hqG : (x, y) ∈ goodCompact m s η (2 * δ))
    (hdk : 1 / (N : ℝ) < δ / badCoeffBound η)
    (hL_bd : ∀ L ∈ badLines m s η, |L.1| + |L.2.1| ≤ badCoeffBound η) (hM : 0 < badCoeffBound η) :
    let i := ⌈(N : ℝ) * x⌉₊; let j := ⌈(N : ℝ) * y⌉₊
    i ≤ j ∧ j ≤ N ∧ (x, y) ∈ unitCell N (i, j) ∧ gridPt N (i, j) ∈ goodCompact m s η δ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hc_mem (z : ℝ) (hz : 0 < z) :
      z ∈ Ioc (((⌈(N : ℝ) * z⌉₊ : ℝ) - 1) / N) ((⌈(N : ℝ) * z⌉₊ : ℝ) / N) := by
    have h1 : ((⌈(N : ℝ) * z⌉₊ - 1 : ℕ) : ℝ) < (N : ℝ) * z :=
      Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr (mul_pos hNpos hz)) zero_lt_one)
    rw [Nat.cast_sub (Nat.ceil_pos.mpr (mul_pos hNpos hz)), Nat.cast_one] at h1
    exact ⟨(div_lt_iff₀ hNpos).mpr (mul_comm z N ▸ h1),
      (le_div_iff₀ hNpos).mpr (mul_comm z N ▸ Nat.le_ceil _)⟩
  let i : ℕ := ⌈(N : ℝ) * x⌉₊; let j : ℕ := ⌈(N : ℝ) * y⌉₊
  have hij : i ≤ j := Nat.ceil_mono (mul_le_mul_of_nonneg_left hqc.2.1.le hNpos.le)
  have hjN : j ≤ N :=
    Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left hqc.2.2.le hNpos.le)
  have hcell : (x, y) ∈ unitCell N (i, j) := ⟨hc_mem x hqc.1, hc_mem y (hqc.1.trans hqc.2.1)⟩
  have hd := dist_le_of_mem_unitCell hN hcell; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
  refine ⟨hij, hjN, hcell, mem_Tcal_iff_coords.mpr ⟨(hqc.1.trans_le (mem_Ioc.mp hcell.1).2).le,
      div_le_div_of_nonneg_right (by exact_mod_cast hij) hNpos.le, (div_le_one hNpos).mpr
      (by exact_mod_cast hjN)⟩, hqG.2.1.trans (by
        rw [LLimit_def, LLimit_def]; exact add_le_add (mem_Ioc.mp hcell.1).2
          (mul_le_mul_of_nonneg_left (mem_Ioc.mp hcell.2).2 (by positivity))), fun L hL ↦
    (by ring : δ = 2 * δ - δ) ▸ abs_line_sub_ge (hL_bd L hL) (hqG.2.2 L hL) hM
      (by rw [abs_sub_comm]; exact (le_max_left _ _).trans hd)
      (by rw [abs_sub_comm]; exact (le_max_right _ _).trans hd) hdk.le⟩
private lemma grid_approx_bounds (evenP : Bool) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    {s η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) : ∀ᶠ k in atTop,
      let t := if evenP then 2 * k else 2 * k + 1; let N := Nat.fib t
      let Cbad := (φ * η) ^ 2 + 2 * (φ * η) / N + 1 / (N : ℝ) ^ 2 +
        ∑ L ∈ badLines m s η, ((2 * δ / max |L.1| |L.2.1|) + 1 / (N : ℝ))
      let Vbad := (φ * η) ^ 2 + ∑ L ∈ badLines m s η, (4 * δ / max |L.1| |L.2.1|)
      (layerCount evenP ℓ m t s : ℝ) / (N : ℝ) ^ 2 ≤ layerVolume ℓ m s + Cbad ∧
        layerVolume ℓ m s - Vbad ≤ (layerCount evenP ℓ m t s : ℝ) / (N : ℝ) ^ 2 := by
  classical
  obtain ⟨r₀, hr₀, hball⟩ := mem_omegaSet_slice_ball_const (ℓ := ℓ) (m := m) (s := s) hη hδ
  obtain ⟨_, hL_bd⟩ := badLines_coeff_bound m s η; have hM : 0 < badCoeffBound η := by linarith
  have ht_top := tendsto_parity_atTop evenP; have hF_top := tendsto_fib_real_atTop.comp ht_top
  filter_upwards [layer_good_equiv_core evenP hℓ hm (s := s) hη hδ, ht_top.eventually_ge_atTop 2,
    (tendsto_const_nhds.div_atTop hF_top).eventually (gt_mem_nhds hr₀),
    (tendsto_const_nhds.div_atTop hF_top).eventually (gt_mem_nhds (div_pos hδ hM))] with
    k hequiv htk hr0k hdk
  set t := if evenP then 2 * k else 2 * k + 1; set N := Nat.fib t
  have hN : 1 ≤ N := Nat.fib_pos.mpr (by omega); have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  let G := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  let G_count := G.filter fun ij : ℕ × ℕ ↦
    ij.1 ≤ ij.2 ∧ (gridNat t ij : ℝ) ≤ s * (N : ℝ) ^ 2 ∧ layerPred evenP ℓ m (gridNat t ij)
  let G_good := G.filter fun ij : ℕ × ℕ ↦
    ij.1 ≤ ij.2 ∧ gridPt N ij ∈ goodCompact m s η δ ∧ gridPt N ij ∈ sliceA ℓ m s
  have h_eq_good : ∀ ij ∈ G, ij.1 ≤ ij.2 → gridPt N ij ∈ goodCompact m s η δ →
      (ij ∈ G_count ↔ ij ∈ G_good) := fun ⟨i, j⟩ hij hij_le hpG ↦ by
    have hiff := hequiv i j (Finset.mem_Icc.mp (Finset.mem_product.mp hij).1).1 hij_le
      (Finset.mem_Icc.mp (Finset.mem_product.mp hij).2).2 hpG
    dsimp only [gridNat, gridPt] at hiff ⊢; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [hij, hij_le, hpG, sliceA, mem_ofPred_eq, true_and]; exact hiff.trans and_comm
  have hvol_U := volume_biUnion_unitCell hN G_good
  have h_good_le : (G_good.card : ℝ) / (N : ℝ) ^ 2 ≤ layerVolume ℓ m s :=
    (ENNReal.ofReal_le_ofReal_iff (layerVolume_nonneg ℓ m s)).mp (hvol_U ▸ volume_sliceA ℓ m s ▸
      measure_mono fun q hq ↦ by
        rcases mem_iUnion₂.mp hq with ⟨ij, hij, hqcell⟩; have h' := (Finset.mem_filter.mp hij).2
        exact ((hball _ h'.2.1 q ((dist_le_of_mem_unitCell hN hqcell).trans_lt hr0k)).mpr
          ⟨h'.2.2.2, h'.2.2.1⟩).symm)
  have hfnn : ∀ L ∈ badLines m s η, 0 ≤ 4 * δ / max |L.1| |L.2.1| := fun _ _ ↦ by positivity
  have hVnn : 0 ≤ (φ * η) ^ 2 + ∑ L ∈ badLines m s η, (4 * δ / max |L.1| |L.2.1|) :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg hfnn)
  have h_sub_good : sliceA ℓ m s ∩ goodCompact m s η (2 * δ) ⊆ ⋃ ij ∈ G_good, unitCell N ij := by
    rintro ⟨x, y⟩ ⟨hqA, hqG⟩
    have hqc := mem_TcalOpen_iff_coords.mp (mem_TcalOpen_of_good (by positivity : 0 < 2 * δ) hqG)
    obtain ⟨hij, hjN, hcell, hpG⟩ := gridPt_mem_good_of_ceil hN hqc hqG hdk hL_bd hM
    refine mem_iUnion₂.mpr ⟨(⌈(N : ℝ) * x⌉₊, ⌈(N : ℝ) * y⌉₊), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_pos.mpr (mul_pos hNpos hqc.1),
        hij.trans hjN⟩, Finset.mem_Icc.mpr ⟨Nat.ceil_pos.mpr (mul_pos hNpos
          (hqc.1.trans hqc.2.1)), hjN⟩⟩, hij, hpG, ((hball _ hpG (x, y)
            ((dist_le_of_mem_unitCell hN hcell).trans_lt hr0k)).mp ⟨hqA.2, hqA.1⟩).symm⟩, hcell⟩
  have hvol_bad : volume (Tcal \ goodCompact m s η (2 * δ)) ≤
      ENNReal.ofReal ((φ * η) ^ 2 + ∑ L ∈ badLines m s η, (4 * δ / max |L.1| |L.2.1|)) :=
    (measure_mono (fun p ⟨hpT, hpNot⟩ ↦ (not_mem_goodCompact hpT hpNot).elim (fun hu ↦
        Or.inl ⟨hpT, hu⟩) fun ⟨L, hL, hLlt⟩ ↦ let hc := mem_Tcal_iff_coords.mp hpT; Or.inr
        (mem_biUnion hL ⟨⟨⟨hc.1, hc.2.1.trans hc.2.2⟩, ⟨hc.1.trans hc.2.1, hc.2.2⟩⟩, hLlt.le⟩) :
        Tcal \ goodCompact m s η (2 * δ) ⊆ {p ∈ Tcal | (LLimit p).1 < η} ∪ ⋃ L ∈ badLines m s η,
          {p : ℝ × ℝ | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
            |L.1 * p.1 + L.2.1 * p.2 - L.2.2| ≤ 2 * δ})).trans
      ((measure_union_le _ _).trans ((add_le_add (volume_corner_le hη)
        ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun L hL ↦
          (volume_lineStrip_le (badLines_nondeg hL) (by linarith)).trans_eq
            (congrArg ENNReal.ofReal (by ring : 2 * (2 * δ) / max |L.1| |L.2.1| =
              4 * δ / max |L.1| |L.2.1|))))).trans_eq (by
          rw [← ENNReal.ofReal_sum_of_nonneg hfnn, ← ENNReal.ofReal_add (sq_nonneg _)
            (Finset.sum_nonneg hfnn)])))
  have h_lower_good : layerVolume ℓ m s - ((φ * η) ^ 2 +
      ∑ L ∈ badLines m s η, (4 * δ / max |L.1| |L.2.1|)) ≤ (G_good.card : ℝ) / (N : ℝ) ^ 2 := by
    have hle1 := (measure_mono (fun p hp ↦ by
      by_cases hG : p ∈ goodCompact m s η (2 * δ); · exact Or.inl ⟨hp, hG⟩
      · have hc := mem_TcalOpen_iff_coords.mp (omegaSet_subset_TcalOpen ℓ m hp.1)
        exact Or.inr ⟨mem_Tcal_iff_coords.mpr ⟨hc.1.le, hc.2.1.le, hc.2.2.le⟩, hG⟩ :
        sliceA ℓ m s ⊆ (sliceA ℓ m s ∩ goodCompact m s η (2 * δ)) ∪
          (Tcal \ goodCompact m s η (2 * δ)))).trans ((measure_union_le _ _).trans
      (add_le_add (measure_mono h_sub_good) hvol_bad))
    rw [volume_sliceA, hvol_U, ← ENNReal.ofReal_add (by positivity) hVnn] at hle1
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle1]
  dsimp only; rw [layerCount_eq_card_grid evenP htk s]; refine ⟨?_, ?_⟩
  · have h_count_le : (G_count.card : ℝ) ≤ (G_good.card : ℝ) + ((G.filter fun ij : ℕ × ℕ ↦
        ij.1 ≤ ij.2 ∧ gridPt N ij ∉ goodCompact m s η δ).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card (t := G_good ∪ G.filter fun ij : ℕ × ℕ ↦
          ij.1 ≤ ij.2 ∧ gridPt N ij ∉ goodCompact m s η δ) fun ij hij ↦ by
        have hf := Finset.mem_filter.mp hij
        by_cases hpG : gridPt N ij ∈ goodCompact m s η δ
        · exact Finset.mem_union_left _ ((h_eq_good ij hf.1 hf.2.1 hpG).mp hij)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf.1, hf.2.1, hpG⟩)).trans
        (Finset.card_union_le _ _)
    have hdiv_bad : ((G.filter fun ij : ℕ × ℕ ↦
          ij.1 ≤ ij.2 ∧ gridPt N ij ∉ goodCompact m s η δ).card : ℝ) / (N : ℝ) ^ 2 ≤
        (φ * η) ^ 2 + 2 * (φ * η) / N + 1 / (N : ℝ) ^ 2 +
          ∑ L ∈ badLines m s η, ((2 * δ / max |L.1| |L.2.1|) + 1 / (N : ℝ)) := by
      rw [div_le_iff₀ (sq_pos_of_pos hNpos)]; refine (grid_bad_bound hη hδ htk).trans_eq ?_
      rw [Finset.sum_congr rfl (fun L _ ↦ show 2 * δ / max |L.1| |L.2.1| * (N : ℝ) ^ 2 + (N : ℝ) =
        (2 * δ / max |L.1| |L.2.1| + 1 / (N : ℝ)) * (N : ℝ) ^ 2 by field_simp [hNpos.ne']),
        ← Finset.sum_mul]; field_simp [hNpos.ne']; ring
    exact (div_le_div_of_nonneg_right h_count_le (sq_nonneg _)).trans
      ((add_div (G_good.card : ℝ) _ ((N : ℝ) ^ 2)).symm ▸ add_le_add h_good_le hdiv_bad)
  · exact h_lower_good.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      fun ij hij ↦ let hf := Finset.mem_filter.mp hij
      (h_eq_good ij hf.1 hf.2.1 hf.2.2.1).mpr hij)) (sq_nonneg _))
private lemma tendsto_layerCount_core (evenP : Bool) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    {s : ℝ} (_ : 0 ≤ s) :
    Tendsto (fun k ↦ (layerCount evenP ℓ m (if evenP then 2 * k else 2 * k + 1) s : ℝ) /
      (Nat.fib (if evenP then 2 * k else 2 * k + 1) : ℝ) ^ 2) atTop (𝓝 (layerVolume ℓ m s)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, hη_bd⟩ : ∃ η > 0, (φ * η) ^ 2 < ε / 4 :=
    ⟨√(ε / 8) / φ, div_pos (Real.sqrt_pos.mpr (by linarith)) Real.goldenRatio_pos, by
      rw [mul_div_cancel₀ _ Real.goldenRatio_ne_zero, Real.sq_sqrt (by linarith)]; linarith⟩
  let M_L : ℝ := ∑ L ∈ badLines m s η, (4 / max |L.1| |L.2.1|)
  have hML_nn : 0 ≤ M_L := Finset.sum_nonneg fun _ _ ↦ by positivity
  obtain ⟨δ, hδ, hδ_bd⟩ : ∃ δ > 0, δ * M_L < ε / 4 :=
    ⟨ε / (8 * (M_L + 1)), div_pos hε (by linarith),
      (mul_le_mul_of_nonneg_left (by linarith : M_L ≤ M_L + 1) (by positivity)).trans_lt (by
        rw [show ε / (8 * (M_L + 1)) * (M_L + 1) = ε / 8 by
          field_simp [show (M_L + 1 : ℝ) ≠ 0 by linarith]]; linarith)⟩
  let F : ℕ → ℝ := fun k ↦ Nat.fib (if evenP then 2 * k else 2 * k + 1)
  have hF_top : Tendsto F atTop atTop := tendsto_fib_real_atTop.comp (tendsto_parity_atTop evenP)
  have hinv_tail : Tendsto (fun k ↦ 2 * (φ * η) / F k + 1 / (F k) ^ 2 +
      ((badLines m s η).card : ℝ) / F k) atTop (𝓝 0) :=
    ((tendsto_const_nhds.div_atTop hF_top).add (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hF_top))).add
      (tendsto_const_nhds.div_atTop hF_top) |>.trans_eq (by simp)
  filter_upwards [grid_approx_bounds evenP hℓ hm (s := s) hη hδ,
    hinv_tail.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))] with k ⟨hup, hlo⟩ htail
  have hsum4 : ∑ L ∈ badLines m s η, (4 * δ / max |L.1| |L.2.1|) = δ * M_L := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L _ ↦ by ring
  have hsum2 : ∑ L ∈ badLines m s η, (2 * δ / max |L.1| |L.2.1| + 1 / F k) ≤
      δ * M_L + ((badLines m s η).card : ℝ) / F k := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div, ← hsum4]
    exact add_le_add (Finset.sum_le_sum fun L _ ↦ by gcongr; linarith) le_rfl
  dsimp only [F] at htail hsum2; rw [Real.dist_eq, abs_lt]; constructor <;> linarith
/-- **Pointwise convergence for even layers (`D_ℓ(m)`)**:
`#{n ∈ S_{2k} : n ≤ s F_{2k}^2, n ∈ D_ℓ(m)} / F_{2k}^2 → V_{ℓ,m}(s)`. -/
theorem tendsto_evenLayerCount {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun k ↦ (evenLayerCount ℓ m (2 * k) s : ℝ) / (Nat.fib (2 * k) : ℝ) ^ 2)
      atTop (𝓝 (layerVolume ℓ m s)) := by
  simpa only [layerCount_eq_even, ↓reduceIte] using tendsto_layerCount_core true hℓ hm hs
/-- **Pointwise convergence for odd layers (right endpoints of `U_ℓ(m)`)**:
`#{n ∈ S_{2k+1} : n ≤ s F_{2k+1}^2, n - m ∈ U_ℓ(m)} / F_{2k+1}^2 → V_{ℓ,m}(s)`. -/
theorem tendsto_oddLayerRightCount {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun k ↦ (oddLayerRightCount ℓ m (2 * k + 1) s : ℝ) / (Nat.fib (2 * k + 1) : ℝ) ^ 2)
      atTop (𝓝 (layerVolume ℓ m s)) := by
  simpa only [layerCount_eq_odd, Bool.false_eq_true, ↓reduceIte] using
    tendsto_layerCount_core false hℓ hm hs
private lemma tendstoUniformly_layerCount_core (evenP : Bool) {ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    (hm : 1 ≤ m) : ∀ ε > 0, ∀ᶠ k in atTop, ∀ s ≥ 0,
      |(layerCount evenP ℓ m (if evenP then 2 * k else 2 * k + 1) s : ℝ) /
        (Nat.fib (if evenP then 2 * k else 2 * k + 1) : ℝ) ^ 2 - layerVolume ℓ m s| < ε := by
  intro ε hε; let M : ℕ := ⌈(6 : ℝ) / ε⌉₊ + 1; have hMpos : (0 : ℝ) < M := by positivity
  have hstep : (2 : ℝ) / M < ε / 3 := (div_lt_iff₀ hMpos).mpr (by
    have hm1 : (6 : ℝ) / ε < M := by dsimp [M]; push_cast; linarith [Nat.le_ceil ((6 : ℝ) / ε)]
    calc (2 : ℝ) = (ε / 3) * (6 / ε) := by field_simp [hε.ne']; ring
      _ < (ε / 3) * M := mul_lt_mul_of_pos_left hm1 (by linarith))
  have hpts : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (M + 1),
      |(layerCount evenP ℓ m (if evenP then 2 * k else 2 * k + 1) (2 * (j : ℝ) / M) : ℝ) /
        (Nat.fib (if evenP then 2 * k else 2 * k + 1) : ℝ) ^ 2 -
        layerVolume ℓ m (2 * (j : ℝ) / M)| < ε / 3 :=
    (eventually_all_finset (Finset.range (M + 1))).mpr fun j _ ↦ Metric.tendsto_nhds.mp
      (tendsto_layerCount_core evenP hℓ hm (by positivity)) (ε / 3) (by linarith)
  filter_upwards [hpts, (tendsto_parity_atTop evenP).eventually_ge_atTop 2] with k hkpts htk s hs
  let t := if evenP then 2 * k else 2 * k + 1
  let f : ℝ → ℝ := fun x ↦ (layerCount evenP ℓ m t x : ℝ) / (Nat.fib t : ℝ) ^ 2
  have hf_mono : Monotone f := fun _ _ hle ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (layerCount_mono_aux t _ hle)) (sq_nonneg _)
  have hbd_on (s' : ℝ) (_ : 0 ≤ s') (hs'2 : s' ≤ 2) : |f s' - layerVolume ℓ m s'| < ε := by
    let j : ℕ := min (M - 1) ⌊s' * M / 2⌋₊
    have hj_lt : j < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by omega) zero_lt_one)
    have hlo_pt : 2 * (j : ℝ) / M ≤ s' := (div_le_iff₀ hMpos).mpr (by
      linarith [(Nat.cast_le.mpr (min_le_right _ _) : (j : ℝ) ≤ ⌊s' * M / 2⌋₊).trans
        (Nat.floor_le (by positivity))])
    have hhi_pt : s' ≤ 2 * ((j + 1 : ℕ) : ℝ) / M := by
      by_cases hfl : ⌊s' * M / 2⌋₊ < M - 1
      · have hlt := Nat.lt_succ_floor (s' * M / 2); have hj_eq : j = ⌊s' * M / 2⌋₊ :=
          min_eq_right hfl.le
        rw [← hj_eq] at hlt; rw [le_div_iff₀ hMpos]; push_cast at hlt ⊢; linarith
      · rw [show j = M - 1 from min_eq_left (not_lt.mp hfl),
          Nat.sub_add_cancel (by omega : 1 ≤ M), mul_div_cancel_right₀ _ hMpos.ne']; exact hs'2
    have hV_d : layerVolume ℓ m (2 * ((j + 1 : ℕ) : ℝ) / M) -
        layerVolume ℓ m (2 * (j : ℝ) / M) ≤ 2 / M := by
      have h := (layerVolume_lipschitz ℓ m).dist_le_mul (2 * ((j + 1 : ℕ) : ℝ) / M)
        (2 * (j : ℝ) / M)
      have hle : 2 * (j : ℝ) / M ≤ 2 * ((j + 1 : ℕ) : ℝ) / M := by push_cast; gcongr; linarith
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
        (layerVolume_mono ℓ m hle)), abs_of_nonneg (sub_nonneg.mpr hle)] at h
      linarith [show 2 * ((j + 1 : ℕ) : ℝ) / M - 2 * (j : ℝ) / M = 2 / M by push_cast; ring]
    have h0 := abs_lt.mp (hkpts j (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj_lt)))
    have h1 := abs_lt.mp (hkpts (j + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hj_lt)))
    rw [abs_lt]; constructor <;> linarith [hf_mono hlo_pt, hf_mono hhi_pt,
      layerVolume_mono ℓ m hlo_pt, layerVolume_mono ℓ m hhi_pt]
  rcases le_or_gt s 2 with hs2 | hs2; · exact hbd_on s hs hs2
  · rw [show (layerCount evenP ℓ m t s : ℝ) / (Nat.fib t : ℝ) ^ 2 = f 2 from congrArg
        (fun c : ℕ ↦ (c : ℝ) / (Nat.fib t : ℝ) ^ 2) (layerCount_eq_of_two_le_aux htk hs2.le _),
      layerVolume_const_of_two_le ℓ m hs2.le]; exact hbd_on 2 (by norm_num) le_rfl
/-- **Uniform convergence for even layers (`D_ℓ(m)`)**:
`sup_{s ≥ 0} |evenLayerCount ℓ m (2k) s / F_{2k}^2 - V_{ℓ,m}(s)| → 0`. -/
theorem tendstoUniformly_evenLayerCount {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) : ∀ ε > 0,
    ∀ᶠ k in atTop, ∀ s ≥ 0, |(evenLayerCount ℓ m (2 * k) s : ℝ) /
      (Nat.fib (2 * k) : ℝ) ^ 2 - layerVolume ℓ m s| < ε := by
  simpa only [layerCount_eq_even, ↓reduceIte] using tendstoUniformly_layerCount_core true hℓ hm
/-- **Uniform convergence for odd layers (right endpoints of `U_ℓ(m)`)**:
`sup_{s ≥ 0} |oddLayerRightCount ℓ m (2k+1) s / F_{2k+1}^2 - V_{ℓ,m}(s)| → 0`. -/
theorem tendstoUniformly_oddLayerRightCount {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) : ∀ ε > 0,
    ∀ᶠ k in atTop, ∀ s ≥ 0, |(oddLayerRightCount ℓ m (2 * k + 1) s : ℝ) /
      (Nat.fib (2 * k + 1) : ℝ) ^ 2 - layerVolume ℓ m s| < ε := by
  simpa only [layerCount_eq_odd, Bool.false_eq_true, ↓reduceIte] using
    tendstoUniformly_layerCount_core false hℓ hm
end Convergence
end Papers.arxiv_2608_19886
