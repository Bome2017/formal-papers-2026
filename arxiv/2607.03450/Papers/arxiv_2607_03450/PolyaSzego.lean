module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorina Barza, Martin Lind, "A variation on
   the Pólya-Segő principle in one dimension", arXiv:2607.03450,
   https://arxiv.org/abs/2607.03450. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03450.Variation
public import Papers.arxiv_2607_03450.Rearrangement

import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Fractional Pólya–Szegő Principle

Formalizes the Pólya–Szegő variation-diminishing inequality for Riesz $(p, \alpha)$-variation,
the rearrangement inequality for the modulus of $p$-continuity, and applications to nonlinear
Fredholm integral equations of the first kind from Lind and Barza (`PolyaSzegoNew.tex`).

## Main declarations

- `MemRieszBV.bddAbove_abs`, `eRieszVariationENN_zero_eNonincRearr_eq`: boundedness of functions
  in $\mathcal{BV}_p^\alpha([a, b])$ and variation formula for `eNonincRearr` at $\alpha = 0$.
- `eRieszVariationENN_zero_eNonincRearr_le`, `eRieszVariation_zero_nonincRearr_le`: the
  Pólya–Szegő inequality at zero smoothness ($\alpha = 0$).
- `eRieszVariation_nonincRearr_le_of_null_levelSets`: the Pólya–Szegő inequality for continuous
  nonnegative functions whose level sets all have Lebesgue measure zero.
- `eRieszVariation_nonincRearr_le`, `rieszVariation_nonincRearr_le`, `MemRieszBV.nonincRearr`,
  `eRieszVariationENN_eNonincRearr_le`: the general fractional Pólya–Szegő inequality for
  $1 \le p < \infty$ and $0 \le \alpha \le 1 - 1 / p$.
- `ePModulus_abs_le`, `ePModulus_nonincRearr_le`, `pModulus_nonincRearr_le`: sharp rearrangement
  inequality for the modulus of $p$-continuity.
- `fredholmIntegralOp`, `fredholmIntegralOp_def`, `fredholmIntegralOp_nonincRearr_eq`,
  `fredholm_solution_memRieszBV_nonincRearr`, `fredholm_unique_mod_rearr`: invariance of
  nonlinear Fredholm integral equations under non-increasing rearrangement and uniqueness modulo
  rearrangements in $\mathcal{BV}_p^\alpha([0, 1])$.

## Source correspondence

Corresponds to `PolyaSzegoNew.tex`:
- Section 1 (`mainTeo`, `polyaszegoIneq`), Section 3 (`verySimplePS`, `simplePS`, proof of
  `mainTeo` with normalized Lipschitz shift and sharp `(b - a)^{1 - α}` bound),
- Section 4.2 (`pModIneq`), Section 4.3 (`fredholm`).

All results are proved under standard Lean axioms.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2607_03450

/-! ### Private helpers -/

private lemma eRieszVariation_eq_zero_of_le {p α : ℝ} (hp : 0 < p) (f : ℝ → ℝ)
    {a b : ℝ} (hba : b ≤ a) : eRieszVariation p α f a b = 0 := by
  rw [eRieszVariation_def]
  have hsup :
      (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v),
        ∑ j : Fin n, (eOsc f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p) = 0 := by
    refine le_antisymm (iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ ?_)
      bot_le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exfalso
      have h0 := ((isIntervalFamily_def a b u v).mp h).1 ⟨0, hn⟩
      linarith
  rw [hsup, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

private lemma eRieszVariationENN_eq_zero_of_le {p α : ℝ} (hp : 0 < p) (f : ℝ → ℝ≥0∞)
    {a b : ℝ} (hba : b ≤ a) : eRieszVariationENN p α f a b = 0 := by
  rw [eRieszVariationENN_def]
  have hsup :
      (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v),
        ∑ j : Fin n,
          (eOscENN f (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p) = 0 := by
    refine le_antisymm (iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ ?_)
      bot_le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exfalso
      have h0 := ((isIntervalFamily_def a b u v).mp h).1 ⟨0, hn⟩
      linarith
  rw [hsup, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

private lemma ePModulus_eq_zero_of_le {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ)
    {a b : ℝ} (hba : b ≤ a) (δ : ℝ) : ePModulus p f a b δ = 0 := by
  rw [ePModulus_def]
  have hsup :
      (⨆ (n : ℕ) (u : Fin n → ℝ) (v : Fin n → ℝ) (_ : IsIntervalFamily a b u v)
          (_ : ∀ j, v j - u j ≤ δ),
        ∑ j : Fin n, eOsc f (Icc (u j) (v j)) ^ p) = 0 := by
    refine le_antisymm
      (iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ iSup_le fun _ ↦ ?_)
      bot_le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exfalso
      have h0 := ((isIntervalFamily_def a b u v).mp h).1 ⟨0, hn⟩
      linarith
  rw [hsup, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

private lemma eRieszVariationENN_congr {p α : ℝ} {g₁ g₂ : ℝ → ℝ≥0∞} {a b : ℝ}
    (hg : EqOn g₁ g₂ (Icc a b)) :
    eRieszVariationENN p α g₁ a b = eRieszVariationENN p α g₂ a b := by
  rw [eRieszVariationENN_def, eRieszVariationENN_def]
  congr 1
  refine iSup_congr fun n ↦ iSup_congr fun u ↦ iSup_congr fun v ↦ iSup_congr fun h ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hosc : eOscENN g₁ (Icc (u j) (v j)) = eOscENN g₂ (Icc (u j) (v j)) := by
    rw [eOscENN_def, eOscENN_def]
    refine iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun y ↦ iSup_congr fun hy ↦ ?_
    rw [hg (h.Icc_subset_Icc j hx), hg (h.Icc_subset_Icc j hy)]
  rw [hosc]

private lemma eRieszVariation_congr {p α : ℝ} {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hf : EqOn f₁ f₂ (Icc a b)) :
    eRieszVariation p α f₁ a b = eRieszVariation p α f₂ a b := by
  rw [eRieszVariation_def, eRieszVariation_def]
  congr 1
  refine iSup_congr fun n ↦ iSup_congr fun u ↦ iSup_congr fun v ↦ iSup_congr fun h ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hosc : eOsc f₁ (Icc (u j) (v j)) = eOsc f₂ (Icc (u j) (v j)) := by
    rw [eOsc_def, eOsc_def]
    refine iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun y ↦ iSup_congr fun hy ↦ ?_
    rw [hf (h.Icc_subset_Icc j hx), hf (h.Icc_subset_Icc j hy)]
  rw [hosc]

private lemma eOsc_Icc_eq_of_antitoneOn {g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hg : AntitoneOn g (Icc u v)) :
    eOsc g (Icc u v) = ENNReal.ofReal (g u - g v) := by
  refine le_antisymm ?_ ?_
  · refine eOsc_le_iff.mpr fun x hx y hy ↦ ?_
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
    · exact sub_le_sub (hg (left_mem_Icc.mpr huv) hx hx.1)
        (hg hy (right_mem_Icc.mpr huv) hy.2)
    · exact sub_le_sub (hg (left_mem_Icc.mpr huv) hy hy.1)
        (hg hx (right_mem_Icc.mpr huv) hx.2)
  · have hed := edist_le_eOsc (f := g) (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
    rw [edist_dist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hg (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv))]
      at hed
    exact hed

/-! ### Boundedness and zero-smoothness rearrangement formula -/

/-- Any function in $\mathcal{BV}_p^\alpha([a, b])$ ($1 \le p$, $0 \le \alpha$, $a \le b$) has
bounded absolute value on $[a, b]$. -/
theorem MemRieszBV.bddAbove_abs {p α : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : MemRieszBV p α f a b) :
    BddAbove ((fun x ↦ |f x|) '' Icc a b) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hhold : eHolderSeminorm α f a b ≠ ⊤ :=
    ne_top_of_le_ne_top (memRieszBV_iff.mp hf) (eHolderSeminorm_le_eRieszVariation hp0 α f a b)
  let C : ℝ≥0∞ := eHolderSeminorm α f a b * ENNReal.ofReal ((b - a) ^ α)
  have hC_ne_top : C ≠ ⊤ := ENNReal.mul_ne_top hhold ENNReal.ofReal_ne_top
  refine ⟨|f a| + C.toReal, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · linarith [ENNReal.toReal_nonneg (a := C)]
  · have hxa_pos : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hax.ne')
    have hpow_pos : 0 < ENNReal.ofReal (|x - a| ^ α) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hxa_pos α)
    have hdiv : edist (f x) (f a) / ENNReal.ofReal (|x - a| ^ α) ≤ eHolderSeminorm α f a b := by
      rw [eHolderSeminorm_def]
      refine le_iSup_of_le x (le_iSup_of_le hx
        (le_iSup_of_le a (le_iSup_of_le (left_mem_Icc.mpr hab) ?_)))
      simp only [hax.ne', ↓reduceIte, le_rfl]
    have hed_le : edist (f x) (f a) ≤ C := by
      calc edist (f x) (f a)
          ≤ eHolderSeminorm α f a b * ENNReal.ofReal (|x - a| ^ α) :=
            (ENNReal.div_le_iff hpow_pos.ne' ENNReal.ofReal_ne_top).mp hdiv
        _ ≤ eHolderSeminorm α f a b * ENNReal.ofReal ((b - a) ^ α) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _)
              (abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩) hα)) zero_le
    have hdist_le : |f x - f a| ≤ C.toReal := by
      rw [← Real.dist_eq, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
      exact ENNReal.toReal_mono hC_ne_top hed_le
    linarith [abs_sub_abs_le_abs_sub (f x) (f a), le_abs_self (|f x| - |f a|)]

/-- At $\alpha = 0$ ($1 \le p$, $a < b$), the extended Wiener $p$-variation of `eNonincRearr f a b`
on $[0, b - a]$ equals the essential oscillation `essSup - essInf` of `ENNReal.ofReal |f|` on
$[a, b]$. -/
theorem eRieszVariationENN_zero_eNonincRearr_eq {p : ℝ} (hp : 1 ≤ p) (f : ℝ → ℝ)
    {a b : ℝ} (hab : a < b) :
    eRieszVariationENN p 0 (eNonincRearr f a b) 0 (b - a) =
      essSup (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) -
        essInf (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (Icc a b)) := by
  rw [eRieszVariationENN_zero_of_antitoneOn hp (sub_nonneg.mpr hab.le)
      (antitoneOn_eNonincRearr f a b),
    eNonincRearr_zero, eNonincRearr_sub_eq_essInf f hab]

/-! ### Zero-smoothness Pólya–Szegő inequality -/

/-- Zero-smoothness Pólya–Szegő inequality for `eNonincRearr` without a boundedness
assumption ($1 \le p$, $a \le b$). -/
theorem eRieszVariationENN_zero_eNonincRearr_le {p : ℝ} (hp : 1 ≤ p) (f : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    eRieszVariationENN p 0 (eNonincRearr f a b) 0 (b - a) ≤ eRieszVariation p 0 f a b := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [sub_self, eRieszVariationENN_eq_zero_of_le hp0 _ le_rfl]
    exact bot_le
  rw [eRieszVariationENN_zero_eNonincRearr_eq hp f hab_lt]
  set μ := volume.restrict (Icc a b)
  set g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |f x|
  set M := essSup g μ
  set m := essInf g μ
  refine le_of_forall_lt fun r₀ hr₀ ↦ ?_
  obtain ⟨r, hr₀_r, hr⟩ := exists_between hr₀
  have hm_lt_M : m < M := not_le.mp fun hle ↦ (tsub_eq_zero_of_le hle ▸ hr).not_ge bot_le
  have hm_ne_top : m ≠ ⊤ := (hm_lt_M.trans_le le_top).ne
  have hr_ne_top : r ≠ ⊤ := (hr.trans_le le_top).ne
  have hrm_lt_M : r + m < M := not_le.mp fun hle ↦
    hr.not_ge ((tsub_le_tsub_right hle m).trans (ENNReal.add_sub_cancel_right hm_ne_top).le)
  obtain ⟨u, hrm_u, hu_M⟩ := exists_between hrm_lt_M
  have hm_lt_ur : m < u - r := not_le.mp fun hle ↦
    hrm_u.not_ge ((tsub_le_iff_right.mp hle).trans_eq (add_comm m r))
  obtain ⟨v, hm_v, hv_ur⟩ := exists_between hm_lt_ur
  have hvr_lt_u : v + r < u := not_le.mp fun hle ↦
    hv_ur.not_ge ((tsub_le_tsub_right hle r).trans (ENNReal.add_sub_cancel_right hr_ne_top).le)
  have hx₀ : ∃ x₀ ∈ Icc a b, u < g x₀ := by
    by_contra! hle
    have hae : ∀ᵐ x ∂μ, g x ≤ u := (ae_restrict_mem measurableSet_Icc).mono hle
    exact hu_M.not_ge (essSup_le_of_ae_le u hae)
  have hy₀ : ∃ y₀ ∈ Icc a b, g y₀ < v := by
    by_contra! hle
    have hae : ∀ᵐ y ∂μ, v ≤ g y := (ae_restrict_mem measurableSet_Icc).mono hle
    exact hm_v.not_ge (le_essInf_of_ae_le v hae)
  obtain ⟨x₀, hx₀_mem, hx₀_gt⟩ := hx₀
  obtain ⟨y₀, hy₀_mem, hy₀_lt⟩ := hy₀
  have hne : x₀ ≠ y₀ := by
    intro heq
    subst heq
    exact (hy₀_lt.trans ((self_le_add_right v r).trans_lt hvr_lt_u)).not_gt hx₀_gt
  have hr_le_edist : r ≤ edist (f x₀) (f y₀) := by
    have hruv : r ≤ u - v := not_lt.mp fun hlt ↦ hvr_lt_u.not_ge
      ((le_tsub_add.trans_eq (add_comm (u - v) v)).trans (add_le_add_right hlt.le v))
    calc r ≤ u - v := hruv
      _ ≤ g x₀ - g y₀ := tsub_le_tsub hx₀_gt.le hy₀_lt.le
      _ = ENNReal.ofReal (|f x₀| - |f y₀|) := (ENNReal.ofReal_sub _ (abs_nonneg _)).symm
      _ ≤ ENNReal.ofReal |f x₀ - f y₀| :=
            ENNReal.ofReal_le_ofReal (abs_sub_abs_le_abs_sub (f x₀) (f y₀))
      _ = edist (f x₀) (f y₀) := by rw [edist_dist, Real.dist_eq]
  let u₀ : Fin 1 → ℝ := fun _ ↦ min x₀ y₀
  let v₀ : Fin 1 → ℝ := fun _ ↦ max x₀ y₀
  have huv₀ : u₀ 0 < v₀ 0 := min_lt_max.mpr hne
  have hfam : IsIntervalFamily a b u₀ v₀ :=
    (isIntervalFamily_def a b u₀ v₀).mpr
      ⟨fun _ ↦ ⟨le_min hx₀_mem.1 hy₀_mem.1, huv₀, max_le hx₀_mem.2 hy₀_mem.2⟩,
        fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk⟩
  have hpow := sum_le_eRieszVariation_rpow hp0 0 f hfam
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.rpow_zero,
    ENNReal.ofReal_one, div_one] at hpow
  have hosc_le : eOsc f (Icc (u₀ 0) (v₀ 0)) ≤ eRieszVariation p 0 f a b := by
    have h1 := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp0.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h1
  have hx₀_Icc : x₀ ∈ Icc (u₀ 0) (v₀ 0) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hy₀_Icc : y₀ ∈ Icc (u₀ 0) (v₀ 0) := ⟨min_le_right _ _, le_max_right _ _⟩
  exact hr₀_r.trans_le (hr_le_edist.trans ((edist_le_eOsc hx₀_Icc hy₀_Icc).trans hosc_le))

/-- Zero-smoothness Pólya–Szegő inequality for `nonincRearr` ($1 \le p$, $a \le b$). -/
theorem eRieszVariation_zero_nonincRearr_le {p : ℝ} (hp : 1 ≤ p) (f : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) :
    eRieszVariation p 0 (nonincRearr f a b) 0 (b - a) ≤ eRieszVariation p 0 f a b := by
  by_cases hBV : MemRieszBV p 0 f a b
  · have hbdd := hBV.bddAbove_abs hp le_rfl hab
    rw [eRieszVariation_eq_eRieszVariationENN_ofReal p 0 (fun _ _ ↦ nonincRearr_nonneg _ _ _ _),
      eRieszVariationENN_congr fun t ht ↦ ofReal_nonincRearr_eq hbdd ht]
    exact eRieszVariationENN_zero_eNonincRearr_le hp f hab
  · rw [memRieszBV_iff, not_ne_iff] at hBV
    rw [hBV]
    exact le_top

/-! ### Positive-smoothness inequality under null level sets -/

private lemma exists_intervalFamily_of_null_levelSets {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hf_nonneg : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hzero : ∀ y : ℝ, 0 ≤ y → volume (Icc a b ∩ {x | f x = y}) = 0)
    {n : ℕ} {u v : Fin n → ℝ} (hfam : IsIntervalFamily 0 (b - a) u v) :
    ∃ u' v' : Fin n → ℝ,
      IsIntervalFamily a b u' v' ∧
      (∀ j, v' j - u' j ≤ v j - u j) ∧
      (∀ j, eOsc (nonincRearr f a b) (Icc (u j) (v j)) ≤ eOsc f (Icc (u' j) (v' j))) := by
  classical
  set fStar := nonincRearr f a b
  have hcomp : IsCompact ((fun x ↦ |f x|) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn hf.abs
  have hbdd : BddAbove ((fun x ↦ |f x|) '' Icc a b) := hcomp.bddAbove
  have hanti : AntitoneOn fStar (Icc 0 (b - a)) := antitoneOn_nonincRearr hbdd
  have hmeas : AEMeasurable f (volume.restrict (Icc a b)) := hf.aemeasurable measurableSet_Icc
  have hzero_abs : ∀ y : ℝ, 0 ≤ y → volume (Icc a b ∩ {x | |f x| = y}) = 0 := by
    intro y hy
    have hset : Icc a b ∩ {x | |f x| = y} = Icc a b ∩ {x | f x = y} := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
      intro hx
      rw [abs_of_nonneg (hf_nonneg x hx)]
    rw [hset]
    exact hzero y hy
  have hstrict : StrictAntiOn fStar (Icc 0 (b - a)) :=
    (strictAntiOn_nonincRearr_iff hab.le hmeas hbdd).mpr hzero_abs
  have himg_comp : IsCompact (f '' Icc a b) := isCompact_Icc.image_of_continuousOn hf
  have himg_ne : (f '' Icc a b).Nonempty := ⟨f a, a, left_mem_Icc.mpr hab.le, rfl⟩
  obtain ⟨x_min, hx_min, hx_min_eq⟩ := himg_comp.sInf_mem himg_ne
  obtain ⟨x_max, hx_max, hx_max_eq⟩ := himg_comp.sSup_mem himg_ne
  have hm_nonneg : 0 ≤ f x_min := hf_nonneg x_min hx_min
  have hM_nonneg : 0 ≤ f x_max := hf_nonneg x_max hx_max
  have hfStar0_le : fStar 0 ≤ f x_max := by
    have hsup : eNonincRearr f a b 0 ≤ ENNReal.ofReal (f x_max) := by
      rw [eNonincRearr_zero]
      refine essSup_le_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
      dsimp only
      rw [abs_of_nonneg (hf_nonneg x hx)]
      exact ENNReal.ofReal_le_ofReal (hx_max_eq ▸ le_csSup himg_comp.bddAbove ⟨x, hx, rfl⟩)
    dsimp only [fStar]
    rw [nonincRearr_def]
    exact ENNReal.toReal_le_of_le_ofReal hM_nonneg hsup
  have hle_fStarb : f x_min ≤ fStar (b - a) := by
    have hinf : ENNReal.ofReal (f x_min) ≤ eNonincRearr f a b (b - a) := by
      rw [eNonincRearr_sub_eq_essInf f hab]
      refine le_essInf_of_ae_le _ ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
      dsimp only
      rw [abs_of_nonneg (hf_nonneg x hx)]
      exact ENNReal.ofReal_le_ofReal (hx_min_eq ▸ csInf_le himg_comp.bddBelow ⟨x, hx, rfl⟩)
    have hne : eNonincRearr f a b (b - a) ≠ ⊤ :=
      (eNonincRearr_lt_top_of_bddAbove hbdd ⟨sub_nonneg.mpr hab.le, le_rfl⟩).ne
    have hm := ENNReal.toReal_mono hne hinf
    rwa [ENNReal.toReal_ofReal hm_nonneg, ← nonincRearr_def] at hm
  have hfStar_mem : ∀ t ∈ Icc 0 (b - a), fStar t ∈ f '' Icc a b := fun t ht ↦ by
    have h1 : f x_min ≤ fStar t :=
      hle_fStarb.trans (hanti ht ⟨sub_nonneg.mpr hab.le, le_rfl⟩ ht.2)
    have h2 : fStar t ≤ f x_max :=
      (hanti ⟨le_rfl, sub_nonneg.mpr hab.le⟩ ht ht.1).trans hfStar0_le
    exact isPreconnected_Icc.intermediate_value hx_min hx_max hf ⟨h1, h2⟩
  have hu_mem : ∀ j : Fin n, u j ∈ Icc 0 (b - a) := fun j ↦
    ⟨((isIntervalFamily_def 0 (b - a) u v).mp hfam).1 j |>.1,
      (hfam.lt j).le.trans (((isIntervalFamily_def 0 (b - a) u v).mp hfam).1 j).2.2⟩
  have hv_mem : ∀ j : Fin n, v j ∈ Icc 0 (b - a) := fun j ↦
    ⟨(((isIntervalFamily_def 0 (b - a) u v).mp hfam).1 j).1.trans (hfam.lt j).le,
      (((isIntervalFamily_def 0 (b - a) u v).mp hfam).1 j).2.2⟩
  have hex : ∀ j : Fin n, ∃ x' x'' : ℝ,
      a ≤ x' ∧ x' < x'' ∧ x'' ≤ b ∧
      ((f x' = fStar (v j) ∧ f x'' = fStar (u j)) ∨
        (f x' = fStar (u j) ∧ f x'' = fStar (v j))) ∧
      Ioo x' x'' ⊆ {x ∈ Icc a b | fStar (v j) < f x ∧ f x < fStar (u j)} := by
    intro j
    have hlt_y : fStar (v j) < fStar (u j) := hstrict (hu_mem j) (hv_mem j) (hfam.lt j)
    obtain ⟨x', x'', hxa, hxx, hxb, hend, hsub, _, _⟩ :=
      exists_Ioo_extremal_of_continuousOn hf (hfStar_mem _ (hv_mem j))
        (hfStar_mem _ (hu_mem j)) hlt_y
    exact ⟨x', x'', hxa, hxx, hxb, hend, hsub⟩
  let u' : Fin n → ℝ := fun j ↦ (hex j).choose
  let v' : Fin n → ℝ := fun j ↦ (hex j).choose_spec.choose
  have hspec : ∀ j : Fin n,
      a ≤ u' j ∧ u' j < v' j ∧ v' j ≤ b ∧
      ((f (u' j) = fStar (v j) ∧ f (v' j) = fStar (u j)) ∨
        (f (u' j) = fStar (u j) ∧ f (v' j) = fStar (v j))) ∧
      Ioo (u' j) (v' j) ⊆ {x ∈ Icc a b | fStar (v j) < f x ∧ f x < fStar (u j)} :=
    fun j ↦ (hex j).choose_spec.choose_spec
  refine ⟨u', v', ?_, ?_, ?_⟩
  · refine (isIntervalFamily_def a b u' v').mpr
      ⟨fun j ↦ ⟨(hspec j).1, (hspec j).2.1, (hspec j).2.2.1⟩, fun j k hjk ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    let z := (max (u' j) (u' k) + min (v' j) (v' k)) / 2
    have hzm : max (u' j) (u' k) < min (v' j) (v' k) :=
      max_lt (lt_min (hspec j).2.1 hnot.2) (lt_min hnot.1 (hspec k).2.1)
    have hzm1 : max (u' j) (u' k) < z := by dsimp [z]; linarith [hzm]
    have hzm2 : z < min (v' j) (v' k) := by dsimp [z]; linarith [hzm]
    have hzj : z ∈ Ioo (u' j) (v' j) :=
      ⟨(le_max_left _ _).trans_lt hzm1, hzm2.trans_le (min_le_left _ _)⟩
    have hzk : z ∈ Ioo (u' k) (v' k) :=
      ⟨(le_max_right _ _).trans_lt hzm1, hzm2.trans_le (min_le_right _ _)⟩
    have hfj := (hspec j).2.2.2.2 hzj
    have hfk := (hspec k).2.2.2.2 hzk
    rcases ((isIntervalFamily_def 0 (b - a) u v).mp hfam).2 hjk with hle | hle
    · have hanti_jk : fStar (u k) ≤ fStar (v j) := hanti (hv_mem j) (hu_mem k) hle
      linarith [hfj.2.1, hfk.2.2]
    · have hanti_kj : fStar (u j) ≤ fStar (v k) := hanti (hv_mem k) (hu_mem j) hle
      linarith [hfk.2.1, hfj.2.2]
  · intro j
    have hlt_y : fStar (v j) < fStar (u j) := hstrict (hu_mem j) (hv_mem j) (hfam.lt j)
    let Mj : Set ℝ := {x ∈ Icc a b | fStar (v j) < f x ∧ f x < fStar (u j)}
    let Aj : Set ℝ := Icc a b ∩ {x | fStar (u j) < f x}
    let Bj : Set ℝ := Icc a b ∩ {x | fStar (v j) < f x}
    have hdisj : Disjoint Mj Aj := by
      rw [disjoint_left]
      intro x hxM hxA
      exact (hxM.2.2.trans (mem_ofPred_eq.mp hxA.2)).false
    have hAj_meas : MeasurableSet Aj := by
      have hcl : IsClosed (Icc a b ∩ {x | f x ≤ fStar (u j)}) :=
        hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hset : Aj = Icc a b \ (Icc a b ∩ {x | f x ≤ fStar (u j)}) := by
        ext x
        simp only [Aj, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
        exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx, fun h ↦ hlt.not_ge h.2⟩,
          fun ⟨hx, hnot⟩ ↦ ⟨hx, not_le.mp fun hle ↦ hnot ⟨hx, hle⟩⟩⟩
      rw [hset]
      exact measurableSet_Icc.diff hcl.measurableSet
    have hsub : Mj ∪ Aj ⊆ Bj := by
      rintro x (hxM | hxA)
      · exact ⟨hxM.1, hxM.2.1⟩
      · exact ⟨hxA.1, hlt_y.trans hxA.2⟩
    have hAj_eq : volume Aj = ENNReal.ofReal (u j) := by
      have hset : Aj = Icc a b ∩ {x | fStar (u j) < |f x|} := by
        ext x
        simp only [Aj, mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
        intro hx
        rw [abs_of_nonneg (hf_nonneg x hx)]
      rw [hset, ← eDistributionFn_def]
      exact eDistributionFn_nonincRearr_eq hab hf hf_nonneg hzero (hu_mem j)
    have hBj_eq : volume Bj = ENNReal.ofReal (v j) := by
      have hset : Bj = Icc a b ∩ {x | fStar (v j) < |f x|} := by
        ext x
        simp only [Bj, mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
        intro hx
        rw [abs_of_nonneg (hf_nonneg x hx)]
      rw [hset, ← eDistributionFn_def]
      exact eDistributionFn_nonincRearr_eq hab hf hf_nonneg hzero (hv_mem j)
    have hvol_le : ENNReal.ofReal (v' j - u' j) + ENNReal.ofReal (u j) ≤ ENNReal.ofReal (v j) := by
      calc ENNReal.ofReal (v' j - u' j) + ENNReal.ofReal (u j)
          = volume (Ioo (u' j) (v' j)) + volume Aj := by rw [Real.volume_Ioo, hAj_eq]
        _ ≤ volume Mj + volume Aj := by gcongr; exact (hspec j).2.2.2.2
        _ = volume (Mj ∪ Aj) := (measure_union hdisj hAj_meas).symm
        _ ≤ volume Bj := measure_mono hsub
        _ = ENNReal.ofReal (v j) := hBj_eq
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hspec j).2.1.le) (hu_mem j).1] at hvol_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff (hv_mem j).1).mp hvol_le
    linarith
  · intro j
    have hosc_star : eOsc fStar (Icc (u j) (v j)) = ENNReal.ofReal (fStar (u j) - fStar (v j)) :=
      eOsc_Icc_eq_of_antitoneOn (hfam.lt j).le (hanti.mono (hfam.Icc_subset_Icc j))
    have hsub_nn : 0 ≤ fStar (u j) - fStar (v j) :=
      sub_nonneg.mpr (hanti (hu_mem j) (hv_mem j) (hfam.lt j).le)
    have hed : edist (f (u' j)) (f (v' j)) = ENNReal.ofReal (fStar (u j) - fStar (v j)) := by
      rw [edist_dist, Real.dist_eq]
      rcases (hspec j).2.2.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, abs_sub_comm, abs_of_nonneg hsub_nn]
      · rw [h1, h2, abs_of_nonneg hsub_nn]
    rw [hosc_star, ← hed]
    exact edist_le_eOsc (left_mem_Icc.mpr (hspec j).2.1.le) (right_mem_Icc.mpr (hspec j).2.1.le)

/-- Positive-smoothness Pólya–Szegő inequality for continuous nonnegative functions whose
level sets all have Lebesgue measure zero. -/
theorem eRieszVariation_nonincRearr_le_of_null_levelSets {p α : ℝ} (hp : 1 < p)
    (hα0 : 0 < α) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf_nonneg : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hzero : ∀ y : ℝ, 0 ≤ y → volume (Icc a b ∩ {x | f x = y}) = 0) :
    eRieszVariation p α (nonincRearr f a b) 0 (b - a) ≤ eRieszVariation p α f a b := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [sub_self, eRieszVariation_eq_zero_of_le hp0 _ le_rfl]
    exact bot_le
  have hpow : eRieszVariation p α (nonincRearr f a b) 0 (b - a) ^ p ≤
      eRieszVariation p α f a b ^ p := by
    rw [eRieszVariation_rpow hp0]
    refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun hfam ↦ ?_
    obtain ⟨u', v', hfam', hlen, hosc⟩ :=
      exists_intervalFamily_of_null_levelSets hab_lt hf hf_nonneg hzero hfam
    calc ∑ j : Fin n,
          (eOsc (nonincRearr f a b) (Icc (u j) (v j)) / ENNReal.ofReal ((v j - u j) ^ α)) ^ p
        ≤ ∑ j : Fin n,
            (eOsc f (Icc (u' j) (v' j)) / ENNReal.ofReal ((v' j - u' j) ^ α)) ^ p := by
          refine Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow ?_ hp0.le
          have hden_le :
              ENNReal.ofReal ((v' j - u' j) ^ α) ≤ ENNReal.ofReal ((v j - u j) ^ α) :=
            ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow (sub_nonneg.mpr (hfam'.lt j).le) (hlen j) hα0.le)
          exact ENNReal.div_le_div (hosc j) hden_le
      _ ≤ eRieszVariation p α f a b ^ p := sum_le_eRieszVariation_rpow hp0 α f hfam'
  have h1 := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp0.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h1

/-! ### General fractional Pólya–Szegő inequality -/

private lemma exists_approx_null_levelSets {f : ℝ → ℝ} {a b ε : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Icc a b) ∧
      (∀ x ∈ Icc a b, 0 ≤ g x ∧ g x ≤ ε * (b - a)) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ ε * |x - y|) ∧
      (∀ y : ℝ, volume (Icc a b ∩ {x | f x + g x = y}) = 0) := by
  obtain ⟨g₀, ⟨L, hLε, hL0, hLip⟩, hzero⟩ :=
    exists_lipschitz_levelSet_measure_zero hab.le hf hε
  have hg₀_cont : ContinuousOn g₀ (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro x hx r hr
    refine ⟨r / (L + 1), div_pos hr (by linarith), fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |g₀ y - g₀ x| ≤ L * |y - x| := hLip y hy x hx
      _ ≤ L * (r / (L + 1)) := mul_le_mul_of_nonneg_left hxy.le hL0
      _ < (L + 1) * (r / (L + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one L) (div_pos hr (by linarith))
      _ = r := mul_div_cancel₀ r (by linarith)
  have hK_comp : IsCompact (g₀ '' Icc a b) := isCompact_Icc.image_of_continuousOn hg₀_cont
  have hK_ne : (g₀ '' Icc a b).Nonempty := ⟨g₀ a, a, left_mem_Icc.mpr hab.le, rfl⟩
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hK_comp.sInf_mem hK_ne
  let m := sInf (g₀ '' Icc a b)
  let g : ℝ → ℝ := fun x ↦ g₀ x - m
  refine ⟨g, hg₀_cont.sub continuousOn_const, fun x hx ↦ ⟨?_, ?_⟩, fun x hx y hy ↦ ?_,
    fun y ↦ ?_⟩
  · exact sub_nonneg.mpr (csInf_le hK_comp.bddBelow ⟨x, hx, rfl⟩)
  · calc g x = g₀ x - g₀ x₀ := by simp only [g, m, hx₀_eq]
      _ ≤ |g₀ x - g₀ x₀| := le_abs_self _
      _ ≤ L * |x - x₀| := hLip x hx x₀ hx₀
      _ ≤ ε * (b - a) := mul_le_mul hLε.le
          (abs_sub_le_iff.mpr ⟨by linarith [hx.2, hx₀.1], by linarith [hx.1, hx₀.2]⟩)
          (abs_nonneg _) hε.le
  · have hsub : g x - g y = g₀ x - g₀ y := by simp only [g]; ring
    rw [hsub]
    exact (hLip x hx y hy).trans (mul_le_mul_of_nonneg_right hLε.le (abs_nonneg _))
  · have hset : Icc a b ∩ {x | f x + g x = y} = Icc a b ∩ {x | f x + g₀ x = y + m} := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, g]
      exact ⟨fun ⟨hx, heq⟩ ↦ ⟨hx, by linarith⟩, fun ⟨hx, heq⟩ ↦ ⟨hx, by linarith⟩⟩
    rw [hset]
    exact hzero (y + m)

private lemma eRieszVariation_nonincRearr_le_of_pos {p α : ℝ} (hp : 1 ≤ p) (hα : 0 < α)
    (hα1 : α ≤ 1 - 1 / p) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    eRieszVariation p α (nonincRearr f a b) 0 (b - a) ≤ eRieszVariation p α f a b := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : 1 < p := by
    have h1p : 1 / p < 1 := by linarith
    exact (div_lt_one hp0).mp h1p
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [sub_self, eRieszVariation_eq_zero_of_le hp0 _ le_rfl]
    exact bot_le
  by_cases hBV : MemRieszBV p α f a b
  · have hf_cont : ContinuousOn f (Icc a b) := hBV.continuousOn hp hα
    let f_abs : ℝ → ℝ := fun x ↦ |f x|
    have hf_abs_cont : ContinuousOn f_abs (Icc a b) := hf_cont.abs
    have hf_abs_bdd : BddAbove ((fun x ↦ |f_abs x|) '' Icc a b) :=
      (isCompact_Icc.image_of_continuousOn hf_abs_cont.abs).bddAbove
    have heps_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
    choose g hg_cont hg_bd hg_lip hg_zero using fun n : ℕ ↦
      exists_approx_null_levelSets hab_lt hf_abs_cont (hε_pos n)
    let F : ℕ → ℝ → ℝ := fun n ↦ f_abs + g n
    have hF_cont : ∀ n : ℕ, ContinuousOn (F n) (Icc a b) :=
      fun n ↦ hf_abs_cont.add (hg_cont n)
    have hF_bdd : ∀ n : ℕ, BddAbove ((fun x ↦ |F n x|) '' Icc a b) :=
      fun n ↦ (isCompact_Icc.image_of_continuousOn (hF_cont n).abs).bddAbove
    have hF_tend : ∀ t ∈ Icc 0 (b - a),
        Tendsto (fun n ↦ nonincRearr (F n) a b t) atTop (𝓝 (nonincRearr f a b t)) := by
      have hlim : Tendsto (fun n ↦ ε n * (b - a)) atTop (𝓝 0) := by
        simpa only [zero_mul] using heps_tend.mul_const (b - a)
      intro t ht
      rw [← nonincRearr_abs f a b t]
      refine tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim)
      rw [Real.dist_eq]
      exact abs_nonincRearr_sub_le hab_lt.le (hF_bdd n) hf_abs_bdd
        (fun x hx ↦ by
          have hsub : F n x - f_abs x = g n x := by simp [F]
          rw [hsub, abs_of_nonneg (hg_bd n x hx).1]
          exact (hg_bd n x hx).2) ht
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ_real : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    have hc_tend : Tendsto (fun n : ℕ ↦ ε n * (b - a) ^ (1 - α)) atTop (𝓝 0) := by
      simpa only [zero_mul] using heps_tend.mul_const ((b - a) ^ (1 - α))
    have hev_le : ∀ᶠ n in atTop, ε n * (b - a) ^ (1 - α) ≤ (δ : ℝ) :=
      (hc_tend.eventually (gt_mem_nhds hδ_real)).mono fun _ hn ↦ hn.le
    refine eRieszVariation_le_of_tendsto hp0.le hF_tend (hev_le.mono fun n hn ↦ ?_)
    have hF_le : eRieszVariation p α (nonincRearr (F n) a b) 0 (b - a) ≤
        eRieszVariation p α (F n) a b :=
      eRieszVariation_nonincRearr_le_of_null_levelSets hp1 hα hab_lt.le (hF_cont n)
        (fun x hx ↦ add_nonneg (abs_nonneg _) (hg_bd n x hx).1) (fun y _ ↦ hg_zero n y)
    have hgn_le : eRieszVariation p α (g n) a b ≤ (δ : ℝ≥0∞) := by
      calc eRieszVariation p α (g n) a b
          ≤ ENNReal.ofReal (ε n * (b - a) ^ (1 - α)) :=
            eRieszVariation_le_of_lipschitz hp hα1 hab_lt.le (hε_pos n).le (hg_lip n)
        _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hn
        _ = (δ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    calc eRieszVariation p α (nonincRearr (F n) a b) 0 (b - a)
        ≤ eRieszVariation p α (F n) a b := hF_le
      _ ≤ eRieszVariation p α f_abs a b + eRieszVariation p α (g n) a b :=
          eRieszVariation_add_le hp α f_abs (g n) a b
      _ ≤ eRieszVariation p α f a b + (δ : ℝ≥0∞) :=
          add_le_add (eRieszVariation_abs_le hp0.le α f a b) hgn_le
  · rw [memRieszBV_iff, not_ne_iff] at hBV
    rw [hBV]
    exact le_top

/-- One-dimensional fractional Pólya–Szegő principle: for $1 \le p < \infty$,
$0 \le \alpha \le 1 - 1 / p$, and any $f : \mathbb{R} \to \mathbb{R}$ on $[a, b]$,
$\mathcal{V}_p^\alpha(f^*; [0, b - a]) \le \mathcal{V}_p^\alpha(f; [a, b])$. -/
theorem eRieszVariation_nonincRearr_le {p α : ℝ} (hp : 1 ≤ p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 - 1 / p) (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    eRieszVariation p α (nonincRearr f a b) 0 (b - a) ≤ eRieszVariation p α f a b := by
  rcases hα0.eq_or_lt with rfl | hα_pos
  · exact eRieszVariation_zero_nonincRearr_le hp f hab
  · exact eRieszVariation_nonincRearr_le_of_pos hp hα_pos hα1 hab

/-- Real-valued fractional Pólya–Szegő inequality for functions in
$\mathcal{BV}_p^\alpha([a, b])$. -/
theorem rieszVariation_nonincRearr_le {p α : ℝ} (hp : 1 ≤ p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 - 1 / p) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hfBV : MemRieszBV p α f a b) :
    rieszVariation p α (nonincRearr f a b) 0 (b - a) ≤ rieszVariation p α f a b := by
  rw [rieszVariation_def, rieszVariation_def]
  exact ENNReal.toReal_mono (memRieszBV_iff.mp hfBV)
    (eRieszVariation_nonincRearr_le hp hα0 hα1 f hab)

/-- Non-increasing rearrangement preserves membership in $\mathcal{BV}_p^\alpha$. -/
theorem MemRieszBV.nonincRearr {p α : ℝ} (hp : 1 ≤ p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 - 1 / p) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hfBV : MemRieszBV p α f a b) :
    MemRieszBV p α (nonincRearr f a b) 0 (b - a) :=
  memRieszBV_iff.mpr <| ne_top_of_le_ne_top (memRieszBV_iff.mp hfBV)
    (eRieszVariation_nonincRearr_le hp hα0 hα1 f hab)

/-- Extended fractional Pólya–Szegő inequality for `eNonincRearr`. -/
theorem eRieszVariationENN_eNonincRearr_le {p α : ℝ} (hp : 1 ≤ p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 - 1 / p) (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    eRieszVariationENN p α (eNonincRearr f a b) 0 (b - a) ≤ eRieszVariation p α f a b := by
  rcases hα0.eq_or_lt with rfl | hα_pos
  · exact eRieszVariationENN_zero_eNonincRearr_le hp f hab
  · by_cases hBV : MemRieszBV p α f a b
    · have hbdd := hBV.bddAbove_abs hp hα_pos.le hab
      calc eRieszVariationENN p α (eNonincRearr f a b) 0 (b - a)
          = eRieszVariationENN p α (fun t ↦ ENNReal.ofReal (nonincRearr f a b t)) 0 (b - a) :=
            eRieszVariationENN_congr fun t ht ↦ (ofReal_nonincRearr_eq hbdd ht).symm
        _ = eRieszVariation p α (nonincRearr f a b) 0 (b - a) :=
            (eRieszVariation_eq_eRieszVariationENN_ofReal p α
              (fun _ _ ↦ nonincRearr_nonneg _ _ _ _)).symm
        _ ≤ eRieszVariation p α f a b := eRieszVariation_nonincRearr_le hp hα_pos.le hα1 f hab
    · rw [memRieszBV_iff, not_ne_iff] at hBV
      rw [hBV]
      exact le_top

/-! ### Modulus of $p$-continuity -/

/-- Taking absolute values does not increase `ePModulus` ($0 \le p$). -/
theorem ePModulus_abs_le {p : ℝ} (hp : 0 ≤ p) (f : ℝ → ℝ) (a b δ : ℝ) :
    ePModulus p (fun x ↦ |f x|) a b δ ≤ ePModulus p f a b δ := by
  rw [ePModulus_def, ePModulus_def]
  refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp)
  refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun h ↦ iSup_le fun hδ ↦ ?_
  refine le_trans ?_ (le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le v
    (le_iSup_of_le h (le_iSup_of_le hδ le_rfl)))))
  exact Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow (eOsc_abs_le f _) hp

private lemma ePModulus_nonincRearr_le_of_null_levelSets {p : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hf_nonneg : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hzero : ∀ y : ℝ, 0 ≤ y → volume (Icc a b ∩ {x | f x = y}) = 0) (δ : ℝ) :
    ePModulus p (nonincRearr f a b) 0 (b - a) δ ≤ ePModulus p f a b δ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [sub_self, ePModulus_eq_zero_of_le hp0 _ le_rfl]
    exact bot_le
  have hpow : ePModulus p (nonincRearr f a b) 0 (b - a) δ ^ p ≤ ePModulus p f a b δ ^ p := by
    rw [ePModulus_rpow hp0]
    refine iSup_le fun n ↦ iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun hfam ↦
      iSup_le fun hδ ↦ ?_
    obtain ⟨u', v', hfam', hlen, hosc⟩ :=
      exists_intervalFamily_of_null_levelSets hab_lt hf hf_nonneg hzero hfam
    calc ∑ j : Fin n, eOsc (nonincRearr f a b) (Icc (u j) (v j)) ^ p
        ≤ ∑ j : Fin n, eOsc f (Icc (u' j) (v' j)) ^ p :=
          Finset.sum_le_sum fun j _ ↦ ENNReal.rpow_le_rpow (hosc j) hp0.le
      _ ≤ ePModulus p f a b δ ^ p :=
          sum_le_ePModulus_rpow hp0 f hfam' fun j ↦ (hlen j).trans (hδ j)
  have h1 := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp0.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h1

/-- Rearrangement inequality for the extended modulus of $p$-continuity:
$\omega_{1 - 1/p}(f^*; \delta) \le \omega_{1 - 1/p}(f; \delta)$ for continuous $f$ on $[a, b]$
and $1 < p < \infty$. -/
theorem ePModulus_nonincRearr_le {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (δ : ℝ) :
    ePModulus p (nonincRearr f a b) 0 (b - a) δ ≤ ePModulus p f a b δ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [sub_self, ePModulus_eq_zero_of_le hp0 _ le_rfl]
    exact bot_le
  by_cases hfin : ePModulus p f a b δ = ⊤
  · rw [hfin]
    exact le_top
  let f_abs : ℝ → ℝ := fun x ↦ |f x|
  have hf_abs_cont : ContinuousOn f_abs (Icc a b) := hf.abs
  have hf_abs_bdd : BddAbove ((fun x ↦ |f_abs x|) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hf_abs_cont.abs).bddAbove
  have heps_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  choose g hg_cont hg_bd hg_lip hg_zero using fun n : ℕ ↦
    exists_approx_null_levelSets hab_lt hf_abs_cont (hε_pos n)
  let F : ℕ → ℝ → ℝ := fun n ↦ f_abs + g n
  have hF_cont : ∀ n : ℕ, ContinuousOn (F n) (Icc a b) := fun n ↦ hf_abs_cont.add (hg_cont n)
  have hF_bdd : ∀ n : ℕ, BddAbove ((fun x ↦ |F n x|) '' Icc a b) :=
    fun n ↦ (isCompact_Icc.image_of_continuousOn (hF_cont n).abs).bddAbove
  have hF_tend : ∀ t ∈ Icc 0 (b - a),
      Tendsto (fun n ↦ nonincRearr (F n) a b t) atTop (𝓝 (nonincRearr f a b t)) := by
    have hlim : Tendsto (fun n ↦ ε n * (b - a)) atTop (𝓝 0) := by
      simpa only [zero_mul] using heps_tend.mul_const (b - a)
    intro t ht
    rw [← nonincRearr_abs f a b t]
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim)
    rw [Real.dist_eq]
    exact abs_nonincRearr_sub_le hab_lt.le (hF_bdd n) hf_abs_bdd
      (fun x hx ↦ by
        have hsub : F n x - f_abs x = g n x := by simp [F]
        rw [hsub, abs_of_nonneg (hg_bd n x hx).1]
        exact (hg_bd n x hx).2) ht
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hη_real : 0 < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hc_tend : Tendsto (fun n : ℕ ↦ ε n * (b - a)) atTop (𝓝 0) := by
    simpa only [zero_mul] using heps_tend.mul_const (b - a)
  have hev_le : ∀ᶠ n in atTop, ε n * (b - a) ≤ (η : ℝ) :=
    (hc_tend.eventually (gt_mem_nhds hη_real)).mono fun _ hn ↦ hn.le
  have hB : ∀ᶠ n in atTop,
      ePModulus p (nonincRearr (F n) a b) 0 (b - a) δ ≤ ePModulus p f a b δ + (η : ℝ≥0∞) := by
    refine hev_le.mono fun n hn ↦ ?_
    have hF_le := ePModulus_nonincRearr_le_of_null_levelSets hp hab_lt.le (hF_cont n)
      (fun x hx ↦ add_nonneg (abs_nonneg _) (hg_bd n x hx).1) (fun y _ ↦ hg_zero n y) δ
    have hgn_le : ePModulus p (g n) a b δ ≤ (η : ℝ≥0∞) := by
      calc ePModulus p (g n) a b δ
          ≤ ENNReal.ofReal (ε n * (b - a)) :=
            ePModulus_le_of_lipschitz hp.le hab_lt.le (hε_pos n).le (hg_lip n)
        _ ≤ ENNReal.ofReal (η : ℝ) := ENNReal.ofReal_le_ofReal hn
        _ = (η : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    calc ePModulus p (nonincRearr (F n) a b) 0 (b - a) δ
        ≤ ePModulus p (F n) a b δ := hF_le
      _ ≤ ePModulus p f_abs a b δ + ePModulus p (g n) a b δ :=
          ePModulus_add_le hp.le f_abs (g n) a b δ
      _ ≤ ePModulus p f a b δ + (η : ℝ≥0∞) :=
          add_le_add (ePModulus_abs_le hp0.le f a b δ) hgn_le
  exact (ePModulus_le_liminf_of_tendsto hp0.le hF_tend).trans
    (liminf_le_of_frequently_le' hB.frequently)

/-- Real-valued rearrangement inequality for the modulus of $p$-continuity
($1 < p < \infty$, $f \in C([a, b])$, finite `ePModulus p f a b δ`). -/
theorem pModulus_nonincRearr_le {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hfin : ePModulus p f a b δ ≠ ⊤) :
    pModulus p (nonincRearr f a b) 0 (b - a) δ ≤ pModulus p f a b δ := by
  rw [pModulus_def, pModulus_def]
  exact ENNReal.toReal_mono hfin (ePModulus_nonincRearr_le hp hab hf δ)

/-! ### Nonlinear Fredholm integral equations -/

/-- Nonlinear Fredholm integral operator of the first kind on $[0, 1]$:
`(K x)(s) = ∫ t in Icc 0 1, k s (x t)`. -/
noncomputable def fredholmIntegralOp (k : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, k s (x t)

/-- Explicit unfolding of `fredholmIntegralOp`. -/
theorem fredholmIntegralOp_def (k : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (s : ℝ) :
    fredholmIntegralOp k x s = ∫ t in Icc (0 : ℝ) 1, k s (x t) := by rfl

/-- Rearranging a bounded nonnegative measurable function on $[0, 1]$ preserves integrability
and the value of `fredholmIntegralOp k · s`. -/
theorem fredholmIntegralOp_nonincRearr_eq {k : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {s : ℝ}
    (hx : AEMeasurable x (volume.restrict (Icc 0 1)))
    (hbdd : BddAbove ((fun t ↦ |x t|) '' Icc 0 1))
    (hx_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t)
    (hint : IntegrableOn (fun t ↦ k s (x t)) (Icc 0 1)) :
    IntegrableOn (fun t ↦ k s (nonincRearr x 0 1 t)) (Icc 0 1) ∧
      fredholmIntegralOp k (nonincRearr x 0 1) s = fredholmIntegralOp k x s := by
  have hae : (fun t ↦ k s |x t|) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ k s (x t) :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
      dsimp only
      rw [abs_of_nonneg (hx_nonneg t ht)]
  have hint_abs : IntegrableOn (fun t ↦ k s |x t|) (Icc 0 1) := hint.congr_fun_ae hae.symm
  have hres := setIntegral_comp_nonincRearr_eq zero_le_one hx hbdd hint_abs
  rw [sub_zero] at hres
  refine ⟨hres.1, ?_⟩
  rw [fredholmIntegralOp_def, fredholmIntegralOp_def, hres.2]
  exact integral_congr_ae hae

/-- If $x \in \mathcal{BV}_p^\alpha([0, 1])$ is nonnegative, measurable, and solves
`fredholmIntegralOp k x = y` on $[0, 1]$, then its non-increasing rearrangement `nonincRearr x 0 1`
is an antitone solution in $\mathcal{BV}_p^\alpha([0, 1])$ (and continuous when $\alpha > 0$). -/
theorem fredholm_solution_memRieszBV_nonincRearr {p α : ℝ} (hp : 1 ≤ p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 - 1 / p) {k : ℝ → ℝ → ℝ} {x y : ℝ → ℝ}
    (hxBV : MemRieszBV p α x 0 1) (hx : AEMeasurable x (volume.restrict (Icc 0 1)))
    (hx_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x t)
    (hsol : ∀ s ∈ Icc (0 : ℝ) 1,
      IntegrableOn (fun t ↦ k s (x t)) (Icc 0 1) ∧ fredholmIntegralOp k x s = y s) :
    MemRieszBV p α (nonincRearr x 0 1) 0 1 ∧
      AntitoneOn (nonincRearr x 0 1) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        IntegrableOn (fun t ↦ k s (nonincRearr x 0 1 t)) (Icc 0 1) ∧
          fredholmIntegralOp k (nonincRearr x 0 1) s = y s) ∧
      (0 < α → ContinuousOn (nonincRearr x 0 1) (Icc 0 1)) := by
  have hbdd : BddAbove ((fun t ↦ |x t|) '' Icc 0 1) :=
    hxBV.bddAbove_abs hp hα0 zero_le_one
  have hBV_rearr : MemRieszBV p α (nonincRearr x 0 1) 0 1 := by
    simpa only [sub_zero] using hxBV.nonincRearr hp hα0 hα1 zero_le_one
  have hanti : AntitoneOn (nonincRearr x 0 1) (Icc 0 1) := by
    simpa only [sub_zero] using antitoneOn_nonincRearr hbdd
  refine ⟨hBV_rearr, hanti, fun s hs ↦ ?_, fun hα ↦ hBV_rearr.continuousOn hp hα⟩
  have hrearr := fredholmIntegralOp_nonincRearr_eq hx hbdd hx_nonneg (hsol s hs).1
  exact ⟨hrearr.1, hrearr.2.trans (hsol s hs).2⟩

/-- Uniqueness modulo rearrangements for nonlinear Fredholm integral equations in
$\mathcal{BV}_p^\alpha([0, 1])$: if `fredholmIntegralOp k` is injective on integrable nonnegative
antitone functions in $\mathcal{BV}_p^\alpha([0, 1])$, then any two nonnegative measurable
solutions $x_1, x_2 \in \mathcal{BV}_p^\alpha([0, 1])$ have the same non-increasing rearrangement
on $[0, 1]$. -/
theorem fredholm_unique_mod_rearr {p α : ℝ} (hp : 1 ≤ p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 - 1 / p) {k : ℝ → ℝ → ℝ} {y x₁ x₂ : ℝ → ℝ}
    (hinj : ∀ u₁ u₂ : ℝ → ℝ,
      MemRieszBV p α u₁ 0 1 → MemRieszBV p α u₂ 0 1 →
      AntitoneOn u₁ (Icc 0 1) → AntitoneOn u₂ (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u₁ t) → (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u₂ t) →
      (∀ s ∈ Icc (0 : ℝ) 1, IntegrableOn (fun t ↦ k s (u₁ t)) (Icc 0 1)) →
      (∀ s ∈ Icc (0 : ℝ) 1, IntegrableOn (fun t ↦ k s (u₂ t)) (Icc 0 1)) →
      EqOn (fredholmIntegralOp k u₁) (fredholmIntegralOp k u₂) (Icc 0 1) →
      EqOn u₁ u₂ (Icc 0 1))
    (hx₁BV : MemRieszBV p α x₁ 0 1) (hx₁ : AEMeasurable x₁ (volume.restrict (Icc 0 1)))
    (hx₁_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x₁ t)
    (hsol₁ : ∀ s ∈ Icc (0 : ℝ) 1,
      IntegrableOn (fun t ↦ k s (x₁ t)) (Icc 0 1) ∧ fredholmIntegralOp k x₁ s = y s)
    (hx₂BV : MemRieszBV p α x₂ 0 1) (hx₂ : AEMeasurable x₂ (volume.restrict (Icc 0 1)))
    (hx₂_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ x₂ t)
    (hsol₂ : ∀ s ∈ Icc (0 : ℝ) 1,
      IntegrableOn (fun t ↦ k s (x₂ t)) (Icc 0 1) ∧ fredholmIntegralOp k x₂ s = y s) :
    EqOn (nonincRearr x₁ 0 1) (nonincRearr x₂ 0 1) (Icc 0 1) := by
  obtain ⟨hBV₁, hanti₁, hsol₁', _⟩ :=
    fredholm_solution_memRieszBV_nonincRearr hp hα0 hα1 hx₁BV hx₁ hx₁_nonneg hsol₁
  obtain ⟨hBV₂, hanti₂, hsol₂', _⟩ :=
    fredholm_solution_memRieszBV_nonincRearr hp hα0 hα1 hx₂BV hx₂ hx₂_nonneg hsol₂
  exact hinj (nonincRearr x₁ 0 1) (nonincRearr x₂ 0 1) hBV₁ hBV₂ hanti₁ hanti₂
    (fun t _ ↦ nonincRearr_nonneg _ _ _ _) (fun t _ ↦ nonincRearr_nonneg _ _ _ _)
    (fun s hs ↦ (hsol₁' s hs).1) (fun s hs ↦ (hsol₂' s hs).1)
    (fun s hs ↦ (hsol₁' s hs).2.trans (hsol₂' s hs).2.symm)

end Papers.arxiv_2607_03450
