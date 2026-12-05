module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.CheckerboardVaryingPrior

/-!
# Marked Alphabet, Transition-Mark Law, and Coupling Map for the Varying-Coefficient Checkerboard

Definitions and basic probability properties for the parameter-free marked coupling of Section
4.2.4 of `arXiv:2610.10860`:
* fixed-law alphabet `RRFixedAlpha D` and full transition-mark alphabet `RRSymbol D`;
* clamped single-transition mark weights `rrFixedPMF`, `rrSymbolPMF`, and probability law
  `rrSymbolMeasure`;
* uniform ancillary space `RRAncSpace m D`, ancillary law `rrAncMeasure`, region tracker
  `regionSeq`, refresh search `nextRefreshIdx`/`prevRefreshIdx`, and parameter-free reconstruction
  map `reconMap` and Markov kernel `reconKernel`.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. Mark alphabet and single-transition mark law -/

section MarkAlphabet

/-- Fixed-law marks: non-refresh event or a control-block index with parity bit. -/
inductive RRFixedAlpha (D : ℕ) : Type
  | noRefresh : RRFixedAlpha D
  | controlMark : Fin (rrM D) → Bool → RRFixedAlpha D
  deriving DecidableEq

/-- Equivalence between `RRFixedAlpha D` and `Unit ⊕ (Fin (rrM D) × Bool)`. -/
def rrFixedAlphaEquiv (D : ℕ) : RRFixedAlpha D ≃ Unit ⊕ (Fin (rrM D) × Bool) where
  toFun
    | .noRefresh => Sum.inl ()
    | .controlMark e b => Sum.inr (e, b)
  invFun
    | Sum.inl () => .noRefresh
    | Sum.inr (e, b) => .controlMark e b
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨⟩ | ⟨e, b⟩ <;> rfl

lemma rrFixedAlphaEquiv_symm_inl (D : ℕ) :
    (rrFixedAlphaEquiv D).symm (Sum.inl ()) = .noRefresh := by
  rw [rrFixedAlphaEquiv]; rfl

lemma rrFixedAlphaEquiv_symm_inr (D : ℕ) (e : Fin (rrM D)) (b : Bool) :
    (rrFixedAlphaEquiv D).symm (Sum.inr (e, b)) = .controlMark e b := by
  rw [rrFixedAlphaEquiv]; rfl

instance instFintypeRRFixedAlpha (D : ℕ) : Fintype (RRFixedAlpha D) :=
  Fintype.ofEquiv (Unit ⊕ (Fin (rrM D) × Bool)) (rrFixedAlphaEquiv D).symm

instance instMeasurableSpaceRRFixedAlpha (D : ℕ) : MeasurableSpace (RRFixedAlpha D) := ⊤

instance instDiscreteMeasurableSpaceRRFixedAlpha (D : ℕ) :
    DiscreteMeasurableSpace (RRFixedAlpha D) := ⟨fun _ ↦ trivial⟩

/-- Full transition-mark alphabet: fixed marks (`Sum.inl`) plus hidden-block parity marks
(`Sum.inr`). -/
abbrev RRSymbol (D : ℕ) : Type :=
  RRFixedAlpha D ⊕ (Fin (rrM D) × Bool)

lemma measurableSingletonClass_rrSymbol (D : ℕ) :
    MeasurableSingletonClass (RRSymbol D) :=
  ⟨by rintro (a | b) <;> rw [← Set.image_singleton]
      · exact (measurableSet_singleton a).inl_image
      · exact (measurableSet_singleton b).inr_image⟩

/-- Indicator of whether a transition mark represents a refresh (`true`) or non-refresh (`false`).
-/
def rrSymbolRefresh {D : ℕ} : RRSymbol D → Bool
  | Sum.inl .noRefresh => false
  | Sum.inl (.controlMark _ _) => true
  | Sum.inr _ => true

/-- Decoded block index and parity bit of a refresh mark, or `none` for `.noRefresh`. -/
def rrSymbolBlockPar {D : ℕ} (hD : 8 ∣ D) : RRSymbol D → Option (BlockIdx D × Bool)
  | Sum.inl .noRefresh => none
  | Sum.inl (.controlMark e b) => some (blockSplitEquiv D hD (Sum.inl e), b)
  | Sum.inr (e, b) => some (blockSplitEquiv D hD (Sum.inr e), b)

@[simp]
lemma rrSymbolRefresh_inl_noRefresh (D : ℕ) :
    rrSymbolRefresh (Sum.inl (RRFixedAlpha.noRefresh : RRFixedAlpha D)) = false := by
  rw [rrSymbolRefresh]

@[simp]
lemma rrSymbolRefresh_inl_controlMark {D : ℕ} (e : Fin (rrM D)) (b : Bool) :
    rrSymbolRefresh (Sum.inl (RRFixedAlpha.controlMark e b)) = true := by
  rw [rrSymbolRefresh]

@[simp]
lemma rrSymbolRefresh_inr {D : ℕ} (eb : Fin (rrM D) × Bool) :
    rrSymbolRefresh (Sum.inr eb : RRSymbol D) = true := by
  rw [rrSymbolRefresh]

lemma rrSymbolRefresh_eq_false_iff {D : ℕ} (y : RRSymbol D) :
    rrSymbolRefresh y = false ↔ y = Sum.inl .noRefresh := by
  rcases y with (⟨⟩ | ⟨e, b⟩) | ⟨e, b⟩ <;> simp

@[simp]
lemma rrSymbolBlockPar_inl_noRefresh {D : ℕ} (hD : 8 ∣ D) :
    rrSymbolBlockPar hD (Sum.inl .noRefresh) = none := by
  rw [rrSymbolBlockPar]

@[simp]
lemma rrSymbolBlockPar_inl_controlMark {D : ℕ} (hD : 8 ∣ D) (e : Fin (rrM D)) (b : Bool) :
    rrSymbolBlockPar hD (Sum.inl (.controlMark e b)) =
      some (blockSplitEquiv D hD (Sum.inl e), b) := by
  rw [rrSymbolBlockPar]

@[simp]
lemma rrSymbolBlockPar_inr {D : ℕ} (hD : 8 ∣ D) (e : Fin (rrM D)) (b : Bool) :
    rrSymbolBlockPar hD (Sum.inr (e, b)) = some (blockSplitEquiv D hD (Sum.inr e), b) := by
  rw [rrSymbolBlockPar]

/-- Equivalence identifying `RRSymbol D` with `Unit ⊕ (BlockIdx D × Bool)`. -/
def rrSymbolEquiv (D : ℕ) (hD : 8 ∣ D) : RRSymbol D ≃ Unit ⊕ (BlockIdx D × Bool) where
  toFun
    | Sum.inl .noRefresh => Sum.inl ()
    | Sum.inl (.controlMark e b) => Sum.inr (blockSplitEquiv D hD (Sum.inl e), b)
    | Sum.inr (e, b) => Sum.inr (blockSplitEquiv D hD (Sum.inr e), b)
  invFun
    | Sum.inl () => Sum.inl .noRefresh
    | Sum.inr (eb, b) => match (blockSplitEquiv D hD).symm eb with
      | Sum.inl e => Sum.inl (.controlMark e b)
      | Sum.inr e => Sum.inr (e, b)
  left_inv y := by
    rcases y with (⟨⟩ | ⟨e, b⟩) | ⟨e, b⟩ <;> simp [Equiv.symm_apply_apply]
  right_inv x := by
    rcases x with ⟨⟩ | ⟨eb, b⟩
    · rfl
    · dsimp
      cases h : (blockSplitEquiv D hD).symm eb with
      | inl e =>
        have heb : eb = (blockSplitEquiv D hD) (Sum.inl e) := (Equiv.symm_apply_eq _).mp h
        simp [heb]
      | inr e =>
        have heb : eb = (blockSplitEquiv D hD) (Sum.inr e) := (Equiv.symm_apply_eq _).mp h
        simp [heb]

lemma rrSymbolBlockPar_eq_some_iff {D : ℕ} (hD : 8 ∣ D) (y : RRSymbol D)
    (p : BlockIdx D × Bool) :
    rrSymbolBlockPar hD y = some p ↔ y = (rrSymbolEquiv D hD).symm (Sum.inr p) := by
  have heq : rrSymbolBlockPar hD y =
      match rrSymbolEquiv D hD y with
      | Sum.inl () => none
      | Sum.inr q => some q := by
    rcases y with (⟨⟩ | ⟨e, b⟩) | ⟨e, b⟩ <;> simp [rrSymbolEquiv]
  rw [heq]
  constructor
  · intro h
    cases hy : rrSymbolEquiv D hD y with
    | inl u => simp [hy] at h
    | inr q =>
      rw [hy] at h
      obtain rfl := Option.some.inj h
      exact (Equiv.eq_symm_apply _).mpr hy
  · rintro rfl
    simp [Equiv.apply_symm_apply]

lemma rrSymbolRefresh_equiv_inr {D : ℕ} (hD : 8 ∣ D) (p : BlockIdx D × Bool) :
    rrSymbolRefresh ((rrSymbolEquiv D hD).symm (Sum.inr p)) = true := by
  dsimp only [rrSymbolEquiv]
  cases h : (blockSplitEquiv D hD).symm p.1 <;> simp [h]

/-- Clamping onto `[-1, 1]`. -/
def clampUnit (x : ℝ) : ℝ := max (-1 : ℝ) (min 1 x)

lemma clampUnit_def (x : ℝ) : clampUnit x = max (-1 : ℝ) (min 1 x) := by rw [clampUnit]

lemma abs_clampUnit_le_one (x : ℝ) : |clampUnit x| ≤ 1 := by
  rw [clampUnit_def, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clampUnit_eq_self {x : ℝ} (hx : |x| ≤ 1) : clampUnit x = x := by
  rw [abs_le] at hx
  rw [clampUnit_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Fixed-alphabet probability weights for the rare-refresh marked transition. -/
noncomputable def rrFixedPMF (R D : ℕ) (c : ℝ) : RRFixedAlpha D → ℝ
  | .noRefresh => 1 - 1 / (R : ℝ)
  | .controlMark _ b =>
      (1 / (R : ℝ)) * (1 / (2 * (rrM D : ℝ))) *
        (if b then (1 + clampUnit c) / 2 else (1 - clampUnit c) / 2)

lemma rrFixedPMF_noRefresh (R D : ℕ) (c : ℝ) :
    rrFixedPMF R D c .noRefresh = 1 - 1 / (R : ℝ) := by
  rw [rrFixedPMF]

lemma rrFixedPMF_controlMark (R D : ℕ) (c : ℝ) (e : Fin (rrM D)) (b : Bool) :
    rrFixedPMF R D c (.controlMark e b) =
      (1 / (R : ℝ)) * (1 / (2 * (rrM D : ℝ))) *
        (if b then (1 + clampUnit c) / 2 else (1 - clampUnit c) / 2) := by
  rw [rrFixedPMF]

/-- Full single-transition mark distribution weight on `RRSymbol D`. -/
noncomputable def rrSymbolPMF (R D : ℕ) (c : ℝ) (u : Fin (rrM D) → ℝ) : RRSymbol D → ℝ
  | Sum.inl a => rrFixedPMF R D c a
  | Sum.inr (e, b) =>
      (1 / (R : ℝ)) * (1 / (2 * (rrM D : ℝ))) *
        (if b then (1 + clampUnit (u e)) / 2 else (1 - clampUnit (u e)) / 2)

lemma rrSymbolPMF_inl (R D : ℕ) (c : ℝ) (u : Fin (rrM D) → ℝ) (a : RRFixedAlpha D) :
    rrSymbolPMF R D c u (Sum.inl a) = rrFixedPMF R D c a := by
  rw [rrSymbolPMF]

lemma rrSymbolPMF_inl_noRefresh (R D : ℕ) (c : ℝ) (u : Fin (rrM D) → ℝ) :
    rrSymbolPMF R D c u (Sum.inl .noRefresh) = 1 - 1 / (R : ℝ) := by
  rw [rrSymbolPMF, rrFixedPMF]

lemma rrSymbolPMF_inl_controlMark (R D : ℕ) (c : ℝ) (u : Fin (rrM D) → ℝ)
    (e : Fin (rrM D)) (b : Bool) :
    rrSymbolPMF R D c u (Sum.inl (.controlMark e b)) =
      (1 / (R : ℝ)) * (1 / (2 * (rrM D : ℝ))) *
        (if b then (1 + clampUnit c) / 2 else (1 - clampUnit c) / 2) := by
  rw [rrSymbolPMF, rrFixedPMF]

lemma rrSymbolPMF_inr (R D : ℕ) (c : ℝ) (u : Fin (rrM D) → ℝ) (e : Fin (rrM D)) (b : Bool) :
    rrSymbolPMF R D c u (Sum.inr (e, b)) =
      (1 / (R : ℝ)) * (1 / (2 * (rrM D : ℝ))) *
        (if b then (1 + clampUnit (u e)) / 2 else (1 - clampUnit (u e)) / 2) := by
  rw [rrSymbolPMF]

lemma rrSymbolPMF_blockPar {R D : ℕ} (hD : 8 ∣ D) {c : ℝ} (hc : |c| ≤ 1)
    {u : Fin (rrM D) → ℝ} (hu : ∀ e, |u e| ≤ 1) {y : RRSymbol D} {eb : BlockIdx D}
    {par : Bool} (hy : rrSymbolBlockPar hD y = some (eb, par)) :
    rrSymbolPMF R D c u y =
      (1 / (R : ℝ)) * (1 / (2 * (rrM D : ℝ))) *
        (if par then (1 + splitTheta D hD c u eb) / 2
          else (1 - splitTheta D hD c u eb) / 2) := by
  rcases y with (⟨⟩ | ⟨e, b⟩) | ⟨e, b⟩
  · simp at hy
  · simp only [rrSymbolBlockPar_inl_controlMark, Option.some.injEq, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    rw [rrSymbolPMF_inl_controlMark, clampUnit_eq_self hc, splitTheta_inl]
  · simp only [rrSymbolBlockPar_inr, Option.some.injEq, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    rw [rrSymbolPMF_inr, clampUnit_eq_self (hu e), splitTheta_inr]

lemma rrSymbolPMF_nonneg {R D : ℕ} (h : Assumption1 R D) (c : ℝ) (u : Fin (rrM D) → ℝ)
    (y : RRSymbol D) : 0 ≤ rrSymbolPMF R D c u y := by
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hRpos : (0 : ℝ) < R := h.R_pos_real
  have hMpos : (0 : ℝ) < rrM D := by exact_mod_cast one_le_rrM h
  rcases y with (⟨⟩ | ⟨e, b⟩) | ⟨e, b⟩
  · rw [rrSymbolPMF_inl_noRefresh, sub_nonneg, div_le_one hRpos]; linarith
  · have hc := abs_le.mp (abs_clampUnit_le_one c)
    rw [rrSymbolPMF_inl_controlMark]
    refine mul_nonneg (by positivity) ?_
    split_ifs <;> linarith
  · have hu := abs_le.mp (abs_clampUnit_le_one (u e))
    rw [rrSymbolPMF_inr]
    refine mul_nonneg (by positivity) ?_
    split_ifs <;> linarith

lemma sum_rrFixedPMF {R D : ℕ} (h : Assumption1 R D) (c : ℝ) :
    ∑ a : RRFixedAlpha D, rrFixedPMF R D c a = 1 - 1 / (2 * (R : ℝ)) := by
  rw [← Equiv.sum_comp (rrFixedAlphaEquiv D).symm, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type]
  have hRne : (R : ℝ) ≠ 0 := h.R_pos_real.ne'
  have hMne : (rrM D : ℝ) ≠ 0 := by
    have : 1 ≤ rrM D := one_le_rrM h
    positivity
  have hctrl : ∑ e : Fin (rrM D), ∑ b : Bool,
      rrFixedPMF R D c ((rrFixedAlphaEquiv D).symm (Sum.inr (e, b))) = 1 / (2 * (R : ℝ)) := by
    have hpt (e : Fin (rrM D)) :
        ∑ b : Bool, rrFixedPMF R D c (.controlMark e b) =
          (1 / (R : ℝ)) * (1 / (2 * (rrM D : ℝ))) := by
      rw [Fintype.sum_bool]
      simp only [rrFixedPMF, ↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [rrFixedAlphaEquiv_symm_inr, hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [rrFixedAlphaEquiv_symm_inl,
    show rrFixedPMF R D c .noRefresh = 1 - 1 / (R : ℝ) from by rw [rrFixedPMF], hctrl]
  ring

lemma sum_rrSymbolPMF {R D : ℕ} (h : Assumption1 R D) (c : ℝ) (u : Fin (rrM D) → ℝ) :
    ∑ y : RRSymbol D, rrSymbolPMF R D c u y = 1 := by
  rw [Fintype.sum_sum_type]
  have hfix : ∑ a : RRFixedAlpha D, rrSymbolPMF R D c u (Sum.inl a) = 1 - 1 / (2 * (R : ℝ)) := by
    simpa only [rrSymbolPMF] using sum_rrFixedPMF h c
  have hRne : (R : ℝ) ≠ 0 := h.R_pos_real.ne'
  have hMne : (rrM D : ℝ) ≠ 0 := by
    have : 1 ≤ rrM D := one_le_rrM h
    positivity
  have hhid : ∑ p : Fin (rrM D) × Bool, rrSymbolPMF R D c u (Sum.inr p) =
      1 / (2 * (R : ℝ)) := by
    rw [Fintype.sum_prod_type]
    have hpt (e : Fin (rrM D)) :
        ∑ b : Bool, rrSymbolPMF R D c u (Sum.inr (e, b)) =
          (1 / (R : ℝ)) * (1 / (2 * (rrM D : ℝ))) := by
      rw [Fintype.sum_bool]
      simp only [rrSymbolPMF_inr, ↓reduceIte, Bool.false_eq_true]
      ring
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hfix, hhid]
  ring

/-- Single-transition mark probability measure on `RRSymbol D`. -/
noncomputable def rrSymbolMeasure (R D : ℕ) (c : ℝ) (u : Fin (rrM D) → ℝ) :
    Measure (RRSymbol D) :=
  Measure.sum fun y : RRSymbol D ↦ ENNReal.ofReal (rrSymbolPMF R D c u y) • Measure.dirac y

lemma rrSymbolMeasure_def (R D : ℕ) (c : ℝ) (u : Fin (rrM D) → ℝ) :
    rrSymbolMeasure R D c u =
      Measure.sum fun y : RRSymbol D ↦
        ENNReal.ofReal (rrSymbolPMF R D c u y) • Measure.dirac y := by
  rw [rrSymbolMeasure]

lemma rrSymbolMeasure_apply_set {R D : ℕ} (c : ℝ) (u : Fin (rrM D) → ℝ)
    {s : Set (RRSymbol D)} (hs : MeasurableSet s) :
    rrSymbolMeasure R D c u s =
      ∑ y : RRSymbol D, Set.indicator s (fun z ↦ ENNReal.ofReal (rrSymbolPMF R D c u z)) y := by
  rw [rrSymbolMeasure_def, Measure.sum_apply _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases hy : y ∈ s <;> simp [hy]

@[simp]
lemma rrSymbolMeasure_singleton (R D : ℕ) (c : ℝ) (u : Fin (rrM D) → ℝ) (y : RRSymbol D) :
    rrSymbolMeasure R D c u {y} = ENNReal.ofReal (rrSymbolPMF R D c u y) := by
  have _ := measurableSingletonClass_rrSymbol D
  rw [rrSymbolMeasure_apply_set c u (measurableSet_singleton y), Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    simp [hz]
  · intro hz
    exact absurd (Finset.mem_univ y) hz

lemma rrSymbolMeasure_real_singleton {R D : ℕ} (h : Assumption1 R D) (c : ℝ)
    (u : Fin (rrM D) → ℝ) (y : RRSymbol D) :
    (rrSymbolMeasure R D c u).real {y} = rrSymbolPMF R D c u y := by
  rw [Measure.real, rrSymbolMeasure_singleton, ENNReal.toReal_ofReal (rrSymbolPMF_nonneg h c u y)]

lemma isProbabilityMeasure_rrSymbolMeasure {R D : ℕ} (h : Assumption1 R D) (c : ℝ)
    (u : Fin (rrM D) → ℝ) : IsProbabilityMeasure (rrSymbolMeasure R D c u) := by
  refine ⟨?_⟩
  rw [rrSymbolMeasure_apply_set c u MeasurableSet.univ]
  simp only [Set.indicator_univ,
    ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ rrSymbolPMF_nonneg h c u y),
    sum_rrSymbolPMF h c u, ENNReal.ofReal_one]

lemma rrSymbolMeasure_refresh_true {R D : ℕ} (h : Assumption1 R D) (c : ℝ)
    (u : Fin (rrM D) → ℝ) :
    rrSymbolMeasure R D c u {y : RRSymbol D | rrSymbolRefresh y = true} =
      ENNReal.ofReal (1 / (R : ℝ)) := by
  have _ := measurableSingletonClass_rrSymbol D
  have _ := isProbabilityMeasure_rrSymbolMeasure h c u
  let S := {y : RRSymbol D | rrSymbolRefresh y = true}
  have hS_eq : S = ({Sum.inl (.noRefresh : RRFixedAlpha D)} : Set (RRSymbol D))ᶜ := by
    ext y
    simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff, ← rrSymbolRefresh_eq_false_iff,
      Set.mem_ofPred_eq]
    cases rrSymbolRefresh y <;> simp
  have hS : MeasurableSet S := hS_eq ▸ (measurableSet_singleton _).compl
  have hcompl : Sᶜ = {Sum.inl (.noRefresh : RRFixedAlpha D)} := by
    rw [hS_eq, compl_compl]
  have hadd : rrSymbolMeasure R D c u S +
      rrSymbolMeasure R D c u {Sum.inl (.noRefresh : RRFixedAlpha D)} = 1 := by
    rw [← hcompl, measure_add_measure_compl hS, measure_univ]
  rw [rrSymbolMeasure_singleton, rrSymbolPMF_inl_noRefresh] at hadd
  have hR : (100 : ℝ) ≤ R := h.R_ge_hundred_real
  have hq0 : 0 ≤ 1 / (R : ℝ) := by positivity
  have hq1 : 1 / (R : ℝ) ≤ 1 := by
    rw [div_le_one h.R_pos_real]
    linarith
  have h1 : ENNReal.ofReal (1 - 1 / (R : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsum_top : ENNReal.ofReal (1 / (R : ℝ)) + ENNReal.ofReal (1 - 1 / (R : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]
  exact (ENNReal.add_left_inj h1).mp (hadd.trans hsum_top.symm)

end MarkAlphabet

/-! ### 2. Ancillary measure, coupling map `reconMap`, and kernel `reconKernel` -/

section CouplingMap

/-- Uniform probability measure on any nonempty finite measurable space. -/
noncomputable def unifMeas (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  Measure.sum fun x : α ↦ ((Fintype.card α : ℝ≥0∞)⁻¹) • Measure.dirac x

lemma unifMeas_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : α) :
    unifMeas α {x} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [unifMeas, Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype,
    Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

instance instIsProbabilityMeasureUnifMeas (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : IsProbabilityMeasure (unifMeas α) := by
  refine ⟨?_⟩
  rw [unifMeas, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- Ancillary randomness `(r₀, ancPar, ancInit, ancEnd)` for deterministic trajectory
reconstruction. -/
abbrev RRAncSpace (m D : ℕ) : Type :=
  Fin 2 × (Fin (m - 1) → Fin 2) × (Fin (D / 4) × Fin 2) × (Fin (D / 4) × Fin 2)

/-- Product of uniform ancillary probability laws on `RRAncSpace m D`. -/
noncomputable def rrAncMeasure (m D : ℕ) : Measure (RRAncSpace m D) :=
  (unifMeas (Fin 2)).prod
    ((Measure.pi fun _ : Fin (m - 1) ↦ unifMeas (Fin 2)).prod
      ((unifMeas (Fin (D / 4) × Fin 2)).prod (unifMeas (Fin (D / 4) × Fin 2))))

lemma rrAncMeasure_def (m D : ℕ) :
    rrAncMeasure m D =
      (unifMeas (Fin 2)).prod
        ((Measure.pi fun _ : Fin (m - 1) ↦ unifMeas (Fin 2)).prod
          ((unifMeas (Fin (D / 4) × Fin 2)).prod (unifMeas (Fin (D / 4) × Fin 2)))) := by
  rw [rrAncMeasure]

instance instIsProbabilityMeasureRrAncMeasure (m D : ℕ) [NeZero (D / 4)] :
    IsProbabilityMeasure (rrAncMeasure m D) := by
  rw [rrAncMeasure_def]
  infer_instance

/-- Region sequence `(r_t)_{t < m}` induced by initial region `r₀ : Fin 2` and refresh flags
`ref : Fin (m - 1) → Bool`. -/
def regionStep (m : ℕ) (r₀ : Fin 2) (ref : Fin (m - 1) → Bool) : ℕ → Fin 2
  | 0 => r₀
  | i + 1 =>
    if h : i < m - 1 then
      if ref ⟨i, h⟩ then 1 - regionStep m r₀ ref i else regionStep m r₀ ref i
    else regionStep m r₀ ref i

/-- Region sequence `(r_t)_{t : Fin m}` induced by `r₀` and `ref`. -/
def regionSeq (m : ℕ) (r₀ : Fin 2) (ref : Fin (m - 1) → Bool) (t : Fin m) : Fin 2 :=
  regionStep m r₀ ref t.1

lemma regionSeq_zero {m : ℕ} (hm : 1 ≤ m) (r₀ : Fin 2) (ref : Fin (m - 1) → Bool) :
    regionSeq m r₀ ref ⟨0, hm⟩ = r₀ := by
  rw [regionSeq, regionStep]

lemma regionSeq_succ {m : ℕ} (r₀ : Fin 2) (ref : Fin (m - 1) → Bool) (t : Fin (m - 1)) :
    regionSeq m r₀ ref ⟨t.1 + 1, by omega⟩ =
      if ref t then 1 - regionSeq m r₀ ref ⟨t.1, by omega⟩
      else regionSeq m r₀ ref ⟨t.1, by omega⟩ := by
  simp only [regionSeq, regionStep, t.2, ↓reduceDIte]

/-- Earliest refresh index `s ≥ t`, if any. -/
def nextRefreshIdx {m : ℕ} (ref : Fin (m - 1) → Bool) (t : Fin m) : Option (Fin (m - 1)) :=
  let S := Finset.univ.filter fun s : Fin (m - 1) ↦ t.1 ≤ s.1 ∧ ref s = true
  if hS : S.Nonempty then some (S.min' hS) else none

/-- Latest refresh index `s < t`, if any. -/
def prevRefreshIdx {m : ℕ} (ref : Fin (m - 1) → Bool) (t : Fin m) : Option (Fin (m - 1)) :=
  let S := Finset.univ.filter fun s : Fin (m - 1) ↦ s.1 < t.1 ∧ ref s = true
  if hS : S.Nonempty then some (S.max' hS) else none

lemma nextRefreshIdx_eq_some {m : ℕ} {ref : Fin (m - 1) → Bool} {t : Fin m} {s : Fin (m - 1)}
    (hs : nextRefreshIdx ref t = some s) :
    t.1 ≤ s.1 ∧ ref s = true ∧ ∀ s' : Fin (m - 1), t.1 ≤ s'.1 → ref s' = true → s ≤ s' := by
  classical
  dsimp only [nextRefreshIdx] at hs
  split_ifs at hs with hS
  obtain rfl := Option.some.inj hs
  have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hS)
  refine ⟨hmem.2.1, hmem.2.2, fun s' hs't hs'ref ↦ ?_⟩
  exact Finset.min'_le _ s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs't, hs'ref⟩)

lemma nextRefreshIdx_eq_none_iff {m : ℕ} (ref : Fin (m - 1) → Bool) (t : Fin m) :
    nextRefreshIdx ref t = none ↔ ∀ s : Fin (m - 1), t.1 ≤ s.1 → ref s = false := by
  classical
  dsimp only [nextRefreshIdx]
  split_ifs with hS
  · constructor
    · intro h; simp at h
    · intro h
      obtain ⟨s, hs⟩ := hS
      have hm := (Finset.mem_filter.mp hs).2
      have hfalse := h s hm.1
      simp [hm.2] at hfalse
  · refine ⟨fun _ s hst ↦ ?_, fun _ ↦ rfl⟩
    rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hS
    by_contra hnot
    have htrue : ref s = true := by cases h : ref s <;> simp [h] at hnot ⊢
    exact hS s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, htrue⟩)

lemma prevRefreshIdx_eq_some {m : ℕ} {ref : Fin (m - 1) → Bool} {t : Fin m} {s : Fin (m - 1)}
    (hs : prevRefreshIdx ref t = some s) :
    s.1 < t.1 ∧ ref s = true ∧ ∀ s' : Fin (m - 1), s'.1 < t.1 → ref s' = true → s' ≤ s := by
  classical
  dsimp only [prevRefreshIdx] at hs
  split_ifs at hs with hS
  obtain rfl := Option.some.inj hs
  have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hS)
  refine ⟨hmem.2.1, hmem.2.2, fun s' hs't hs'ref ↦ ?_⟩
  exact Finset.le_max' _ s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs't, hs'ref⟩)

lemma prevRefreshIdx_eq_none_iff {m : ℕ} (ref : Fin (m - 1) → Bool) (t : Fin m) :
    prevRefreshIdx ref t = none ↔ ∀ s : Fin (m - 1), s.1 < t.1 → ref s = false := by
  classical
  dsimp only [prevRefreshIdx]
  split_ifs with hS
  · constructor
    · intro h; simp at h
    · intro h
      obtain ⟨s, hs⟩ := hS
      have hm := (Finset.mem_filter.mp hs).2
      have hfalse := h s hm.1
      simp [hm.2] at hfalse
  · refine ⟨fun _ s hst ↦ ?_, fun _ ↦ rfl⟩
    rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hS
    by_contra hnot
    have htrue : ref s = true := by cases h : ref s <;> simp [h] at hnot ⊢
    exact hS s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, htrue⟩)

lemma nextRefreshIdx_self {m : ℕ} {ref : Fin (m - 1) → Bool} {t : Fin (m - 1)}
    (ht : ref t = true) :
    nextRefreshIdx ref ⟨t.1, by omega⟩ = some t := by
  classical
  dsimp only [nextRefreshIdx]
  have hne : (Finset.univ.filter fun s : Fin (m - 1) ↦ t.1 ≤ s.1 ∧ ref s = true).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ht⟩⟩
  simp only [hne, ↓reduceDIte]
  congr 1
  refine le_antisymm
    (Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ht⟩)) ?_
  have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  exact Fin.mk_le_mk.mpr hmem.2.1

lemma prevRefreshIdx_self {m : ℕ} {ref : Fin (m - 1) → Bool} {t : Fin (m - 1)}
    (ht : ref t = true) :
    prevRefreshIdx ref ⟨t.1 + 1, by omega⟩ = some t := by
  classical
  dsimp only [prevRefreshIdx]
  have hne : (Finset.univ.filter fun s : Fin (m - 1) ↦ s.1 < t.1 + 1 ∧ ref s = true).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _, ht⟩⟩
  simp only [hne, ↓reduceDIte]
  congr 1
  refine le_antisymm ?_
    (Finset.le_max' _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _, ht⟩))
  have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
  exact Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hmem.2.1)

lemma nextRefreshIdx_step_of_false {m : ℕ} {ref : Fin (m - 1) → Bool} {t : Fin (m - 1)}
    (hf : ref t = false) :
    nextRefreshIdx ref ⟨t.1, by omega⟩ = nextRefreshIdx ref ⟨t.1 + 1, by omega⟩ := by
  classical
  dsimp only [nextRefreshIdx]
  have hset : (Finset.univ.filter fun s : Fin (m - 1) ↦ t.1 ≤ s.1 ∧ ref s = true) =
      Finset.univ.filter fun s : Fin (m - 1) ↦ t.1 + 1 ≤ s.1 ∧ ref s = true := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hts, hsref⟩
      refine ⟨?_, hsref⟩
      by_contra hlt
      have heq : s = t := Fin.ext (by omega)
      subst heq
      simp [hf] at hsref
    · rintro ⟨hts, hsref⟩
      exact ⟨Nat.le_trans (Nat.le_succ _) hts, hsref⟩
  simp_rw [hset]

lemma prevRefreshIdx_step_of_false {m : ℕ} {ref : Fin (m - 1) → Bool} {t : Fin (m - 1)}
    (hf : ref t = false) :
    prevRefreshIdx ref ⟨t.1, by omega⟩ = prevRefreshIdx ref ⟨t.1 + 1, by omega⟩ := by
  classical
  dsimp only [prevRefreshIdx]
  have hset : (Finset.univ.filter fun s : Fin (m - 1) ↦ s.1 < t.1 ∧ ref s = true) =
      Finset.univ.filter fun s : Fin (m - 1) ↦ s.1 < t.1 + 1 ∧ ref s = true := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hst, hsref⟩
      exact ⟨Nat.lt_trans hst (Nat.lt_succ_self _), hsref⟩
    · rintro ⟨hst, hsref⟩
      refine ⟨?_, hsref⟩
      by_contra hge
      have heq : s = t := Fin.ext (by omega)
      subst heq
      simp [hf] at hsref
  simp_rw [hset]

/-- Parameter-free deterministic coupling map sending marked sequence `y` and ancillary
randomness `anc` to a checkerboard trajectory on `Fin m → CheckerboardState D`. -/
def reconMap (D m : ℕ) (hD : 8 ∣ D) (y : Fin (m - 1) → RRSymbol D) (anc : RRAncSpace m D) :
    Fin m → CheckerboardState D :=
  let r₀ := anc.1
  let ancPar := anc.2.1
  let ancInit := anc.2.2.1
  let ancEnd := anc.2.2.2
  let ref : Fin (m - 1) → Bool := fun s ↦ rrSymbolRefresh (y s)
  let r := regionSeq m r₀ ref
  fun t ↦
    if r t = 0 then
      match nextRefreshIdx ref t with
      | none => (0, ancEnd)
      | some s =>
        match rrSymbolBlockPar hD (y s) with
        | none => (0, ancEnd)
        | some ((a, _), _) => (0, (a, ancPar s))
    else
      match prevRefreshIdx ref t with
      | none => (1, ancInit)
      | some s =>
        match rrSymbolBlockPar hD (y s) with
        | none => (1, ancInit)
        | some ((_, b), par) => (1, (b, if par then ancPar s else 1 - ancPar s))

lemma reconMap_apply (D m : ℕ) (hD : 8 ∣ D) (y : Fin (m - 1) → RRSymbol D)
    (anc : RRAncSpace m D) (t : Fin m) :
    reconMap D m hD y anc t =
      if regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s)) t = 0 then
        match nextRefreshIdx (fun s ↦ rrSymbolRefresh (y s)) t with
        | none => (0, anc.2.2.2)
        | some s =>
          match rrSymbolBlockPar hD (y s) with
          | none => (0, anc.2.2.2)
          | some ((a, _), _) => (0, (a, anc.2.1 s))
      else
        match prevRefreshIdx (fun s ↦ rrSymbolRefresh (y s)) t with
        | none => (1, anc.2.2.1)
        | some s =>
          match rrSymbolBlockPar hD (y s) with
          | none => (1, anc.2.2.1)
          | some ((_, b), par) => (1, (b, if par then anc.2.1 s else 1 - anc.2.1 s)) := by
  rw [reconMap]
  rfl

lemma reconMap_fst (D m : ℕ) (hD : 8 ∣ D) (y : Fin (m - 1) → RRSymbol D)
    (anc : RRAncSpace m D) (t : Fin m) :
    (reconMap D m hD y anc t).1 = regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s)) t := by
  rw [reconMap_apply]
  split_ifs with h
  · split
    · exact h.symm
    · split <;> exact h.symm
  · have h1 : regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s)) t = 1 := by
      have hc : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun r ↦ by fin_cases r <;> simp
      rcases hc _ with hz | ho
      · exact absurd hz h
      · exact ho
    split
    · exact h1.symm
    · split <;> exact h1.symm

lemma reconMap_of_zero {D m : ℕ} (hD : 8 ∣ D) {y : Fin (m - 1) → RRSymbol D}
    {anc : RRAncSpace m D} {t : Fin m}
    (h0 : regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s)) t = 0) :
    reconMap D m hD y anc t =
      match nextRefreshIdx (fun s ↦ rrSymbolRefresh (y s)) t with
      | none => (0, anc.2.2.2)
      | some s =>
        match rrSymbolBlockPar hD (y s) with
        | none => (0, anc.2.2.2)
        | some ((a, _), _) => (0, (a, anc.2.1 s)) := by
  simp only [reconMap_apply, h0, ↓reduceIte]

lemma reconMap_of_ne_zero {D m : ℕ} (hD : 8 ∣ D) {y : Fin (m - 1) → RRSymbol D}
    {anc : RRAncSpace m D} {t : Fin m}
    (hne : regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s)) t ≠ 0) :
    reconMap D m hD y anc t =
      match prevRefreshIdx (fun s ↦ rrSymbolRefresh (y s)) t with
      | none => (1, anc.2.2.1)
      | some s =>
        match rrSymbolBlockPar hD (y s) with
        | none => (1, anc.2.2.1)
        | some ((_, b), par) => (1, (b, if par then anc.2.1 s else 1 - anc.2.1 s)) := by
  simp only [reconMap_apply, hne, ↓reduceIte]

/-- Parameter-free Markov kernel reconstructing a checkerboard trajectory from marked transitions.
-/
noncomputable def reconKernel {R : ℕ} (D m : ℕ) (h : Assumption1 R D) :
    Kernel (Fin (m - 1) → RRSymbol D) (Fin m → CheckerboardState D) :=
  have _ := neZero_div_four_of_assumption1 h
  have _ := measurableSingletonClass_rrSymbol D
  have _ : DiscreteMeasurableSpace (Fin (m - 1) → RRSymbol D) :=
    MeasurableSingletonClass.toDiscreteMeasurableSpace
  Kernel.mk (fun y ↦ (rrAncMeasure m D).map (fun anc ↦ reconMap D m h.eight_dvd_D y anc))
    Measurable.of_discrete

lemma reconKernel_apply {R : ℕ} (D m : ℕ) (h : Assumption1 R D) (y : Fin (m - 1) → RRSymbol D) :
    reconKernel D m h y =
      (rrAncMeasure m D).map (fun anc ↦ reconMap D m h.eight_dvd_D y anc) := by
  rw [reconKernel]
  rfl

instance instIsMarkovKernelReconKernel {R : ℕ} (D m : ℕ) (h : Assumption1 R D) :
    IsMarkovKernel (reconKernel D m h) := by
  have _ := neZero_div_four_of_assumption1 h
  refine ⟨fun y ↦ ?_⟩
  change IsProbabilityMeasure ((rrAncMeasure m D).map (fun anc ↦ reconMap D m h.eight_dvd_D y anc))
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete.aemeasurable)).mpr
    inferInstance

end CouplingMap

end Papers.arxiv_2610_10860
