module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Hallberg Szabadváry, "Betting on
   Moments: Legendre Jumper Martingales for Online Exchangeability Testing", arXiv:2606.20859
   (v2), https://arxiv.org/abs/2606.20859. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20859.BettingMartingales
public import TauCeti.Probability.Exchangeability.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Exchangeability.IID

/-!
# Extended Betting Martingales and Full-Filtration Triviality

Formalizes `[0, ∞]`-valued betting martingales (`\label{eq:betting-martingale-prop}`,
`\label{eq:betting-martingale}`, `\label{eq:martingale-property}`) and full-data-filtration
triviality under universal exchangeability (`main.tex` lines 89–125) of Hallberg Szabadváry
(`arXiv:2606.20859v2`) under standard Lean axioms.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_20859

/-! ### 1. Extended `[0, ∞]`-valued betting functions and sequential strategies -/

/-- Extended `[0, ∞]`-valued betting function on `[0, 1]`. -/
@[expose] def IsExtBettingFunction (f : ℝ → ℝ≥0∞) : Prop :=
  Measurable f ∧ ∫⁻ u, f u ∂uniformIccMeasure 0 1 = 1
/-- Definitional expansion of `IsExtBettingFunction`. -/
theorem isExtBettingFunction_def (f : ℝ → ℝ≥0∞) :
    IsExtBettingFunction f = (Measurable f ∧ ∫⁻ u, f u ∂uniformIccMeasure 0 1 = 1) := rfl
/-- Characterization of `IsExtBettingFunction`. -/
@[simp] theorem isExtBettingFunction_iff {f : ℝ → ℝ≥0∞} :
    IsExtBettingFunction f ↔ Measurable f ∧ ∫⁻ u, f u ∂uniformIccMeasure 0 1 = 1 := Iff.rfl
/-- Measurability of an extended betting function. -/
theorem IsExtBettingFunction.measurable {f : ℝ → ℝ≥0∞} (hf : IsExtBettingFunction f) :
    Measurable f := hf.1
/-- Unit Lebesgue integral of an extended betting function on `[0, 1]`. -/
theorem IsExtBettingFunction.lintegral_eq_one {f : ℝ → ℝ≥0∞} (hf : IsExtBettingFunction f) :
    ∫⁻ u, f u ∂uniformIccMeasure 0 1 = 1 := hf.2

/-- Every real-valued betting function lifts via `ENNReal.ofReal` to an extended betting
function. -/
theorem IsBettingFunction.isExtBettingFunction {f : ℝ → ℝ} (hf : IsBettingFunction f) :
    IsExtBettingFunction (fun p ↦ ENNReal.ofReal (f p)) := by
  refine ⟨ENNReal.measurable_ofReal.comp hf.measurable, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable_uniformIccMeasure
      ((ae_mem_Icc_uniformIccMeasure zero_le_one).mono fun _ hp ↦ hf.nonneg hp),
    hf.integral_uniformIccMeasure, ENNReal.ofReal_one]

/-- Sequential extended betting strategy: jointly measurable and an extended betting function on
histories in `[0, 1]^n`. -/
@[expose] def IsExtSequentialBettingStrategy (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞) : Prop :=
  (∀ n, Measurable (Function.uncurry (f n))) ∧
    ∀ n (hist : Fin n → ℝ), (∀ i, hist i ∈ Set.Icc (0 : ℝ) 1) → IsExtBettingFunction (f n hist)
/-- Characterization of `IsExtSequentialBettingStrategy`. -/
@[simp] theorem isExtSequentialBettingStrategy_iff {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞} :
    IsExtSequentialBettingStrategy f ↔ (∀ n, Measurable (Function.uncurry (f n))) ∧
      ∀ n (hist : Fin n → ℝ), (∀ i, hist i ∈ Set.Icc (0 : ℝ) 1) →
        IsExtBettingFunction (f n hist) := Iff.rfl
/-- Joint measurability of round `n` of an extended sequential betting strategy. -/
theorem IsExtSequentialBettingStrategy.measurable {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞}
    (hf : IsExtSequentialBettingStrategy f) (n : ℕ) :
    Measurable (Function.uncurry (f n)) := hf.1 n
/-- Evaluation of round `n` of an extended sequential betting strategy on `[0, 1]^n`. -/
theorem IsExtSequentialBettingStrategy.isExtBettingFunction
    {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞} (hf : IsExtSequentialBettingStrategy f)
    {n : ℕ} {hist : Fin n → ℝ} (hh : ∀ i, hist i ∈ Set.Icc (0 : ℝ) 1) :
    IsExtBettingFunction (f n hist) := hf.2 n hist hh

/-- Every sequential betting strategy induces an extended sequential betting strategy via
`ENNReal.ofReal`. -/
theorem IsSequentialBettingStrategy.isExtSequentialBettingStrategy
    {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ} (hf : IsSequentialBettingStrategy f) :
    IsExtSequentialBettingStrategy (fun n hist p ↦ ENNReal.ofReal (f n hist p)) :=
  ⟨fun n ↦ ENNReal.measurable_ofReal.comp (hf.measurable n),
    fun _ _ hh ↦ (hf.isBettingFunction hh).isExtBettingFunction⟩

/-! ### 2. General `[0, ∞]`-valued betting martingales -/

/-- General `[0, ∞]`-valued betting martingale `F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞`. -/
@[expose] def IsExtBettingMartingale (F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) : Prop :=
  (∀ n, Measurable (F n)) ∧ (∀ hist, F 0 hist = 1) ∧ ∀ n (hist : Fin n → ℝ),
    (∀ i, hist i ∈ Set.Icc (0 : ℝ) 1) →
      ∫⁻ u, F (n + 1) (Fin.snoc hist u) ∂uniformIccMeasure 0 1 = F n hist
/-- Characterization of `IsExtBettingMartingale`. -/
@[simp] theorem isExtBettingMartingale_iff {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞} :
    IsExtBettingMartingale F ↔ (∀ n, Measurable (F n)) ∧ (∀ hist, F 0 hist = 1) ∧
      ∀ n (hist : Fin n → ℝ), (∀ i, hist i ∈ Set.Icc (0 : ℝ) 1) →
        ∫⁻ u, F (n + 1) (Fin.snoc hist u) ∂uniformIccMeasure 0 1 = F n hist := Iff.rfl
/-- Measurability of level `n` of an extended betting martingale. -/
theorem IsExtBettingMartingale.measurable {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (hF : IsExtBettingMartingale F) (n : ℕ) : Measurable (F n) := hF.1 n
/-- Initial value `1` of an extended betting martingale. -/
theorem IsExtBettingMartingale.zero {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (hF : IsExtBettingMartingale F) (hist : Fin 0 → ℝ) : F 0 hist = 1 := hF.2.1 hist
/-- One-step martingale integral identity for an extended betting martingale. -/
theorem IsExtBettingMartingale.lintegral_snoc {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (hF : IsExtBettingMartingale F) {n : ℕ} {hist : Fin n → ℝ}
    (hh : ∀ i, hist i ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ u, F (n + 1) (Fin.snoc hist u) ∂uniformIccMeasure 0 1 = F n hist := hF.2.2 n hist hh

/-- Deterministic `[0, ∞]`-valued wealth trajectory along a sequence `p : ℕ → ℝ`. -/
@[expose] noncomputable def extBettingTrajectory (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞)
    (p : ℕ → ℝ) : ℕ → ℝ≥0∞
  | 0 => 1
  | n + 1 => extBettingTrajectory f p n * f n (fun i : Fin n ↦ p i) (p n)
/-- Initial value `1` of `extBettingTrajectory`. -/
@[simp] theorem extBettingTrajectory_zero (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞) (p : ℕ → ℝ) :
    extBettingTrajectory f p 0 = 1 := rfl
/-- One-step multiplicative recursion for `extBettingTrajectory`. -/
@[simp] theorem extBettingTrajectory_succ (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞) (p : ℕ → ℝ)
    (n : ℕ) : extBettingTrajectory f p (n + 1) =
      extBettingTrajectory f p n * f n (fun i : Fin n ↦ p i) (p n) := rfl
/-- Product representation of `extBettingTrajectory`. -/
theorem extBettingTrajectory_eq_prod (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞) (p : ℕ → ℝ)
    (n : ℕ) : extBettingTrajectory f p n =
      ∏ k ∈ Finset.range n, f k (fun i : Fin k ↦ p i) (p k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [extBettingTrajectory_succ, ih, Finset.prod_range_succ]

/-- Curried prefix-product betting martingale `∏_{k < n} f_k(u_{<k}, u_k)`. -/
@[expose] noncomputable def extBettingPrefix (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞) (n : ℕ)
    (hist : Fin n → ℝ) : ℝ≥0∞ :=
  ∏ k : Fin n, f k (fun j : Fin k ↦ hist ⟨j.1, Nat.lt_trans j.2 k.2⟩) (hist k)
/-- Pointwise evaluation of `extBettingPrefix`. -/
theorem extBettingPrefix_apply (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞) (n : ℕ)
    (hist : Fin n → ℝ) : extBettingPrefix f n hist =
      ∏ k : Fin n, f k (fun j : Fin k ↦ hist ⟨j.1, Nat.lt_trans j.2 k.2⟩) (hist k) := rfl
/-- At `n = 0`, `extBettingPrefix` is identically `1`. -/
@[simp] theorem extBettingPrefix_zero (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞)
    (hist : Fin 0 → ℝ) : extBettingPrefix f 0 hist = 1 := Fin.prod_univ_zero _

/-- Appending one coordinate multiplies `extBettingPrefix` by `f n hist u`. -/
@[simp] theorem extBettingPrefix_snoc (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞) (n : ℕ)
    (hist : Fin n → ℝ) (u : ℝ) :
    extBettingPrefix f (n + 1) (Fin.snoc hist u) = extBettingPrefix f n hist * f n hist u := by
  rw [extBettingPrefix_apply, Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Fin.val_castSucc, Fin.snoc_castSucc (α := fun _ ↦ ℝ) u hist k]
    congr 1; ext j; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) u hist ⟨j.1, Nat.lt_trans j.2 k.2⟩
  · simp only [Fin.val_last, Fin.snoc_last (α := fun _ ↦ ℝ) u hist]
    congr 1; ext j; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) u hist j

/-- Relation between `extBettingTrajectory` and `extBettingPrefix`. -/
theorem extBettingTrajectory_eq_extBettingPrefix (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞)
    (p : ℕ → ℝ) (n : ℕ) : extBettingTrajectory f p n =
      extBettingPrefix f n (fun i : Fin n ↦ p i) := by
  rw [extBettingTrajectory_eq_prod, extBettingPrefix_apply, ← Fin.prod_univ_eq_prod_range]

/-- Every extended sequential betting strategy yields a general extended betting martingale via
`extBettingPrefix`. -/
theorem isExtBettingMartingale_extBettingPrefix {f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞}
    (hf : IsExtSequentialBettingStrategy f) : IsExtBettingMartingale (extBettingPrefix f) := by
  refine ⟨fun n ↦ Finset.measurable_prod Finset.univ fun k _ ↦ ?_,
    fun hist ↦ extBettingPrefix_zero f hist, fun n hist hh ↦ ?_⟩
  · have hpair : Measurable (fun h : Fin n → ℝ ↦
        ((fun j : Fin k.1 ↦ h ⟨j.1, Nat.lt_trans j.2 k.2⟩), h k)) :=
      (measurable_pi_iff.mpr fun j : Fin k.1 ↦
        measurable_pi_apply (⟨j.1, Nat.lt_trans j.2 k.2⟩ : Fin n)).prodMk (measurable_pi_apply k)
    exact (hf.measurable k.1).comp hpair
  · simp only [extBettingPrefix_snoc]
    rw [lintegral_const_mul _ (hf.isExtBettingFunction hh).measurable,
      (hf.isExtBettingFunction hh).lintegral_eq_one, mul_one]

/-! ### 3. Martingale and e-process properties under `IsIIDUniformUnit` -/

private lemma measurable_finSnoc (n : ℕ) :
    Measurable (fun q : (Fin n → ℝ) × ℝ ↦
      (Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2 : Fin (n + 1) → ℝ)) := by
  refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last (α := fun _ ↦ ℝ)]; exact measurable_snd
  · simp only [Fin.snoc_castSucc (α := fun _ ↦ ℝ)]
    exact (measurable_pi_apply j).comp measurable_fst

section ExtIIDUniform

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
  {P : Measure Ω} {F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}

private theorem setLIntegral_extBettingMartingale_succ (hX : IsIIDUniformUnit X ℱ P)
    (hF : IsExtBettingMartingale F) (n : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ n] s) :
    ∫⁻ ω in s, F (n + 1) (fun i : Fin (n + 1) ↦ X i ω) ∂P =
      ∫⁻ ω in s, F n (fun i : Fin n ↦ X i ω) ∂P := by
  classical
  have := hX.isProbabilityMeasure
  let B : Set Ω := {ω | ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1}
  have hB : MeasurableSet[ℱ n] B := by
    rw [show B = ⋂ k ∈ Finset.range n, X k ⁻¹' Set.Icc 0 1 by ext ω; simp [B]]
    exact Finset.measurableSet_biInter _ fun k hk ↦ (@Measurable.mono Ω ℝ (ℱ (k + 1)) (ℱ n)
      inferInstance inferInstance (X k) (hX.measurable_succ k)
      (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl) measurableSet_Icc
  let H : Ω → (Fin n → ℝ) := fun ω i ↦ X i ω
  have hH : Measurable[ℱ n] H := by
    let _ : MeasurableSpace Ω := ℱ n
    exact measurable_pi_iff.mpr fun i ↦ @Measurable.mono Ω ℝ (ℱ (i + 1)) (ℱ n) inferInstance
      inferInstance (X i) (hX.measurable_succ i) (ℱ.mono (Nat.succ_le_of_lt i.2)) le_rfl
  let Z : Ω → ℝ≥0∞ × (Fin n → ℝ) := fun ω ↦ ((s ∩ B).indicator 1 ω, H ω)
  have hZ : Measurable[ℱ n] Z := (measurable_const.indicator (hs.inter hB)).prodMk hH
  have hZ_mΩ : Measurable Z :=
    @Measurable.mono Ω _ (ℱ n) mΩ inferInstance inferInstance Z hZ (ℱ.le n) le_rfl
  have hmap : P.map (fun ω ↦ (Z ω, X n ω)) = (P.map Z).prod (uniformIccMeasure 0 1) := by
    rw [← hX.map_eq_uniform n]
    exact (indepFun_iff_map_prod_eq_prod_map_map hZ_mΩ.aemeasurable
      (hX.measurable n).aemeasurable).mp ((IndepFun_iff_Indep Z (X n) P).mpr
      (indep_of_indep_of_le_left (hX.indep_step n).symm hZ.comap_le))
  let box : Set (Fin n → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let Φ₁ : (ℝ≥0∞ × (Fin n → ℝ)) × ℝ → ℝ≥0∞ :=
    fun q ↦ q.1.1 * (if q.1.2 ∈ box then F (n + 1) (Fin.snoc q.1.2 q.2) else 0)
  let Φ₀ : (ℝ≥0∞ × (Fin n → ℝ)) × ℝ → ℝ≥0∞ :=
    fun q ↦ q.1.1 * (if q.1.2 ∈ box then F n q.1.2 else 0)
  have hΦ₁ : Measurable Φ₁ := (measurable_fst.comp measurable_fst).mul <| Measurable.ite
    (hbox.preimage (measurable_snd.comp measurable_fst)) ((hF.measurable (n + 1)).comp
      ((measurable_finSnoc n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    measurable_const
  have hΦ₀ : Measurable Φ₀ := (measurable_fst.comp measurable_fst).mul <| Measurable.ite
    (hbox.preimage (measurable_snd.comp measurable_fst))
    ((hF.measurable n).comp (measurable_snd.comp measurable_fst)) measurable_const
  have hsnoc : ∀ ω, Fin.snoc (H ω) (X n ω) = fun i : Fin (n + 1) ↦ X i ω := fun ω ↦ by
    ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp [H]) i
  have h_ae₁ : s.indicator (fun ω ↦ F (n + 1) (fun i : Fin (n + 1) ↦ X i ω)) =ᵐ[P]
      fun ω ↦ Φ₁ (Z ω, X n ω) := (hX.ae_forall_lt_mem_Icc n).mono fun ω hlt ↦ by
    have hBω : ω ∈ B := hlt; have hHω : H ω ∈ box := fun i _ ↦ hlt i i.2
    by_cases hωs : ω ∈ s
    · simp only [Set.indicator_of_mem hωs, Φ₁, Z, Set.indicator_of_mem (Set.mem_inter hωs hBω),
        Pi.one_apply, one_mul, ite_eq_left_iff.mpr fun h ↦ (h hHω).elim, hsnoc ω]
    · simp only [Set.indicator_of_notMem hωs, Φ₁, Z,
        Set.indicator_of_notMem (show ω ∉ s ∩ B from fun h ↦ hωs h.1), zero_mul]
  have h_ae₀ : s.indicator (fun ω ↦ F n (fun i : Fin n ↦ X i ω)) =ᵐ[P]
      fun ω ↦ Φ₀ (Z ω, X n ω) := (hX.ae_forall_lt_mem_Icc n).mono fun ω hlt ↦ by
    have hBω : ω ∈ B := hlt; have hHω : H ω ∈ box := fun i _ ↦ hlt i i.2
    by_cases hωs : ω ∈ s
    · simp only [Set.indicator_of_mem hωs, Φ₀, Z, Set.indicator_of_mem (Set.mem_inter hωs hBω),
        Pi.one_apply, one_mul, ite_eq_left_iff.mpr fun h ↦ (h hHω).elim, H]
    · simp only [Set.indicator_of_notMem hωs, Φ₀, Z,
        Set.indicator_of_notMem (show ω ∉ s ∩ B from fun h ↦ hωs h.1), zero_mul]
  rw [← lintegral_indicator (ℱ.le n s hs), lintegral_congr_ae h_ae₁,
    ← lintegral_indicator (ℱ.le n s hs), lintegral_congr_ae h_ae₀,
    ← lintegral_map hΦ₁ (hZ_mΩ.prodMk (hX.measurable n)), hmap, lintegral_prod _ hΦ₁.aemeasurable,
    ← lintegral_map hΦ₀ (hZ_mΩ.prodMk (hX.measurable n)), hmap, lintegral_prod _ hΦ₀.aemeasurable]
  refine lintegral_congr fun zh ↦ ?_; simp only [Φ₁, Φ₀, lintegral_const]
  by_cases hbox_zh : zh.2 ∈ box
  · have hmeas_y : Measurable (fun y : ℝ ↦ F (n + 1) (Fin.snoc zh.2 y)) :=
      (hF.measurable (n + 1)).comp
        ((measurable_finSnoc n).comp (measurable_const.prodMk measurable_id))
    simp only [ite_eq_left_iff.mpr (fun h ↦ (h hbox_zh).elim)]
    rw [lintegral_const_mul _ hmeas_y, hF.lintegral_snoc (fun i ↦ hbox_zh i trivial),
      measure_univ, mul_one]
  · simp [hbox_zh]

/-- Every extended betting martingale on an `IsIIDUniformUnit` sequence has unit integral. -/
theorem lintegral_extBettingMartingale_eq_one (hX : IsIIDUniformUnit X ℱ P)
    (hF : IsExtBettingMartingale F) (n : ℕ) : ∫⁻ ω, F n (fun i : Fin n ↦ X i ω) ∂P = 1 := by
  have := hX.isProbabilityMeasure
  induction n with
  | zero => simp [hF.zero]
  | succ n ih => rw [← setLIntegral_univ, setLIntegral_extBettingMartingale_succ hX hF n
      MeasurableSet.univ, setLIntegral_univ, ih]

/-- Every extended betting martingale on an `IsIIDUniformUnit` sequence is a.s. finite. -/
theorem ae_lt_top_extBettingMartingale (hX : IsIIDUniformUnit X ℱ P)
    (hF : IsExtBettingMartingale F) (n : ℕ) : ∀ᵐ ω ∂P, F n (fun i : Fin n ↦ X i ω) < ⊤ :=
  MeasureTheory.ae_lt_top ((hF.measurable n).comp (measurable_pi_iff.mpr fun i ↦ hX.measurable i))
    (by rw [lintegral_extBettingMartingale_eq_one hX hF n]; exact ENNReal.one_ne_top)

/-- Real-valued stochastic process `(F n (X_0, ..., X_{n-1})).toReal`. -/
@[expose] noncomputable def extBettingMartingaleReal (F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := (F n (fun i : Fin n ↦ X i ω)).toReal
/-- Pointwise evaluation of `extBettingMartingaleReal`. -/
@[simp] theorem extBettingMartingaleReal_apply (F : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    extBettingMartingaleReal F X n ω = (F n (fun i : Fin n ↦ X i ω)).toReal := rfl
/-- Initial value `1` of `extBettingMartingaleReal` for any extended betting martingale. -/
theorem extBettingMartingaleReal_zero (hF : IsExtBettingMartingale F) (X : ℕ → Ω → ℝ) (ω : Ω) :
    extBettingMartingaleReal F X 0 ω = 1 := by simp [hF.zero]

/-- Pointwise equality between `extBettingMartingaleReal (extBettingPrefix f)` and
`(extBettingTrajectory f (fun k ↦ X k ω) n).toReal`. -/
theorem extBettingMartingaleReal_extBettingPrefix_apply
    (f : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ≥0∞) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    extBettingMartingaleReal (extBettingPrefix f) X n ω =
      (extBettingTrajectory f (fun k ↦ X k ω) n).toReal := by
  rw [extBettingMartingaleReal_apply, extBettingTrajectory_eq_extBettingPrefix]

/-- At time `n`, `extBettingMartingaleReal F X n` is `ℱ n`-measurable. -/
theorem measurable_extBettingMartingaleReal (hX : IsIIDUniformUnit X ℱ P)
    (hF : IsExtBettingMartingale F) (n : ℕ) : Measurable[ℱ n] (extBettingMartingaleReal F X n) :=
  ENNReal.measurable_toReal.comp ((hF.measurable n).comp (by
    let _ : MeasurableSpace Ω := ℱ n
    exact measurable_pi_iff.mpr fun i ↦ @Measurable.mono Ω ℝ (ℱ (i + 1)) (ℱ n) inferInstance
      inferInstance (X i) (hX.measurable_succ i) (ℱ.mono (Nat.succ_le_of_lt i.2)) le_rfl))

/-- `extBettingMartingaleReal F X` is strongly `ℱ`-adapted. -/
theorem stronglyAdapted_extBettingMartingaleReal (hX : IsIIDUniformUnit X ℱ P)
    (hF : IsExtBettingMartingale F) : StronglyAdapted ℱ (extBettingMartingaleReal F X) :=
  fun n ↦ (measurable_extBettingMartingaleReal hX hF n).stronglyMeasurable

/-- `extBettingMartingaleReal F X n` is `P`-integrable under `IsIIDUniformUnit`. -/
theorem integrable_extBettingMartingaleReal (hX : IsIIDUniformUnit X ℱ P)
    (hF : IsExtBettingMartingale F) (n : ℕ) : Integrable (extBettingMartingaleReal F X n) P := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    ((stronglyAdapted_extBettingMartingaleReal hX hF n).mono (ℱ.le n)).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)).mp ?_
  simp only [extBettingMartingaleReal_apply]
  rw [lintegral_congr_ae ((ae_lt_top_extBettingMartingale hX hF n).mono fun _ h ↦
      ENNReal.ofReal_toReal h.ne), lintegral_extBettingMartingale_eq_one hX hF n]
  exact ENNReal.one_ne_top

/-- Under `IsIIDUniformUnit`, `extBettingMartingaleReal F X` is an `ℱ`-martingale. -/
theorem martingale_extBettingMartingaleReal (hX : IsIIDUniformUnit X ℱ P)
    (hF : IsExtBettingMartingale F) : Martingale (extBettingMartingaleReal F X) ℱ P := by
  have := hX.isProbabilityMeasure
  refine martingale_of_setIntegral_eq_succ (stronglyAdapted_extBettingMartingaleReal hX hF)
    (integrable_extBettingMartingaleReal hX hF) fun n s hs ↦ ?_
  have hnn (k : ℕ) : 0 ≤ ∫ ω in s, extBettingMartingaleReal F X k ω ∂P :=
    integral_nonneg_of_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
  have hae (k : ℕ) : (fun ω ↦ ENNReal.ofReal (extBettingMartingaleReal F X k ω)) =ᵐ[P.restrict s]
      fun ω ↦ F k (fun i : Fin k ↦ X i ω) := ae_restrict_of_ae
    ((ae_lt_top_extBettingMartingale hX hF k).mono fun _ h ↦ ENNReal.ofReal_toReal h.ne)
  refine (ENNReal.ofReal_eq_ofReal_iff (hnn n) (hnn (n + 1))).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_extBettingMartingaleReal hX hF n).integrableOn
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg),
    ofReal_integral_eq_lintegral_ofReal
      (integrable_extBettingMartingaleReal hX hF (n + 1)).integrableOn
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg),
    lintegral_congr_ae (hae n), lintegral_congr_ae (hae (n + 1))]
  exact (setLIntegral_extBettingMartingale_succ hX hF n hs).symm

/-- Martingale property `E[F_{n+1} | ℱ_n] = F_n` almost surely under `IsIIDUniformUnit`. -/
theorem condExp_extBettingMartingaleReal_succ (hX : IsIIDUniformUnit X ℱ P)
    (hF : IsExtBettingMartingale F) (n : ℕ) :
    P[extBettingMartingaleReal F X (n + 1) | ℱ n] =ᵐ[P] extBettingMartingaleReal F X n :=
  (martingale_extBettingMartingaleReal hX hF).condExp_ae_eq (Nat.le_succ n)

/-- Under `IsIIDUniformUnit`, `extBettingMartingaleReal F X` is a conformal test martingale. -/
theorem isTestMartingale_extBettingMartingaleReal (hX : IsIIDUniformUnit X ℱ P)
    (hF : IsExtBettingMartingale F) : IsTestMartingale (extBettingMartingaleReal F X) ℱ P := by
  have := hX.isProbabilityMeasure
  refine ⟨martingale_extBettingMartingaleReal hX hF,
    fun _ ↦ Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  rw [show extBettingMartingaleReal F X 0 =
    1 from funext (extBettingMartingaleReal_zero hF X)]; simp

/-- Under `IsIIDUniformUnit`, `extBettingMartingaleReal F X` is an e-process. -/
theorem isEProcess_extBettingMartingaleReal (hX : IsIIDUniformUnit X ℱ P)
    (hF : IsExtBettingMartingale F) : IsEProcess (extBettingMartingaleReal F X) ℱ P := by
  have := hX.isProbabilityMeasure
  exact (isTestMartingale_extBettingMartingaleReal hX hF).isEProcess

/-- Ville's inequality for `extBettingMartingaleReal`. -/
theorem ville_inequality_extBettingMartingaleReal (hX : IsIIDUniformUnit X ℱ P)
    (hF : IsExtBettingMartingale F) {C : ℝ} (hC : 1 ≤ C) :
    P.real {ω | ∃ n : ℕ, C ≤ extBettingMartingaleReal F X n ω} ≤ 1 / C := by
  have := hX.isProbabilityMeasure
  exact (isEProcess_extBettingMartingaleReal hX hF).measureReal_exists_ge_le (by linarith)

end ExtIIDUniform

/-! ### 4. Full-data-filtration triviality under universal exchangeability -/

/-- Canonical coordinate filtration on `ℕ → α`, generated at time `n` by coordinates `k < n`. -/
@[expose] def coordFiltration (α : Type*) [MeasurableSpace α] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) where
  seq n := ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (fun ω : ℕ → α ↦ ω k) inferInstance
  mono' _ _ hmn := iSup₂_mono' fun k hk ↦ ⟨k, lt_of_lt_of_le hk hmn, le_rfl⟩
  le' _ := iSup₂_le fun k _ ↦ measurable_iff_comap_le.mp (measurable_pi_apply k)
/-- Unfolding of `coordFiltration` at level `n`. -/
theorem coordFiltration_apply (α : Type*) [MeasurableSpace α] (n : ℕ) :
    coordFiltration α n =
      ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (fun ω : ℕ → α ↦ ω k) inferInstance := rfl

private lemma eq_of_measurable_coordFiltration {α : Type*} [MeasurableSpace α] {m : ℕ}
    {g : (ℕ → α) → ℝ} (hg : Measurable[coordFiltration α m] g) {ω ω' : ℕ → α}
    (hprefix : ∀ k < m, ω k = ω' k) : g ω = g ω' := by
  let proj : (ℕ → α) → (Fin m → α) := fun x i ↦ x i.1
  let mProj : MeasurableSpace (ℕ → α) := MeasurableSpace.comap proj inferInstance
  have hle : coordFiltration α m ≤ mProj := iSup₂_le fun k hk ↦ Measurable.comap_le <| by
    change Measurable[mProj] (fun x : ℕ → α ↦ (proj x) ⟨k, hk⟩)
    exact (@measurable_pi_apply (Fin m) (fun _ ↦ α) _ ⟨k, hk⟩).comp (Measurable.of_comap_le le_rfl)
  obtain ⟨T, _, hT⟩ := MeasurableSpace.measurableSet_comap.mp ((@Measurable.mono (ℕ → α) ℝ
    (coordFiltration α m) mProj inferInstance inferInstance g hg hle le_rfl)
    (measurableSet_singleton (g ω)))
  have hω : ω ∈ proj ⁻¹' T := by rw [hT]; exact Set.mem_singleton (g ω)
  exact (Set.mem_singleton_iff.mp (show ω' ∈ g ⁻¹' {g ω} by
    rw [← hT, Set.mem_preimage, ← show proj ω = proj ω' from funext fun i ↦ hprefix i.1 i.2]
    exact hω)).symm

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (ν : ι → Measure α) (s : Set α) : (∑ i ∈ t, ν i) s = ∑ i ∈ t, ν i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp | @insert a t ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma integral_update_eq_of_pos {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {M : ℕ → (ℕ → α) → ℝ}
    (hM : ∀ (μ : Measure α), [IsProbabilityMeasure μ] →
      Martingale M (coordFiltration α) (Measure.infinitePi fun _ : ℕ ↦ μ))
    {c : ℝ} {n : ℕ} {ω : ℕ → α} (ih : ∀ ω', M n ω' = c) (hM_succ : Measurable (M (n + 1)))
    (hM_succ_fil : Measurable[coordFiltration α (n + 1)] (M (n + 1))) (μ : Measure α)
    [IsProbabilityMeasure μ] (hpos : ∀ k < n, 0 < μ {ω k}) :
    ∫ x, M (n + 1) (Function.update ω n x) ∂μ = c := by
  let P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  let g : α → ℝ := fun x ↦ M (n + 1) (Function.update ω n x)
  have hg_meas : Measurable g := hM_succ.comp <| measurable_pi_iff.mpr fun k ↦ by
    by_cases hk : k = n
    · subst hk; simp only [Function.update_self]; exact measurable_id'
    · simp only [Function.update_of_ne hk]; exact measurable_const
  let C : Set (ℕ → α) := {ω' | ∀ k < n, ω' k = ω k}
  have hC_fil : MeasurableSet[coordFiltration α n] C := by
    rw [show C = ⋂ k ∈ Finset.range n, (fun ω' : ℕ → α ↦ ω' k) ⁻¹' {ω k} by ext ω'; simp [C]]
    refine Finset.measurableSet_biInter _ fun k hk ↦ ?_
    have hk_meas : Measurable[coordFiltration α n] (fun ω' : ℕ → α ↦ ω' k) := by
      rw [measurable_iff_comap_le, coordFiltration_apply]
      exact le_iSup₂_of_le k (Finset.mem_range.mp hk) le_rfl
    exact hk_meas (measurableSet_singleton (ω k))
  have hC_amb : MeasurableSet C := (coordFiltration α).le n C hC_fil
  have hPC_pos : 0 < (P C).toReal := ENNReal.toReal_pos (by
    rw [show C = Set.pi (Finset.range n : Set ℕ) (fun k ↦ {ω k}) by ext ω'; simp [C],
      Measure.infinitePi_pi (fun _ : ℕ ↦ μ) fun k _ ↦ measurableSet_singleton (ω k),
      Finset.prod_ne_zero_iff]
    exact fun k hk ↦ (hpos k (Finset.mem_range.mp hk)).ne') (measure_ne_top P C)
  have hind : Indep (coordFiltration α n)
      (MeasurableSpace.comap (fun ω' : ℕ → α ↦ ω' n) inferInstance) P := by
    have h := indep_iSup_of_disjoint (fun k ↦ measurable_iff_comap_le.mp (measurable_pi_apply k))
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun (_ : ℕ) (x : α) ↦ x)
        fun _ ↦ measurable_id).iIndep
      (Set.disjoint_singleton_right.mpr (show n ∉ {k : ℕ | k < n} from Nat.lt_irrefl n))
    rwa [iSup_singleton] at h
  let fC : (ℕ → α) → ℝ := C.indicator 1
  have hfC_fil : Measurable[coordFiltration α n] fC := measurable_const.indicator hC_fil
  have hmul := ((IndepFun_iff_Indep fC (fun ω' ↦ g (ω' n)) P).mpr
      (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hfC_fil.comap_le)
        (hg_meas.comp (Measurable.of_comap_le le_rfl)).comap_le)).integral_fun_mul_eq_mul_integral
    (hfC_fil.mono ((coordFiltration α).le n) le_rfl).aestronglyMeasurable
    (hg_meas.comp (measurable_pi_apply n)).aestronglyMeasurable
  have hlhs : (∫ ω', fC ω' * g (ω' n) ∂P) = (P C).toReal * c := by
    have hpt : (fun ω' ↦ fC ω' * g (ω' n)) = C.indicator (M (n + 1)) := by
      ext ω'; by_cases hω' : ω' ∈ C
      · simp only [fC, Set.indicator_of_mem hω', Pi.one_apply, one_mul]
        refine (eq_of_measurable_coordFiltration hM_succ_fil fun k hk ↦ ?_).symm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
        · rw [Function.update_of_ne hk_lt.ne]; exact hω' k hk_lt
        · rw [Function.update_self]
      · simp [fC, Set.indicator_of_notMem hω']
    rw [hpt, integral_indicator hC_amb, ← (hM μ).setIntegral_eq (Nat.le_succ n) hC_fil,
      setIntegral_congr_fun hC_amb fun ω' _ ↦ ih ω', setIntegral_const, smul_eq_mul,
      measureReal_def]
  rw [hlhs, show (∫ ω', fC ω' ∂P) = (P C).toReal by
      simp [fC, integral_indicator hC_amb, measureReal_def],
    show (∫ ω', g (ω' n) ∂P) = ∫ x, g x ∂μ by
      rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) n]
      exact (integral_map (measurable_pi_apply n).aemeasurable hg_meas.aestronglyMeasurable).symm]
    at hmul
  exact mul_left_cancel₀ hPC_pos.ne' hmul.symm

private lemma diracRange_props {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ω : ℕ → α) (n : ℕ) (g : α → ℝ) :
    let c₀ : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
    let μ₀ : Measure α := ∑ k ∈ Finset.range (n + 1), c₀ • Measure.dirac (ω k)
    IsProbabilityMeasure μ₀ ∧ (∀ k < n, 0 < μ₀ {ω k}) ∧ Integrable g μ₀ := by
  intro c₀ μ₀
  have hne : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnt : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (n + 1)
  refine ⟨⟨by
    rw [measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hne hnt⟩, fun k hk ↦ ?_, ?_⟩
  · rw [measure_finset_sum_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)))
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
    exact ENNReal.inv_pos.mpr hnt
  · have hsum : ∀ m : ℕ, Integrable g (∑ k ∈ Finset.range m, c₀ • Measure.dirac (ω k)) := by
      intro m; induction m with
      | zero => simp [integrable_zero_measure]
      | succ m ihm =>
        rw [Finset.sum_range_succ]
        exact ihm.add_measure
          ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr hne))
    exact hsum (n + 1)

/-- **Full-data-filtration triviality (Ramdas et al. 2022)**: any process adapted to the full
coordinate filtration on `ℕ → α` that is a martingale under every IID product measure
`Measure.infinitePi (fun _ ↦ μ)` is identically constant. -/
theorem fullFiltration_universal_martingale_eq_const
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ → (ℕ → α) → ℝ}
    (hM : ∀ (μ : Measure α), [IsProbabilityMeasure μ] →
      Martingale M (coordFiltration α) (Measure.infinitePi fun _ : ℕ ↦ μ)) :
    ∃ c : ℝ, ∀ n ω, M n ω = c := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨0, fun _ ω ↦ (hα.false (ω 0)).elim⟩
  · have := hα
    let c : ℝ := M 0 (fun _ ↦ Classical.arbitrary α)
    refine ⟨c, fun n ↦ ?_⟩
    induction n with
    | zero =>
      intro ω
      exact eq_of_measurable_coordFiltration
        ((hM (Measure.dirac (Classical.arbitrary α))).stronglyAdapted 0).measurable
        fun _ hk ↦ (Nat.not_lt_zero _ hk).elim
    | succ n ih =>
      intro ω
      have hM_fil : Measurable[coordFiltration α (n + 1)] (M (n + 1)) :=
        ((hM (Measure.dirac (ω n))).stronglyAdapted (n + 1)).measurable
      have hM_amb : Measurable (M (n + 1)) := @Measurable.mono (ℕ → α) ℝ
        (coordFiltration α (n + 1)) inferInstance inferInstance inferInstance (M (n + 1))
        hM_fil ((coordFiltration α).le (n + 1)) le_rfl
      let g : α → ℝ := fun x ↦ M (n + 1) (Function.update ω n x)
      let c₀ : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
      let μ₀ : Measure α := ∑ k ∈ Finset.range (n + 1), c₀ • Measure.dirac (ω k)
      obtain ⟨hμ₀_prob, hμ₀_pos, hμ₀_int⟩ := diracRange_props ω n g
      have hg_μ₀ : ∫ x, g x ∂μ₀ = c :=
        integral_update_eq_of_pos hM ih hM_amb hM_fil μ₀ hμ₀_pos
      let μ₁ : Measure α :=
        ENNReal.ofReal (2⁻¹ : ℝ) • Measure.dirac (ω n) + ENNReal.ofReal (2⁻¹ : ℝ) • μ₀
      have : IsProbabilityMeasure μ₁ := ⟨by
        simp only [μ₁, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
      have hg_μ₁ : ∫ x, g x ∂μ₁ = c :=
        integral_update_eq_of_pos hM ih hM_amb hM_fil μ₁ fun k hk ↦ by
          simp only [μ₁, add_apply, smul_apply, smul_eq_mul]
          exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
            (hμ₀_pos k hk).ne') le_add_self
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
          (hμ₀_int.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, hg_μ₀,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul] at hg_μ₁
      simpa only [g, Function.update_eq_self] using (by linarith : g (ω n) = c)

/-- **Full-data-filtration triviality (Ramdas et al. 2022)**: any process adapted to the full
coordinate filtration on `ℕ → α` that is a test martingale under every IID product measure
`Measure.infinitePi (fun _ ↦ μ)` is identically `1`. -/
theorem fullFiltration_universal_testMartingale_eq_one
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ → (ℕ → α) → ℝ}
    (hM : ∀ (μ : Measure α), [IsProbabilityMeasure μ] →
      IsTestMartingale M (coordFiltration α) (Measure.infinitePi fun _ : ℕ ↦ μ)) :
    ∀ n ω, M n ω = 1 := by
  obtain ⟨c, hc⟩ := fullFiltration_universal_martingale_eq_const fun μ _ ↦ (hM μ).martingale
  intro n ω
  have hint := (hM (Measure.dirac (ω 0))).integral_zero_eq_one
  simp only [hc 0, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul] at hint
  rw [hc n ω, hint]

/-- Every constant-marginal infinite product measure `Measure.infinitePi (fun _ : ℕ ↦ μ)` is
exchangeable in the sense of `TauCeti.Probability.Exchangeable`. -/
theorem exchangeable_infinitePi_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    TauCeti.Probability.Exchangeable (Measure.infinitePi fun _ : ℕ ↦ μ)
      (fun n (ω : ℕ → α) ↦ ω n) :=
  TauCeti.Probability.Exchangeable.of_iIndepFun_identDistrib
    (iIndepFun_infinitePi (X := fun (_ : ℕ) (x : α) ↦ x) fun _ ↦ measurable_id)
    fun n ↦ ⟨(measurable_pi_apply n).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      simp [Measure.infinitePi_map_eval]⟩

/-- Any process adapted to the full coordinate filtration on `ℕ → α` that is a martingale under
every `TauCeti.Probability.Exchangeable` probability measure is identically constant. -/
theorem fullFiltration_exchangeable_martingale_eq_const
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ → (ℕ → α) → ℝ}
    (hM : ∀ (P : Measure (ℕ → α)), [IsProbabilityMeasure P] →
      TauCeti.Probability.Exchangeable P (fun n (ω : ℕ → α) ↦ ω n) →
      Martingale M (coordFiltration α) P) :
    ∃ c : ℝ, ∀ n ω, M n ω = c :=
  fullFiltration_universal_martingale_eq_const fun μ _ ↦
    hM (Measure.infinitePi fun _ : ℕ ↦ μ) (exchangeable_infinitePi_const μ)

/-- Any process adapted to the full coordinate filtration on `ℕ → α` that is a test martingale
under every `TauCeti.Probability.Exchangeable` probability measure is identically `1`. -/
theorem fullFiltration_exchangeable_testMartingale_eq_one
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ → (ℕ → α) → ℝ}
    (hM : ∀ (P : Measure (ℕ → α)), [IsProbabilityMeasure P] →
      TauCeti.Probability.Exchangeable P (fun n (ω : ℕ → α) ↦ ω n) →
      IsTestMartingale M (coordFiltration α) P) :
    ∀ n ω, M n ω = 1 :=
  fullFiltration_universal_testMartingale_eq_one fun μ _ ↦
    hM (Measure.infinitePi fun _ : ℕ ↦ μ) (exchangeable_infinitePi_const μ)

end Papers.arxiv_2606_20859
