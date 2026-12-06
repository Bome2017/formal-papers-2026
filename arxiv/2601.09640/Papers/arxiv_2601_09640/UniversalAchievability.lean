module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Miller and Rémi A. Chou,
"Secret Sharing with Additive Access Structures from Correlated Random Variables",
arXiv:2601.09640 (v1), https://arxiv.org/abs/2601.09640. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_09640.RateQuantization
public import Papers.arxiv_2601_09640.TypicalityAndBinning

import Papers.arxiv_2601_09640.Achievability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.LiminfLimsup

/-!
# Universal Quantized Binning Achievability (Section I & Section IV, Theorem 1)

Formalization of the AAS-oblivious universal quantized binning proof of Theorem 1
(Section I line 107, Section IV-A line 255, and Section IV-C–D lines 832–1006) of Miller and Chou,
"Secret Sharing with Additive Access Structures from Correlated Random Variables"
(arXiv:2601.09640v1):

- `exists_universal_binningConfig_achievableAASRate`: constructs a single universal sequence of
  quantized binning parameters `(b, M_eps, S_eps, ε, k, σ)` and binning configurations
  `cfg : ∀ n, BinningConfig Y n (b n) (M_eps n) (S_eps n)` chosen *a priori* without knowledge of
  `aas`, from `exists_universal_binningConfig_active`, such that for every
  `aas : AdditiveAccessStructure L T`, the assembled strategy `universalBinningStrategy`
  achieves `posAchievableAASRate p aas`.
- `isAchievableAASRateTuple_posAchievableAASRate_universal`,
  `isAchievableAASRateTuple_max_zero_achievableAASRate_universal`, and
  `isAchievableAASRateTuple_achievableAASRate_universal`: Theorem 1 corollaries obtained directly
  from the universal AAS-oblivious binning sequence.
-/

public section
noncomputable section

namespace Papers.arxiv_2601_09640

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

section UniversalAchievabilityProof
variable {L Y : Type*} {X : L → Type*} {T : ℕ}

private local instance instNeZero_keyCard_u
    {n : ℕ} (strat : AASStrategy L T Y X n) (t : Fin T) : NeZero (strat.keyCard t) :=
  ⟨(strat.keyCard_pos t).ne'⟩

private local instance instNeZero_msgCard_u
    {n : ℕ} (strat : AASStrategy L T Y X n) (t : Fin T) : NeZero (strat.msgCard t) :=
  ⟨(strat.msgCard_pos t).ne'⟩

private def uCardOfExp (x : ℝ) : ℕ := max 1 ⌈Real.exp x⌉₊

private local instance instNeZero_uCardOfExp (x : ℝ) : NeZero (uCardOfExp x) :=
  ⟨Nat.ne_of_gt (Nat.le_max_left 1 ⌈Real.exp x⌉₊)⟩

private lemma uCardOfExp_pos (x : ℝ) : 0 < uCardOfExp x :=
  Nat.le_max_left 1 ⌈Real.exp x⌉₊

private lemma exp_le_uCardOfExp {x : ℝ} : Real.exp x ≤ (uCardOfExp x : ℝ) :=
  (Nat.le_ceil (Real.exp x)).trans (Nat.cast_le.mpr (Nat.le_max_right 1 ⌈Real.exp x⌉₊))

private lemma uCardOfExp_le_two_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    (uCardOfExp x : ℝ) ≤ 2 * Real.exp x := by
  have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx
  have hceil : 1 ≤ ⌈Real.exp x⌉₊ :=
    Nat.one_le_cast.mp (h1.trans (Nat.le_ceil (Real.exp x)))
  rw [uCardOfExp, max_eq_right hceil]
  linarith [(Nat.ceil_lt_add_one (Real.exp_nonneg x)).le]

private lemma tendsto_finset_sum_zero_u {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_exp_neg_mul_atTop_u {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) Filter.atTop (nhds 0) := by
  have hinv0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ ↦ c⁻¹ * ((n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hinv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc hn_pos
  have hexp : c * (n : ℝ) ≤ Real.exp (c * (n : ℝ)) := by
    linarith [Real.add_one_le_exp (c * (n : ℝ))]
  rw [neg_mul, Real.exp_neg, ← mul_inv]
  exact inv_anti₀ hcn_pos hexp

private lemma tendsto_mul_exp_neg_mul_atTop_u {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * (n : ℝ))) Filter.atTop (nhds 0) := by
  have hinv0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (4 / c ^ 2) * ((n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hinv0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Filter.Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have half_nn : 0 ≤ c * (n : ℝ) / 2 := by positivity
  have half_le : c * (n : ℝ) / 2 ≤ Real.exp (c * (n : ℝ) / 2) := by
    linarith [Real.add_one_le_exp (c * (n : ℝ) / 2)]
  have hsq : (c * (n : ℝ) / 2) ^ 2 ≤ Real.exp (c * (n : ℝ)) := by
    calc (c * (n : ℝ) / 2) ^ 2
        ≤ (Real.exp (c * (n : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ half_nn half_le 2
      _ = Real.exp (c * (n : ℝ)) := by rw [sq, ← Real.exp_add, add_halves]
  have hsq_pos : 0 < (c * (n : ℝ) / 2) ^ 2 := by positivity
  calc (n : ℝ) * Real.exp (-c * (n : ℝ))
      = (n : ℝ) * (Real.exp (c * (n : ℝ)))⁻¹ := by rw [neg_mul, Real.exp_neg]
    _ ≤ (n : ℝ) * ((c * (n : ℝ) / 2) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hsq_pos hsq) hn_pos.le
    _ = (4 / c ^ 2) * ((n : ℝ))⁻¹ := by
        have := hc.ne'; have := hn_pos.ne'; field_simp; ring

private lemma exists_universal_typicalityDelta_and_entropy_bound
    {L Y : Type*} {X : L → Type*} [Finite L] [DecidableEq L] [Fintype Y]
    [∀ l, Fintype (X l)] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) :
    ∃ M_H H_max : ℝ, 0 ≤ M_H ∧ 0 ≤ H_max ∧
      (∀ S : Finset L, ∀ {ε : ℝ}, 0 ≤ ε →
        typicalityDelta (dmsCoalitionDealerPMF p S) ε ≤ M_H * ε) ∧
      (∀ S : Finset L, dmsCondEntropy p S ≤ H_max) := by
  let _ : Fintype L := Fintype.ofFinite L
  let cSlack (S : Finset L) : ℝ :=
    pmfShannonEntropyReal (dmsCoalitionDealerPMF p S) +
      pmfShannonEntropyReal ((dmsCoalitionDealerPMF p S).map Prod.fst)
  have hcSlack_nn (S : Finset L) : 0 ≤ cSlack S :=
    add_nonneg (pmfShannonEntropyReal_nonneg _) (pmfShannonEntropyReal_nonneg _)
  let M_H : ℝ := ∑ S : Finset L, cSlack S
  let H_max : ℝ := ∑ S : Finset L, dmsCondEntropy p S
  refine ⟨M_H, H_max,
    Finset.sum_nonneg fun S _ ↦ hcSlack_nn S,
    Finset.sum_nonneg fun S _ ↦ dmsCondEntropy_nonneg p S,
    fun S {ε} hε ↦ ?_,
    fun S ↦ Finset.single_le_sum (fun S' _ ↦ dmsCondEntropy_nonneg p S') (Finset.mem_univ S)⟩
  rw [typicalityDelta_def, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hε
  exact Finset.single_le_sum (fun S' _ ↦ hcSlack_nn S') (Finset.mem_univ S)

private def uKFn {L Y : Type*} {X : L → Type*} [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (M_H ε : ℝ) (A_t : Finset (Finset L)) : ℕ :=
  if hA : A_t.Nonempty then
    Nat.ceil ((A_t.sup' hA (dmsCondEntropy p) + (M_H + 1) * ε) / ε)
  else 0

private def uSigmaFn {L Y : Type*} {X : L → Type*} [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (M_H ε : ℝ) (A_t U_t : Finset (Finset L)) : ℕ :=
  if hAU : A_t.Nonempty ∧ U_t.Nonempty then
    Int.toNat ⌊(U_t.inf' hAU.2 (dmsCondEntropy p) - (uKFn p M_H ε A_t : ℝ) * ε -
      (3 * M_H + 1) * ε) / ε⌋
  else 0

private lemma uKFn_mono {L Y : Type*} {X : L → Type*} [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) {M_H ε : ℝ} (hε : 0 < ε) :
    Monotone (uKFn p M_H ε) := by
  intro A₁ A₂ h12
  by_cases hA₁ : A₁.Nonempty
  · have hA₂ : A₂.Nonempty := hA₁.mono h12
    simp only [uKFn, hA₁, hA₂, dite_true]
    refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ hε.le)
    exact add_le_add (Finset.sup'_mono (dmsCondEntropy p) h12 hA₁) le_rfl
  · simp only [uKFn, hA₁, dite_false]
    exact Nat.zero_le _

private lemma uKFn_le_ceil {L Y : Type*} {X : L → Type*} [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) {M_H H_max ε : ℝ} (hε : 0 < ε)
    (hH : ∀ S : Finset L, dmsCondEntropy p S ≤ H_max) (A_t : Finset (Finset L)) :
    uKFn p M_H ε A_t ≤ Nat.ceil ((H_max + (M_H + 1) * ε) / ε) := by
  dsimp only [uKFn]
  split_ifs with hA
  · refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ hε.le)
    exact add_le_add (Finset.sup'_le hA _ fun S _ ↦ hH S) le_rfl
  · exact Nat.zero_le _

private lemma uSigmaFn_le_toNat {L Y : Type*} {X : L → Type*} [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) {M_H H_max ε : ℝ} (hMH : 0 ≤ M_H) (hε : 0 < ε)
    (hH : ∀ S : Finset L, dmsCondEntropy p S ≤ H_max) (A_t U_t : Finset (Finset L)) :
    uSigmaFn p M_H ε A_t U_t ≤ Int.toNat ⌊H_max / ε⌋ := by
  dsimp only [uSigmaFn]
  split_ifs with hAU
  · refine Int.toNat_le_toNat (Int.floor_mono ?_)
    refine div_le_div_of_nonneg_right ?_ hε.le
    obtain ⟨U₀, hU₀⟩ := hAU.2
    have hinf : U_t.inf' hAU.2 (dmsCondEntropy p) ≤ H_max :=
      (Finset.inf'_le (dmsCondEntropy p) hU₀).trans (hH U₀)
    have hk_nn : 0 ≤ (uKFn p M_H ε A_t : ℝ) * ε := by positivity
    have h3_nn : 0 ≤ (3 * M_H + 1) * ε := by positivity
    linarith
  · exact Nat.zero_le _

private lemma le_uKFn_mul {L Y : Type*} {X : L → Type*} [Fintype Y] [MeasurableSpace Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (M_H : ℝ) {ε : ℝ} (hε : 0 < ε)
    {A_t : Finset (Finset L)} (hA : A_t.Nonempty) :
    A_t.sup' hA (dmsCondEntropy p) + (M_H + 1) * ε ≤ (uKFn p M_H ε A_t : ℝ) * ε := by
  simp only [uKFn, hA, dite_true]
  exact (div_le_iff₀ hε).mp (Nat.le_ceil _)

private lemma uKFn_mul_lt {L Y : Type*} {X : L → Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) {M_H ε : ℝ} (hMH : 0 ≤ M_H) (hε : 0 < ε)
    {A_t : Finset (Finset L)} (hA : A_t.Nonempty) :
    (uKFn p M_H ε A_t : ℝ) * ε < A_t.sup' hA (dmsCondEntropy p) + (M_H + 2) * ε := by
  simp only [uKFn, hA, dite_true]
  have ⟨A₀, hA₀⟩ := hA
  have hsup_nn : 0 ≤ A_t.sup' hA (dmsCondEntropy p) :=
    (dmsCondEntropy_nonneg p A₀).trans (Finset.le_sup' (dmsCondEntropy p) hA₀)
  have hnum_nn : 0 ≤ (A_t.sup' hA (dmsCondEntropy p) + (M_H + 1) * ε) / ε := by positivity
  have hceil := Nat.ceil_lt_add_one hnum_nn
  have hmul : ((⌈(A_t.sup' hA (dmsCondEntropy p) + (M_H + 1) * ε) / ε⌉₊ : ℝ)) * ε <
      ((A_t.sup' hA (dmsCondEntropy p) + (M_H + 1) * ε) / ε + 1) * ε :=
    mul_lt_mul_of_pos_right hceil hε
  have hε_ne : ε ≠ 0 := hε.ne'
  calc ((⌈(A_t.sup' hA (dmsCondEntropy p) + (M_H + 1) * ε) / ε⌉₊ : ℝ)) * ε
      < ((A_t.sup' hA (dmsCondEntropy p) + (M_H + 1) * ε) / ε + 1) * ε := hmul
    _ = A_t.sup' hA (dmsCondEntropy p) + (M_H + 2) * ε := by field_simp; ring

private lemma uKFn_mul_add_uSigmaFn_mul_le {L Y : Type*} {X : L → Type*}
    [Fintype Y] [MeasurableSpace Y] [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)]
    (p : PMF (Y × (∀ l : L, X l))) {M_H ε : ℝ} (hε : 0 < ε)
    {A_t U_t : Finset (Finset L)} (hpos : 0 < uSigmaFn p M_H ε A_t U_t) :
    ∃ (_ : A_t.Nonempty) (hU : U_t.Nonempty),
      (uKFn p M_H ε A_t : ℝ) * ε + (uSigmaFn p M_H ε A_t U_t : ℝ) * ε ≤
        U_t.inf' hU (dmsCondEntropy p) - (3 * M_H + 1) * ε := by
  have hAU : A_t.Nonempty ∧ U_t.Nonempty := by
    by_contra hnot
    have hσ0 : uSigmaFn p M_H ε A_t U_t = 0 := by
      dsimp only [uSigmaFn]
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
    omega
  refine ⟨hAU.1, hAU.2, ?_⟩
  have hσ_eq : uSigmaFn p M_H ε A_t U_t =
      Int.toNat ⌊(U_t.inf' hAU.2 (dmsCondEntropy p) - (uKFn p M_H ε A_t : ℝ) * ε -
        (3 * M_H + 1) * ε) / ε⌋ := by
    dsimp only [uSigmaFn]
    rw [dite_eq_left_of_eq_true (eq_true hAU)]
  rw [hσ_eq] at hpos ⊢
  have hfl_pos : (0 : ℤ) < ⌊(U_t.inf' hAU.2 (dmsCondEntropy p) -
      (uKFn p M_H ε A_t : ℝ) * ε - (3 * M_H + 1) * ε) / ε⌋ := by
    by_contra hle
    have hzero : Int.toNat ⌊(U_t.inf' hAU.2 (dmsCondEntropy p) -
        (uKFn p M_H ε A_t : ℝ) * ε - (3 * M_H + 1) * ε) / ε⌋ = 0 :=
      Int.toNat_of_nonpos (not_lt.mp hle)
    omega
  have hcast : ((Int.toNat ⌊(U_t.inf' hAU.2 (dmsCondEntropy p) -
      (uKFn p M_H ε A_t : ℝ) * ε - (3 * M_H + 1) * ε) / ε⌋ : ℕ) : ℝ) =
      (⌊(U_t.inf' hAU.2 (dmsCondEntropy p) -
        (uKFn p M_H ε A_t : ℝ) * ε - (3 * M_H + 1) * ε) / ε⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfl_pos.le
  have hle_x : (⌊(U_t.inf' hAU.2 (dmsCondEntropy p) -
      (uKFn p M_H ε A_t : ℝ) * ε - (3 * M_H + 1) * ε) / ε⌋ : ℝ) ≤
      (U_t.inf' hAU.2 (dmsCondEntropy p) -
        (uKFn p M_H ε A_t : ℝ) * ε - (3 * M_H + 1) * ε) / ε :=
    Int.floor_le _
  rw [hcast]
  have hmul := (le_div_iff₀ hε).mp hle_x
  linarith

private lemma abs_uSigmaFn_mul_sub_max_zero_le {L Y : Type*} {X : L → Type*}
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) {M_H ε : ℝ} (hMH : 0 ≤ M_H) (hε : 0 < ε)
    {A_t U_t : Finset (Finset L)} (hA : A_t.Nonempty) (hU : U_t.Nonempty) :
    |(uSigmaFn p M_H ε A_t U_t : ℝ) * ε -
        max 0 (U_t.inf' hU (dmsCondEntropy p) - A_t.sup' hA (dmsCondEntropy p))| ≤
      (4 * M_H + 4) * ε := by
  let gap := U_t.inf' hU (dmsCondEntropy p) - A_t.sup' hA (dmsCondEntropy p)
  let x := (U_t.inf' hU (dmsCondEntropy p) - (uKFn p M_H ε A_t : ℝ) * ε -
    (3 * M_H + 1) * ε) / ε
  have hσ_eq : uSigmaFn p M_H ε A_t U_t = Int.toNat ⌊x⌋ := by
    dsimp only [uSigmaFn]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hA, hU⟩)]
  have hk_ge := le_uKFn_mul p M_H hε hA
  have hx_le : x * ε ≤ gap - (4 * M_H + 2) * ε := by
    have hε_ne : ε ≠ 0 := hε.ne'
    calc x * ε = U_t.inf' hU (dmsCondEntropy p) - (uKFn p M_H ε A_t : ℝ) * ε -
          (3 * M_H + 1) * ε := by dsimp only [x]; field_simp
      _ ≤ U_t.inf' hU (dmsCondEntropy p) - (A_t.sup' hA (dmsCondEntropy p) + (M_H + 1) * ε) -
          (3 * M_H + 1) * ε := by linarith
      _ = gap - (4 * M_H + 2) * ε := by dsimp only [gap]; ring
  by_cases hgap : gap ≤ 0
  · have hx_neg : x < 0 := by
      have : x * ε < 0 := by
        have hpos_eps : 0 < (4 * M_H + 2) * ε := by positivity
        linarith
      exact (mul_neg_iff.mp this).elim (fun h ↦ absurd h.2 hε.not_gt) (fun h ↦ h.1)
    have hfl_neg : ⌊x⌋ < 0 := Int.floor_lt.mpr (by simpa using hx_neg)
    have hσ0 : uSigmaFn p M_H ε A_t U_t = 0 := by
      rw [hσ_eq]; exact Int.toNat_of_nonpos hfl_neg.le
    rw [hσ0, Nat.cast_zero, zero_mul, max_eq_left hgap, sub_self, abs_zero]
    positivity
  · have hgap_pos : 0 < gap := lt_of_not_ge hgap
    rw [max_eq_right hgap_pos.le]
    have hupper : (uSigmaFn p M_H ε A_t U_t : ℝ) * ε ≤ gap := by
      rw [hσ_eq]
      by_cases hfl : 0 ≤ ⌊x⌋
      · have hcast : ((Int.toNat ⌊x⌋ : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl
        rw [hcast]
        have h1 : (⌊x⌋ : ℝ) * ε ≤ x * ε := mul_le_mul_of_nonneg_right (Int.floor_le x) hε.le
        have h2 : 0 ≤ (4 * M_H + 2) * ε := by positivity
        linarith
      · have h0 : Int.toNat ⌊x⌋ = 0 := Int.toNat_of_nonpos (not_le.mp hfl).le
        rw [h0, Nat.cast_zero, zero_mul]
        exact hgap_pos.le
    have hk_lt := uKFn_mul_lt p hMH hε hA
    have hx_gt : gap - (4 * M_H + 3) * ε < x * ε := by
      have hε_ne : ε ≠ 0 := hε.ne'
      calc gap - (4 * M_H + 3) * ε
          = U_t.inf' hU (dmsCondEntropy p) - (A_t.sup' hA (dmsCondEntropy p) + (M_H + 2) * ε) -
              (3 * M_H + 1) * ε := by dsimp only [gap]; ring
        _ < U_t.inf' hU (dmsCondEntropy p) - (uKFn p M_H ε A_t : ℝ) * ε -
              (3 * M_H + 1) * ε := by linarith
        _ = x * ε := by dsimp only [x]; field_simp
    have hfl_ge : x - 1 < (Int.toNat ⌊x⌋ : ℝ) := by
      have h1 : x - 1 < (⌊x⌋ : ℝ) := by linarith [Int.lt_floor_add_one x]
      have h2 : (⌊x⌋ : ℝ) ≤ ((Int.toNat ⌊x⌋ : ℕ) : ℝ) := by
        exact_mod_cast Int.self_le_toNat ⌊x⌋
      linarith
    have hlower : gap - (4 * M_H + 4) * ε ≤ (uSigmaFn p M_H ε A_t U_t : ℝ) * ε := by
      rw [hσ_eq]
      have h1 : (x - 1) * ε ≤ (Int.toNat ⌊x⌋ : ℝ) * ε :=
        mul_le_mul_of_nonneg_right hfl_ge.le hε.le
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 1 via AAS-oblivious universal quantized random binning**
(Section I line 107, Section IV-A line 255, and Section IV-C–D lines 832–1006 of Miller–Chou,
arXiv:2601.09640v1): for any discrete memoryless source `p` and time horizon `T`, there exists a
single universal sequence of quantized binning parameters `(b, M_eps, S_eps, ε, k, σ)` and
binning configurations `cfg : ∀ n, BinningConfig Y n (b n) (M_eps n) (S_eps n)` chosen *a priori*
with zero knowledge of `aas`, such that for every `aas : AdditiveAccessStructure L T`, the
assembled strategy `universalBinningStrategy` achieves `posAchievableAASRate p aas`. -/
theorem exists_universal_binningConfig_achievableAASRate
    [Finite L] [DecidableEq L] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (T : ℕ) :
    ∃ (b M_eps S_eps : ℕ → ℕ)
      (_ : ∀ n, NeZero (M_eps n)) (_ : ∀ n, NeZero (S_eps n))
      (ε : ℕ → ℝ) (k : ℕ → Finset (Finset L) → ℕ)
      (σ : ℕ → Finset (Finset L) → Finset (Finset L) → ℕ)
      (hk : ∀ n A_t, k n A_t ≤ b n) (hσ : ∀ n A_t U_t, σ n A_t U_t ≤ b n)
      (hk_mono : ∀ n, Monotone (k n))
      (cfg : ∀ n : ℕ, BinningConfig Y n (b n) (M_eps n) (S_eps n)),
      ∀ (aas : AdditiveAccessStructure L T),
        let strat (n : ℕ) : AASStrategy L T Y X n :=
          universalBinningStrategy p (ε n) (k n) (σ n) (hk n) (hσ n) (hk_mono n) (cfg n) aas
        ∀ t : Fin T,
          Filter.Tendsto (fun n ↦ (strat n).secretRate t) Filter.atTop
            (nhds (posAchievableAASRate p aas t)) ∧
          (∀ A ∈ aas.auth t,
            Filter.Tendsto (fun n ↦ decodingErrorProb p (strat n) aas t A)
              Filter.atTop (nhds 0)) ∧
          (∀ U ∈ aas.unauth t,
            Filter.Tendsto (fun n ↦ secrecyLeakage p (strat n) aas t U)
              Filter.atTop (nhds 0)) ∧
          Filter.Tendsto (fun n ↦ uniformityDeficit p (strat n) aas t)
            Filter.atTop (nhds 0) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨M_H, H_max, hMH_nn, hHmax_nn, hdelta_le, hH_le⟩ :=
    exists_universal_typicalityDelta_and_entropy_bound p
  let epsSeq (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have heps_pos (m : ℕ) : 0 < epsSeq m := by positivity
  let bSeq (m : ℕ) : ℕ :=
    max (Nat.ceil ((H_max + (M_H + 1) * epsSeq m) / epsSeq m)) (Int.toNat ⌊H_max / epsSeq m⌋)
  let MSeq (m n : ℕ) : ℕ := uCardOfExp ((n : ℝ) * epsSeq m)
  let UB (m n : ℕ) : ℝ :=
    ∑ _t : Fin T, ∑ A_t : Finset (Finset L), ∑ U_t ∈ (Finset.univ \ A_t).powerset,
      ((∑ A ∈ A_t, (atypicalProb (dmsCoalitionDealerPMF p A) n (epsSeq m) +
          ((MSeq m n : ℝ) ^ (uKFn p M_H (epsSeq m) A_t))⁻¹ *
            Real.exp ((n : ℝ) * (dmsCondEntropy p A +
              typicalityDelta (dmsCoalitionDealerPMF p A) (epsSeq m))))) +
        (∑ U ∈ (if 0 < uSigmaFn p M_H (epsSeq m) A_t U_t then U_t else ∅),
          (Real.sqrt ((MSeq m n : ℝ) ^ (uKFn p M_H (epsSeq m) A_t) *
              (MSeq m n : ℝ) ^ (uSigmaFn p M_H (epsSeq m) A_t U_t) *
              Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
                3 * typicalityDelta (dmsCoalitionDealerPMF p U) (epsSeq m)))) +
            2 * atypicalProb (dmsCoalitionDealerPMF p U) n (epsSeq m))))
  have hUB_nonneg (m n : ℕ) : 0 ≤ UB m n := by
    refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun A_t _ ↦
      Finset.sum_nonneg fun U_t _ ↦ add_nonneg
        (Finset.sum_nonneg fun A _ ↦ add_nonneg (atypicalProb_nonneg _ _ _)
          (mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)) (Real.exp_pos _).le))
        (Finset.sum_nonneg fun U _ ↦ add_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (by norm_num) (atypicalProb_nonneg _ _ _)))
  have hUB_le_majorant (m n : ℕ) :
      UB m n ≤ ∑ _t : Fin T, ∑ A_t : Finset (Finset L), ∑ U_t ∈ (Finset.univ \ A_t).powerset,
        ((∑ A ∈ A_t, (atypicalProb (dmsCoalitionDealerPMF p A) n (epsSeq m) +
            Real.exp (-epsSeq m * (n : ℝ)))) +
          (∑ U ∈ (if 0 < uSigmaFn p M_H (epsSeq m) A_t U_t then U_t else ∅),
            ((2 : ℝ) ^ (bSeq m) * Real.exp (-(epsSeq m / 2) * (n : ℝ)) +
              2 * atypicalProb (dmsCoalitionDealerPMF p U) n (epsSeq m)))) := by
    refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun A_t _ ↦
      Finset.sum_le_sum fun U_t _ ↦ add_le_add
        (Finset.sum_le_sum fun A hA ↦ add_le_add le_rfl ?_)
        (Finset.sum_le_sum fun U hU' ↦ add_le_add ?_ le_rfl)
    · have hA_ne : A_t.Nonempty := ⟨A, hA⟩
      have hk_ge := le_uKFn_mul p M_H (heps_pos m) hA_ne
      have hpow_ge : Real.exp ((n : ℝ) * ((uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m)) ≤
          (MSeq m n : ℝ) ^ (uKFn p M_H (epsSeq m) A_t) := by
        calc Real.exp ((n : ℝ) * ((uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m))
            = (Real.exp ((n : ℝ) * epsSeq m)) ^ (uKFn p M_H (epsSeq m) A_t) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (MSeq m n : ℝ) ^ (uKFn p M_H (epsSeq m) A_t) :=
              pow_le_pow_left₀ (Real.exp_pos _).le exp_le_uCardOfExp _
      have hinv_le : ((MSeq m n : ℝ) ^ (uKFn p M_H (epsSeq m) A_t))⁻¹ ≤
          Real.exp (-(n : ℝ) * ((uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m)) := by
        rw [neg_mul, Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) hpow_ge
      have hH_le_A : dmsCondEntropy p A +
          typicalityDelta (dmsCoalitionDealerPMF p A) (epsSeq m) ≤
          (uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m - epsSeq m := by
        have h1 : dmsCondEntropy p A ≤ A_t.sup' hA_ne (dmsCondEntropy p) :=
          Finset.le_sup' (dmsCondEntropy p) hA
        have h2 := hdelta_le A (heps_pos m).le
        linarith
      calc ((MSeq m n : ℝ) ^ (uKFn p M_H (epsSeq m) A_t))⁻¹ *
            Real.exp ((n : ℝ) * (dmsCondEntropy p A +
              typicalityDelta (dmsCoalitionDealerPMF p A) (epsSeq m)))
          ≤ Real.exp (-(n : ℝ) * ((uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m)) *
              Real.exp ((n : ℝ) * ((uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m - epsSeq m)) :=
            mul_le_mul hinv_le
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH_le_A (Nat.cast_nonneg n)))
              (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-epsSeq m * (n : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
    · have hσ_pos : 0 < uSigmaFn p M_H (epsSeq m) A_t U_t := by
        by_contra hle
        simp only [hle, ite_false] at hU'
        exact Finset.notMem_empty U hU'
      have hU_mem : U ∈ U_t := by
        have : (if 0 < uSigmaFn p M_H (epsSeq m) A_t U_t then U_t else ∅) = U_t := by
          simp [hσ_pos]
        rwa [← this]
      obtain ⟨_, hU_ne, hsum_le⟩ := uKFn_mul_add_uSigmaFn_mul_le p (heps_pos m) hσ_pos
      have hk_le_b : uKFn p M_H (epsSeq m) A_t ≤ bSeq m :=
        (uKFn_le_ceil p (heps_pos m) hH_le A_t).trans (le_max_left _ _)
      have hσ_le_b : uSigmaFn p M_H (epsSeq m) A_t U_t ≤ bSeq m :=
        (uSigmaFn_le_toNat p hMH_nn (heps_pos m) hH_le A_t U_t).trans (le_max_right _ _)
      have hM_le : (MSeq m n : ℝ) ≤ 2 * Real.exp ((n : ℝ) * epsSeq m) :=
        uCardOfExp_le_two_mul_exp (mul_nonneg (Nat.cast_nonneg n) (heps_pos m).le)
      have hk_pow : (MSeq m n : ℝ) ^ (uKFn p M_H (epsSeq m) A_t) ≤
          (2 : ℝ) ^ (bSeq m) *
            Real.exp ((n : ℝ) * ((uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m)) := by
        calc (MSeq m n : ℝ) ^ (uKFn p M_H (epsSeq m) A_t)
            ≤ (2 * Real.exp ((n : ℝ) * epsSeq m)) ^ (uKFn p M_H (epsSeq m) A_t) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le _
          _ = (2 : ℝ) ^ (uKFn p M_H (epsSeq m) A_t) *
              Real.exp ((n : ℝ) * ((uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m)) := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
          _ ≤ (2 : ℝ) ^ (bSeq m) *
              Real.exp ((n : ℝ) * ((uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk_le_b)
                (Real.exp_pos _).le
      have hσ_pow : (MSeq m n : ℝ) ^ (uSigmaFn p M_H (epsSeq m) A_t U_t) ≤
          (2 : ℝ) ^ (bSeq m) *
            Real.exp ((n : ℝ) * ((uSigmaFn p M_H (epsSeq m) A_t U_t : ℝ) * epsSeq m)) := by
        calc (MSeq m n : ℝ) ^ (uSigmaFn p M_H (epsSeq m) A_t U_t)
            ≤ (2 * Real.exp ((n : ℝ) * epsSeq m)) ^ (uSigmaFn p M_H (epsSeq m) A_t U_t) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le _
          _ = (2 : ℝ) ^ (uSigmaFn p M_H (epsSeq m) A_t U_t) *
              Real.exp ((n : ℝ) * ((uSigmaFn p M_H (epsSeq m) A_t U_t : ℝ) * epsSeq m)) := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
          _ ≤ (2 : ℝ) ^ (bSeq m) *
              Real.exp ((n : ℝ) * ((uSigmaFn p M_H (epsSeq m) A_t U_t : ℝ) * epsSeq m)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hσ_le_b)
                (Real.exp_pos _).le
      have hH_ge_U : (uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m +
          (uSigmaFn p M_H (epsSeq m) A_t U_t : ℝ) * epsSeq m + epsSeq m ≤
          dmsCondEntropy p U - 3 * typicalityDelta (dmsCoalitionDealerPMF p U) (epsSeq m) := by
        have h1 : U_t.inf' hU_ne (dmsCondEntropy p) ≤ dmsCondEntropy p U :=
          Finset.inf'_le (dmsCondEntropy p) hU_mem
        have h2 := hdelta_le U (heps_pos m).le
        linarith
      have hinside :
          (MSeq m n : ℝ) ^ (uKFn p M_H (epsSeq m) A_t) *
            (MSeq m n : ℝ) ^ (uSigmaFn p M_H (epsSeq m) A_t U_t) *
            Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
              3 * typicalityDelta (dmsCoalitionDealerPMF p U) (epsSeq m))) ≤
          ((2 : ℝ) ^ (bSeq m)) ^ 2 * Real.exp (-epsSeq m * (n : ℝ)) := by
        calc (MSeq m n : ℝ) ^ (uKFn p M_H (epsSeq m) A_t) *
              (MSeq m n : ℝ) ^ (uSigmaFn p M_H (epsSeq m) A_t U_t) *
              Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
                3 * typicalityDelta (dmsCoalitionDealerPMF p U) (epsSeq m)))
            ≤ ((2 : ℝ) ^ (bSeq m) *
                Real.exp ((n : ℝ) * ((uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m))) *
              ((2 : ℝ) ^ (bSeq m) *
                Real.exp ((n : ℝ) * ((uSigmaFn p M_H (epsSeq m) A_t U_t : ℝ) * epsSeq m))) *
              Real.exp (-(n : ℝ) * ((uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m +
                (uSigmaFn p M_H (epsSeq m) A_t U_t : ℝ) * epsSeq m + epsSeq m)) := by
              refine mul_le_mul
                (mul_le_mul hk_pow hσ_pow (pow_nonneg (Nat.cast_nonneg _) _) (by positivity))
                (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
              nlinarith [Nat.cast_nonneg (α := ℝ) n, hH_ge_U]
          _ = ((2 : ℝ) ^ (bSeq m)) ^ 2 * Real.exp (-epsSeq m * (n : ℝ)) := by
              have hexp :
                  Real.exp ((n : ℝ) * ((uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m)) *
                    Real.exp ((n : ℝ) * ((uSigmaFn p M_H (epsSeq m) A_t U_t : ℝ) * epsSeq m)) *
                    Real.exp (-(n : ℝ) * ((uKFn p M_H (epsSeq m) A_t : ℝ) * epsSeq m +
                      (uSigmaFn p M_H (epsSeq m) A_t U_t : ℝ) * epsSeq m + epsSeq m)) =
                    Real.exp (-epsSeq m * (n : ℝ)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              linear_combination ((2 : ℝ) ^ (bSeq m) * (2 : ℝ) ^ (bSeq m)) * hexp
      calc Real.sqrt ((MSeq m n : ℝ) ^ (uKFn p M_H (epsSeq m) A_t) *
              (MSeq m n : ℝ) ^ (uSigmaFn p M_H (epsSeq m) A_t U_t) *
              Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
                3 * typicalityDelta (dmsCoalitionDealerPMF p U) (epsSeq m))))
          ≤ Real.sqrt (((2 : ℝ) ^ (bSeq m)) ^ 2 * Real.exp (-epsSeq m * (n : ℝ))) :=
            Real.sqrt_le_sqrt hinside
        _ = (2 : ℝ) ^ (bSeq m) * Real.exp (-(epsSeq m / 2) * (n : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
            congr 1
            have hsq : Real.exp (-epsSeq m * (n : ℝ)) =
                (Real.exp (-(epsSeq m / 2) * (n : ℝ))) ^ 2 := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hUB_zero (m : ℕ) : Filter.Tendsto (UB m) Filter.atTop (nhds 0) := by
    have hmaj : Filter.Tendsto (fun n : ℕ ↦
        ∑ _t : Fin T, ∑ A_t : Finset (Finset L), ∑ U_t ∈ (Finset.univ \ A_t).powerset,
          ((∑ A ∈ A_t, (atypicalProb (dmsCoalitionDealerPMF p A) n (epsSeq m) +
              Real.exp (-epsSeq m * (n : ℝ)))) +
            (∑ U ∈ (if 0 < uSigmaFn p M_H (epsSeq m) A_t U_t then U_t else ∅),
              ((2 : ℝ) ^ (bSeq m) * Real.exp (-(epsSeq m / 2) * (n : ℝ)) +
                2 * atypicalProb (dmsCoalitionDealerPMF p U) n (epsSeq m)))))
        Filter.atTop (nhds 0) := by
      refine tendsto_finset_sum_zero_u Finset.univ fun _ _ ↦
        tendsto_finset_sum_zero_u Finset.univ fun A_t _ ↦
        tendsto_finset_sum_zero_u _ fun U_t _ ↦ ?_
      have h1 := tendsto_finset_sum_zero_u A_t fun A _ ↦ by
        simpa using (tendsto_atypicalProb_zero (dmsCoalitionDealerPMF p A) (heps_pos m)).add
          (tendsto_exp_neg_mul_atTop_u (heps_pos m))
      have h2 := tendsto_finset_sum_zero_u
          (if 0 < uSigmaFn p M_H (epsSeq m) A_t U_t then U_t else ∅) fun U _ ↦ by
        have hexp := (tendsto_const_nhds (x := (2 : ℝ) ^ (bSeq m))).mul
          (tendsto_exp_neg_mul_atTop_u (by positivity : 0 < epsSeq m / 2))
        have hatyp := (tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_atypicalProb_zero (dmsCoalitionDealerPMF p U) (heps_pos m))
        simpa using hexp.add hatyp
      simpa using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (hUB_nonneg m) (hUB_le_majorant m)
  have hnUB_zero (m : ℕ) : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * UB m n) Filter.atTop (nhds 0) := by
    have hmaj : Filter.Tendsto (fun n : ℕ ↦
        ∑ _t : Fin T, ∑ A_t : Finset (Finset L), ∑ U_t ∈ (Finset.univ \ A_t).powerset,
          ((∑ A ∈ A_t, ((n : ℝ) * atypicalProb (dmsCoalitionDealerPMF p A) n (epsSeq m) +
              (n : ℝ) * Real.exp (-epsSeq m * (n : ℝ)))) +
            (∑ U ∈ (if 0 < uSigmaFn p M_H (epsSeq m) A_t U_t then U_t else ∅),
              ((2 : ℝ) ^ (bSeq m) * ((n : ℝ) * Real.exp (-(epsSeq m / 2) * (n : ℝ))) +
                2 * ((n : ℝ) * atypicalProb (dmsCoalitionDealerPMF p U) n (epsSeq m))))))
        Filter.atTop (nhds 0) := by
      refine tendsto_finset_sum_zero_u Finset.univ fun _ _ ↦
        tendsto_finset_sum_zero_u Finset.univ fun A_t _ ↦
        tendsto_finset_sum_zero_u _ fun U_t _ ↦ ?_
      have h1 := tendsto_finset_sum_zero_u A_t fun A _ ↦ by
        simpa using (tendsto_mul_atypicalProb_zero (dmsCoalitionDealerPMF p A) (heps_pos m)).add
          (tendsto_mul_exp_neg_mul_atTop_u (heps_pos m))
      have h2 := tendsto_finset_sum_zero_u
          (if 0 < uSigmaFn p M_H (epsSeq m) A_t U_t then U_t else ∅) fun U _ ↦ by
        have hexp := (tendsto_const_nhds (x := (2 : ℝ) ^ (bSeq m))).mul
          (tendsto_mul_exp_neg_mul_atTop_u (by positivity : 0 < epsSeq m / 2))
        have hatyp := (tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_mul_atypicalProb_zero (dmsCoalitionDealerPMF p U) (heps_pos m))
        simpa using hexp.add hatyp
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hUB_nonneg m n)) (fun n ↦ ?_)
    have hmul := mul_le_mul_of_nonneg_left (hUB_le_majorant m n) (Nat.cast_nonneg n)
    refine hmul.trans_eq ?_
    simp_rw [Finset.mul_sum, mul_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun A_t _ ↦
      Finset.sum_congr rfl fun U_t _ ↦ congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun A _ ↦ by ring)
        (Finset.sum_congr rfl fun U _ ↦ by ring)
  have hN (m : ℕ) : ∃ N : ℕ, 1 ≤ N ∧
      ∀ n ≥ N, UB m n ≤ epsSeq m ∧ (n : ℝ) * UB m n ≤ epsSeq m ∧
        (bSeq m : ℝ) * Real.log 2 ≤ (n : ℝ) ∧
        ((bSeq m : ℝ) * Real.log 2) / (n : ℝ) ≤ epsSeq m := by
    have h1 : ∀ᶠ (n : ℕ) in Filter.atTop, UB m n ≤ epsSeq m :=
      (hUB_zero m).eventually (eventually_le_nhds (heps_pos m))
    have h2 : ∀ᶠ (n : ℕ) in Filter.atTop, (n : ℝ) * UB m n ≤ epsSeq m :=
      (hnUB_zero m).eventually (eventually_le_nhds (heps_pos m))
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ ((bSeq m : ℝ) * Real.log 2) / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (bSeq m : ℝ) * Real.log 2)).mul hinv
    have h3 : ∀ᶠ (n : ℕ) in Filter.atTop, ((bSeq m : ℝ) * Real.log 2) / (n : ℝ) ≤ epsSeq m :=
      hdiv.eventually (eventually_le_nhds (heps_pos m))
    have h4 : ∀ᶠ (n : ℕ) in Filter.atTop, (bSeq m : ℝ) * Real.log 2 ≤ (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ((bSeq m : ℝ) * Real.log 2))] with n hn
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    obtain ⟨N, hN⟩ := (Filter.eventually_ge_atTop 1 |>.and
      (h1.and (h2.and (h4.and h3)))).exists_forall_of_atTop
    exact ⟨N, (hN N le_rfl).1, fun n hn ↦ (hN n hn).2⟩
  choose N hN_pos hN_spec using hN
  let M : ℕ → ℕ := Nat.rec (N 0) fun m prev ↦ max (prev + 1) (N (m + 1))
  have hM_succ (m : ℕ) : M (m + 1) = max (M m + 1) (N (m + 1)) := rfl
  have hM_strictMono : StrictMono M := strictMono_nat_of_lt_succ fun m ↦ by
    rw [hM_succ]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge_N (m : ℕ) : N m ≤ M m := by
    cases m with
    | zero => exact le_rfl
    | succ m => rw [hM_succ]; exact le_max_right _ _
  have hM_ge_succ (m : ℕ) : m + 1 ≤ M m := by
    induction m with
    | zero => exact hN_pos 0
    | succ m ih =>
      rw [hM_succ]
      exact Nat.le_trans (Nat.succ_le_succ ih) (le_max_left _ _)
  let sOf (n : ℕ) : Finset ℕ :=
    @Finset.filter ℕ (fun m ↦ M m ≤ n) (fun m ↦ Nat.decLe (M m) n) (Finset.range (n + 1))
  let mOf (n : ℕ) : ℕ :=
    if hs : (sOf n).Nonempty then (sOf n).max' hs else 0
  have hmOf_spec {n : ℕ} (hn : M 0 ≤ n) :
      M (mOf n) ≤ n ∧ ∀ m : ℕ, M m ≤ n → m ≤ mOf n := by
    have h0 : 0 ∈ sOf n :=
      (@Finset.mem_filter ℕ (fun m ↦ M m ≤ n) (fun m ↦ Nat.decLe (M m) n)
        (Finset.range (n + 1)) 0).mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), hn⟩
    have hs : (sOf n).Nonempty := ⟨0, h0⟩
    have hmOf_eq : mOf n = (sOf n).max' hs := by
      dsimp only [mOf]
      rw [dite_eq_left_of_eq_true (eq_true hs)]
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [hmOf_eq]
      exact ((@Finset.mem_filter ℕ (fun m ↦ M m ≤ n) (fun m ↦ Nat.decLe (M m) n)
        (Finset.range (n + 1)) ((sOf n).max' hs)).mp (Finset.max'_mem (sOf n) hs)).2
    · have hm_lt : m < n + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (hM_ge_succ m)) hm)
      rw [hmOf_eq]
      exact Finset.le_max' (sOf n) m
        ((@Finset.mem_filter ℕ (fun m ↦ M m ≤ n) (fun m ↦ Nat.decLe (M m) n)
          (Finset.range (n + 1)) m).mpr ⟨Finset.mem_range.mpr hm_lt, hm⟩)
  have hmOf_atTop : Filter.Tendsto mOf Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨max (M 0) (M m), fun n hn ↦ ?_⟩
    exact (hmOf_spec ((le_max_left _ _).trans hn)).2 m ((le_max_right _ _).trans hn)
  let b (n : ℕ) : ℕ := bSeq (mOf n)
  let M_eps (n : ℕ) : ℕ := MSeq (mOf n) n
  let ε (n : ℕ) : ℝ := epsSeq (mOf n)
  let k (n : ℕ) (A_t : Finset (Finset L)) : ℕ := uKFn p M_H (ε n) A_t
  let σ (n : ℕ) (A_t U_t : Finset (Finset L)) : ℕ := uSigmaFn p M_H (ε n) A_t U_t
  have hk (n : ℕ) (A_t : Finset (Finset L)) : k n A_t ≤ b n :=
    (uKFn_le_ceil p (heps_pos (mOf n)) hH_le A_t).trans (le_max_left _ _)
  have hσ (n : ℕ) (A_t U_t : Finset (Finset L)) : σ n A_t U_t ≤ b n :=
    (uSigmaFn_le_toNat p hMH_nn (heps_pos (mOf n)) hH_le A_t U_t).trans (le_max_right _ _)
  have hk_mono (n : ℕ) : Monotone (k n) := uKFn_mono p (heps_pos (mOf n))
  have hex_cfg (n : ℕ) :
      ∃ cfg : BinningConfig Y n (b n) (M_eps n) (M_eps n),
        (∑ _t : Fin T, ∑ A_t : Finset (Finset L),
          ∑ U_t ∈ (Finset.univ \ A_t).powerset,
            ((∑ A ∈ A_t, seqDecodingErrorProb p n (ε n) A
                (binningMsgPrefix cfg.1 (hk n A_t))) +
              (∑ U ∈ (if 0 < σ n A_t U_t then U_t else ∅), pmfVariationalDist
                (jointMSU p n U (binningMsgPrefix cfg.1 (hk n A_t))
                  (binningSecretPrefix cfg.2 (hσ n A_t U_t)))
                ((PMF.uniformFintype
                    ((Fin (k n A_t) → Fin (M_eps n)) ×
                      (Fin (σ n A_t U_t) → Fin (M_eps n)))).prod
                  ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U)))))) ≤
        UB (mOf n) n :=
    exists_universal_binningConfig_active p n (ε n) (fun A_t _ ↦ k n A_t) (σ n)
      (fun A_t _ ↦ hk n A_t) (hσ n) (fun A_t U_t ↦ if 0 < σ n A_t U_t then U_t else ∅)
  choose cfg hcfg_le using hex_cfg
  refine ⟨b, M_eps, M_eps, fun n ↦ inferInstance, fun n ↦ inferInstance,
    ε, k, σ, hk, hσ, hk_mono, cfg, fun aas ↦ ?_⟩
  intro strat t
  have hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have hadd1 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have heps_lim : Filter.Tendsto epsSeq Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp hadd1).congr fun m ↦ by simp [epsSeq]
    exact heps_lim.comp hmOf_atTop
  have hUB_diag : Filter.Tendsto (fun n ↦ UB (mOf n) n) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε_lim
      (Filter.Eventually.of_forall fun n ↦ hUB_nonneg (mOf n) n) ?_
    filter_upwards [Filter.eventually_ge_atTop (M 0)] with n hn
    exact (hN_spec (mOf n) n ((hM_ge_N (mOf n)).trans (hmOf_spec hn).1)).1
  have hnUB_diag : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * UB (mOf n) n) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε_lim
      (Filter.Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hUB_nonneg (mOf n) n)) ?_
    filter_upwards [Filter.eventually_ge_atTop (M 0)] with n hn
    obtain ⟨_, hnUB, _, _⟩ := hN_spec (mOf n) n ((hM_ge_N (mOf n)).trans (hmOf_spec hn).1)
    exact hnUB
  have hbLog_div_diag : Filter.Tendsto (fun n : ℕ ↦ ((b n : ℝ) * Real.log 2) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε_lim
      (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop (M 0)] with n hn
    obtain ⟨_, _, _, hbLog⟩ := hN_spec (mOf n) n ((hM_ge_N (mOf n)).trans (hmOf_spec hn).1)
    exact hbLog
  have hU_mem_pow (t' : Fin T) : aas.unauth t' ∈ (Finset.univ \ aas.auth t').powerset :=
    Finset.mem_powerset.mpr (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, (aas.disjoint t').symm⟩)
  have hstep_le (n : ℕ) :
      (∑ A ∈ aas.auth t, seqDecodingErrorProb p n (ε n) A
          (binningMsgPrefix (cfg n).1 (hk n (aas.auth t)))) +
        (∑ U ∈ (if 0 < σ n (aas.auth t) (aas.unauth t) then aas.unauth t else ∅),
          pmfVariationalDist
            (jointMSU p n U (binningMsgPrefix (cfg n).1 (hk n (aas.auth t)))
              (binningSecretPrefix (cfg n).2 (hσ n (aas.auth t) (aas.unauth t))))
            ((PMF.uniformFintype
                ((Fin (k n (aas.auth t)) → Fin (M_eps n)) ×
                  (Fin (σ n (aas.auth t) (aas.unauth t)) → Fin (M_eps n)))).prod
              ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U)))) ≤
      UB (mOf n) n := by
    let term (A_t U_t : Finset (Finset L)) : ℝ :=
      (∑ A ∈ A_t, seqDecodingErrorProb p n (ε n) A
          (binningMsgPrefix (cfg n).1 (hk n A_t))) +
        (∑ U ∈ (if 0 < σ n A_t U_t then U_t else ∅), pmfVariationalDist
          (jointMSU p n U (binningMsgPrefix (cfg n).1 (hk n A_t))
            (binningSecretPrefix (cfg n).2 (hσ n A_t U_t)))
          ((PMF.uniformFintype
              ((Fin (k n A_t) → Fin (M_eps n)) ×
                (Fin (σ n A_t U_t) → Fin (M_eps n)))).prod
            ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))))
    have hterm_nn (A_t U_t : Finset (Finset L)) : 0 ≤ term A_t U_t :=
      add_nonneg (Finset.sum_nonneg fun A _ ↦ seqDecodingErrorProb_nonneg _ _ _ _ _)
        (Finset.sum_nonneg fun U _ ↦ pmfVariationalDist_nonneg _ _)
    have h1 : term (aas.auth t) (aas.unauth t) ≤
        ∑ U_t ∈ (Finset.univ \ aas.auth t).powerset, term (aas.auth t) U_t :=
      Finset.single_le_sum (fun U_t _ ↦ hterm_nn (aas.auth t) U_t) (hU_mem_pow t)
    have h2 : (∑ U_t ∈ (Finset.univ \ aas.auth t).powerset, term (aas.auth t) U_t) ≤
        ∑ A_t : Finset (Finset L), ∑ U_t ∈ (Finset.univ \ A_t).powerset, term A_t U_t :=
      Finset.single_le_sum (f := fun A_t ↦ ∑ U_t ∈ (Finset.univ \ A_t).powerset, term A_t U_t)
        (fun A_t _ ↦ Finset.sum_nonneg fun U_t _ ↦ hterm_nn A_t U_t)
        (Finset.mem_univ (aas.auth t))
    have h3 : (∑ A_t : Finset (Finset L), ∑ U_t ∈ (Finset.univ \ A_t).powerset, term A_t U_t) ≤
        ∑ _t : Fin T, ∑ A_t : Finset (Finset L),
          ∑ U_t ∈ (Finset.univ \ A_t).powerset, term A_t U_t :=
      Finset.single_le_sum (f := fun _t : Fin T ↦ ∑ A_t : Finset (Finset L),
          ∑ U_t ∈ (Finset.univ \ A_t).powerset, term A_t U_t)
        (fun _ _ ↦ Finset.sum_nonneg fun A_t _ ↦
          Finset.sum_nonneg fun U_t _ ↦ hterm_nn A_t U_t)
        (Finset.mem_univ t)
    exact h1.trans (h2.trans (h3.trans (hcfg_le n)))
  have hErr : ∀ A ∈ aas.auth t,
      Filter.Tendsto (fun n ↦ decodingErrorProb p (strat n) aas t A) Filter.atTop (nhds 0) := by
    intro A hA
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUB_diag
      (fun n ↦ decodingErrorProb_nonneg p (strat n) aas t A) (fun n ↦ ?_)
    have hdec := decodingErrorProb_universalBinningStrategy_le p (ε n) (k n) (σ n)
      (hk n) (hσ n) (hk_mono n) (cfg n) aas t A
    have hA_le := Finset.single_le_sum
      (fun A' _ ↦ seqDecodingErrorProb_nonneg p n (ε n) A'
        (binningMsgPrefix (cfg n).1 (hk n (aas.auth t)))) hA
    have hV_nn : 0 ≤ ∑ U ∈ (if 0 < σ n (aas.auth t) (aas.unauth t) then aas.unauth t else ∅),
        pmfVariationalDist
          (jointMSU p n U (binningMsgPrefix (cfg n).1 (hk n (aas.auth t)))
            (binningSecretPrefix (cfg n).2 (hσ n (aas.auth t) (aas.unauth t))))
          ((PMF.uniformFintype
              ((Fin (k n (aas.auth t)) → Fin (M_eps n)) ×
                (Fin (σ n (aas.auth t) (aas.unauth t)) → Fin (M_eps n)))).prod
            ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))) :=
      Finset.sum_nonneg fun U _ ↦ pmfVariationalDist_nonneg _ _
    linarith [hdec, hA_le, hV_nn, hstep_le n]
  have hRate_eps : Filter.Tendsto (fun n ↦ (σ n (aas.auth t) (aas.unauth t) : ℝ) * ε n)
      Filter.atTop (nhds (posAchievableAASRate p aas t)) := by
    by_cases hUt : (aas.unauth t).Nonempty
    · rw [posAchievableAASRate_eq_max_zero_of_nonempty p aas t hUt]
      have hgap_eq : max 0 ((aas.unauth t).inf' hUt (dmsCondEntropy p) -
          (aas.auth t).sup' (aas.auth_nonempty t) (dmsCondEntropy p)) =
          max 0 (achievableAASRateAt p aas t hUt) := by
        rw [achievableAASRateAt_def, minUnauthCondEntropyAt_def, maxAuthCondEntropy_def]
      rw [← hgap_eq]
      have hbound : Filter.Tendsto (fun n ↦ (4 * M_H + 4) * ε n) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := 4 * M_H + 4)).mul hε_lim
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      simpa [Real.norm_eq_abs] using
        abs_uSigmaFn_mul_sub_max_zero_le p hMH_nn (heps_pos (mOf n)) (aas.auth_nonempty t) hUt
    · rw [posAchievableAASRate_eq_zero_of_not_nonempty p aas t hUt]
      have h0 (n : ℕ) : σ n (aas.auth t) (aas.unauth t) = 0 := by
        dsimp only [σ, uSigmaFn]
        split_ifs with h
        · exact absurd h.2 hUt
        · rfl
      simp_rw [h0, Nat.cast_zero, zero_mul]
      exact tendsto_const_nhds
  have hRate : Filter.Tendsto (fun n ↦ (strat n).secretRate t) Filter.atTop
      (nhds (posAchievableAASRate p aas t)) := by
    have hupper : Filter.Tendsto
        (fun n ↦ (σ n (aas.auth t) (aas.unauth t) : ℝ) * ε n +
          ((b n : ℝ) * Real.log 2) / (n : ℝ))
        Filter.atTop (nhds (posAchievableAASRate p aas t)) := by
      simpa using hRate_eps.add hbLog_div_diag
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hRate_eps hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkey : (strat n).keyCard t = (M_eps n) ^ (σ n (aas.auth t) (aas.unauth t)) := rfl
      rw [AASStrategy.secretRate_def, hkey, Nat.cast_pow, Real.log_pow]
      have hlog_ge : (n : ℝ) * ε n ≤ Real.log (M_eps n : ℝ) := by
        simpa using Real.log_le_log (Real.exp_pos _) (exp_le_uCardOfExp (x := (n : ℝ) * ε n))
      have hmul : (σ n (aas.auth t) (aas.unauth t) : ℝ) * ((n : ℝ) * ε n) ≤
          (σ n (aas.auth t) (aas.unauth t) : ℝ) * Real.log (M_eps n : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)
      rw [le_div_iff₀ hn_pos]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkey : (strat n).keyCard t = (M_eps n) ^ (σ n (aas.auth t) (aas.unauth t)) := rfl
      rw [AASStrategy.secretRate_def, hkey, Nat.cast_pow, Real.log_pow]
      have hM_pos : (0 : ℝ) < (M_eps n : ℝ) := Nat.cast_pos.mpr (uCardOfExp_pos _)
      have hlog_le : Real.log (M_eps n : ℝ) ≤ Real.log 2 + (n : ℝ) * ε n := by
        calc Real.log (M_eps n : ℝ)
            ≤ Real.log (2 * Real.exp ((n : ℝ) * ε n)) :=
              Real.log_le_log hM_pos (uCardOfExp_le_two_mul_exp
                (mul_nonneg hn_pos.le (heps_pos _).le))
          _ = Real.log 2 + (n : ℝ) * ε n := by
              rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
      have h1 : (σ n (aas.auth t) (aas.unauth t) : ℝ) * Real.log (M_eps n : ℝ) ≤
          (σ n (aas.auth t) (aas.unauth t) : ℝ) * (Real.log 2 + (n : ℝ) * ε n) :=
        mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
      have h2 : (σ n (aas.auth t) (aas.unauth t) : ℝ) * Real.log 2 ≤ (b n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hσ n (aas.auth t) (aas.unauth t)))
          (Real.log_nonneg (by norm_num))
      have hnum : (σ n (aas.auth t) (aas.unauth t) : ℝ) * Real.log (M_eps n : ℝ) ≤
          (n : ℝ) * ((σ n (aas.auth t) (aas.unauth t) : ℝ) * ε n) + (b n : ℝ) * Real.log 2 := by
        linarith
      calc ((σ n (aas.auth t) (aas.unauth t) : ℝ) * Real.log (M_eps n : ℝ)) / (n : ℝ)
          ≤ ((n : ℝ) * ((σ n (aas.auth t) (aas.unauth t) : ℝ) * ε n) +
              (b n : ℝ) * Real.log 2) / (n : ℝ) := div_le_div_of_nonneg_right hnum hn_pos.le
        _ = (σ n (aas.auth t) (aas.unauth t) : ℝ) * ε n + ((b n : ℝ) * Real.log 2) / (n : ℝ) := by
            have := hn_pos.ne'; field_simp
  by_cases hpos_rate : 0 < posAchievableAASRate p aas t
  · have hUt : (aas.unauth t).Nonempty := by
      by_contra hnot
      rw [posAchievableAASRate_eq_zero_of_not_nonempty p aas t hnot] at hpos_rate
      exact lt_irrefl 0 hpos_rate
    have hσ_ev_pos : ∀ᶠ n in Filter.atTop, 0 < σ n (aas.auth t) (aas.unauth t) := by
      have hlim_pos := hRate_eps.eventually (lt_mem_nhds hpos_rate)
      filter_upwards [hlim_pos] with n hn
      by_contra hle
      have h0 : σ n (aas.auth t) (aas.unauth t) = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
      rw [h0, Nat.cast_zero, zero_mul] at hn
      exact lt_irrefl 0 hn
    have hV_le_UB : ∀ U ∈ aas.unauth t, ∀ᶠ n in Filter.atTop,
        jointUniformDist p aas (strat n) t U ≤ UB (mOf n) n := by
      intro U hUt_mem
      filter_upwards [hσ_ev_pos] with n hσn
      rw [jointUniformDist_def, pmfVariationalDist_universalBinningStrategy_eq]
      have hU_act : U ∈ (if 0 < σ n (aas.auth t) (aas.unauth t) then aas.unauth t else ∅) := by
        simp [hσn, hUt_mem]
      have h1 := Finset.single_le_sum (f := fun U' ↦ pmfVariationalDist
          (jointMSU p n U' (binningMsgPrefix (cfg n).1 (hk n (aas.auth t)))
            (binningSecretPrefix (cfg n).2 (hσ n (aas.auth t) (aas.unauth t))))
          ((PMF.uniformFintype
              ((Fin (k n (aas.auth t)) → Fin (M_eps n)) ×
                (Fin (σ n (aas.auth t) (aas.unauth t)) → Fin (M_eps n)))).prod
            ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U'))))
        (fun U' _ ↦ pmfVariationalDist_nonneg _ _) hU_act
      have h2 := Finset.sum_nonneg fun A (_ : A ∈ aas.auth t) ↦
        seqDecodingErrorProb_nonneg p n (ε n) A (binningMsgPrefix (cfg n).1 (hk n (aas.auth t)))
      linarith [h1, h2, hstep_le n]
    have hV_zero {U : Finset L} (hUt_mem : U ∈ aas.unauth t) :
        Filter.Tendsto (fun n ↦ jointUniformDist p aas (strat n) t U) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUB_diag
        (Filter.Eventually.of_forall fun n ↦ by
          rw [jointUniformDist_def]; exact pmfVariationalDist_nonneg _ _)
        (hV_le_UB U hUt_mem)
    have hnV_zero {U : Finset L} (hUt_mem : U ∈ aas.unauth t) :
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * jointUniformDist p aas (strat n) t U)
          Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnUB_diag
        (Filter.Eventually.of_forall fun n ↦
          mul_nonneg (Nat.cast_nonneg n) (by
            rw [jointUniformDist_def]; exact pmfVariationalDist_nonneg _ _)) ?_
      filter_upwards [hV_le_UB U hUt_mem] with n hn
      exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg n)
    have hbLog_bound (n : ℕ) :
        (b n : ℝ) * Real.log 2 ≤ (bSeq 0 : ℝ) * Real.log 2 + (n : ℝ) := by
      rcases le_or_gt (M 0) n with hn | hlt
      · obtain ⟨_, _, hle, _⟩ := hN_spec (mOf n) n ((hM_ge_N (mOf n)).trans (hmOf_spec hn).1)
        have h0 : 0 ≤ (bSeq 0 : ℝ) * Real.log 2 :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
        dsimp only [b]
        linarith
      · have hn : ¬ M 0 ≤ n := not_le.mpr hlt
        have hm0 : mOf n = 0 := by
          dsimp only [mOf]
          have hmem : ∀ m ∈ Finset.range (n + 1), ¬ M m ≤ n := fun m _ hm ↦
            hn (Nat.le_trans (hM_strictMono.monotone (Nat.zero_le m)) hm)
          have hempty : sOf n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ by
            have hm' := (@Finset.mem_filter ℕ (fun m ↦ M m ≤ n) (fun m ↦ Nat.decLe (M m) n)
              (Finset.range (n + 1)) m).mp hm
            exact hmem m hm'.1 hm'.2
          split_ifs with hs
          · exact absurd hs (by rw [hempty]; exact Finset.not_nonempty_empty)
          · rfl
        have hb0 : b n = bSeq 0 := by simp [b, hm0]
        rw [hb0]
        linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlogM_le (n : ℕ) : Real.log (M_eps n : ℝ) ≤ Real.log 2 + (n : ℝ) * ε n := by
      have hM_pos : (0 : ℝ) < (M_eps n : ℝ) := Nat.cast_pos.mpr (uCardOfExp_pos _)
      calc Real.log (M_eps n : ℝ)
          ≤ Real.log (2 * Real.exp ((n : ℝ) * ε n)) :=
            Real.log_le_log hM_pos
              (uCardOfExp_le_two_mul_exp (mul_nonneg (Nat.cast_nonneg n) (heps_pos _).le))
        _ = Real.log 2 + (n : ℝ) * ε n := by
            rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    have hSec : ∀ U ∈ aas.unauth t,
        Filter.Tendsto (fun n ↦ secrecyLeakage p (strat n) aas t U) Filter.atTop (nhds 0) := by
      intro U hUt_mem
      obtain ⟨ω₀, _⟩ := p.support_nonempty
      have hne : Nonempty (∀ l : U, X l.1) := ⟨dmsCoalitionRV U ω₀⟩
      refine tendsto_secrecyLeakage_zero_of_variationalDist p aas strat t U
        (C₀ := 2 * ((bSeq 0 : ℝ) * Real.log 2))
        (C₁ := 2 + (H_max + M_H + 2) + H_max + Real.log (Fintype.card (∀ l : U, X l.1) : ℝ))
        (fun n ↦ ?_) (hV_zero hUt_mem) (hnV_zero hUt_mem)
      have hkey_le : Real.log ((strat n).keyCard t : ℝ) ≤
          (bSeq 0 : ℝ) * Real.log 2 + (n : ℝ) * (1 + H_max) := by
        have hkey : (strat n).keyCard t = (M_eps n) ^ (σ n (aas.auth t) (aas.unauth t)) := rfl
        rw [hkey, Nat.cast_pow, Real.log_pow]
        have h1 : (σ n (aas.auth t) (aas.unauth t) : ℝ) * Real.log (M_eps n : ℝ) ≤
            (σ n (aas.auth t) (aas.unauth t) : ℝ) * (Real.log 2 + (n : ℝ) * ε n) :=
          mul_le_mul_of_nonneg_left (hlogM_le n) (Nat.cast_nonneg _)
        have h2 : (σ n (aas.auth t) (aas.unauth t) : ℝ) * Real.log 2 ≤ (b n : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hσ n (aas.auth t) (aas.unauth t)))
            (Real.log_nonneg (by norm_num))
        have h3 : (σ n (aas.auth t) (aas.unauth t) : ℝ) * ε n ≤ H_max := by
          have hσb : (σ n (aas.auth t) (aas.unauth t) : ℝ) ≤
              (Int.toNat ⌊H_max / ε n⌋ : ℝ) :=
            Nat.cast_le.mpr (uSigmaFn_le_toNat p hMH_nn (heps_pos _) hH_le _ _)
          have htoNat : (Int.toNat ⌊H_max / ε n⌋ : ℝ) ≤ H_max / ε n := by
            have hfl_nn : 0 ≤ ⌊H_max / ε n⌋ :=
              Int.floor_nonneg.mpr (div_nonneg hHmax_nn (heps_pos _).le)
            calc (Int.toNat ⌊H_max / ε n⌋ : ℝ) = (⌊H_max / ε n⌋ : ℝ) := by
                  exact_mod_cast Int.toNat_of_nonneg hfl_nn
              _ ≤ H_max / ε n := Int.floor_le _
          have := mul_le_mul_of_nonneg_right (hσb.trans htoNat) (heps_pos (mOf n)).le
          rwa [div_mul_cancel₀ _ (heps_pos (mOf n)).ne'] at this
        have h4 : (n : ℝ) * ((σ n (aas.auth t) (aas.unauth t) : ℝ) * ε n) ≤ (n : ℝ) * H_max :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
        linarith [hbLog_bound n]
      have hmsg_le : Real.log (∏ i : {i : Fin T // i ≤ t}, ((strat n).msgCard i.1 : ℝ)) ≤
          (bSeq 0 : ℝ) * Real.log 2 + (n : ℝ) * (1 + (H_max + M_H + 2)) := by
        have hprod_eq :
            ∏ i : {i : Fin T // i ≤ t}, ((strat n).msgCard i.1 : ℝ) =
              ((M_eps n : ℝ) ^ (k n (aas.auth t))) := by
          have he := msgHistoryConcatEquiv (fun i ↦ k n (aas.auth i))
            (fun _ _ hst ↦ hk_mono n (aas.auth_strictMono.monotone hst)) (M_eps n) t
          have hcard := Fintype.card_congr he
          simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
            at hcard
          have hcast : (∏ i : {i : Fin T // i ≤ t},
              (M_eps n) ^ (k n (aas.auth i.1) - kPrev (fun i ↦ k n (aas.auth i)) i.1) : ℕ) =
              (M_eps n) ^ (k n (aas.auth t)) := hcard
          have hcastR : ((∏ i : {i : Fin T // i ≤ t},
              (M_eps n) ^ (k n (aas.auth i.1) - kPrev (fun i ↦ k n (aas.auth i)) i.1) : ℕ) : ℝ) =
              (((M_eps n) ^ (k n (aas.auth t)) : ℕ) : ℝ) := congrArg Nat.cast hcast
          simpa [strat, universalBinningStrategy_msgCard] using hcastR
        rw [hprod_eq, Real.log_pow]
        have h1 : (k n (aas.auth t) : ℝ) * Real.log (M_eps n : ℝ) ≤
            (k n (aas.auth t) : ℝ) * (Real.log 2 + (n : ℝ) * ε n) :=
          mul_le_mul_of_nonneg_left (hlogM_le n) (Nat.cast_nonneg _)
        have h2 : (k n (aas.auth t) : ℝ) * Real.log 2 ≤ (b n : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk n (aas.auth t)))
            (Real.log_nonneg (by norm_num))
        have h3 : (k n (aas.auth t) : ℝ) * ε n ≤ H_max + M_H + 2 := by
          have hlt := uKFn_mul_lt p hMH_nn (heps_pos (mOf n)) (aas.auth_nonempty t)
          have hsup : (aas.auth t).sup' (aas.auth_nonempty t) (dmsCondEntropy p) ≤ H_max :=
            Finset.sup'_le (aas.auth_nonempty t) _ fun S _ ↦ hH_le S
          have hε1 : ε n ≤ 1 := by
            dsimp only [ε, epsSeq]
            exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (mOf n)]) (by positivity)
          have hMε : (M_H + 2) * ε n ≤ (M_H + 2) * 1 :=
            mul_le_mul_of_nonneg_left hε1 (by positivity)
          linarith
        have h4 : (n : ℝ) * ((k n (aas.auth t) : ℝ) * ε n) ≤ (n : ℝ) * (H_max + M_H + 2) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
        linarith [hbLog_bound n]
      have hX_pos : (0 : ℝ) < ∏ l : U, (Fintype.card (X l.1) : ℝ) :=
        Finset.prod_pos fun l _ ↦ by
          have hne_l : Nonempty (X l.1) := ⟨ω₀.2 l.1⟩
          exact Nat.cast_pos.mpr Fintype.card_pos
      have hK_ne : ((strat n).keyCard t : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr ((strat n).keyCard_pos t)).ne'
      have hM_ne : (∏ i : {i : Fin T // i ≤ t}, ((strat n).msgCard i.1 : ℝ)) ≠ 0 :=
        (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr ((strat n).msgCard_pos i.1)).ne'
      have hXn_ne : ((∏ l : U, (Fintype.card (X l.1) : ℝ)) ^ n) ≠ 0 := pow_ne_zero n hX_pos.ne'
      simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
        Finset.prod_const, Finset.card_univ, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
      rw [Real.log_mul hK_ne (mul_ne_zero hM_ne hXn_ne),
        Real.log_mul hM_ne hXn_ne, Real.log_pow]
      linarith
    have hUnif : Filter.Tendsto (fun n ↦ uniformityDeficit p (strat n) aas t)
        Filter.atTop (nhds 0) := by
      obtain ⟨U₀, hU₀⟩ := hUt
      refine tendsto_uniformityDeficit_zero_of_variationalDist p aas strat t U₀
        (C₀ := (bSeq 0 : ℝ) * Real.log 2) (C₁ := 1 + H_max)
        (fun n ↦ ?_) (hV_zero hU₀) (hnV_zero hU₀)
      have hkey : (strat n).keyCard t = (M_eps n) ^ (σ n (aas.auth t) (aas.unauth t)) := rfl
      rw [hkey, Nat.cast_pow, Real.log_pow]
      have h1 : (σ n (aas.auth t) (aas.unauth t) : ℝ) * Real.log (M_eps n : ℝ) ≤
          (σ n (aas.auth t) (aas.unauth t) : ℝ) * (Real.log 2 + (n : ℝ) * ε n) :=
        mul_le_mul_of_nonneg_left (hlogM_le n) (Nat.cast_nonneg _)
      have h2 : (σ n (aas.auth t) (aas.unauth t) : ℝ) * Real.log 2 ≤ (b n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hσ n (aas.auth t) (aas.unauth t)))
          (Real.log_nonneg (by norm_num))
      have h3 : (σ n (aas.auth t) (aas.unauth t) : ℝ) * ε n ≤ H_max := by
        have hσb : (σ n (aas.auth t) (aas.unauth t) : ℝ) ≤ (Int.toNat ⌊H_max / ε n⌋ : ℝ) :=
          Nat.cast_le.mpr (uSigmaFn_le_toNat p hMH_nn (heps_pos _) hH_le _ _)
        have htoNat : (Int.toNat ⌊H_max / ε n⌋ : ℝ) ≤ H_max / ε n := by
          have hfl_nn : 0 ≤ ⌊H_max / ε n⌋ :=
            Int.floor_nonneg.mpr (div_nonneg hHmax_nn (heps_pos _).le)
          calc (Int.toNat ⌊H_max / ε n⌋ : ℝ) = (⌊H_max / ε n⌋ : ℝ) := by
                exact_mod_cast Int.toNat_of_nonneg hfl_nn
            _ ≤ H_max / ε n := Int.floor_le _
        have := mul_le_mul_of_nonneg_right (hσb.trans htoNat) (heps_pos (mOf n)).le
        rwa [div_mul_cancel₀ _ (heps_pos (mOf n)).ne'] at this
      have h4 : (n : ℝ) * ((σ n (aas.auth t) (aas.unauth t) : ℝ) * ε n) ≤ (n : ℝ) * H_max :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
      linarith [hbLog_bound n]
    exact ⟨hRate, hErr, hSec, hUnif⟩
  · have hrate0 : posAchievableAASRate p aas t = 0 :=
      le_antisymm (not_lt.mp hpos_rate) (by
        by_cases hUt : (aas.unauth t).Nonempty
        · rw [posAchievableAASRate_eq_max_zero_of_nonempty p aas t hUt]; exact le_max_left _ _
        · rw [posAchievableAASRate_eq_zero_of_not_nonempty p aas t hUt])
    have hσ0 (n : ℕ) : σ n (aas.auth t) (aas.unauth t) = 0 := by
      by_cases hUt : (aas.unauth t).Nonempty
      · rw [posAchievableAASRate_eq_max_zero_of_nonempty p aas t hUt] at hrate0
        have hgap0 : achievableAASRateAt p aas t hUt ≤ 0 := max_eq_left_iff.mp hrate0
        rw [achievableAASRateAt_def, minUnauthCondEntropyAt_def, maxAuthCondEntropy_def] at hgap0
        have hinf_le : (aas.unauth t).inf' hUt (dmsCondEntropy p) ≤
            (aas.auth t).sup' (aas.auth_nonempty t) (dmsCondEntropy p) :=
          sub_nonpos.mp hgap0
        have hk_ge := le_uKFn_mul p M_H (heps_pos (mOf n)) (aas.auth_nonempty t)
        have hx_neg : ((aas.unauth t).inf' hUt (dmsCondEntropy p) -
            (k n (aas.auth t) : ℝ) * ε n - (3 * M_H + 1) * ε n) / ε n < 0 := by
          have hnum : (aas.unauth t).inf' hUt (dmsCondEntropy p) -
              (k n (aas.auth t) : ℝ) * ε n - (3 * M_H + 1) * ε n < 0 := by
            have : 0 < (4 * M_H + 2) * ε n := by
              have := heps_pos (mOf n); positivity
            linarith
          exact div_neg_of_neg_of_pos hnum (heps_pos (mOf n))
        have hσ_eq : σ n (aas.auth t) (aas.unauth t) =
            Int.toNat ⌊((aas.unauth t).inf' hUt (dmsCondEntropy p) -
              (k n (aas.auth t) : ℝ) * ε n - (3 * M_H + 1) * ε n) / ε n⌋ := by
          dsimp only [σ, uSigmaFn]
          split_ifs with h
          · rfl
          · exact absurd ⟨aas.auth_nonempty t, hUt⟩ h
        rw [hσ_eq]
        exact Int.toNat_of_nonpos (Int.floor_lt.mpr (by simpa using hx_neg)).le
      · dsimp only [σ, uSigmaFn]
        split_ifs with h
        · exact absurd h.2 hUt
        · rfl
    have hkey1 (n : ℕ) : (strat n).keyCard t = 1 := by
      have : (strat n).keyCard t = (M_eps n) ^ (σ n (aas.auth t) (aas.unauth t)) := rfl
      rw [this, hσ0 n, pow_zero]
    have hSec : ∀ U ∈ aas.unauth t,
        Filter.Tendsto (fun n ↦ secrecyLeakage p (strat n) aas t U) Filter.atTop (nhds 0) := by
      intro U _
      simp_rw [secrecyLeakage_eq_zero_of_keyCard_eq_one p (strat _) aas t U (hkey1 _)]
      exact tendsto_const_nhds
    have hUnif : Filter.Tendsto (fun n ↦ uniformityDeficit p (strat n) aas t)
        Filter.atTop (nhds 0) := by
      simp_rw [uniformityDeficit_eq_zero_of_keyCard_eq_one p (strat _) aas t (hkey1 _)]
      exact tendsto_const_nhds
    exact ⟨hRate, hErr, hSec, hUnif⟩

/-- **Unconditional achievability of `posAchievableAASRate` via universal quantized random binning**
(Section I line 107, Section III Theorem 1, and Section IV-C–D of Miller–Chou,
arXiv:2601.09640v1). -/
theorem isAchievableAASRateTuple_posAchievableAASRate_universal
    [Finite L] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T) :
    IsAchievableAASRateTuple p aas (posAchievableAASRate p aas) := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, cfg, hcfg⟩ :=
    exists_universal_binningConfig_achievableAASRate (X := X) p T
  rw [isAchievableAASRateTuple_iff]
  exact ⟨_, hcfg aas⟩

/-- **Unconditional achievability of the truncated nonnegative gap via universal quantized random
binning** (Section III Theorem 1 and Section IV of Miller–Chou, arXiv:2601.09640v1). -/
theorem isAchievableAASRateTuple_max_zero_achievableAASRate_universal
    [Finite L] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty) :
    IsAchievableAASRateTuple p aas (fun t ↦ max 0 (achievableAASRate p aas hU t)) := by
  have heq : posAchievableAASRate p aas = fun t ↦ max 0 (achievableAASRate p aas hU t) :=
    funext fun t ↦ posAchievableAASRate_eq_max_zero p aas hU t
  exact heq ▸ isAchievableAASRateTuple_posAchievableAASRate_universal p aas

/-- **Theorem 1 via universal quantized random binning**
of Miller–Chou, arXiv:2601.09640v1: for any discrete memoryless source $p_{Y X_{\mathcal{L}}}$ over
finite participants $\mathcal{L}$ and Additive Access Structure `aas` with nonempty unauthorized
families $\mathbb{U}_t \ne \emptyset$ and nonnegative conditional entropy gap
$R_t = \min_{\mathcal{U} \in \mathbb{U}_t} H(Y \mid X_{\mathcal{U}}) -
\max_{\mathcal{A} \in \mathbb{A}_t} H(Y \mid X_{\mathcal{A}}) \ge 0$,
$(R_t)_{t \in \mathrm{Fin}\,T}$ is achievable via the a priori universal binning
configuration `cfg`. -/
theorem isAchievableAASRateTuple_achievableAASRate_universal
    [Finite L] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (aas : AdditiveAccessStructure L T)
    (hU : ∀ t : Fin T, (aas.unauth t).Nonempty)
    (hgap : ∀ t : Fin T, 0 ≤ achievableAASRate p aas hU t) :
    IsAchievableAASRateTuple p aas (achievableAASRate p aas hU) := by
  have heq : (fun t ↦ max 0 (achievableAASRate p aas hU t)) = achievableAASRate p aas hU :=
    funext fun t ↦ max_eq_right (hgap t)
  exact heq ▸ isAchievableAASRateTuple_max_zero_achievableAASRate_universal p aas hU

end UniversalAchievabilityProof
end Papers.arxiv_2601_09640
end
