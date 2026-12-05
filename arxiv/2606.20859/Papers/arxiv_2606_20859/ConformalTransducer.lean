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
public import TauCeti.Probability.Exchangeability.IID
public import TauCeti.Probability.DeFinetti.Theorem
public import TauCeti.Probability.DeFinetti.Correspondence

import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Nonconformity Measures, Conformal Transducers, and Uniformity under Exchangeability

Formalizes Section 2 (`\label{sec:preliminaries}`, `\label{eq:p-value}`, ALRW2 Theorem 11.1),
Subsection 8.1 (`\label{subsec:retrain-or-not}`, `\label{eq:inductive-p-value}`), and Section 1
de Finetti–Hewitt–Savage equivalence on Borel spaces and finite-horizon exchangeability versus IID
(`main.tex:64`) of Hallberg Szabadváry (`arXiv:2606.20859v2`) under standard Lean axioms.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_20859

/-! ### 1. Nonconformity measures -/

/-- Canonical example space `𝒳 × 𝒴` combining an object space `𝒳` and a label space `𝒴`. -/
abbrev ExampleSpace (𝒳 𝒴 : Type*) := 𝒳 × 𝒴
/-- A nonconformity measure assigns an extended-real score `A B x` to a multiset `B` and example
`x` such that `(z, x) ↦ A (List.ofFn z) x` is jointly measurable for every sample size `n`. -/
@[expose] def IsNonconformityMeasure {α : Type*} [MeasurableSpace α]
    (A : Multiset α → α → EReal) : Prop :=
  ∀ n : ℕ, Measurable (uncurry fun (z : Fin n → α) (x : α) ↦ A (List.ofFn z : Multiset α) x)
/-- Definitional expansion of `IsNonconformityMeasure`. -/
theorem isNonconformityMeasure_def {α : Type*} [MeasurableSpace α] (A : Multiset α → α → EReal) :
    IsNonconformityMeasure A =
      ∀ n : ℕ, Measurable (uncurry fun (z : Fin n → α) (x : α) ↦ A (List.ofFn z : Multiset α) x) :=
  rfl
/-- Characterization of `IsNonconformityMeasure`. -/
@[simp] theorem isNonconformityMeasure_iff {α : Type*} [MeasurableSpace α]
    {A : Multiset α → α → EReal} :
    IsNonconformityMeasure A ↔
      ∀ n : ℕ, Measurable (uncurry fun (z : Fin n → α) (x : α) ↦ A (List.ofFn z : Multiset α) x) :=
  Iff.rfl
/-- Every constant function into `EReal` is a nonconformity measure. -/
theorem isNonconformityMeasure_const {α : Type*} [MeasurableSpace α] (c : EReal) :
    IsNonconformityMeasure (fun (_ : Multiset α) (_ : α) ↦ c) := fun _ ↦ measurable_const
/-- Any fixed measurable scoring function `A₀ : α → EReal` lifts to a nonconformity measure. -/
theorem isNonconformityMeasure_of_measurable {α : Type*} [MeasurableSpace α] {A₀ : α → EReal}
    (hA₀ : Measurable A₀) : IsNonconformityMeasure (fun (_ : Multiset α) (x : α) ↦ A₀ x) :=
  fun _ ↦ hA₀.comp measurable_snd
/-- Absolute residual scoring `A(x, y) = |y - f(x)|` on `ExampleSpace 𝒳 ℝ` is a nonconformity
measure whenever the predictor `f : 𝒳 → ℝ` is measurable. -/
theorem isNonconformityMeasure_absResidual {𝒳 : Type*} [MeasurableSpace 𝒳] {f : 𝒳 → ℝ}
    (hf : Measurable f) :
    IsNonconformityMeasure (fun (_ : Multiset (ExampleSpace 𝒳 ℝ)) (z : ExampleSpace 𝒳 ℝ) ↦
      ((|z.2 - f z.1| : ℝ) : EReal)) :=
  isNonconformityMeasure_of_measurable <| measurable_coe_real_ereal.comp <|
    continuous_abs.measurable.comp (measurable_snd.sub (hf.comp measurable_fst))

/-! ### 2. Smoothed conformal p-values and conformal transducers -/

/-- Smoothed conformal p-value from a nonconformity measure `A`, prefix `z`, and `τ : ℝ`. -/
@[expose] noncomputable def conformalPValue {α : Type*} (A : Multiset α → α → EReal) {n : ℕ}
    (z : Fin (n + 1) → α) (τ : ℝ) : ℝ :=
  let s : Fin (n + 1) → EReal := fun i ↦ A (List.ofFn z : Multiset α) (z i)
  ((Set.ncard {i : Fin (n + 1) | s (Fin.last n) < s i} : ℝ) +
    τ * (Set.ncard {i : Fin (n + 1) | s i = s (Fin.last n)} : ℝ)) / ((n : ℝ) + 1)
/-- Definitional formula for `conformalPValue`. -/
theorem conformalPValue_def {α : Type*} (A : Multiset α → α → EReal) {n : ℕ}
    (z : Fin (n + 1) → α) (τ : ℝ) :
    conformalPValue A z τ =
      let s : Fin (n + 1) → EReal := fun i ↦ A (List.ofFn z : Multiset α) (z i)
      ((Set.ncard {i : Fin (n + 1) | s (Fin.last n) < s i} : ℝ) +
        τ * (Set.ncard {i : Fin (n + 1) | s i = s (Fin.last n)} : ℝ)) / ((n : ℝ) + 1) := rfl
private theorem disjoint_set_lt_eq {n : ℕ} (s : Fin (n + 1) → EReal) (a : EReal) :
    Disjoint {i : Fin (n + 1) | a < s i} {i : Fin (n + 1) | s i = a} := by
  rw [Set.disjoint_left]; intro i (hlt : a < s i) (heq : s i = a); exact lt_irrefl _ (heq ▸ hlt)
private theorem ncard_lt_add_eq_le {n : ℕ} (s : Fin (n + 1) → EReal) (a : EReal) :
    Set.ncard {i : Fin (n + 1) | a < s i} + Set.ncard {i : Fin (n + 1) | s i = a} ≤ n + 1 := by
  rw [← Set.ncard_union_eq (disjoint_set_lt_eq s a)]
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
/-- For `τ ∈ [0, 1]`, the smoothed conformal p-value lies in `[0, 1]`. -/
theorem conformalPValue_mem_Icc {α : Type*} (A : Multiset α → α → EReal) {n : ℕ}
    (z : Fin (n + 1) → α) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    conformalPValue A z τ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [conformalPValue_def]; set s := fun i : Fin (n + 1) ↦ A (List.ofFn z : Multiset α) (z i)
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg hτ.1 (Nat.cast_nonneg _)))
      hden.le, (div_le_one hden).mpr ?_⟩
  have hle : ((Set.ncard {i | s (Fin.last n) < s i} + Set.ncard {i | s i = s (Fin.last n)} : ℕ) :
      ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast ncard_lt_add_eq_le s (s (Fin.last n))
  have hmul : τ * (Set.ncard {i | s i = s (Fin.last n)} : ℝ) ≤
      1 * (Set.ncard {i | s i = s (Fin.last n)} : ℝ) := by gcongr; exact hτ.2
  push_cast at hle; linarith
/-- At sample size `1` (`n = 0`), the smoothed conformal p-value equals the tie-breaker `τ`. -/
@[simp] theorem conformalPValue_zero {α : Type*} (A : Multiset α → α → EReal) (z : Fin 1 → α)
    (τ : ℝ) : conformalPValue A z τ = τ := by
  rw [conformalPValue_def]; dsimp only
  have hgt : {i : Fin 1 | A (List.ofFn z : Multiset α) (z (Fin.last 0)) <
      A (List.ofFn z : Multiset α) (z i)} = ∅ := by ext i; fin_cases i; simp
  have heq : {i : Fin 1 | A (List.ofFn z : Multiset α) (z i) =
      A (List.ofFn z : Multiset α) (z (Fin.last 0))} = Set.univ := by ext i; fin_cases i; simp
  rw [hgt, heq, Set.ncard_empty, Set.ncard_univ]; simp
private theorem measurable_ncard_real {β : Type*} [MeasurableSpace β] {m : ℕ}
    {P : β → Fin m → Prop} (hP : ∀ i, MeasurableSet {b | P b i}) :
    Measurable (fun b ↦ (Set.ncard {i : Fin m | P b i} : ℝ)) := by
  classical
  rw [show (fun b ↦ (Set.ncard {i : Fin m | P b i} : ℝ)) =
      fun b ↦ ∑ i : Fin m, if P b i then (1 : ℝ) else 0 by
    ext b; rw [Set.ncard_eq_toFinset_card']; simp [Finset.sum_boole]]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (hP i) measurable_const measurable_const
/-- Joint measurability of `conformalPValue A` for any nonconformity measure `A`. -/
theorem measurable_conformalPValue {α : Type*} [MeasurableSpace α] {A : Multiset α → α → EReal}
    (hA : IsNonconformityMeasure A) (n : ℕ) :
    Measurable (fun p : (Fin (n + 1) → α) × ℝ ↦ conformalPValue A p.1 p.2) := by
  have hs : ∀ i : Fin (n + 1), Measurable (fun z : Fin (n + 1) → α ↦
      A (List.ofFn z : Multiset α) (z i)) := fun i ↦
    (hA (n + 1)).comp (measurable_id.prodMk (measurable_pi_apply i))
  have hgt : Measurable (fun p : (Fin (n + 1) → α) × ℝ ↦ (Set.ncard {i : Fin (n + 1) |
      A (List.ofFn p.1 : Multiset α) (p.1 (Fin.last n)) < A (List.ofFn p.1 : Multiset α) (p.1 i)} :
      ℝ)) := (measurable_ncard_real fun i ↦ measurableSet_lt (hs (Fin.last n)) (hs i)).comp
    measurable_fst
  have heq : Measurable (fun p : (Fin (n + 1) → α) × ℝ ↦ (Set.ncard {i : Fin (n + 1) |
      A (List.ofFn p.1 : Multiset α) (p.1 i) = A (List.ofFn p.1 : Multiset α) (p.1 (Fin.last n))} :
      ℝ)) := (measurable_ncard_real fun i ↦ measurableSet_eq_fun (hs i) (hs (Fin.last n))).comp
    measurable_fst
  exact (hgt.add (measurable_snd.mul heq)).div_const ((n : ℝ) + 1)
/-- Online conformal transducer mapping a data process `Z` and tie-breakers `τ` to p-values. -/
@[expose] noncomputable def conformalTransducer {Ω α : Type*} (A : Multiset α → α → EReal)
    (Z : ℕ → Ω → α) (τ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  conformalPValue A (fun i : Fin (n + 1) ↦ Z i ω) (τ n ω)
/-- Definitional expansion of `conformalTransducer`. -/
theorem conformalTransducer_def {Ω α : Type*} (A : Multiset α → α → EReal) (Z : ℕ → Ω → α)
    (τ : ℕ → Ω → ℝ) :
    conformalTransducer A Z τ = fun n ω ↦ conformalPValue A (fun i : Fin (n + 1) ↦ Z i ω) (τ n ω) :=
  rfl
/-- Pointwise evaluation of `conformalTransducer`. -/
@[simp] theorem conformalTransducer_apply {Ω α : Type*} (A : Multiset α → α → EReal)
    (Z : ℕ → Ω → α) (τ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    conformalTransducer A Z τ n ω = conformalPValue A (fun i : Fin (n + 1) ↦ Z i ω) (τ n ω) := rfl
/-- Measurability of each round of `conformalTransducer`. -/
theorem measurable_conformalTransducer {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {A : Multiset α → α → EReal} (hA : IsNonconformityMeasure A)
    {Z : ℕ → Ω → α} (hZ : ∀ n, Measurable (Z n)) {τ : ℕ → Ω → ℝ} (hτ : ∀ n, Measurable (τ n))
    (n : ℕ) : Measurable (conformalTransducer A Z τ n) := by
  have hcomp : conformalTransducer A Z τ n = (fun p : (Fin (n + 1) → α) × ℝ ↦
      conformalPValue A p.1 p.2) ∘ fun ω ↦ (fun i : Fin (n + 1) ↦ Z i.1 ω, τ n ω) := rfl
  rw [hcomp]
  exact (measurable_conformalPValue hA n).comp
    ((measurable_pi_iff.mpr fun i : Fin (n + 1) ↦ hZ i.1).prodMk (hτ n))
/-- Natural filtration generated by `p : ℕ → Ω → ℝ`, with level `n` generated by `p k` (`k < n`). -/
@[expose] def pValueFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (p : ℕ → Ω → ℝ)
    (hp : ∀ n, Measurable (p n)) : Filtration ℕ mΩ where
  seq n := ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (p k) inferInstance
  mono' _ _ hmn := iSup₂_mono' fun k hk ↦ ⟨k, lt_of_lt_of_le hk hmn, le_rfl⟩
  le' _ := iSup₂_le fun k _ ↦ measurable_iff_comap_le.mp (hp k)

/-! ### 3. Fundamental Theorem of Conformal Prediction (ALRW2 Theorem 11.1) -/

private noncomputable abbrev unifPi (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ uniformIccMeasure 0 1
private noncomputable def prefixPValues {α : Type*} (A : Multiset α → α → EReal) {N : ℕ}
    (z : Fin N → α) (t : Fin N → ℝ) (k : Fin N) : ℝ :=
  conformalPValue A (fun i : Fin (k.1 + 1) ↦ z ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩) (t k)
private theorem measurable_prefixPValues {α : Type*} [MeasurableSpace α]
    {A : Multiset α → α → EReal} (hA : IsNonconformityMeasure A) {N : ℕ} (k : Fin N) :
    Measurable (fun p : (Fin N → α) × (Fin N → ℝ) ↦ prefixPValues A p.1 p.2 k) := by
  have hcomp : (fun p : (Fin N → α) × (Fin N → ℝ) ↦ prefixPValues A p.1 p.2 k) =
      (fun q : (Fin (k.1 + 1) → α) × ℝ ↦ conformalPValue A q.1 q.2) ∘ fun p ↦
        (fun i : Fin (k.1 + 1) ↦ p.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩, p.2 k) := rfl
  rw [hcomp]
  exact (measurable_conformalPValue hA k.1).comp (((measurable_pi_iff.mpr fun i : Fin (k.1 + 1) ↦
    measurable_pi_apply (⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩ : Fin N)).comp measurable_fst).prodMk
    ((measurable_pi_apply k).comp measurable_snd))
private theorem multiset_ofFn_comp_perm {α : Type*} {n : ℕ} (z : Fin n → α)
    (σ : Equiv.Perm (Fin n)) : (List.ofFn (z ∘ σ) : Multiset α) = (List.ofFn z : Multiset α) := by
  have hof : ∀ f : Fin n → α, (List.ofFn f : Multiset α) = Finset.univ.val.map f := fun f ↦ by
    rw [List.ofFn_eq_map]; rfl
  rw [hof, hof, ← Multiset.map_map,
    show Finset.univ.val.map (σ : Fin n → Fin n) = Finset.univ.val from
      congrArg Finset.val (Finset.map_univ_equiv σ)]

private theorem uniformIccMeasure_affine_preimage {n c k : ℕ} (hk : 0 < k) (B : Set ℝ) :
    ((k : ℝ≥0∞) * uniformIccMeasure 0 1 {u : ℝ | ((c : ℝ) + u * (k : ℝ)) / ((n : ℝ) + 1) ∈ B}) =
    ((n + 1 : ℕ) : ℝ≥0∞) *
      volume (B ∩ Set.Ico ((c : ℝ) / ((n : ℝ) + 1)) (((c + k : ℕ) : ℝ) / ((n : ℝ) + 1))) := by
  set m : ℝ := (n : ℝ) + 1; have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set a : ℝ := (k : ℝ) / m; set b : ℝ := (c : ℝ) / m; have ha : (0 : ℝ) < a := by positivity
  have hset : {u : ℝ | ((c : ℝ) + u * (k : ℝ)) / m ∈ B} ∩ Set.Ico (0 : ℝ) 1 =
      (fun u : ℝ ↦ a * u) ⁻¹' ((fun y : ℝ ↦ y + b) ⁻¹' (B ∩ Set.Ico b (a + b))) := by
    have h1 : ∀ u : ℝ, ((c : ℝ) + u * (k : ℝ)) / m = a * u + b := fun u ↦ by dsimp [a, b]; ring
    ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ico, h1]
    exact ⟨fun ⟨hB, _, _⟩ ↦ ⟨hB, by nlinarith, by nlinarith⟩,
      fun ⟨hB, _, _⟩ ↦ ⟨hB, by nlinarith, by nlinarith⟩⟩
  rw [show ((c + k : ℕ) : ℝ) / m = a + b by dsimp [a, b]; push_cast; ring,
    uniformIccMeasure_unitInterval, Measure.restrict_congr_set Ico_ae_eq_Icc.symm,
    Measure.restrict_apply' measurableSet_Ico, hset, Real.volume_preimage_mul_left ha.ne',
    measure_preimage_add_right volume b,
    show |a⁻¹| = m / (k : ℝ) by rw [abs_of_pos (inv_pos.mpr ha)]; dsimp [a]; rw [inv_div],
    ENNReal.ofReal_div_of_pos hk', ENNReal.ofReal_natCast,
    show ENNReal.ofReal m = ((n + 1 : ℕ) : ℝ≥0∞) by
      dsimp [m]; rw [← Nat.cast_succ, ENNReal.ofReal_natCast],
    ← mul_assoc, ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k)]
private noncomputable def scoreSeg {n : ℕ} (s : Fin (n + 1) → EReal) (a : EReal) : Set ℝ :=
  Set.Ico ((Set.ncard {i : Fin (n + 1) | a < s i} : ℝ) / ((n : ℝ) + 1))
    (((Set.ncard {i : Fin (n + 1) | a < s i} +
      Set.ncard {i : Fin (n + 1) | s i = a} : ℕ) : ℝ) / ((n : ℝ) + 1))
private theorem pairwise_disjoint_scoreSeg {n : ℕ} (s : Fin (n + 1) → EReal) :
    Set.Pairwise (Set.range s) fun a b ↦ Disjoint (scoreSeg s a) (scoreSeg s b) := by
  have haux : ∀ u v : EReal, u < v → Disjoint (scoreSeg s u) (scoreSeg s v) := fun u v huv ↦ by
    have hcard : Set.ncard {i : Fin (n + 1) | v < s i} + Set.ncard {i : Fin (n + 1) | s i = v} ≤
        Set.ncard {i : Fin (n + 1) | u < s i} := by
      rw [← Set.ncard_union_eq (disjoint_set_lt_eq s v)]
      refine Set.ncard_le_ncard fun i hi ↦ ?_
      rcases hi with (h : v < s i) | (h : s i = v)
      · exact lt_trans huv h
      · change u < s i; rw [h]; exact huv
    have hdiv : (((Set.ncard {i | v < s i} + Set.ncard {i | s i = v} : ℕ) : ℝ) / ((n : ℝ) + 1)) ≤
        (Set.ncard {i | u < s i} : ℝ) / ((n : ℝ) + 1) := by gcongr
    rw [Set.disjoint_left]; intro x hxu hxv; linarith [hxu.1, hxv.2]
  intro a _ b _ hab
  rcases lt_or_gt_of_ne hab with h | h <;> [exact haux a b h; exact (haux b a h).symm]
private theorem biUnion_scoreSeg_eq_Ico {n : ℕ} (s : Fin (n + 1) → EReal) :
    (⋃ a ∈ Set.range s, scoreSeg s a) = Set.Ico (0 : ℝ) 1 := by
  classical
  set vals := Finset.univ.image s; set gt := fun a : EReal ↦ Set.ncard {i : Fin (n + 1) | a < s i}
  set eqc := fun a : EReal ↦ Set.ncard {i : Fin (n + 1) | s i = a}
  ext x; simp only [Set.mem_iUnion, scoreSeg]
  refine ⟨fun ⟨a, _, hxlo, hxhi⟩ ↦ ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (by positivity)) hxlo,
    lt_of_lt_of_le hxhi <| (div_le_one (by positivity)).mpr <| by
      exact_mod_cast ncard_lt_add_eq_le s a⟩, fun ⟨hx0, hx1⟩ ↦ ?_⟩
  set m : ℕ := ⌊x * ((n : ℝ) + 1)⌋₊
  have hm_lt : m < n + 1 :=
    (Nat.floor_lt (mul_nonneg hx0 (by positivity))).mpr (by push_cast; nlinarith)
  have hvn : vals.Nonempty := ⟨s 0, Finset.mem_image_of_mem s (Finset.mem_univ 0)⟩
  set Sm := vals.filter fun a ↦ gt a ≤ m
  have hSm : Sm.Nonempty := ⟨vals.max' hvn, Finset.mem_filter.mpr ⟨Finset.max'_mem vals hvn, by
    have h0 : {i : Fin (n + 1) | vals.max' hvn < s i} = ∅ := Set.eq_empty_of_forall_notMem
      fun i hi ↦ not_lt.mpr (Finset.le_max' vals (s i)
        (Finset.mem_image_of_mem s (Finset.mem_univ i))) hi
    rw [show gt (vals.max' hvn) = 0 by dsimp [gt]; rw [h0, Set.ncard_empty]]; exact Nat.zero_le _⟩⟩
  set a := Sm.min' hSm; have ⟨ha_v, ha_le⟩ := Finset.mem_filter.mp (Finset.min'_mem Sm hSm)
  have hm_top : m < gt a + eqc a := by
    by_contra hnot; push Not at hnot
    have hge : Set.ncard {i : Fin (n + 1) | a ≤ s i} = gt a + eqc a := by
      rw [show {i : Fin (n + 1) | a ≤ s i} = {i | a < s i} ∪ {i | s i = a} by
        ext i; simp [le_iff_lt_or_eq, eq_comm], Set.ncard_union_eq (disjoint_set_lt_eq s a)]
    have hex : ∃ i : Fin (n + 1), s i < a := by
      by_contra hall; push Not at hall
      rw [show {i : Fin (n + 1) | a ≤ s i} = Set.univ from Set.eq_univ_of_forall hall,
        Set.ncard_univ] at hge; simp at hge; omega
    set T := vals.filter fun b ↦ b < a
    have hT : T.Nonempty := let ⟨i, hi⟩ := hex;
      ⟨s i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem s (Finset.mem_univ i), hi⟩⟩
    set b := T.max' hT; have ⟨hb_v, hb_lt⟩ := Finset.mem_filter.mp (Finset.max'_mem T hT)
    have hgt_b : gt b = gt a + eqc a := by
      rw [← hge]; dsimp [gt]; congr 1; ext i
      refine ⟨fun (hbi : b < s i) ↦ ?_, fun (hai : a ≤ s i) ↦ lt_of_lt_of_le hb_lt hai⟩
      by_contra hn; exact not_lt.mpr (Finset.le_max' T (s i) (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem s (Finset.mem_univ i), lt_of_not_ge hn⟩)) hbi
    exact not_lt.mpr (Finset.min'_le Sm b (Finset.mem_filter.mpr ⟨hb_v, hgt_b ▸ hnot⟩)) hb_lt
  rcases Finset.mem_image.mp ha_v with ⟨j₀, _, hj₀⟩
  refine ⟨a, ⟨j₀, hj₀⟩, (div_le_iff₀ (by positivity)).mpr <|
    le_trans (show (gt a : ℝ) ≤ (m : ℝ) by exact_mod_cast ha_le)
      (Nat.floor_le (mul_nonneg hx0 (by positivity))),
    (lt_div_iff₀ (by positivity)).mpr <| lt_of_lt_of_le (show x * ((n : ℝ) + 1) < (m + 1 : ℕ) by
      push_cast; exact Nat.lt_floor_add_one _) (by exact_mod_cast hm_top)⟩
private theorem sum_uniformIccMeasure_conformalPValue {n : ℕ} (s : Fin (n + 1) → EReal)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∑ j : Fin (n + 1), uniformIccMeasure 0 1
      {u : ℝ | ((Set.ncard {i : Fin (n + 1) | s j < s i} : ℝ) +
        u * (Set.ncard {i : Fin (n + 1) | s i = s j} : ℝ)) / ((n : ℝ) + 1) ∈ B} =
    ((n + 1 : ℕ) : ℝ≥0∞) * uniformIccMeasure 0 1 B := by
  classical
  set vals := Finset.univ.image s
  let F : EReal → ℝ≥0∞ := fun a ↦ uniformIccMeasure 0 1 {u : ℝ |
    ((Set.ncard {i : Fin (n + 1) | a < s i} : ℝ) +
      u * (Set.ncard {i : Fin (n + 1) | s i = a} : ℝ)) / ((n : ℝ) + 1) ∈ B}
  change (∑ j : Fin (n + 1), F (s j)) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := vals)
    (fun j _ ↦ Finset.mem_image_of_mem s (Finset.mem_univ j))]
  have hterm : ∀ a ∈ vals, (∑ j ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ s j = a, F (s j)) =
      ((n + 1 : ℕ) : ℝ≥0∞) * volume (B ∩ scoreSeg s a) := fun a ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨j₀, _, rfl⟩
    rw [Finset.sum_congr rfl fun j hj ↦ congrArg F (Finset.mem_filter.mp hj).2, Finset.sum_const,
      show (Finset.univ.filter fun j : Fin (n + 1) ↦ s j = s j₀).card =
        Set.ncard {i : Fin (n + 1) | s i = s j₀} by
        rw [Set.ncard_eq_toFinset_card']; congr 1; ext i; simp, nsmul_eq_mul]
    exact uniformIccMeasure_affine_preimage ((Set.ncard_pos).mpr ⟨j₀, rfl⟩) B
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
  have hvc : (vals : Set EReal) = Set.range s := by ext a; simp [vals]
  have hpw : Set.Pairwise (vals : Set EReal) fun a b ↦ Disjoint (B ∩ scoreSeg s a)
      (B ∩ scoreSeg s b) := by
    rw [hvc]; exact (pairwise_disjoint_scoreSeg s).mono' fun _ _ h ↦
      h.mono Set.inter_subset_right Set.inter_subset_right
  rw [← measure_biUnion_finset hpw (fun _ _ ↦ hB.inter measurableSet_Ico), ← Set.inter_iUnion₂,
    show (⋃ a ∈ vals, scoreSeg s a) = Set.Ico (0 : ℝ) 1 by
      simpa only [← Finset.mem_coe, hvc] using biUnion_scoreSeg_eq_Ico s,
    uniformIccMeasure_unitInterval, Measure.restrict_congr_set Ico_ae_eq_Icc.symm,
    Measure.restrict_apply' measurableSet_Ico]
private def liftPermLast {N : ℕ} (σ' : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) where
  toFun := Fin.lastCases (Fin.last N) (fun k ↦ Fin.castSucc (σ' k))
  invFun := Fin.lastCases (Fin.last N) (fun k ↦ Fin.castSucc (σ'.symm k))
  left_inv i := by refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv i := by refine Fin.lastCases ?_ ?_ i <;> simp
private def permLastSymm {N : ℕ} (p : Fin (N + 1) × Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin (N + 1)) := Equiv.swap p.1 (Fin.last N) * liftPermLast p.2
private noncomputable def permLastEquiv (N : ℕ) :
    (Fin (N + 1) × Equiv.Perm (Fin N)) ≃ Equiv.Perm (Fin (N + 1)) :=
  Equiv.ofBijective permLastSymm <| (Fintype.bijective_iff_injective_and_card permLastSymm).mpr ⟨by
    rintro ⟨j₁, σ₁⟩ ⟨j₂, σ₂⟩ h
    have hj : j₁ = j₂ := by
      simpa [permLastSymm, liftPermLast] using
        congrArg (fun e : Equiv.Perm (Fin (N + 1)) ↦ e (Fin.last N)) h
    subst hj; congr 1; ext k
    have hk := congrArg (fun e : Equiv.Perm (Fin (N + 1)) ↦ e (Fin.castSucc k)) (mul_left_cancel h)
    simp only [liftPermLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc] at hk
    exact congrArg Fin.val (Fin.castSucc_injective N hk),
    by simp [Fintype.card_perm, Nat.factorial_succ]⟩
private theorem ncard_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (P : Fin N → Prop) :
    Set.ncard {i : Fin N | P (σ i)} = Set.ncard {i : Fin N | P i} :=
  Set.ncard_congr (fun i _ ↦ σ i) (fun _ h ↦ h) (fun _ _ _ _ h ↦ σ.injective h)
    (fun i hi ↦ ⟨σ.symm i, by simpa using hi, by simp⟩)

private theorem sum_perm_unifPi_prefixPValues {α : Type*} (A : Multiset α → α → EReal) :
    ∀ (N : ℕ) (z : Fin N → α) (B : Fin N → Set ℝ), (∀ k, MeasurableSet (B k)) →
      ∑ σ : Equiv.Perm (Fin N),
        unifPi N {t : Fin N → ℝ | ∀ k : Fin N, prefixPValues A (z ∘ σ) t k ∈ B k} =
      (Nat.factorial N : ℝ≥0∞) * ∏ k : Fin N, uniformIccMeasure 0 1 (B k)
  | 0, _, _, _ => by simp [unifPi]
  | N + 1, z, B, hB => by
    let s : Fin (N + 1) → EReal := fun i ↦ A (List.ofFn z : Multiset α) (z i)
    let Slast : Fin (N + 1) → Set ℝ := fun j ↦ {u : ℝ |
      ((Set.ncard {i | s j < s i} : ℝ) + u * (Set.ncard {i | s i = s j} : ℝ)) / ((N : ℝ) + 1) ∈
        B (Fin.last N)}
    let z' : Fin (N + 1) → Fin N → α := fun j k ↦ z (Equiv.swap j (Fin.last N) (Fin.castSucc k))
    let Sinit : Fin (N + 1) → Equiv.Perm (Fin N) → Set (Fin N → ℝ) := fun j σ' ↦
      {t' : Fin N → ℝ | ∀ k : Fin N, prefixPValues A (z' j ∘ σ') t' k ∈ B (Fin.castSucc k)}
    have hfactor : ∀ (j : Fin (N + 1)) (σ' : Equiv.Perm (Fin N)),
        unifPi (N + 1) {t | ∀ k, prefixPValues A (z ∘ permLastSymm (j, σ')) t k ∈ B k} =
        uniformIccMeasure 0 1 (Slast j) * unifPi N (Sinit j σ') := fun j σ' ↦ by
      set σ := permLastSymm (j, σ')
      have hlast : ∀ t : Fin (N + 1) → ℝ, prefixPValues A (z ∘ σ) t (Fin.last N) =
          ((Set.ncard {i | s j < s i} : ℝ) + t (Fin.last N) * (Set.ncard {i | s i = s j} : ℝ)) /
            ((N : ℝ) + 1) := fun t ↦ by
        rw [show prefixPValues A (z ∘ σ) t (Fin.last N) =
            conformalPValue A (z ∘ σ) (t (Fin.last N)) from rfl,
          conformalPValue_def, multiset_ofFn_comp_perm z σ]; dsimp only []
        simp only [comp_apply, show σ (Fin.last N) = j by simp [σ, permLastSymm, liftPermLast]]
        rw [ncard_comp_perm σ (fun i ↦ s j < s i), ncard_comp_perm σ (fun i ↦ s i = s j)]
      have hcast : ∀ (t : Fin (N + 1) → ℝ) (k : Fin N), prefixPValues A (z ∘ σ) t (Fin.castSucc k) =
          prefixPValues A (z' j ∘ σ') (fun m : Fin N ↦ t (Fin.castSucc m)) k := fun t k ↦ by
        dsimp only [prefixPValues]; congr 1; ext i
        have hσc : ∀ m : Fin N, σ (Fin.castSucc m) =
            Equiv.swap j (Fin.last N) (Fin.castSucc (σ' m)) :=
          fun m ↦ by simp [σ, permLastSymm, liftPermLast]
        exact congrArg z (hσc ⟨i.1, Nat.lt_of_lt_of_le i.2 k.2⟩)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) (Fin.last N)
      have he : ∀ t : Fin (N + 1) → ℝ, e t = (t (Fin.last N), fun m : Fin N ↦ t (Fin.castSucc m)) :=
        fun t ↦ by ext <;> [rfl; simp [e, Fin.init]]
      have hpre : {t : Fin (N + 1) → ℝ | ∀ k, prefixPValues A (z ∘ σ) t k ∈ B k} =
          e ⁻¹' (Slast j ×ˢ Sinit j σ') := by
        ext t; simp only [mem_ofPred_eq, mem_preimage, he t, mem_prod]
        refine ⟨fun ht ↦ ⟨by simpa [Slast, ← hlast t] using ht (Fin.last N),
          fun k ↦ by simpa [← hcast t k] using ht (Fin.castSucc k)⟩, fun ⟨hl, hi⟩ k ↦ ?_⟩
        exact Fin.lastCases (by simpa [Slast, hlast t] using hl)
          (fun m ↦ by simpa [hcast t m] using hi m) k
      have hmp : MeasurePreserving e (unifPi (N + 1)) ((uniformIccMeasure 0 1).prod (unifPi N)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ uniformIccMeasure 0 1) (Fin.last N)
      rw [hpre, hmp.measure_preimage_equiv, Measure.prod_prod]
    rw [← Equiv.sum_comp (permLastEquiv N), Fintype.sum_prod_type]
    have hrew : ∀ j : Fin (N + 1),
        ∑ σ' : Equiv.Perm (Fin N), unifPi (N + 1) {t |
            ∀ k, prefixPValues A (z ∘ permLastEquiv N (j, σ')) t k ∈ B k} =
        uniformIccMeasure 0 1 (Slast j) * ((Nat.factorial N : ℝ≥0∞) *
          ∏ k : Fin N, uniformIccMeasure 0 1 (B (Fin.castSucc k))) := fun j ↦ by
      simp_rw [show ∀ σ', permLastEquiv N (j, σ') = permLastSymm (j, σ') from fun _ ↦ rfl,
        hfactor j, ← Finset.mul_sum]
      congr 1; exact sum_perm_unifPi_prefixPValues A N (z' j) _ fun k ↦ hB (Fin.castSucc k)
    simp_rw [hrew, ← Finset.sum_mul]
    rw [sum_uniformIccMeasure_conformalPValue s (hB (Fin.last N)), Fin.prod_univ_castSucc,
      Nat.factorial_succ, Nat.cast_mul]; ring
private theorem lintegral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
section ConformalUniformity
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P] {A : Multiset α → α → EReal} {Z : ℕ → Ω → α} {τ : ℕ → Ω → ℝ}
private theorem measure_conformalTransducer_rect (hA : IsNonconformityMeasure A)
    (hZ_meas : ∀ n, Measurable (Z n)) (hZ_exch : TauCeti.Probability.Exchangeable P Z)
    (hτ_meas : ∀ n, Measurable (τ n)) (hτ_indep : iIndepFun τ P)
    (hτ_unif : ∀ n, P.map (τ n) = uniformIccMeasure 0 1)
    (hZτ_indep : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ τ i ω) P)
    (N : ℕ) (B : Fin N → Set ℝ) (hB : ∀ k, MeasurableSet (B k)) :
    P {ω | ∀ k : Fin N, conformalTransducer A Z τ k ω ∈ B k} =
      ∏ k : Fin N, uniformIccMeasure 0 1 (B k) := by
  let ZN : Ω → Fin N → α := fun ω i ↦ Z i ω; let τN : Ω → Fin N → ℝ := fun ω i ↦ τ i ω
  have hZN : Measurable ZN := measurable_pi_iff.mpr fun i ↦ hZ_meas i
  have hτN : Measurable τN := measurable_pi_iff.mpr fun i ↦ hτ_meas i
  have hmap_prod : P.map (fun ω ↦ (ZN ω, τN ω)) = (P.map ZN).prod (unifPi N) := by
    have hτ_pi : P.map τN = unifPi N := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin N ↦ (hτ_meas i.1).aemeasurable)).mp
        (hτ_indep.precomp Fin.val_injective)]; simp only [unifPi, hτ_unif]
    rw [← hτ_pi]
    exact (indepFun_iff_map_prod_eq_prod_map_map hZN.aemeasurable hτN.aemeasurable).mp <|
      hZτ_indep.comp (measurable_pi_iff.mpr fun i : Fin N ↦ measurable_pi_apply i.1)
        (measurable_pi_iff.mpr fun i : Fin N ↦ measurable_pi_apply i.1)
  let E : Set ((Fin N → α) × (Fin N → ℝ)) := {p | ∀ k : Fin N, prefixPValues A p.1 p.2 k ∈ B k}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ k : Fin N, (fun p : (Fin N → α) × (Fin N → ℝ) ↦ prefixPValues A p.1 p.2 k) ⁻¹'
        B k by ext p; simp [E]]
    exact MeasurableSet.iInter fun k ↦ (measurable_prefixPValues hA k) (hB k)
  have hP_eq : P {ω | ∀ k : Fin N, conformalTransducer A Z τ k ω ∈ B k} =
      ∫⁻ z, unifPi N {t | ∀ k : Fin N, prefixPValues A z t k ∈ B k} ∂(P.map ZN) := by
    rw [show {ω | ∀ k : Fin N, conformalTransducer A Z τ k ω ∈ B k} =
        (fun ω ↦ (ZN ω, τN ω)) ⁻¹' E from rfl,
      ← Measure.map_apply (hZN.prodMk hτN) hE, hmap_prod, Measure.prod_apply hE]; rfl
  have hslice : Measurable (fun z : Fin N → α ↦
      unifPi N {t | ∀ k : Fin N, prefixPValues A z t k ∈ B k}) :=
    _root_.measurable_measure_prodMk_left hE
  have hperm_eq : ∀ σ : Equiv.Perm (Fin N),
      P {ω | ∀ k : Fin N, conformalTransducer A Z τ k ω ∈ B k} =
        ∫⁻ z, unifPi N {t | ∀ k : Fin N, prefixPValues A (z ∘ σ) t k ∈ B k} ∂(P.map ZN) :=
    fun σ ↦ by
      have hσ : Measurable (fun z : Fin N → α ↦ z ∘ σ) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
      have hmap_σ : (P.map ZN).map (fun z : Fin N → α ↦ z ∘ σ) = P.map ZN := by
        rw [Measure.map_map hσ hZN]
        have h := (hZ_exch.exchangeableAt N).permute σ
        rwa [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
          TauCeti.Probability.blockLaw_def] at h
      rw [hP_eq]; conv_lhs => rw [← hmap_σ]
      rw [lintegral_map hslice hσ]
  have hsum : (Nat.factorial N : ℝ≥0∞) * P {ω | ∀ k : Fin N, conformalTransducer A Z τ k ω ∈ B k} =
      (Nat.factorial N : ℝ≥0∞) * ∏ k : Fin N, uniformIccMeasure 0 1 (B k) := by
    calc (Nat.factorial N : ℝ≥0∞) * P {ω | ∀ k : Fin N, conformalTransducer A Z τ k ω ∈ B k}
        = ∑ _σ : Equiv.Perm (Fin N), P {ω | ∀ k : Fin N, conformalTransducer A Z τ k ω ∈ B k} := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin N), ∫⁻ z, unifPi N
            {t | ∀ k : Fin N, prefixPValues A (z ∘ σ) t k ∈ B k} ∂(P.map ZN) :=
          Finset.sum_congr rfl fun σ _ ↦ hperm_eq σ
      _ = ∫⁻ z, ∑ σ : Equiv.Perm (Fin N), unifPi N
            {t | ∀ k : Fin N, prefixPValues A (z ∘ σ) t k ∈ B k} ∂(P.map ZN) :=
          (lintegral_finset_sum_aux Finset.univ fun σ _ ↦
            hslice.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))).symm
      _ = ∫⁻ _z, (Nat.factorial N : ℝ≥0∞) * ∏ k : Fin N, uniformIccMeasure 0 1 (B k) ∂(P.map ZN) :=
          lintegral_congr fun z ↦ sum_perm_unifPi_prefixPValues A N z B hB
      _ = (Nat.factorial N : ℝ≥0∞) * ∏ k : Fin N, uniformIccMeasure 0 1 (B k) := by
          rw [lintegral_const, Measure.map_apply hZN MeasurableSet.univ,
            preimage_univ, measure_univ, mul_one]
  exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
    (ENNReal.natCast_ne_top _)).mp hsum

/-- Marginal uniformity of conformal p-values under exchangeability of `Z` and independent
`Uniform([0, 1])` tie-breakers `τ`. -/
theorem map_conformalTransducer_eq_uniform (hA : IsNonconformityMeasure A)
    (hZ_meas : ∀ n, Measurable (Z n)) (hZ_exch : TauCeti.Probability.Exchangeable P Z)
    (hτ_meas : ∀ n, Measurable (τ n)) (hτ_indep : iIndepFun τ P)
    (hτ_unif : ∀ n, P.map (τ n) = uniformIccMeasure 0 1)
    (hZτ_indep : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ τ i ω) P) (n : ℕ) :
    P.map (conformalTransducer A Z τ n) = uniformIccMeasure 0 1 := by
  ext S hS; rw [Measure.map_apply (measurable_conformalTransducer hA hZ_meas hτ_meas n) hS]
  let B : Fin (n + 1) → Set ℝ := fun k ↦ if k = Fin.last n then S else Set.univ
  have hB : ∀ k, MeasurableSet (B k) := fun k ↦ by by_cases hk : k = Fin.last n <;> simp [B, hk, hS]
  have hset : conformalTransducer A Z τ n ⁻¹' S =
      {ω | ∀ k : Fin (n + 1), conformalTransducer A Z τ k ω ∈ B k} := by
    ext ω; refine ⟨fun hω k ↦ ?_, fun hω ↦ by simpa [B] using hω (Fin.last n)⟩
    by_cases hk : k = Fin.last n
    · subst hk; simpa [B] using hω
    · simp [B, hk]
  rw [hset, measure_conformalTransducer_rect hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif
    hZτ_indep (n + 1) B hB, Fin.prod_univ_castSucc,
    Finset.prod_eq_one fun k _ ↦ by simp [B, Fin.castSucc_ne_last k], one_mul]; simp [B]
/-- Mutual independence of conformal p-values under exchangeability of `Z` and independent
`Uniform([0, 1])` tie-breakers `τ` (ALRW2 Theorem 11.1). -/
theorem iIndepFun_conformalTransducer (hA : IsNonconformityMeasure A)
    (hZ_meas : ∀ n, Measurable (Z n)) (hZ_exch : TauCeti.Probability.Exchangeable P Z)
    (hτ_meas : ∀ n, Measurable (τ n)) (hτ_indep : iIndepFun τ P)
    (hτ_unif : ∀ n, P.map (τ n) = uniformIccMeasure 0 1)
    (hZτ_indep : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ τ i ω) P) :
    iIndepFun (conformalTransducer A Z τ) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  set N := S.sup id + 1
  have hlt : ∀ i ∈ S, i < N := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let B : Fin N → Set ℝ := fun k ↦ if k.1 ∈ S then sets k.1 else Set.univ
  have hB : ∀ k, MeasurableSet (B k) := fun k ↦ by by_cases hk : k.1 ∈ S <;> simp [B, hk, hsets]
  have hset : (⋂ i ∈ S, conformalTransducer A Z τ i ⁻¹' sets i) =
      {ω | ∀ k : Fin N, conformalTransducer A Z τ k ω ∈ B k} := by
    ext ω; simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
    refine ⟨fun hω k ↦ ?_, fun hω i hi ↦ by simpa [B, hi] using hω ⟨i, hlt i hi⟩⟩
    by_cases hk : k.1 ∈ S
    · simpa [B, hk] using hω k.1 hk
    · simp [B, hk]
  have hrest : ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 ∉ S),
      uniformIccMeasure 0 1 (B k) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by simp [B, (Finset.mem_filter.mp hk).2]
  rw [hset, measure_conformalTransducer_rect hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif
    hZτ_indep N B hB,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin N ↦ k.1 ∈ S), hrest, mul_one]
  trans ∏ i ∈ S, uniformIccMeasure 0 1 (sets i)
  · exact Finset.prod_bij (fun k _ ↦ k.1) (fun _ hk ↦ (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, hlt i hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
      (fun k hk ↦ by simp [B, (Finset.mem_filter.mp hk).2])
  · exact Finset.prod_congr rfl fun i hi ↦ by
      rw [← map_conformalTransducer_eq_uniform hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif
        hZτ_indep i,
        Measure.map_apply (measurable_conformalTransducer hA hZ_meas hτ_meas i) (hsets i hi)]
/-- Fundamental Theorem of Conformal Prediction (ALRW2 Theorem 11.1): under exchangeability of `Z`
and independent `Uniform([0, 1])` tie-breakers `τ`, the conformal transducer produces an adapted
IID `Uniform([0, 1])` sequence with respect to `pValueFiltration`. -/
theorem isIIDUniformUnit_conformalTransducer (hA : IsNonconformityMeasure A)
    (hZ_meas : ∀ n, Measurable (Z n)) (hZ_exch : TauCeti.Probability.Exchangeable P Z)
    (hτ_meas : ∀ n, Measurable (τ n)) (hτ_indep : iIndepFun τ P)
    (hτ_unif : ∀ n, P.map (τ n) = uniformIccMeasure 0 1)
    (hZτ_indep : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ τ i ω) P) :
    IsIIDUniformUnit (conformalTransducer A Z τ)
      (pValueFiltration (conformalTransducer A Z τ)
        (measurable_conformalTransducer hA hZ_meas hτ_meas)) P where
  isProbabilityMeasure := ‹IsProbabilityMeasure P›
  measurable_succ n := measurable_iff_comap_le.mpr (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl)
  indep_step n := by
    have h := indep_iSup_of_disjoint
      (fun k ↦ measurable_iff_comap_le.mp (measurable_conformalTransducer hA hZ_meas hτ_meas k))
      (iIndepFun_conformalTransducer hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep).iIndep
      (show Disjoint ({n} : Set ℕ) {k : ℕ | k < n} from
        disjoint_singleton_left.mpr (Nat.lt_irrefl n))
    rw [iSup_singleton] at h; exact h
  map_eq_uniform :=
    map_conformalTransducer_eq_uniform hA hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep
end ConformalUniformity

/-! ### 4. Inductive conformal p-values -/

/-- Inductive conformal p-value using a fixed scoring function `A₀ : α → EReal`. -/
@[expose] noncomputable def inductiveConformalPValue {α : Type*} (A₀ : α → EReal) {n : ℕ}
    (z : Fin (n + 1) → α) (τ : ℝ) : ℝ := conformalPValue (fun _ x ↦ A₀ x) z τ
/-- Definitional expansion of `inductiveConformalPValue`. -/
theorem inductiveConformalPValue_def {α : Type*} (A₀ : α → EReal) {n : ℕ} (z : Fin (n + 1) → α)
    (τ : ℝ) : inductiveConformalPValue A₀ z τ = conformalPValue (fun _ x ↦ A₀ x) z τ := rfl
/-- Online inductive conformal transducer generated by a fixed scoring function `A₀ : α → EReal`. -/
@[expose] noncomputable def inductiveConformalTransducer {Ω α : Type*} (A₀ : α → EReal)
    (Z : ℕ → Ω → α) (τ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  conformalTransducer (fun _ x ↦ A₀ x) Z τ n ω
/-- Pointwise evaluation of `inductiveConformalTransducer`. -/
@[simp] theorem inductiveConformalTransducer_apply {Ω α : Type*} (A₀ : α → EReal) (Z : ℕ → Ω → α)
    (τ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    inductiveConformalTransducer A₀ Z τ n ω =
      inductiveConformalPValue A₀ (fun i : Fin (n + 1) ↦ Z i ω) (τ n ω) := rfl
/-- Inductive conformal p-values lie in `[0, 1]` whenever `τ ∈ [0, 1]`. -/
theorem inductiveConformalPValue_mem_Icc {α : Type*} (A₀ : α → EReal) {n : ℕ} (z : Fin (n + 1) → α)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : inductiveConformalPValue A₀ z τ ∈ Set.Icc (0 : ℝ) 1 :=
  conformalPValue_mem_Icc (fun _ x ↦ A₀ x) z hτ
/-- Joint measurability of `inductiveConformalPValue A₀` for a measurable scoring function `A₀`. -/
theorem measurable_inductiveConformalPValue {α : Type*} [MeasurableSpace α] {A₀ : α → EReal}
    (hA₀ : Measurable A₀) (n : ℕ) :
    Measurable (fun p : (Fin (n + 1) → α) × ℝ ↦ inductiveConformalPValue A₀ p.1 p.2) :=
  measurable_conformalPValue (isNonconformityMeasure_of_measurable hA₀) n
/-- Under exchangeability of `Z` and independent `Uniform([0, 1])` tie-breakers `τ`, an inductive
conformal transducer produces an adapted IID `Uniform([0, 1])` p-value sequence. -/
theorem isIIDUniformUnit_inductiveConformalTransducer {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {A₀ : α → EReal}
    (hA₀ : Measurable A₀) {Z : ℕ → Ω → α} (hZ_meas : ∀ n, Measurable (Z n))
    (hZ_exch : TauCeti.Probability.Exchangeable P Z) {τ : ℕ → Ω → ℝ}
    (hτ_meas : ∀ n, Measurable (τ n)) (hτ_indep : iIndepFun τ P)
    (hτ_unif : ∀ n, P.map (τ n) = uniformIccMeasure 0 1)
    (hZτ_indep : IndepFun (fun ω i ↦ Z i ω) (fun ω i ↦ τ i ω) P) :
    IsIIDUniformUnit (inductiveConformalTransducer A₀ Z τ)
      (pValueFiltration (inductiveConformalTransducer A₀ Z τ)
        (measurable_conformalTransducer (isNonconformityMeasure_of_measurable hA₀) hZ_meas hτ_meas))
      P :=
  isIIDUniformUnit_conformalTransducer (isNonconformityMeasure_of_measurable hA₀)
    hZ_meas hZ_exch hτ_meas hτ_indep hτ_unif hZτ_indep

/-! ### 5. Infinite-horizon de Finetti–Hewitt–Savage equivalence and finite-horizon separation -/

/-- Every IID sequence is exchangeable. -/
theorem exchangeable_of_iIndepFun_identDistrib {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {X : ℕ → Ω → α}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TauCeti.Probability.Exchangeable P X :=
  TauCeti.Probability.Exchangeable.of_iIndepFun_identDistrib hindep hident
/-- Contrapositive for finite-horizon testing: violating exchangeability implies violating IID. -/
theorem not_iIndepFun_identDistrib_of_not_exchangeable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {X : ℕ → Ω → α}
    (hnot : ¬ TauCeti.Probability.Exchangeable P X) :
    ¬ (iIndepFun X P ∧ ∀ i, IdentDistrib (X i) (X 0) P P) :=
  fun ⟨hind, hident⟩ ↦ hnot (exchangeable_of_iIndepFun_identDistrib hind hident)
/-- In a finite horizon (`N = 2`), randomly permuting `![true, false]` yields a finite-horizon
exchangeable probability distribution on `Fin 2 → Bool` whose coordinates are not independent. -/
theorem exists_finite_perm_exchangeable_not_iIndep :
    ∃ (μ : Measure (Fin 2 → Bool)), IsProbabilityMeasure μ ∧
      (∀ σ : Equiv.Perm (Fin 2), μ.map (fun x i ↦ x (σ i)) = μ) ∧
      ¬ IndepFun (fun x : Fin 2 → Bool ↦ x 0) (fun x : Fin 2 → Bool ↦ x 1) μ := by
  let x₀ : Fin 2 → Bool := ![true, false]; let x₁ : Fin 2 → Bool := ![false, true]
  let μ : Measure (Fin 2 → Bool) := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac x₀ + Measure.dirac x₁)
  refine ⟨μ, ⟨by
    simp only [μ, smul_apply, smul_eq_mul, add_apply, measure_univ]; rw [← two_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩, ?_, ?_⟩
  · intro σ
    have hm : Measurable (fun x : Fin 2 → Bool ↦ fun i : Fin 2 ↦ x (σ i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
    ext s hs; rw [Measure.map_apply hm hs]
    simp only [μ, smul_apply, smul_eq_mul, add_apply, Measure.dirac_apply' _ (hm hs),
      Measure.dirac_apply' _ hs]; congr 1
    rcases (by decide : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1) σ with rfl | rfl
    · rfl
    · change s.indicator 1 (fun i ↦ x₀ (Equiv.swap 0 1 i)) +
          s.indicator 1 (fun i ↦ x₁ (Equiv.swap 0 1 i)) = _
      rw [show (fun i : Fin 2 ↦ x₀ (Equiv.swap (0 : Fin 2) 1 i)) = x₁ by
        ext i; fin_cases i <;> decide, show (fun i : Fin 2 ↦ x₁ (Equiv.swap (0 : Fin 2) 1 i)) =
          x₀ by ext i; fin_cases i <;> decide, add_comm]
  · intro hind
    have hmul := hind.measure_inter_preimage_eq_mul (s := {true}) (t := {true})
      (measurableSet_singleton true) (measurableSet_singleton true)
    have hs0 : MeasurableSet ((fun x : Fin 2 → Bool ↦ x 0) ⁻¹' {true}) :=
      measurable_pi_apply 0 (measurableSet_singleton true)
    have hs1 : MeasurableSet ((fun x : Fin 2 → Bool ↦ x 1) ⁻¹' {true}) :=
      measurable_pi_apply 1 (measurableSet_singleton true)
    simp only [μ, smul_apply, smul_eq_mul, add_apply, Measure.dirac_apply' _ (hs0.inter hs1),
      Measure.dirac_apply' _ hs0, Measure.dirac_apply' _ hs1, indicator, mem_inter_iff,
      mem_preimage, mem_singleton_iff, x₀, x₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      and_false, false_and, ↓reduceIte, Pi.one_apply, add_zero, zero_add, mul_zero, mul_one,
      Bool.false_eq_true] at hmul
    exact (mul_ne_zero (ENNReal.inv_ne_zero.mpr (by norm_num))
      (ENNReal.inv_ne_zero.mpr (by norm_num))) hmul.symm
/-- Infinite-horizon de Finetti–Hewitt–Savage equivalence on a standard Borel space `α`: an
a.e. measurable `α`-valued sequence under a finite measure is exchangeable if and only if it is
conditionally i.i.d. -/
theorem deFinetti_equivalence_borel {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    [StandardBorelSpace α] {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    TauCeti.Probability.Exchangeable μ X ↔ TauCeti.Probability.ConditionallyIID μ X :=
  TauCeti.Probability.deFinetti_equivalence hX_meas
/-- Classical de Finetti equivalence on `ℝ`: an a.e. measurable real-valued sequence under a
finite measure is exchangeable if and only if it is conditionally i.i.d. -/
theorem deFinetti_real_equivalence {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, AEMeasurable (X n) μ) :
    TauCeti.Probability.Exchangeable μ X ↔ TauCeti.Probability.ConditionallyIID μ X :=
  deFinetti_equivalence_borel hX_meas
/-- De Finetti–Hewitt–Savage representation on a standard Borel space `α`: probability mixing
measures on `ProbabilityMeasure α` stand in bijection with exchangeable probability laws on the
infinite path space `ℕ → α`. -/
@[expose] noncomputable def deFinetti_measure_equivalence {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] :
    ProbabilityMeasure (ProbabilityMeasure α) ≃
      {ρ : ProbabilityMeasure (ℕ → α) //
        TauCeti.Probability.ExchangeableLaw (ρ : Measure (ℕ → α))} :=
  TauCeti.Probability.deFinettiEquiv
/-- Definitional characterization of `deFinetti_measure_equivalence`. -/
theorem deFinetti_measure_equivalence_def {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] :
    (deFinetti_measure_equivalence :
        ProbabilityMeasure (ProbabilityMeasure α) ≃
          {ρ : ProbabilityMeasure (ℕ → α) //
            TauCeti.Probability.ExchangeableLaw (ρ : Measure (ℕ → α))}) =
      TauCeti.Probability.deFinettiEquiv :=
  rfl
/-- Under `deFinetti_measure_equivalence`, a Dirac mixing law at `P : ProbabilityMeasure α`
corresponds to the i.i.d. product measure `P^{⊗ℕ}` on `ℕ → α`. -/
@[simp] theorem deFinetti_measure_equivalence_dirac {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] (P : ProbabilityMeasure α) :
    ((deFinetti_measure_equivalence ⟨Measure.dirac P, inferInstance⟩ :
        ProbabilityMeasure (ℕ → α)) : Measure (ℕ → α)) =
      Measure.infinitePi fun _ : ℕ ↦ (P : Measure α) :=
  TauCeti.Probability.deFinettiEquiv_dirac P

end Papers.arxiv_2606_20859
