module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Park Junhu, Youngsoo Ha, Myungjoo Kang,
   "Drift-Free Conservative Dynamics from Quantized Interaction Rules", arXiv:2604.26383,
   https://arxiv.org/abs/2604.26383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26383.QuantizedUpdate
public import PaperLib.Analysis.PDE.PeriodicBurgers
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Monotone Order-Preservation, Crandall–Tartar Contraction, and Burgers Shock Structure

Formalizes the order-preservation theory, Crandall–Tartar discrete entropy selection, and inviscid
Burgers shock-structure analysis for the finite quantized numerical method (FQNM) of Park, Ha, and
Kang (*Drift-Free Conservative Dynamics from Quantized Interaction Rules*, `arXiv:2604.26383`) in
standard Lean axioms:

1. **Order-preservation & upwind CFL monotonicity**: global stencil characterization on `ℤ → ℤ`
   (`monotone_intStep_iff`, `monotone_diag_iff_unit_jump`), periodic grid characterization for
   `3 ≤ N` (`monotone_periodicStep_iff`, plus `N = 2` sharpness), invariant-box order-preservation
   (`IsBoxMonotoneStep`, `isBoxMonotoneStep_iff`, `isBoxMonotoneStep_iff_unit_jump`, periodic box
   transfer), upwind CFL monotonicity for `quantizedSplitTransfer`
   (`isBoxMonotoneStep_quantizedSplitTransfer_upwind`), and a sub-unit CFL counterexample for
   centered quantization (`not_monotone_fqnmIntStep_centered_sub_cfl`).
2. **Crandall–Tartar (1980) consequences**: discrete maximum/minimum principles (`mem_Icc_intStep`,
   `mem_Icc_iterate_intStep`, `mem_Icc_periodicStep`, `mem_Icc_iterate_periodicStep`), exact
   integer `ℓ¹`-contraction on `ZMod N` and compact-support difference intervals of `ℤ`
   (`sum_abs_sub_iterate_periodicStep_le_of_box`, `sum_Icc_abs_sub_iterate_intStep_le_of_box`),
   periodic TVD (`periodicTV`, `periodicTV_iterate_periodicStep_le_of_box`), and exact discrete
   integer Kružkov cell-entropy inequalities (`intKruzkovEntropyTransfer`,
   `int_kruzkov_cell_entropy_ineq_of_box`, `periodic_kruzkov_cell_entropy_ineq_of_box`,
   `sum_abs_sub_const_iterate_periodicStep_le_of_box`).
3. **Inviscid Burgers shock structure & Hopf–Lax incompatibility**: upwind splitting
   `burgersSplitPlus` / `burgersSplitMinus` for `TauCeti.PDE.burgersFlux`, Burgers CFL box
   monotonicity (`isBoxMonotoneStep_burgers_fqnm`), exact stationary midpoint shocks
   (`burgersMidpointShock`, `isExactDiscreteSolution_burgersMidpointShock`), sharp-shock threshold
   characterization (`burgersSharpShock`, `isExactDiscreteSolution_burgersSharpShock_iff`),
   intermediate-state consistency (`burgersIntermediateShock`,
   `fqnmIntStep_burgersIntermediateShock_eq_iff`), Lax admissibility and zero Rankine–Hugoniot speed
   (`isStrictLaxShock_dequantize_burgers`), expansive jump dissipation (`burgersReverseJump`,
   `fqnmIntStep_burgersReverseJump_ne`), zero-mass sine data (`burgersSineInit`), exact Hopf–Lax
   Riemann shock entropy solution (`burgersUnitShockHopfLaxSol`,
   `satisfiesKruzkovEntropy1DOn_burgersUnitShockHopfLaxSol`), and Hopf–Lax finite-grid sampling
   incompatibility (`burgersUnitShockHopfLax_not_exactDiscreteSolution`).

## Source correspondence

- Abstract (line 33), Section I (line 49), Section II: `monotone_intStep_iff`, `IsBoxMonotoneStep`,
  `isBoxMonotoneStep_quantizedSplitTransfer_upwind`, Crandall–Tartar `ℓ¹`-contraction,
  `periodicTV`, and discrete Kružkov cell-entropy inequalities.
- Section III.B–C (lines 134, 143, 147, 149, 151–152): `burgersSplitPlus`, `burgersSplitMinus`,
  `isBoxMonotoneStep_burgers_fqnm`, `IsExactDiscreteSolution`, `burgersMidpointShock`,
  `burgersIntermediateShock`, `fqnmIntStep_burgersIntermediateShock_eq_iff`, `burgersSineInit`,
  `burgersUnitShockHopfLaxSol`, `burgersUnitShockHopfLax_not_exactDiscreteSolution`.

## Formalization Notes

None in the results formalized in this module. (A two-valued sharp Burgers jump
`(..., Q, Q, -Q, -Q, ...)` without a zero midpoint is stationary under `0 ≤ δ` and `0 ≤ Q` iff
`quantizedSplitTransfer dt dx δ burgersSplitPlus Q = 0`, as shown in
`isExactDiscreteSolution_burgersSharpShock_iff`.)
-/

@[expose] public section

namespace Papers.arxiv_2604_26383

open Set Filter Topology MeasureTheory

/-! ### 1. Exact Order-Preservation Characterization & Upwind CFL Monotonicity -/

section OrderPreservation

private lemma monotoneOn_Icc_int_iff (g : ℤ → ℤ) {qMin qMax : ℤ} :
    MonotoneOn g (Set.Icc qMin qMax) ↔ ∀ q ∈ Set.Icc qMin (qMax - 1), g q ≤ g (q + 1) := by
  refine ⟨fun hg q ⟨hq1, hq2⟩ ↦ hg ⟨hq1, by omega⟩ ⟨by omega, by omega⟩ (by omega),
    fun hg a ha b hb hab ↦ ?_⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hstep : ∀ k : ℕ, a + (k : ℤ) ∈ Set.Icc qMin qMax → g a ≤ g (a + (k : ℤ)) := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [Set.mem_Icc] at ha hk
      calc g a ≤ g (a + (k : ℤ)) := ih ⟨by omega, by omega⟩
        _ ≤ g (a + (k : ℤ) + 1) := hg (a + (k : ℤ)) ⟨by omega, by omega⟩
        _ = g (a + ((k + 1 : ℕ) : ℤ)) := by push_cast; ring_nf
  have hba : a + (n : ℤ) = b := by omega
  simpa [hba] using hstep n (hba.symm ▸ hb)

private lemma antitoneOn_Icc_int_iff (g : ℤ → ℤ) {qMin qMax : ℤ} :
    AntitoneOn g (Set.Icc qMin qMax) ↔ ∀ q ∈ Set.Icc qMin (qMax - 1), g (q + 1) ≤ g q := by
  rw [show AntitoneOn g (Set.Icc qMin qMax) ↔ MonotoneOn (fun q ↦ -g q) (Set.Icc qMin qMax) by
    simp [AntitoneOn, MonotoneOn], monotoneOn_Icc_int_iff]
  exact forall₂_congr fun q _ ↦ by omega

private lemma monotone_int_iff_forall_le_succ (g : ℤ → ℤ) :
    Monotone g ↔ ∀ q : ℤ, g q ≤ g (q + 1) :=
  ⟨fun hg q ↦ hg (by omega), fun hg a b hab ↦
    (monotoneOn_Icc_int_iff g).mpr (fun q _ ↦ hg q) (⟨le_rfl, hab⟩ : a ∈ Set.Icc a b)
      ⟨hab, le_rfl⟩ hab⟩

private lemma antitone_int_iff_forall_succ_le (g : ℤ → ℤ) :
    Antitone g ↔ ∀ q : ℤ, g (q + 1) ≤ g q := by
  rw [show Antitone g ↔ Monotone (fun q ↦ -g q) by simp [Antitone, Monotone],
    monotone_int_iff_forall_le_succ]
  exact forall_congr' fun q ↦ by omega

private lemma zmod_intCast_surjective (N : ℕ) : Function.Surjective (Int.cast : ℤ → ZMod N) := by
  cases N with
  | zero => exact Function.surjective_id
  | succ n => exact fun i ↦ ⟨(i.val : ℤ), by simp⟩

private lemma zmod_stencil_distinct {N : ℕ} (hN : 3 ≤ N) :
    (0 : ZMod N) ≠ (-1 : ZMod N) ∧ (0 : ZMod N) ≠ (1 : ZMod N) ∧ (-1 : ZMod N) ≠ (1 : ZMod N) := by
  have : NeZero N := ⟨by omega⟩
  have h1 : (1 : ZMod N) ≠ 0 := fun h ↦
    absurd (Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h))) (by omega)
  have h2 : (2 : ZMod N) ≠ 0 := fun h ↦
    absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h))) (by omega)
  refine ⟨fun h ↦ h1 ?_, h1.symm, fun h ↦ h2 ?_⟩
  · rw [← neg_neg (1 : ZMod N), ← h, neg_zero]
  · rw [show (2 : ZMod N) = 1 - -1 by ring, h, sub_self]

private lemma int_stencil_extract {φPlus φMinus : ℤ → ℤ} {S : Set ℤ} (base : ℤ) (hbase : base ∈ S)
    (hmono : ∀ ⦃q₁ q₂ : ℤ → ℤ⦄, (∀ i, q₁ i ∈ S) → (∀ i, q₂ i ∈ S) → q₁ ≤ q₂ →
      intStep φPlus φMinus q₁ 0 ≤ intStep φPlus φMinus q₂ 0) :
    MonotoneOn φPlus S ∧ AntitoneOn φMinus S ∧
      MonotoneOn (fun q : ℤ ↦ q - φPlus q + φMinus q) S := by
  have htest : ∀ (idx a b : ℤ), a ∈ S → b ∈ S → a ≤ b →
      intStep φPlus φMinus (fun j ↦ if j = idx then a else base) 0 ≤
        intStep φPlus φMinus (fun j ↦ if j = idx then b else base) 0 := fun idx a b ha hb hab ↦
    hmono (fun j ↦ by split_ifs; exacts [ha, hbase]) (fun j ↦ by split_ifs; exacts [hb, hbase])
      (fun j ↦ by by_cases hj : j = idx <;> simp [hj, hab])
  refine ⟨fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · have h := htest (-1) a b ha hb hab; rw [intStep_eq_stencil, intStep_eq_stencil] at h
    simp only [show (0 : ℤ) ≠ -1 by omega, show (0 : ℤ) - 1 = -1 by omega,
      show (0 : ℤ) + 1 ≠ -1 by omega, ↓reduceIte] at h; omega
  · have h := htest 1 a b ha hb hab; rw [intStep_eq_stencil, intStep_eq_stencil] at h
    simp only [show (0 : ℤ) ≠ 1 by omega, show (0 : ℤ) - 1 ≠ 1 by omega,
      show (0 : ℤ) + 1 = 1 by omega, ↓reduceIte] at h; omega
  · have h := htest 0 a b ha hb hab; rw [intStep_eq_stencil, intStep_eq_stencil] at h
    simp only [show (0 : ℤ) - 1 ≠ 0 by omega, show (0 : ℤ) + 1 ≠ 0 by omega, ↓reduceIte] at h
    change a - φPlus a + φMinus a ≤ b - φPlus b + φMinus b; omega

private lemma zmod_stencil_extract {N : ℕ} (hN : 3 ≤ N) {φPlus φMinus : ℤ → ℤ} {S : Set ℤ}
    (base : ℤ) (hbase : base ∈ S)
    (hmono : ∀ ⦃q₁ q₂ : ZMod N → ℤ⦄, (∀ i, q₁ i ∈ S) → (∀ i, q₂ i ∈ S) → q₁ ≤ q₂ →
      periodicStep φPlus φMinus q₁ 0 ≤ periodicStep φPlus φMinus q₂ 0) :
    MonotoneOn φPlus S ∧ AntitoneOn φMinus S ∧
      MonotoneOn (fun q : ℤ ↦ q - φPlus q + φMinus q) S := by
  obtain ⟨h0m, h0p, hmp⟩ := zmod_stencil_distinct hN
  have htest : ∀ (idx : ZMod N) (a b : ℤ), a ∈ S → b ∈ S → a ≤ b →
      periodicStep φPlus φMinus (fun j ↦ if j = idx then a else base) 0 ≤
        periodicStep φPlus φMinus (fun j ↦ if j = idx then b else base) 0 := fun idx a b ha hb hab ↦
    hmono (fun j ↦ by split_ifs; exacts [ha, hbase]) (fun j ↦ by split_ifs; exacts [hb, hbase])
      (fun j ↦ by by_cases hj : j = idx <;> simp [hj, hab])
  refine ⟨fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · have h := htest (-1) a b ha hb hab; rw [periodicStep_eq_stencil, periodicStep_eq_stencil] at h
    simp only [zero_sub, zero_add, h0m, ↓reduceIte, hmp.symm] at h; omega
  · have h := htest 1 a b ha hb hab; rw [periodicStep_eq_stencil, periodicStep_eq_stencil] at h
    simp only [zero_sub, zero_add, h0p, ↓reduceIte, hmp] at h; omega
  · have h := htest 0 a b ha hb hab; rw [periodicStep_eq_stencil, periodicStep_eq_stencil] at h
    simp only [zero_sub, zero_add, h0m.symm, h0p.symm, ↓reduceIte] at h
    change a - φPlus a + φMinus a ≤ b - φPlus b + φMinus b; omega

/-- Exact global order-preservation characterization on `ℤ → ℤ`: `intStep φPlus φMinus` is
monotone if and only if `φPlus` is monotone, `φMinus` is antitone, and the diagonal map
`q ↦ q - φPlus q + φMinus q` is monotone. -/
theorem monotone_intStep_iff (φPlus φMinus : ℤ → ℤ) :
    Monotone (intStep φPlus φMinus) ↔
      Monotone φPlus ∧ Antitone φMinus ∧ Monotone (fun q : ℤ ↦ q - φPlus q + φMinus q) := by
  refine ⟨fun hmono ↦ ?_, fun ⟨hP, hM, hD⟩ q₁ q₂ hq i ↦ ?_⟩
  · simpa [monotoneOn_univ, antitoneOn_univ] using
      int_stencil_extract (φPlus := φPlus) (φMinus := φMinus) (S := univ) 0 trivial
        (fun _ _ _ _ hle ↦ hmono hle 0)
  · rw [intStep_eq_stencil, intStep_eq_stencil]
    have h1 : q₁ i - φPlus (q₁ i) + φMinus (q₁ i) ≤ q₂ i - φPlus (q₂ i) + φMinus (q₂ i) :=
      hD (hq i)
    linarith [h1, hP (hq (i - 1)), hM (hq (i + 1))]

/-- Unit-jump characterization of the three stencil monotonicity conditions on `ℤ`. -/
theorem monotone_diag_iff_unit_jump (φPlus φMinus : ℤ → ℤ) :
    (Monotone φPlus ∧ Antitone φMinus ∧ Monotone (fun q : ℤ ↦ q - φPlus q + φMinus q)) ↔
      ∀ q : ℤ, 0 ≤ φPlus (q + 1) - φPlus q ∧ 0 ≤ φMinus q - φMinus (q + 1) ∧
        (φPlus (q + 1) - φPlus q) + (φMinus q - φMinus (q + 1)) ≤ 1 := by
  rw [monotone_int_iff_forall_le_succ, antitone_int_iff_forall_succ_le,
    monotone_int_iff_forall_le_succ]
  refine ⟨fun ⟨hP, hM, hD⟩ q ↦ ⟨by linarith [hP q], by linarith [hM q], by linarith [hD q]⟩,
    fun h ↦ ⟨fun q ↦ by linarith [(h q).1], fun q ↦ by linarith [(h q).2.1],
      fun q ↦ by linarith [(h q).2.2]⟩⟩

/-- Unit-jump characterization of `Monotone (intStep φPlus φMinus)` on `ℤ → ℤ`. -/
theorem monotone_intStep_iff_unit_jump (φPlus φMinus : ℤ → ℤ) :
    Monotone (intStep φPlus φMinus) ↔
      ∀ q : ℤ, 0 ≤ φPlus (q + 1) - φPlus q ∧ 0 ≤ φMinus q - φMinus (q + 1) ∧
        (φPlus (q + 1) - φPlus q) + (φMinus q - φMinus (q + 1)) ≤ 1 :=
  (monotone_intStep_iff φPlus φMinus).trans (monotone_diag_iff_unit_jump φPlus φMinus)

/-- Multi-step order preservation on `ℤ → ℤ` for monotone `intStep φPlus φMinus`. -/
theorem monotone_iterate_intStep {φPlus φMinus : ℤ → ℤ}
    (hmono : Monotone (intStep φPlus φMinus)) (n : ℕ) :
    Monotone ((intStep φPlus φMinus)^[n]) := hmono.iterate n

/-- Global order preservation of `intStep` descends to `periodicStep` on `ZMod N → ℤ` for every
period `N : ℕ`. -/
theorem monotone_periodicStep_of_monotone_intStep {N : ℕ} {φPlus φMinus : ℤ → ℤ}
    (hmono : Monotone (intStep φPlus φMinus)) :
    Monotone (periodicStep (N := N) φPlus φMinus) := fun _ _ hq i ↦ by
  obtain ⟨j, rfl⟩ := zmod_intCast_surjective N i
  rw [← intStep_comp_intCast, ← intStep_comp_intCast]
  exact hmono (fun k ↦ hq (k : ZMod N)) j

/-- Multi-step order preservation on `ZMod N → ℤ` when `intStep φPlus φMinus` is globally
monotone. -/
theorem monotone_iterate_periodicStep {N : ℕ} {φPlus φMinus : ℤ → ℤ}
    (hmono : Monotone (intStep φPlus φMinus)) (n : ℕ) :
    Monotone ((periodicStep (N := N) φPlus φMinus)^[n]) :=
  (monotone_periodicStep_of_monotone_intStep hmono).iterate n

/-- Exact periodic grid order-preservation characterization on `ZMod N → ℤ` whenever `3 ≤ N`
(ensuring that the three stencil indices `-1`, `0`, and `1` are pairwise distinct in `ZMod N`). -/
theorem monotone_periodicStep_iff {N : ℕ} (hN : 3 ≤ N) (φPlus φMinus : ℤ → ℤ) :
    Monotone (periodicStep (N := N) φPlus φMinus) ↔
      Monotone φPlus ∧ Antitone φMinus ∧ Monotone (fun q : ℤ ↦ q - φPlus q + φMinus q) :=
  ⟨fun hmono ↦ by
      simpa [monotoneOn_univ, antitoneOn_univ] using
        zmod_stencil_extract hN (φPlus := φPlus) (φMinus := φMinus) (S := univ) 0 trivial
          (fun _ _ _ _ hle ↦ hmono hle 0),
    fun h ↦ monotone_periodicStep_of_monotone_intStep ((monotone_intStep_iff φPlus φMinus).mpr h)⟩

/-- Sharpness witness for `3 ≤ N`: on the two-cell periodic ring `ZMod 2`, `periodicStep id id`
acts as the identity (hence is monotone) even though `φMinus = id` fails `Antitone`. -/
theorem monotone_periodicStep_two_id_not_antitone :
    Monotone (periodicStep (N := 2) id id) ∧ ¬ Antitone (id : ℤ → ℤ) := by
  refine ⟨fun q₁ q₂ hq i ↦ ?_, fun h ↦ by have := h (show (0 : ℤ) ≤ 1 by omega); simp at this⟩
  have hi : i - 1 = i + 1 := by rw [sub_eq_add_neg, show (-1 : ZMod 2) = 1 from rfl]
  rw [periodicStep_apply, periodicStep_apply, hi]; dsimp only [id_eq]; linarith [hq i]

/-- Invariant-box order-preservation predicate on `ℤ → ℤ`: `intStep φPlus φMinus` preserves the
pointwise order between any two integer grid states taking values in `[qMin, qMax]`. -/
def IsBoxMonotoneStep (φPlus φMinus : ℤ → ℤ) (qMin qMax : ℤ) : Prop :=
  ∀ ⦃q₁ q₂ : ℤ → ℤ⦄, (∀ i, q₁ i ∈ Set.Icc qMin qMax) →
    (∀ i, q₂ i ∈ Set.Icc qMin qMax) → q₁ ≤ q₂ →
    intStep φPlus φMinus q₁ ≤ intStep φPlus φMinus q₂

theorem isBoxMonotoneStep_def (φPlus φMinus : ℤ → ℤ) (qMin qMax : ℤ) :
    IsBoxMonotoneStep φPlus φMinus qMin qMax =
      (∀ ⦃q₁ q₂ : ℤ → ℤ⦄, (∀ i, q₁ i ∈ Set.Icc qMin qMax) →
        (∀ i, q₂ i ∈ Set.Icc qMin qMax) → q₁ ≤ q₂ →
        intStep φPlus φMinus q₁ ≤ intStep φPlus φMinus q₂) := rfl

@[simp, grind =]
theorem isBoxMonotoneStep_iff_forall (φPlus φMinus : ℤ → ℤ) (qMin qMax : ℤ) :
    IsBoxMonotoneStep φPlus φMinus qMin qMax ↔
      ∀ ⦃q₁ q₂ : ℤ → ℤ⦄, (∀ i, q₁ i ∈ Set.Icc qMin qMax) →
        (∀ i, q₂ i ∈ Set.Icc qMin qMax) → q₁ ≤ q₂ →
        intStep φPlus φMinus q₁ ≤ intStep φPlus φMinus q₂ := Iff.rfl

/-- Global order preservation implies invariant-box order preservation for every box
`[qMin, qMax]`. -/
theorem isBoxMonotoneStep_of_monotone {φPlus φMinus : ℤ → ℤ}
    (hmono : Monotone (intStep φPlus φMinus)) (qMin qMax : ℤ) :
    IsBoxMonotoneStep φPlus φMinus qMin qMax :=
  fun _ _ _ _ hle ↦ hmono hle

/-- Characterization of `IsBoxMonotoneStep` on a nonempty integer box `qMin ≤ qMax` via
`MonotoneOn` / `AntitoneOn` of the three stencil components on `Set.Icc qMin qMax`. -/
theorem isBoxMonotoneStep_iff {φPlus φMinus : ℤ → ℤ} {qMin qMax : ℤ} (hq : qMin ≤ qMax) :
    IsBoxMonotoneStep φPlus φMinus qMin qMax ↔
      MonotoneOn φPlus (Set.Icc qMin qMax) ∧
        AntitoneOn φMinus (Set.Icc qMin qMax) ∧
        MonotoneOn (fun q : ℤ ↦ q - φPlus q + φMinus q) (Set.Icc qMin qMax) := by
  refine ⟨fun hbox ↦ int_stencil_extract qMin ⟨le_rfl, hq⟩
      fun _ _ hq₁ hq₂ hle ↦ hbox hq₁ hq₂ hle 0,
    fun ⟨hP, hM, hD⟩ q₁ q₂ hq₁ hq₂ hle i ↦ ?_⟩
  rw [intStep_eq_stencil, intStep_eq_stencil]
  have h1 : q₁ i - φPlus (q₁ i) + φMinus (q₁ i) ≤ q₂ i - φPlus (q₂ i) + φMinus (q₂ i) :=
    hD (hq₁ i) (hq₂ i) (hle i)
  linarith [h1, hP (hq₁ (i - 1)) (hq₂ (i - 1)) (hle (i - 1)),
    hM (hq₁ (i + 1)) (hq₂ (i + 1)) (hle (i + 1))]

/-- Unit-jump characterization of `IsBoxMonotoneStep` on `Set.Icc qMin qMax` (`qMin ≤ qMax`). -/
theorem isBoxMonotoneStep_iff_unit_jump {φPlus φMinus : ℤ → ℤ} {qMin qMax : ℤ}
    (hq : qMin ≤ qMax) :
    IsBoxMonotoneStep φPlus φMinus qMin qMax ↔
      ∀ q ∈ Set.Icc qMin (qMax - 1),
        0 ≤ φPlus (q + 1) - φPlus q ∧ 0 ≤ φMinus q - φMinus (q + 1) ∧
          (φPlus (q + 1) - φPlus q) + (φMinus q - φMinus (q + 1)) ≤ 1 := by
  rw [isBoxMonotoneStep_iff hq, monotoneOn_Icc_int_iff, antitoneOn_Icc_int_iff,
    monotoneOn_Icc_int_iff]
  refine ⟨fun ⟨hP, hM, hD⟩ q hqI ↦ ?_, fun h ↦ ?_⟩
  · have hd := hD q hqI
    exact ⟨by linarith [hP q hqI], by linarith [hM q hqI], by linarith [hd]⟩
  · exact ⟨fun q hqI ↦ by linarith [(h q hqI).1], fun q hqI ↦ by linarith [(h q hqI).2.1],
      fun q hqI ↦ by linarith [(h q hqI).2.2]⟩

/-- Periodic transfer of invariant-box order preservation: `IsBoxMonotoneStep φPlus φMinus qMin
qMax` implies `periodicStep φPlus φMinus` is order-preserving on periodic states valued in
`Set.Icc qMin qMax` for every period `N : ℕ`. -/
theorem periodicStep_mono_on_box {N : ℕ} {φPlus φMinus : ℤ → ℤ} {qMin qMax : ℤ}
    (hbox : IsBoxMonotoneStep φPlus φMinus qMin qMax) {q₁ q₂ : ZMod N → ℤ}
    (hq₁ : ∀ i, q₁ i ∈ Set.Icc qMin qMax) (hq₂ : ∀ i, q₂ i ∈ Set.Icc qMin qMax)
    (hle : q₁ ≤ q₂) :
    periodicStep φPlus φMinus q₁ ≤ periodicStep φPlus φMinus q₂ := fun i ↦ by
  obtain ⟨j, rfl⟩ := zmod_intCast_surjective N i
  rw [← intStep_comp_intCast, ← intStep_comp_intCast]
  exact hbox (fun k ↦ hq₁ (k : ZMod N)) (fun k ↦ hq₂ (k : ZMod N)) (fun k ↦ hle (k : ZMod N)) j

/-- On `ZMod N → ℤ` with `3 ≤ N` and `qMin ≤ qMax`, periodic box monotonicity of `periodicStep` is
equivalent to `IsBoxMonotoneStep`. -/
theorem isBoxMonotoneStep_iff_periodic {N : ℕ} (hN : 3 ≤ N) {φPlus φMinus : ℤ → ℤ}
    {qMin qMax : ℤ} (hq : qMin ≤ qMax) :
    (∀ ⦃q₁ q₂ : ZMod N → ℤ⦄, (∀ i, q₁ i ∈ Set.Icc qMin qMax) →
      (∀ i, q₂ i ∈ Set.Icc qMin qMax) → q₁ ≤ q₂ →
      periodicStep φPlus φMinus q₁ ≤ periodicStep φPlus φMinus q₂) ↔
      IsBoxMonotoneStep φPlus φMinus qMin qMax :=
  ⟨fun hpbox ↦ (isBoxMonotoneStep_iff hq).mpr
      (zmod_stencil_extract hN qMin ⟨le_rfl, hq⟩ fun _ _ hq₁ hq₂ hle ↦ hpbox hq₁ hq₂ hle 0),
    fun hbox _ _ hq₁ hq₂ hle ↦ periodicStep_mono_on_box hbox hq₁ hq₂ hle⟩

private lemma round_mono : Monotone (round : ℝ → ℤ) := fun _ _ hxy ↦ by
  rw [round_eq, round_eq]; exact Int.floor_mono (add_le_add_left hxy _)

private lemma round_sub_round_le_one_of_le_add_one {x y : ℝ} (h : y ≤ x + 1) :
    round y - round x ≤ 1 := by
  have hle := (round_mono h).trans_eq (round_add_one x); omega

/-- **Upwind CFL monotonicity theorem for `quantizedSplitTransfer`**: if `fPlus` is monotone and
`fMinus` is antitone on `[δ qMin, δ qMax]`, their active increments are separated by a sonic
threshold `qSonic : ℤ`, and each single-cell increment satisfies the CFL bound `≤ 1`, then the
induced FQNM step is box-monotone on `Set.Icc qMin qMax`. -/
theorem isBoxMonotoneStep_quantizedSplitTransfer_upwind
    {dt dx δ : ℝ} {qMin qMax qSonic : ℤ} {fPlus fMinus : ℝ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hδ : 0 < δ) (hq : qMin ≤ qMax)
    (hfPlus : MonotoneOn fPlus (Set.Icc (dequantize δ qMin) (dequantize δ qMax)))
    (hfMinus : AntitoneOn fMinus (Set.Icc (dequantize δ qMin) (dequantize δ qMax)))
    (hSepPlus : ∀ q ∈ Set.Icc qMin (qMax - 1),
      q < qSonic → fPlus (dequantize δ (q + 1)) = fPlus (dequantize δ q))
    (hSepMinus : ∀ q ∈ Set.Icc qMin (qMax - 1),
      qSonic ≤ q → fMinus (dequantize δ (q + 1)) = fMinus (dequantize δ q))
    (hCflPlus : ∀ q ∈ Set.Icc qMin (qMax - 1),
      (dt / dx) * ((fPlus (dequantize δ (q + 1)) - fPlus (dequantize δ q)) / δ) ≤ 1)
    (hCflMinus : ∀ q ∈ Set.Icc qMin (qMax - 1),
      (dt / dx) * ((fMinus (dequantize δ q) - fMinus (dequantize δ (q + 1))) / δ) ≤ 1) :
    IsBoxMonotoneStep (quantizedSplitTransfer dt dx δ fPlus)
      (quantizedSplitTransfer dt dx δ fMinus) qMin qMax := by
  rw [isBoxMonotoneStep_iff_unit_jump hq]
  intro q hqI; rw [Set.mem_Icc] at hqI
  have hdq : dequantize δ q ∈ Set.Icc (dequantize δ qMin) (dequantize δ qMax) :=
    ⟨monotone_dequantize hδ.le hqI.1, monotone_dequantize hδ.le (by omega)⟩
  have hdq1 : dequantize δ (q + 1) ∈ Set.Icc (dequantize δ qMin) (dequantize δ qMax) :=
    ⟨monotone_dequantize hδ.le (by omega), monotone_dequantize hδ.le (by omega)⟩
  have hdq_le : dequantize δ q ≤ dequantize δ (q + 1) := monotone_dequantize hδ.le (by omega)
  have hcfl_nn : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hP_nonneg : 0 ≤ quantizedSplitTransfer dt dx δ fPlus (q + 1) -
      quantizedSplitTransfer dt dx δ fPlus q := by
    have hf : fPlus (δ * (q : ℝ)) ≤ fPlus (δ * ((q + 1 : ℤ) : ℝ)) := by
      simpa [dequantize_def] using hfPlus hdq hdq1 hdq_le
    have hround := round_mono (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hδ.le)
      hcfl_nn)
    rw [quantizedSplitTransfer_def, quantizedSplitTransfer_def]; omega
  have hM_nonneg : 0 ≤ quantizedSplitTransfer dt dx δ fMinus q -
      quantizedSplitTransfer dt dx δ fMinus (q + 1) := by
    have hf : fMinus (δ * ((q + 1 : ℤ) : ℝ)) ≤ fMinus (δ * (q : ℝ)) := by
      simpa [dequantize_def] using hfMinus hdq hdq1 hdq_le
    have hround := round_mono (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hδ.le)
      hcfl_nn)
    rw [quantizedSplitTransfer_def, quantizedSplitTransfer_def]; omega
  refine ⟨hP_nonneg, hM_nonneg, ?_⟩
  rcases lt_or_ge q qSonic with hlt | hge
  · have hP0 : quantizedSplitTransfer dt dx δ fPlus (q + 1) =
        quantizedSplitTransfer dt dx δ fPlus q := by
      have heq := hSepPlus q hqI hlt; simp only [dequantize_def] at heq
      rw [quantizedSplitTransfer_def, quantizedSplitTransfer_def, heq]
    have hdiff := hCflMinus q hqI; simp only [dequantize_def] at hdiff
    have hM_le := round_sub_round_le_one_of_le_add_one (by
      rw [sub_div, mul_sub] at hdiff; linarith :
      (dt / dx) * (fMinus (δ * (q : ℝ)) / δ) ≤
        (dt / dx) * (fMinus (δ * ((q + 1 : ℤ) : ℝ)) / δ) + 1)
    change quantizedSplitTransfer dt dx δ fMinus q -
      quantizedSplitTransfer dt dx δ fMinus (q + 1) ≤ 1 at hM_le; omega
  · have hM0 : quantizedSplitTransfer dt dx δ fMinus (q + 1) =
        quantizedSplitTransfer dt dx δ fMinus q := by
      have heq := hSepMinus q hqI hge; simp only [dequantize_def] at heq
      rw [quantizedSplitTransfer_def, quantizedSplitTransfer_def, heq]
    have hdiff := hCflPlus q hqI; simp only [dequantize_def] at hdiff
    have hP_le := round_sub_round_le_one_of_le_add_one (by
      rw [sub_div, mul_sub] at hdiff; linarith :
      (dt / dx) * (fPlus (δ * ((q + 1 : ℤ) : ℝ)) / δ) ≤
        (dt / dx) * (fPlus (δ * (q : ℝ)) / δ) + 1)
    change quantizedSplitTransfer dt dx δ fPlus (q + 1) -
      quantizedSplitTransfer dt dx δ fPlus q ≤ 1 at hP_le; omega

/-- Single-cell order-preservation failure for simultaneous non-upwind centered quantization
`fPlus u = u / 2`, `fMinus u = -u / 2` at strictly sub-unit CFL `dt / dx = 2 / 99 < 1` (`δ = 1`),
between cell values `49` and `50`. -/
theorem fqnmIntStep_centered_sub_cfl_cell_violation :
    let q₁ : ℤ → ℤ := fun j ↦ if j = 0 then 49 else 0
    let q₂ : ℤ → ℤ := fun j ↦ if j = 0 then 50 else 0
    (2 : ℝ) / 99 < 1 ∧ q₁ ≤ q₂ ∧
      fqnmIntStep 2 99 1 (fun u ↦ u / 2) (fun u ↦ -u / 2) q₂ 0 <
        fqnmIntStep 2 99 1 (fun u ↦ u / 2) (fun u ↦ -u / 2) q₁ 0 := by
  intro q₁ q₂
  let φP := quantizedSplitTransfer 2 99 1 (fun u ↦ u / 2)
  let φM := quantizedSplitTransfer 2 99 1 (fun u ↦ -u / 2)
  have hp49 : φP 49 = 0 := by dsimp [φP]; rw [quantizedSplitTransfer_def, round_eq_iff]; norm_num
  have hp50 : φP 50 = 1 := by dsimp [φP]; rw [quantizedSplitTransfer_def, round_eq_iff]; norm_num
  have hm49 : φM 49 = 0 := by dsimp [φM]; rw [quantizedSplitTransfer_def, round_eq_iff]; norm_num
  have hm50 : φM 50 = -1 := by dsimp [φM]; rw [quantizedSplitTransfer_def, round_eq_iff]; norm_num
  have hp0 : φP 0 = 0 := by dsimp [φP]; rw [quantizedSplitTransfer_def]; norm_num
  have hm0 : φM 0 = 0 := by dsimp [φM]; rw [quantizedSplitTransfer_def]; norm_num
  refine ⟨by norm_num, fun j ↦ by dsimp only [q₁, q₂]; split_ifs <;> omega, ?_⟩
  rw [fqnmIntStep_apply, fqnmIntStep_apply, intStep_eq_stencil, intStep_eq_stencil]
  simp only [q₁, q₂, show (0 : ℤ) - 1 ≠ 0 by omega, show (0 : ℤ) + 1 ≠ 0 by omega, ↓reduceIte]
  change (50 - φP 50 + φM 50) + φP 0 - φM 0 < (49 - φP 49 + φM 49) + φP 0 - φM 0
  rw [hp49, hp50, hm49, hm50, hp0, hm0]; norm_num

/-- Sharpness benchmark: non-upwind centered quantization `fPlus u = u / 2`, `fMinus u = -u / 2`
at strictly sub-unit CFL `dt / dx = 2 / 99 < 1` (`δ = 1`) violates `Monotone` of `fqnmIntStep`. -/
theorem not_monotone_fqnmIntStep_centered_sub_cfl :
    ¬ Monotone (fqnmIntStep 2 99 1 (fun u ↦ u / 2) (fun u ↦ -u / 2)) :=
  fun hmono ↦ let ⟨_, hle, hlt⟩ := fqnmIntStep_centered_sub_cfl_cell_violation
    absurd (hmono hle 0) (not_le.mpr hlt)

end OrderPreservation

/-! ### 2. Crandall–Tartar (1980) Stability: Maximum Principle, `ℓ¹`-Contraction, TVD, & Kružkov -/

section CrandallTartarAndEntropy

/-- Single-step discrete maximum/minimum principle on `ℤ` under `IsBoxMonotoneStep`. -/
theorem mem_Icc_intStep {φPlus φMinus : ℤ → ℤ} {qMin qMax : ℤ}
    (hbox : IsBoxMonotoneStep φPlus φMinus qMin qMax) {q : ℤ → ℤ}
    (hq : ∀ i, q i ∈ Set.Icc qMin qMax) (i : ℤ) :
    intStep φPlus φMinus q i ∈ Set.Icc qMin qMax :=
  ⟨(congrFun (intStep_const φPlus φMinus qMin) i) ▸
      hbox (fun _ ↦ ⟨le_rfl, (hq 0).1.trans (hq 0).2⟩) hq (fun j ↦ (hq j).1) i,
    (congrFun (intStep_const φPlus φMinus qMax) i) ▸
      hbox hq (fun _ ↦ ⟨(hq 0).1.trans (hq 0).2, le_rfl⟩) (fun j ↦ (hq j).2) i⟩

/-- Multi-step discrete maximum/minimum principle on `ℤ` under `IsBoxMonotoneStep`. -/
theorem mem_Icc_iterate_intStep {φPlus φMinus : ℤ → ℤ} {qMin qMax : ℤ}
    (hbox : IsBoxMonotoneStep φPlus φMinus qMin qMax) {q : ℤ → ℤ}
    (hq : ∀ i, q i ∈ Set.Icc qMin qMax) (n : ℕ) (i : ℤ) :
    (intStep φPlus φMinus)^[n] q i ∈ Set.Icc qMin qMax := by
  induction n generalizing i with
  | zero => exact hq i
  | succ n ih => rw [Function.iterate_succ_apply']; exact mem_Icc_intStep hbox ih i

/-- Single-step discrete maximum/minimum principle on `ZMod N` under `IsBoxMonotoneStep`. -/
theorem mem_Icc_periodicStep {N : ℕ} {φPlus φMinus : ℤ → ℤ} {qMin qMax : ℤ}
    (hbox : IsBoxMonotoneStep φPlus φMinus qMin qMax) {q : ZMod N → ℤ}
    (hq : ∀ i, q i ∈ Set.Icc qMin qMax) (i : ZMod N) :
    periodicStep φPlus φMinus q i ∈ Set.Icc qMin qMax :=
  ⟨(congrFun (periodicStep_const φPlus φMinus qMin) i) ▸
      periodicStep_mono_on_box hbox (fun _ ↦ ⟨le_rfl, (hq 0).1.trans (hq 0).2⟩) hq
        (fun j ↦ (hq j).1) i,
    (congrFun (periodicStep_const φPlus φMinus qMax) i) ▸
      periodicStep_mono_on_box hbox hq (fun _ ↦ ⟨(hq 0).1.trans (hq 0).2, le_rfl⟩)
        (fun j ↦ (hq j).2) i⟩

/-- Multi-step discrete maximum/minimum principle on `ZMod N` under `IsBoxMonotoneStep`. -/
theorem mem_Icc_iterate_periodicStep {N : ℕ} {φPlus φMinus : ℤ → ℤ} {qMin qMax : ℤ}
    (hbox : IsBoxMonotoneStep φPlus φMinus qMin qMax) {q : ZMod N → ℤ}
    (hq : ∀ i, q i ∈ Set.Icc qMin qMax) (n : ℕ) (i : ZMod N) :
    (periodicStep φPlus φMinus)^[n] q i ∈ Set.Icc qMin qMax := by
  induction n generalizing i with
  | zero => exact hq i
  | succ n ih => rw [Function.iterate_succ_apply']; exact mem_Icc_periodicStep hbox ih i

private lemma abs_sub_eq_max_sub_min (a b : ℤ) : |a - b| = max a b - min a b := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h, min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h, min_eq_right h]

private lemma sum_abs_sub_periodicStep_le_aux {N : ℕ} [NeZero N] {φPlus φMinus : ℤ → ℤ}
    {q₁ q₂ : ZMod N → ℤ}
    (h1S : periodicStep φPlus φMinus q₁ ≤ periodicStep φPlus φMinus (fun i ↦ max (q₁ i) (q₂ i)))
    (h2S : periodicStep φPlus φMinus q₂ ≤ periodicStep φPlus φMinus (fun i ↦ max (q₁ i) (q₂ i)))
    (hI1 : periodicStep φPlus φMinus (fun i ↦ min (q₁ i) (q₂ i)) ≤ periodicStep φPlus φMinus q₁)
    (hI2 : periodicStep φPlus φMinus (fun i ↦ min (q₁ i) (q₂ i)) ≤ periodicStep φPlus φMinus q₂) :
    ∑ i : ZMod N, |periodicStep φPlus φMinus q₁ i - periodicStep φPlus φMinus q₂ i| ≤
      ∑ i : ZMod N, |q₁ i - q₂ i| := by
  let qSup : ZMod N → ℤ := fun i ↦ max (q₁ i) (q₂ i)
  let qInf : ZMod N → ℤ := fun i ↦ min (q₁ i) (q₂ i)
  have hpt : ∀ i : ZMod N, |periodicStep φPlus φMinus q₁ i - periodicStep φPlus φMinus q₂ i| ≤
      periodicStep φPlus φMinus qSup i - periodicStep φPlus φMinus qInf i := fun i ↦ by
    rw [abs_sub_eq_max_sub_min]; exact sub_le_sub (max_le (h1S i) (h2S i)) (le_min (hI1 i) (hI2 i))
  calc ∑ i : ZMod N, |periodicStep φPlus φMinus q₁ i - periodicStep φPlus φMinus q₂ i|
      ≤ ∑ i : ZMod N, (periodicStep φPlus φMinus qSup i - periodicStep φPlus φMinus qInf i) :=
        Finset.sum_le_sum fun i _ ↦ hpt i
    _ = (∑ i : ZMod N, periodicStep φPlus φMinus qSup i) -
          (∑ i : ZMod N, periodicStep φPlus φMinus qInf i) := by rw [Finset.sum_sub_distrib]
    _ = (∑ i : ZMod N, qSup i) - (∑ i : ZMod N, qInf i) := by
        rw [sum_periodicStep, sum_periodicStep]
    _ = ∑ i : ZMod N, (qSup i - qInf i) := by rw [← Finset.sum_sub_distrib]
    _ = ∑ i : ZMod N, |q₁ i - q₂ i| :=
        Finset.sum_congr rfl fun i _ ↦ (abs_sub_eq_max_sub_min (q₁ i) (q₂ i)).symm

/-- Single-step Crandall–Tartar exact integer `ℓ¹`-contraction on `ZMod N` (`[NeZero N]`) under
`IsBoxMonotoneStep`. -/
theorem sum_abs_sub_periodicStep_le_of_box {N : ℕ} [NeZero N] {φPlus φMinus : ℤ → ℤ}
    {qMin qMax : ℤ} (hbox : IsBoxMonotoneStep φPlus φMinus qMin qMax) {q₁ q₂ : ZMod N → ℤ}
    (hq₁ : ∀ i, q₁ i ∈ Set.Icc qMin qMax) (hq₂ : ∀ i, q₂ i ∈ Set.Icc qMin qMax) :
    ∑ i : ZMod N, |periodicStep φPlus φMinus q₁ i - periodicStep φPlus φMinus q₂ i| ≤
      ∑ i : ZMod N, |q₁ i - q₂ i| :=
  have hSup : ∀ i, max (q₁ i) (q₂ i) ∈ Set.Icc qMin qMax := fun i ↦
    ⟨le_max_of_le_left (hq₁ i).1, max_le (hq₁ i).2 (hq₂ i).2⟩
  have hInf : ∀ i, min (q₁ i) (q₂ i) ∈ Set.Icc qMin qMax := fun i ↦
    ⟨le_min (hq₁ i).1 (hq₂ i).1, min_le_of_left_le (hq₁ i).2⟩
  sum_abs_sub_periodicStep_le_aux
    (periodicStep_mono_on_box hbox hq₁ hSup (fun _ ↦ le_max_left _ _))
    (periodicStep_mono_on_box hbox hq₂ hSup (fun _ ↦ le_max_right _ _))
    (periodicStep_mono_on_box hbox hInf hq₁ (fun _ ↦ min_le_left _ _))
    (periodicStep_mono_on_box hbox hInf hq₂ (fun _ ↦ min_le_right _ _))

/-- Multi-step Crandall–Tartar exact integer `ℓ¹`-contraction on `ZMod N` (`[NeZero N]`) under
`IsBoxMonotoneStep`. -/
theorem sum_abs_sub_iterate_periodicStep_le_of_box {N : ℕ} [NeZero N] {φPlus φMinus : ℤ → ℤ}
    {qMin qMax : ℤ} (hbox : IsBoxMonotoneStep φPlus φMinus qMin qMax) (n : ℕ)
    {q₁ q₂ : ZMod N → ℤ} (hq₁ : ∀ i, q₁ i ∈ Set.Icc qMin qMax)
    (hq₂ : ∀ i, q₂ i ∈ Set.Icc qMin qMax) :
    ∑ i : ZMod N, |(periodicStep φPlus φMinus)^[n] q₁ i -
        (periodicStep φPlus φMinus)^[n] q₂ i| ≤
      ∑ i : ZMod N, |q₁ i - q₂ i| := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (sum_abs_sub_periodicStep_le_of_box hbox
      (mem_Icc_iterate_periodicStep hbox hq₁ n)
      (mem_Icc_iterate_periodicStep hbox hq₂ n)).trans ih

/-- Multi-step Crandall–Tartar exact integer `ℓ¹`-contraction on `ZMod N` (`[NeZero N]`) for
globally monotone `intStep φPlus φMinus`. -/
theorem sum_abs_sub_iterate_periodicStep_le {N : ℕ} [NeZero N] {φPlus φMinus : ℤ → ℤ}
    (hmono : Monotone (intStep φPlus φMinus)) (n : ℕ) (q₁ q₂ : ZMod N → ℤ) :
    ∑ i : ZMod N, |(periodicStep φPlus φMinus)^[n] q₁ i -
        (periodicStep φPlus φMinus)^[n] q₂ i| ≤
      ∑ i : ZMod N, |q₁ i - q₂ i| := by
  have hp := monotone_periodicStep_of_monotone_intStep (N := N) hmono
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    let u₁ := (periodicStep φPlus φMinus)^[n] q₁
    let u₂ := (periodicStep φPlus φMinus)^[n] q₂
    exact (sum_abs_sub_periodicStep_le_aux (q₁ := u₁) (q₂ := u₂)
      (hp (a := u₁) (b := fun i ↦ max (u₁ i) (u₂ i)) fun _ ↦ le_max_left _ _)
      (hp (a := u₂) (b := fun i ↦ max (u₁ i) (u₂ i)) fun _ ↦ le_max_right _ _)
      (hp (a := fun i ↦ min (u₁ i) (u₂ i)) (b := u₁) fun _ ↦ min_le_left _ _)
      (hp (a := fun i ↦ min (u₁ i) (u₂ i)) (b := u₂) fun _ ↦ min_le_right _ _)).trans ih

private lemma sum_Icc_abs_sub_intStep_le_aux {φPlus φMinus : ℤ → ℤ} {a b : ℤ} (hab : a ≤ b)
    {q₁ q₂ : ℤ → ℤ} (hagree : ∀ j ∉ Finset.Icc a b, q₁ j = q₂ j)
    (h1S : intStep φPlus φMinus q₁ ≤ intStep φPlus φMinus (fun i ↦ max (q₁ i) (q₂ i)))
    (h2S : intStep φPlus φMinus q₂ ≤ intStep φPlus φMinus (fun i ↦ max (q₁ i) (q₂ i)))
    (hI1 : intStep φPlus φMinus (fun i ↦ min (q₁ i) (q₂ i)) ≤ intStep φPlus φMinus q₁)
    (hI2 : intStep φPlus φMinus (fun i ↦ min (q₁ i) (q₂ i)) ≤ intStep φPlus φMinus q₂) :
    ∑ i ∈ Finset.Icc (a - 1) (b + 1), |intStep φPlus φMinus q₁ i - intStep φPlus φMinus q₂ i| ≤
      ∑ i ∈ Finset.Icc a b, |q₁ i - q₂ i| := by
  let qSup : ℤ → ℤ := fun i ↦ max (q₁ i) (q₂ i)
  let qInf : ℤ → ℤ := fun i ↦ min (q₁ i) (q₂ i)
  have hpt : ∀ i : ℤ, |intStep φPlus φMinus q₁ i - intStep φPlus φMinus q₂ i| ≤
      intStep φPlus φMinus qSup i - intStep φPlus φMinus qInf i := fun i ↦ by
    rw [abs_sub_eq_max_sub_min]; exact sub_le_sub (max_le (h1S i) (h2S i)) (le_min (hI1 i) (hI2 i))
  have hsup_eq_inf : ∀ j ∉ Finset.Icc a b, qSup j = qInf j := fun j hj ↦ by
    dsimp only [qSup, qInf]; rw [hagree j hj]; simp
  have hab1 : a - 1 ≤ b + 1 := by omega
  have hF_right : intSplitTransfer φPlus φMinus qSup (b + 1) =
      intSplitTransfer φPlus φMinus qInf (b + 1) := by
    rw [intSplitTransfer_apply, intSplitTransfer_apply,
      hsup_eq_inf (b + 1) (by rw [Finset.mem_Icc]; omega),
      hsup_eq_inf (b + 1 + 1) (by rw [Finset.mem_Icc]; omega)]
  have hF_left : intSplitTransfer φPlus φMinus qSup (a - 1 - 1) =
      intSplitTransfer φPlus φMinus qInf (a - 1 - 1) := by
    rw [intSplitTransfer_apply, intSplitTransfer_apply,
      hsup_eq_inf (a - 1 - 1) (by rw [Finset.mem_Icc]; omega),
      hsup_eq_inf (a - 1 - 1 + 1) (by rw [Finset.mem_Icc]; omega)]
  have hsub : Finset.Icc a b ⊆ Finset.Icc (a - 1) (b + 1) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj ⊢; omega
  calc ∑ i ∈ Finset.Icc (a - 1) (b + 1), |intStep φPlus φMinus q₁ i - intStep φPlus φMinus q₂ i|
      ≤ ∑ i ∈ Finset.Icc (a - 1) (b + 1),
          (intStep φPlus φMinus qSup i - intStep φPlus φMinus qInf i) :=
        Finset.sum_le_sum fun i _ ↦ hpt i
    _ = (∑ i ∈ Finset.Icc (a - 1) (b + 1), intStep φPlus φMinus qSup i) -
          (∑ i ∈ Finset.Icc (a - 1) (b + 1), intStep φPlus φMinus qInf i) := by
        rw [Finset.sum_sub_distrib]
    _ = (∑ i ∈ Finset.Icc (a - 1) (b + 1), qSup i) -
          (∑ i ∈ Finset.Icc (a - 1) (b + 1), qInf i) := by
        rw [intStep_def, intStep_def, sum_Icc_intUpdate _ qSup hab1,
          sum_Icc_intUpdate _ qInf hab1, hF_right, hF_left]; ring
    _ = ∑ i ∈ Finset.Icc (a - 1) (b + 1), (qSup i - qInf i) := by rw [Finset.sum_sub_distrib]
    _ = ∑ i ∈ Finset.Icc a b, |q₁ i - q₂ i| := by
        rw [← Finset.sum_subset hsub fun j _ hj ↦ by rw [hsup_eq_inf j hj, sub_self]]
        exact Finset.sum_congr rfl fun i _ ↦ (abs_sub_eq_max_sub_min (q₁ i) (q₂ i)).symm

private lemma sum_Icc_expand_outside {φPlus φMinus : ℤ → ℤ} (n : ℕ) {a b : ℤ}
    {q₁ q₂ : ℤ → ℤ} (hagree : ∀ j ∉ Finset.Icc a b, q₁ j = q₂ j)
    (hcone : ∑ i ∈ Finset.Icc (a - (n : ℤ)) (b + (n : ℤ)),
        |(intStep φPlus φMinus)^[n] q₁ i - (intStep φPlus φMinus)^[n] q₂ i| ≤
      ∑ i ∈ Finset.Icc a b, |q₁ i - q₂ i|) :
    ∑ i ∈ Finset.Icc (a - n - 1) (b + n + 1),
        |(intStep φPlus φMinus)^[n] q₁ i - (intStep φPlus φMinus)^[n] q₂ i| ≤
      ∑ i ∈ Finset.Icc a b, |q₁ i - q₂ i| := by
  have hsub : Finset.Icc (a - (n : ℤ)) (b + (n : ℤ)) ⊆
      Finset.Icc (a - (n : ℤ) - 1) (b + (n : ℤ) + 1) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj ⊢; omega
  have hout : ∀ j ∉ Finset.Icc (a - (n : ℤ)) (b + (n : ℤ)),
      |(intStep φPlus φMinus)^[n] q₁ j - (intStep φPlus φMinus)^[n] q₂ j| = 0 := fun j hj ↦ by
    rw [iterate_intStep_eq_of_eq_outside_Icc φPlus φMinus n hagree j hj, sub_self, abs_zero]
  rwa [← Finset.sum_subset hsub fun j _ hj ↦ hout j hj]

/-- Multi-step Crandall–Tartar exact integer `ℓ¹`-contraction on `ℤ` for states agreeing outside
`Finset.Icc a b` (`a ≤ b`) under `IsBoxMonotoneStep`. -/
theorem sum_Icc_abs_sub_iterate_intStep_le_of_box {φPlus φMinus : ℤ → ℤ} {qMin qMax : ℤ}
    (hbox : IsBoxMonotoneStep φPlus φMinus qMin qMax) (n : ℕ) {a b : ℤ} (hab : a ≤ b)
    {q₁ q₂ : ℤ → ℤ} (hq₁ : ∀ i, q₁ i ∈ Set.Icc qMin qMax)
    (hq₂ : ∀ i, q₂ i ∈ Set.Icc qMin qMax) (hagree : ∀ j ∉ Finset.Icc a b, q₁ j = q₂ j) :
    ∑ i ∈ Finset.Icc (a - n - 1) (b + n + 1),
        |(intStep φPlus φMinus)^[n] q₁ i - (intStep φPlus φMinus)^[n] q₂ i| ≤
      ∑ i ∈ Finset.Icc a b, |q₁ i - q₂ i| := by
  refine sum_Icc_expand_outside n hagree ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mem_Icc_iterate_intStep hbox hq₁ n
    have h2 := mem_Icc_iterate_intStep hbox hq₂ n
    have hSup : ∀ i, max ((intStep φPlus φMinus)^[n] q₁ i)
        ((intStep φPlus φMinus)^[n] q₂ i) ∈ Set.Icc qMin qMax := fun i ↦
      ⟨le_max_of_le_left (h1 i).1, max_le (h1 i).2 (h2 i).2⟩
    have hInf : ∀ i, min ((intStep φPlus φMinus)^[n] q₁ i)
        ((intStep φPlus φMinus)^[n] q₂ i) ∈ Set.Icc qMin qMax := fun i ↦
      ⟨le_min (h1 i).1 (h2 i).1, min_le_of_left_le (h1 i).2⟩
    have hstep := sum_Icc_abs_sub_intStep_le_aux (by omega : a - (n : ℤ) ≤ b + (n : ℤ))
      (iterate_intStep_eq_of_eq_outside_Icc φPlus φMinus n hagree)
      (hbox h1 hSup (fun _ ↦ le_max_left _ _)) (hbox h2 hSup (fun _ ↦ le_max_right _ _))
      (hbox hInf h1 (fun _ ↦ min_le_left _ _)) (hbox hInf h2 (fun _ ↦ min_le_right _ _))
    rw [show a - ((n + 1 : ℕ) : ℤ) = a - (n : ℤ) - 1 by push_cast; ring,
      show b + ((n + 1 : ℕ) : ℤ) = b + (n : ℤ) + 1 by push_cast; ring,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hstep.trans ih

/-- Multi-step Crandall–Tartar exact integer `ℓ¹`-contraction on `ℤ` for globally monotone
`intStep φPlus φMinus` and states agreeing outside `Finset.Icc a b` (`a ≤ b`). -/
theorem sum_Icc_abs_sub_iterate_intStep_le {φPlus φMinus : ℤ → ℤ}
    (hmono : Monotone (intStep φPlus φMinus)) (n : ℕ) {a b : ℤ} (hab : a ≤ b)
    {q₁ q₂ : ℤ → ℤ} (hagree : ∀ j ∉ Finset.Icc a b, q₁ j = q₂ j) :
    ∑ i ∈ Finset.Icc (a - n - 1) (b + n + 1),
        |(intStep φPlus φMinus)^[n] q₁ i - (intStep φPlus φMinus)^[n] q₂ i| ≤
      ∑ i ∈ Finset.Icc a b, |q₁ i - q₂ i| := by
  refine sum_Icc_expand_outside n hagree ?_
  induction n with
  | zero => simp
  | succ n ih =>
    let u₁ := (intStep φPlus φMinus)^[n] q₁
    let u₂ := (intStep φPlus φMinus)^[n] q₂
    have hstep := sum_Icc_abs_sub_intStep_le_aux (q₁ := u₁) (q₂ := u₂)
      (by omega : a - (n : ℤ) ≤ b + (n : ℤ))
      (iterate_intStep_eq_of_eq_outside_Icc φPlus φMinus n hagree)
      (hmono (a := u₁) (b := fun i ↦ max (u₁ i) (u₂ i)) fun _ ↦ le_max_left _ _)
      (hmono (a := u₂) (b := fun i ↦ max (u₁ i) (u₂ i)) fun _ ↦ le_max_right _ _)
      (hmono (a := fun i ↦ min (u₁ i) (u₂ i)) (b := u₁) fun _ ↦ min_le_left _ _)
      (hmono (a := fun i ↦ min (u₁ i) (u₂ i)) (b := u₂) fun _ ↦ min_le_right _ _)
    rw [show a - ((n + 1 : ℕ) : ℤ) = a - (n : ℤ) - 1 by push_cast; ring,
      show b + ((n + 1 : ℕ) : ℤ) = b + (n : ℤ) + 1 by push_cast; ring,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hstep.trans ih

/-- Total variation `TV(q) = ∑ i : ZMod N, |q (i + 1) - q i|` of a periodic integer state on
`ZMod N` (`[NeZero N]`) in exact `ℤ` arithmetic. -/
def periodicTV {N : ℕ} [NeZero N] (q : ZMod N → ℤ) : ℤ := ∑ i : ZMod N, |q (i + 1) - q i|

theorem periodicTV_def {N : ℕ} [NeZero N] (q : ZMod N → ℤ) :
    periodicTV q = ∑ i : ZMod N, |q (i + 1) - q i| := rfl

/-- Nonnegativity `0 ≤ periodicTV q` of the periodic integer total variation on `ZMod N`. -/
theorem periodicTV_nonneg {N : ℕ} [NeZero N] (q : ZMod N → ℤ) : 0 ≤ periodicTV q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Constant periodic states have zero total variation. -/
@[simp]
theorem periodicTV_const {N : ℕ} [NeZero N] (c : ℤ) :
    periodicTV (fun _ : ZMod N ↦ c) = 0 := by simp [periodicTV_def]

/-- Translation equivariance of `periodicStep` with respect to lattice shifts `j ↦ q (j + 1)` on
`ZMod N`. -/
theorem periodicStep_shift {N : ℕ} (φPlus φMinus : ℤ → ℤ) (q : ZMod N → ℤ) (i : ZMod N) :
    periodicStep φPlus φMinus (fun j ↦ q (j + 1)) i = periodicStep φPlus φMinus q (i + 1) := by
  rw [periodicStep_apply, periodicStep_apply, sub_add_cancel, add_sub_cancel_right]

/-- Multi-step lattice shift equivariance of `(periodicStep φPlus φMinus)^[n]` on `ZMod N`. -/
theorem iterate_periodicStep_shift {N : ℕ} (φPlus φMinus : ℤ → ℤ) (n : ℕ) (q : ZMod N → ℤ)
    (i : ZMod N) :
    (periodicStep φPlus φMinus)^[n] (fun j ↦ q (j + 1)) i =
      (periodicStep φPlus φMinus)^[n] q (i + 1) := by
  induction n generalizing q i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show periodicStep φPlus φMinus (fun j ↦ q (j + 1)) =
        fun j ↦ periodicStep φPlus φMinus q (j + 1) from
        funext (periodicStep_shift φPlus φMinus q), ih]

/-- **Total-Variation-Diminishing (TVD)** property in exact `ℤ` arithmetic on `ZMod N`
(`[NeZero N]`) under `IsBoxMonotoneStep`. -/
theorem periodicTV_iterate_periodicStep_le_of_box {N : ℕ} [NeZero N] {φPlus φMinus : ℤ → ℤ}
    {qMin qMax : ℤ} (hbox : IsBoxMonotoneStep φPlus φMinus qMin qMax) (n : ℕ)
    {q : ZMod N → ℤ} (hq : ∀ i, q i ∈ Set.Icc qMin qMax) :
    periodicTV ((periodicStep φPlus φMinus)^[n] q) ≤ periodicTV q := by
  rw [periodicTV_def, periodicTV_def]; simp_rw [← iterate_periodicStep_shift]
  exact sum_abs_sub_iterate_periodicStep_le_of_box hbox n (fun i ↦ hq (i + 1)) hq

/-- **Total-Variation-Diminishing (TVD)** property in exact `ℤ` arithmetic on `ZMod N`
(`[NeZero N]`) for globally monotone `intStep φPlus φMinus`. -/
theorem periodicTV_iterate_periodicStep_le {N : ℕ} [NeZero N] {φPlus φMinus : ℤ → ℤ}
    (hmono : Monotone (intStep φPlus φMinus)) (n : ℕ) (q : ZMod N → ℤ) :
    periodicTV ((periodicStep φPlus φMinus)^[n] q) ≤ periodicTV q := by
  rw [periodicTV_def, periodicTV_def]; simp_rw [← iterate_periodicStep_shift]
  exact sum_abs_sub_iterate_periodicStep_le hmono n (fun j ↦ q (j + 1)) q

/-- Exact integer Kružkov numerical entropy transfer at interface `i + 1/2` on `ℤ` for level
`k : ℤ`. -/
def intKruzkovEntropyTransfer (φPlus φMinus : ℤ → ℤ) (k : ℤ) (q : ℤ → ℤ) (i : ℤ) : ℤ :=
  intSplitTransfer φPlus φMinus (fun j ↦ max (q j) k) i -
    intSplitTransfer φPlus φMinus (fun j ↦ min (q j) k) i

/-- Exact integer Kružkov numerical entropy transfer at interface `i + 1/2` on `ZMod N` for level
`k : ℤ`. -/
def periodicKruzkovEntropyTransfer {N : ℕ} (φPlus φMinus : ℤ → ℤ) (k : ℤ)
    (q : ZMod N → ℤ) (i : ZMod N) : ℤ :=
  periodicSplitTransfer φPlus φMinus (fun j ↦ max (q j) k) i -
    periodicSplitTransfer φPlus φMinus (fun j ↦ min (q j) k) i

theorem intKruzkovEntropyTransfer_def (φPlus φMinus : ℤ → ℤ) (k : ℤ) (q : ℤ → ℤ) (i : ℤ) :
    intKruzkovEntropyTransfer φPlus φMinus k q i =
      intSplitTransfer φPlus φMinus (fun j ↦ max (q j) k) i -
        intSplitTransfer φPlus φMinus (fun j ↦ min (q j) k) i := rfl

theorem periodicKruzkovEntropyTransfer_def {N : ℕ} (φPlus φMinus : ℤ → ℤ) (k : ℤ)
    (q : ZMod N → ℤ) (i : ZMod N) :
    periodicKruzkovEntropyTransfer φPlus φMinus k q i =
      periodicSplitTransfer φPlus φMinus (fun j ↦ max (q j) k) i -
        periodicSplitTransfer φPlus φMinus (fun j ↦ min (q j) k) i := rfl

private lemma int_kruzkov_cell_entropy_ineq_aux {φPlus φMinus : ℤ → ℤ} (k : ℤ) {q : ℤ → ℤ}
    (hqSup : intStep φPlus φMinus q ≤ intStep φPlus φMinus (fun j ↦ max (q j) k))
    (hkSup : intStep φPlus φMinus (fun _ ↦ k) ≤ intStep φPlus φMinus (fun j ↦ max (q j) k))
    (hInfq : intStep φPlus φMinus (fun j ↦ min (q j) k) ≤ intStep φPlus φMinus q)
    (hInfk : intStep φPlus φMinus (fun j ↦ min (q j) k) ≤ intStep φPlus φMinus (fun _ ↦ k))
    (i : ℤ) :
    |intStep φPlus φMinus q i - k| +
        (intKruzkovEntropyTransfer φPlus φMinus k q i -
          intKruzkovEntropyTransfer φPlus φMinus k q (i - 1)) ≤
      |q i - k| := by
  let qSup : ℤ → ℤ := fun j ↦ max (q j) k
  let qInf : ℤ → ℤ := fun j ↦ min (q j) k
  have hk_fixed : intStep φPlus φMinus (fun _ ↦ k) i = k := congrFun (intStep_const _ _ k) i
  have hmax : max (intStep φPlus φMinus q i) k ≤ intStep φPlus φMinus qSup i :=
    max_le (hqSup i) (hk_fixed ▸ hkSup i)
  have hmin : intStep φPlus φMinus qInf i ≤ min (intStep φPlus φMinus q i) k :=
    le_min (hInfq i) (hk_fixed ▸ hInfk i)
  have hcell : |intStep φPlus φMinus q i - k| ≤
      intStep φPlus φMinus qSup i - intStep φPlus φMinus qInf i := by
    rw [abs_sub_eq_max_sub_min]; omega
  have hflux : intStep φPlus φMinus qSup i - intStep φPlus φMinus qInf i =
      (qSup i - qInf i) - (intKruzkovEntropyTransfer φPlus φMinus k q i -
        intKruzkovEntropyTransfer φPlus φMinus k q (i - 1)) := by
    rw [intStep_def, intStep_def, intUpdate_def, intUpdate_def,
      intKruzkovEntropyTransfer_def, intKruzkovEntropyTransfer_def]; ring
  have hqabs : qSup i - qInf i = |q i - k| := (abs_sub_eq_max_sub_min (q i) k).symm
  omega

/-- **Exact integer Kružkov cell-entropy inequality on `ℤ`** under `IsBoxMonotoneStep`. -/
theorem int_kruzkov_cell_entropy_ineq_of_box {φPlus φMinus : ℤ → ℤ} {qMin qMax k : ℤ}
    (hbox : IsBoxMonotoneStep φPlus φMinus qMin qMax) (hk : k ∈ Set.Icc qMin qMax)
    {q : ℤ → ℤ} (hq : ∀ j, q j ∈ Set.Icc qMin qMax) (i : ℤ) :
    |intStep φPlus φMinus q i - k| +
        (intKruzkovEntropyTransfer φPlus φMinus k q i -
          intKruzkovEntropyTransfer φPlus φMinus k q (i - 1)) ≤
      |q i - k| :=
  int_kruzkov_cell_entropy_ineq_aux k
    (hbox hq (fun j ↦ ⟨le_max_of_le_left (hq j).1, max_le (hq j).2 hk.2⟩)
      (fun _ ↦ le_max_left _ _))
    (hbox (fun _ ↦ hk) (fun j ↦ ⟨le_max_of_le_left (hq j).1, max_le (hq j).2 hk.2⟩)
      (fun _ ↦ le_max_right _ _))
    (hbox (fun j ↦ ⟨le_min (hq j).1 hk.1, min_le_of_left_le (hq j).2⟩) hq
      (fun _ ↦ min_le_left _ _))
    (hbox (fun j ↦ ⟨le_min (hq j).1 hk.1, min_le_of_left_le (hq j).2⟩) (fun _ ↦ hk)
      (fun _ ↦ min_le_right _ _)) i

/-- **Exact integer Kružkov cell-entropy inequality on `ℤ`** for globally monotone
`intStep φPlus φMinus`. -/
theorem int_kruzkov_cell_entropy_ineq {φPlus φMinus : ℤ → ℤ}
    (hmono : Monotone (intStep φPlus φMinus)) (k : ℤ) (q : ℤ → ℤ) (i : ℤ) :
    |intStep φPlus φMinus q i - k| +
        (intKruzkovEntropyTransfer φPlus φMinus k q i -
          intKruzkovEntropyTransfer φPlus φMinus k q (i - 1)) ≤
      |q i - k| :=
  int_kruzkov_cell_entropy_ineq_aux k
    (hmono (a := q) (b := fun j ↦ max (q j) k) fun _ ↦ le_max_left _ _)
    (hmono (a := fun _ ↦ k) (b := fun j ↦ max (q j) k) fun _ ↦ le_max_right _ _)
    (hmono (a := fun j ↦ min (q j) k) (b := q) fun _ ↦ min_le_left _ _)
    (hmono (a := fun j ↦ min (q j) k) (b := fun _ ↦ k) fun _ ↦ min_le_right _ _) i

/-- **Exact integer Kružkov cell-entropy inequality on `ZMod N`** under `IsBoxMonotoneStep`. -/
theorem periodic_kruzkov_cell_entropy_ineq_of_box {N : ℕ} {φPlus φMinus : ℤ → ℤ}
    {qMin qMax k : ℤ} (hbox : IsBoxMonotoneStep φPlus φMinus qMin qMax)
    (hk : k ∈ Set.Icc qMin qMax) {q : ZMod N → ℤ} (hq : ∀ j, q j ∈ Set.Icc qMin qMax)
    (i : ZMod N) :
    |periodicStep φPlus φMinus q i - k| +
        (periodicKruzkovEntropyTransfer φPlus φMinus k q i -
          periodicKruzkovEntropyTransfer φPlus φMinus k q (i - 1)) ≤
      |q i - k| := by
  obtain ⟨j, rfl⟩ := zmod_intCast_surjective N i
  have hcell := int_kruzkov_cell_entropy_ineq_of_box hbox hk (fun m ↦ hq (m : ZMod N)) j
  have hstep : intStep φPlus φMinus (fun m : ℤ ↦ q (m : ZMod N)) j =
      periodicStep φPlus φMinus q (j : ZMod N) := intStep_comp_intCast φPlus φMinus q j
  have htr1 : intKruzkovEntropyTransfer φPlus φMinus k (fun m ↦ q (m : ZMod N)) j =
      periodicKruzkovEntropyTransfer φPlus φMinus k q (j : ZMod N) := by
    simp [intKruzkovEntropyTransfer_def, periodicKruzkovEntropyTransfer_def, Int.cast_one]
  have htr0 : intKruzkovEntropyTransfer φPlus φMinus k (fun m ↦ q (m : ZMod N)) (j - 1) =
      periodicKruzkovEntropyTransfer φPlus φMinus k q ((j : ZMod N) - 1) := by
    simp [intKruzkovEntropyTransfer_def, periodicKruzkovEntropyTransfer_def, Int.cast_sub,
      Int.cast_one]
  rwa [hstep, htr1, htr0] at hcell

/-- Global periodic Kružkov entropy dissipation over `ZMod N` (`[NeZero N]`) under
`IsBoxMonotoneStep`. -/
theorem sum_abs_sub_const_iterate_periodicStep_le_of_box {N : ℕ} [NeZero N]
    {φPlus φMinus : ℤ → ℤ} {qMin qMax k : ℤ} (hbox : IsBoxMonotoneStep φPlus φMinus qMin qMax)
    (hk : k ∈ Set.Icc qMin qMax) (n : ℕ) {q : ZMod N → ℤ} (hq : ∀ j, q j ∈ Set.Icc qMin qMax) :
    ∑ i : ZMod N, |(periodicStep φPlus φMinus)^[n] q i - k| ≤ ∑ i : ZMod N, |q i - k| := by
  simpa [iterate_periodicStep_const φPlus φMinus n k] using
    sum_abs_sub_iterate_periodicStep_le_of_box hbox n hq (fun _ ↦ hk)

/-- Global periodic Kružkov entropy dissipation over `ZMod N` (`[NeZero N]`) for globally
monotone `intStep φPlus φMinus`. -/
theorem sum_abs_sub_const_iterate_periodicStep_le {N : ℕ} [NeZero N] {φPlus φMinus : ℤ → ℤ}
    (hmono : Monotone (intStep φPlus φMinus)) (k : ℤ) (n : ℕ) (q : ZMod N → ℤ) :
    ∑ i : ZMod N, |(periodicStep φPlus φMinus)^[n] q i - k| ≤ ∑ i : ZMod N, |q i - k| := by
  simpa [iterate_periodicStep_const φPlus φMinus n k] using
    sum_abs_sub_iterate_periodicStep_le hmono n q (fun _ ↦ k)

end CrandallTartarAndEntropy

/-! ### 3. Inviscid Burgers Shock Midpoint Preservation & Hopf–Lax Sampling Incompatibility -/

section BurgersShockStructure

/-- Upwind positive split flux `f^+(u) = max u 0 ^ 2 / 2` for inviscid Burgers' equation. -/
noncomputable def burgersSplitPlus (u : ℝ) : ℝ := max u 0 ^ 2 / 2

/-- Upwind negative split flux `f^-(u) = min u 0 ^ 2 / 2` for inviscid Burgers' equation. -/
noncomputable def burgersSplitMinus (u : ℝ) : ℝ := min u 0 ^ 2 / 2

theorem burgersSplitPlus_def (u : ℝ) : burgersSplitPlus u = max u 0 ^ 2 / 2 := rfl

theorem burgersSplitMinus_def (u : ℝ) : burgersSplitMinus u = min u 0 ^ 2 / 2 := rfl

@[simp, grind =]
theorem burgersSplitPlus_of_nonpos {u : ℝ} (hu : u ≤ 0) : burgersSplitPlus u = 0 := by
  simp [burgersSplitPlus_def, hu]

@[simp, grind =]
theorem burgersSplitPlus_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    burgersSplitPlus u = u ^ 2 / 2 := by simp [burgersSplitPlus_def, hu]

@[simp, grind =]
theorem burgersSplitMinus_of_nonneg {u : ℝ} (hu : 0 ≤ u) : burgersSplitMinus u = 0 := by
  simp [burgersSplitMinus_def, hu]

@[simp, grind =]
theorem burgersSplitMinus_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    burgersSplitMinus u = u ^ 2 / 2 := by simp [burgersSplitMinus_def, hu]

/-- Exact flux-splitting identity `burgersSplitPlus u + burgersSplitMinus u = burgersFlux u`. -/
theorem burgersSplitPlus_add_burgersSplitMinus (u : ℝ) :
    burgersSplitPlus u + burgersSplitMinus u = TauCeti.PDE.burgersFlux u := by
  rw [TauCeti.PDE.burgersFlux_apply]; rcases le_total u 0 with hu | hu <;> simp [hu] <;> ring

/-- Symmetry `burgersSplitMinus (-u) = burgersSplitPlus u` of the Burgers upwind splitting. -/
theorem burgersSplitMinus_neg (u : ℝ) : burgersSplitMinus (-u) = burgersSplitPlus u := by
  rcases le_total u 0 with hu | hu
  · simp [hu, neg_nonneg.mpr hu]
  · simp [hu, neg_nonpos.mpr hu]

/-- `burgersSplitPlus` is monotone nondecreasing on `ℝ`. -/
theorem monotone_burgersSplitPlus : Monotone burgersSplitPlus := fun a b hab ↦ by
  rw [burgersSplitPlus_def, burgersSplitPlus_def]
  have h1 : 0 ≤ max a 0 := le_max_right a 0
  have h2 : max a 0 ≤ max b 0 := max_le_max_right 0 hab
  nlinarith

/-- `burgersSplitMinus` is antitone (nonincreasing) on `ℝ`. -/
theorem antitone_burgersSplitMinus : Antitone burgersSplitMinus := fun a b hab ↦ by
  rw [← neg_neg a, ← neg_neg b, burgersSplitMinus_neg, burgersSplitMinus_neg]
  exact monotone_burgersSplitPlus (neg_le_neg hab)

/-- Exact Burgers quantized split-transfer reflection symmetry. -/
theorem quantizedSplitTransfer_burgersSplitMinus_neg (dt dx δ : ℝ) (q : ℤ) :
    quantizedSplitTransfer dt dx δ burgersSplitMinus (-q) =
      quantizedSplitTransfer dt dx δ burgersSplitPlus q := by
  rw [quantizedSplitTransfer_def, quantizedSplitTransfer_def, Int.cast_neg, mul_neg,
    burgersSplitMinus_neg]

/-- Exact box monotonicity of quantized Burgers FQNM on `Set.Icc (-Q) Q` (`0 ≤ Q : ℤ`) under the
Burgers CFL condition `(dt / dx) * (δ * (Q : ℝ)) ≤ 1`. -/
theorem isBoxMonotoneStep_burgers_fqnm {dt dx δ : ℝ} {Q : ℤ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hcfl : (dt / dx) * (δ * (Q : ℝ)) ≤ 1) :
    IsBoxMonotoneStep (quantizedSplitTransfer dt dx δ burgersSplitPlus)
      (quantizedSplitTransfer dt dx δ burgersSplitMinus) (-Q) Q := by
  have hdq_le0 : ∀ m : ℤ, m ≤ 0 → dequantize δ m ≤ 0 := fun m hm ↦ by
    rw [dequantize_def]; exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast hm)
  have hdq_ge0 : ∀ m : ℤ, 0 ≤ m → 0 ≤ dequantize δ m := fun m hm ↦ by
    rw [dequantize_def]; exact mul_nonneg hδ.le (by exact_mod_cast hm)
  refine isBoxMonotoneStep_quantizedSplitTransfer_upwind (qSonic := 0) hdx hdt hδ (by omega)
    (monotone_burgersSplitPlus.monotoneOn _) (antitone_burgersSplitMinus.antitoneOn _)
    (fun q _ hlt ↦ by rw [burgersSplitPlus_of_nonpos (hdq_le0 _ (by omega)),
      burgersSplitPlus_of_nonpos (hdq_le0 _ (by omega))])
    (fun q _ hge ↦ by rw [burgersSplitMinus_of_nonneg (hdq_ge0 _ (by omega)),
      burgersSplitMinus_of_nonneg (hdq_ge0 _ hge)])
    (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · rw [Set.mem_Icc] at hq
    rcases le_or_gt (q + 1) 0 with hneg | hpos
    · rw [burgersSplitPlus_of_nonpos (hdq_le0 _ hneg),
        burgersSplitPlus_of_nonpos (hdq_le0 _ (by omega)), sub_self, zero_div, mul_zero]
      exact zero_le_one
    · rw [burgersSplitPlus_of_nonneg (hdq_ge0 _ (by omega)),
        burgersSplitPlus_of_nonneg (hdq_ge0 _ (by omega)), dequantize_def, dequantize_def]
      have havg : (δ * (q : ℝ) + δ * ((q + 1 : ℤ) : ℝ)) / 2 ≤ δ * (Q : ℝ) := by
        have hqQr : ((2 * q + 1 : ℤ) : ℝ) ≤ ((2 * Q : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
        push_cast at hqQr ⊢; nlinarith [hδ.le]
      have hid : (dt / dx) * (((δ * ((q + 1 : ℤ) : ℝ)) ^ 2 / 2 - (δ * (q : ℝ)) ^ 2 / 2) / δ) =
          (dt / dx) * ((δ * (q : ℝ) + δ * ((q + 1 : ℤ) : ℝ)) / 2) := by
        push_cast; field_simp [hδ.ne']; ring
      rw [hid]; exact (mul_le_mul_of_nonneg_left havg (div_nonneg hdt hdx.le)).trans hcfl
  · rw [Set.mem_Icc] at hq
    rcases le_or_gt 0 q with hpos | hneg
    · rw [burgersSplitMinus_of_nonneg (hdq_ge0 _ hpos),
        burgersSplitMinus_of_nonneg (hdq_ge0 _ (by omega)), sub_self, zero_div, mul_zero]
      exact zero_le_one
    · rw [burgersSplitMinus_of_nonpos (hdq_le0 _ hneg.le),
        burgersSplitMinus_of_nonpos (hdq_le0 _ (by omega)), dequantize_def, dequantize_def]
      have havg : (-(δ * (q : ℝ)) + -(δ * ((q + 1 : ℤ) : ℝ))) / 2 ≤ δ * (Q : ℝ) := by
        have hqQr : ((-(2 * q + 1 : ℤ) : ℤ) : ℝ) ≤ ((2 * Q : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
        push_cast at hqQr ⊢; nlinarith [hδ.le]
      have hid : (dt / dx) * (((δ * (q : ℝ)) ^ 2 / 2 - (δ * ((q + 1 : ℤ) : ℝ)) ^ 2 / 2) / δ) =
          (dt / dx) * ((-(δ * (q : ℝ)) + -(δ * ((q + 1 : ℤ) : ℝ))) / 2) := by
        push_cast; field_simp [hδ.ne']; ring
      rw [hid]; exact (mul_le_mul_of_nonneg_left havg (div_nonneg hdt hdx.le)).trans hcfl

/-- Exact discrete solution predicate on `ℤ`: `qSeq (n + 1) i = intStep φPlus φMinus (qSeq n) i`
for every step `n : ℕ` and cell `i : ℤ`. -/
def IsExactDiscreteSolution (φPlus φMinus : ℤ → ℤ) (qSeq : ℕ → ℤ → ℤ) : Prop :=
  ∀ n i, qSeq (n + 1) i = intStep φPlus φMinus (qSeq n) i

theorem isExactDiscreteSolution_def (φPlus φMinus : ℤ → ℤ) (qSeq : ℕ → ℤ → ℤ) :
    IsExactDiscreteSolution φPlus φMinus qSeq =
      ∀ n i, qSeq (n + 1) i = intStep φPlus φMinus (qSeq n) i := rfl

@[simp, grind =]
theorem isExactDiscreteSolution_iff (φPlus φMinus : ℤ → ℤ) (qSeq : ℕ → ℤ → ℤ) :
    IsExactDiscreteSolution φPlus φMinus qSeq ↔
      ∀ n i, qSeq (n + 1) i = intStep φPlus φMinus (qSeq n) i := Iff.rfl

/-- Sharp two-valued Burgers shock profile `(..., Q, Q, -Q, -Q, ...)` jumping across `i₀ + 1/2`. -/
def burgersSharpShock (i₀ Q : ℤ) (i : ℤ) : ℤ := if i ≤ i₀ then Q else -Q

/-- Symmetric midpoint-preserving Burgers shock profile `(..., Q, Q, 0, -Q, -Q, ...)` with an
exact zero midpoint cell at `i₀`. -/
def burgersMidpointShock (i₀ Q : ℤ) (i : ℤ) : ℤ :=
  if i < i₀ then Q else if i = i₀ then 0 else -Q

/-- Three-zone Burgers shock profile with an intermediate transition value `qMid` at cell `i₀`. -/
def burgersIntermediateShock (i₀ Q qMid : ℤ) (i : ℤ) : ℤ :=
  if i < i₀ then Q else if i = i₀ then qMid else -Q

/-- Expansive (entropy-violating) Burgers jump `(..., -Q, -Q, Q, Q, ...)` across `i₀ + 1/2`. -/
def burgersReverseJump (i₀ Q : ℤ) (i : ℤ) : ℤ := if i ≤ i₀ then -Q else Q

theorem burgersSharpShock_def (i₀ Q : ℤ) :
    burgersSharpShock i₀ Q = fun i ↦ if i ≤ i₀ then Q else -Q := rfl

@[simp, grind =]
theorem burgersSharpShock_apply (i₀ Q i : ℤ) :
    burgersSharpShock i₀ Q i = if i ≤ i₀ then Q else -Q := rfl

theorem burgersMidpointShock_def (i₀ Q : ℤ) :
    burgersMidpointShock i₀ Q = fun i ↦ if i < i₀ then Q else if i = i₀ then 0 else -Q := rfl

@[simp, grind =]
theorem burgersMidpointShock_apply (i₀ Q i : ℤ) :
    burgersMidpointShock i₀ Q i = if i < i₀ then Q else if i = i₀ then 0 else -Q := rfl

theorem burgersIntermediateShock_def (i₀ Q qMid : ℤ) :
    burgersIntermediateShock i₀ Q qMid =
      fun i ↦ if i < i₀ then Q else if i = i₀ then qMid else -Q := rfl

@[simp, grind =]
theorem burgersIntermediateShock_apply (i₀ Q qMid i : ℤ) :
    burgersIntermediateShock i₀ Q qMid i =
      if i < i₀ then Q else if i = i₀ then qMid else -Q := rfl

theorem burgersReverseJump_def (i₀ Q : ℤ) :
    burgersReverseJump i₀ Q = fun i ↦ if i ≤ i₀ then -Q else Q := rfl

@[simp, grind =]
theorem burgersReverseJump_apply (i₀ Q i : ℤ) :
    burgersReverseJump i₀ Q i = if i ≤ i₀ then -Q else Q := rfl

@[simp, grind =]
theorem burgersIntermediateShock_zero (i₀ Q : ℤ) :
    burgersIntermediateShock i₀ Q 0 = burgersMidpointShock i₀ Q := rfl

@[simp, grind =]
theorem burgersIntermediateShock_self (i₀ Q : ℤ) :
    burgersIntermediateShock i₀ Q Q = burgersSharpShock i₀ Q := by
  ext i; simp only [burgersIntermediateShock_apply, burgersSharpShock_apply]; split_ifs <;> omega

private lemma quantizedSplitTransfer_burgersSplitPlus_of_nonpos {dt dx : ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    {q : ℤ} (hq : q ≤ 0) :
    quantizedSplitTransfer dt dx δ burgersSplitPlus q = 0 := by
  have hle : δ * (q : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ (by exact_mod_cast hq)
  rw [quantizedSplitTransfer_def, burgersSplitPlus_of_nonpos hle, zero_div, mul_zero, round_zero]

private lemma quantizedSplitTransfer_burgersSplitMinus_of_nonneg {dt dx : ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    {q : ℤ} (hq : 0 ≤ q) :
    quantizedSplitTransfer dt dx δ burgersSplitMinus q = 0 := by
  have hge : 0 ≤ δ * (q : ℝ) := mul_nonneg hδ (by exact_mod_cast hq)
  rw [quantizedSplitTransfer_def, burgersSplitMinus_of_nonneg hge, zero_div, mul_zero, round_zero]

/-- **Intermediate-state consistency characterization** for Burgers shock transitions: for
`0 ≤ Q : ℤ` and `0 ≤ δ`, the quantized Burgers FQNM step leaves `burgersIntermediateShock i₀ Q qMid`
invariant if and only if both split transfers vanish at the intermediate cell state `qMid`. -/
theorem fqnmIntStep_burgersIntermediateShock_eq_iff {dt dx δ : ℝ} (hδ : 0 ≤ δ)
    {i₀ Q qMid : ℤ} (hQ : 0 ≤ Q) :
    fqnmIntStep dt dx δ burgersSplitPlus burgersSplitMinus (burgersIntermediateShock i₀ Q qMid) =
        burgersIntermediateShock i₀ Q qMid ↔
      quantizedSplitTransfer dt dx δ burgersSplitPlus qMid = 0 ∧
        quantizedSplitTransfer dt dx δ burgersSplitMinus qMid = 0 := by
  let φP := quantizedSplitTransfer dt dx δ burgersSplitPlus
  let φM := quantizedSplitTransfer dt dx δ burgersSplitMinus
  let q := burgersIntermediateShock i₀ Q qMid
  have hM_Q : φM Q = 0 := quantizedSplitTransfer_burgersSplitMinus_of_nonneg hδ hQ
  have hP_negQ : φP (-Q) = 0 := quantizedSplitTransfer_burgersSplitPlus_of_nonpos hδ (by omega)
  have hM_negQ : φM (-Q) = φP Q := quantizedSplitTransfer_burgersSplitMinus_neg dt dx δ Q
  have hval : ∀ i, fqnmIntStep dt dx δ burgersSplitPlus burgersSplitMinus q i =
      if i < i₀ - 1 then Q else if i = i₀ - 1 then Q - φM qMid else
      if i = i₀ then qMid - φP qMid + φM qMid else
      if i = i₀ + 1 then -Q + φP qMid else -Q := fun i ↦ by
    rw [fqnmIntStep_apply, intStep_apply]
    change q i - (φP (q i) + φM (q (i + 1)) - (φP (q (i - 1)) + φM (q i))) = _
    dsimp only [q, burgersIntermediateShock]; split_ifs <;> omega
  refine ⟨fun heq ↦ ?_, fun ⟨hP0, hM0⟩ ↦ ?_⟩
  · have hp := congr_fun heq (i₀ - 1)
    have hs := congr_fun heq (i₀ + 1)
    rw [hval] at hp hs
    simp only [burgersIntermediateShock_apply, show i₀ - 1 < i₀ by omega,
      show ¬(i₀ - 1 < i₀ - 1) by omega, ↓reduceIte, show ¬(i₀ + 1 < i₀ - 1) by omega,
      show ¬(i₀ + 1 < i₀) by omega, show i₀ + 1 ≠ i₀ - 1 by omega,
      show i₀ + 1 ≠ i₀ by omega] at hp hs
    exact ⟨by change φP qMid = 0; omega, by change φM qMid = 0; omega⟩
  · ext i; rw [hval]; dsimp only [q, burgersIntermediateShock]
    split_ifs <;> try omega
    · exact sub_eq_self.mpr hM0
    · rw [show φP qMid = 0 from hP0, show φM qMid = 0 from hM0]; omega
    · rw [show φP qMid = 0 from hP0, add_zero]

/-- **Exact stationary Burgers midpoint shock preservation**: for any `0 ≤ Q : ℤ` and any
`dt, dx, δ : ℝ` with `0 ≤ δ`, the symmetric midpoint shock profile `burgersMidpointShock i₀ Q`
satisfies `IsExactDiscreteSolution` for quantized Burgers FQNM. -/
theorem isExactDiscreteSolution_burgersMidpointShock {dt dx δ : ℝ} (hδ : 0 ≤ δ) (i₀ : ℤ)
    {Q : ℤ} (hQ : 0 ≤ Q) :
    IsExactDiscreteSolution (quantizedSplitTransfer dt dx δ burgersSplitPlus)
      (quantizedSplitTransfer dt dx δ burgersSplitMinus)
      (fun _ ↦ burgersMidpointShock i₀ Q) := by
  have hP0 := quantizedSplitTransfer_burgersSplitPlus_of_nonpos (dt := dt) (dx := dx) hδ le_rfl
  have hM0 := quantizedSplitTransfer_burgersSplitMinus_of_nonneg (dt := dt) (dx := dx) hδ le_rfl
  have hstep : fqnmIntStep dt dx δ burgersSplitPlus burgersSplitMinus (burgersMidpointShock i₀ Q) =
      burgersMidpointShock i₀ Q := by
    rw [← burgersIntermediateShock_zero i₀ Q]
    exact (fqnmIntStep_burgersIntermediateShock_eq_iff hδ hQ).mpr ⟨hP0, hM0⟩
  intro n i
  change burgersMidpointShock i₀ Q i =
    fqnmIntStep dt dx δ burgersSplitPlus burgersSplitMinus (burgersMidpointShock i₀ Q) i
  rw [hstep]

/-- **Sharp Burgers shock characterization**: for `0 ≤ Q : ℤ` and `0 ≤ δ`, the sharp two-valued
profile `burgersSharpShock i₀ Q` (without an intermediate midpoint `0`) is an exact stationary
discrete solution iff `quantizedSplitTransfer dt dx δ burgersSplitPlus Q = 0`. -/
theorem isExactDiscreteSolution_burgersSharpShock_iff {dt dx δ : ℝ} (hδ : 0 ≤ δ) (i₀ : ℤ)
    {Q : ℤ} (hQ : 0 ≤ Q) :
    IsExactDiscreteSolution (quantizedSplitTransfer dt dx δ burgersSplitPlus)
        (quantizedSplitTransfer dt dx δ burgersSplitMinus)
        (fun _ ↦ burgersSharpShock i₀ Q) ↔
      quantizedSplitTransfer dt dx δ burgersSplitPlus Q = 0 := by
  rw [isExactDiscreteSolution_iff]
  have hM_Q := quantizedSplitTransfer_burgersSplitMinus_of_nonneg (dt := dt) (dx := dx) hδ hQ
  have hiff := fqnmIntStep_burgersIntermediateShock_eq_iff (dt := dt) (dx := dx) (δ := δ)
    (i₀ := i₀) (qMid := Q) hδ hQ
  rw [burgersIntermediateShock_self, hM_Q] at hiff
  refine ⟨fun h ↦ (hiff.mp (funext fun i ↦ (h 0 i).symm)).1, fun hP0 n i ↦ ?_⟩
  have heq := hiff.mpr ⟨hP0, rfl⟩
  change burgersSharpShock i₀ Q i =
    fqnmIntStep dt dx δ burgersSplitPlus burgersSplitMinus (burgersSharpShock i₀ Q) i
  rw [heq]

/-- Witness that when the single-cell quantized Burgers flux at `Q = 4` is nonzero (`dt = 1/2`,
`dx = 1`, `δ = 1/4`), `burgersSharpShock i₀ 4` is not stationary. -/
theorem not_isExactDiscreteSolution_burgersSharpShock_unit (i₀ : ℤ) :
    ¬ IsExactDiscreteSolution (quantizedSplitTransfer (1 / 2) 1 (1 / 4) burgersSplitPlus)
        (quantizedSplitTransfer (1 / 2) 1 (1 / 4) burgersSplitMinus)
        (fun _ ↦ burgersSharpShock i₀ 4) := by
  rw [isExactDiscreteSolution_burgersSharpShock_iff (by norm_num) i₀ (by omega)]
  have hval : quantizedSplitTransfer (1 / 2) 1 (1 / 4) burgersSplitPlus 4 = 1 := by
    rw [quantizedSplitTransfer_def, burgersSplitPlus_of_nonneg (by norm_num)]; norm_num
  omega

/-- For `0 < δ` and `0 < Q : ℤ`, `(dequantize δ Q, dequantize δ (-Q))` is a strict Lax entropy
shock for `TauCeti.PDE.burgersFlux` with exact zero Rankine–Hugoniot shock speed. -/
theorem isStrictLaxShock_dequantize_burgers {δ : ℝ} (hδ : 0 < δ) {Q : ℤ} (hQ : 0 < Q) :
    TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux
        (dequantize δ Q) (dequantize δ (-Q)) ∧
      TauCeti.PDE.rankineHugoniotSpeed TauCeti.PDE.burgersFlux
        (dequantize δ Q) (dequantize δ (-Q)) = 0 := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Int.cast_pos.mpr hQ
  have hlt : dequantize δ (-Q) < dequantize δ Q := by
    rw [dequantize_neg, dequantize_def]; nlinarith
  refine ⟨TauCeti.PDE.isStrictLaxShock_burgersFlux_iff.mpr hlt, ?_⟩
  rw [TauCeti.PDE.rankineHugoniotSpeed_burgersFlux hlt.ne', dequantize_neg]; ring

/-- **Expansive entropy-violating jump elimination**: whenever
`0 < quantizedSplitTransfer dt dx δ burgersSplitPlus Q` (`0 ≤ Q` and `0 ≤ δ`), the expansive
jump `burgersReverseJump i₀ Q` is strictly altered in a single step and its jump strictly
decreases. -/
theorem fqnmIntStep_burgersReverseJump_ne {dt dx δ : ℝ} (hδ : 0 ≤ δ) (i₀ : ℤ) {Q : ℤ}
    (hQ : 0 ≤ Q) (hpos : 0 < quantizedSplitTransfer dt dx δ burgersSplitPlus Q) :
    let qNext := fqnmIntStep dt dx δ burgersSplitPlus burgersSplitMinus
      (burgersReverseJump i₀ Q)
    qNext ≠ burgersReverseJump i₀ Q ∧
      qNext (i₀ + 1) - qNext i₀ <
        burgersReverseJump i₀ Q (i₀ + 1) - burgersReverseJump i₀ Q i₀ := by
  let φP := quantizedSplitTransfer dt dx δ burgersSplitPlus
  let φM := quantizedSplitTransfer dt dx δ burgersSplitMinus
  let q := burgersReverseJump i₀ Q
  have hM_Q : φM Q = 0 := quantizedSplitTransfer_burgersSplitMinus_of_nonneg hδ hQ
  have hP_negQ : φP (-Q) = 0 := quantizedSplitTransfer_burgersSplitPlus_of_nonpos hδ (by omega)
  have hM_negQ : φM (-Q) = φP Q := quantizedSplitTransfer_burgersSplitMinus_neg dt dx δ Q
  have hqm1 : q (i₀ - 1) = -Q := ite_eq_left_iff.mpr fun h ↦ absurd (by omega : i₀ - 1 ≤ i₀) h
  have hq0 : q i₀ = -Q := ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
  have hq1 : q (i₀ + 1) = Q := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hq2 : q (i₀ + 1 + 1) = Q := ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hi0 : fqnmIntStep dt dx δ burgersSplitPlus burgersSplitMinus q i₀ = -Q + φP Q := by
    rw [fqnmIntStep_apply, intStep_apply, hqm1, hq0, hq1]
    change -Q - (φP (-Q) + φM Q - (φP (-Q) + φM (-Q))) = -Q + φP Q
    rw [hP_negQ, hM_Q, hM_negQ]; omega
  have hi1 : fqnmIntStep dt dx δ burgersSplitPlus burgersSplitMinus q (i₀ + 1) = Q - φP Q := by
    rw [fqnmIntStep_apply, intStep_apply, show i₀ + 1 - 1 = i₀ by omega, hq0, hq1, hq2]
    change Q - (φP Q + φM Q - (φP (-Q) + φM Q)) = Q - φP Q
    rw [hP_negQ, hM_Q]; omega
  dsimp only; refine ⟨fun heq ↦ ?_, ?_⟩
  · have h0 := congr_fun heq i₀
    change fqnmIntStep dt dx δ burgersSplitPlus burgersSplitMinus q i₀ = q i₀ at h0
    rw [hi0, hq0] at h0; have : 0 < φP Q := hpos; omega
  · change fqnmIntStep dt dx δ burgersSplitPlus burgersSplitMinus q (i₀ + 1) -
      fqnmIntStep dt dx δ burgersSplitPlus burgersSplitMinus q i₀ < q (i₀ + 1) - q i₀
    rw [hi0, hi1, hq0, hq1]; have : 0 < φP Q := hpos; omega

/-- Periodic sine initial profile `u₀(x) = sin(2π x / L)` used in the Burgers shock tests. -/
noncomputable def burgersSineInit (L x : ℝ) : ℝ := Real.sin (2 * Real.pi * x / L)

theorem burgersSineInit_def (L x : ℝ) :
    burgersSineInit L x = Real.sin (2 * Real.pi * x / L) := rfl

/-- `burgersSineInit L` is `L`-periodic for every `L ≠ 0`. -/
theorem periodic_burgersSineInit {L : ℝ} (hL : L ≠ 0) :
    Function.Periodic (burgersSineInit L) L := fun x ↦ by
  rw [burgersSineInit_def, burgersSineInit_def,
    show 2 * Real.pi * (x + L) / L = 2 * Real.pi * x / L + 2 * Real.pi by field_simp [hL],
    Real.sin_add_two_pi]

/-- Zero periodic integral mass of `burgersSineInit L` over `[0, L]` (`L ≠ 0`). -/
theorem periodicMass_burgersSineInit {L : ℝ} (hL : L ≠ 0) :
    TauCeti.PDE.periodicMass 0 L (burgersSineInit L) = 0 := by
  rw [TauCeti.PDE.periodicMass_def, zero_add]
  have hrew : (fun x : ℝ ↦ burgersSineInit L x) =
      fun x : ℝ ↦ Real.sin ((2 * Real.pi / L) * x) :=
    funext fun x ↦ by rw [burgersSineInit_def, mul_div_right_comm]
  have hne : 2 * Real.pi / L ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hL
  rw [hrew, intervalIntegral.integral_comp_mul_left Real.sin hne, mul_zero,
    div_mul_cancel₀ _ hL, integral_sin, Real.cos_zero, Real.cos_two_pi, sub_self, smul_zero]

/-- Unit Riemann shock initial datum `u₀(x) = 1` for `x < 0` and `0` for `0 ≤ x`. -/
noncomputable def burgersUnitShockInit (x : ℝ) : ℝ := if x < 0 then 1 else 0

/-- Exact primitive `U₀(y) = min y 0` of `burgersUnitShockInit`. -/
def burgersUnitShockPrim (y : ℝ) : ℝ := min y 0

theorem burgersUnitShockInit_def (x : ℝ) :
    burgersUnitShockInit x = if x < 0 then 1 else 0 := rfl

theorem burgersUnitShockPrim_def (y : ℝ) : burgersUnitShockPrim y = min y 0 := rfl

/-- Exact integral identity `∫ s in 0..y, burgersUnitShockInit s = burgersUnitShockPrim y`. -/
theorem burgersUnitShockPrim_eq_integral (y : ℝ) :
    (∫ s in (0 : ℝ)..y, burgersUnitShockInit s) = burgersUnitShockPrim y := by
  rw [burgersUnitShockPrim_def]
  rcases le_total y 0 with hy | hy
  · rw [min_eq_left hy, intervalIntegral.integral_symm]
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc y 0 → burgersUnitShockInit s = 1 := by
      filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with s hs hmem
      rw [Set.uIoc_of_le hy] at hmem
      rw [burgersUnitShockInit_def, ite_eq_left_iff.mpr fun h ↦
        absurd (lt_of_le_of_ne hmem.2 hs) h]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]; ring
  · rw [min_eq_right hy]
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 y → burgersUnitShockInit s = 0 :=
      Filter.Eventually.of_forall fun s hmem ↦ by
        rw [Set.uIoc_of_le hy] at hmem
        rw [burgersUnitShockInit_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hmem.1.le)]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]

/-- The variational Hopf–Lax value function `laxOleinikValue burgersFlux burgersUnitShockPrim`
coincides pointwise with `TauCeti.hopfLax burgersFlux burgersUnitShockPrim`. -/
theorem burgersUnitShock_laxOleinikValue_eq_hopfLax (t x : ℝ) :
    TauCeti.PDE.laxOleinikValue TauCeti.PDE.burgersFlux burgersUnitShockPrim t x =
      TauCeti.hopfLax TauCeti.PDE.burgersFlux burgersUnitShockPrim t x :=
  TauCeti.PDE.laxOleinikValue_eq_hopfLax _ _ t x

/-- Exact Hopf–Lax entropy solution for the unit Riemann shock datum `burgersUnitShockInit`,
defined from the primitive `burgersUnitShockPrim` via `TauCeti.PDE.laxOleinikSol`. -/
noncomputable def burgersUnitShockHopfLaxSol (t x : ℝ) : ℝ :=
  TauCeti.PDE.laxOleinikSol TauCeti.PDE.burgersFlux burgersUnitShockPrim t x

theorem burgersUnitShockHopfLaxSol_def (t x : ℝ) :
    burgersUnitShockHopfLaxSol t x =
      TauCeti.PDE.laxOleinikSol TauCeti.PDE.burgersFlux burgersUnitShockPrim t x := rfl

private lemma scalarLegendre_burgersFlux_eq :
    TauCeti.PDE.scalarLegendre TauCeti.PDE.burgersFlux = TauCeti.PDE.burgersFlux :=
  funext fun x ↦ (TauCeti.PDE.burgersFlux_laxOleinik_witness 0 one_pos x).1

private lemma burgersUnitShock_functional_eval (t x y : ℝ) :
    TauCeti.PDE.laxOleinikFunctional TauCeti.PDE.burgersFlux burgersUnitShockPrim t x y =
      min y 0 + t * ((1 / 2 : ℝ) * ((x - y) / t) ^ 2) := by
  rw [TauCeti.PDE.laxOleinikFunctional_apply, burgersUnitShockPrim_def,
    TauCeti.PDE.burgersFlux_apply]

/-- For `t > 0` and `x < t / 2`, the Hopf–Lax Riemann shock solution equals `1`. -/
theorem burgersUnitShockHopfLaxSol_eq_one {t x : ℝ} (ht : 0 < t) (hx : x < t / 2) :
    burgersUnitShockHopfLaxSol t x = 1 := by
  let G := TauCeti.PDE.laxOleinikFunctional TauCeti.PDE.burgersFlux burgersUnitShockPrim t x
  let y₀ : ℝ := x - t
  have hy₀_val : G y₀ = x - t / 2 := by
    dsimp only [G, y₀]; rw [burgersUnitShock_functional_eval, min_eq_left (by linarith : x - t ≤ 0)]
    have htne : t ≠ 0 := ht.ne'; field_simp; ring
  have hstrict : ∀ y, y ≠ y₀ → x - t / 2 < G y := fun y hne ↦ by
    dsimp only [G]; rw [burgersUnitShock_functional_eval]
    rcases le_total y 0 with hy | hy
    · rw [min_eq_left hy]
      have hsq : y + t * ((1 / 2 : ℝ) * ((x - y) / t) ^ 2) - (x - t / 2) =
          (y - (x - t)) ^ 2 / (2 * t) := by have htne : t ≠ 0 := ht.ne'; field_simp; ring
      linarith [div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity : 0 < 2 * t)]
    · rw [min_eq_right hy]
      linarith [show 0 ≤ t * ((1 / 2 : ℝ) * ((x - y) / t) ^ 2) by positivity]
  have hlower : ∀ y, x - t / 2 ≤ G y := fun y ↦
    if h : y = y₀ then h ▸ hy₀_val.symm.le else (hstrict y h).le
  have hval : TauCeti.PDE.laxOleinikValue TauCeti.PDE.burgersFlux burgersUnitShockPrim t x =
      x - t / 2 := by
    rw [TauCeti.PDE.laxOleinikValue_def]
    exact le_antisymm
      ((ciInf_le ⟨x - t / 2, forall_mem_range.2 hlower⟩ y₀).trans_eq hy₀_val) (le_ciInf hlower)
  have harg : TauCeti.PDE.laxOleinikArgmin TauCeti.PDE.burgersFlux burgersUnitShockPrim t x =
      {y₀} := by
    ext y; rw [TauCeti.PDE.mem_laxOleinikArgmin_iff, Set.mem_singleton_iff, hval]
    exact ⟨fun heq ↦ by_contra fun hne ↦ (hstrict y hne).ne' heq, fun heq ↦ heq ▸ hy₀_val⟩
  rw [burgersUnitShockHopfLaxSol_def, TauCeti.PDE.laxOleinikSol_apply,
    TauCeti.PDE.laxOleinikMinArg_def, harg, csInf_singleton, TauCeti.PDE.deriv_burgersFlux]
  dsimp only [y₀]; have htne : t ≠ 0 := ht.ne'; field_simp; ring

/-- For `t > 0` and `t / 2 < x`, the Hopf–Lax Riemann shock solution equals `0`. -/
theorem burgersUnitShockHopfLaxSol_eq_zero {t x : ℝ} (ht : 0 < t) (hx : t / 2 < x) :
    burgersUnitShockHopfLaxSol t x = 0 := by
  let G := TauCeti.PDE.laxOleinikFunctional TauCeti.PDE.burgersFlux burgersUnitShockPrim t x
  have hx_val : G x = 0 := by
    dsimp only [G]; rw [burgersUnitShock_functional_eval, min_eq_right (by linarith)]; simp
  have hstrict : ∀ y, y ≠ x → 0 < G y := fun y hne ↦ by
    dsimp only [G]; rw [burgersUnitShock_functional_eval]
    rcases le_total y 0 with hy | hy
    · rw [min_eq_left hy]
      have hsq : y + t * ((1 / 2 : ℝ) * ((x - y) / t) ^ 2) =
          (x - t / 2) + (y - (x - t)) ^ 2 / (2 * t) := by
        have htne : t ≠ 0 := ht.ne'; field_simp; ring
      linarith [show 0 ≤ (y - (x - t)) ^ 2 / (2 * t) by positivity]
    · rw [min_eq_right hy, zero_add]
      exact mul_pos ht (mul_pos (by norm_num) (sq_pos_of_ne_zero
        (div_ne_zero (sub_ne_zero.mpr hne.symm) ht.ne')))
  have hlower : ∀ y, 0 ≤ G y := fun y ↦
    if h : y = x then h ▸ hx_val.symm.le else (hstrict y h).le
  have hval : TauCeti.PDE.laxOleinikValue TauCeti.PDE.burgersFlux burgersUnitShockPrim t x = 0 := by
    rw [TauCeti.PDE.laxOleinikValue_def]
    exact le_antisymm
      ((ciInf_le ⟨0, forall_mem_range.2 hlower⟩ x).trans_eq hx_val) (le_ciInf hlower)
  have harg : TauCeti.PDE.laxOleinikArgmin TauCeti.PDE.burgersFlux burgersUnitShockPrim t x =
      {x} := by
    ext y; rw [TauCeti.PDE.mem_laxOleinikArgmin_iff, Set.mem_singleton_iff, hval]
    exact ⟨fun heq ↦ by_contra fun hne ↦ (hstrict y hne).ne' heq,
      fun heq ↦ by subst heq; exact hx_val⟩
  rw [burgersUnitShockHopfLaxSol_def, TauCeti.PDE.laxOleinikSol_apply,
    TauCeti.PDE.laxOleinikMinArg_def, harg, csInf_singleton, TauCeti.PDE.deriv_burgersFlux,
    sub_self, zero_div]

private lemma burgersUnitShockPrim_lipschitz : LipschitzWith 1 burgersUnitShockPrim := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, burgersUnitShockPrim_def, burgersUnitShockPrim_def,
    NNReal.coe_one, one_mul, abs_le]
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;>
    exact ⟨by linarith [neg_le_abs (a - b), le_abs_self (a - b)],
      by linarith [neg_le_abs (a - b), le_abs_self (a - b)]⟩

private lemma locallyIntegrableOn_Ioi_of_bound {g : ℝ × ℝ → ℝ} (B : ℝ)
    (haesm : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)))
    (hbd : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), ‖g p‖ ≤ B) :
    LocallyIntegrableOn g (Set.Ioi 0 ×ˢ Set.univ) volume := fun p hp ↦ by
  have hp1 : 0 < p.1 := hp.1
  let K : Set (ℝ × ℝ) := Metric.closedBall p (p.1 / 2)
  have hK_sub : K ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := fun q hq ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    have hfst : |q.1 - p.1| ≤ p.1 / 2 := by
      simpa [Real.norm_eq_abs] using (norm_fst_le (q - p)).trans hq
    exact ⟨Set.mem_Ioi.mpr (by linarith [hp1, (abs_le.mp hfst).1]), trivial⟩
  have hK_comp : IsCompact K := isCompact_closedBall p (p.1 / 2)
  have haesmK : AEStronglyMeasurable g (volume.restrict K) := by
    rw [← Measure.restrict_restrict_of_subset hK_sub]
    exact haesm.mono_measure Measure.restrict_le_self
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
  exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hp1)),
    (memLp_top_of_bound haesmK B ((ae_restrict_mem hK_comp.measurableSet).mono fun q hq ↦
      hbd q (hK_sub hq))).integrable le_top⟩

/-- The Hopf–Lax Riemann shock solution `burgersUnitShockHopfLaxSol` satisfies the global 1D
Kružkov entropy inequality `TauCeti.PDE.SatisfiesKruzkovEntropy1DOn` on `(0, ∞) × ℝ` for
`TauCeti.PDE.burgersFlux`. -/
theorem satisfiesKruzkovEntropy1DOn_burgersUnitShockHopfLaxSol :
    TauCeti.PDE.SatisfiesKruzkovEntropy1DOn (Set.Ioi 0 ×ˢ Set.univ) TauCeti.PDE.burgersFlux
      (Function.uncurry burgersUnitShockHopfLaxSol) := by
  have hf2 : ContDiff ℝ 2 TauCeti.PDE.burgersFlux := by
    rw [show TauCeti.PDE.burgersFlux = fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 from
      funext TauCeti.PDE.burgersFlux_apply]
    exact contDiff_const.mul (contDiff_id.pow 2)
  have hTop : Tendsto (deriv TauCeti.PDE.burgersFlux) atTop atTop := by
    rw [show deriv TauCeti.PDE.burgersFlux = id from funext TauCeti.PDE.deriv_burgersFlux]
    exact tendsto_id
  have hBot : Tendsto (deriv TauCeti.PDE.burgersFlux) atBot atBot := by
    rw [show deriv TauCeti.PDE.burgersFlux = id from funext TauCeti.PDE.deriv_burgersFlux]
    exact tendsto_id
  have hL1 : ContDiff ℝ 1 (TauCeti.PDE.scalarLegendre TauCeti.PDE.burgersFlux) := by
    rw [scalarLegendre_burgersFlux_eq]; exact hf2.of_le (by norm_num)
  obtain ⟨C, hC⟩ := TauCeti.PDE.exists_linear_le_scalarLegendre (hf2.of_le (by norm_num))
    TauCeti.PDE.strictConvexOn_burgersFlux hTop hBot (((1 : NNReal) : ℝ) + 1)
  have hbd : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
      |Function.uncurry burgersUnitShockHopfLaxSol p| ≤ 1 := fun p hp ↦ by
    have h1 := TauCeti.PDE.abs_laxOleinikSol_le hL1 burgersUnitShockPrim_lipschitz hC hp.1 p.2
    rwa [scalarLegendre_burgersFlux_eq] at h1
  have haesm : AEStronglyMeasurable (Function.uncurry burgersUnitShockHopfLaxSol)
      (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := by
    refine (TauCeti.PDE.measurable_laxOleinikSol hL1 burgersUnitShockPrim_lipschitz
      hC).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with p hp
    have hp1 : 0 < p.1 := hp.1
    simp only [hp1, ↓reduceIte, Function.uncurry, burgersUnitShockHopfLaxSol_def,
      scalarLegendre_burgersFlux_eq]
  have hloc_u := locallyIntegrableOn_Ioi_of_bound 1 haesm fun p hp ↦ by
    simpa [Real.norm_eq_abs] using hbd p hp
  have hloc_f := locallyIntegrableOn_Ioi_of_bound 1
    (TauCeti.PDE.differentiable_burgersFlux.continuous.comp_aestronglyMeasurable haesm)
    fun p hp ↦ by
      have h1 := hbd p hp; simp only [Real.norm_eq_abs, TauCeti.PDE.burgersFlux_apply]
      rw [abs_of_nonneg (by positivity)]; nlinarith [abs_le.mp h1]
  refine ⟨hloc_u, hloc_f, fun k φ hφ ↦ ?_⟩
  simpa only [Function.uncurry, scalarLegendre_burgersFlux_eq, ← burgersUnitShockHopfLaxSol_def]
    using TauCeti.PDE.laxOleinikSol_kruzkov_entropy_ineq hf2
      TauCeti.PDE.strictConvexOn_burgersFlux hTop hBot burgersUnitShockPrim_lipschitz k hφ

/-- Direct finite-grid cell-center sampling of the Riemann shock Hopf–Lax entropy solution at grid
spacing `dx = 1`, time step `dt = 1 / 2`, and quantization scale `δ = 1 / 4`. -/
noncomputable def burgersUnitShockHopfLaxSample (n : ℕ) (j : ℤ) : ℤ :=
  quantize (1 / 4) (if n = 0 then burgersUnitShockInit (j : ℝ) else
    burgersUnitShockHopfLaxSol ((n : ℝ) * (1 / 2)) (j : ℝ))

theorem burgersUnitShockHopfLaxSample_def (n : ℕ) (j : ℤ) :
    burgersUnitShockHopfLaxSample n j =
      quantize (1 / 4) (if n = 0 then burgersUnitShockInit (j : ℝ) else
        burgersUnitShockHopfLaxSol ((n : ℝ) * (1 / 2)) (j : ℝ)) := rfl

/-- **Hopf–Lax finite-grid sampling incompatibility**: on the uniform Burgers grid (`dx = 1`,
`dt = 1 / 2`, CFL `< 1`, `δ = 1 / 4`), direct sampling `burgersUnitShockHopfLaxSample` of the
continuum Hopf–Lax entropy solution satisfies `q_HL 1 0 = 4`, whereas the exact quantized
conservative Burgers step produces `1` (`dequantize = 1 / 4 ∈ (0, 1)`), so
`burgersUnitShockHopfLaxSample` is not an `IsExactDiscreteSolution`. -/
theorem burgersUnitShockHopfLax_not_exactDiscreteSolution :
    burgersUnitShockHopfLaxSample 1 0 = 4 ∧
      fqnmIntStep (1 / 2) 1 (1 / 4) burgersSplitPlus burgersSplitMinus
        (burgersUnitShockHopfLaxSample 0) 0 = 1 ∧
      dequantize (1 / 4) (fqnmIntStep (1 / 2) 1 (1 / 4) burgersSplitPlus burgersSplitMinus
        (burgersUnitShockHopfLaxSample 0) 0) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ IsExactDiscreteSolution
        (quantizedSplitTransfer (1 / 2) 1 (1 / 4) burgersSplitPlus)
        (quantizedSplitTransfer (1 / 2) 1 (1 / 4) burgersSplitMinus)
        burgersUnitShockHopfLaxSample := by
  have h10 : burgersUnitShockHopfLaxSample 1 0 = 4 := by
    rw [burgersUnitShockHopfLaxSample_def]
    simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul, Int.cast_zero]
    rw [burgersUnitShockHopfLaxSol_eq_one (by norm_num) (by norm_num), quantize_def]; norm_num
  have h0n : burgersUnitShockHopfLaxSample 0 (-1) = 4 := by
    rw [burgersUnitShockHopfLaxSample_def]; simp [burgersUnitShockInit_def, quantize_def]
  have h0z : burgersUnitShockHopfLaxSample 0 0 = 0 := by
    rw [burgersUnitShockHopfLaxSample_def]; simp [burgersUnitShockInit_def, quantize_def]
  have h0p : burgersUnitShockHopfLaxSample 0 1 = 0 := by
    rw [burgersUnitShockHopfLaxSample_def]; simp [burgersUnitShockInit_def, quantize_def]; norm_num
  have hp4 : quantizedSplitTransfer (1 / 2) 1 (1 / 4) burgersSplitPlus 4 = 1 := by
    rw [quantizedSplitTransfer_def, burgersSplitPlus_of_nonneg (by norm_num)]; norm_num
  have hp0 : quantizedSplitTransfer (1 / 2) 1 (1 / 4) burgersSplitPlus 0 = 0 := by
    rw [quantizedSplitTransfer_def, burgersSplitPlus_of_nonpos (by norm_num)]; norm_num
  have hm0 : quantizedSplitTransfer (1 / 2) 1 (1 / 4) burgersSplitMinus 0 = 0 := by
    rw [quantizedSplitTransfer_def, burgersSplitMinus_of_nonneg (by norm_num)]; norm_num
  have hstep : fqnmIntStep (1 / 2) 1 (1 / 4) burgersSplitPlus burgersSplitMinus
      (burgersUnitShockHopfLaxSample 0) 0 = 1 := by
    rw [fqnmIntStep_apply, intStep_apply, show (0 : ℤ) + 1 = 1 by omega,
      show (0 : ℤ) - 1 = -1 by omega, h0n, h0z, h0p, hp4, hp0, hm0]; norm_num
  refine ⟨h10, hstep, by rw [hstep, dequantize_one]; norm_num, fun hsol ↦ ?_⟩
  have heq := hsol 0 0
  change burgersUnitShockHopfLaxSample 1 0 = fqnmIntStep (1 / 2) 1 (1 / 4)
    burgersSplitPlus burgersSplitMinus (burgersUnitShockHopfLaxSample 0) 0 at heq
  rw [h10, hstep] at heq; omega

end BurgersShockStructure

end Papers.arxiv_2604_26383

end
