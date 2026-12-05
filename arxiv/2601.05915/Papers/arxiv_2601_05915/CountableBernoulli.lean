module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
public import Papers.arxiv_2601_05915.BoundedPressure
public import TauCeti.Probability.Ergodic.BernoulliShift

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Countable-Alphabet Bernoulli Equilibrium Measures for the $p$-adic Schneider Map

Construction and ergodic, cylinder-measure, integrability, Birkhoff-concentration, and
Kolmogorov--Sinai entropy properties of the countable-alphabet Boltzmann--Bernoulli family $\nu_t$
($t > 0$) associated with the geometric potentials $-t \log \psi$ on
$(T_p, p\mathbb{Z}_p \setminus F)$ under standard Lean axioms:
1. **Closed-form geometric pressure and Boltzmann symbol weights**: `geomPressureReal`,
   `geomSymbolWeight`, finite-truncation telescoping sums `sum_boundedSymbol_geomSymbolWeight`, and
   exact infinite geometric normalization `hasSum_geomSymbolWeight`.
2. **Product and pushforward equilibrium measures ($\nu_t$, $t > 0$)**: `geomCoordMeasure`,
   `geomSymMeasure`, `geomEquilibriumMeasure` on `↥((finiteExpansionSet p)ᶜ)`, and
   `geomAmbientEquilibrium` on `↥(IsLocalRing.maximalIdeal ℤ_[p])`, together with invariance and
   ergodicity under the one-sided shift, `schneiderRestrict p`, and `schneiderMap p`.
3. **Cylinder formulas and uniqueness**: exact Gibbs cylinder law
   `geomAmbientEquilibrium_real_wordCylinder` and measure uniqueness from cylinder values
   `ext_of_prefix_schneiderSymbol`, `ext_of_wordCylinder_of_finiteExpansionSet_null`, and
   `eq_geomAmbientEquilibrium_of_wordCylinder_real`.
4. **Expectation of $\log \psi$, Lyapunov concentration, and Carathéodory cutoff partitions**:
   exact expectation $\int \log \psi \, d\nu_t = \log p \cdot \frac{p^t}{p^t - 1}$, full-measure
   concentration on `lyapunovLevelSet p (Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1)))`,
   Carathéodory finite-cutoff exhaustion `kolmogorovSinaiEntropy_eq_iSup_truncPart`, and truncated
   product entropy `dynamicalPartitionEntropy_geomSymMeasure_truncPart`.

## Main declarations
- `Papers.arxiv_2601_05915.geomPressureReal`, `Papers.arxiv_2601_05915.geomSymbolWeight`,
  `Papers.arxiv_2601_05915.sum_boundedSymbol_geomSymbolWeight`,
  `Papers.arxiv_2601_05915.hasSum_geomSymbolWeight`,
  `Papers.arxiv_2601_05915.hasSum_geomSymbolWeight_mul_log`.
- `Papers.arxiv_2601_05915.geomCoordMeasure`, `Papers.arxiv_2601_05915.geomSymMeasure`,
  `Papers.arxiv_2601_05915.geomEquilibriumMeasure`,
  `Papers.arxiv_2601_05915.geomAmbientEquilibrium`,
  `Papers.arxiv_2601_05915.ergodic_geomEquilibriumMeasure`,
  `Papers.arxiv_2601_05915.ergodic_geomAmbientEquilibrium`.
- `Papers.arxiv_2601_05915.geomAmbientEquilibrium_wordCylinder`,
  `Papers.arxiv_2601_05915.geomAmbientEquilibrium_real_wordCylinder`,
  `Papers.arxiv_2601_05915.ext_of_prefix_schneiderSymbol`,
  `Papers.arxiv_2601_05915.ext_of_wordCylinder_of_finiteExpansionSet_null`,
  `Papers.arxiv_2601_05915.eq_geomAmbientEquilibrium_of_wordCylinder_real`.
- `Papers.arxiv_2601_05915.integral_log_geomPotential_geomEquilibriumMeasure`,
  `Papers.arxiv_2601_05915.integral_log_geomPotential_geomAmbientEquilibrium`,
  `Papers.arxiv_2601_05915.ae_hasLyapunovExp_geomAmbientEquilibrium`,
  `Papers.arxiv_2601_05915.geomAmbientEquilibrium_lyapunovLevelSet`,
  `Papers.arxiv_2601_05915.truncSym`, `Papers.arxiv_2601_05915.truncPart`,
  `Papers.arxiv_2601_05915.kolmogorovSinaiEntropy_eq_iSup_truncPart`,
  `Papers.arxiv_2601_05915.dynamicalPartitionEntropy_geomSymMeasure_truncPart`,
  `Papers.arxiv_2601_05915.kolmogorovSinaiEntropy_geomEquilibriumMeasure`.

## Source correspondence
Section 4 (`Lyapunov_scheinder.tex`, lines 757--794) of Matias Alvarado and
Nicolás Arévalo-Hurtado, *The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$*
(`arXiv:2601.05915`).

## Formalization Notes
None.
-/

public section

open Dynamics Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal symmDiff

namespace Papers.arxiv_2601_05915

/-- Real-valued closed-form geometric pressure $\log\left(\frac{p - 1}{p^t - 1}\right)$ for
$t > 0$. -/
noncomputable def geomPressureReal (p : ℕ) (t : ℝ) : ℝ :=
  Real.log (((p : ℝ) - 1) / ((p : ℝ) ^ t - 1))
lemma geomPressureReal_def (p : ℕ) (t : ℝ) :
    geomPressureReal p t = Real.log (((p : ℝ) - 1) / ((p : ℝ) ^ t - 1)) := by
  unfold geomPressureReal; rfl

section CountableBernoulliEquilibrium

/-- Boltzmann symbol weight $w_t(a, b) = p^{-t a} \frac{p^t - 1}{p - 1}$ on `SchneiderSymbol p`. -/
noncomputable def geomSymbolWeight (p : ℕ) (t : ℝ) (s : SchneiderSymbol p) : ℝ :=
  (p : ℝ) ^ (-t * (s.1.1 : ℝ)) * (((p : ℝ) ^ t - 1) / ((p : ℝ) - 1))
lemma geomSymbolWeight_def (p : ℕ) (t : ℝ) (s : SchneiderSymbol p) :
    geomSymbolWeight p t s =
      (p : ℝ) ^ (-t * (s.1.1 : ℝ)) * (((p : ℝ) ^ t - 1) / ((p : ℝ) - 1)) := by
  unfold geomSymbolWeight; rfl

/-- Single-coordinate Boltzmann measure on `SchneiderSymbol p` with weights `geomSymbolWeight p t`.
-/
noncomputable def geomCoordMeasure (p : ℕ) (t : ℝ) : Measure (SchneiderSymbol p) :=
  Measure.sum fun s : SchneiderSymbol p ↦ ENNReal.ofReal (geomSymbolWeight p t s) • Measure.dirac s
lemma geomCoordMeasure_def (p : ℕ) (t : ℝ) :
    geomCoordMeasure p t = Measure.sum fun s : SchneiderSymbol p ↦
        ENNReal.ofReal (geomSymbolWeight p t s) • Measure.dirac s := by
  unfold geomCoordMeasure; rfl

@[simp, grind =] theorem geomCoordMeasure_singleton (p : ℕ) (t : ℝ) (s : SchneiderSymbol p) :
    geomCoordMeasure p t {s} = ENNReal.ofReal (geomSymbolWeight p t s) := by
  rw [geomCoordMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete, tsum_eq_single s]
  · simp
  · intro s' hs'; simp [Ne.symm hs']

/-- One-sided countable Bernoulli product measure on `ℕ → SchneiderSymbol p` with coordinate law
`geomCoordMeasure p t`. -/
noncomputable def geomSymMeasure (p : ℕ) (t : ℝ) : Measure (ℕ → SchneiderSymbol p) :=
  Measure.infinitePi fun _ : ℕ ↦ geomCoordMeasure p t
lemma geomSymMeasure_def (p : ℕ) (t : ℝ) :
    geomSymMeasure p t = Measure.infinitePi fun _ : ℕ ↦ geomCoordMeasure p t := by
  unfold geomSymMeasure; rfl

private def schneiderSymbolEquiv (p : ℕ) :
    (ℕ × {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}) ≃ SchneiderSymbol p where
  toFun nb := (⟨nb.1 + 1, Nat.le_add_left 1 nb.1⟩, nb.2)
  invFun s := (s.1.1 - 1, s.2)
  left_inv nb := Prod.ext (by simp) rfl
  right_inv s := Prod.ext (Subtype.ext (Nat.sub_add_cancel s.1.2)) rfl
private lemma schneiderSymbolEquiv_fst (p n : ℕ) (b : {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}) :
    ((schneiderSymbolEquiv p (n, b)).1 : ℕ) = n + 1 := rfl
private instance instFintypeResidueDigit (p : ℕ) : Fintype {b : ℕ // 1 ≤ b ∧ b ≤ p - 1} :=
  Fintype.ofFinset (p := {b : ℕ | 1 ≤ b ∧ b ≤ p - 1}) (Finset.Icc 1 (p - 1)) fun _ ↦ Finset.mem_Icc

private lemma hasSum_prod_fintype {β : Type*} [Fintype β] {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) :
    HasSum (fun nb : ℕ × β ↦ f nb.1) ((Fintype.card β : ℝ) * S) := by
  classical
  have hfib (b : β) : HasSum (fun nb : ℕ × β ↦ if nb.2 = b then f nb.1 else 0) S := by
    have hi : Function.Injective (fun n : ℕ ↦ (n, b)) := fun _ _ h ↦ (Prod.mk.inj h).1
    exact (hi.hasSum_iff fun nb hnb ↦ ite_eq_right fun hb ↦ hnb ⟨nb.1, Prod.ext rfl hb.symm⟩).mp
      (hf.congr_fun fun n ↦ by simp)
  have hsum := hasSum_sum (s := (Finset.univ : Finset β)) fun b _ ↦ hfib b
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  exact hsum.congr_fun fun nb ↦ by simp

private def boundedSymbolEquiv (p N : ℕ) :
    (Fin N × {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}) ≃ BoundedSymbol p N where
  toFun ib := (⟨ib.1.1 + 1, Nat.le_add_left 1 ib.1.1, Nat.succ_le_of_lt ib.1.2⟩, ib.2)
  invFun u := (⟨u.1.1 - 1, by have := u.1.2.1; have := u.1.2.2; omega⟩, u.2)
  left_inv ib := Prod.ext (Fin.ext (by simp)) rfl
  right_inv u := Prod.ext (Subtype.ext (Nat.sub_add_cancel u.1.2.1)) rfl

private lemma sum_fin_word_get_eq_wordSumA {p : ℕ} :
    ∀ w : List (SchneiderSymbol p),
      (∑ i : Fin w.length, (((w.get i).1 : ℕ) : ℝ)) = (wordSumA w : ℝ)
  | [] => by simp
  | s :: w => by
    erw [Fin.sum_univ_succ]; simp only [List.get_cons_zero, wordSumA_cons, Nat.cast_add]
    exact congrArg ((s.1.1 : ℝ) + ·) (sum_fin_word_get_eq_wordSumA w)

/-- Prefix-cylinder uniqueness for finite measures on `ℕ → SchneiderSymbol p`. -/
theorem ext_of_prefix_schneiderSymbol (p : ℕ) {μ₁ μ₂ : Measure (ℕ → SchneiderSymbol p)}
    [IsFiniteMeasure μ₁]
    (hcyl : ∀ (k : ℕ) (w : Fin k → SchneiderSymbol p),
      μ₁ {ω | ∀ i : Fin k, ω i.1 = w i} = μ₂ {ω | ∀ i : Fin k, ω i.1 = w i}) :
    μ₁ = μ₂ := by
  let C : Set (Set (ℕ → SchneiderSymbol p)) :=
    ⋃ k : ℕ, Set.range fun w : Fin k → SchneiderSymbol p ↦ {ω | ∀ i : Fin k, ω i.1 = w i}
  have hpi : IsPiSystem C := by
    rintro A hA B hB ⟨ω₀, hωA, hωB⟩
    obtain ⟨k₁, w₁, rfl⟩ := Set.mem_iUnion.mp hA; obtain ⟨k₂, w₂, rfl⟩ := Set.mem_iUnion.mp hB
    rcases le_total k₁ k₂ with hk | hk
    · have hsub : {ω : ℕ → SchneiderSymbol p | ∀ i : Fin k₂, ω i.1 = w₂ i} ⊆
          {ω | ∀ i : Fin k₁, ω i.1 = w₁ i} := fun ω hω i ↦ by
        rw [hω ⟨i.1, i.2.trans_le hk⟩, ← hωB ⟨i.1, i.2.trans_le hk⟩, hωA i]
      rw [Set.inter_eq_right.mpr hsub]; exact Set.mem_iUnion.mpr ⟨k₂, w₂, rfl⟩
    · have hsub : {ω : ℕ → SchneiderSymbol p | ∀ i : Fin k₁, ω i.1 = w₁ i} ⊆
          {ω | ∀ i : Fin k₂, ω i.1 = w₂ i} := fun ω hω i ↦ by
        rw [hω ⟨i.1, i.2.trans_le hk⟩, ← hωA ⟨i.1, i.2.trans_le hk⟩, hωB i]
      rw [Set.inter_eq_left.mpr hsub]; exact Set.mem_iUnion.mpr ⟨k₁, w₁, rfl⟩
  have hgen : (MeasurableSpace.pi : MeasurableSpace (ℕ → SchneiderSymbol p)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup_le fun j E ⟨S, _, hS⟩ ↦ ?_)
      (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
    · rw [← hS, show (fun ω : ℕ → SchneiderSymbol p ↦ ω j) ⁻¹' S =
          ⋃ s : ↑S, (fun ω : ℕ → SchneiderSymbol p ↦ ω j) ⁻¹' {s.1} by ext; simp]
      refine MeasurableSet.iUnion fun s ↦ ?_
      have hsingle : (fun ω : ℕ → SchneiderSymbol p ↦ ω j) ⁻¹' {s.1} =
          ⋃ u : Fin j → SchneiderSymbol p,
            {ω | ∀ i : Fin (j + 1), ω i.1 =
              Fin.snoc (α := fun _ ↦ SchneiderSymbol p) u s.1 i} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨fun hω ↦ ⟨fun i ↦ ω i.1, fun i ↦ ?_⟩,
          fun ⟨u, hu⟩ ↦ (hu (Fin.last j)).trans (by simp)⟩
        exact Fin.lastCases (by simpa using hω) (fun _ ↦ by simp) i
      rw [hsingle]; exact MeasurableSet.iUnion fun u ↦
        MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr
          ⟨j + 1, Fin.snoc (α := fun _ ↦ SchneiderSymbol p) u s.1, rfl⟩)
    · obtain ⟨k, w, rfl⟩ := Set.mem_iUnion.mp hA; dsimp only
      rw [show {ω : ℕ → SchneiderSymbol p | ∀ i : Fin k, ω i.1 = w i} =
          ⋂ i : Fin k, (fun ω : ℕ → SchneiderSymbol p ↦ ω i.1) ⁻¹' {w i} by ext; simp]
      exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i.1 MeasurableSet.of_discrete
  refine ext_of_generate_finite C hgen hpi (fun A hA ↦ ?_) (by simpa using hcyl 0 Fin.elim0)
  obtain ⟨k, w, rfl⟩ := Set.mem_iUnion.mp hA; exact hcyl k w

variable (p : ℕ) [hp : Fact p.Prime]

/-- Equilibrium probability measure $\nu_t$ of $-t \log \psi$ on `↥((finiteExpansionSet p)ᶜ)`,
defined by pushing `geomSymMeasure p t` forward along `codingHomeomorph p`. -/
noncomputable def geomEquilibriumMeasure (t : ℝ) : Measure ↥((finiteExpansionSet p)ᶜ) :=
  (geomSymMeasure p t).map (codingHomeomorph p).toMeasurableEquiv
lemma geomEquilibriumMeasure_def (t : ℝ) :
    geomEquilibriumMeasure p t =
      (geomSymMeasure p t).map (codingHomeomorph p).toMeasurableEquiv := by
  unfold geomEquilibriumMeasure; rfl

/-- Ambient Borel measure $\nu_t$ on `↥(IsLocalRing.maximalIdeal ℤ_[p])` supported on
`(finiteExpansionSet p)ᶜ`. -/
noncomputable def geomAmbientEquilibrium (t : ℝ) : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
  (geomEquilibriumMeasure p t).map Subtype.val
lemma geomAmbientEquilibrium_def (t : ℝ) :
    geomAmbientEquilibrium p t = (geomEquilibriumMeasure p t).map Subtype.val := by
  unfold geomAmbientEquilibrium; rfl

private lemma cast_sub_one_pos : (0 : ℝ) < (p : ℝ) - 1 :=
  sub_pos.mpr (Nat.one_lt_cast.mpr hp.out.one_lt)
private lemma rpow_sub_one_pos {t : ℝ} (ht : 0 < t) : (0 : ℝ) < (p : ℝ) ^ t - 1 :=
  sub_pos.mpr (Real.one_lt_rpow (Nat.one_lt_cast.mpr hp.out.one_lt) ht)

/-- For $t > 0$, every symbol weight `geomSymbolWeight p t s` is strictly positive. -/
theorem geomSymbolWeight_pos {t : ℝ} (ht : 0 < t) (s : SchneiderSymbol p) :
    0 < geomSymbolWeight p t s := by
  rw [geomSymbolWeight_def]
  exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _)
    (div_pos (rpow_sub_one_pos p ht) (cast_sub_one_pos p))

/-- Exponential representation
`geomSymbolWeight p t s = exp (-t * s.1.1 * log p - geomPressureReal p t)` for $t > 0$. -/
theorem geomSymbolWeight_eq_exp {t : ℝ} (ht : 0 < t) (s : SchneiderSymbol p) :
    geomSymbolWeight p t s =
      Real.exp (-t * (s.1.1 : ℝ) * Real.log p - geomPressureReal p t) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hdiv : 0 < ((p : ℝ) - 1) / ((p : ℝ) ^ t - 1) :=
    div_pos (cast_sub_one_pos p) (rpow_sub_one_pos p ht)
  rw [geomSymbolWeight_def, geomPressureReal_def, Real.exp_sub, Real.exp_log hdiv,
    Real.rpow_def_of_pos hp0, show Real.log p * (-t * (s.1.1 : ℝ)) =
      -t * (s.1.1 : ℝ) * Real.log p by ring, div_div_eq_mul_div, mul_div_assoc]

/-- Logarithm identity `log (geomSymbolWeight p t s) = -t * s.1.1 * log p - geomPressureReal p t`
for $t > 0$. -/
theorem log_geomSymbolWeight {t : ℝ} (ht : 0 < t) (s : SchneiderSymbol p) :
    Real.log (geomSymbolWeight p t s) =
      -t * (s.1.1 : ℝ) * Real.log p - geomPressureReal p t := by
  rw [geomSymbolWeight_eq_exp p ht, Real.log_exp]

private lemma card_residueDigit : Fintype.card {b : ℕ // 1 ≤ b ∧ b ≤ p - 1} = p - 1 := by
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Icc.symm),
    Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]
  have := hp.out.pos; omega
private lemma card_residueDigit_cast :
    (Fintype.card {b : ℕ // 1 ≤ b ∧ b ≤ p - 1} : ℝ) = (p : ℝ) - 1 := by
  rw [card_residueDigit p, Nat.cast_sub hp.out.pos, Nat.cast_one]

/-- Telescoping identity for the partial weight sum over `BoundedSymbol p N`:
$\sum_{u \in E_N} w_t(u) = 1 - p^{-t N}$. -/
theorem sum_boundedSymbol_geomSymbolWeight (t : ℝ) (N : ℕ) :
    ∑ u : BoundedSymbol p N, geomSymbolWeight p t (toSchneiderSymbol u) =
      1 - (p : ℝ) ^ (-t * (N : ℝ)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := (cast_sub_one_pos p).ne'
  rw [← Equiv.sum_comp (boundedSymbolEquiv p N), Fintype.sum_prod_type]
  have hinner (i : Fin N) :
      ∑ b : {b : ℕ // 1 ≤ b ∧ b ≤ p - 1},
          geomSymbolWeight p t (toSchneiderSymbol (boundedSymbolEquiv p N (i, b))) =
        (p : ℝ) ^ (-t * (i.1 : ℝ)) - (p : ℝ) ^ (-t * ((i.1 + 1 : ℕ) : ℝ)) := by
    have hconst (b : {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}) :
        geomSymbolWeight p t (toSchneiderSymbol (boundedSymbolEquiv p N (i, b))) =
          (p : ℝ) ^ (-t * ((i.1 + 1 : ℕ) : ℝ)) * (((p : ℝ) ^ t - 1) / ((p : ℝ) - 1)) := by
      rw [geomSymbolWeight_def]; rfl
    simp_rw [hconst, sum_const, card_univ, nsmul_eq_mul, card_residueDigit_cast p]
    have hexp : (p : ℝ) ^ (-t * ((i.1 + 1 : ℕ) : ℝ)) * (p : ℝ) ^ t =
        (p : ℝ) ^ (-t * (i.1 : ℝ)) := by
      rw [← Real.rpow_add hp0]; congr 1; push_cast; ring
    calc ((p : ℝ) - 1) * ((p : ℝ) ^ (-t * ((i.1 + 1 : ℕ) : ℝ)) *
            (((p : ℝ) ^ t - 1) / ((p : ℝ) - 1)))
        = (p : ℝ) ^ (-t * ((i.1 + 1 : ℕ) : ℝ)) * ((p : ℝ) ^ t - 1) := by
          field_simp [hp1_ne]
      _ = (p : ℝ) ^ (-t * (i.1 : ℝ)) - (p : ℝ) ^ (-t * ((i.1 + 1 : ℕ) : ℝ)) := by
          rw [mul_sub, mul_one, hexp]
  simp_rw [hinner, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    (p : ℝ) ^ (-t * (k : ℝ)) - (p : ℝ) ^ (-t * ((k + 1 : ℕ) : ℝ))) N]
  simpa using Finset.sum_range_sub' (fun k : ℕ ↦ (p : ℝ) ^ (-t * (k : ℝ))) N

/-- For $t > 0$, `geomSymbolWeight p t` has total sum `1` over `SchneiderSymbol p`. -/
theorem hasSum_geomSymbolWeight {t : ℝ} (ht : 0 < t) :
    HasSum (geomSymbolWeight p t) 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hr0 : 0 ≤ (p : ℝ) ^ (-t) := Real.rpow_nonneg hp0.le _
  have hr1 : (p : ℝ) ^ (-t) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr ht)
  rw [← (schneiderSymbolEquiv p).hasSum_iff]
  let f : ℕ → ℝ := fun n ↦
    ((p : ℝ) ^ (-t) * (((p : ℝ) ^ t - 1) / ((p : ℝ) - 1))) * ((p : ℝ) ^ (-t)) ^ n
  have hprod : (geomSymbolWeight p t ∘ schneiderSymbolEquiv p) = fun nb ↦ f nb.1 := by
    funext ⟨n, b⟩
    simp only [Function.comp_apply, geomSymbolWeight_def, schneiderSymbolEquiv_fst, f]
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-t)) n, ← Real.rpow_mul hp0.le, ← mul_right_comm,
      ← Real.rpow_add hp0]
    congr 2; push_cast; ring
  rw [hprod]
  have hf_sum : HasSum f (((p : ℝ) - 1)⁻¹) := by
    have hexp : (p : ℝ) ^ (-t) * (p : ℝ) ^ t = 1 := by
      rw [← Real.rpow_add hp0, neg_add_cancel, Real.rpow_zero]
    have hval : ((p : ℝ) ^ (-t) * (((p : ℝ) ^ t - 1) / ((p : ℝ) - 1))) *
        (1 - (p : ℝ) ^ (-t))⁻¹ = ((p : ℝ) - 1)⁻¹ := by
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := (cast_sub_one_pos p).ne'
      have hsub_ne : 1 - (p : ℝ) ^ (-t) ≠ 0 := sub_ne_zero.mpr hr1.ne'
      have h1 : (p : ℝ) ^ (-t) * ((p : ℝ) ^ t - 1) = 1 - (p : ℝ) ^ (-t) := by
        rw [mul_sub, mul_one, hexp]
      calc ((p : ℝ) ^ (-t) * (((p : ℝ) ^ t - 1) / ((p : ℝ) - 1))) * (1 - (p : ℝ) ^ (-t))⁻¹
          = ((p : ℝ) ^ (-t) * ((p : ℝ) ^ t - 1)) / ((p : ℝ) - 1) * (1 - (p : ℝ) ^ (-t))⁻¹ := by
            rw [← mul_div_assoc]
        _ = ((p : ℝ) - 1)⁻¹ := by rw [h1]; field_simp [hp1_ne, hsub_ne]
    have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left
      ((p : ℝ) ^ (-t) * (((p : ℝ) ^ t - 1) / ((p : ℝ) - 1)))
    rwa [hval] at hg
  have htot := hasSum_prod_fintype (β := {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}) hf_sum
  rwa [card_residueDigit_cast p, mul_inv_cancel₀ (cast_sub_one_pos p).ne'] at htot

/-- Summability of `geomSymbolWeight p t` for $t > 0$. -/
theorem summable_geomSymbolWeight {t : ℝ} (ht : 0 < t) :
    Summable (geomSymbolWeight p t) :=
  (hasSum_geomSymbolWeight p ht).summable

/-- Total sum `∑' s : SchneiderSymbol p, geomSymbolWeight p t s = 1` for $t > 0$. -/
theorem tsum_geomSymbolWeight {t : ℝ} (ht : 0 < t) :
    (∑' s : SchneiderSymbol p, geomSymbolWeight p t s) = 1 :=
  (hasSum_geomSymbolWeight p ht).tsum_eq

/-- Extended-nonnegative total sum
`∑' s : SchneiderSymbol p, ENNReal.ofReal (geomSymbolWeight p t s) = 1` for $t > 0$. -/
theorem tsum_ofReal_geomSymbolWeight {t : ℝ} (ht : 0 < t) :
    (∑' s : SchneiderSymbol p, ENNReal.ofReal (geomSymbolWeight p t s)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ (geomSymbolWeight_pos p ht s).le)
    (summable_geomSymbolWeight p ht), tsum_geomSymbolWeight p ht, ENNReal.ofReal_one]

@[simp, grind =]
theorem geomCoordMeasure_real_singleton {t : ℝ} (ht : 0 < t) (s : SchneiderSymbol p) :
    (geomCoordMeasure p t).real {s} = geomSymbolWeight p t s := by
  rw [Measure.real, geomCoordMeasure_singleton,
    ENNReal.toReal_ofReal (geomSymbolWeight_pos p ht s).le]

/-- For $t > 0$, `geomCoordMeasure p t` is a probability measure on `SchneiderSymbol p`. -/
theorem isProbabilityMeasure_geomCoordMeasure {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (geomCoordMeasure p t) := by
  refine ⟨?_⟩
  rw [geomCoordMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact tsum_ofReal_geomSymbolWeight p ht

/-- For $t > 0$, `geomSymMeasure p t` is a probability measure on `ℕ → SchneiderSymbol p`. -/
theorem isProbabilityMeasure_geomSymMeasure {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (geomSymMeasure p t) := by
  let _ := isProbabilityMeasure_geomCoordMeasure p ht
  rw [geomSymMeasure_def]; infer_instance

/-- For $t > 0$, `geomSymMeasure p t` is shift-invariant on `ℕ → SchneiderSymbol p`. -/
theorem measurePreserving_geomSymMeasure {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (TauCeti.Probability.shift (SchneiderSymbol p))
      (geomSymMeasure p t) (geomSymMeasure p t) := by
  let _ := isProbabilityMeasure_geomCoordMeasure p ht
  rw [geomSymMeasure_def]; exact measurePreserving_shift_infinitePi (geomCoordMeasure p t)

/-- For $t > 0$, the one-sided shift is ergodic with respect to `geomSymMeasure p t`. -/
theorem ergodic_geomSymMeasure {t : ℝ} (ht : 0 < t) :
    Ergodic (TauCeti.Probability.shift (SchneiderSymbol p)) (geomSymMeasure p t) := by
  let _ := isProbabilityMeasure_geomCoordMeasure p ht
  rw [geomSymMeasure_def]; exact Measure.ergodic_shift_infinitePi_const (geomCoordMeasure p t)

/-- For $t > 0$, `geomEquilibriumMeasure p t` is a Borel probability measure on
`↥((finiteExpansionSet p)ᶜ)`. -/
theorem isProbabilityMeasure_geomEquilibriumMeasure {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (geomEquilibriumMeasure p t) := by
  let _ := isProbabilityMeasure_geomSymMeasure p ht
  exact ⟨by rw [geomEquilibriumMeasure_def,
    Measure.map_apply (codingHomeomorph p).toMeasurableEquiv.measurable .univ,
    Set.preimage_univ, measure_univ]⟩

/-- For $t > 0$, `geomEquilibriumMeasure p t` is invariant under `schneiderRestrict p`. -/
theorem measurePreserving_geomEquilibriumMeasure {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (schneiderRestrict p)
      (geomEquilibriumMeasure p t) (geomEquilibriumMeasure p t) := by
  have hmp_e : MeasurePreserving (codingHomeomorph p).toMeasurableEquiv
      (geomSymMeasure p t) (geomEquilibriumMeasure p t) :=
    ⟨(codingHomeomorph p).toMeasurableEquiv.measurable, (geomEquilibriumMeasure_def p t).symm⟩
  exact hmp_e.of_semiconj (measurePreserving_geomSymMeasure p ht)
    (semiconj_codingHomeomorph p) (continuous_schneiderRestrict p).measurable

/-- For $t > 0$, `schneiderRestrict p` is ergodic with respect to `geomEquilibriumMeasure p t`. -/
theorem ergodic_geomEquilibriumMeasure {t : ℝ} (ht : 0 < t) :
    Ergodic (schneiderRestrict p) (geomEquilibriumMeasure p t) := by
  have hmp_e : MeasurePreserving (codingHomeomorph p).toMeasurableEquiv
      (geomSymMeasure p t) (geomEquilibriumMeasure p t) :=
    ⟨(codingHomeomorph p).toMeasurableEquiv.measurable, (geomEquilibriumMeasure_def p t).symm⟩
  exact hmp_e.ergodic_of_ergodic_semiconj (ergodic_geomSymMeasure p ht)
    (continuous_schneiderRestrict p).measurable (semiconj_codingHomeomorph p)

/-- For $t > 0$, `geomAmbientEquilibrium p t` is a Borel probability measure on
`↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
theorem isProbabilityMeasure_geomAmbientEquilibrium {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (geomAmbientEquilibrium p t) := by
  let _ := isProbabilityMeasure_geomEquilibriumMeasure p ht
  exact ⟨by rw [geomAmbientEquilibrium_def,
    Measure.map_apply continuous_subtype_val.measurable .univ, Set.preimage_univ, measure_univ]⟩

/-- `geomAmbientEquilibrium p t` assigns measure `0` to `finiteExpansionSet p`. -/
@[simp]
theorem geomAmbientEquilibrium_finiteExpansionSet (t : ℝ) :
    geomAmbientEquilibrium p t (finiteExpansionSet p) = 0 := by
  rw [geomAmbientEquilibrium_def,
    Measure.map_apply continuous_subtype_val.measurable
      (countable_finiteExpansionSet p).measurableSet,
    show (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) ⁻¹' finiteExpansionSet p = ∅ by
      ext ⟨x, hx⟩; exact ⟨fun h ↦ hx h, False.elim⟩,
    measure_empty]

/-- For $t > 0$, `geomAmbientEquilibrium p t` is invariant under `schneiderMap p`. -/
theorem measurePreserving_geomAmbientEquilibrium {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (schneiderMap p)
      (geomAmbientEquilibrium p t) (geomAmbientEquilibrium p t) := by
  have hmp_sub : MeasurePreserving (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _)
      (geomEquilibriumMeasure p t) (geomAmbientEquilibrium p t) :=
    ⟨continuous_subtype_val.measurable, (geomAmbientEquilibrium_def p t).symm⟩
  exact hmp_sub.of_semiconj (measurePreserving_geomEquilibriumMeasure p ht)
    (fun _ ↦ rfl) (measurable_schneiderMap p)

/-- For $t > 0$, `schneiderMap p` is ergodic with respect to `geomAmbientEquilibrium p t`. -/
theorem ergodic_geomAmbientEquilibrium {t : ℝ} (ht : 0 < t) :
    Ergodic (schneiderMap p) (geomAmbientEquilibrium p t) := by
  have hmp_sub : MeasurePreserving (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _)
      (geomEquilibriumMeasure p t) (geomAmbientEquilibrium p t) :=
    ⟨continuous_subtype_val.measurable, (geomAmbientEquilibrium_def p t).symm⟩
  exact hmp_sub.ergodic_of_ergodic_semiconj (ergodic_geomEquilibriumMeasure p ht)
    (measurable_schneiderMap p) (fun _ ↦ rfl)

private lemma preimage_codingMap_wordCylinder (w : List (SchneiderSymbol p)) :
    codingMap p ⁻¹' wordCylinder w =
      {ω : ℕ → SchneiderSymbol p | ∀ i : Fin w.length, ω i.1 = w.get i} := by
  ext ω
  simp only [Set.mem_preimage, wordCylinder_eq_iInter, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨fun h i ↦ ?_, fun h i ↦ h i ▸ iterate_codingMap_mem_cylinder1 ω i.1⟩
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_cylinder1 hne)
    (iterate_codingMap_mem_cylinder1 ω i.1) (h i)

/-- Prefix cylinder probability under `geomSymMeasure p t` ($t > 0$). -/
theorem geomSymMeasure_prefix {t : ℝ} (ht : 0 < t) {k : ℕ} (w : Fin k → SchneiderSymbol p) :
    geomSymMeasure p t {ω : ℕ → SchneiderSymbol p | ∀ i : Fin k, ω i.1 = w i} =
      ∏ i : Fin k, ENNReal.ofReal (geomSymbolWeight p t (w i)) := by
  let _ := isProbabilityMeasure_geomCoordMeasure p ht
  have hpre : {ω : ℕ → SchneiderSymbol p | ∀ i : Fin k, ω i.1 = w i} =
      (Finset.range k : Set ℕ).pi fun j ↦ if h : j < k then {w ⟨j, h⟩} else Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, mem_coe, Finset.mem_range]
    exact ⟨fun hw j hj ↦ by rw [dite_eq_left hj, Set.mem_singleton_iff]; exact hw ⟨j, hj⟩,
      fun hw ⟨j, hj⟩ ↦ by simpa [dite_eq_left hj] using hw j hj⟩
  rw [geomSymMeasure_def, hpre,
    Measure.infinitePi_pi (fun _ : ℕ ↦ geomCoordMeasure p t) (fun _ _ ↦ MeasurableSet.of_discrete),
    ← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun i _ ↦ by rw [dite_eq_left i.isLt, geomCoordMeasure_singleton]

/-- Real prefix cylinder probability under `geomSymMeasure p t` ($t > 0$). -/
theorem geomSymMeasure_real_prefix {t : ℝ} (ht : 0 < t) {k : ℕ} (w : Fin k → SchneiderSymbol p) :
    (geomSymMeasure p t).real {ω : ℕ → SchneiderSymbol p | ∀ i : Fin k, ω i.1 = w i} =
      ∏ i : Fin k, geomSymbolWeight p t (w i) := by
  rw [Measure.real, geomSymMeasure_prefix p ht,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (geomSymbolWeight_pos p ht (w i)).le,
    ENNReal.toReal_ofReal (prod_nonneg fun i _ ↦ (geomSymbolWeight_pos p ht (w i)).le)]

/-- Exact `ENNReal` measure of `wordCylinder w` under `geomAmbientEquilibrium p t` ($t > 0$). -/
theorem geomAmbientEquilibrium_wordCylinder {t : ℝ} (ht : 0 < t) (w : List (SchneiderSymbol p)) :
    geomAmbientEquilibrium p t (wordCylinder w) =
      ENNReal.ofReal ((p : ℝ) ^ (-t * (wordSumA w : ℝ)) *
        Real.exp (-(w.length : ℝ) * geomPressureReal p t)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rw [geomAmbientEquilibrium_def,
    Measure.map_apply continuous_subtype_val.measurable (measurableSet_wordCylinder w),
    geomEquilibriumMeasure_def,
    Measure.map_apply (codingHomeomorph p).toMeasurableEquiv.measurable
      ((measurableSet_wordCylinder w).preimage continuous_subtype_val.measurable)]
  have hpre : ⇑(codingHomeomorph p).toMeasurableEquiv ⁻¹'
      (Subtype.val ⁻¹' wordCylinder w) = codingMap p ⁻¹' wordCylinder w := rfl
  rw [hpre, preimage_codingMap_wordCylinder, geomSymMeasure_prefix p ht,
    ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (geomSymbolWeight_pos p ht (w.get i)).le]
  congr 1
  simp_rw [geomSymbolWeight_eq_exp p ht, ← Real.exp_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsum : (∑ x : Fin w.length, -t * (((w.get x).1 : ℕ) : ℝ) * Real.log p) =
      Real.log p * (-t * (wordSumA w : ℝ)) := by
    simp_rw [mul_assoc (-t), ← mul_sum, ← sum_mul, sum_fin_word_get_eq_wordSumA]
    ring
  rw [hsum, sub_eq_add_neg, Real.exp_add, ← Real.rpow_def_of_pos hp0, neg_mul (w.length : ℝ)]

/-- Exact real-valued measure of `wordCylinder w` under `geomAmbientEquilibrium p t` ($t > 0$):
$\nu_t(I_w) = p^{-t \sum a_i} \exp(-|w| P(-t \log \psi))$. -/
theorem geomAmbientEquilibrium_real_wordCylinder {t : ℝ} (ht : 0 < t)
    (w : List (SchneiderSymbol p)) :
    (geomAmbientEquilibrium p t).real (wordCylinder w) =
      (p : ℝ) ^ (-t * (wordSumA w : ℝ)) * Real.exp (-(w.length : ℝ) * geomPressureReal p t) := by
  rw [Measure.real, geomAmbientEquilibrium_wordCylinder p ht,
    ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (Nat.cast_pos.mpr hp.out.pos).le _)
      (Real.exp_pos _).le)]

/-- Uniqueness of finite Borel measures on `↥(IsLocalRing.maximalIdeal ℤ_[p])` vanishing on
`finiteExpansionSet p` from their values on `wordCylinder w`. -/
theorem ext_of_wordCylinder_of_finiteExpansionSet_null
    {ν₁ ν₂ : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])} [IsFiniteMeasure ν₁]
    (hF₁ : ν₁ (finiteExpansionSet p) = 0) (hF₂ : ν₂ (finiteExpansionSet p) = 0)
    (hcyl : ∀ w : List (SchneiderSymbol p), ν₁ (wordCylinder w) = ν₂ (wordCylinder w)) :
    ν₁ = ν₂ := by
  have hemb : MeasurableEmbedding (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) :=
    MeasurableEmbedding.subtype_coe (countable_finiteExpansionSet p).measurableSet.compl
  let e := (codingHomeomorph p).toMeasurableEquiv
  let μ₁ := (ν₁.comap (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _)).map e.symm
  let μ₂ := (ν₂.comap (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _)).map e.symm
  have : IsFiniteMeasure (ν₁.comap (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _)) :=
    ⟨by rw [hemb.comap_apply]; exact measure_lt_top ν₁ _⟩
  have : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
  have hμ_eq : μ₁ = μ₂ := by
    refine ext_of_prefix_schneiderSymbol p fun k w ↦ ?_
    have hcalc (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p]))
        (hF : ν (finiteExpansionSet p) = 0) :
        ((ν.comap (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _)).map e.symm)
            {ω | ∀ i : Fin k, ω i.1 = w i} = ν (wordCylinder (List.ofFn w)) := by
      have hm : MeasurableSet {ω : ℕ → SchneiderSymbol p | ∀ i : Fin k, ω i.1 = w i} := by
        have heq : {ω : ℕ → SchneiderSymbol p | ∀ i : Fin k, ω i.1 = w i} =
            ⋂ i : Fin k, (fun ω : ℕ → SchneiderSymbol p ↦ ω i.1) ⁻¹' {w i} := by ext; simp
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i.1 MeasurableSet.of_discrete
      rw [Measure.map_apply e.symm.measurable hm, hemb.comap_apply]
      have himg : (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) ''
          (e.symm ⁻¹' {ω | ∀ i : Fin k, ω i.1 = w i}) =
            wordCylinder (List.ofFn w) \ finiteExpansionSet p := by
        rw [← e.image_eq_preimage_symm, ← Set.image_comp]
        have hcomp : ((Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) ∘ e) = codingMap p := rfl
        rw [hcomp, ← image_codingMap_prefix (List.ofFn w)]; congr 1; ext ω
        simp only [Set.mem_ofPred_eq, List.get_eq_getElem, List.getElem_ofFn]
        exact ⟨fun h i ↦ h ⟨i.1, by simpa using i.2⟩, fun h i ↦ h ⟨i.1, by simp⟩⟩
      rw [himg]; exact measure_sdiff_null hF
    rw [hcalc ν₁ hF₁, hcalc ν₂ hF₂, hcyl (List.ofFn w)]
  have hcomap_eq : ν₁.comap (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) =
      ν₂.comap (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) := by
    calc ν₁.comap (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _)
        = μ₁.map e := by dsimp only [μ₁]; rw [Measure.map_map e.measurable e.symm.measurable]; simp
      _ = μ₂.map e := by rw [hμ_eq]
      _ = ν₂.comap (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _) := by
          dsimp only [μ₂]; rw [Measure.map_map e.measurable e.symm.measurable]; simp
  ext B hB
  have hsplit (ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])) (hF : ν (finiteExpansionSet p) = 0) :
      ν B = (ν.comap (Subtype.val : ↥((finiteExpansionSet p)ᶜ) → _)) (Subtype.val ⁻¹' B) := by
    rw [hemb.comap_apply, Subtype.image_preimage_coe, Set.inter_comm]
    exact (measure_sdiff_null hF).symm
  rw [hsplit ν₁ hF₁, hsplit ν₂ hF₂, hcomap_eq]

/-- Real cylinder-value characterization of `geomAmbientEquilibrium p t` ($t > 0$): any finite Borel
measure on `↥(IsLocalRing.maximalIdeal ℤ_[p])` vanishing on `finiteExpansionSet p` whose real
values on all `wordCylinder w` match the Gibbs cylinder formula equals `geomAmbientEquilibrium p t`.
-/
theorem eq_geomAmbientEquilibrium_of_wordCylinder_real {t : ℝ} (ht : 0 < t)
    {ν : Measure ↥(IsLocalRing.maximalIdeal ℤ_[p])} [IsFiniteMeasure ν]
    (hF : ν (finiteExpansionSet p) = 0)
    (hcyl : ∀ w : List (SchneiderSymbol p),
      ν.real (wordCylinder w) =
        (p : ℝ) ^ (-t * (wordSumA w : ℝ)) * Real.exp (-(w.length : ℝ) * geomPressureReal p t)) :
    ν = geomAmbientEquilibrium p t := by
  let _ := isProbabilityMeasure_geomAmbientEquilibrium p ht
  refine ext_of_wordCylinder_of_finiteExpansionSet_null p hF
    (geomAmbientEquilibrium_finiteExpansionSet p t) fun w ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _),
    ← ENNReal.ofReal_toReal (measure_ne_top (geomAmbientEquilibrium p t) _),
    ← Measure.real_def, ← Measure.real_def, hcyl w, geomAmbientEquilibrium_real_wordCylinder p ht]

/-- Single-coordinate marginal of `geomSymMeasure p t` ($t > 0$). -/
theorem map_eval_geomSymMeasure {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (geomSymMeasure p t).map (fun ω : ℕ → SchneiderSymbol p ↦ ω j) = geomCoordMeasure p t := by
  let _ := isProbabilityMeasure_geomCoordMeasure p ht
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply j) MeasurableSet.of_discrete, geomSymMeasure_def,
    show (fun ω : ℕ → SchneiderSymbol p ↦ ω j) ⁻¹' {s} =
      (({j} : Finset ℕ) : Set ℕ).pi (fun _ ↦ {s}) by ext ω; simp,
    Measure.infinitePi_pi (fun _ : ℕ ↦ geomCoordMeasure p t) (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.prod_singleton]

/-- Weighted valuation-digit series identity
$\sum_{s \in E} w_t(s) a(s) \log p = \log p \cdot \frac{p^t}{p^t - 1}$ for $t > 0$. -/
theorem hasSum_geomSymbolWeight_mul_log {t : ℝ} (ht : 0 < t) :
    HasSum (fun s : SchneiderSymbol p ↦ geomSymbolWeight p t s * ((s.1.1 : ℝ) * Real.log p))
      (Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1))) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  set r : ℝ := (p : ℝ) ^ (-t)
  have hr0 : 0 ≤ r := Real.rpow_nonneg hp0.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr ht)
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  rw [← (schneiderSymbolEquiv p).hasSum_iff]
  let f : ℕ → ℝ := fun n ↦
    (r * (((p : ℝ) ^ t - 1) / ((p : ℝ) - 1)) * Real.log p) * ((n : ℝ) * r ^ n + r ^ n)
  have hprod : ((fun s : SchneiderSymbol p ↦ geomSymbolWeight p t s * ((s.1.1 : ℝ) * Real.log p)) ∘
      schneiderSymbolEquiv p) = fun nb ↦ f nb.1 := by
    funext ⟨n, b⟩
    simp only [Function.comp_apply, geomSymbolWeight_def, schneiderSymbolEquiv_fst, Nat.cast_add,
      Nat.cast_one, f]
    have hrp : (p : ℝ) ^ (-t * ((n : ℝ) + 1)) = r * r ^ n := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-t)) n, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
      congr 1; ring
    rw [hrp]; ring
  rw [hprod]
  have hf_sum : HasSum f
      ((((p : ℝ) - 1)⁻¹) * (Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1)))) := by
    have hg := ((hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).add
      (hasSum_geometric_of_lt_one hr0 hr1)).mul_left
        (r * (((p : ℝ) ^ t - 1) / ((p : ℝ) - 1)) * Real.log p)
    have hval : (r * (((p : ℝ) ^ t - 1) / ((p : ℝ) - 1)) * Real.log p) *
          (r / (1 - r) ^ 2 + (1 - r)⁻¹) =
        (((p : ℝ) - 1)⁻¹) * (Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1))) := by
      have hsub_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
      have hpt_ne : (p : ℝ) ^ t - 1 ≠ 0 := (rpow_sub_one_pos p ht).ne'
      have hp1_ne : (p : ℝ) - 1 ≠ 0 := (cast_sub_one_pos p).ne'
      have hexp : r * (p : ℝ) ^ t = 1 := by
        dsimp only [r]; rw [← Real.rpow_add hp0, neg_add_cancel, Real.rpow_zero]
      have h1 : r * ((p : ℝ) ^ t - 1) = 1 - r := by rw [mul_sub, mul_one, hexp]
      have hinv : (1 - r)⁻¹ = (p : ℝ) ^ t / ((p : ℝ) ^ t - 1) := by
        rw [inv_eq_iff_eq_inv, inv_div]; field_simp [hpt_ne]; linarith
      calc (r * (((p : ℝ) ^ t - 1) / ((p : ℝ) - 1)) * Real.log p) *
              (r / (1 - r) ^ 2 + (1 - r)⁻¹)
          = ((r * ((p : ℝ) ^ t - 1)) / ((p : ℝ) - 1)) *
              (Real.log p * (r / (1 - r) ^ 2 + (1 - r)⁻¹)) := by ring
        _ = ((1 - r) / ((p : ℝ) - 1)) *
              (Real.log p * ((r + (1 - r)) / (1 - r) ^ 2)) := by
            rw [h1]; congr 2; field_simp [hsub_ne]
        _ = (((p : ℝ) - 1)⁻¹) * (Real.log p * (1 - r)⁻¹) := by field_simp [hsub_ne, hp1_ne]; ring
        _ = (((p : ℝ) - 1)⁻¹) * (Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1))) := by rw [hinv]
    rwa [hval] at hg
  have htot := hasSum_prod_fintype (β := {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}) hf_sum
  rwa [card_residueDigit_cast p, ← mul_assoc, mul_inv_cancel₀ (cast_sub_one_pos p).ne',
    one_mul] at htot

private lemma measurable_log_geomPotential_subtype :
    Measurable (fun x : ↥((finiteExpansionSet p)ᶜ) ↦ Real.log (geomPotential p x.1)) := by
  let g : SchneiderSymbol p → ℝ := fun s ↦ (s.1.1 : ℝ) * Real.log p
  have heq : (fun x : ↥((finiteExpansionSet p)ᶜ) ↦ Real.log (geomPotential p x.1)) =
      fun x ↦ g ((codingHomeomorph p).symm x 0) := by ext x; simp [g, log_geomPotential]
  rw [heq]
  exact (Measurable.of_discrete (f := g)).comp
    ((measurable_pi_apply 0).comp (codingHomeomorph p).symm.continuous.measurable)

/-- Integrability of `x ↦ Real.log (geomPotential p x.1)` under `geomEquilibriumMeasure p t`
($t > 0$). -/
theorem integrable_log_geomPotential_geomEquilibriumMeasure {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ↥((finiteExpansionSet p)ᶜ) ↦ Real.log (geomPotential p x.1))
      (geomEquilibriumMeasure p t) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  let g : SchneiderSymbol p → ℝ := fun s ↦ (s.1.1 : ℝ) * Real.log p
  have hg_nn (s : SchneiderSymbol p) : 0 ≤ g s :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp1.le)
  have hg_int : Integrable g (geomCoordMeasure p t) := by
    refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, geomCoordMeasure_def, lintegral_sum_measure]
    have hterm (s : SchneiderSymbol p) :
        (∫⁻ y : SchneiderSymbol p, ‖g y‖ₑ
            ∂(ENNReal.ofReal (geomSymbolWeight p t s) • Measure.dirac s)) =
          ENNReal.ofReal (geomSymbolWeight p t s * g s) := by
      rw [lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn s), smul_eq_mul,
        ← ENNReal.ofReal_mul (geomSymbolWeight_pos p ht s).le]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun s ↦ mul_nonneg (geomSymbolWeight_pos p ht s).le (hg_nn s))
      (hasSum_geomSymbolWeight_mul_log p ht).summable]
    exact ENNReal.ofReal_lt_top
  have hsym_int : Integrable (fun ω : ℕ → SchneiderSymbol p ↦ g (ω 0)) (geomSymMeasure p t) := by
    rw [← map_eval_geomSymMeasure p ht 0] at hg_int
    exact hg_int.comp_measurable (measurable_pi_apply 0)
  rw [geomEquilibriumMeasure_def,
    integrable_map_measure (measurable_log_geomPotential_subtype p).aestronglyMeasurable
      (codingHomeomorph p).toMeasurableEquiv.measurable.aemeasurable]
  refine hsym_int.congr (Eventually.of_forall fun ω ↦ ?_)
  change g (ω 0) = Real.log (geomPotential p (codingMap p ω))
  simp [g, log_geomPotential]

/-- Exact expectation of $\log \psi$ under `geomEquilibriumMeasure p t` ($t > 0$):
$\int \log \psi \, d\nu_t = \log p \cdot \frac{p^t}{p^t - 1}$. -/
theorem integral_log_geomPotential_geomEquilibriumMeasure {t : ℝ} (ht : 0 < t) :
    (∫ x, Real.log (geomPotential p x.1) ∂geomEquilibriumMeasure p t) =
      Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1)) := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  let g : SchneiderSymbol p → ℝ := fun s ↦ (s.1.1 : ℝ) * Real.log p
  have hg_nn (s : SchneiderSymbol p) : 0 ≤ g s :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp1.le)
  rw [geomEquilibriumMeasure_def,
    integral_map (codingHomeomorph p).toMeasurableEquiv.measurable.aemeasurable
      (measurable_log_geomPotential_subtype p).aestronglyMeasurable]
  have hcongr : (∫ ω, Real.log (geomPotential p ((codingHomeomorph p).toMeasurableEquiv ω).1)
      ∂geomSymMeasure p t) = ∫ ω, g (ω 0) ∂geomSymMeasure p t :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      change Real.log (geomPotential p (codingMap p ω)) = g (ω 0); simp [g, log_geomPotential])
  rw [hcongr, ← integral_map (measurable_pi_apply 0).aemeasurable
    (Measurable.of_discrete (f := g)).aestronglyMeasurable, map_eval_geomSymMeasure p ht 0,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn)
      Measurable.of_discrete.aestronglyMeasurable,
    geomCoordMeasure_def, lintegral_sum_measure]
  have hterm (s : SchneiderSymbol p) :
      (∫⁻ y : SchneiderSymbol p, ENNReal.ofReal (g y)
          ∂(ENNReal.ofReal (geomSymbolWeight p t s) • Measure.dirac s)) =
        ENNReal.ofReal (geomSymbolWeight p t s * g s) := by
    rw [lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul,
      ← ENNReal.ofReal_mul (geomSymbolWeight_pos p ht s).le]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun s ↦ mul_nonneg (geomSymbolWeight_pos p ht s).le (hg_nn s))
    (hasSum_geomSymbolWeight_mul_log p ht).summable,
    (hasSum_geomSymbolWeight_mul_log p ht).tsum_eq]
  exact ENNReal.toReal_ofReal
    (mul_nonneg (Real.log_nonneg hp1.le)
      (div_nonneg (Real.rpow_nonneg (zero_lt_one.trans hp1).le _) (rpow_sub_one_pos p ht).le))

/-- Integrability of `x ↦ Real.log (geomPotential p x)` under `geomAmbientEquilibrium p t`
($t > 0$). -/
theorem integrable_log_geomPotential_geomAmbientEquilibrium {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ↥(IsLocalRing.maximalIdeal ℤ_[p]) ↦ Real.log (geomPotential p x))
      (geomAmbientEquilibrium p t) := by
  have hmeas : Measurable (fun x : ↥(IsLocalRing.maximalIdeal ℤ_[p]) ↦
      Real.log (geomPotential p x)) := by
    have hA : Measurable (digitA (p := p)) := by
      refine measurable_to_countable' fun k ↦ ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · have h0 : digitA (p := p) ⁻¹' {0} = {0} := by ext x; simp
        rw [h0]; exact isClosed_singleton.measurableSet
      · let sym (b : {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}) : SchneiderSymbol p :=
          (⟨k, Nat.pos_iff_ne_zero.mpr hk0⟩, b)
        have hk : digitA (p := p) ⁻¹' {k} = ⋃ b, cylinder1 (sym b) := by
          ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, sym]
          exact ⟨fun hx ↦ by
              have hne : x ≠ 0 := fun h0 ↦ hk0 (by rw [← hx, h0, digitA_zero])
              exact ⟨⟨digitB x, one_le_digitB_of_ne_zero hne, digitB_le_sub_one x⟩, hne, hx, rfl⟩,
            fun ⟨_, _, hx, _⟩ ↦ hx⟩
        rw [hk]; exact MeasurableSet.iUnion fun b ↦ measurableSet_cylinder1 _
    have heq : (fun x : ↥(IsLocalRing.maximalIdeal ℤ_[p]) ↦ Real.log (geomPotential p x)) =
        (fun k : ℕ ↦ (k : ℝ) * Real.log p) ∘ digitA (p := p) := by ext x; simp [log_geomPotential]
    rw [heq]; exact Measurable.of_discrete.comp hA
  rw [geomAmbientEquilibrium_def, integrable_map_measure hmeas.aestronglyMeasurable
    continuous_subtype_val.measurable.aemeasurable]
  exact integrable_log_geomPotential_geomEquilibriumMeasure p ht

/-- Exact expectation of $\log \psi$ under `geomAmbientEquilibrium p t` ($t > 0$). -/
theorem integral_log_geomPotential_geomAmbientEquilibrium {t : ℝ} (ht : 0 < t) :
    (∫ x, Real.log (geomPotential p x) ∂geomAmbientEquilibrium p t) =
      Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1)) := by
  have hint := integrable_log_geomPotential_geomAmbientEquilibrium p ht
  rw [geomAmbientEquilibrium_def,
    integral_map continuous_subtype_val.measurable.aemeasurable hint.aestronglyMeasurable]
  exact integral_log_geomPotential_geomEquilibriumMeasure p ht

/-- Under `geomAmbientEquilibrium p t` ($t > 0$), almost every point has Lyapunov exponent
$\log p \cdot \frac{p^t}{p^t - 1}$. -/
theorem ae_hasLyapunovExp_geomAmbientEquilibrium {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂geomAmbientEquilibrium p t,
      HasLyapunovExp p x (Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1))) := by
  let _ := isProbabilityMeasure_geomAmbientEquilibrium p ht
  have hae := (ergodic_geomAmbientEquilibrium p ht).ae_tendsto_birkhoffAverage_integral
    (integrable_log_geomPotential_geomAmbientEquilibrium p ht)
  rwa [integral_log_geomPotential_geomAmbientEquilibrium p ht] at hae

/-- `geomAmbientEquilibrium p t` ($t > 0$) assigns full measure `1` to the Lyapunov level set
`lyapunovLevelSet p (Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1)))`. -/
theorem geomAmbientEquilibrium_lyapunovLevelSet {t : ℝ} (ht : 0 < t) :
    geomAmbientEquilibrium p t
      (lyapunovLevelSet p (Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1)))) = 1 := by
  let _ := isProbabilityMeasure_geomAmbientEquilibrium p ht
  set J := lyapunovLevelSet p (Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1)))
  have hF : ∀ᵐ x ∂geomAmbientEquilibrium p t, x ∈ (finiteExpansionSet p)ᶜ := by
    rw [Filter.eventually_iff, mem_ae_iff, Set.ofPred_mem_eq, compl_compl]
    exact geomAmbientEquilibrium_finiteExpansionSet p t
  have hae : ∀ᵐ x ∂geomAmbientEquilibrium p t, x ∈ J := by
    filter_upwards [hF, ae_hasLyapunovExp_geomAmbientEquilibrium p ht] with x hxF hxL
    exact ⟨hxF, hxL⟩
  have hcompl : geomAmbientEquilibrium p t Jᶜ = 0 := ae_iff.mp hae
  refine le_antisymm ((measure_mono (Set.subset_univ J)).trans_eq measure_univ) ?_
  calc (1 : ℝ≥0∞)
      = geomAmbientEquilibrium p t (J ∪ Jᶜ) := by rw [Set.union_compl_self, measure_univ]
    _ ≤ geomAmbientEquilibrium p t J + geomAmbientEquilibrium p t Jᶜ := measure_union_le J Jᶜ
    _ = geomAmbientEquilibrium p t J := by rw [hcompl, add_zero]

end CountableBernoulliEquilibrium

/-! ### 5. Finite-Cutoff Partitions and Kolmogorov--Sinai Entropy of $\nu_t$ -/

section CountableBernoulliEntropy
variable (p : ℕ) [hp : Fact p.Prime]

/-- Finite-cutoff projection lumping symbols `(a, b)` with `a > N` into `none`. -/
def truncSym (N : ℕ) (s : SchneiderSymbol p) : Option (BoundedSymbol p N) :=
  if h : s.1.1 ≤ N then some (⟨s.1.1, s.1.2, h⟩, s.2) else none
omit hp in
lemma truncSym_def (N : ℕ) (s : SchneiderSymbol p) :
    truncSym p N s = if h : s.1.1 ≤ N then some (⟨s.1.1, s.1.2, h⟩, s.2) else none := by
  unfold truncSym; rfl

/-- Finite partition of `ℕ → SchneiderSymbol p` induced by `truncSym p N` on coordinate `0`. -/
noncomputable def truncPart (N : ℕ) :
    Finpartition (Set.univ : Set (ℕ → SchneiderSymbol p)) :=
  Finpartition.ofFibers fun ω : ℕ → SchneiderSymbol p ↦ truncSym p N (ω 0)
omit hp in
lemma truncPart_def (N : ℕ) :
    truncPart p N =
      Finpartition.ofFibers fun ω : ℕ → SchneiderSymbol p ↦ truncSym p N (ω 0) := by
  unfold truncPart; rfl

omit hp in
theorem measurableSet_truncSym_coord (N j : ℕ) (c : Option (BoundedSymbol p N)) :
    MeasurableSet {ω : ℕ → SchneiderSymbol p | truncSym p N (ω j) = c} := by
  have heq : {ω : ℕ → SchneiderSymbol p | truncSym p N (ω j) = c} =
      (fun ω : ℕ → SchneiderSymbol p ↦ ω j) ⁻¹' (truncSym p N ⁻¹' {c}) := rfl
  rw [heq]
  exact measurable_pi_apply j MeasurableSet.of_discrete

omit hp in
theorem truncPart_measurable (N : ℕ) : ∀ A ∈ (truncPart p N).parts, MeasurableSet A := by
  intro A hA; rw [truncPart_def] at hA
  obtain ⟨ω₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hA
  exact measurableSet_truncSym_coord p N 0 (truncSym p N (ω₀ 0))

omit hp in
private lemma truncPart_le_of_le {M N : ℕ} (hMN : M ≤ N) : truncPart p N ≤ truncPart p M := by
  rw [truncPart_def, truncPart_def]
  intro A hA; obtain ⟨ω₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hA
  refine ⟨(fun ω : ℕ → SchneiderSymbol p ↦ truncSym p M (ω 0)) ⁻¹' {truncSym p M (ω₀ 0)},
    Finpartition.mem_ofFibers_parts.mpr ⟨ω₀, rfl⟩, fun ω hω ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
  unfold truncSym at hω ⊢
  by_cases h1 : (ω 0).1.1 ≤ N <;> by_cases h2 : (ω₀ 0).1.1 ≤ N
  · rw [dite_eq_left h1, dite_eq_left h2] at hω
    have hs : ω 0 = ω₀ 0 := by
      have h1' := Option.some.inj hω
      exact Prod.ext (Subtype.ext (congrArg (fun u : BoundedSymbol p N ↦ u.1.1) h1'))
        (Subtype.ext (congrArg (fun u : BoundedSymbol p N ↦ u.2.1) h1'))
    rw [hs]
  · rw [dite_eq_left h1, dite_eq_right h2] at hω; cases hω
  · rw [dite_eq_right h1, dite_eq_left h2] at hω; cases hω
  · rw [dite_eq_right (fun h ↦ h1 (h.trans hMN)), dite_eq_right (fun h ↦ h2 (h.trans hMN))]

private lemma ofFibers_preimage {X Y κ : Type*} [Finite κ] (g : Y → κ) (f : X → Y) :
    (Finpartition.ofFibers g).preimage f = Finpartition.ofFibers (g ∘ f) := by
  ext B; simp only [Finpartition.mem_parts_preimage_iff, Finpartition.mem_ofFibers_parts,
    Function.comp_apply]
  refine ⟨?_, fun ⟨x, h⟩ ↦ ⟨Set.nonempty_iff_ne_empty.mp ⟨x, h ▸ rfl⟩, _, ⟨f x, rfl⟩, h ▸ rfl⟩⟩
  rintro ⟨hB, -, ⟨y, rfl⟩, rfl⟩; obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hB
  exact ⟨x, by ext z; simp [show g (f x) = g y by simpa using hx]⟩

private lemma ofFibers_inf {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂]
    (g₁ : X → κ₁) (g₂ : X → κ₂) :
    Finpartition.ofFibers g₁ ⊓ Finpartition.ofFibers g₂ =
      Finpartition.ofFibers fun x ↦ (g₁ x, g₂ x) := by
  ext C; simp only [Finpartition.parts_inf, mem_erase, Set.bot_eq_empty, Finset.mem_image,
    mem_product, Prod.exists, Finpartition.mem_ofFibers_parts]
  refine ⟨?_, fun ⟨x, h⟩ ↦ ⟨Set.nonempty_iff_ne_empty.mp ⟨x, h ▸ rfl⟩, _, _,
    ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, by rw [← h]; ext z; simp [Prod.ext_iff]⟩⟩
  rintro ⟨hC, -, -, ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, rfl⟩; obtain ⟨x, hx₁, hx₂⟩ :=
    Set.nonempty_iff_ne_empty.mpr hC
  exact ⟨x, by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂; ext; simp [hx₁, hx₂]⟩

private lemma ofFibers_comp_inj {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂] {e : κ₁ → κ₂}
    (he : Function.Injective e) (g : X → κ₁) :
    Finpartition.ofFibers (e ∘ g) = Finpartition.ofFibers g := by
  ext s; simp only [Finpartition.mem_ofFibers_parts, Function.comp_apply]
  refine exists_congr fun x ↦ ?_
  rw [show (e ∘ g) ⁻¹' {e (g x)} = g ⁻¹' {g x} by ext; simp [he.eq_iff]]

theorem truncPart_dynamicalRefinement_eq (N k : ℕ) :
    (truncPart p N).dynamicalRefinement (TauCeti.Probability.shift (SchneiderSymbol p)) k =
      Finpartition.ofFibers (fun ω : ℕ → SchneiderSymbol p ↦
        fun i : Fin k ↦ truncSym p N (ω i.1)) := by
  let s₀ : SchneiderSymbol p := (⟨1, le_rfl⟩, ⟨1, le_rfl, Nat.le_sub_one_of_lt hp.out.one_lt⟩)
  induction k with
  | zero =>
    have huniv : (Set.univ : Set (ℕ → SchneiderSymbol p)) ≠ ⊥ :=
      Set.nonempty_iff_ne_empty.mp ⟨fun _ ↦ s₀, Set.mem_univ _⟩
    ext B; rw [Finpartition.dynamicalRefinement_zero, Finpartition.parts_top huniv,
      Finset.mem_singleton, Finpartition.mem_ofFibers_parts]
    have h0 (ω₁ ω₂ : ℕ → SchneiderSymbol p) :
        (fun i : Fin 0 ↦ truncSym p N (ω₁ i.1)) = fun i : Fin 0 ↦ truncSym p N (ω₂ i.1) :=
      funext fun i ↦ i.elim0
    exact ⟨fun h ↦ h ▸ ⟨fun _ ↦ s₀, Set.eq_univ_of_forall fun ω ↦ h0 ω (fun _ ↦ s₀)⟩,
      fun ⟨ω₀, h⟩ ↦ h.symm.trans (Set.eq_univ_of_forall fun ω ↦ h0 ω ω₀)⟩
  | succ k ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, truncPart_def, ofFibers_preimage, ofFibers_inf]
    have heq : (fun ω : ℕ → SchneiderSymbol p ↦ fun i : Fin (k + 1) ↦ truncSym p N (ω i.1)) =
        (Fin.consEquiv fun _ : Fin (k + 1) ↦ Option (BoundedSymbol p N)) ∘
          fun ω ↦ (truncSym p N (ω 0), fun i : Fin k ↦ truncSym p N (ω (i.1 + 1))) :=
      funext fun ω ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rw [heq]
    exact (ofFibers_comp_inj
      (Fin.consEquiv fun _ : Fin (k + 1) ↦ Option (BoundedSymbol p N)).injective _).symm

theorem partitionEntropy_ofFibers_eq {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    (μ : Measure X) (g : X → κ) :
    partitionEntropy μ (Finpartition.ofFibers g) =
      ∑ c : κ, Real.negMulLog (μ.real (g ⁻¹' {c})) := by
  classical
  have hparts : (Finpartition.ofFibers g).parts =
      (Finset.univ.image fun c : κ ↦ g ⁻¹' {c}).erase ∅ := by
    ext B; simp only [Finpartition.mem_ofFibers_parts, mem_erase, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, h⟩ ↦ ⟨Set.nonempty_iff_ne_empty.mp ⟨x, h ▸ rfl⟩, g x, h⟩, ?_⟩
    rintro ⟨hB, c, rfl⟩; obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hB
    exact ⟨x, by simpa using hx ▸ rfl⟩
  have hclean : (Finset.univ.image fun c : κ ↦ g ⁻¹' {c}).erase ∅ =
      (Finset.univ.filter fun c : κ ↦ g ⁻¹' {c} ≠ ∅).image (fun c : κ ↦ g ⁻¹' {c}) := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hB, c, h⟩ ↦ ⟨c, h ▸ hB, h⟩, fun ⟨c, hne, h⟩ ↦ ⟨h ▸ hne, c, h⟩⟩
  have hinj : Set.InjOn (fun c : κ ↦ g ⁻¹' {c})
      ↑(Finset.univ.filter fun c : κ ↦ g ⁻¹' {c} ≠ ∅) := by
    intro c₁ h₁ c₂ _ h12
    simp only [mem_coe, mem_filter, Finset.mem_univ, true_and] at h₁
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h₁
    have hx' : x ∈ g ⁻¹' {c₂} := by
      have h12' : g ⁻¹' {c₁} = g ⁻¹' {c₂} := h12
      rwa [← h12']
    exact (Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hx')
  rw [partitionEntropy_def, hparts, hclean, sum_image hinj,
    ← sum_filter_add_sum_filter_not Finset.univ (fun c : κ ↦ g ⁻¹' {c} ≠ ∅),
    sum_eq_zero (s := Finset.univ.filter fun c : κ ↦ ¬g ⁻¹' {c} ≠ ∅) fun c hc ↦ by
      rw [Classical.not_not.mp (mem_filter.mp hc).2, measureReal_empty, Real.negMulLog_zero],
    add_zero]

private lemma generateFrom_parts_mono {X : Type*} {P Q : Finpartition (Set.univ : Set X)}
    (hQP : Q ≤ P) :
    MeasurableSpace.generateFrom (P.parts : Set (Set X)) ≤
      MeasurableSpace.generateFrom (Q.parts : Set (Set X)) :=
  MeasurableSpace.generateFrom_le fun A hA ↦
    @Finpartition.measurableSet_of_mem_of_le X
      (MeasurableSpace.generateFrom (Q.parts : Set (Set X)))
      Set.univ P Q (fun _ hB ↦ MeasurableSpace.measurableSet_generateFrom hB) hQP A hA

private lemma le_bipartition_of_generateFrom {X : Type*} {P : Finpartition (Set.univ : Set X)}
    {A : Set X} (hA : MeasurableSet[MeasurableSpace.generateFrom (P.parts : Set (Set X))] A) :
    P ≤ Finpartition.bipartition A := by
  classical
  rw [← Finpartition.comap_indexedPartition_index_top] at hA; obtain ⟨S, -, rfl⟩ := hA
  intro C hC
  have hidx (x : X) (hx : x ∈ C) : P.indexedPartition.index x = ⟨C, hC⟩ :=
    P.indexedPartition.mem_iff_index_eq.mp hx
  by_cases hmem : (⟨C, hC⟩ : P.parts) ∈ S
  · have hsub : C ⊆ P.indexedPartition.index ⁻¹' S := fun x hx ↦ by simpa [hidx x hx] using hmem
    exact ⟨_, Finpartition.mem_bipartition_of_ne_bot (ne_bot_of_le_ne_bot (P.ne_bot hC) hsub), hsub⟩
  · have hsub : C ⊆ (P.indexedPartition.index ⁻¹' S)ᶜ := fun x hx ↦ by simpa [hidx x hx] using hmem
    exact ⟨_, Finpartition.parts_bipartition (P.indexedPartition.index ⁻¹' S) ▸ mem_erase.mpr
      ⟨ne_bot_of_le_ne_bot (P.ne_bot hC) hsub,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, hsub⟩

private lemma negMulLog_sub_add_le_local {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    Real.negMulLog x - Real.negMulLog (x + y) ≤ y := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [Real.negMulLog_zero, zero_add, zero_sub, neg_le]
    exact (neg_nonpos.mpr hy).trans (Real.negMulLog_nonneg hy (by linarith))
  · have hpos : 0 < x + y := by linarith
    have hmul : x * Real.log ((x + y) / x) ≤ y :=
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hpos hxpos))
        hxpos.le).trans_eq (by field_simp [hxpos.ne']; ring)
    rw [show Real.negMulLog x - Real.negMulLog (x + y) =
      x * Real.log ((x + y) / x) + y * Real.log (x + y) by
        rw [Real.negMulLog, Real.negMulLog, Real.log_div hpos.ne' hxpos.ne']; ring]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hy (Real.log_nonpos hpos.le hxy)]

private lemma condPartitionEntropy_bipartition_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {B A : Set X}
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    condPartitionEntropy μ (Finpartition.bipartition B) (Finpartition.bipartition A) ≤
      μ.real (B ∆ A) + Real.negMulLog (μ.real (A \ B)) + Real.negMulLog (μ.real (B \ A)) := by
  classical
  let f (E : Set X) := Real.negMulLog (μ.real E)
  have hnn (E : Set X) : 0 ≤ f E := Real.negMulLog_nonneg measureReal_nonneg
    ((measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ)
  have hins (C : Set X) (s : Finset (Set X)) : ∑ E ∈ insert C s, f E ≤ f C + ∑ E ∈ s, f E := by
    by_cases h : C ∈ s
    · rw [Finset.insert_eq_of_mem h]; exact le_add_of_nonneg_left (hnn C)
    · rw [Finset.sum_insert h]
  have hne : A ≠ Aᶜ := fun h ↦ one_ne_zero ((measure_univ (μ := μ)).symm.trans (by
    have h1 : A = ∅ := Set.subset_empty_iff.mp fun x hx ↦ (h ▸ hx) hx
    rw [show (Set.univ : Set X) = ∅ by rw [← Set.union_compl_self A, ← h, Set.union_self, h1],
      measure_empty]))
  have hpartA : partitionEntropy μ (Finpartition.bipartition A) = f A + f Aᶜ := by
    rw [partitionEntropy_def, Finpartition.parts_bipartition, Set.bot_eq_empty]
    by_cases h : (∅ : Set X) ∈ ({A, Aᶜ} : Finset (Set X))
    · have h0 : f ∅ = 0 := by simp [f]
      rw [← zero_add (∑ E ∈ _, f E), ← h0, Finset.add_sum_erase {A, Aᶜ} f h, Finset.sum_pair hne]
    · rw [Finset.erase_eq_of_notMem h, Finset.sum_pair hne]
  have hsub : (Finpartition.bipartition B ⊓ Finpartition.bipartition A).parts ⊆
      {B ∩ A, B \ A, A \ B, Bᶜ ∩ Aᶜ} := fun E hE ↦ by
    simp only [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image, Finset.mem_product,
      Finpartition.parts_bipartition, Finset.mem_insert, Finset.mem_singleton, Prod.exists] at hE
    rcases hE.2 with ⟨_, _, ⟨⟨_, rfl | rfl⟩, ⟨_, rfl | rfl⟩⟩, rfl⟩ <;>
      simp [Set.sdiff_eq, Set.inter_comm]
  have hinf_le : partitionEntropy μ (Finpartition.bipartition B ⊓ Finpartition.bipartition A) ≤
      f (B ∩ A) + f (B \ A) + f (A \ B) + f (Bᶜ ∩ Aᶜ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun E _ _ ↦ hnn E).trans (by
      linarith [hins (B ∩ A) {B \ A, A \ B, Bᶜ ∩ Aᶜ}, hins (B \ A) {A \ B, Bᶜ ∩ Aᶜ},
        hins (A \ B) {Bᶜ ∩ Aᶜ}, (Finset.sum_singleton f (Bᶜ ∩ Aᶜ)).le])
  have hstep {E F G : Set X} (h : μ.real E + μ.real F = μ.real G) : f E - f G ≤ μ.real F := by
    dsimp only [f]; rw [← h]
    exact negMulLog_sub_add_le_local measureReal_nonneg measureReal_nonneg
      (h.le.trans ((measureReal_mono (Set.subset_univ G)).trans_eq probReal_univ))
  have h1 := hstep (E := B ∩ A) (F := A \ B) (G := A)
    (by rw [Set.inter_comm, measureReal_inter_add_sdiff hB (s := A)])
  have h2 := hstep (E := Bᶜ ∩ Aᶜ) (F := B \ A) (G := Aᶜ)
    (by rw [show Bᶜ ∩ Aᶜ = Aᶜ \ B by ext; simp [and_comm],
      show B \ A = Aᶜ ∩ B by ext; simp [and_comm], add_comm,
      measureReal_inter_add_sdiff hB (s := Aᶜ)])
  have hsymm : μ.real (B \ A) + μ.real (A \ B) = μ.real (B ∆ A) := by
    rw [symmDiff_def, measureReal_union (μ := μ) disjoint_sdiff_sdiff (hA.diff hB)]
  rw [condPartitionEntropy_def, hpartA]; linarith

private lemma condPartitionEntropy_le_sum_bipartition {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {R Q : Finpartition (Set.univ : Set X)}
    (hR : ∀ B ∈ R.parts, MeasurableSet B) (hQ : ∀ C ∈ Q.parts, MeasurableSet C) :
    condPartitionEntropy μ R Q ≤
      ∑ B ∈ R.parts, condPartitionEntropy μ (Finpartition.bipartition B) Q := by
  classical
  have hmb {B E : Set X} (hB : MeasurableSet B) (hE : E ∈ (Finpartition.bipartition B).parts) :
      MeasurableSet E := by
    rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hE
    rcases hE.2 with rfl | rfl <;> [exact hB; exact hB.compl]
  have hinf : ∀ S : Finset (Set X), (∀ B ∈ S, MeasurableSet B) →
      (∀ E ∈ (S.inf Finpartition.bipartition).parts, MeasurableSet E) ∧
        condPartitionEntropy μ (S.inf Finpartition.bipartition) Q ≤
          ∑ B ∈ S, condPartitionEntropy μ (Finpartition.bipartition B) Q := fun S ↦ by
    induction S using Finset.induction with
    | empty => exact fun _ ↦ ⟨fun _ hE ↦
        Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hE) ▸ .univ,
        by simp [condPartitionEntropy_eq_zero_of_le μ le_top]⟩
    | @insert B S hBS ih =>
      intro hS; obtain ⟨hmS, hleS⟩ := ih fun D hD ↦ hS D (Finset.mem_insert_of_mem hD)
      have hmB : ∀ E ∈ (Finpartition.bipartition B).parts, MeasurableSet E := fun _ ↦
        hmb (hS B (Finset.mem_insert_self B S))
      rw [Finset.inf_insert, Finset.sum_insert hBS]
      exact ⟨fun _ ↦ Finpartition.measurableSet_of_mem_inf hmB hmS,
        (condPartitionEntropy_inf_le_add hmB hmS hQ).trans (add_le_add_right hleS _)⟩
  have hle_R : R.parts.inf Finpartition.bipartition ≤ R := fun C hC ↦ by
    obtain ⟨x, hxC⟩ := Set.nonempty_iff_ne_empty.mpr
      (Set.bot_eq_empty ▸ (R.parts.inf Finpartition.bipartition).ne_bot hC)
    have hsup : (⋃ B ∈ R.parts, B) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using R.sup_parts
    obtain ⟨B, hBR, hxB⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    obtain ⟨E, hE, hCE⟩ := (Finset.inf_le (f := Finpartition.bipartition) hBR) hC
    rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hE
    rcases hE.2 with hEB | hEB
    · exact ⟨B, hBR, hEB ▸ hCE⟩
    · exact ((hEB ▸ hCE) hxC hxB).elim
  obtain ⟨hmR, hleR⟩ := hinf R.parts hR
  exact (sub_le_sub_right (partitionEntropy_anti
    (fun _ ↦ Finpartition.measurableSet_of_mem_inf hmR hQ) (inf_le_inf_right Q hle_R)) _).trans hleR

omit hp in
theorem truncPart_dynamicalRefinement_mono {M N : ℕ} (hMN : M ≤ N) (k : ℕ) :
    (truncPart p N).dynamicalRefinement (TauCeti.Probability.shift (SchneiderSymbol p)) k ≤
      (truncPart p M).dynamicalRefinement (TauCeti.Probability.shift (SchneiderSymbol p)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
    exact inf_le_inf (truncPart_le_of_le p hMN) (Finpartition.preimage_mono ih _)

/-- Carathéodory exhaustion of Kolmogorov--Sinai entropy on `ℕ → SchneiderSymbol p` by the
finite-cutoff partitions `truncPart p N`. -/
theorem kolmogorovSinaiEntropy_eq_iSup_truncPart {μ : Measure (ℕ → SchneiderSymbol p)}
    [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (TauCeti.Probability.shift (SchneiderSymbol p)) μ μ) :
    kolmogorovSinaiEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) μ =
      ⨆ N : ℕ, ENNReal.ofReal
        (dynamicalPartitionEntropy (TauCeti.Probability.shift (SchneiderSymbol p)) μ
          (truncPart p N)) := by
  classical
  set σ := TauCeti.Probability.shift (SchneiderSymbol p)
  have hdiag_anti : Antitone fun m : ℕ ↦ (truncPart p m).dynamicalRefinement σ m :=
    antitone_nat_of_succ_le fun m ↦ by
      rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one]
      exact inf_le_left.trans (truncPart_dynamicalRefinement_mono p (Nat.le_succ m) m)
  let mGen (m : ℕ) : MeasurableSpace (ℕ → SchneiderSymbol p) :=
    MeasurableSpace.generateFrom
      (((truncPart p m).dynamicalRefinement σ m).parts : Set (Set (ℕ → SchneiderSymbol p)))
  have hm_mono : Monotone mGen := fun _ _ h ↦ generateFrom_parts_mono (hdiag_anti h)
  let C : Set (Set (ℕ → SchneiderSymbol p)) := ⋃ m ∈ Set.Ici 1, {A | MeasurableSet[mGen m] A}
  have hop {op : Set (ℕ → SchneiderSymbol p) → Set (ℕ → SchneiderSymbol p) →
      Set (ℕ → SchneiderSymbol p)}
      (h : ∀ m s t, MeasurableSet[mGen m] s → MeasurableSet[mGen m] t →
        MeasurableSet[mGen m] (op s t))
      ⦃s t⦄ (hs : s ∈ C) (ht : t ∈ C) : op s t ∈ C := by
    obtain ⟨m₁, hm₁, hs₁⟩ := Set.mem_iUnion₂.mp hs; obtain ⟨m₂, _, ht₂⟩ := Set.mem_iUnion₂.mp ht
    exact Set.mem_iUnion₂.mpr ⟨max m₁ m₂, Set.mem_Ici.mpr (hm₁.trans (le_max_left _ _)),
      h _ _ _ (hm_mono (le_max_left m₁ m₂) s hs₁) (hm_mono (le_max_right m₁ m₂) t ht₂)⟩
  have hC_ring : IsSetRing C :=
    { empty_mem := Set.mem_iUnion₂.mpr ⟨1, Set.mem_Ici.mpr le_rfl, @MeasurableSet.empty _ (mGen 1)⟩
      union_mem := hop fun m _ _ ↦ @MeasurableSet.union _ (mGen m) _ _
      sdiff_mem := hop fun m _ _ ↦ @MeasurableSet.diff _ (mGen m) _ _ }
  have hC_cov : ∃ D : Set (Set (ℕ → SchneiderSymbol p)), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (Set.mem_iUnion₂.mpr ⟨1, Set.mem_Ici.mpr le_rfl, @MeasurableSet.univ _ (mGen 1)⟩), by simp⟩
  have hdiag_meas (m : ℕ) :
      ∀ B ∈ ((truncPart p m).dynamicalRefinement σ m).parts, MeasurableSet B :=
    fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement (truncPart_measurable p m)
      hμ.measurable m
  have hmX_C : (MeasurableSpace.pi : MeasurableSpace (ℕ → SchneiderSymbol p)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup_le fun j E ⟨S, _, hS⟩ ↦ ?_)
      (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
    · rw [← hS, show (fun ω : ℕ → SchneiderSymbol p ↦ ω j) ⁻¹' S =
          ⋃ s : ↑S, (fun ω : ℕ → SchneiderSymbol p ↦ ω j) ⁻¹' {s.1} by ext; simp]
      refine MeasurableSet.iUnion fun s ↦ ?_
      let m := max (j + 1) s.1.1.1
      have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 j) (le_max_left _ _)
      have hjm : j < m := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_left _ _)
      have hsm : s.1.1.1 ≤ m := le_max_right _ _
      let bs : BoundedSymbol p m := (⟨s.1.1.1, s.1.1.2, hsm⟩, s.1.2)
      have heq : (fun ω : ℕ → SchneiderSymbol p ↦ ω j) ⁻¹' {s.1} =
          ⋃ f ∈ (Finset.univ.filter fun f : Fin m → Option (BoundedSymbol p m) ↦
              f ⟨j, hjm⟩ = some bs),
            (fun ω : ℕ → SchneiderSymbol p ↦ fun i : Fin m ↦ truncSym p m (ω i.1)) ⁻¹' {f} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, mem_filter,
          Finset.mem_univ, true_and, exists_prop]
        refine ⟨fun hω ↦ ⟨fun i ↦ truncSym p m (ω i.1), ?_, rfl⟩, fun ⟨f, hf, hω⟩ ↦ ?_⟩
        · dsimp only; unfold truncSym; rw [hω, dite_eq_left hsm]
        · have hj := (congrFun hω ⟨j, hjm⟩).trans hf
          unfold truncSym at hj; split_ifs at hj with hle
          · have hinj := Option.some.inj hj
            exact Prod.ext (Subtype.ext (congrArg (fun u : BoundedSymbol p m ↦ u.1.1) hinj))
              (Subtype.ext (congrArg (fun u : BoundedSymbol p m ↦ u.2.1) hinj))
      have hm_set : MeasurableSet[mGen m] ((fun ω : ℕ → SchneiderSymbol p ↦ ω j) ⁻¹' {s.1}) := by
        rw [heq]
        refine @Finset.measurableSet_biUnion _ _ (mGen m) _ _ fun f _ ↦ ?_
        by_cases hne : ((fun ω : ℕ → SchneiderSymbol p ↦
            fun i : Fin m ↦ truncSym p m (ω i.1)) ⁻¹' {f}).Nonempty
        · obtain ⟨ω₀, hω₀⟩ := hne
          refine MeasurableSpace.measurableSet_generateFrom ?_
          rw [truncPart_dynamicalRefinement_eq, mem_coe, Finpartition.mem_ofFibers_parts]
          exact ⟨ω₀, by rw [Set.mem_preimage, Set.mem_singleton_iff] at hω₀; rw [hω₀]⟩
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact @MeasurableSet.empty _ (mGen m)
      exact MeasurableSpace.measurableSet_generateFrom
        (Set.mem_iUnion₂.mpr ⟨m, Set.mem_Ici.mpr hm1, hm_set⟩)
    · obtain ⟨m, -, hAm⟩ := Set.mem_iUnion₂.mp hA
      exact (MeasurableSpace.generateFrom_le (hdiag_meas m)) A hAm
  refine le_antisymm ?_ (iSup_le fun N ↦ le_iSup₂ (f := fun (P₁ : Finpartition _)
      (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy σ μ P₁))
      (truncPart p N) (truncPart_measurable p N))
  refine iSup₂_le fun R hR ↦ ?_
  have hle_real : ∀ ε > 0, ∃ m : ℕ, dynamicalPartitionEntropy σ μ R ≤
      dynamicalPartitionEntropy σ μ (truncPart p m) + ε := by
    intro ε hε
    have huniv_ne : (Set.univ : Set (ℕ → SchneiderSymbol p)) ≠ ⊥ := fun h ↦
      one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))
    have hcard_pos : 0 < (R.parts.card : ℝ) :=
      Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
    let ε' : ℝ := ε / (R.parts.card : ℝ); have hε' : 0 < ε' := div_pos hε hcard_pos
    obtain ⟨δ₁, hδ₁, hη⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 4) (by positivity)
    let δ : ℝ := min (ε' / 4) δ₁; have hδ : 0 < δ := lt_min (by positivity) hδ₁
    have happrox (B : R.parts) : ∃ m ≥ 1, ∃ A : Set (ℕ → SchneiderSymbol p),
        MeasurableSet[mGen m] A ∧ μ (B.1 ∆ A) < ENNReal.ofReal δ := by
      obtain ⟨A, hAC, hAB⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
        hC_ring hC_cov hmX_C (hR B.1 B.2) (ENNReal.ofReal_pos.mpr hδ)
      obtain ⟨m, hm, hAm⟩ := Set.mem_iUnion₂.mp hAC
      exact ⟨m, Set.mem_Ici.mp hm, A, hAm, by rwa [symmDiff_comm]⟩
    choose mB _ AB hAB_meas hAB_lt using happrox
    let m : ℕ := Finset.univ.sup mB ⊔ 1; have hm1 : 1 ≤ m := le_sup_right
    have hPm := hdiag_meas m
    have hAB_meas_m (B : R.parts) : MeasurableSet[mGen m] (AB B) :=
      hm_mono ((Finset.le_sup (Finset.mem_univ B)).trans le_sup_left) (AB B) (hAB_meas B)
    have hAB_amb (B : R.parts) : MeasurableSet (AB B) :=
      (MeasurableSpace.generateFrom_le hPm) (AB B) (hAB_meas_m B)
    have hlt_each (B : R.parts) :
        condPartitionEntropy μ (Finpartition.bipartition B.1)
          ((truncPart p m).dynamicalRefinement σ m) < ε' := by
      have href : (truncPart p m).dynamicalRefinement σ m ≤ Finpartition.bipartition (AB B) :=
        le_bipartition_of_generateFrom (hAB_meas_m B)
      have h1 := (condPartitionEntropy_mono_right (μ := μ)
        (fun _ ↦ Finpartition.measurableSet_of_mem_bipartition (hR B.1 B.2)) hPm href).trans
        (condPartitionEntropy_bipartition_le (hR B.1 B.2) (hAB_amb B))
      have hreal_lt : μ.real (B.1 ∆ AB B) < δ := ENNReal.toReal_lt_of_lt_ofReal (hAB_lt B)
      have hneg_lt (E : Set (ℕ → SchneiderSymbol p)) (hE : E ⊆ B.1 ∆ AB B) :
          Real.negMulLog (μ.real E) < ε' / 4 := by
        have hd := hη (x := μ.real E) (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
          exact ((measureReal_mono (μ := μ) hE).trans_lt hreal_lt).trans_le (min_le_right _ _))
        rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
        exact (le_abs_self _).trans_lt hd
      have hBA : Real.negMulLog (μ.real (B.1 \ AB B)) < ε' / 4 :=
        hneg_lt _ fun _ hx ↦ Or.inl hx
      have hAB' : Real.negMulLog (μ.real (AB B \ B.1)) < ε' / 4 :=
        hneg_lt _ fun _ hx ↦ Or.inr hx
      linarith [hreal_lt.trans_le (min_le_left (ε' / 4) δ₁)]
    have hcond_lt : condPartitionEntropy μ R ((truncPart p m).dynamicalRefinement σ m) < ε := by
      refine (condPartitionEntropy_le_sum_bipartition hR hPm).trans_lt ?_
      rw [← sum_coe_sort R.parts]
      let _ : Nonempty R.parts := Finset.Nonempty.coe_sort (R.parts_nonempty huniv_ne)
      refine (sum_lt_sum_of_nonempty Finset.univ_nonempty fun B _ ↦ hlt_each B).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    refine ⟨m, ?_⟩
    linarith [hμ.dynamicalPartitionEntropy_le_add hPm hR,
      hμ.dynamicalPartitionEntropy_dynamicalRefinement (truncPart_measurable p m) hm1]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases eq_or_ne ε ⊤ with rfl | htop
  · simp
  · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    obtain ⟨m, hm⟩ := hle_real ε.toReal hεr
    calc ENNReal.ofReal (dynamicalPartitionEntropy σ μ R)
        ≤ ENNReal.ofReal (dynamicalPartitionEntropy σ μ (truncPart p m) + ε.toReal) :=
          ENNReal.ofReal_le_ofReal hm
      _ ≤ ENNReal.ofReal (dynamicalPartitionEntropy σ μ (truncPart p m)) +
            ENNReal.ofReal ε.toReal := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (dynamicalPartitionEntropy σ μ (truncPart p m)) + ε := by
          rw [ENNReal.ofReal_toReal htop]
      _ ≤ (⨆ N : ℕ, ENNReal.ofReal (dynamicalPartitionEntropy σ μ (truncPart p N))) + ε :=
          add_le_add_left (le_iSup (fun N ↦ ENNReal.ofReal
            (dynamicalPartitionEntropy σ μ (truncPart p N))) m) ε

/-- Truncated Boltzmann symbol weight on `Option (BoundedSymbol p N)`, assigning the exact tail
probability `p^{-t N}` to `none`. -/
noncomputable def truncWeight (t : ℝ) (N : ℕ) (c : Option (BoundedSymbol p N)) : ℝ :=
  match c with
  | some u => geomSymbolWeight p t (toSchneiderSymbol u)
  | none => (p : ℝ) ^ (-t * (N : ℝ))
omit hp in
lemma truncWeight_some (t : ℝ) (N : ℕ) (u : BoundedSymbol p N) :
    truncWeight p t N (some u) = geomSymbolWeight p t (toSchneiderSymbol u) := by
  unfold truncWeight; rfl
omit hp in
lemma truncWeight_none (t : ℝ) (N : ℕ) :
    truncWeight p t N none = (p : ℝ) ^ (-t * (N : ℝ)) := by
  unfold truncWeight; rfl

theorem truncWeight_pos {t : ℝ} (ht : 0 < t) (N : ℕ) (c : Option (BoundedSymbol p N)) :
    0 < truncWeight p t N c := by
  cases c with
  | some u => rw [truncWeight_some]; exact geomSymbolWeight_pos p ht (toSchneiderSymbol u)
  | none => rw [truncWeight_none]; exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _

theorem sum_truncWeight (t : ℝ) (N : ℕ) :
    ∑ c : Option (BoundedSymbol p N), truncWeight p t N c = 1 := by
  rw [Fintype.sum_option, truncWeight_none]
  simp_rw [truncWeight_some]
  rw [sum_boundedSymbol_geomSymbolWeight p t N]; ring

private lemma geomCoordMeasure_preimage_truncSym {t : ℝ} (ht : 0 < t) (N : ℕ)
    (c : Option (BoundedSymbol p N)) :
    (geomCoordMeasure p t).real (truncSym p N ⁻¹' {c}) = truncWeight p t N c := by
  let _ := isProbabilityMeasure_geomCoordMeasure p ht
  cases c with
  | some u =>
    have hpre : truncSym p N ⁻¹' {some u} = {toSchneiderSymbol u} := by
      ext s; simp only [Set.mem_preimage, Set.mem_singleton_iff]; unfold truncSym
      constructor
      · intro hs; split_ifs at hs with hle
        · have hinj := Option.some.inj hs
          exact Prod.ext (Subtype.ext (congrArg (fun v : BoundedSymbol p N ↦ v.1.1) hinj))
            (Subtype.ext (congrArg (fun v : BoundedSymbol p N ↦ v.2.1) hinj))
      · rintro rfl; exact dite_eq_left u.1.2.2
    rw [hpre, geomCoordMeasure_real_singleton p ht, truncWeight_some]
  | none =>
    have hcompl : (truncSym p N ⁻¹' {none})ᶜ =
        ⋃ u ∈ (Finset.univ : Finset (BoundedSymbol p N)), {toSchneiderSymbol u} := by
      ext s; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        Finset.mem_univ, exists_prop]
      unfold truncSym; split_ifs with hle
      · exact ⟨fun _ ↦ ⟨(⟨s.1.1, s.1.2, hle⟩, s.2), trivial, rfl⟩,
          fun _ h ↦ h⟩
      · exact ⟨fun h ↦ (h rfl).elim,
          fun ⟨u, _, hu⟩ ↦ (hle (hu ▸ u.1.2.2)).elim⟩
    have hdisj : ((Finset.univ : Finset (BoundedSymbol p N)) :
        Set (BoundedSymbol p N)).PairwiseDisjoint
        fun u ↦ ({toSchneiderSymbol u} : Set (SchneiderSymbol p)) := fun u₁ _ u₂ _ hne ↦
      Set.disjoint_singleton.mpr (fun heq ↦ hne (toSchneiderSymbol_injective heq))
    have hsum : (geomCoordMeasure p t).real (truncSym p N ⁻¹' {none})ᶜ =
        1 - (p : ℝ) ^ (-t * (N : ℝ)) := by
      rw [hcompl, measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
      simp_rw [geomCoordMeasure_real_singleton p ht]
      exact sum_boundedSymbol_geomSymbolWeight p t N
    have htot := measureReal_compl (μ := geomCoordMeasure p t)
      (s := truncSym p N ⁻¹' {none}) MeasurableSet.of_discrete
    rw [probReal_univ] at htot
    rw [truncWeight_none]; linarith

private lemma geomSymMeasure_real_truncBlock {t : ℝ} (ht : 0 < t) (N k : ℕ)
    (w : Fin k → Option (BoundedSymbol p N)) :
    (geomSymMeasure p t).real
        ((fun ω : ℕ → SchneiderSymbol p ↦ fun i : Fin k ↦ truncSym p N (ω i.1)) ⁻¹' {w}) =
      ∏ i : Fin k, truncWeight p t N (w i) := by
  let _ := isProbabilityMeasure_geomCoordMeasure p ht
  have hpre : (fun ω : ℕ → SchneiderSymbol p ↦ fun i : Fin k ↦ truncSym p N (ω i.1)) ⁻¹' {w} =
      (Finset.range k : Set ℕ).pi fun j ↦
        if h : j < k then truncSym p N ⁻¹' {w ⟨j, h⟩} else Set.univ := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, mem_coe,
      Finset.mem_range]
    refine ⟨fun hw j hj ↦ by rw [dite_eq_left hj]; exact congrFun hw ⟨j, hj⟩,
      fun hw ↦ funext fun i ↦ ?_⟩
    have hi := hw i.1 i.2; rwa [dite_eq_left i.2] at hi
  rw [Measure.real, geomSymMeasure_def, hpre,
    Measure.infinitePi_pi (fun _ : ℕ ↦ geomCoordMeasure p t) (fun _ _ ↦ MeasurableSet.of_discrete),
    ← Fin.prod_univ_eq_prod_range, ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [dite_eq_left i.isLt, ← Measure.real_def, geomCoordMeasure_preimage_truncSym p ht]

private lemma sum_negMulLog_prod_fin_local {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∑ a : α, f a = 1) (n : ℕ) :
    ∑ w : Fin n → α, Real.negMulLog (∏ i : Fin n, f (w i)) =
      (n : ℝ) * ∑ a : α, Real.negMulLog (f a) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ α), Fintype.sum_prod_type]
    have hstep (a : α) (u : Fin n → α) :
        Real.negMulLog (∏ i : Fin (n + 1), f (Fin.consEquiv (fun _ ↦ α) (a, u) i)) =
          (∏ i : Fin n, f (u i)) * Real.negMulLog (f a) +
            f a * Real.negMulLog (∏ i : Fin n, f (u i)) := by
      rw [show (∏ i : Fin (n + 1), f ((Fin.consEquiv fun _ ↦ α) (a, u) i)) =
          f a * ∏ i : Fin n, f (u i) by
        rw [← Fin.prod_cons]; exact prod_congr rfl fun i _ ↦ Fin.cases rfl (fun _ ↦ rfl) i]
      exact Real.negMulLog_mul _ _
    have hp1 : ∑ u : Fin n → α, ∏ i : Fin n, f (u i) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) ↦ f a)]; simp [hf]
    simp_rw [hstep, sum_add_distrib, ← sum_mul, hp1, one_mul, ← mul_sum, ← sum_mul, hf, one_mul,
      ih, Nat.cast_add, Nat.cast_one]; ring

/-- Exact dynamical partition entropy of the countable Bernoulli equilibrium measure
`geomSymMeasure p t` with respect to the finite cutoff partition `truncPart p N` for $t > 0$. -/
theorem dynamicalPartitionEntropy_geomSymMeasure_truncPart {t : ℝ} (ht : 0 < t) (N : ℕ) :
    dynamicalPartitionEntropy (TauCeti.Probability.shift (SchneiderSymbol p))
        (geomSymMeasure p t) (truncPart p N) =
      ∑ c : Option (BoundedSymbol p N), Real.negMulLog (truncWeight p t N c) := by
  let _ := isProbabilityMeasure_geomSymMeasure p ht
  have hmp := measurePreserving_geomSymMeasure p ht
  refine tendsto_nhds_unique (hmp.tendsto_partitionEntropy_div (truncPart_measurable p N))
    (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_))
  dsimp only
  rw [truncPart_dynamicalRefinement_eq, partitionEntropy_ofFibers_eq]
  simp_rw [geomSymMeasure_real_truncBlock p ht N n]
  rw [sum_negMulLog_prod_fin_local (sum_truncWeight p t N) n,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- Exact Kolmogorov--Sinai entropy of `geomEquilibriumMeasure p t` ($t > 0$) under
`schneiderRestrict p`:
$h_{\nu_t}(T_p) = P(-t \log \psi) + t \log p \cdot \frac{p^t}{p^t - 1}$. -/
theorem kolmogorovSinaiEntropy_geomEquilibriumMeasure {t : ℝ} (ht : 0 < t) :
    kolmogorovSinaiEntropy (schneiderRestrict p) (geomEquilibriumMeasure p t) =
      ENNReal.ofReal (geomPressureReal p t +
        t * Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1))) := by
  let _ := isProbabilityMeasure_geomSymMeasure p ht
  let _ := isProbabilityMeasure_geomEquilibriumMeasure p ht
  have hconj : kolmogorovSinaiEntropy (TauCeti.Probability.shift (SchneiderSymbol p))
      (geomSymMeasure p t) =
      kolmogorovSinaiEntropy (schneiderRestrict p) (geomEquilibriumMeasure p t) :=
    (measurePreserving_geomSymMeasure p ht).kolmogorovSinaiEntropy_congr_equiv
      (measurePreserving_geomEquilibriumMeasure p ht)
      ⟨(codingHomeomorph p).toMeasurableEquiv.measurable, (geomEquilibriumMeasure_def p t).symm⟩
      (semiconj_codingHomeomorph p)
  rw [← hconj, kolmogorovSinaiEntropy_eq_iSup_truncPart p (measurePreserving_geomSymMeasure p ht)]
  simp_rw [dynamicalPartitionEntropy_geomSymMeasure_truncPart p ht]
  let H : ℝ := geomPressureReal p t + t * Real.log p * ((p : ℝ) ^ t / ((p : ℝ) ^ t - 1))
  have hH_sum : HasSum (fun s : SchneiderSymbol p ↦ Real.negMulLog (geomSymbolWeight p t s)) H := by
    have heq : (fun s : SchneiderSymbol p ↦ Real.negMulLog (geomSymbolWeight p t s)) =
        fun s ↦ geomSymbolWeight p t s * geomPressureReal p t +
          t * (geomSymbolWeight p t s * ((s.1.1 : ℝ) * Real.log p)) := by
      funext s; rw [Real.negMulLog, log_geomSymbolWeight p ht s]; ring
    rw [heq]
    have h1 := (hasSum_geomSymbolWeight p ht).mul_right (geomPressureReal p t)
    have h2 := (hasSum_geomSymbolWeight_mul_log p ht).mul_left t
    simpa [H, one_mul, mul_assoc] using h1.add h2
  have hle_N (N : ℕ) :
      ∑ c : Option (BoundedSymbol p N), Real.negMulLog (truncWeight p t N c) ≤ H := by
    let S_N : Finset (SchneiderSymbol p) :=
      Finset.univ.image (toSchneiderSymbol (p := p) (n := N))
    have hPt : ∑ c : Option (BoundedSymbol p N), Real.negMulLog (truncWeight p t N c) =
        Real.negMulLog ((p : ℝ) ^ (-t * (N : ℝ))) +
          ∑ u : BoundedSymbol p N,
            Real.negMulLog (geomSymbolWeight p t (toSchneiderSymbol u)) := by
      rw [Fintype.sum_option, truncWeight_none]; simp_rw [truncWeight_some]
    have hfin_has (g : SchneiderSymbol p → ℝ) :
        HasSum (fun s : SchneiderSymbol p ↦ if s.1.1 ≤ N then g s else 0)
          (∑ u : BoundedSymbol p N, g (toSchneiderSymbol u)) := by
      have hsum_img : ∑ s ∈ S_N, (if s.1.1 ≤ N then g s else 0) =
          ∑ u : BoundedSymbol p N, g (toSchneiderSymbol u) := by
        rw [sum_image fun _ _ _ _ h ↦ toSchneiderSymbol_injective h]
        exact sum_congr rfl fun u _ ↦ ite_eq_left u.1.2.2
      rw [← hsum_img]
      exact hasSum_sum_of_ne_finset_zero fun s hs ↦ ite_eq_right fun hle ↦
        hs (Finset.mem_image.mpr ⟨(⟨s.1.1, s.1.2, hle⟩, s.2), Finset.mem_univ _, rfl⟩)
    have hrem_sum : HasSum (fun s : SchneiderSymbol p ↦
          if s.1.1 ≤ N then (0 : ℝ) else geomSymbolWeight p t s)
        ((p : ℝ) ^ (-t * (N : ℝ))) := by
      have hfin := hfin_has (geomSymbolWeight p t)
      rw [sum_boundedSymbol_geomSymbolWeight p t N] at hfin
      have hsub' := (hasSum_geomSymbolWeight p ht).sub hfin
      rw [sub_sub_cancel] at hsub'
      exact hsub'.congr_fun fun s ↦ by split_ifs <;> ring
    have hrem_ent : HasSum (fun s : SchneiderSymbol p ↦
          if s.1.1 ≤ N then (0 : ℝ) else Real.negMulLog (geomSymbolWeight p t s))
        (H - ∑ u : BoundedSymbol p N,
          Real.negMulLog (geomSymbolWeight p t (toSchneiderSymbol u))) :=
      (hH_sum.sub (hfin_has fun s ↦ Real.negMulLog (geomSymbolWeight p t s))).congr_fun
        fun s ↦ by split_ifs <;> ring
    have hpt_le : ∀ s : SchneiderSymbol p,
        (if s.1.1 ≤ N then (0 : ℝ) else geomSymbolWeight p t s) *
            (-Real.log ((p : ℝ) ^ (-t * (N : ℝ)))) ≤
          if s.1.1 ≤ N then (0 : ℝ) else Real.negMulLog (geomSymbolWeight p t s) := fun s ↦ by
      split_ifs with hle
      · simp
      · have hw_le : geomSymbolWeight p t s ≤ (p : ℝ) ^ (-t * (N : ℝ)) := by
          rw [← hrem_sum.tsum_eq]
          have := hrem_sum.summable.le_tsum s fun u _ ↦ by
            split_ifs
            · exact le_rfl
            · exact (geomSymbolWeight_pos p ht u).le
          simpa [hle] using this
        have hmul := mul_le_mul_of_nonneg_left
          (neg_le_neg (Real.log_le_log (geomSymbolWeight_pos p ht s) hw_le))
          (geomSymbolWeight_pos p ht s).le
        rw [Real.negMulLog]; linarith
    have hmul_sum : HasSum (fun s : SchneiderSymbol p ↦
          (if s.1.1 ≤ N then (0 : ℝ) else geomSymbolWeight p t s) *
            (-Real.log ((p : ℝ) ^ (-t * (N : ℝ)))))
        (Real.negMulLog ((p : ℝ) ^ (-t * (N : ℝ)))) := by
      have h := hrem_sum.mul_right (-Real.log ((p : ℝ) ^ (-t * (N : ℝ))))
      rwa [mul_neg, ← neg_mul, ← Real.negMulLog] at h
    have htail_le := hasSum_le hpt_le hmul_sum hrem_ent
    linarith
  have htend : Tendsto (fun N : ℕ ↦
      ∑ c : Option (BoundedSymbol p N), Real.negMulLog (truncWeight p t N c)) atTop (𝓝 H) := by
    have hpt1 : Tendsto (fun N : ℕ ↦
        ∑ u : BoundedSymbol p N, Real.negMulLog (geomSymbolWeight p t (toSchneiderSymbol u)))
        atTop (𝓝 H) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨S, hS⟩ := Filter.mem_atTop_sets.mp (hH_sum (Metric.ball_mem_nhds H hε))
      refine ⟨S.sup fun s ↦ s.1.1, fun N hN ↦ ?_⟩
      have hsub : S ⊆ Finset.univ.image (toSchneiderSymbol (p := p) (n := N)) := fun s hs ↦
        Finset.mem_image.mpr
          ⟨(⟨s.1.1, s.1.2, (Finset.le_sup hs).trans hN⟩, s.2), Finset.mem_univ _, rfl⟩
      have hball := hS _ hsub
      rwa [Set.mem_preimage, sum_image fun _ _ _ _ h ↦ toSchneiderSymbol_injective h] at hball
    have hpt0 : Tendsto (fun N : ℕ ↦ Real.negMulLog ((p : ℝ) ^ (-t * (N : ℝ)))) atTop (𝓝 0) := by
      have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
      have hr : Tendsto (fun N : ℕ ↦ ((p : ℝ) ^ (-t)) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (zero_lt_one.trans hp1).le _)
          (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr ht))
      have hcomp := (Real.continuous_negMulLog.tendsto 0).comp hr
      rw [Real.negMulLog_zero] at hcomp
      refine hcomp.congr fun N ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-t)) N, ← Real.rpow_mul (zero_lt_one.trans hp1).le]
    have hsum := hpt0.add hpt1
    rw [zero_add] at hsum
    exact hsum.congr fun N ↦ by
      rw [Fintype.sum_option, truncWeight_none]; simp_rw [truncWeight_some]
  refine le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (hle_N N)) ?_
  exact le_of_tendsto ((ENNReal.continuous_ofReal.tendsto H).comp htend)
    (Eventually.of_forall fun N ↦ le_iSup (fun M ↦ ENNReal.ofReal
      (∑ c : Option (BoundedSymbol p M), Real.negMulLog (truncWeight p t M c))) N)

end CountableBernoulliEntropy

end Papers.arxiv_2601_05915
