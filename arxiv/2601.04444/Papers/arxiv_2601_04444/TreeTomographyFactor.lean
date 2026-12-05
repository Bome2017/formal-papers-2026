module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Meghal Gupta, William He,
   Aniruddha Sen, Mihir Singhal, "Nearly Time-Optimal Pure State Tomography with Pauli
   Measurements", arXiv:2601.04444, https://arxiv.org/abs/2601.04444. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04444.TreeTomography
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Level Factorization & Sample Sufficiency for Binary-Tree Tomography

Establishes the level-and-scale product factorization of Algorithm 1 (`buildMeasurementSet`)
paired with Pauli product basis measurements on `|ψ⟩`, together with Lemma
`lem:enough-samples-per-node` (Section 3.2 of `arXiv:2601.04444`).

## Main definitions
- `ScaleData`, `LevelData`, `AllLevelsData`, `allLevelsEquiv`: level-and-scale decomposition of
  Algorithm 1 seeds and measurement outcomes.
- `scaleJointPMF`, `levelJointPMF`, `allLevelsJointPMF`: product PMFs over levels and scales.
- `sliceFromScale`, `allHitsFromScale`, `firstValidGridFromLevel`, `extractParityFromScale`,
  `scaleReconPMF`, `reconstructNodeFromLevel`: level-local views of Algorithm 2's per-node step.

## Main results
- `buildAndMeasure_eq_allLevelsJointPMF`: exact distributional equivalence between flat
  `buildMeasurementSet` + quantum measurements and `allLevelsJointPMF`.
- `reconstructHeightPMF_eq_of_eq_ge`: independence of height-`k` reconstruction from levels
  `< n - k`.
- `enough_samples_per_node`: Lemma `lem:enough-samples-per-node`.
-/

public section

namespace Papers.arxiv_2601_04444

open Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators ENNReal Matrix.Norms.Frobenius

section DimensionHelpers

theorem decodeNodeCode_eqRec {n a b : ℕ} {ε : ℝ} (h : a = b) (c : NodeCode n ε a) :
    decodeNodeCode (h ▸ c) = castQubitState h (decodeNodeCode c) := by
  subst h; exact (castQubitState_rfl _).symm

theorem netCoeff_eqRec {n a b : ℕ} {ε : ℝ} (h : a = b) (g : Fin (gridSize n ε))
    (u : CoeffNetType (Real.sqrt (gridEps n a ε g) / 3)) :
    netCoeff (Real.sqrt (gridEps n b ε g) / 3) (h ▸ u) =
      netCoeff (Real.sqrt (gridEps n a ε g) / 3) u := by
  subst h; rfl

theorem prefixProb_cast {n a b : ℕ} (hab : a = b) (ha : a ≤ n) (hb : b ≤ n)
    (ψ : QubitState n) (z : Fin b → Bool) :
    prefixProb ψ ha (fun i : Fin a ↦ z (finCongr hab i)) = prefixProb ψ hb z := by
  subst hab; rfl

theorem nodeEps_cast {n a b : ℕ} (hab : a = b) (ha : a ≤ n) (hb : b ≤ n)
    (ε : ℝ) (ψ : QubitState n) (z : Fin b → Bool) :
    nodeEps ε ψ ha (fun i : Fin a ↦ z (finCongr hab i)) = nodeEps ε ψ hb z := by
  subst hab; rfl

theorem condPureState_cast {n a b k : ℕ} (hab : a = b) (ha : a ≤ n) (hb : b ≤ n)
    (hka : n - a = k) (hkb : n - b = k) (ψ : QubitState n) (z : Fin b → Bool) :
    castQubitState hka (condPureState ψ ha (fun i : Fin a ↦ z (finCongr hab i))) =
      castQubitState hkb (condPureState ψ hb z) := by
  subst hab; rfl

theorem pauliBasisPOVM_map_parity_cast {a b : ℕ} (h : a = b)
    (P : PauliObs b) {φ : QubitState a} (hφ : ‖φ‖ = 1) :
    ((pauliBasisPOVM (fun j : Fin a ↦ (P (finCongr h j)).toPauliAxis)).measureDensity
      (pureState φ) (isDensityMatrix_pureState hφ)).map
        (fun y ↦ pauliParity P (fun i : Fin b ↦ y (finCongr h.symm i))) =
    (pauliObsPOVM P).measureDensity (pureState (castQubitState h φ))
      (isDensityMatrix_pureState (by rw [norm_castQubitState]; exact hφ)) := by
  subst h
  simpa only [finCongr_refl, Equiv.refl_apply, castQubitState_rfl] using
    pauliBasisPOVM_map_parity (isDensityMatrix_pureState hφ) P

end DimensionHelpers

section LevelFactorization

/-- Raw per-`(ℓ, g)` data: `(Find-Coeffs seed & Pauli queries, N_{ℓ,g} × M_{ℓ,g} bitstrings)`. -/
abbrev ScaleData {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (ℓ : Fin n) (g : Fin (gridSize n ε)) :=
  ((cfg.fcScheme ℓ g).Seed × (Fin (cfg.fcQueries ℓ g) → PauliObs (n - (ℓ + 1) + 1))) ×
    (Fin (cfg.fcQueries ℓ g) → Fin (cfg.reps ℓ g) → (Fin n → Bool))

/-- Raw per-level data across all grid scales `g : Fin (gridSize n ε)`. -/
abbrev LevelData {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε) (ℓ : Fin n) :=
  ∀ g : Fin (gridSize n ε), ScaleData cfg ℓ g

/-- All-levels factored measurement data across `ℓ : Fin n`. -/
abbrev AllLevelsData {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε) :=
  ∀ ℓ : Fin n, LevelData cfg ℓ

/-- Bijection between level-and-scale factored data and flat Algorithm 1 `(seed, raw)`. -/
@[expose] noncomputable def allLevelsEquiv {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε) :
    AllLevelsData cfg ≃ TreeSeed cfg × (Fin cfg.totalMeasurements → (Fin n → Bool)) where
  toFun D :=
    (fun ℓ g ↦ (D ℓ g).1,
     fun idx ↦
       let s := cfg.slotEquiv idx
       (D s.1 s.2.1).2 s.2.2.1 s.2.2.2)
  invFun sr :=
    fun ℓ g ↦ (sr.1 ℓ g, fun q r ↦ sr.2 (cfg.slotEquiv.symm ⟨ℓ, g, (q, r)⟩))
  left_inv D := by
    funext ℓ g
    apply Prod.ext
    · rfl
    · funext q r
      dsimp only
      rw [Equiv.apply_symm_apply]
  right_inv sr := by
    rcases sr with ⟨seed, raw⟩
    apply Prod.ext
    · rfl
    · funext idx
      dsimp only
      rw [Equiv.symm_apply_apply]

/-- Joint PMF of `(seed, Ps, outcomes)` at a single `(ℓ, g)`. -/
@[expose] noncomputable def scaleJointPMF {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (ψ : QubitState n) (hψ : ‖ψ‖ = 1) (ℓ : Fin n) (g : Fin (gridSize n ε)) :
    PMF (ScaleData cfg ℓ g) :=
  (cfg.fcScheme ℓ g).queryDist.bind fun sq ↦
    (Cslib.Probability.PMF.pi (fun q : Fin (cfg.fcQueries ℓ g) ↦
      Cslib.Probability.PMF.pi (fun _ : Fin (cfg.reps ℓ g) ↦
        (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
          (pureState ψ) (isDensityMatrix_pureState hψ)))).map (sq, ·)

theorem scaleJointPMF_eq_bind {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (ψ : QubitState n) (hψ : ‖ψ‖ = 1) (ℓ : Fin n) (g : Fin (gridSize n ε)) :
    scaleJointPMF cfg ψ hψ ℓ g =
      (cfg.fcScheme ℓ g).queryDist.bind fun sq ↦
        (Cslib.Probability.PMF.pi (fun q : Fin (cfg.fcQueries ℓ g) ↦
          Cslib.Probability.PMF.pi (fun _ : Fin (cfg.reps ℓ g) ↦
            (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
              (pureState ψ) (isDensityMatrix_pureState hψ)))).map (sq, ·) := by
  rfl

/-- Product PMF over all scales `g : Fin (gridSize n ε)` at level `ℓ`. -/
@[expose] noncomputable def levelJointPMF {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (ψ : QubitState n) (hψ : ‖ψ‖ = 1) (ℓ : Fin n) : PMF (LevelData cfg ℓ) :=
  Cslib.Probability.PMF.pi (fun g ↦ scaleJointPMF cfg ψ hψ ℓ g)

theorem levelJointPMF_eq_pi {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (ψ : QubitState n) (hψ : ‖ψ‖ = 1) (ℓ : Fin n) :
    levelJointPMF cfg ψ hψ ℓ = Cslib.Probability.PMF.pi (fun g ↦ scaleJointPMF cfg ψ hψ ℓ g) := by
  rfl

/-- Product PMF over all levels `ℓ : Fin n`. -/
@[expose] noncomputable def allLevelsJointPMF {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (ψ : QubitState n) (hψ : ‖ψ‖ = 1) : PMF (AllLevelsData cfg) :=
  Cslib.Probability.PMF.pi (fun ℓ ↦ levelJointPMF cfg ψ hψ ℓ)

theorem allLevelsJointPMF_eq_pi {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (ψ : QubitState n) (hψ : ‖ψ‖ = 1) :
    allLevelsJointPMF cfg ψ hψ = Cslib.Probability.PMF.pi (fun ℓ ↦ levelJointPMF cfg ψ hψ ℓ) := by
  rfl

theorem buildAndMeasure_eq_allLevelsJointPMF {n : ℕ} {ε : ℝ}
    (cfg : TreeTomographyConfig n ε) (ψ : QubitState n) (hψ : ‖ψ‖ = 1) :
    ((buildMeasurementSet cfg).bind fun sb ↦
      (Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
        (pauliBasisPOVM (sb.2 idx)).measureDensity (pureState ψ)
          (isDensityMatrix_pureState hψ))).map fun raw ↦ (sb.1, raw)) =
    (allLevelsJointPMF cfg ψ hψ).map (allLevelsEquiv cfg) := by
  classical
  ext ⟨seed, raw⟩
  rw [Cslib.Probability.PMF.map_equiv_apply, buildMeasurementSet_eq_map]
  rw [PMF.bind_map, PMF.bind_apply, tsum_fintype]
  have h_lhs_term : ∀ sd : TreeSeed cfg,
      (Cslib.Probability.PMF.pi (fun ℓ : Fin n ↦
          Cslib.Probability.PMF.pi (fun g : Fin (gridSize n ε) ↦
            (cfg.fcScheme ℓ g).queryDist)) sd) *
        ((Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
          (pauliBasisPOVM (levelQueryBasis (cfg.slotEquiv idx).1
            ((sd (cfg.slotEquiv idx).1 (cfg.slotEquiv idx).2.1).2
              (cfg.slotEquiv idx).2.2.1))).measureDensity (pureState ψ)
            (isDensityMatrix_pureState hψ))).map fun r ↦ (sd, r)) (seed, raw) =
      if sd = seed then
        (∏ ℓ : Fin n, ∏ g : Fin (gridSize n ε), (cfg.fcScheme ℓ g).queryDist (seed ℓ g)) *
        ∏ idx : Fin cfg.totalMeasurements,
          (pauliBasisPOVM (levelQueryBasis (cfg.slotEquiv idx).1
            ((seed (cfg.slotEquiv idx).1 (cfg.slotEquiv idx).2.1).2
              (cfg.slotEquiv idx).2.2.1))).measureDensity (pureState ψ)
            (isDensityMatrix_pureState hψ) (raw idx)
      else 0 := by
    intro sd
    by_cases hsd : sd = seed
    · subst hsd
      simp only [↓reduceIte]
      have hinj : Function.Injective (fun r : Fin cfg.totalMeasurements → (Fin n → Bool) ↦
          (sd, r)) := fun _ _ h ↦ (Prod.mk.inj h).2
      rw [Cslib.Probability.PMF.map_apply_of_injective _ hinj,
        Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply]
      simp_rw [Cslib.Probability.PMF.pi_apply]
    · simp only [hsd, ↓reduceIte]
      have hzero : ((Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
          (pauliBasisPOVM (levelQueryBasis (cfg.slotEquiv idx).1
            ((sd (cfg.slotEquiv idx).1 (cfg.slotEquiv idx).2.1).2
              (cfg.slotEquiv idx).2.2.1))).measureDensity (pureState ψ)
            (isDensityMatrix_pureState hψ))).map fun r ↦ (sd, r)) (seed, raw) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero (fun r _ ↦ ?_)
        have hne : (seed, raw) ≠ (sd, r) := fun h ↦ hsd (Prod.mk.inj h).1.symm
        simp [hne]
      rw [hzero, mul_zero]
  have h_lhs_sum :
      (∑ sd : TreeSeed cfg,
        (Cslib.Probability.PMF.pi (fun ℓ : Fin n ↦
            Cslib.Probability.PMF.pi (fun g : Fin (gridSize n ε) ↦
              (cfg.fcScheme ℓ g).queryDist)) sd) *
          ((Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
            (pauliBasisPOVM (levelQueryBasis (cfg.slotEquiv idx).1
              ((sd (cfg.slotEquiv idx).1 (cfg.slotEquiv idx).2.1).2
                (cfg.slotEquiv idx).2.2.1))).measureDensity (pureState ψ)
              (isDensityMatrix_pureState hψ))).map fun r ↦ (sd, r)) (seed, raw)) =
      (∏ ℓ : Fin n, ∏ g : Fin (gridSize n ε), (cfg.fcScheme ℓ g).queryDist (seed ℓ g)) *
      ∏ idx : Fin cfg.totalMeasurements,
        (pauliBasisPOVM (levelQueryBasis (cfg.slotEquiv idx).1
          ((seed (cfg.slotEquiv idx).1 (cfg.slotEquiv idx).2.1).2
            (cfg.slotEquiv idx).2.2.1))).measureDensity (pureState ψ)
          (isDensityMatrix_pureState hψ) (raw idx) := by
    simp_rw [h_lhs_term]
    simp
  change (∑ sd : TreeSeed cfg,
      (Cslib.Probability.PMF.pi (fun ℓ : Fin n ↦
          Cslib.Probability.PMF.pi (fun g : Fin (gridSize n ε) ↦
            (cfg.fcScheme ℓ g).queryDist)) sd) *
        ((Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
          (pauliBasisPOVM (levelQueryBasis (cfg.slotEquiv idx).1
            ((sd (cfg.slotEquiv idx).1 (cfg.slotEquiv idx).2.1).2
              (cfg.slotEquiv idx).2.2.1))).measureDensity (pureState ψ)
            (isDensityMatrix_pureState hψ))).map fun r ↦ (sd, r)) (seed, raw)) = _
  rw [h_lhs_sum]
  unfold allLevelsJointPMF levelJointPMF scaleJointPMF
  rw [Cslib.Probability.PMF.pi_apply]
  have h_rhs_each : ∀ ℓ : Fin n,
      (Cslib.Probability.PMF.pi (fun g : Fin (gridSize n ε) ↦
        (cfg.fcScheme ℓ g).queryDist.bind fun sq ↦
          (Cslib.Probability.PMF.pi (fun q : Fin (cfg.fcQueries ℓ g) ↦
            Cslib.Probability.PMF.pi (fun _ : Fin (cfg.reps ℓ g) ↦
              (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
                (pureState ψ) (isDensityMatrix_pureState hψ)))).map (sq, ·)))
        ((allLevelsEquiv cfg).symm (seed, raw) ℓ) =
      (∏ g : Fin (gridSize n ε), (cfg.fcScheme ℓ g).queryDist (seed ℓ g)) *
      (∏ g : Fin (gridSize n ε), ∏ q : Fin (cfg.fcQueries ℓ g), ∏ r : Fin (cfg.reps ℓ g),
        (pauliBasisPOVM (levelQueryBasis ℓ ((seed ℓ g).2 q))).measureDensity
          (pureState ψ) (isDensityMatrix_pureState hψ)
          (raw (cfg.slotEquiv.symm ⟨ℓ, g, (q, r)⟩))) := by
    intro ℓ
    rw [Cslib.Probability.PMF.pi_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun g _ ↦ ?_)
    rw [Cslib.Probability.PMF.bind_map_prodMk_apply]
    dsimp only [allLevelsEquiv, Equiv.coe_fn_symm_mk]
    rw [Cslib.Probability.PMF.pi_apply]
    simp_rw [Cslib.Probability.PMF.pi_apply]
  simp_rw [h_rhs_each]
  rw [Finset.prod_mul_distrib]
  congr 1
  have h_reindex := Fintype.prod_equiv cfg.slotEquiv
    (fun idx : Fin cfg.totalMeasurements ↦
      (pauliBasisPOVM (levelQueryBasis (cfg.slotEquiv idx).1
        ((seed (cfg.slotEquiv idx).1 (cfg.slotEquiv idx).2.1).2
          (cfg.slotEquiv idx).2.2.1))).measureDensity (pureState ψ)
        (isDensityMatrix_pureState hψ) (raw idx))
    (fun s : MeasurementSlot cfg ↦
      (pauliBasisPOVM (levelQueryBasis s.1 ((seed s.1 s.2.1).2 s.2.2.1))).measureDensity
        (pureState ψ) (isDensityMatrix_pureState hψ) (raw (cfg.slotEquiv.symm s)))
    (fun idx ↦ by rw [Equiv.symm_apply_apply])
  rw [h_reindex, Fintype.prod_sigma]
  refine Finset.prod_congr rfl (fun ℓ _ ↦ ?_)
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl (fun g _ ↦ ?_)
  rw [Fintype.prod_prod_type]

/-! ### Level-local views of Algorithm 2's per-node operations -/

/-- Slice of `(prefix, suffix)` outcomes for query slot `q` extracted directly from `ScaleData`. -/
@[expose] noncomputable def sliceFromScale {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    {ℓ : Fin n} {g : Fin (gridSize n ε)} (d : ScaleData cfg ℓ g)
    (q : Fin (cfg.fcQueries ℓ g)) :
    Fin (cfg.reps ℓ g) → (Fin ℓ → Bool) × (Fin (n - ℓ) → Bool) :=
  fun r ↦ prefixSplitEquiv (Nat.le_of_lt ℓ.2) (d.2 q r)

/-- Boolean predicate that every query slot `q` in `ScaleData` records at least one hit for
prefix `x`. -/
@[expose] noncomputable def allHitsFromScale {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    {ℓ : Fin n} {g : Fin (gridSize n ε)} (d : ScaleData cfg ℓ g) (x : Fin ℓ → Bool) : Bool :=
  decide (∀ q : Fin (cfg.fcQueries ℓ g), (firstHit x (sliceFromScale cfg d q)).isSome)

theorem allHitsFromScale_eq_true_iff {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    {ℓ : Fin n} {g : Fin (gridSize n ε)} (d : ScaleData cfg ℓ g) (x : Fin ℓ → Bool) :
    allHitsFromScale cfg d x = true ↔
      ∀ q : Fin (cfg.fcQueries ℓ g), (firstHit x (sliceFromScale cfg d q)).isSome := by
  unfold allHitsFromScale
  simp only [decide_eq_true_eq]

/-- First grid scale `g` (in increasing order) at which `allHitsFromScale` succeeds for prefix `x`
within level-local data `L : LevelData cfg ℓ`. -/
@[expose] noncomputable def firstValidGridFromLevel {n : ℕ} {ε : ℝ}
    (cfg : TreeTomographyConfig n ε) {ℓ : Fin n} (L : LevelData cfg ℓ) (x : Fin ℓ → Bool) :
    Option (Fin (gridSize n ε)) :=
  if h : ∃ g : Fin (gridSize n ε), allHitsFromScale cfg (L g) x = true then
    some (Fin.find (fun g ↦ allHitsFromScale cfg (L g) x = true) h)
  else none

/-- First-hit Pauli parity readouts for prefix `x` extracted directly from `ScaleData`. -/
@[expose] noncomputable def extractParityFromScale {n : ℕ} {ε : ℝ}
    (cfg : TreeTomographyConfig n ε) {ℓ : Fin n} {g : Fin (gridSize n ε)}
    (d : ScaleData cfg ℓ g) (x : Fin ℓ → Bool) : Fin (cfg.fcQueries ℓ g) → Bool :=
  fun q ↦
    match firstHit x (sliceFromScale cfg d q) with
    | some y =>
        pauliParity (d.1.2 q)
          (fun i : Fin (n - (ℓ + 1) + 1) ↦ y (finCongr (level_sub_add_one ℓ) i))
    | none => false

theorem extractParityFromScale_eq_of_firstHit {n : ℕ} {ε : ℝ}
    (cfg : TreeTomographyConfig n ε) {ℓ : Fin n} {g : Fin (gridSize n ε)}
    (d : ScaleData cfg ℓ g) (x : Fin ℓ → Bool) (q : Fin (cfg.fcQueries ℓ g))
    {y : Fin (n - ℓ) → Bool} (hy : firstHit x (sliceFromScale cfg d q) = some y) :
    extractParityFromScale cfg d x q =
      pauliParity (d.1.2 q)
        (fun i : Fin (n - (ℓ + 1) + 1) ↦ y (finCongr (level_sub_add_one ℓ) i)) := by
  unfold extractParityFromScale
  rw [hy]

/-- Single-scale `Find-Coeffs` reconstruction distribution for node `x` using only `ScaleData` at
`(ℓ, g)`. -/
@[expose] noncomputable def scaleReconPMF {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    {ℓ : Fin n} {g : Fin (gridSize n ε)} (d : ScaleData cfg ℓ g) (x : Fin ℓ → Bool)
    (c₀ c₁ : NodeCode n ε (n - (ℓ + 1))) : PMF (NodeCode n ε (n - (ℓ + 1) + 1)) :=
  let φ₀ := decodeNodeCode c₀
  let φ₁ := decodeNodeCode c₁
  let eps' := gridEps n ℓ ε g
  let cand := gluingCandidates eps' φ₀ φ₁
  let hcand := gluingCandidates_isDensityMatrix eps'
    (norm_decodeNodeCode c₀) (norm_decodeNodeCode c₁)
  let xs := extractParityFromScale cfg d x
  (Cslib.Probability.PMF.pi (fun u : CoeffNetType (Real.sqrt eps' / 3) ↦
    Cslib.Probability.PMF.pi (fun q : Fin (cfg.fcQueries ℓ g) ↦
      (pauliObsPOVM (d.1.2 q)).measureDensity (cand u) (hcand u)))).map fun ys ↦
    let _ : Nonempty (CoeffNetType (Real.sqrt eps' / 3)) :=
      ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)⟩
    let uHat := argminFin (fun u ↦ (cfg.fcScheme ℓ g).estimate d.1.1 d.1.2 xs (ys u))
    .glue g ((level_inv_sub ℓ).symm ▸ uHat) c₀ c₁

theorem scaleReconPMF_eq_map {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    {ℓ : Fin n} {g : Fin (gridSize n ε)} (d : ScaleData cfg ℓ g) (x : Fin ℓ → Bool)
    (c₀ c₁ : NodeCode n ε (n - (ℓ + 1))) :
    scaleReconPMF cfg d x c₀ c₁ =
      let φ₀ := decodeNodeCode c₀
      let φ₁ := decodeNodeCode c₁
      let eps' := gridEps n ℓ ε g
      let cand := gluingCandidates eps' φ₀ φ₁
      let hcand := gluingCandidates_isDensityMatrix eps'
        (norm_decodeNodeCode c₀) (norm_decodeNodeCode c₁)
      let xs := extractParityFromScale cfg d x
      (Cslib.Probability.PMF.pi (fun u : CoeffNetType (Real.sqrt eps' / 3) ↦
        Cslib.Probability.PMF.pi (fun q : Fin (cfg.fcQueries ℓ g) ↦
          (pauliObsPOVM (d.1.2 q)).measureDensity (cand u) (hcand u)))).map fun ys ↦
        let _ : Nonempty (CoeffNetType (Real.sqrt eps' / 3)) :=
          ⟨(⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)⟩
        let uHat := argminFin (fun u ↦ (cfg.fcScheme ℓ g).estimate d.1.1 d.1.2 xs (ys u))
        .glue g ((level_inv_sub ℓ).symm ▸ uHat) c₀ c₁ := by
  rfl

/-- Level-local per-node reconstruction distribution for node `x` using only `LevelData cfg ℓ`. -/
@[expose] noncomputable def reconstructNodeFromLevel {n : ℕ} {ε : ℝ}
    (cfg : TreeTomographyConfig n ε) {ℓ : Fin n} (L : LevelData cfg ℓ) (x : Fin ℓ → Bool)
    (c₀ c₁ : NodeCode n ε (n - (ℓ + 1))) : PMF (NodeCode n ε (n - (ℓ + 1) + 1)) :=
  match firstValidGridFromLevel cfg L x with
  | none => PMF.pure .fallback
  | some g => scaleReconPMF cfg (L g) x c₀ c₁

theorem reconstructNodeFromLevel_eq_of_some {n : ℕ} {ε : ℝ}
    (cfg : TreeTomographyConfig n ε) {ℓ : Fin n} (L : LevelData cfg ℓ) (x : Fin ℓ → Bool)
    (c₀ c₁ : NodeCode n ε (n - (ℓ + 1))) {g : Fin (gridSize n ε)}
    (hg : firstValidGridFromLevel cfg L x = some g) :
    reconstructNodeFromLevel cfg L x c₀ c₁ = scaleReconPMF cfg (L g) x c₀ c₁ := by
  unfold reconstructNodeFromLevel
  rw [hg]

theorem sliceSlotOutcomes_allLevelsEquiv {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (D : AllLevelsData cfg) (ℓ : Fin n) (g : Fin (gridSize n ε)) (q : Fin (cfg.fcQueries ℓ g)) :
    sliceSlotOutcomes cfg (allLevelsEquiv cfg D).2 ℓ g q = sliceFromScale cfg (D ℓ g) q := by
  funext r
  rw [sliceSlotOutcomes_apply]
  unfold sliceFromScale
  simp only [allLevelsEquiv, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply]

theorem slotBlockHasAllHits_allLevelsEquiv {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (D : AllLevelsData cfg) (ℓ : Fin n) (g : Fin (gridSize n ε)) (x : Fin ℓ → Bool) :
    slotBlockHasAllHits cfg (allLevelsEquiv cfg D).2 ℓ g x = allHitsFromScale cfg (D ℓ g) x := by
  rw [slotBlockHasAllHits_eq_decide]
  unfold allHitsFromScale
  simp_rw [sliceSlotOutcomes_allLevelsEquiv]

theorem firstValidGrid_allLevelsEquiv {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (D : AllLevelsData cfg) (ℓ : Fin n) (x : Fin ℓ → Bool) :
    firstValidGrid cfg (allLevelsEquiv cfg D).2 ℓ x = firstValidGridFromLevel cfg (D ℓ) x := by
  rw [firstValidGrid_eq_dite]
  unfold firstValidGridFromLevel
  simp_rw [slotBlockHasAllHits_allLevelsEquiv]

theorem extractParityHits_allLevelsEquiv {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (D : AllLevelsData cfg) (ℓ : Fin n) (g : Fin (gridSize n ε)) (x : Fin ℓ → Bool) :
    extractParityHits cfg (allLevelsEquiv cfg D).1 (allLevelsEquiv cfg D).2 ℓ g x =
      extractParityFromScale cfg (D ℓ g) x := by
  funext q
  rw [extractParityHits_apply]
  unfold extractParityFromScale
  rw [sliceSlotOutcomes_allLevelsEquiv]
  rfl

theorem reconstructNodePMF_allLevelsEquiv {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (D : AllLevelsData cfg) (ℓ : Fin n) (x : Fin ℓ → Bool)
    (c₀ c₁ : NodeCode n ε (n - (ℓ + 1))) :
    reconstructNodePMF cfg (allLevelsEquiv cfg D).1 (allLevelsEquiv cfg D).2 ℓ x c₀ c₁ =
      reconstructNodeFromLevel cfg (D ℓ) x c₀ c₁ := by
  rw [reconstructNodePMF_eq_match]
  unfold reconstructNodeFromLevel
  rw [firstValidGrid_allLevelsEquiv]
  cases firstValidGridFromLevel cfg (D ℓ) x with
  | none => rfl
  | some g =>
      dsimp only [scaleReconPMF]
      rw [extractParityHits_allLevelsEquiv]
      rfl

theorem firstValidGridFromLevel_spec {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    {ℓ : Fin n} (L : LevelData cfg ℓ) (x : Fin ℓ → Bool) {g₀ : Fin (gridSize n ε)}
    (hg₀ : allHitsFromScale cfg (L g₀) x = true) :
    ∃ g : Fin (gridSize n ε), firstValidGridFromLevel cfg L x = some g ∧
      allHitsFromScale cfg (L g) x = true ∧ g ≤ g₀ := by
  have hex : ∃ g, allHitsFromScale cfg (L g) x = true := ⟨g₀, hg₀⟩
  let g := Fin.find (fun g ↦ allHitsFromScale cfg (L g) x = true) hex
  have hfg : firstValidGridFromLevel cfg L x = some g := by
    unfold firstValidGridFromLevel
    simp only [hex, ↓reduceDIte]
    rfl
  refine ⟨g, hfg, Fin.find_spec hex, ?_⟩
  by_contra hlt
  push Not at hlt
  exact Fin.find_min hex hlt hg₀

theorem reconstructHeightPMF_eq_of_eq_ge {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (D₁ D₂ : AllLevelsData cfg) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (∀ ℓ : Fin n, n - k ≤ (ℓ : ℕ) → D₁ ℓ = D₂ ℓ) →
      reconstructHeightPMF cfg (allLevelsEquiv cfg D₁).1 (allLevelsEquiv cfg D₁).2 k hk =
        reconstructHeightPMF cfg (allLevelsEquiv cfg D₂).1 (allLevelsEquiv cfg D₂).2 k hk
  | 0, hk, _ => by
      rw [reconstructHeightPMF_zero, reconstructHeightPMF_zero]
  | k + 1, hk, heq => by
      rw [reconstructHeightPMF_succ, reconstructHeightPMF_succ]
      have ih := reconstructHeightPMF_eq_of_eq_ge cfg D₁ D₂ k (Nat.le_of_succ_le hk)
        (fun ℓ hℓ ↦ heq ℓ (by omega))
      rw [ih]
      congr 1
      funext childCodes
      dsimp only
      congr 1
      funext x
      set ℓ : Fin n := ⟨n - (k + 1), height_level_lt hk⟩
      have hℓ_eq : D₁ ℓ = D₂ ℓ := heq ℓ (by dsimp only [ℓ]; omega)
      congr 1
      rw [reconstructNodePMF_allLevelsEquiv, reconstructNodePMF_allLevelsEquiv, hℓ_eq]

end LevelFactorization

section EnoughSamplesLemma

theorem singleScale_missingHit_prob_le {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (cfg : TreeTomographyConfig n ε)
    (hreps : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
        Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) ≤
        (cfg.reps ℓ g : ℝ))
    {ψ : QubitState n} (hψ : ‖ψ‖ = 1) (ℓ : Fin n) (g : Fin (gridSize n ε))
    (x : Fin ℓ → Bool) (hpx : 0 < prefixProb ψ (Nat.le_of_lt ℓ.2) x)
    (hg_ge : (1 / 200 : ℝ) * nodeEps ε ψ (Nat.le_of_lt ℓ.2) x ≤ gridEps n ℓ ε g) :
    ((scaleJointPMF cfg ψ hψ ℓ g).toOuterMeasure
      {d | allHitsFromScale cfg d x = false}).toReal ≤ 1 / (12 * (2 ^ n : ℝ)) := by
  classical
  set M := cfg.fcQueries ℓ g
  set N := cfg.reps ℓ g
  set px := prefixProb ψ (Nat.le_of_lt ℓ.2) x
  have hpx_le1 : px ≤ 1 := prefixProb_le_one hψ (Nat.le_of_lt ℓ.2) x
  have hpxN_ge : Real.log (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ)) ≤ px * (N : ℝ) := by
    have hcoeff : 1 ≤ px * (200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ)) := by
      have h2l_pos : (0 : ℝ) < (2 ^ (ℓ : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hg_ge
        (by positivity : 0 ≤ px * (200 / ε) * (2 ^ (ℓ : ℕ) : ℝ))
      have hl : px * (200 / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
          ((1 / 200 : ℝ) * nodeEps ε ψ (Nat.le_of_lt ℓ.2) x) = 1 := by
        rw [nodeEps_eq]
        dsimp only [px]
        field_simp [hε0.ne', h2l_pos.ne', hpx.ne']
        exact div_self hpx.ne'
      have hr : px * (200 / ε) * (2 ^ (ℓ : ℕ) : ℝ) * gridEps n ℓ ε g =
          px * (200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ)) := by ring
      linarith only [hmul, hl, hr]
    have hlog_nn : 0 ≤ Real.log (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      have h2n : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
      have hm1 : (1 : ℝ) ≤ ((max 1 M : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 M
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left (hreps ℓ g) hpx.le
    have h2 : px * (200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
        Real.log (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ))) =
        (px * (200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ))) *
          Real.log (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ)) := by ring
    have h3 : 1 * Real.log (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ)) ≤
        (px * (200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ))) *
          Real.log (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff hlog_nn
    linarith only [h1, h2, h3]
  have hexp_le : (1 - px) ^ N ≤ 1 / (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ)) := by
    refine (one_sub_pow_le_exp hpx_le1 N).trans ?_
    have hpos : 0 < 12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ) := by
      have hm1 : (0 : ℝ) < ((max 1 M : ℕ) : ℝ) := by
        have : 1 ≤ max 1 M := le_max_left 1 M
        exact_mod_cast (by omega : 0 < max 1 M)
      positivity
    calc Real.exp (-(px * (N : ℝ)))
        ≤ Real.exp (-Real.log (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ))) :=
          Real.exp_le_exp.mpr (neg_le_neg hpxN_ge)
      _ = (Real.exp (Real.log (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ))))⁻¹ := Real.exp_neg _
      _ = (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ))⁻¹ := by rw [Real.exp_log hpos]
      _ = 1 / (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ)) := (one_div _).symm
  unfold scaleJointPMF
  have hbound_enn :
      (((cfg.fcScheme ℓ g).queryDist.bind fun sq ↦
        (Cslib.Probability.PMF.pi (fun q : Fin M ↦
          Cslib.Probability.PMF.pi (fun _ : Fin N ↦
            (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
              (pureState ψ) (isDensityMatrix_pureState hψ)))).map (sq, ·)).toOuterMeasure
        {d | allHitsFromScale cfg d x = false}) ≤
      ENNReal.ofReal (1 / (12 * (2 ^ n : ℝ))) := by
    apply Cslib.Probability.PMF.toOuterMeasure_bind_le
    intro sq
    rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [PMF.toOuterMeasure_map_apply]
    set p_raw := Cslib.Probability.PMF.pi (fun q : Fin M ↦
      Cslib.Probability.PMF.pi (fun _ : Fin N ↦
        (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
          (pureState ψ) (isDensityMatrix_pureState hψ)))
    let bad_q : Fin M → Set (Fin M → Fin N → (Fin n → Bool)) := fun q ↦
      {rawLG | firstHit x (fun r ↦ prefixSplitEquiv (Nat.le_of_lt ℓ.2) (rawLG q r)) = none}
    have hsub : ((sq, ·) ⁻¹' {d | allHitsFromScale cfg d x = false}) ⊆
        ⋃ q ∈ (Finset.univ : Finset (Fin M)), bad_q q := by
      intro rawLG hmem
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, allHitsFromScale,
        decide_eq_false_iff_not, not_forall, Option.not_isSome_iff_eq_none] at hmem
      rcases hmem with ⟨q, hq⟩
      exact Set.mem_biUnion (Finset.mem_univ q) hq
    have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top p_raw _)
      (toOuterMeasure_ne_top p_raw _)).mpr (p_raw.toOuterMeasure.mono hsub)
    refine hmono.trans ?_
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le p_raw Finset.univ
      bad_q).trans ?_
    have h_each_q : ∀ q : Fin M, (p_raw.toOuterMeasure (bad_q q)).toReal = (1 - px) ^ N := by
      intro q
      let joint_q : PMF ((Fin ℓ → Bool) × (Fin (n - ℓ) → Bool)) :=
        ((pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity (pureState ψ)
          (isDensityMatrix_pureState hψ)).map (prefixSplitEquiv (Nat.le_of_lt ℓ.2))
      have hmap_q : p_raw.map (fun rawLG r ↦ prefixSplitEquiv (Nat.le_of_lt ℓ.2) (rawLG q r)) =
          Cslib.Probability.PMF.pi (fun _ : Fin N ↦ joint_q) := by
        have hcomp :
            (fun rawLG : Fin M → Fin N → (Fin n → Bool) ↦
              fun r : Fin N ↦ prefixSplitEquiv (Nat.le_of_lt ℓ.2) (rawLG q r)) =
            (fun row : Fin N → (Fin n → Bool) ↦
              fun r : Fin N ↦ prefixSplitEquiv (Nat.le_of_lt ℓ.2) (row r)) ∘
            (fun rawLG : Fin M → Fin N → (Fin n → Bool) ↦ rawLG q) := rfl
        rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.pi_map_eval]
        exact (Cslib.Probability.PMF.pi_map _ _).symm
      have hmeas_eq : p_raw.toOuterMeasure (bad_q q) =
          (Cslib.Probability.PMF.pi (fun _ : Fin N ↦ joint_q)).toOuterMeasure
            {s | firstHit x s = none} := by
        rw [← hmap_q, PMF.toOuterMeasure_map_apply]
        rfl
      rw [hmeas_eq]
      refine firstHit_none_prob x joint_q px ?_ N
      have hsum_y : ∑ y : Fin (n - ℓ) → Bool, (joint_q (x, y)).toReal = px := by
        set Q_x := (pauliBasisPOVM (fun j : Fin (n - ℓ) ↦
          ((sq.2 q) (finCongr (by omega : n - ℓ = n - (ℓ + 1) + 1) j)).toPauliAxis)).measureDensity
            (pureState (condPureState ψ (Nat.le_of_lt ℓ.2) x))
            (isDensityMatrix_pureState (norm_condPureState ψ (Nat.le_of_lt ℓ.2) x))
        have hterm : ∀ y : Fin (n - ℓ) → Bool,
            (joint_q (x, y)).toReal = px * (Q_x y).toReal := by
          intro y
          dsimp only [joint_q, Q_x]
          rw [levelQueryBasis_measure_split ℓ (sq.2 q) hψ x y, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (prefixProb_nonneg ψ (Nat.le_of_lt ℓ.2) x)]
        simp_rw [hterm, ← Finset.mul_sum]
        have hQ1 : ∑ y : Fin (n - ℓ) → Bool, (Q_x y).toReal = 1 := by
          have h1 := Cslib.Probability.PMF.toOuterMeasure_apply_toReal Q_x Set.univ
          have h2 : Q_x.toOuterMeasure Set.univ = 1 := by
            simpa using Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal Q_x Set.univ
          rw [h2, ENNReal.toReal_one] at h1
          simpa using h1.symm
        rw [hQ1, mul_one]
      exact hsum_y.symm
    simp_rw [h_each_q]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hM_le_max : (M : ℝ) ≤ ((max 1 M : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 M
    have hmax_pos : (0 : ℝ) < ((max 1 M : ℕ) : ℝ) := by
      have : 1 ≤ max 1 M := le_max_left 1 M
      exact_mod_cast (by omega : 0 < max 1 M)
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    calc (M : ℝ) * (1 - px) ^ N
        ≤ (M : ℝ) * (1 / (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg M)
      _ ≤ ((max 1 M : ℕ) : ℝ) * (1 / (12 * (2 ^ n : ℝ) * ((max 1 M : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hM_le_max (by positivity)
      _ = 1 / (12 * (2 ^ n : ℝ)) := by field_simp [hmax_pos.ne', h2n_pos.ne']
  calc (((cfg.fcScheme ℓ g).queryDist.bind fun sq ↦
        (Cslib.Probability.PMF.pi (fun q : Fin M ↦
          Cslib.Probability.PMF.pi (fun _ : Fin N ↦
            (pauliBasisPOVM (levelQueryBasis ℓ (sq.2 q))).measureDensity
              (pureState ψ) (isDensityMatrix_pureState hψ)))).map (sq, ·)).toOuterMeasure
        {d | allHitsFromScale cfg d x = false}).toReal
      ≤ (ENNReal.ofReal (1 / (12 * (2 ^ n : ℝ)))).toReal :=
        (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hbound_enn
    _ = 1 / (12 * (2 ^ n : ℝ)) := ENNReal.toReal_ofReal (by positivity)

theorem enough_samples_per_node_level {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (cfg : TreeTomographyConfig n ε)
    (hreps : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
        Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) ≤
        (cfg.reps ℓ g : ℝ))
    {ψ : QubitState n} (hψ : ‖ψ‖ = 1) (ℓ : Fin n) (x : Fin ℓ → Bool)
    (hpx : 0 < prefixProb ψ (Nat.le_of_lt ℓ.2) x)
    (heps_lt : nodeEps ε ψ (Nat.le_of_lt ℓ.2) x < 2) :
    ((levelJointPMF cfg ψ hψ ℓ).toOuterMeasure
      {L | ¬ ∃ g : Fin (gridSize n ε),
        firstValidGridFromLevel cfg L x = some g ∧
          gridEps n ℓ ε g ≤ (1 / 100 : ℝ) * nodeEps ε ψ (Nat.le_of_lt ℓ.2) x}).toReal ≤
      1 / (12 * (2 ^ n : ℝ)) := by
  rcases exists_gridEps_in_window (Nat.le_of_lt ℓ.2) hψ hε0 hpx heps_lt with
    ⟨g₀, hg₀_ge, hg₀_le⟩
  have hsub :
      {L : LevelData cfg ℓ | ¬ ∃ g : Fin (gridSize n ε),
        firstValidGridFromLevel cfg L x = some g ∧
          gridEps n ℓ ε g ≤ (1 / 100 : ℝ) * nodeEps ε ψ (Nat.le_of_lt ℓ.2) x} ⊆
      {L : LevelData cfg ℓ | allHitsFromScale cfg (L g₀) x = false} := by
    intro L hL
    simp only [Set.mem_ofPred_eq] at hL ⊢
    cases hhit : allHitsFromScale cfg (L g₀) x with
    | false => rfl
    | true =>
        exfalso
        rcases firstValidGridFromLevel_spec cfg L x hhit with ⟨g, hg_eq, _, hg_le⟩
        exact hL ⟨g, hg_eq, (gridEps_mono n ℓ hε0 hg_le).trans hg₀_le⟩
  have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top (levelJointPMF cfg ψ hψ ℓ) _)
    (toOuterMeasure_ne_top (levelJointPMF cfg ψ hψ ℓ) _)).mpr
      ((levelJointPMF cfg ψ hψ ℓ).toOuterMeasure.mono hsub)
  refine hmono.trans ?_
  have hmarg : (levelJointPMF cfg ψ hψ ℓ).toOuterMeasure
      {L | allHitsFromScale cfg (L g₀) x = false} =
      (scaleJointPMF cfg ψ hψ ℓ g₀).toOuterMeasure {d | allHitsFromScale cfg d x = false} := by
    have hmap : (levelJointPMF cfg ψ hψ ℓ).map (fun L ↦ L g₀) = scaleJointPMF cfg ψ hψ ℓ g₀ :=
      Cslib.Probability.PMF.pi_map_eval _ g₀
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmarg]
  exact singleScale_missingHit_prob_le hε0 cfg hreps hψ ℓ g₀ x hpx hg₀_ge

/-- Lemma `lem:enough-samples-per-node` (Section 3.2 of `arXiv:2601.04444`):
For any configuration `cfg` satisfying the repetition bound of `exists_tomographyCoreConfig`,
level `ℓ < n`, and node `x ∈ {0,1}^ℓ` with `p_x > 0` and `ε_x < 2`, `firstValidGrid` succeeds at
some scale `g` with `gridEps n ℓ ε g ≤ 0.01 * ε_x` with failure probability at most
`1 / (12 * 2^n)`. -/
theorem enough_samples_per_node {n : ℕ} {ε : ℝ} (hε0 : 0 < ε)
    (cfg : TreeTomographyConfig n ε)
    (hreps : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
        Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) ≤
        (cfg.reps ℓ g : ℝ))
    {ψ : QubitState n} (hψ : ‖ψ‖ = 1) (ℓ : Fin n) (x : Fin ℓ → Bool)
    (hpx : 0 < prefixProb ψ (Nat.le_of_lt ℓ.2) x)
    (heps_lt : nodeEps ε ψ (Nat.le_of_lt ℓ.2) x < 2) :
    let measDist := (buildMeasurementSet cfg).bind fun sb ↦
      (Cslib.Probability.PMF.pi (fun idx : Fin cfg.totalMeasurements ↦
        (pauliBasisPOVM (sb.2 idx)).measureDensity (pureState ψ)
          (isDensityMatrix_pureState hψ))).map fun raw ↦ (sb.1, raw)
    (measDist.toOuterMeasure
      {sr | ¬ ∃ g : Fin (gridSize n ε),
        firstValidGrid cfg sr.2 ℓ x = some g ∧
          gridEps n ℓ ε g ≤ (1 / 100 : ℝ) * nodeEps ε ψ (Nat.le_of_lt ℓ.2) x}).toReal ≤
      1 / (12 * (2 ^ n : ℝ)) := by
  dsimp only
  rw [buildAndMeasure_eq_allLevelsJointPMF cfg ψ hψ, PMF.toOuterMeasure_map_apply]
  have hmarg : (allLevelsJointPMF cfg ψ hψ).map (fun D ↦ D ℓ) = levelJointPMF cfg ψ hψ ℓ :=
    Cslib.Probability.PMF.pi_map_eval _ ℓ
  have hset : (allLevelsEquiv cfg ⁻¹'
      {sr | ¬ ∃ g : Fin (gridSize n ε),
        firstValidGrid cfg sr.2 ℓ x = some g ∧
          gridEps n ℓ ε g ≤ (1 / 100 : ℝ) * nodeEps ε ψ (Nat.le_of_lt ℓ.2) x}) =
      (fun D : AllLevelsData cfg ↦ D ℓ) ⁻¹'
        {L | ¬ ∃ g : Fin (gridSize n ε),
          firstValidGridFromLevel cfg L x = some g ∧
            gridEps n ℓ ε g ≤ (1 / 100 : ℝ) * nodeEps ε ψ (Nat.le_of_lt ℓ.2) x} := by
    ext D
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, firstValidGrid_allLevelsEquiv]
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmarg]
  exact enough_samples_per_node_level hε0 cfg hreps hψ ℓ x hpx heps_lt

end EnoughSamplesLemma

end Papers.arxiv_2601_04444
