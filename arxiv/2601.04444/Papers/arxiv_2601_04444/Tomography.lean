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

public import Papers.arxiv_2601_04444.TreeTomographyProof
import Papers.arxiv_2601_04444.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nearly Time-Optimal Pure State Tomography with Pauli Measurements

Formalizes the headline pure-state tomography theorems of `arXiv:2601.04444` (Theorem
`lem:bound-total-error-intro` in Section 1 and Theorem `lem:bound-total-error` in Section 3.2),
together with majority-ball probability amplification, the concrete exact-arithmetic operation
count of Algorithms 1 and 2, and non-degenerate 2-qubit Bell-state witnesses.

## Main definitions
- `majorityBallSelect`: metric majority-ball selector amplifying a `≤ 1 / 3`-failure pure-state
  estimator in Frobenius distance to failure probability `≤ δ`.
- `RandomizedPauliBasisScheme`: nonadaptive Pauli product basis measurement scheme (`{X, Y, Z}^n`,
  `2^n` outcomes per copy) with randomized classical post-processing.
- `tomographyScheme`, `trivialZeroQubitScheme`: concrete amplified Algorithm 1 + Algorithm 2
  tomography schemes.
- `tomographyCoreOps`, `tomographyTotalOps`: exact arithmetic operation counts for Algorithms 1–2
  and majority-ball amplification.
- `bellState2`: concrete maximally entangled 2-qubit Bell state `(|00⟩ + |11⟩) / √2`.

## Main results
- `majorityBallSelect_accurate`: deterministic `3 η` error guarantee when `> R / 2` runs lie
  within `η` of `|ψ⟩`.
- `tomographyScheme_outputDist_eq`: exact identity equating the Pauli-basis measurement output
  distribution of `tomographyScheme` to `R` independent runs of `tomographyCoreDist` composed with
  `majorityBallSelect`.
- `pureStateTomography_main`: Theorem `lem:bound-total-error` (Section 3.2 of `arXiv:2601.04444`).
- `pureStateTomography_intro`: Theorem `lem:bound-total-error-intro` (Section 1 of
  `arXiv:2601.04444`).
- `witness_pureStateTomography_bellState2`, `witness_frobenius_bellState2_vs_ket00`,
  `witness_findCoeffs_bellState2`, `witness_rademacherNorm_nondegenerate`: concrete
  non-degenerate joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2601_04444

open Cslib.Quantum Cslib.Probability.PMF
open scoped BigOperators ENNReal Matrix.Norms.Frobenius

section MajorityBallAmplification

private noncomputable def ballSet {n R : ℕ} (η : ℝ) (φs : Fin R → QubitState n) (r : Fin R) :
    Finset (Fin R) :=
  @Finset.filter (Fin R) (fun j ↦ pureFrobDist (φs r) (φs j) ≤ 2 * η)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Metric majority-ball selector on `R` candidate `n`-qubit pure states:
picks the first index `r : Fin R` whose `2 η`-ball in pure-state Frobenius distance contains
strictly more than `R / 2` candidates (falling back to `|0...0⟩` if none exists). -/
noncomputable def majorityBallSelect {n R : ℕ} (η : ℝ) (φs : Fin R → QubitState n) :
    QubitState n :=
  if h : ∃ r : Fin R, R < 2 * (ballSet η φs r).card then
    φs (Fin.find (fun r : Fin R ↦ R < 2 * (ballSet η φs r).card) h)
  else
    defaultKet n

theorem norm_majorityBallSelect {n R : ℕ} (η : ℝ) {φs : Fin R → QubitState n}
    (hφs : ∀ r, ‖φs r‖ = 1) :
    ‖majorityBallSelect η φs‖ = 1 := by
  unfold majorityBallSelect
  split_ifs
  · exact hφs _
  · exact norm_defaultKet n

/-- Deterministic amplification guarantee for `majorityBallSelect`:
if strictly more than `R / 2` candidates lie within Frobenius distance `η` of `|ψ⟩`,
then `majorityBallSelect η φs` lies within Frobenius distance `3 η` of `|ψ⟩`. -/
theorem majorityBallSelect_accurate {n R : ℕ} {η : ℝ} {φs : Fin R → QubitState n}
    {ψ : QubitState n}
    (hmaj : R < 2 * (Finset.univ.filter (fun j : Fin R ↦ pureFrobDist (φs j) ψ ≤ η)).card) :
    pureFrobDist (majorityBallSelect η φs) ψ ≤ 3 * η := by
  set G : Finset (Fin R) := Finset.univ.filter (fun j : Fin R ↦ pureFrobDist (φs j) ψ ≤ η)
  have hG_nonempty : G.Nonempty := Finset.card_pos.mp (by omega)
  rcases hG_nonempty with ⟨r₀, hr₀⟩
  have hr₀_dist : pureFrobDist (φs r₀) ψ ≤ η := (Finset.mem_filter.mp hr₀).2
  unfold majorityBallSelect
  split_ifs with h
  · set r : Fin R := Fin.find (fun r : Fin R ↦ R < 2 * (ballSet η φs r).card) h
    have hr : R < 2 * (ballSet η φs r).card := Fin.find_spec h
    have hnot_disj : ¬ Disjoint (ballSet η φs r) G := by
      intro hdisj
      have hunion : (ballSet η φs r ∪ G).card ≤ R := by
        calc (ballSet η φs r ∪ G).card ≤ (Finset.univ : Finset (Fin R)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = R := by simp
      rw [Finset.card_union_of_disjoint hdisj] at hunion
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    rcases hnot_disj with ⟨j, hjB, hjG⟩
    have hjB' : pureFrobDist (φs r) (φs j) ≤ 2 * η := by
      unfold ballSet at hjB
      exact (Finset.mem_filter.mp hjB).2
    have hjG' : pureFrobDist (φs j) ψ ≤ η := (Finset.mem_filter.mp hjG).2
    have htri := pureFrobDist_triangle (φs r) (φs j) ψ
    linarith
  · exfalso
    apply h
    refine ⟨r₀, ?_⟩
    have hsub : G ⊆ ballSet η φs r₀ := by
      intro j hj
      have hj_dist : pureFrobDist (φs j) ψ ≤ η := (Finset.mem_filter.mp hj).2
      unfold ballSet
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      have htri := pureFrobDist_triangle (φs r₀) ψ (φs j)
      rw [pureFrobDist_symm ψ (φs j)] at htri
      linarith
    have hcard := Finset.card_le_card hsub
    omega

end MajorityBallAmplification

section RandomizedPauliBasisScheme

/-- A nonadaptive Pauli product basis measurement scheme (`{X, Y, Z}^n`, `2^n` outcomes per copy)
making `M` measurements on independent copies of `ρ` followed by randomized classical
post-processing into `Out`. -/
structure RandomizedPauliBasisScheme (n M : ℕ) (Out : Type*) where
  /-- Finite internal randomness space of the nonadaptive basis-sampling phase. -/
  Seed : Type
  /-- Finiteness of the internal randomness space. -/
  [fintypeSeed : Fintype Seed]
  /-- Nonadaptive distribution over `(seed, Pauli product bases)` independent of `ρ`. -/
  basisDist : PMF (Seed × (Fin M → PauliBasis n))
  /-- Randomized classical post-processing map from `M` `n`-bit outcomes to `PMF Out`. -/
  postProcess : Seed → (Fin M → PauliBasis n) → (Fin M → (Fin n → Bool)) → PMF Out

instance instFintypeRandomizedPauliBasisSchemeSeed {n M : ℕ} {Out : Type*}
    (S : RandomizedPauliBasisScheme n M Out) : Fintype S.Seed :=
  S.fintypeSeed

/-- Output distribution of a `RandomizedPauliBasisScheme` when run on `M` independent copies of
an `n`-qubit density matrix `ρ`. -/
noncomputable def RandomizedPauliBasisScheme.outputDist {n M : ℕ} {Out : Type*}
    (S : RandomizedPauliBasisScheme n M Out) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ) :
    PMF Out :=
  S.basisDist.bind fun sb ↦
    (Cslib.Probability.PMF.pi (fun i : Fin M ↦
      (pauliBasisPOVM (sb.2 i)).measureDensity ρ hρ)).bind fun raw ↦
      S.postProcess sb.1 sb.2 raw

/-- Zero-qubit base scheme using `0` copies and returning the unique (up to global phase)
0-qubit pure state `defaultKet 0`. -/
noncomputable def trivialZeroQubitScheme :
    RandomizedPauliBasisScheme 0 0 (QubitState 0) where
  Seed := Unit
  fintypeSeed := inferInstance
  basisDist := PMF.pure ((), Fin.elim0)
  postProcess := fun _ _ _ ↦ PMF.pure (defaultKet 0)

theorem trivialZeroQubitScheme_outputDist (ρ : QubitMatrix 0) (hρ : IsDensityMatrix ρ) :
    trivialZeroQubitScheme.outputDist ρ hρ = PMF.pure (defaultKet 0) := by
  unfold RandomizedPauliBasisScheme.outputDist trivialZeroQubitScheme
  simp only [PMF.bind_const]

/-- Amplified nonadaptive Pauli product basis tomography scheme: runs `R` independent instances
of Algorithm 1 (`buildMeasurementSet cfg`) and Algorithm 2 (`tomographyFromMeasurements cfg`) on
disjoint blocks of `cfg.totalMeasurements` copies, decodes each `NodeCode`, and aggregates with
`majorityBallSelect η`. -/
noncomputable def tomographyScheme {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (R : ℕ) (η : ℝ) :
    RandomizedPauliBasisScheme n (R * cfg.totalMeasurements) (QubitState n) where
  Seed := Fin R → TreeSeed cfg
  fintypeSeed := inferInstance
  basisDist :=
    (Cslib.Probability.PMF.pi (fun _ : Fin R ↦ buildMeasurementSet cfg)).map
      (fun sbs ↦
        (fun r ↦ (sbs r).1,
         fun idx ↦ (sbs (finProdFinEquiv.symm idx).1).2 (finProdFinEquiv.symm idx).2))
  postProcess := fun seeds _ raw ↦
    (Cslib.Probability.PMF.pi (fun r : Fin R ↦
      tomographyFromMeasurements cfg (seeds r)
        (fun i : Fin cfg.totalMeasurements ↦ raw (finProdFinEquiv (r, i))))).map
      (fun cs ↦ majorityBallSelect η (fun r ↦ decodeNodeCode (cs r)))

/-- Flattening a product of `R × M` independent finite distributions along `finProdFinEquiv`
equals the flat product distribution on `Fin (R * M)`. -/
private theorem pi_finProd_map_eq {R M : ℕ} {α : Type*} [Finite α]
    (P : Fin R → Fin M → PMF α) :
    (Cslib.Probability.PMF.pi (fun r : Fin R ↦
      Cslib.Probability.PMF.pi (fun i : Fin M ↦ P r i))).map
      (fun rawR (idx : Fin (R * M)) ↦
        rawR (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) =
    Cslib.Probability.PMF.pi (fun idx : Fin (R * M) ↦
      P (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  ext raw
  rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
  let rawR0 : Fin R → Fin M → α := fun r i ↦ raw (finProdFinEquiv (r, i))
  rw [Finset.sum_eq_single rawR0]
  · have hmatch : raw =
        (fun idx ↦ rawR0 (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) := by
      funext idx
      dsimp only [rawR0]
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    simp only [eq_true hmatch, ↓reduceIte]
    rw [Cslib.Probability.PMF.pi_apply]
    simp_rw [Cslib.Probability.PMF.pi_apply]
    have h1 := Fintype.prod_equiv finProdFinEquiv.symm
      (fun idx : Fin (R * M) ↦
        P (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 (raw idx))
      (fun p : Fin R × Fin M ↦ P p.1 p.2 (raw (finProdFinEquiv p)))
      (fun idx ↦ by rw [Equiv.apply_symm_apply])
    rw [h1, Fintype.prod_prod_type]
  · intro rawR _ hne
    have hne' :
        raw ≠ (fun idx ↦ rawR (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) := by
      intro heq
      apply hne
      funext r i
      have hval := congrFun heq (finProdFinEquiv (r, i))
      simpa only [rawR0, Equiv.symm_apply_apply] using hval.symm
    simp only [eq_false hne', ↓reduceIte]
  · intro hmem; exact absurd (Finset.mem_univ rawR0) hmem

/-- Exact output-distribution identity for `tomographyScheme`:
measuring `R * cfg.totalMeasurements` copies of `|ψ⟩` with `tomographyScheme cfg R η` produces
the exact distribution of `majorityBallSelect η` applied to `R` independent runs of
`tomographyCoreDist cfg ψ hψ`. -/
theorem tomographyScheme_outputDist_eq {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (R : ℕ) (η : ℝ) {ψ : QubitState n} (hψ : ‖ψ‖ = 1) :
    (tomographyScheme cfg R η).outputDist (pureState ψ) (isDensityMatrix_pureState hψ) =
      (Cslib.Probability.PMF.pi (fun _ : Fin R ↦ tomographyCoreDist cfg ψ hψ)).map
        (fun cs ↦ majorityBallSelect η (fun r ↦ decodeNodeCode (cs r))) := by
  unfold RandomizedPauliBasisScheme.outputDist tomographyScheme
  dsimp only
  rw [PMF.bind_map]
  have h_each : ∀ sbs : Fin R → TreeSeed cfg × (Fin cfg.totalMeasurements → PauliBasis n),
      ((Cslib.Probability.PMF.pi (fun idx : Fin (R * cfg.totalMeasurements) ↦
        (pauliBasisPOVM ((sbs (finProdFinEquiv.symm idx).1).2
          (finProdFinEquiv.symm idx).2)).measureDensity
          (pureState ψ) (isDensityMatrix_pureState hψ))).bind fun raw ↦
        (Cslib.Probability.PMF.pi (fun r : Fin R ↦
          tomographyFromMeasurements cfg (sbs r).1
            (fun i ↦ raw (finProdFinEquiv (r, i))))).map
          (fun cs ↦ majorityBallSelect η (fun r ↦ decodeNodeCode (cs r)))) =
      (Cslib.Probability.PMF.pi (fun r : Fin R ↦
        (Cslib.Probability.PMF.pi (fun i : Fin cfg.totalMeasurements ↦
          (pauliBasisPOVM ((sbs r).2 i)).measureDensity
            (pureState ψ) (isDensityMatrix_pureState hψ))).bind fun raw_r ↦
          tomographyFromMeasurements cfg (sbs r).1 raw_r)).map
        (fun cs ↦ majorityBallSelect η (fun r ↦ decodeNodeCode (cs r))) := by
    intro sbs
    have hflat := pi_finProd_map_eq (R := R) (M := cfg.totalMeasurements)
      (fun r i ↦ (pauliBasisPOVM ((sbs r).2 i)).measureDensity
        (pureState ψ) (isDensityMatrix_pureState hψ))
    rw [← hflat, PMF.bind_map]
    dsimp only [Function.comp_def]
    rw [← PMF.map_bind]
    congr 1
    rw [Cslib.Probability.PMF.pi_bind]
    congr 1
    funext rawR
    congr 1
    funext r
    congr 1
    funext i
    simp only [Equiv.symm_apply_apply]
  have h_lhs :
      ((Cslib.Probability.PMF.pi (fun _ : Fin R ↦ buildMeasurementSet cfg)).bind
        ((fun sb : (Fin R → TreeSeed cfg) × (Fin (R * cfg.totalMeasurements) → PauliBasis n) ↦
          (Cslib.Probability.PMF.pi (fun i : Fin (R * cfg.totalMeasurements) ↦
            (pauliBasisPOVM (sb.2 i)).measureDensity
              (pureState ψ) (isDensityMatrix_pureState hψ))).bind fun raw ↦
            (Cslib.Probability.PMF.pi (fun r : Fin R ↦
              tomographyFromMeasurements cfg (sb.1 r)
                (fun i ↦ raw (finProdFinEquiv (r, i))))).map
              (fun cs ↦ majorityBallSelect η (fun r ↦ decodeNodeCode (cs r)))) ∘
          fun sbs ↦
            (fun r ↦ (sbs r).1,
             fun idx ↦ (sbs (finProdFinEquiv.symm idx).1).2 (finProdFinEquiv.symm idx).2))) =
      ((Cslib.Probability.PMF.pi (fun _ : Fin R ↦ buildMeasurementSet cfg)).bind fun sbs ↦
        Cslib.Probability.PMF.pi (fun r : Fin R ↦
          (Cslib.Probability.PMF.pi (fun i : Fin cfg.totalMeasurements ↦
            (pauliBasisPOVM ((sbs r).2 i)).measureDensity
              (pureState ψ) (isDensityMatrix_pureState hψ))).bind fun raw_r ↦
            tomographyFromMeasurements cfg (sbs r).1 raw_r)).map
        (fun cs ↦ majorityBallSelect η (fun r ↦ decodeNodeCode (cs r))) := by
    rw [PMF.map_bind]
    congr 1
    funext sbs
    exact h_each sbs
  rw [h_lhs]
  congr 1
  simp_rw [tomographyCoreDist_eq_bind]
  exact (Cslib.Probability.PMF.pi_bind (fun _ : Fin R ↦ buildMeasurementSet cfg)
    (fun _ sb ↦
      (Cslib.Probability.PMF.pi (fun i : Fin cfg.totalMeasurements ↦
        (pauliBasisPOVM (sb.2 i)).measureDensity
          (pureState ψ) (isDensityMatrix_pureState hψ))).bind fun raw_r ↦
        tomographyFromMeasurements cfg sb.1 raw_r)).symm

end RandomizedPauliBasisScheme

section RuntimeModel

/-- Concrete exact-arithmetic operation count for one run of Algorithm 1 (`buildMeasurementSet`)
and Algorithm 2 (`tomographyFromMeasurements`) with configuration `cfg`:
- `(n + 1) * cfg.totalMeasurements` for generating all `n`-qubit Pauli product bases;
- at each level `ℓ < n` and each of the `2^ℓ` nodes `x ∈ {0,1}^ℓ`:
  - `2^(n - ℓ)` operations to form the glued state vector `α̂₀ |0⟩⊗|ψ̂_{x0}⟩ + α̂₁ |1⟩⊗|ψ̂_{x1}⟩`;
  - at each scale `g < gridSize n ε`: `(n + 1) * M_{ℓ,g} * N_{ℓ,g}` bit-inspection operations for
    first-hit prefix matching and parity extraction, plus for every Bloch-sphere net candidate
    `u : CoeffNetType (√(gridEps n ℓ ε g) / 3)`, `M_{ℓ,g} * (n + 1) * 2^(n - ℓ) + 1` operations to
    evaluate the `M_{ℓ,g}` Pauli observables on the `(n - ℓ)`-qubit candidate state and compute the
    Frobenius distance estimate. -/
noncomputable def tomographyCoreOps {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε) : ℕ :=
  (n + 1) * cfg.totalMeasurements +
  ∑ ℓ : Fin n, 2 ^ (ℓ : ℕ) *
    (2 ^ (n - (ℓ : ℕ)) +
      ∑ g : Fin (gridSize n ε),
        ((n + 1) * cfg.fcQueries ℓ g * cfg.reps ℓ g +
         Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε g) / 3)) *
           (cfg.fcQueries ℓ g * (n + 1) * 2 ^ (n - (ℓ : ℕ)) + 1)))

/-- Total exact-arithmetic operation count for `R` amplified runs of Algorithms 1 and 2 plus
`R^2 * 2^n` operations for pairwise inner-product distance evaluation in `majorityBallSelect`. -/
noncomputable def tomographyTotalOps {n : ℕ} {ε : ℝ} (cfg : TreeTomographyConfig n ε)
    (R : ℕ) : ℕ :=
  R * tomographyCoreOps cfg + R ^ 2 * 2 ^ n

private theorem nat_add_one_le_two_pow {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · norm_num
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have h := ih hm1
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        rw [pow_succ']
        omega

private theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    norm_num
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  linarith

private theorem reps_ge_one_of_hreps {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (cfg : TreeTomographyConfig n ε)
    (hreps : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε)),
      200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) *
        Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) ≤
        (cfg.reps ℓ g : ℝ))
    (ℓ : Fin n) (g : Fin (gridSize n ε)) :
    1 ≤ cfg.reps ℓ g := by
  have hge := gridEps_ge_base n ℓ hε0 hε1 g
  have hpow_cancel : (2 : ℝ)⁻¹ ^ (ℓ : ℕ) * (2 ^ (ℓ : ℕ) : ℝ) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  have hfac1 : (1 : ℝ) ≤ 200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) := by
    have hmul : 200 * ((1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ (ℓ : ℕ) * ε / ε) * (2 ^ (ℓ : ℕ) : ℝ) ≤
        200 * (gridEps n ℓ ε g / ε) * (2 ^ (ℓ : ℕ) : ℝ) := by gcongr
    have hlhs : 200 * ((1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ (ℓ : ℕ) * ε / ε) * (2 ^ (ℓ : ℕ) : ℝ) = 1 := by
      have hdiv : (1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ (ℓ : ℕ) * ε / ε =
          (1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ (ℓ : ℕ) := by field_simp [hε0.ne']
      rw [hdiv]
      calc 200 * ((1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ (ℓ : ℕ)) * (2 ^ (ℓ : ℕ) : ℝ)
          = (2 : ℝ)⁻¹ ^ (ℓ : ℕ) * (2 ^ (ℓ : ℕ) : ℝ) := by ring
        _ = 1 := hpow_cancel
    linarith only [hmul, hlhs]
  have h12 : Real.exp 1 ≤ 12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ) := by
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2n : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
    have hm1 : (1 : ℝ) ≤ ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ) := by
      exact_mod_cast le_max_left 1 (cfg.fcQueries ℓ g)
    nlinarith
  have hlog : (1 : ℝ) ≤ Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) :=
        Real.log_le_log (Real.exp_pos 1) h12
  have h1_le : (1 : ℝ) ≤ (cfg.reps ℓ g : ℝ) := by
    have hr := hreps ℓ g
    nlinarith only [hfac1, hlog, hr]
  exact_mod_cast h1_le

private theorem tomographyCoreOps_le {n : ℕ} (hn : 1 ≤ n) {ε_int : ℝ}
    (hε0 : 0 < ε_int) (hε1 : ε_int ≤ 1)
    (cfg : TreeTomographyConfig n ε_int)
    (hreps : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε_int)),
      200 * (gridEps n ℓ ε_int g / ε_int) * (2 ^ (ℓ : ℕ) : ℝ) *
        Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) ≤
        (cfg.reps ℓ g : ℝ)) :
    (tomographyCoreOps cfg : ℝ) ≤
      (4 * 10 ^ 9 : ℝ) * (2 ^ n : ℝ) ^ 5 * (1 / ε_int) * (cfg.totalMeasurements : ℝ) +
      (10 ^ 10 : ℝ) * (2 ^ n : ℝ) ^ 6 * (1 / ε_int) ^ 2 := by
  have h2n_ge1 : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast nat_add_one_le_two_pow hn
  have hn_le : (n : ℝ) ≤ (2 ^ n : ℝ) := by
    have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hinv_ge1 : (1 : ℝ) ≤ 1 / ε_int := by rw [one_le_div hε0]; exact hε1
  have hcard_le : ∀ (ℓ : Fin n) (g : Fin (gridSize n ε_int)),
      (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε_int g) / 3)) : ℝ) ≤
        2700000 * (2 ^ n : ℝ) * (1 / ε_int) := by
    intro ℓ g
    have hg_pos : 0 < gridEps n ℓ ε_int g := gridEps_pos n ℓ hε0 g
    have hη_pos : 0 < Real.sqrt (gridEps n ℓ ε_int g) / 3 := by positivity
    have hη_le1 : Real.sqrt (gridEps n ℓ ε_int g) / 3 ≤ 1 := by
      have h1 : Real.sqrt (gridEps n ℓ ε_int g) ≤ 1 := by
        calc Real.sqrt (gridEps n ℓ ε_int g) ≤ Real.sqrt 1 :=
              Real.sqrt_le_sqrt (gridEps_le_one n ℓ ε_int g)
          _ = 1 := Real.sqrt_one
      linarith
    have hc := card_coeffNetType_le hη_pos hη_le1
    have hsq : (Real.sqrt (gridEps n ℓ ε_int g) / 3) ^ 2 = gridEps n ℓ ε_int g / 9 := by
      rw [div_pow, Real.sq_sqrt hg_pos.le]; norm_num
    rw [hsq] at hc
    have hbase := gridEps_ge_base n ℓ hε0 hε1 g
    have h2l_le : (2 ^ (ℓ : ℕ) : ℝ) ≤ (2 ^ n : ℝ) := pow_le_pow_right₀ (by norm_num) ℓ.2.le
    have hbase' : ε_int / (200 * (2 ^ n : ℝ)) ≤ gridEps n ℓ ε_int g := by
      have hinv_ge : (2 ^ n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ ^ (ℓ : ℕ) := by
        rw [inv_pow]
        exact inv_anti₀ (by positivity) h2l_le
      have hmul : (1 / 200 : ℝ) * (2 ^ n : ℝ)⁻¹ * ε_int ≤
          (1 / 200 : ℝ) * (2 : ℝ)⁻¹ ^ (ℓ : ℕ) * ε_int := by gcongr
      have heq : ε_int / (200 * (2 ^ n : ℝ)) = (1 / 200 : ℝ) * (2 ^ n : ℝ)⁻¹ * ε_int := by
        field_simp
      linarith only [heq, hmul, hbase]
    have hinv_grid : 1 / gridEps n ℓ ε_int g ≤ 200 * (2 ^ n : ℝ) * (1 / ε_int) := by
      have h1 : 1 / gridEps n ℓ ε_int g ≤ 1 / (ε_int / (200 * (2 ^ n : ℝ))) :=
        one_div_le_one_div_of_le (by positivity) hbase'
      have h2 : 1 / (ε_int / (200 * (2 ^ n : ℝ))) = 200 * (2 ^ n : ℝ) * (1 / ε_int) := by
        field_simp [hε0.ne']
      linarith only [h1, h2]
    calc (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε_int g) / 3)) : ℝ)
        ≤ 1500 / (gridEps n ℓ ε_int g / 9) := hc
      _ = 13500 * (1 / gridEps n ℓ ε_int g) := by field_simp [hg_pos.ne']; ring
      _ ≤ 13500 * (200 * (2 ^ n : ℝ) * (1 / ε_int)) := by gcongr
      _ = 2700000 * (2 ^ n : ℝ) * (1 / ε_int) := by ring
  have hG_le : (gridSize n ε_int : ℝ) ≤ 60 * (2 ^ n : ℝ) * (1 / ε_int) := by
    have h1 := gridSize_le n hε0 hε1
    have hlog : Real.log (2 / ε_int) ≤ 2 * (1 / ε_int) := by
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 / ε_int)
      have hrew : 2 / ε_int = 2 * (1 / ε_int) := by ring
      linarith only [h2, hrew]
    have hsum : (n : ℝ) + Real.log (2 / ε_int) ≤ 3 * (2 ^ n : ℝ) * (1 / ε_int) := by
      have h2 : (n : ℝ) ≤ (2 ^ n : ℝ) * (1 / ε_int) := by nlinarith
      have h3 : Real.log (2 / ε_int) ≤ 2 * (2 ^ n : ℝ) * (1 / ε_int) := by nlinarith
      linarith
    linarith
  have htot_eq : (cfg.totalMeasurements : ℝ) =
      ∑ ℓ : Fin n, ∑ g : Fin (gridSize n ε_int),
        (cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ) := by
    rw [TreeTomographyConfig.totalMeasurements_eq_sum]
    push_cast
    rfl
  have h_inner_bound : ∀ ℓ : Fin n,
      (2 ^ (ℓ : ℕ) : ℝ) * ((2 ^ (n - (ℓ : ℕ)) : ℝ) +
        ∑ g : Fin (gridSize n ε_int),
          (((n + 1 : ℕ) : ℝ) * (cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ) +
           (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε_int g) / 3)) : ℝ) *
             ((cfg.fcQueries ℓ g : ℝ) * ((n + 1 : ℕ) : ℝ) * (2 ^ (n - (ℓ : ℕ)) : ℝ) + 1))) ≤
      (2 ^ n : ℝ) +
      (2700001 : ℝ) * (2 ^ n : ℝ) ^ 3 * (1 / ε_int) *
        (∑ g : Fin (gridSize n ε_int), (cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ)) +
      (2700000 : ℝ) * (2 ^ n : ℝ) ^ 2 * (1 / ε_int) * (gridSize n ε_int : ℝ) := by
    intro ℓ
    have h2l_le : (2 ^ (ℓ : ℕ) : ℝ) ≤ (2 ^ n : ℝ) := pow_le_pow_right₀ (by norm_num) ℓ.2.le
    have hpow_split : (2 ^ (ℓ : ℕ) : ℝ) * (2 ^ (n - (ℓ : ℕ)) : ℝ) = (2 ^ n : ℝ) := by
      rw [← pow_add, Nat.add_sub_of_le ℓ.2.le]
    have h_each_g : ∀ g : Fin (gridSize n ε_int),
        (2 ^ (ℓ : ℕ) : ℝ) *
          (((n + 1 : ℕ) : ℝ) * (cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ) +
           (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε_int g) / 3)) : ℝ) *
             ((cfg.fcQueries ℓ g : ℝ) * ((n + 1 : ℕ) : ℝ) * (2 ^ (n - (ℓ : ℕ)) : ℝ) + 1)) ≤
        (2700001 : ℝ) * (2 ^ n : ℝ) ^ 3 * (1 / ε_int) *
          ((cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ)) +
        (2700000 : ℝ) * (2 ^ n : ℝ) ^ 2 * (1 / ε_int) := by
      intro g
      have hr1 : (1 : ℝ) ≤ (cfg.reps ℓ g : ℝ) := by
        exact_mod_cast reps_ge_one_of_hreps hε0 hε1 cfg hreps ℓ g
      have hM_le : (cfg.fcQueries ℓ g : ℝ) ≤ (cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ) := by
        have hq0 : (0 : ℝ) ≤ (cfg.fcQueries ℓ g : ℝ) := Nat.cast_nonneg _
        nlinarith only [hr1, hq0]
      have hc := hcard_le ℓ g
      have h1 : (2 ^ (ℓ : ℕ) : ℝ) *
          (((n + 1 : ℕ) : ℝ) * (cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ)) ≤
          (2 ^ n : ℝ) ^ 3 * (1 / ε_int) * ((cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ)) := by
        have h2a : (2 ^ (ℓ : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (2 ^ n : ℝ) ^ 3 * (1 / ε_int) := by
          have ha : (2 ^ (ℓ : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (2 ^ n : ℝ) * (2 ^ n : ℝ) :=
            mul_le_mul h2l_le hn1_le (by positivity) (by positivity)
          have hb : (2 ^ n : ℝ) * (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) ^ 3 := by nlinarith
          have hc' : (2 ^ n : ℝ) ^ 3 ≤ (2 ^ n : ℝ) ^ 3 * (1 / ε_int) := by nlinarith
          linarith only [ha, hb, hc']
        have hrew : (2 ^ (ℓ : ℕ) : ℝ) *
            (((n + 1 : ℕ) : ℝ) * (cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ)) =
            ((2 ^ (ℓ : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) *
              ((cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right h2a (by positivity)
      have h2 : (2 ^ (ℓ : ℕ) : ℝ) *
          ((Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε_int g) / 3)) : ℝ) *
            ((cfg.fcQueries ℓ g : ℝ) * ((n + 1 : ℕ) : ℝ) * (2 ^ (n - (ℓ : ℕ)) : ℝ))) ≤
          2700000 * (2 ^ n : ℝ) ^ 3 * (1 / ε_int) *
            ((cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ)) := by
        have hrew : (2 ^ (ℓ : ℕ) : ℝ) *
            ((Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε_int g) / 3)) : ℝ) *
              ((cfg.fcQueries ℓ g : ℝ) * ((n + 1 : ℕ) : ℝ) * (2 ^ (n - (ℓ : ℕ)) : ℝ))) =
            (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε_int g) / 3)) : ℝ) *
              ((n + 1 : ℕ) : ℝ) * ((2 ^ (ℓ : ℕ) : ℝ) * (2 ^ (n - (ℓ : ℕ)) : ℝ)) *
              (cfg.fcQueries ℓ g : ℝ) := by ring
        rw [hrew, hpow_split]
        calc (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε_int g) / 3)) : ℝ) *
              ((n + 1 : ℕ) : ℝ) * (2 ^ n : ℝ) * (cfg.fcQueries ℓ g : ℝ)
            ≤ (2700000 * (2 ^ n : ℝ) * (1 / ε_int)) * (2 ^ n : ℝ) * (2 ^ n : ℝ) *
                ((cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ)) := by gcongr
          _ = 2700000 * (2 ^ n : ℝ) ^ 3 * (1 / ε_int) *
                ((cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ)) := by ring
      have h3 : (2 ^ (ℓ : ℕ) : ℝ) *
          (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε_int g) / 3)) : ℝ) ≤
          2700000 * (2 ^ n : ℝ) ^ 2 * (1 / ε_int) := by
        calc (2 ^ (ℓ : ℕ) : ℝ) *
              (Fintype.card (CoeffNetType (Real.sqrt (gridEps n ℓ ε_int g) / 3)) : ℝ)
            ≤ (2 ^ n : ℝ) * (2700000 * (2 ^ n : ℝ) * (1 / ε_int)) :=
              mul_le_mul h2l_le hc (by positivity) (by positivity)
          _ = 2700000 * (2 ^ n : ℝ) ^ 2 * (1 / ε_int) := by ring
      linarith only [h1, h2, h3]
    rw [mul_add, hpow_split, Finset.mul_sum]
    have hsum := Finset.sum_le_sum (fun g (_ : g ∈ Finset.univ) ↦ h_each_g g)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hrhs :
        (∑ g : Fin (gridSize n ε_int),
          (2700001 : ℝ) * (2 ^ n : ℝ) ^ 3 * (1 / ε_int) *
            ((cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ))) =
        (2700001 : ℝ) * (2 ^ n : ℝ) ^ 3 * (1 / ε_int) *
          (∑ g : Fin (gridSize n ε_int), (cfg.fcQueries ℓ g : ℝ) * (cfg.reps ℓ g : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    have hcomm : (gridSize n ε_int : ℝ) * (2700000 * (2 ^ n : ℝ) ^ 2 * (1 / ε_int)) =
        2700000 * (2 ^ n : ℝ) ^ 2 * (1 / ε_int) * (gridSize n ε_int : ℝ) := by ring
    linarith only [hsum, hrhs, hcomm]
  unfold tomographyCoreOps
  have hsum_all := Finset.sum_le_sum (fun ℓ (_ : ℓ ∈ Finset.univ) ↦ h_inner_bound ℓ)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, ← htot_eq]
    at hsum_all
  have ht0 : ((n + 1 : ℕ) : ℝ) * (cfg.totalMeasurements : ℝ) ≤
      (2 ^ n : ℝ) ^ 5 * (1 / ε_int) * (cfg.totalMeasurements : ℝ) := by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ (2 ^ n : ℝ) ^ 5 * (1 / ε_int) := by
      have hp : (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) ^ 5 := by
        have h2 : (2 ^ n : ℝ) ^ 1 ≤ (2 ^ n : ℝ) ^ 5 := pow_le_pow_right₀ h2n_ge1 (by norm_num)
        simpa using h2
      nlinarith only [hn1_le, hp, hinv_ge1]
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have ht1 : (2700001 : ℝ) * (2 ^ n : ℝ) ^ 3 * (1 / ε_int) * (cfg.totalMeasurements : ℝ) ≤
      (2700001 : ℝ) * (2 ^ n : ℝ) ^ 5 * (1 / ε_int) * (cfg.totalMeasurements : ℝ) := by
    have hp : (2 ^ n : ℝ) ^ 3 ≤ (2 ^ n : ℝ) ^ 5 := pow_le_pow_right₀ h2n_ge1 (by norm_num)
    gcongr
  have ht2 : (n : ℝ) * (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) ^ 6 * (1 / ε_int) ^ 2 := by
    have h1 : (n : ℝ) * (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) ^ 2 := by nlinarith
    have hp : (2 ^ n : ℝ) ^ 2 ≤ (2 ^ n : ℝ) ^ 6 := pow_le_pow_right₀ h2n_ge1 (by norm_num)
    have hi : (1 : ℝ) ≤ (1 / ε_int) ^ 2 := one_le_pow₀ hinv_ge1
    nlinarith only [h1, hp, hi]
  have ht3 : (n : ℝ) * ((2700000 : ℝ) * (2 ^ n : ℝ) ^ 2 * (1 / ε_int) * (gridSize n ε_int : ℝ)) ≤
      (162000000 : ℝ) * (2 ^ n : ℝ) ^ 6 * (1 / ε_int) ^ 2 := by
    have h1 : (n : ℝ) * ((2700000 : ℝ) * (2 ^ n : ℝ) ^ 2 * (1 / ε_int) * (gridSize n ε_int : ℝ)) ≤
        (2 ^ n : ℝ) * ((2700000 : ℝ) * (2 ^ n : ℝ) ^ 2 * (1 / ε_int) *
          (60 * (2 ^ n : ℝ) * (1 / ε_int))) := by gcongr
    have hrew : (2 ^ n : ℝ) * ((2700000 : ℝ) * (2 ^ n : ℝ) ^ 2 * (1 / ε_int) *
        (60 * (2 ^ n : ℝ) * (1 / ε_int))) =
        (162000000 : ℝ) * (2 ^ n : ℝ) ^ 4 * (1 / ε_int) ^ 2 := by ring
    have hp : (2 ^ n : ℝ) ^ 4 ≤ (2 ^ n : ℝ) ^ 6 := pow_le_pow_right₀ h2n_ge1 (by norm_num)
    have h2 : (162000000 : ℝ) * (2 ^ n : ℝ) ^ 4 * (1 / ε_int) ^ 2 ≤
        (162000000 : ℝ) * (2 ^ n : ℝ) ^ 6 * (1 / ε_int) ^ 2 := by gcongr
    linarith only [h1, hrew, h2]
  have hpos1 : 0 ≤ (2 ^ n : ℝ) ^ 5 * (1 / ε_int) * (cfg.totalMeasurements : ℝ) := by positivity
  have hpos2 : 0 ≤ (2 ^ n : ℝ) ^ 6 * (1 / ε_int) ^ 2 := by positivity
  push_cast
  simp only [Nat.cast_add, Nat.cast_one] at ht0 hsum_all
  linarith only [hsum_all, ht0, ht1, ht2, ht3, hpos1, hpos2]

private theorem log_rescaled_bound {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (n : ℝ) + Real.log (2 / (2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2))) ≤
      4 * ((n : ℝ) + Real.log (2 / ε)) := by
  have hrew : 2 / (2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2)) =
      (9 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * (2 / ε) := by
    field_simp [hε0.ne']
  rw [hrew, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hlog92 : Real.log (9 / 2 : ℝ) ≤ 3 * Real.log (2 / ε) := by
    have h8 : (9 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
    have h1 := Real.log_le_log (by norm_num) h8
    rw [Real.log_pow] at h1
    push_cast at h1
    have hlog2_le : Real.log 2 ≤ Real.log (2 / ε) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
    linarith
  have hlogn1 : Real.log ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
    linarith only [h1, hcast]
  have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast2]
  linarith only [hlog92, hlogn1]

private theorem tomographyTotalOps_poly_bound {C₀ : ℝ} (hC₀ : 0 < C₀)
    {n : ℕ} (hn1 : 1 ≤ n) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (cfg : TreeTomographyConfig n (2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2)))
    (hM_core : (cfg.totalMeasurements : ℝ) ≤
      C₀ * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (2 / (2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2)))) ^ 12 /
        (2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2)))
    (hreps : ∀ (ℓ : Fin n) (g : Fin (gridSize n (2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2)))),
      200 * (gridEps n ℓ (2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2)) g /
        (2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2))) * (2 ^ (ℓ : ℕ) : ℝ) *
        Real.log (12 * (2 ^ n : ℝ) * ((max 1 (cfg.fcQueries ℓ g) : ℕ) : ℝ)) ≤
        (cfg.reps ℓ g : ℝ))
    {R : ℕ} (hR_le : (R : ℝ) ≤ 20 * Real.log (2 / δ)) :
    (tomographyTotalOps cfg R : ℝ) ≤
      (10 ^ 28 : ℝ) * (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 * (Real.log (2 / δ)) ^ 2 := by
  let ε_int : ℝ := 2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2)
  have hn1_ge2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
  have hε_int_pos : 0 < ε_int := by dsimp only [ε_int]; positivity
  have hε_int_le1 : ε_int ≤ 1 := by
    dsimp only [ε_int]
    rw [div_le_one (by positivity)]
    nlinarith only [hε1, hn1_ge2]
  have hlog_δ_ge : (1 / 2 : ℝ) ≤ Real.log (2 / δ) := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : (2 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    exact hlog2_ge.trans (Real.log_le_log (by norm_num) h2)
  have h2n_ge1 : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast nat_add_one_le_two_pow hn1
  have hinv_ε_ge1 : (1 : ℝ) ≤ 1 / ε := by rw [one_le_div hε0]; exact hε1
  have hinv_int_le : 1 / ε_int ≤ 5 * (2 ^ n : ℝ) ^ 2 * (1 / ε) := by
    have hrew : 1 / ε_int = (9 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / ε) := by
      dsimp only [ε_int]; field_simp [hε0.ne']
    rw [hrew]
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 ^ n : ℝ) ^ 2 := by gcongr
    have h1 : (9 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 5 * (2 ^ n : ℝ) ^ 2 := by
      linarith only [hsq, show (0 : ℝ) ≤ (2 ^ n : ℝ) ^ 2 by positivity]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hB_poly : (n : ℝ) + Real.log (2 / ε_int) ≤ 16 * (2 ^ n : ℝ) * Real.sqrt (1 / ε) := by
    have hB_int_le : (n : ℝ) + Real.log (2 / ε_int) ≤ 4 * ((n : ℝ) + Real.log (2 / ε)) :=
      log_rescaled_bound hε0 hε1
    have hlog_sqrt : Real.log (2 / ε) ≤ 3 * Real.sqrt (1 / ε) := by
      have h1 := log_le_two_mul_sqrt (by positivity : 0 < 2 / ε)
      have h2 : Real.sqrt (2 / ε) = Real.sqrt 2 * Real.sqrt (1 / ε) := by
        rw [show 2 / ε = 2 * (1 / ε) by ring, Real.sqrt_mul (by norm_num)]
      have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h3 : 2 * Real.sqrt (2 / ε) ≤ 3 * Real.sqrt (1 / ε) := by
        rw [h2]; nlinarith only [hsqrt2, Real.sqrt_nonneg (1 / ε)]
      linarith only [h1, h3]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (1 / ε) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 / ε) := Real.sqrt_le_sqrt hinv_ε_ge1
    have hn_le : (n : ℝ) ≤ (2 ^ n : ℝ) * Real.sqrt (1 / ε) := by
      have hn' : (n : ℝ) ≤ (2 ^ n : ℝ) := by
        have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith only [this, hn1_le]
      nlinarith only [hn', hsqrt_ge1, h2n_ge1]
    have hlog_le : Real.log (2 / ε) ≤ 3 * (2 ^ n : ℝ) * Real.sqrt (1 / ε) := by
      have h := mul_le_mul_of_nonneg_right h2n_ge1 (show 0 ≤ 3 * Real.sqrt (1 / ε) by positivity)
      linarith only [hlog_sqrt, h]
    linarith only [hB_int_le, hn_le, hlog_le]
  have hM_poly : (cfg.totalMeasurements : ℝ) ≤
      (5 * 16 ^ 12 : ℝ) * C₀ * (2 ^ n : ℝ) ^ 15 * (1 / ε) ^ 7 := by
    have hB_nn : 0 ≤ (n : ℝ) + Real.log (2 / ε_int) := by
      have h2 : (1 : ℝ) ≤ 2 / ε_int := by rw [one_le_div hε_int_pos]; linarith
      have := Real.log_nonneg h2
      positivity
    have hpow : ((n : ℝ) + Real.log (2 / ε_int)) ^ 12 ≤
        (16 ^ 12 : ℝ) * (2 ^ n : ℝ) ^ 12 * (1 / ε) ^ 6 := by
      have h1 := pow_le_pow_left₀ hB_nn hB_poly 12
      have h2 : (16 * (2 ^ n : ℝ) * Real.sqrt (1 / ε)) ^ 12 =
          (16 ^ 12 : ℝ) * (2 ^ n : ℝ) ^ 12 * (Real.sqrt (1 / ε) ^ 2) ^ 6 := by ring
      rw [h2, Real.sq_sqrt (by positivity)] at h1
      exact h1
    have hdiv : C₀ * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (2 / ε_int)) ^ 12 / ε_int =
        C₀ * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (2 / ε_int)) ^ 12 * (1 / ε_int) := by ring
    refine hM_core.trans ?_
    rw [hdiv]
    calc C₀ * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (2 / ε_int)) ^ 12 * (1 / ε_int)
        ≤ C₀ * (2 ^ n : ℝ) * ((16 ^ 12 : ℝ) * (2 ^ n : ℝ) ^ 12 * (1 / ε) ^ 6) *
            (5 * (2 ^ n : ℝ) ^ 2 * (1 / ε)) := by gcongr
      _ = (5 * 16 ^ 12 : ℝ) * C₀ * (2 ^ n : ℝ) ^ 15 * (1 / ε) ^ 7 := by ring
  have hcore_ops := tomographyCoreOps_le hn1 hε_int_pos hε_int_le1 cfg hreps
  have hcore_poly : (tomographyCoreOps cfg : ℝ) ≤
      (10 ^ 26 : ℝ) * (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 := by
    have ht1 : (4 * 10 ^ 9 : ℝ) * (2 ^ n : ℝ) ^ 5 * (1 / ε_int) * (cfg.totalMeasurements : ℝ) ≤
        (4 * 10 ^ 9 * 5 * 5 * 16 ^ 12 : ℝ) * C₀ * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 := by
      have hstep :
          (4 * 10 ^ 9 : ℝ) * (2 ^ n : ℝ) ^ 5 * (1 / ε_int) * (cfg.totalMeasurements : ℝ) ≤
          (4 * 10 ^ 9 : ℝ) * (2 ^ n : ℝ) ^ 5 * (5 * (2 ^ n : ℝ) ^ 2 * (1 / ε)) *
            ((5 * 16 ^ 12 : ℝ) * C₀ * (2 ^ n : ℝ) ^ 15 * (1 / ε) ^ 7) := by gcongr
      have hrew : (4 * 10 ^ 9 : ℝ) * (2 ^ n : ℝ) ^ 5 * (5 * (2 ^ n : ℝ) ^ 2 * (1 / ε)) *
          ((5 * 16 ^ 12 : ℝ) * C₀ * (2 ^ n : ℝ) ^ 15 * (1 / ε) ^ 7) =
          (4 * 10 ^ 9 * 5 * 5 * 16 ^ 12 : ℝ) * C₀ * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 := by ring
      linarith only [hstep, hrew]
    have ht2 : (10 ^ 10 : ℝ) * (2 ^ n : ℝ) ^ 6 * (1 / ε_int) ^ 2 ≤
        (25 * 10 ^ 10 : ℝ) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 := by
      have h1 : (10 ^ 10 : ℝ) * (2 ^ n : ℝ) ^ 6 * (1 / ε_int) ^ 2 ≤
          (25 * 10 ^ 10 : ℝ) * (2 ^ n : ℝ) ^ 10 * (1 / ε) ^ 2 := by
        have hstep : (10 ^ 10 : ℝ) * (2 ^ n : ℝ) ^ 6 * (1 / ε_int) ^ 2 ≤
            (10 ^ 10 : ℝ) * (2 ^ n : ℝ) ^ 6 * (5 * (2 ^ n : ℝ) ^ 2 * (1 / ε)) ^ 2 := by gcongr
        have hrew : (10 ^ 10 : ℝ) * (2 ^ n : ℝ) ^ 6 * (5 * (2 ^ n : ℝ) ^ 2 * (1 / ε)) ^ 2 =
            (25 * 10 ^ 10 : ℝ) * (2 ^ n : ℝ) ^ 10 * (1 / ε) ^ 2 := by ring
        linarith only [hstep, hrew]
      have hp2n : (2 ^ n : ℝ) ^ 10 ≤ (2 ^ n : ℝ) ^ 22 :=
        pow_le_pow_right₀ h2n_ge1 (by norm_num)
      have hpe : (1 / ε) ^ 2 ≤ (1 / ε) ^ 8 :=
        pow_le_pow_right₀ hinv_ε_ge1 (by norm_num)
      refine h1.trans ?_
      gcongr
    have hpos_m : 0 ≤ (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 := by positivity
    have hcomb1 : (4 * 10 ^ 9 * 5 * 5 * 16 ^ 12 : ℝ) * C₀ * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 ≤
        (4 * 10 ^ 9 * 5 * 5 * 16 ^ 12 : ℝ) * (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 := by
      have h := mul_le_mul_of_nonneg_right (show C₀ ≤ C₀ + 1 by linarith) hpos_m
      have h2 := mul_le_mul_of_nonneg_left h
        (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 9 * 5 * 5 * 16 ^ 12)
      linarith only [h2]
    have hcomb2 : (25 * 10 ^ 10 : ℝ) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 ≤
        (25 * 10 ^ 10 : ℝ) * (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ C₀ + 1 by linarith) hpos_m
      have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 25 * 10 ^ 10)
      linarith only [h2]
    have hconst : (4 * 10 ^ 9 * 5 * 5 * 16 ^ 12 : ℝ) + (25 * 10 ^ 10 : ℝ) ≤
        (10 ^ 26 : ℝ) := by norm_num
    have hsum_c :
        (4 * 10 ^ 9 * 5 * 5 * 16 ^ 12 : ℝ) * (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 +
          (25 * 10 ^ 10 : ℝ) * (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 ≤
        (10 ^ 26 : ℝ) * (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 := by
      have h := mul_le_mul_of_nonneg_right hconst
        (by positivity : 0 ≤ (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8)
      linarith only [h]
    linarith only [hcore_ops, ht1, ht2, hcomb1, hcomb2, hsum_c]
  unfold tomographyTotalOps
  push_cast
  have hR_sq_le : (R : ℝ) ≤ 40 * (Real.log (2 / δ)) ^ 2 := by
    have hlog_sq : Real.log (2 / δ) ≤ 2 * (Real.log (2 / δ)) ^ 2 := by
      nlinarith only [hlog_δ_ge]
    linarith only [hR_le, hlog_sq]
  have hR2_le : (R : ℝ) ^ 2 ≤ 400 * (Real.log (2 / δ)) ^ 2 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le 2
    have hrew : (20 * Real.log (2 / δ)) ^ 2 = 400 * (Real.log (2 / δ)) ^ 2 := by ring
    linarith only [h, hrew]
  have hterm1 : (R : ℝ) * (tomographyCoreOps cfg : ℝ) ≤
      (40 * 10 ^ 26 : ℝ) * (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 *
        (Real.log (2 / δ)) ^ 2 := by
    have hstep := mul_le_mul hR_sq_le hcore_poly (Nat.cast_nonneg _) (by positivity)
    have hrew : (40 * (Real.log (2 / δ)) ^ 2) *
        ((10 ^ 26 : ℝ) * (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8) =
        (40 * 10 ^ 26 : ℝ) * (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 *
          (Real.log (2 / δ)) ^ 2 := by ring
    linarith only [hstep, hrew]
  have hterm2 : (R : ℝ) ^ 2 * (2 ^ n : ℝ) ≤
      (400 : ℝ) * (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 * (Real.log (2 / δ)) ^ 2 := by
    have h2n_le : (2 ^ n : ℝ) ≤ (2 ^ n : ℝ) ^ 22 := by
      have h := pow_le_pow_right₀ h2n_ge1 (show 1 ≤ 22 by norm_num)
      simpa using h
    have hpe_ge1 : (1 : ℝ) ≤ (1 / ε) ^ 8 := one_le_pow₀ hinv_ε_ge1
    have h2n_prod : (2 ^ n : ℝ) ≤ (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 := by
      have h1 : (2 ^ n : ℝ) * 1 ≤ (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 :=
        mul_le_mul h2n_le hpe_ge1 (by norm_num) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ C₀ + 1 by linarith)
        (by positivity : 0 ≤ (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8)
      linarith only [h1, h2]
    have hstep := mul_le_mul hR2_le h2n_prod (by positivity) (by positivity)
    have hrew : 400 * (Real.log (2 / δ)) ^ 2 * ((C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8) =
        (400 : ℝ) * (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 * (Real.log (2 / δ)) ^ 2 := by ring
    linarith only [hstep, hrew]
  have hconst_fin : (40 * 10 ^ 26 : ℝ) + (400 : ℝ) ≤ (10 ^ 28 : ℝ) := by norm_num
  have hsum_fin := mul_le_mul_of_nonneg_right hconst_fin
    (by positivity : 0 ≤ (C₀ + 1) * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 * (Real.log (2 / δ)) ^ 2)
  linarith only [hterm1, hterm2, hsum_fin]

end RuntimeModel

section MainTheorems

/-- Theorem `lem:bound-total-error` (Section 3.2 of `arXiv:2601.04444`):
For every `n : ℕ` and `ε, δ ∈ (0, 1]`, there exists a nonadaptive Pauli product basis measurement
scheme `S` using `M ≤ C * 2^n * (n + 1)^2 * (n + log(2 / ε))^12 * log(2 / δ) / ε` copies of any
unknown `n`-qubit pure state `|ψ⟩` that outputs a normalized pure state `|ψ̂⟩` satisfying
`|⟪ψ̂, ψ⟫|² ≥ 1 - ε` with probability at least `1 - δ`. For `n ≥ 1`, `S` is the amplified
Algorithm 1 + Algorithm 2 + `majorityBallSelect` scheme with exact-arithmetic operation count
bounded by `C_t * (2^n)^22 * (1 / ε)^8 * (log(2 / δ))^2`. -/
theorem pureStateTomography_main :
    ∃ (C C_t : ℝ), 0 < C ∧ 0 < C_t ∧
      ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
        ∃ (M : ℕ) (S : RandomizedPauliBasisScheme n M (QubitState n)),
          (M : ℝ) ≤ C * (2 ^ n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 *
            ((n : ℝ) + Real.log (2 / ε)) ^ 12 * Real.log (2 / δ) / ε ∧
          (∀ (ψ : QubitState n) (hψ : ‖ψ‖ = 1),
            (∀ φ ∈ (S.outputDist (pureState ψ) (isDensityMatrix_pureState hψ)).support,
              ‖φ‖ = 1) ∧
            1 - δ ≤ ((S.outputDist (pureState ψ) (isDensityMatrix_pureState hψ)).toOuterMeasure
              {φ | ‖φ‖ = 1 ∧ 1 - ε ≤ ‖inner ℂ φ ψ‖ ^ 2}).toReal) ∧
          (1 ≤ n →
            ∃ (cfg : TreeTomographyConfig n (2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2))) (R : ℕ),
              M = R * cfg.totalMeasurements ∧
              (∀ (ψ : QubitState n) (hψ : ‖ψ‖ = 1),
                S.outputDist (pureState ψ) (isDensityMatrix_pureState hψ) =
                  (tomographyScheme cfg R
                    (((n + 1 : ℕ) : ℝ) *
                      Real.sqrt (2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2)))).outputDist
                    (pureState ψ) (isDensityMatrix_pureState hψ)) ∧
              (tomographyTotalOps cfg R : ℝ) ≤
                C_t * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 * (Real.log (2 / δ)) ^ 2) := by
  rcases exists_tomographyCoreConfig with ⟨C₀, hC₀, hCfg⟩
  refine ⟨90 * (4 ^ 12 : ℝ) * C₀, (10 ^ 28 : ℝ) * (C₀ + 1), by positivity, by positivity, ?_⟩
  intro n ε δ hε0 hε1 hδ0 hδ1
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ε_ge : (1 / 2 : ℝ) ≤ Real.log (2 / ε) := by
    have h2 : (2 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
    exact hlog2_ge.trans (Real.log_le_log (by norm_num) h2)
  have hlog_δ_ge : (1 / 2 : ℝ) ≤ Real.log (2 / δ) := by
    have h2 : (2 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
    exact hlog2_ge.trans (Real.log_le_log (by norm_num) h2)
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨0, trivialZeroQubitScheme, ?_, ?_, fun h ↦ by omega⟩
    · simp only [Nat.cast_zero]
      have hpos1 : (0 : ℝ) ≤ (0 : ℝ) + Real.log (2 / ε) := by linarith
      have hpos2 : (0 : ℝ) ≤ Real.log (2 / δ) := by linarith
      positivity
    · intro ψ hψ
      rw [trivialZeroQubitScheme_outputDist]
      constructor
      · intro φ hφ
        rw [PMF.mem_support_pure_iff] at hφ
        rw [hφ]
        exact norm_defaultKet 0
      · have hdist0 : pureFrobDist (defaultKet 0) ψ = 0 :=
          pureFrobDist_zero_qubits (norm_defaultKet 0) hψ
        have hfid := fidelity_ge_of_pureFrobDist_le (norm_defaultKet 0) hψ hdist0.le
        have hmem : defaultKet 0 ∈ {φ : QubitState 0 | ‖φ‖ = 1 ∧ 1 - ε ≤ ‖inner ℂ φ ψ‖ ^ 2} := by
          refine ⟨norm_defaultKet 0, ?_⟩
          linarith
        rw [PMF.toOuterMeasure_pure_apply]
        simp only [eq_true hmem, ↓reduceIte, ENNReal.toReal_one]
        linarith
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    set ε_int : ℝ := 2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2)
    have hn1_ge2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
    have hε_int_pos : 0 < ε_int := by dsimp only [ε_int]; positivity
    have hε_int_le1 : ε_int ≤ 1 := by
      dsimp only [ε_int]
      rw [div_le_one (by positivity)]
      nlinarith only [hε1, hn1_ge2]
    rcases hCfg n hn1 ε_int hε_int_pos hε_int_le1 with ⟨cfg, hM_core, hfc, hreps⟩
    set R : ℕ := max 1 (Nat.ceil (18 * Real.log (2 / δ)))
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_le : (R : ℝ) ≤ 20 * Real.log (2 / δ) := by
      have h1 : (1 : ℝ) ≤ 20 * Real.log (2 / δ) := by linarith
      have h2 : (Nat.ceil (18 * Real.log (2 / δ)) : ℝ) ≤ 20 * Real.log (2 / δ) := by
        have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ 18 * Real.log (2 / δ))
        linarith
      simp only [R, Nat.cast_max, Nat.cast_one]
      exact max_le h1 h2
    set η : ℝ := ((n + 1 : ℕ) : ℝ) * Real.sqrt ε_int
    refine ⟨R * cfg.totalMeasurements, tomographyScheme cfg R η, ?_, ?_, ?_⟩
    · -- Copy complexity bound
      have hB_int_le : (n : ℝ) + Real.log (2 / ε_int) ≤ 4 * ((n : ℝ) + Real.log (2 / ε)) :=
        log_rescaled_bound hε0 hε1
      have hB_int_nn : 0 ≤ (n : ℝ) + Real.log (2 / ε_int) := by
        have h2 : (1 : ℝ) ≤ 2 / ε_int := by rw [one_le_div hε_int_pos]; linarith
        have := Real.log_nonneg h2
        positivity
      have hM_core_bound : (cfg.totalMeasurements : ℝ) ≤
          (9 / 2 : ℝ) * (4 ^ 12 : ℝ) * C₀ * (2 ^ n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 *
            ((n : ℝ) + Real.log (2 / ε)) ^ 12 / ε := by
        have hpow : ((n : ℝ) + Real.log (2 / ε_int)) ^ 12 ≤
            (4 ^ 12 : ℝ) * ((n : ℝ) + Real.log (2 / ε)) ^ 12 := by
          have h1 := pow_le_pow_left₀ hB_int_nn hB_int_le 12
          rwa [mul_pow] at h1
        have h1 : C₀ * (2 ^ n : ℝ) * ((n : ℝ) + Real.log (2 / ε_int)) ^ 12 / ε_int ≤
            C₀ * (2 ^ n : ℝ) * ((4 ^ 12 : ℝ) * ((n : ℝ) + Real.log (2 / ε)) ^ 12) / ε_int := by
          gcongr
        refine hM_core.trans (h1.trans ?_)
        have hrew : C₀ * (2 ^ n : ℝ) * ((4 ^ 12 : ℝ) * ((n : ℝ) + Real.log (2 / ε)) ^ 12) /
            ε_int =
            (9 / 2 : ℝ) * (4 ^ 12 : ℝ) * C₀ * (2 ^ n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 *
              ((n : ℝ) + Real.log (2 / ε)) ^ 12 / ε := by
          dsimp only [ε_int]
          field_simp [hε0.ne']
        linarith only [hrew]
      rw [Nat.cast_mul]
      calc (R : ℝ) * (cfg.totalMeasurements : ℝ)
          ≤ (20 * Real.log (2 / δ)) *
              ((9 / 2 : ℝ) * (4 ^ 12 : ℝ) * C₀ * (2 ^ n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 *
                ((n : ℝ) + Real.log (2 / ε)) ^ 12 / ε) :=
            mul_le_mul hR_le hM_core_bound (Nat.cast_nonneg _) (by linarith)
        _ = 90 * (4 ^ 12 : ℝ) * C₀ * (2 ^ n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 *
              ((n : ℝ) + Real.log (2 / ε)) ^ 12 * Real.log (2 / δ) / ε := by ring
    · -- Support normalization & accuracy + probability ≥ 1 - δ
      intro ψ hψ
      rw [tomographyScheme_outputDist_eq cfg R η hψ]
      set coreP := tomographyCoreDist cfg ψ hψ
      set piP := Cslib.Probability.PMF.pi (fun _ : Fin R ↦ coreP)
      set agg : (Fin R → NodeCode n ε_int n) → QubitState n :=
        fun cs ↦ majorityBallSelect η (fun r ↦ decodeNodeCode (cs r))
      have hagg_norm : ∀ cs, ‖agg cs‖ = 1 :=
        fun cs ↦ norm_majorityBallSelect η (fun r ↦ norm_decodeNodeCode (cs r))
      constructor
      · intro φ hφ
        rw [PMF.mem_support_map_iff] at hφ
        rcases hφ with ⟨cs, _, rfl⟩
        exact hagg_norm cs
      · set goodSet : Set (QubitState n) := {φ | ‖φ‖ = 1 ∧ 1 - ε ≤ ‖inner ℂ φ ψ‖ ^ 2}
        have hcomp :
            ((piP.map agg).toOuterMeasure goodSet).toReal +
              ((piP.map agg).toOuterMeasure goodSetᶜ).toReal = 1 := by
          have h1 := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal (piP.map agg) goodSet
          have hto := congrArg ENNReal.toReal h1
          rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _),
            ENNReal.toReal_one] at hto
          exact hto
        have hfail_le : ((piP.map agg).toOuterMeasure goodSetᶜ).toReal ≤ δ := by
          rw [PMF.toOuterMeasure_map_apply]
          have hsub :
              (agg ⁻¹' goodSetᶜ) ⊆
              {cs : Fin R → NodeCode n ε_int n |
                ¬ R < 2 * (Finset.univ.filter (fun r : Fin R ↦
                  pureFrobDist (decodeNodeCode (cs r)) ψ ≤ η)).card} := by
            intro cs hcs hmaj
            simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, goodSet] at hcs
            apply hcs
            refine ⟨hagg_norm cs, ?_⟩
            have hdist := majorityBallSelect_accurate (η := η)
              (φs := fun r ↦ decodeNodeCode (cs r)) (ψ := ψ) hmaj
            have hfid := fidelity_ge_of_pureFrobDist_le (hagg_norm cs) hψ hdist
            have hsq : (3 * η) ^ 2 / 2 = ε := by
              dsimp only [η, ε_int]
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
              field_simp
              norm_num
            linarith only [hfid, hsq]
          have hmono := (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top piP _)
            (toOuterMeasure_ne_top piP _)).mpr (piP.toOuterMeasure.mono hsub)
          have hcore_fail :
              (coreP.toOuterMeasure
                {c | ¬ pureFrobDist (decodeNodeCode c) ψ ≤ η}).toReal ≤ 1 / 3 := by
            simpa only [not_le] using tomographyCoreDist_fail_le hε_int_pos cfg hfc hreps hψ
          have hamp := pmf_pi_majority_good coreP
            (fun c ↦ pureFrobDist (decodeNodeCode c) ψ ≤ η) hcore_fail hR1
          have hR_ge : 18 * Real.log (2 / δ) ≤ (R : ℝ) := by
            have h1 : 18 * Real.log (2 / δ) ≤ (Nat.ceil (18 * Real.log (2 / δ)) : ℝ) :=
              Nat.le_ceil _
            have h2 : (Nat.ceil (18 * Real.log (2 / δ)) : ℝ) ≤ (R : ℝ) := by
              exact_mod_cast le_max_right 1 (Nat.ceil (18 * Real.log (2 / δ)))
            exact h1.trans h2
          have hexp : 2 * Real.exp (-(R : ℝ) / 18) ≤ δ := by
            have h1 : -(R : ℝ) / 18 ≤ Real.log (δ / 2) := by
              rw [show Real.log (δ / 2) = -Real.log (2 / δ) by rw [← Real.log_inv, inv_div]]
              linarith
            calc 2 * Real.exp (-(R : ℝ) / 18) ≤ 2 * Real.exp (Real.log (δ / 2)) := by
                  gcongr
              _ = 2 * (δ / 2) := by rw [Real.exp_log (by positivity)]
              _ = δ := by ring
          exact hmono.trans (hamp.trans hexp)
        linarith only [hcomp, hfail_le]
    · -- Concrete runtime polynomial bound
      intro _
      exact ⟨cfg, R, rfl, fun _ _ ↦ rfl,
        tomographyTotalOps_poly_bound hC₀ hn1 hε0 hε1 hδ0 hδ1 cfg hM_core hreps hR_le⟩

/-- Theorem `lem:bound-total-error-intro` (Section 1 of `arXiv:2601.04444`):
Introduction restatement of the nearly time-optimal pure-state tomography theorem using only
nonadaptive Pauli product basis measurements (`Õ(2^n poly(n) log(1 / δ) / ε)` copies and
`poly(2^n, 1 / ε, log(2 / δ))` exact-arithmetic operations). -/
theorem pureStateTomography_intro :
    ∃ (C C_t : ℝ), 0 < C ∧ 0 < C_t ∧
      ∀ (n : ℕ) (ε δ : ℝ), 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
        ∃ (M : ℕ) (S : RandomizedPauliBasisScheme n M (QubitState n)),
          (M : ℝ) ≤ C * (2 ^ n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 *
            ((n : ℝ) + Real.log (2 / ε)) ^ 12 * Real.log (2 / δ) / ε ∧
          (∀ (ψ : QubitState n) (hψ : ‖ψ‖ = 1),
            (∀ φ ∈ (S.outputDist (pureState ψ) (isDensityMatrix_pureState hψ)).support,
              ‖φ‖ = 1) ∧
            1 - δ ≤ ((S.outputDist (pureState ψ) (isDensityMatrix_pureState hψ)).toOuterMeasure
              {φ | ‖φ‖ = 1 ∧ 1 - ε ≤ ‖inner ℂ φ ψ‖ ^ 2}).toReal) ∧
          (1 ≤ n →
            ∃ (cfg : TreeTomographyConfig n (2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2))) (R : ℕ),
              M = R * cfg.totalMeasurements ∧
              (∀ (ψ : QubitState n) (hψ : ‖ψ‖ = 1),
                S.outputDist (pureState ψ) (isDensityMatrix_pureState hψ) =
                  (tomographyScheme cfg R
                    (((n + 1 : ℕ) : ℝ) *
                      Real.sqrt (2 * ε / (9 * ((n + 1 : ℕ) : ℝ) ^ 2)))).outputDist
                    (pureState ψ) (isDensityMatrix_pureState hψ)) ∧
              (tomographyTotalOps cfg R : ℝ) ≤
                C_t * (2 ^ n : ℝ) ^ 22 * (1 / ε) ^ 8 * (Real.log (2 / δ)) ^ 2) :=
  pureStateTomography_main

end MainTheorems

section NonDegenerateWitnesses

/-- Single-qubit computational basis state `|0⟩`. -/
noncomputable def ket0 : QubitState 1 :=
  WithLp.toLp 2 (fun b : Fin 1 → Bool ↦ if b 0 then 0 else 1)

/-- Single-qubit computational basis state `|1⟩`. -/
noncomputable def ket1 : QubitState 1 :=
  WithLp.toLp 2 (fun b : Fin 1 → Bool ↦ if b 0 then 1 else 0)

private def fin1BoolEquiv : (Fin 1 → Bool) ≃ Bool where
  toFun f := f 0
  invFun b := fun _ ↦ b
  left_inv f := by funext i; fin_cases i; rfl
  right_inv _ := rfl

theorem norm_ket0 : ‖ket0‖ = 1 := by
  have hsq : ‖ket0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 := Fintype.sum_equiv fin1BoolEquiv
      (fun b : Fin 1 → Bool ↦ ‖ket0.ofLp b‖ ^ 2)
      (fun a : Bool ↦ ‖(if a then (0 : ℂ) else 1)‖ ^ 2)
      (fun b ↦ by rfl)
    rw [h1, Fintype.sum_bool]
    norm_num
  nlinarith [norm_nonneg ket0]

theorem norm_ket1 : ‖ket1‖ = 1 := by
  have hsq : ‖ket1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 := Fintype.sum_equiv fin1BoolEquiv
      (fun b : Fin 1 → Bool ↦ ‖ket1.ofLp b‖ ^ 2)
      (fun a : Bool ↦ ‖(if a then (1 : ℂ) else 0)‖ ^ 2)
      (fun b ↦ by rfl)
    rw [h1, Fintype.sum_bool]
    norm_num
  nlinarith [norm_nonneg ket1]

/-- Maximally entangled 2-qubit Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`, serving as a concrete
non-degenerate intended-domain witness with nontrivial entanglement and equal branch weights
`w₀ = w₁ = 1 / 2`. -/
noncomputable def bellState2 : QubitState 2 :=
  glueState ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) ket0 ket1

theorem norm_bellState2 : ‖bellState2‖ = 1 := by
  unfold bellState2
  refine norm_glueState ?_ norm_ket0 norm_ket1
  simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- Non-degenerate Frobenius separation between the Bell state `|Φ⁺⟩` and the product state
`|00⟩ = glueState 1 0 |0⟩ |1⟩`: `d_F(|Φ⁺⟩, |00⟩) = 1`. -/
theorem pureFrobDist_bellState2_ket00 :
    pureFrobDist bellState2 (glueState 1 0 ket0 ket1) = 1 := by
  have h00 : ‖glueState (1 : ℂ) 0 ket0 ket1‖ = 1 :=
    norm_glueState (by norm_num) norm_ket0 norm_ket1
  have hsq : pureFrobDist bellState2 (glueState 1 0 ket0 ket1) ^ 2 = 1 := by
    rw [pureFrobDist_sq norm_bellState2 h00]
    unfold bellState2
    rw [inner_glueState, inner_self_eq_norm_sq_to_K, norm_ket0]
    simp only [mul_zero, mul_one]
    norm_num
  nlinarith [pureFrobDist_nonneg bellState2 (glueState 1 0 ket0 ket1)]

/-- Non-degenerate joint non-vacuity witness for `pureStateTomography_main` instantiated on
the 2-qubit Bell state `|Φ⁺⟩`, accuracy `ε = 1 / 4`, and failure probability `δ = 1 / 4`. -/
theorem witness_pureStateTomography_bellState2 :
    ∃ (M : ℕ) (S : RandomizedPauliBasisScheme 2 M (QubitState 2)),
      (∀ φ ∈ (S.outputDist (pureState bellState2)
          (isDensityMatrix_pureState norm_bellState2)).support, ‖φ‖ = 1) ∧
      (3 / 4 : ℝ) ≤
        ((S.outputDist (pureState bellState2)
            (isDensityMatrix_pureState norm_bellState2)).toOuterMeasure
          {φ | ‖φ‖ = 1 ∧ (3 / 4 : ℝ) ≤ ‖inner ℂ φ bellState2‖ ^ 2}).toReal := by
  rcases pureStateTomography_main with ⟨C, C_t, _, _, hMain⟩
  rcases hMain 2 (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
    ⟨M, S, _, hAcc, _⟩
  rcases hAcc bellState2 norm_bellState2 with ⟨hsupp, hprob⟩
  refine ⟨M, S, hsupp, ?_⟩
  norm_num at hprob ⊢
  exact hprob

/-- Non-degenerate joint non-vacuity witness for `frobenius_distance_estimation` instantiated on
`ρ = |Φ⁺⟩⟨Φ⁺|` and `σ = |00⟩⟨00|` (with exact Frobenius distance `‖ρ - σ‖_F = 1`). -/
theorem witness_frobenius_bellState2_vs_ket00 :
    ∃ (M : ℕ) (S : TwoStateNonadaptivePauliScheme 2 M),
      S.failureProb (pureState bellState2) (pureState (glueState 1 0 ket0 ket1))
        (isDensityMatrix_pureState norm_bellState2)
        (isDensityMatrix_pureState (norm_glueState (by norm_num) norm_ket0 norm_ket1)) (1 / 4) ≤
        ((1 / 4 : ℝ) / (2 ^ 2 : ℝ)) ^ 10 * (1 / 4) := by
  rcases frobenius_distance_estimation with ⟨C, _, hFrob⟩
  rcases hFrob 2 (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) with ⟨M, S, _, hEst⟩
  exact ⟨M, S, hEst (pureState bellState2) (pureState (glueState 1 0 ket0 ket1))
    (isDensityMatrix_pureState norm_bellState2)
    (isDensityMatrix_pureState (norm_glueState (by norm_num) norm_ket0 norm_ket1))⟩

/-- Non-degenerate joint non-vacuity witness for `findCoeffs_correct` (`lem:find coeffs`)
instantiated directly on the Bell state `|Φ⁺⟩ = √(1/2)|0⟩⊗|0⟩ + √(1/2)|1⟩⊗|1⟩`. -/
theorem witness_findCoeffs_bellState2 :
    ∃ (M : ℕ) (S : TwoStateNonadaptivePauliScheme 2 M),
      ((S.classicalMultiOutcomeDist (pureState bellState2)
        (isDensityMatrix_pureState norm_bellState2)
        (gluingCandidates (1 / 40) ket0 ket1)
        (gluingCandidates_isDensityMatrix (1 / 40) norm_ket0 norm_ket1)).toOuterMeasure
        {w | ((1 + 2 : ℕ) : ℝ) * Real.sqrt (1 / 4) <
          pureFrobDist
            (glueState (findCoeffsSelect (1 / 40) S w.1.1.1 w.1.1.2 w.1.2 w.2).1
              (findCoeffsSelect (1 / 40) S w.1.1.1 w.1.1.2 w.1.2 w.2).2 ket0 ket1)
            bellState2}).toReal ≤ 1 / 4 := by
  rcases findCoeffs_correct with ⟨C, _, hFC⟩
  rcases hFC 1 (1 / 40) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
    ⟨M, S, _, hAcc⟩
  have h := hAcc (epsX := 1 / 4) (eps0 := 1 / 4) (eps1 := 1 / 4) (w₀ := 1 / 2) (w₁ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) norm_ket0 norm_ket1 norm_ket0 norm_ket1
    (by rw [pureFrobDist_self]; positivity) (by rw [pureFrobDist_self]; positivity)
  exact ⟨M, S, h⟩

/-- Non-degenerate joint non-vacuity witness for `rademacherNorm_estimation` instantiated on the
non-constant vector `v = (1/2, -1/2) ∈ [-1, 1]^2` with accuracy `α = 1 / 4`. -/
theorem witness_rademacherNorm_nondegenerate :
    ∃ (M : ℕ) (S : NonadaptiveRademacherScheme 2 M),
      S.failureProb ![((1 / 2 : ℝ)), -(1 / 2 : ℝ)] (1 / 4) ≤ 1 / 3 := by
  rcases rademacherNorm_estimation with ⟨C, _, hRad⟩
  rcases hRad 2 (by norm_num) (1 / 4) (by norm_num) (by norm_num) with ⟨M, S, _, hApp⟩
  have hv : ∀ i : Fin 2, ![((1 / 2 : ℝ)), -(1 / 2 : ℝ)] i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i; fin_cases i <;> constructor <;> norm_num
  have h := hApp ![((1 / 2 : ℝ)), -(1 / 2 : ℝ)] hv
  norm_num at h
  exact ⟨M, S, h⟩

end NonDegenerateWitnesses

end Papers.arxiv_2601_04444
