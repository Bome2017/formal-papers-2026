module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08783.CertificateBoxes
public import Papers.arxiv_2609_08783.ClosePairEstimators
import PaperLib.Probability.Concentration.Cantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Direct Close-Pair Geometry and Directional Spread (`lem:direct-pair-geometry`)

Formalizes the uniform design `pUnif` on `[0, 1]^d` and the fixed-sample geometric count and
directional spread lemma (`lem:direct-pair-geometry`, `m.tex:2596--2677`) for consecutive close
pairs `𝒜_n(δ)` of Dobriban, Mukherjee, Robins, and Wang (`arXiv:2609.08783v1`).

## Main declarations

* `Papers.«arxiv-2609.08783».pUnif`, `isProbabilityMeasure_designUnif`: uniform design density
  on `[0, 1]^d` and its probability measure instance.
* `Papers.«arxiv-2609.08783».directPair_geometry`: uniform-design event `E` of positive
  probability on which `c₁ n δ^d ≤ |𝒜_n(δ)| ≤ C₁ n δ^d` and
  `|𝒜_n(δ)|⁻¹ ∑_{(i,j) ∈ 𝒜_n(δ)} (X_{i,0} - X_{j,0})² ≥ c₁ H_n² δ²`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_08783

/-- Uniform design density `p(x) ≡ 1` on `[0, 1]^d`. -/
noncomputable def pUnif (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := fun _ => 1

lemma pUnif_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : pUnif d x = 1 := by rfl

lemma pUnif_eq (d : ℕ) : pUnif d = fun _ => 1 := by rfl

lemma isProbabilityMeasure_designUnif (d : ℕ) :
    IsProbabilityMeasure (designMeasure (pUnif d)) := by
  refine ⟨?_⟩
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (pUnif d x)) = 1 := by
    ext x; simp [pUnif_def]
  rw [designMeasure_def, h1, withDensity_one, Measure.restrict_apply_univ, volume_unitCube d]

private lemma normCoord_map_restrict_cellSet_unif {d : ℕ} (hd : 0 < d) (r : ℕ)
    (Q : CellIndex d r) :
    ((designMeasure (pUnif d)).restrict (cellSet hd r Q)).map (normCoord Q) =
      (2 ^ r : ℝ≥0∞)⁻¹ • (volume.restrict (unitCube d)) := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_normCoord Q) hA,
    Measure.restrict_apply (hA.preimage (measurable_normCoord Q)),
    smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  have heq : normCoord Q ⁻¹' A ∩ cellSet hd r Q =
      {x ∈ cellSet hd r Q | normCoord Q x ∈ A ∩ unitCube d} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxA, hxC⟩ => ⟨hxC, hxA, normCoord_mem_unitCube_of_mem_cellSet hxC⟩,
      fun ⟨hxC, hxA, _⟩ => ⟨hxA, hxC⟩⟩
  rw [heq, designMeasure_cellSet_preimage_normCoord hd r Q (pUnif d) measurable_const
    (hA.inter (measurableSet_unitCube d)) Set.inter_subset_right]
  simp only [pUnif_def, ENNReal.ofReal_one, setLIntegral_const, one_mul]

private lemma designUnif_prod_cellPairSet {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    {V : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hV : MeasurableSet V) (hV_sub : V ⊆ unitCube d ×ˢ unitCube d) :
    ((designMeasure (pUnif d)).prod (designMeasure (pUnif d)))
        {p | p.1 ∈ cellSet hd r Q ∧ p.2 ∈ cellSet hd r Q ∧
          (normCoord Q p.1, normCoord Q p.2) ∈ V} =
      ((2 ^ r : ℝ≥0∞)⁻¹ * (2 ^ r : ℝ≥0∞)⁻¹) * (volume.prod volume) V := by
  let μ₀ := designMeasure (pUnif d)
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_designUnif d
  have hC : MeasurableSet (cellSet hd r Q) := measurableSet_cellSet hd r Q
  have hS_eq : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ cellSet hd r Q ∧ p.2 ∈ cellSet hd r Q ∧ (normCoord Q p.1, normCoord Q p.2) ∈ V} =
      (Prod.map (normCoord Q) (normCoord Q) ⁻¹' V) ∩ (cellSet hd r Q ×ˢ cellSet hd r Q) := by
    ext ⟨u, v⟩; simp [Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage]; tauto
  rw [show designMeasure (pUnif d) = μ₀ from rfl, hS_eq, ← Measure.restrict_apply' (hC.prod hC),
    ← Measure.prod_restrict,
    ← Measure.map_apply ((measurable_normCoord Q).prodMap (measurable_normCoord Q)) hV,
    ← Measure.map_prod_map (μ₀.restrict (cellSet hd r Q)) (μ₀.restrict (cellSet hd r Q))
      (measurable_normCoord Q) (measurable_normCoord Q),
    normCoord_map_restrict_cellSet_unif hd r Q, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Measure.prod_restrict, Measure.restrict_apply' ((measurableSet_unitCube d).prod
      (measurableSet_unitCube d)), Set.inter_eq_left.mpr hV_sub]

private lemma volume_prod_unitCube_closePair_le (d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (volume.prod volume) ((unitCube d ×ˢ unitCube d) ∩
      {uv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        linfNorm (uv.1 - uv.2) ≤ δ}) ≤
      ENNReal.ofReal ((2 * δ) ^ d) := by
  let P := (unitCube d ×ˢ unitCube d) ∩
    {uv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | linfNorm (uv.1 - uv.2) ≤ δ}
  have hP : MeasurableSet P :=
    ((measurableSet_unitCube d).prod (measurableSet_unitCube d)).inter
      (measurableSet_closePairSet d δ)
  rw [Measure.prod_apply hP]
  have hslice : ∀ u : EuclideanSpace ℝ (Fin d),
      volume (Prod.mk u ⁻¹' P) ≤
        (unitCube d).indicator (fun _ => ENNReal.ofReal ((2 * δ) ^ d)) u := fun u => by
    by_cases hu : u ∈ unitCube d
    · rw [Set.indicator_of_mem hu]
      refine (measure_mono fun v hv => ?_).trans_eq (volume_closedLinfBox u hδ)
      simp only [P, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq] at hv
      rw [mem_closedLinfBox_iff, linfNorm_sub_comm]
      exact hv.2
    · have hem : Prod.mk u ⁻¹' P = ∅ := by
        ext v; simp [P, hu]
      rw [hem, measure_empty]
      exact bot_le
  exact (lintegral_mono hslice).trans_eq (by
    rw [lintegral_indicator_const (measurableSet_unitCube d), volume_unitCube d, mul_one])

private def geomSPlus {d : ℕ} (hd : 0 < d) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | (∀ j : Fin d, p.1 j ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) ∧
    p.1 ⟨0, hd⟩ + δ / 2 ≤ p.2 ⟨0, hd⟩ ∧ p.2 ⟨0, hd⟩ ≤ p.1 ⟨0, hd⟩ + 3 * δ / 4 ∧
    ∀ j : Fin d, j ≠ ⟨0, hd⟩ → p.1 j ≤ p.2 j ∧ p.2 j ≤ p.1 j + δ / 4}

private def geomVδ {d : ℕ} (hd : 0 < d) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  geomSPlus hd δ ∪ Prod.swap ⁻¹' geomSPlus hd δ

private lemma measurableSet_geomSPlus {d : ℕ} (hd : 0 < d) (δ : ℝ) :
    MeasurableSet (geomSPlus hd δ) := by
  have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ∀ j : Fin d, p.1 j ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp continuous_fst).measurable
  have h2 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.1 ⟨0, hd⟩ + δ / 2 ≤ p.2 ⟨0, hd⟩} :=
    measurableSet_le
      (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) ⟨0, hd⟩).comp continuous_fst).measurable.add
        measurable_const)
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) ⟨0, hd⟩).comp continuous_snd).measurable
  have h3 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.2 ⟨0, hd⟩ ≤ p.1 ⟨0, hd⟩ + 3 * δ / 4} :=
    measurableSet_le
      ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) ⟨0, hd⟩).comp continuous_snd).measurable
      (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) ⟨0, hd⟩).comp continuous_fst).measurable.add
        measurable_const)
  have h4 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      ∀ j : Fin d, j ≠ ⟨0, hd⟩ → p.1 j ≤ p.2 j ∧ p.2 j ≤ p.1 j + δ / 4} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hj : j = ⟨0, hd⟩
    · have huniv : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          j ≠ ⟨0, hd⟩ → p.1 j ≤ p.2 j ∧ p.2 j ≤ p.1 j + δ / 4} = Set.univ := by
        ext p; simp [hj]
      rw [huniv]; exact MeasurableSet.univ
    · have hpre : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          j ≠ ⟨0, hd⟩ → p.1 j ≤ p.2 j ∧ p.2 j ≤ p.1 j + δ / 4} =
          {p | p.1 j ≤ p.2 j} ∩ {p | p.2 j ≤ p.1 j + δ / 4} := by
        ext p; simp [hj]
      rw [hpre]
      exact (measurableSet_le
        ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp continuous_fst).measurable
        ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp continuous_snd).measurable).inter
        (measurableSet_le
          ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp continuous_snd).measurable
          (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).comp continuous_fst).measurable.add
            measurable_const))
  exact h1.inter (h2.inter (h3.inter h4))

private lemma measurableSet_geomVδ {d : ℕ} (hd : 0 < d) (δ : ℝ) :
    MeasurableSet (geomVδ hd δ) :=
  (measurableSet_geomSPlus hd δ).union ((measurableSet_geomSPlus hd δ).preimage measurable_swap)

private lemma geomSPlus_props {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {u v : EuclideanSpace ℝ (Fin d)} (huv : (u, v) ∈ geomSPlus hd δ) :
    u ∈ unitCube d ∧ v ∈ unitCube d ∧ linfNorm (u - v) ≤ δ ∧
      δ / 2 ≤ |u ⟨0, hd⟩ - v ⟨0, hd⟩| := by
  rcases huv with ⟨hu, hv0a, hv0b, hvj⟩
  refine ⟨mem_unitCube_iff.mpr fun j => ⟨by linarith [(hu j).1], by linarith [(hu j).2]⟩,
    mem_unitCube_iff.mpr fun j => ?_,
    (linfNorm_le_iff hδ0.le).mpr fun j => ?_, ?_⟩
  · by_cases hj : j = ⟨0, hd⟩
    · subst hj; exact ⟨by linarith [(hu ⟨0, hd⟩).1, hv0a], by linarith [(hu ⟨0, hd⟩).2, hv0b]⟩
    · exact ⟨by linarith [(hu j).1, (hvj j hj).1], by linarith [(hu j).2, (hvj j hj).2]⟩
  · by_cases hj : j = ⟨0, hd⟩
    · subst hj; rw [PiLp.sub_apply, abs_le]; constructor <;> linarith
    · rw [PiLp.sub_apply, abs_le]; constructor <;> linarith [(hvj j hj).1, (hvj j hj).2]
  · rw [abs_of_nonpos (by linarith)]; linarith

private lemma geomVδ_props {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    geomVδ hd δ ⊆ unitCube d ×ˢ unitCube d ∧
    (∀ u v, (u, v) ∈ geomVδ hd δ →
      linfNorm (u - v) ≤ δ ∧ δ / 2 ≤ |u ⟨0, hd⟩ - v ⟨0, hd⟩|) ∧
    (volume.prod volume) (geomVδ hd δ) = ENNReal.ofReal (2 * (1 / 16 : ℝ) ^ d * δ ^ d) := by
  have hsub : geomVδ hd δ ⊆ unitCube d ×ˢ unitCube d := by
    rintro ⟨u, v⟩ (h | h)
    · have hp := geomSPlus_props hd hδ0 hδ1 h; exact ⟨hp.1, hp.2.1⟩
    · have hp := geomSPlus_props hd hδ0 hδ1 h; exact ⟨hp.2.1, hp.1⟩
  have hpt : ∀ u v, (u, v) ∈ geomVδ hd δ →
      linfNorm (u - v) ≤ δ ∧ δ / 2 ≤ |u ⟨0, hd⟩ - v ⟨0, hd⟩| := by
    rintro u v (h | h)
    · have hp := geomSPlus_props hd hδ0 hδ1 h; exact ⟨hp.2.2.1, hp.2.2.2⟩
    · have hp := geomSPlus_props hd hδ0 hδ1 h
      rw [linfNorm_sub_comm, abs_sub_comm]; exact ⟨hp.2.2.1, hp.2.2.2⟩
  have hdisj : Disjoint (geomSPlus hd δ) (Prod.swap ⁻¹' geomSPlus hd δ) := by
    rw [Set.disjoint_left]; rintro ⟨u, v⟩ h1 h2
    rcases h1 with ⟨_, h1a, _, _⟩; rcases h2 with ⟨_, h2a, _, _⟩
    dsimp only [Prod.swap] at h2a
    linarith
  have hS_vol : (volume.prod volume) (geomSPlus hd δ) =
      ENNReal.ofReal ((1 / 16 : ℝ) ^ d * δ ^ d) := by
    rw [Measure.prod_apply (measurableSet_geomSPlus hd δ)]
    let B : Set (EuclideanSpace ℝ (Fin d)) :=
      {u | ∀ j : Fin d, u j ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)}
    have hmp := PiLp.volume_preserving_ofLp (Fin d)
    have hB_meas : MeasurableSet B := by
      dsimp [B]; rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable
    have hB_vol : volume B = ENNReal.ofReal ((1 / 4 : ℝ) ^ d) := by
      have hpre : (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
          Set.univ.pi (fun _ => Set.Icc (1 / 4 : ℝ) (1 / 2)) = B := by
        ext u; simp [B, Pi.le_def, forall_and]
      rw [← hpre, hmp.measure_preimage
          (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
        volume_pi, Measure.pi_pi]
      simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by norm_num)]
      norm_num
    have hslice : ∀ u, volume (Prod.mk u ⁻¹' geomSPlus hd δ) =
        B.indicator (fun _ => ENNReal.ofReal ((δ / 4) ^ d)) u := fun u => by
      by_cases hu : u ∈ B
      · rw [Set.indicator_of_mem hu]
        have huB : ∀ j : Fin d, u j ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := hu
        let a : Fin d → ℝ := fun j => if j = ⟨0, hd⟩ then u j + δ / 2 else u j
        have hpre : (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
            Set.univ.pi (fun j => Set.Icc (a j) (a j + δ / 4)) =
            Prod.mk u ⁻¹' geomSPlus hd δ := by
          ext v
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
            geomSPlus, Set.mem_ofPred_eq]
          constructor
          · intro hv
            have hv0 := hv ⟨0, hd⟩
            simp only [a, ↓reduceIte] at hv0
            refine ⟨huB, hv0.1, by linarith [hv0.2], fun j hj => ?_⟩
            have hvv := hv j
            simp only [a, hj, ↓reduceIte] at hvv
            exact hvv
          · rintro ⟨_, hv0a, hv0b, hvj⟩ j
            by_cases hj : j = ⟨0, hd⟩
            · subst hj; simp only [a, ↓reduceIte]; exact ⟨hv0a, by linarith⟩
            · simp only [a, hj, ↓reduceIte]; exact hvj j hj
        rw [← hpre, hmp.measure_preimage
            (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
          volume_pi, Measure.pi_pi]
        simp [Real.volume_Icc, ← ENNReal.ofReal_pow (by positivity : 0 ≤ δ / 4)]
      · have hem : Prod.mk u ⁻¹' geomSPlus hd δ = ∅ := by
          ext v; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          exact fun hv => hu hv.1
        rw [hem, measure_empty, Set.indicator_of_notMem hu]
    simp_rw [hslice]
    rw [lintegral_indicator_const hB_meas, hB_vol, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_eq_mul_inv, mul_pow, mul_assoc, ← mul_pow]
    norm_num; ring
  have hswap_vol : (volume.prod volume) (Prod.swap ⁻¹' geomSPlus hd δ) =
      (volume.prod volume) (geomSPlus hd δ) := by
    have hmp_sw : MeasurePreserving (Prod.swap :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → _)
        (volume.prod volume) (volume.prod volume) :=
      Measure.measurePreserving_swap
    exact hmp_sw.measure_preimage (measurableSet_geomSPlus hd δ).nullMeasurableSet
  have hV_vol : (volume.prod volume) (geomVδ hd δ) =
      ENNReal.ofReal (2 * (1 / 16 : ℝ) ^ d * δ ^ d) := by
    rw [geomVδ, measure_union hdisj ((measurableSet_geomSPlus hd δ).preimage measurable_swap),
      hswap_vol, hS_vol, ← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1; ring
  exact ⟨hsub, hpt, hV_vol⟩

private lemma measure_pi_embedding_split_unif {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n k : ℕ} (π : Fin k ↪ Fin n)
    (E : Set (Fin k → α)) (B : Set α) :
    Measure.pi (fun _ : Fin n => μ)
        {X : Fin n → α | (fun j : Fin k => X (π j)) ∈ E ∧
          ∀ i : Fin n, i ∉ Set.range π → X i ∈ B} =
      Measure.pi (fun _ : Fin k => μ) E * (μ B) ^ (n - k) := by
  classical
  have hcard : Fintype.card {i : Fin n // i ∉ Set.range π} = n - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hsr : Finset.univ.filter (fun i : Fin n => i ∈ Set.range π) = Finset.univ.image π := by
      ext i; simp [Set.mem_range]
    rw [Fintype.card_subtype, hsr, Finset.card_image_of_injective _ π.injective, Finset.card_fin]
  let eC : Fin (n - k) ≃ {i : Fin n // i ∉ Set.range π} := (Fintype.equivFinOfCardEq hcard).symm
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := Equiv.ofBijective (Sum.elim π (fun j => (eC j).1))
    ⟨by rintro (a | a) (b | b) hab
        · exact congrArg Sum.inl (π.injective hab)
        · exact absurd ⟨a, hab⟩ (eC b).2
        · exact absurd ⟨b, hab.symm⟩ (eC a).2
        · exact congrArg Sum.inr (eC.injective (Subtype.ext hab)),
     fun i => by by_cases hi : i ∈ Set.range π
                 · rcases hi with ⟨a, rfl⟩; exact ⟨Sum.inl a, rfl⟩
                 · exact ⟨Sum.inr (eC.symm ⟨i, hi⟩),
                     congrArg Subtype.val (eC.apply_symm_apply _)⟩⟩
  let e₁ := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) e).symm
  let e₂ := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (n - k) => α)
  have hmp₁ := (measurePreserving_piCongrLeft (fun _ : Fin n => μ) e).symm
  have hmp₂ := measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (n - k) => μ)
  have hpre : {X : Fin n → α | (fun j => X (e (Sum.inl j))) ∈ E ∧
      (fun j => X (e (Sum.inr j))) ∈ Set.univ.pi (fun _ : Fin (n - k) => B)} =
      (e₁.trans e₂) ⁻¹' (E ×ˢ Set.univ.pi (fun _ : Fin (n - k) => B)) := by
    ext X
    change _ ↔ (fun j => X (e (Sum.inl j))) ∈ E ∧
      (fun j => X (e (Sum.inr j))) ∈ Set.univ.pi (fun _ : Fin (n - k) => B)
    rfl
  have hset : {X : Fin n → α | (fun j => X (π j)) ∈ E ∧
      ∀ i : Fin n, i ∉ Set.range π → X i ∈ B} =
      {X : Fin n → α | (fun j => X (e (Sum.inl j))) ∈ E ∧
        (fun j => X (e (Sum.inr j))) ∈ Set.univ.pi (fun _ : Fin (n - k) => B)} := by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine and_congr_right fun _ => ⟨fun h j => h (e (Sum.inr j)) (eC j).2, fun h i hi => ?_⟩
    have he_r : e (Sum.inr (eC.symm ⟨i, hi⟩)) = i :=
      congrArg Subtype.val (eC.apply_symm_apply ⟨i, hi⟩)
    simpa [he_r] using h (eC.symm ⟨i, hi⟩)
  rw [hset, hpre, (hmp₂.comp hmp₁).measure_preimage_equiv, Measure.prod_prod, Measure.pi_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma card_swap_half_cp {α : Type*} [Fintype α] (σ : Equiv.Perm α) (hσ : σ.symm = σ)
    (P : α → Prop) [DecidablePred P] (hP : ∀ x, P x ↔ ¬ P (σ x)) :
    2 * Fintype.card {x // P x} = Fintype.card α := by
  let f : {x // P x} ⊕ {x // P x} → α := Sum.elim Subtype.val (fun x => σ x.1)
  have hσ2 : ∀ x, σ (σ x) = x := fun x => by
    calc σ (σ x) = σ (σ.symm x) := by rw [hσ]
      _ = x := σ.apply_symm_apply x
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun x => ?_⟩
    · rintro (a | a) (b | b) hab
      · exact congrArg Sum.inl (Subtype.ext hab)
      · dsimp [f] at hab; exact absurd a.2 (by rw [hab]; exact (hP b.1).mp b.2)
      · dsimp [f] at hab; exact absurd b.2 (by rw [← hab]; exact (hP a.1).mp a.2)
      · exact congrArg Sum.inr (Subtype.ext (σ.injective hab))
    · by_cases hx : P x
      · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
      · refine ⟨Sum.inr ⟨σ x, (hP (σ x)).mpr (by rwa [hσ2])⟩, hσ2 x⟩
  have hc := Fintype.card_of_bijective hbij; rwa [Fintype.card_sum, ← two_mul] at hc

private lemma card_pair_embed_lt (n : ℕ) :
    2 * Fintype.card {π : Fin 2 ↪ Fin n // π 0 < π 1} = n * (n - 1) := by
  classical
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 2 ↪ Fin n) :=
    { toFun := fun π => σ.toEmbedding.trans π
      invFun := fun π => σ.toEmbedding.trans π
      left_inv := fun π => by ext i; fin_cases i <;> simp [σ]
      right_inv := fun π => by ext i; fin_cases i <;> simp [σ] }
  have hP : ∀ π : Fin 2 ↪ Fin n, (π 0 < π 1) ↔ ¬ ((τ π) 0 < (τ π) 1) := fun π => by
    have h1 : (τ π) 0 = π 1 := by simp [τ, σ]
    have h2 : (τ π) 1 = π 0 := by simp [τ, σ]
    rw [h1, h2, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (fun heq => by
      have := π.injective heq; exact absurd this (by decide))⟩
  have hc := card_swap_half_cp τ rfl (fun π => π 0 < π 1) hP
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_succ, Nat.descFactorial_one] at hc
  simpa [mul_comm] using hc

private def geomCellEvent {d : ℕ} (hd : 0 < d) (r n : ℕ) (Q : CellIndex d r) (δ : ℝ)
    (π : Fin 2 ↪ Fin n) : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {X | X (π 0) ∈ cellSet hd r Q ∧ X (π 1) ∈ cellSet hd r Q ∧
    (normCoord Q (X (π 0)), normCoord Q (X (π 1))) ∈ geomVδ hd δ ∧
    ∀ i : Fin n, i ∉ Set.range π → X i ∉ cellSet hd r Q}

private def geomCellSet {d : ℕ} (hd : 0 < d) (r n : ℕ) (Q : CellIndex d r) (δ : ℝ) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  ⋃ π : {π : Fin 2 ↪ Fin n // π 0 < π 1}, geomCellEvent hd r n Q δ π.1

private lemma measurableSet_geomCellEvent {d : ℕ} (hd : 0 < d) (r n : ℕ) (Q : CellIndex d r)
    (δ : ℝ) (π : Fin 2 ↪ Fin n) :
    MeasurableSet (geomCellEvent hd r n Q δ π) := by
  have hC := measurableSet_cellSet hd r Q
  have h1 : MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | X (π 0) ∈ cellSet hd r Q} :=
    hC.preimage (measurable_pi_apply (π 0))
  have h2 : MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) | X (π 1) ∈ cellSet hd r Q} :=
    hC.preimage (measurable_pi_apply (π 1))
  have h3 : MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) |
      (normCoord Q (X (π 0)), normCoord Q (X (π 1))) ∈ geomVδ hd δ} :=
    (measurableSet_geomVδ hd δ).preimage
      (((measurable_normCoord Q).comp (measurable_pi_apply (π 0))).prodMk
        ((measurable_normCoord Q).comp (measurable_pi_apply (π 1))))
  have h4 : MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) |
      ∀ i : Fin n, i ∉ Set.range π → X i ∉ cellSet hd r Q} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i ∈ Set.range π
    · have huniv : {X : Fin n → EuclideanSpace ℝ (Fin d) |
          i ∉ Set.range π → X i ∉ cellSet hd r Q} = Set.univ := by
        ext X; simp [hi]
      rw [huniv]; exact MeasurableSet.univ
    · have hpre : {X : Fin n → EuclideanSpace ℝ (Fin d) |
          i ∉ Set.range π → X i ∉ cellSet hd r Q} =
          (fun X => X i) ⁻¹' (cellSet hd r Q)ᶜ := by
        ext X; simp [hi]
      rw [hpre]; exact hC.compl.preimage (measurable_pi_apply i)
  exact h1.inter (h2.inter (h3.inter h4))

private lemma measurableSet_geomCellSet {d : ℕ} (hd : 0 < d) (r n : ℕ) (Q : CellIndex d r)
    (δ : ℝ) :
    MeasurableSet (geomCellSet hd r n Q δ) :=
  MeasurableSet.iUnion fun π => measurableSet_geomCellEvent hd r n Q δ π.1

private lemma pairwise_disjoint_geomCellEvent {d : ℕ} (hd : 0 < d) (r n : ℕ)
    (Q : CellIndex d r) (δ : ℝ) :
    Pairwise (Function.onFun Disjoint fun π : {π : Fin 2 ↪ Fin n // π 0 < π 1} =>
      geomCellEvent hd r n Q δ π.1) := by
  intro π₁ π₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro X h1 h2
  apply hne
  have hrng : Set.range π₁.1 = Set.range π₂.1 := by
    ext i
    simp only [Set.mem_range]
    constructor
    · rintro ⟨a, rfl⟩
      by_contra hnot
      have hin : X (π₁.1 a) ∈ cellSet hd r Q := by fin_cases a <;> [exact h1.1; exact h1.2.1]
      exact h2.2.2.2 _ hnot hin
    · rintro ⟨a, rfl⟩
      by_contra hnot
      have hin : X (π₂.1 a) ∈ cellSet hd r Q := by fin_cases a <;> [exact h2.1; exact h2.2.1]
      exact h1.2.2.2 _ hnot hin
  have h01 : ∀ (π : {π : Fin 2 ↪ Fin n // π 0 < π 1}),
      (π.1 0 ∈ Set.range π.1 ∧ π.1 1 ∈ Set.range π.1) := fun π => ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have h0a : π₁.1 0 = π₂.1 0 ∨ π₁.1 0 = π₂.1 1 := by
    have hm : π₁.1 0 ∈ Set.range π₂.1 := hrng ▸ (h01 π₁).1
    rcases hm with ⟨a, ha⟩; fin_cases a <;> [exact Or.inl ha.symm; exact Or.inr ha.symm]
  have h1a : π₁.1 1 = π₂.1 0 ∨ π₁.1 1 = π₂.1 1 := by
    have hm : π₁.1 1 ∈ Set.range π₂.1 := hrng ▸ (h01 π₁).2
    rcases hm with ⟨a, ha⟩; fin_cases a <;> [exact Or.inl ha.symm; exact Or.inr ha.symm]
  have h0b : π₂.1 0 = π₁.1 0 ∨ π₂.1 0 = π₁.1 1 := by
    have hm : π₂.1 0 ∈ Set.range π₁.1 := hrng.symm ▸ (h01 π₂).1
    rcases hm with ⟨a, ha⟩; fin_cases a <;> [exact Or.inl ha.symm; exact Or.inr ha.symm]
  have hlt1 : (π₁.1 0).val < (π₁.1 1).val := π₁.2
  have hlt2 : (π₂.1 0).val < (π₂.1 1).val := π₂.2
  have h0_eq : π₁.1 0 = π₂.1 0 := by
    rcases h0a with h | h <;> rcases h0b with h' | h'
    · exact h
    · exact False.elim (by
        have := congrArg Fin.val h; have := congrArg Fin.val h'; omega)
    · exact False.elim (by
        have := congrArg Fin.val h; have := congrArg Fin.val h'; omega)
    · exact False.elim (by
        have := congrArg Fin.val h; have := congrArg Fin.val h'; omega)
  have h1_eq : π₁.1 1 = π₂.1 1 := by
    rcases h1a with h | h
    · exact False.elim (π₁.2.ne (h0_eq.trans h.symm))
    · exact h
  exact Subtype.ext (DFunLike.ext _ _ fun a => by fin_cases a <;> assumption)

private lemma mem_geomCellSet_implies_directClosePairs {d : ℕ} (hd : 0 < d) (r n : ℕ)
    (Q : CellIndex d r) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : X ∈ geomCellSet hd r n Q δ) :
    ∃ i j : Fin n, (Q, i, j) ∈ directClosePairs hd r X δ ∧
      (1 / 16 : ℝ) * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / d)) ^ 2 * δ ^ 2 ≤
        (X i ⟨0, hd⟩ - X j ⟨0, hd⟩) ^ 2 := by
  classical
  rw [geomCellSet, Set.mem_iUnion] at hX
  obtain ⟨⟨π, hπ⟩, hX0, hX1, hV, hout⟩ := hX
  have hS : cellIndices hd r Q X = {π 0, π 1} := by
    ext i
    simp only [mem_cellIndices_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hi => by_contra fun hno => hout i ?_ hi, ?_⟩
    · rintro ⟨a, rfl⟩; fin_cases a <;> simp at hno
    · rintro (rfl | rfl) <;> assumption
  have hocc : cellOccupancy hd r Q X = 2 := by
    rw [cellOccupancy_def, hS, Finset.card_pair hπ.ne]
  let i₀ : Fin n := (cellOrderIso hd r Q X ⟨0, by omega⟩).1
  let i₁ : Fin n := (cellOrderIso hd r Q X ⟨1, by omega⟩).1
  have hi₀_mem : i₀ ∈ cellIndices hd r Q X := (cellOrderIso hd r Q X ⟨0, by omega⟩).2
  have hi₁_mem : i₁ ∈ cellIndices hd r Q X := (cellOrderIso hd r Q X ⟨1, by omega⟩).2
  have hi₀₁_lt : i₀ < i₁ :=
    cellOrderIso_strictMono hd r Q X (Fin.mk_lt_mk.mpr (by decide : 0 < 1))
  have hi₀_eq : i₀ = π 0 := by
    have h0 : i₀ = π 0 ∨ i₀ = π 1 := by simpa [hS] using hi₀_mem
    have h1 : i₁ = π 0 ∨ i₁ = π 1 := by simpa [hS] using hi₁_mem
    rcases h0 with ha | ha <;> rcases h1 with hb | hb
    · exact False.elim (hi₀₁_lt.ne (ha.trans hb.symm))
    · exact ha
    · exact False.elim (lt_asymm (ha ▸ hb ▸ hi₀₁_lt) hπ)
    · exact False.elim (hi₀₁_lt.ne (ha.trans hb.symm))
  have hi₁_eq : i₁ = π 1 := by
    have h0 : i₀ = π 0 ∨ i₀ = π 1 := by simpa [hS] using hi₀_mem
    have h1 : i₁ = π 0 ∨ i₁ = π 1 := by simpa [hS] using hi₁_mem
    rcases h0 with ha | ha <;> rcases h1 with hb | hb
    · exact False.elim (hi₀₁_lt.ne (ha.trans hb.symm))
    · exact hb
    · exact False.elim (lt_asymm (ha ▸ hb ▸ hi₀₁_lt) hπ)
    · exact False.elim (hi₀₁_lt.ne (ha.trans hb.symm))
  have hV' : (normCoord Q (X i₀), normCoord Q (X i₁)) ∈ geomVδ hd δ := by
    rwa [hi₀_eq, hi₁_eq]
  have hpt := (geomVδ_props hd hδ0 hδ1).2.1 _ _ hV'
  refine ⟨i₀, i₁, (mem_directClosePairs_iff hd r X δ (Q, i₀, i₁)).mpr
    ⟨hi₀_mem, hi₁_mem, 0, by simp [i₀], by simp [i₁], hpt.1⟩, ?_⟩
  have hcoord : X i₀ ⟨0, hd⟩ - X i₁ ⟨0, hd⟩ =
      cellSide d r ⟨0, hd⟩ *
        (normCoord Q (X i₀) ⟨0, hd⟩ - normCoord Q (X i₁) ⟨0, hd⟩) := by
    calc X i₀ ⟨0, hd⟩ - X i₁ ⟨0, hd⟩
        = cellMap Q (normCoord Q (X i₀)) ⟨0, hd⟩ - cellMap Q (normCoord Q (X i₁)) ⟨0, hd⟩ := by
          rw [cellMap_normCoord, cellMap_normCoord]
      _ = cellSide d r ⟨0, hd⟩ *
            (normCoord Q (X i₀) ⟨0, hd⟩ - normCoord Q (X i₁) ⟨0, hd⟩) := by
          simp only [cellMap_apply]; ring
  have hside := (cellSide_aspect_bounds hd r ⟨0, hd⟩).1
  rw [hcoord, mul_pow]
  have hsq1 : (1 / 4 : ℝ) * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / d)) ^ 2 ≤ cellSide d r ⟨0, hd⟩ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hside 2
    rwa [mul_pow, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h1
  have hsq2 : δ ^ 2 / 4 ≤ (normCoord Q (X i₀) ⟨0, hd⟩ - normCoord Q (X i₁) ⟨0, hd⟩) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hpt.2 2
    rwa [sq_abs, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
  calc (1 / 16 : ℝ) * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / d)) ^ 2 * δ ^ 2
      = ((1 / 4 : ℝ) * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / d)) ^ 2) * (δ ^ 2 / 4) := by ring
    _ ≤ cellSide d r ⟨0, hd⟩ ^ 2 *
          (normCoord Q (X i₀) ⟨0, hd⟩ - normCoord Q (X i₁) ⟨0, hd⟩) ^ 2 :=
        mul_le_mul hsq1 hsq2 (by positivity) (sq_nonneg _)

private noncomputable def geomCellInd {d : ℕ} (hd : 0 < d) (r n : ℕ) (Q : CellIndex d r)
    (δ : ℝ) : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := by
  classical
  exact (geomCellSet hd r n Q δ).indicator 1

private noncomputable def geomPairsCount {d : ℕ} (hd : 0 < d) (r n : ℕ) (δ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ Q : CellIndex d r, geomCellInd hd r n Q δ X

private lemma measurable_geomCellInd {d : ℕ} (hd : 0 < d) (r n : ℕ) (Q : CellIndex d r)
    (δ : ℝ) : Measurable (geomCellInd hd r n Q δ) :=
  measurable_const.indicator (measurableSet_geomCellSet hd r n Q δ)

private lemma memLp_geomCellInd {d : ℕ} (hd : 0 < d) (r n : ℕ) (Q : CellIndex d r)
    (δ : ℝ) (P : Measure (Fin n → EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] :
    MemLp (geomCellInd hd r n Q δ) 2 P := by
  classical
  refine MemLp.of_bound (measurable_geomCellInd hd r n Q δ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun X => ?_)
  dsimp [geomCellInd]; rw [Set.indicator_apply]; split_ifs <;> norm_num

private lemma geomCellInd_mul_self {d : ℕ} (hd : 0 < d) (r n : ℕ) (Q : CellIndex d r)
    (δ : ℝ) :
    (fun X => geomCellInd hd r n Q δ X * geomCellInd hd r n Q δ X) = geomCellInd hd r n Q δ := by
  classical
  ext X; dsimp [geomCellInd]; rw [Set.indicator_apply]; split_ifs <;> norm_num

private lemma designUnif_cellSet_prob {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r) :
    (designMeasure (pUnif d)).real (cellSet hd r Q) = (2 ^ r : ℝ)⁻¹ := by
  have hsub : {x ∈ cellSet hd r Q | normCoord Q x ∈ unitCube d} = cellSet hd r Q := by
    ext x; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact normCoord_mem_unitCube_of_mem_cellSet
  rw [measureReal_def, ← hsub,
    designMeasure_cellSet_preimage_normCoord hd r Q (pUnif d) measurable_const
      (measurableSet_unitCube d) Subset.rfl]
  have heq : (fun u : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (pUnif d (cellMap Q u))) =
      fun _ => 1 := by
    ext u; simp [pUnif_def]
  rw [heq, setLIntegral_const, volume_unitCube d, one_mul, mul_one,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

private lemma designUnif_geomVδ_pair_prob {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4) :
    ((designMeasure (pUnif d)).prod (designMeasure (pUnif d))).real
        {p | p.1 ∈ cellSet hd r Q ∧ p.2 ∈ cellSet hd r Q ∧
          (normCoord Q p.1, normCoord Q p.2) ∈ geomVδ hd δ} =
      (2 ^ r : ℝ)⁻¹ ^ 2 * (2 * (1 / 16 : ℝ) ^ d * δ ^ d) := by
  have hV_prop := geomVδ_props hd hδ0 hδ14
  rw [measureReal_def, designUnif_prod_cellPairSet hd r Q (measurableSet_geomVδ hd δ) hV_prop.1,
    hV_prop.2.2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity), sq]

private lemma directPair_geom_xi_mean {d : ℕ} (hd : 0 < d) {lam0 : ℝ} (hlam : 0 < lam0)
    {n : ℕ} (hn4 : 4 ≤ n) (hlam4 : 4 * lam0 ≤ (n : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4) :
    let r := dyadicScaleExp lam0 n
    let P := designPiMeasure (pUnif d) n
    let v_δ := 2 * (1 / 16 : ℝ) ^ d * δ ^ d
    ∀ Q : CellIndex d r,
      (P[geomCellInd hd r n Q δ] =
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) *
          (1 - (2 ^ r : ℝ)⁻¹) ^ (n - 2)) ∧
      ((lam0 ^ 2 / 16) * Real.exp (-4 * lam0) * v_δ ≤ P[geomCellInd hd r n Q δ]) ∧
      (P[geomCellInd hd r n Q δ] ≤ (n : ℝ) ^ 2 / 2 * (2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) := by
  classical
  intro r P v_δ Q
  have hlam_n : lam0 ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  let μ₀ := designMeasure (pUnif d)
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_designUnif d
  have : IsProbabilityMeasure P := by dsimp [P]; rw [designPiMeasure_def]; infer_instance
  obtain ⟨hJ_low, hJ_upp⟩ := cellCount_asymp hlam hlam_n
  have h2r_low : (n : ℝ) / (2 * lam0) ≤ (2 ^ r : ℝ) := by
    simpa [r, cellCount_def] using hJ_low
  have h2r_upp : (2 ^ r : ℝ) ≤ 2 * (n : ℝ) / lam0 := by
    simpa [r, cellCount_def] using hJ_upp
  have h2r_ge2 : (2 : ℝ) ≤ (2 ^ r : ℝ) := by
    have : 2 ≤ (n : ℝ) / (2 * lam0) := (le_div_iff₀ (mul_pos zero_lt_two hlam)).mpr (by linarith)
    exact this.trans h2r_low
  have h2r_inv_half : (2 ^ r : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa using inv_anti₀ zero_lt_two h2r_ge2
  have hv_δ_pos : 0 < v_δ := by positivity
  have hpair_prob := designUnif_geomVδ_pair_prob hd r Q hδ0 hδ14
  have hcell_prob := designUnif_cellSet_prob hd r Q
  have hξ_eq : P[geomCellInd hd r n Q δ] =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) *
        (1 - (2 ^ r : ℝ)⁻¹) ^ (n - 2) := by
    have h1 : P[geomCellInd hd r n Q δ] = P.real (geomCellSet hd r n Q δ) := by
      dsimp [geomCellInd]; exact integral_indicator_one (measurableSet_geomCellSet hd r n Q δ)
    rw [h1, geomCellSet, measureReal_iUnion_fintype (pairwise_disjoint_geomCellEvent hd r n Q δ)
      fun π => measurableSet_geomCellEvent hd r n Q δ π.1]
    have hterm : ∀ π : {π : Fin 2 ↪ Fin n // π 0 < π 1},
        P.real (geomCellEvent hd r n Q δ π.1) =
          (2 ^ r : ℝ)⁻¹ ^ 2 * v_δ * (1 - (2 ^ r : ℝ)⁻¹) ^ (n - 2) := fun π => by
      let S₂ : Set (Fin 2 → EuclideanSpace ℝ (Fin d)) := {U | U 0 ∈ cellSet hd r Q ∧
        U 1 ∈ cellSet hd r Q ∧ (normCoord Q (U 0), normCoord Q (U 1)) ∈ geomVδ hd δ}
      have hev : geomCellEvent hd r n Q δ π.1 =
          {X : Fin n → EuclideanSpace ℝ (Fin d) |
            (fun j : Fin 2 => X (π.1 j)) ∈ S₂ ∧
            ∀ i : Fin n, i ∉ Set.range π.1 → X i ∈ (cellSet hd r Q)ᶜ} := by
        ext X; simp only [geomCellEvent, S₂, Set.mem_ofPred_eq, Set.mem_compl_iff]; tauto
      have hmp2 := measurePreserving_piFinTwo (fun _ : Fin 2 => μ₀)
      have hS2 : (Measure.pi fun _ : Fin 2 => μ₀).real S₂ = (2 ^ r : ℝ)⁻¹ ^ 2 * v_δ := by
        rw [measureReal_def, ← hpair_prob, measureReal_def]
        congr 1
        have hpre : (MeasurableEquiv.piFinTwo (fun _ => EuclideanSpace ℝ (Fin d))) ⁻¹'
            {p | p.1 ∈ cellSet hd r Q ∧ p.2 ∈ cellSet hd r Q ∧
              (normCoord Q p.1, normCoord Q p.2) ∈ geomVδ hd δ} = S₂ := by
          ext U; simp [S₂]
        rw [← hpre, hmp2.measure_preimage_equiv]
      rw [measureReal_def, show P = Measure.pi (fun _ : Fin n => μ₀) from by
          dsimp [P]; rw [designPiMeasure_def], hev,
        measure_pi_embedding_split_unif μ₀ π.1 S₂ (cellSet hd r Q)ᶜ, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def, hS2,
        probReal_compl_eq_one_sub (measurableSet_cellSet hd r Q), hcell_prob]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (2 * Fintype.card {π : Fin 2 ↪ Fin n // π 0 < π 1} : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) (card_pair_embed_lt n)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at this
      simpa using this
    have hcard : (Fintype.card {π : Fin 2 ↪ Fin n // π 0 < π 1} : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
    rw [hcard]; ring
  have hξ_low : (lam0 ^ 2 / 16) * Real.exp (-4 * lam0) * v_δ ≤ P[geomCellInd hd r n Q δ] := by
    rw [hξ_eq]
    have hn1 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    have hnn1 : (n : ℝ) ^ 2 / 4 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by nlinarith
    have hinv_low : lam0 / (2 * (n : ℝ)) ≤ (2 ^ r : ℝ)⁻¹ := by
      have := inv_anti₀ (by positivity : (0 : ℝ) < (2 ^ r : ℝ)) h2r_upp
      rwa [inv_div] at this
    have hinv_sq : (lam0 / (2 * (n : ℝ))) ^ 2 ≤ (2 ^ r : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv_low 2
    have hexp_pow : Real.exp (-4 * lam0) ≤ (1 - (2 ^ r : ℝ)⁻¹) ^ (n - 2) := by
      have h1 : (Real.exp (-2 * (2 ^ r : ℝ)⁻¹)) ^ (n - 2) ≤ (1 - (2 ^ r : ℝ)⁻¹) ^ (n - 2) :=
        pow_le_pow_left₀ (Real.exp_pos _).le
          (exp_neg_two_mul_le_one_sub (by positivity) h2r_inv_half) (n - 2)
      rw [← Real.exp_nat_mul] at h1
      have hle_exp : ((n - 2 : ℕ) : ℝ) * (2 ^ r : ℝ)⁻¹ ≤ 2 * lam0 := by
        have hsub : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
        have h2r_inv_upp : (2 ^ r : ℝ)⁻¹ ≤ (2 * lam0) / (n : ℝ) := by
          have := inv_anti₀ (by positivity : (0 : ℝ) < (n : ℝ) / (2 * lam0)) h2r_low
          rwa [inv_div] at this
        calc ((n - 2 : ℕ) : ℝ) * (2 ^ r : ℝ)⁻¹ ≤ (n : ℝ) * ((2 * lam0) / (n : ℝ)) := by gcongr
          _ = 2 * lam0 := mul_div_cancel₀ _ hn_pos.ne'
      exact (Real.exp_le_exp.mpr (by linarith)).trans h1
    have hpow_nn : 0 ≤ (1 - (2 ^ r : ℝ)⁻¹) ^ (n - 2) := pow_nonneg (by linarith) _
    have hnn1_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      nlinarith
    have hmul_nn : 0 ≤ (2 ^ r : ℝ)⁻¹ ^ 2 * v_δ := by positivity
    calc (lam0 ^ 2 / 16) * Real.exp (-4 * lam0) * v_δ
        = ((n : ℝ) ^ 2 / 4 * ((lam0 / (2 * (n : ℝ))) ^ 2 * v_δ)) *
            Real.exp (-4 * lam0) := by field_simp [hn_pos.ne']; norm_num
      _ ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ)) *
            (1 - (2 ^ r : ℝ)⁻¹) ^ (n - 2) := by
          refine mul_le_mul (mul_le_mul hnn1 (mul_le_mul_of_nonneg_right hinv_sq hv_δ_pos.le)
            (by positivity) hnn1_nn) hexp_pow (Real.exp_pos _).le
            (mul_nonneg hnn1_nn hmul_nn)
      _ = ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) *
            (1 - (2 ^ r : ℝ)⁻¹) ^ (n - 2) := by ring
  have hξ_upp : P[geomCellInd hd r n Q δ] ≤ (n : ℝ) ^ 2 / 2 * (2 ^ r : ℝ)⁻¹ ^ 2 * v_δ := by
    rw [hξ_eq]
    have hpow1 : (1 - (2 ^ r : ℝ)⁻¹) ^ (n - 2) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith [show (0 : ℝ) ≤ (2 ^ r : ℝ)⁻¹ by positivity])
    have hn1 : (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
    have hnn_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      nlinarith
    calc ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) *
          (1 - (2 ^ r : ℝ)⁻¹) ^ (n - 2)
        ≤ ((n : ℝ) ^ 2 / 2) * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn1 (by positivity)) hpow1
            (pow_nonneg (by linarith) _) (by positivity)
      _ = (n : ℝ) ^ 2 / 2 * (2 ^ r : ℝ)⁻¹ ^ 2 * v_δ := by ring
  exact ⟨hξ_eq, hξ_low, hξ_upp⟩

private lemma directPair_geom_xi_cross {d : ℕ} (hd : 0 < d) (r n : ℕ) (hn1 : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4) {Q₁ Q₂ : CellIndex d r} (hne : Q₁ ≠ Q₂) :
    let P := designPiMeasure (pUnif d) n
    let v_δ := 2 * (1 / 16 : ℝ) ^ d * δ ^ d
    P[fun X => geomCellInd hd r n Q₁ δ X * geomCellInd hd r n Q₂ δ X] ≤
      ((n : ℝ) ^ 2 / 2) ^ 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2 := by
  classical
  intro P v_δ
  let μ₀ := designMeasure (pUnif d)
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_designUnif d
  have : IsProbabilityMeasure P := by dsimp [P]; rw [designPiMeasure_def]; infer_instance
  have hprod_ind : (fun X => geomCellInd hd r n Q₁ δ X * geomCellInd hd r n Q₂ δ X) =
      (geomCellSet hd r n Q₁ δ ∩ geomCellSet hd r n Q₂ δ).indicator 1 := by
    ext X
    by_cases h1 : X ∈ geomCellSet hd r n Q₁ δ <;> by_cases h2 : X ∈ geomCellSet hd r n Q₂ δ <;>
      simp [geomCellInd, h1, h2]
  rw [hprod_ind, integral_indicator_one
    ((measurableSet_geomCellSet hd r n Q₁ δ).inter (measurableSet_geomCellSet hd r n Q₂ δ))]
  let E_ord := {π : Fin 2 ↪ Fin n // π 0 < π 1}
  let D := Finset.univ.filter fun p : E_ord × E_ord =>
    Disjoint (Set.range p.1.1) (Set.range p.2.1)
  let B₄ (p : E_ord × E_ord) : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {X | X (p.1.1 0) ∈ cellSet hd r Q₁ ∧ X (p.1.1 1) ∈ cellSet hd r Q₁ ∧
      (normCoord Q₁ (X (p.1.1 0)), normCoord Q₁ (X (p.1.1 1))) ∈ geomVδ hd δ ∧
      X (p.2.1 0) ∈ cellSet hd r Q₂ ∧ X (p.2.1 1) ∈ cellSet hd r Q₂ ∧
      (normCoord Q₂ (X (p.2.1 0)), normCoord Q₂ (X (p.2.1 1))) ∈ geomVδ hd δ}
  have hsub : geomCellSet hd r n Q₁ δ ∩ geomCellSet hd r n Q₂ δ ⊆ ⋃ p ∈ D, B₄ p := by
    intro X ⟨hX1, hX2⟩
    rw [geomCellSet, Set.mem_iUnion] at hX1 hX2
    obtain ⟨π₁, h₁⟩ := hX1
    obtain ⟨π₂, h₂⟩ := hX2
    have hdisj_rng : Disjoint (Set.range π₁.1) (Set.range π₂.1) := by
      rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have hin1 : X (π₁.1 a) ∈ cellSet hd r Q₁ := by fin_cases a <;> [exact h₁.1; exact h₁.2.1]
      have hin2 : X (π₂.1 b) ∈ cellSet hd r Q₂ := by fin_cases b <;> [exact h₂.1; exact h₂.2.1]
      rw [← hb] at hin1
      exact Set.disjoint_left.mp (pairwise_disjoint_cellSet hd r (Set.mem_univ Q₁)
        (Set.mem_univ Q₂) hne) hin1 hin2
    exact Set.mem_iUnion₂.mpr ⟨(π₁, π₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj_rng⟩,
      ⟨h₁.1, h₁.2.1, h₁.2.2.1, h₂.1, h₂.2.1, h₂.2.2.1⟩⟩
  have hB_prob : ∀ p ∈ D, P.real (B₄ p) = ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2 := fun p hp => by
    have hdisj_rng := (Finset.mem_filter.mp hp).2
    let S₁ := (cellSet hd r Q₁ ×ˢ cellSet hd r Q₁) ∩
      (Prod.map (normCoord Q₁) (normCoord Q₁) ⁻¹' geomVδ hd δ)
    let S₂ := (cellSet hd r Q₂ ×ˢ cellSet hd r Q₂) ∩
      (Prod.map (normCoord Q₂) (normCoord Q₂) ⁻¹' geomVδ hd δ)
    have hS₁ : MeasurableSet S₁ :=
      ((measurableSet_cellSet hd r Q₁).prod (measurableSet_cellSet hd r Q₁)).inter
        ((measurableSet_geomVδ hd δ).preimage
          ((measurable_normCoord Q₁).prodMap (measurable_normCoord Q₁)))
    have hS₂ : MeasurableSet S₂ :=
      ((measurableSet_cellSet hd r Q₂).prod (measurableSet_cellSet hd r Q₂)).inter
        ((measurableSet_geomVδ hd δ).preimage
          ((measurable_normCoord Q₂).prodMap (measurable_normCoord Q₂)))
    let F₁ : (Fin n → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun X => (X (p.1.1 0), X (p.1.1 1))
    let F₂ : (Fin n → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun X => (X (p.2.1 0), X (p.2.1 1))
    have hF₁ : Measurable F₁ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hF₂ : Measurable F₂ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hind_pi : iIndepFun (fun i (X : Fin n → EuclideanSpace ℝ (Fin d)) => X i) P := by
      dsimp [P]; rw [designPiMeasure_def]; exact iIndepFun_pi fun _ => aemeasurable_id
    have hdisj_fin : Disjoint ({p.1.1 0, p.1.1 1} : Finset (Fin n)) {p.2.1 0, p.2.1 1} := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      have h1 : i ∈ Set.range p.1.1 := by
        rcases Finset.mem_insert.mp hi1 with rfl | h
        · exact ⟨0, rfl⟩
        · rw [Finset.mem_singleton.mp h]; exact ⟨1, rfl⟩
      have h2 : i ∈ Set.range p.2.1 := by
        rcases Finset.mem_insert.mp hi2 with rfl | h
        · exact ⟨0, rfl⟩
        · rw [Finset.mem_singleton.mp h]; exact ⟨1, rfl⟩
      exact Set.disjoint_left.mp hdisj_rng h1 h2
    have hind_B := hind_pi.indepFun_finset _ _ hdisj_fin (fun _ => measurable_pi_apply _)
    let g₁ : (({p.1.1 0, p.1.1 1} : Finset (Fin n)) → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun X => (X ⟨p.1.1 0, by simp⟩, X ⟨p.1.1 1, by simp⟩)
    let g₂ : (({p.2.1 0, p.2.1 1} : Finset (Fin n)) → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
      fun X => (X ⟨p.2.1 0, by simp⟩, X ⟨p.2.1 1, by simp⟩)
    have hg₁ : Measurable g₁ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hg₂ : Measurable g₂ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hind_F : F₁ ⟂ᵢ[P] F₂ := hind_B.comp hg₁ hg₂
    have hB_eq : B₄ p = F₁ ⁻¹' S₁ ∩ F₂ ⁻¹' S₂ := by
      ext X
      simp only [B₄, F₁, F₂, S₁, S₂, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_prod, Prod.map_apply]
      tauto
    have hP_eq : P = Measure.pi (fun _ : Fin n => μ₀) := by dsimp [P]; rw [designPiMeasure_def]
    have hlaw₁ : P.map F₁ = μ₀.prod μ₀ := by
      have h01 : p.1.1 0 ≠ p.1.1 1 := p.1.1.injective.ne (by decide)
      have hind01 := (hind_pi.indepFun h01).map_prod_eq_prod_map_map
        (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable
      rw [hP_eq, (measurePreserving_eval (fun _ : Fin n => μ₀) (p.1.1 0)).map_eq,
        (measurePreserving_eval (fun _ : Fin n => μ₀) (p.1.1 1)).map_eq] at hind01
      dsimp [F₁]; rw [hP_eq]; exact hind01
    have hlaw₂ : P.map F₂ = μ₀.prod μ₀ := by
      have h01 : p.2.1 0 ≠ p.2.1 1 := p.2.1.injective.ne (by decide)
      have hind01 := (hind_pi.indepFun h01).map_prod_eq_prod_map_map
        (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable
      rw [hP_eq, (measurePreserving_eval (fun _ : Fin n => μ₀) (p.2.1 0)).map_eq,
        (measurePreserving_eval (fun _ : Fin n => μ₀) (p.2.1 1)).map_eq] at hind01
      dsimp [F₂]; rw [hP_eq]; exact hind01
    have hS₁_eq : S₁ = {p | p.1 ∈ cellSet hd r Q₁ ∧ p.2 ∈ cellSet hd r Q₁ ∧
        (normCoord Q₁ p.1, normCoord Q₁ p.2) ∈ geomVδ hd δ} := by
      ext ⟨u, v⟩; simp only [S₁, Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage,
        Prod.map_apply, Set.mem_ofPred_eq]; tauto
    have hS₂_eq : S₂ = {p | p.1 ∈ cellSet hd r Q₂ ∧ p.2 ∈ cellSet hd r Q₂ ∧
        (normCoord Q₂ p.1, normCoord Q₂ p.2) ∈ geomVδ hd δ} := by
      ext ⟨u, v⟩; simp only [S₂, Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage,
        Prod.map_apply, Set.mem_ofPred_eq]; tauto
    rw [hB_eq, measureReal_def,
      indepFun_iff_measure_inter_preimage_eq_mul.mp hind_F S₁ S₂ hS₁ hS₂,
      ENNReal.toReal_mul, ← Measure.map_apply hF₁ hS₁, ← Measure.map_apply hF₂ hS₂,
      hlaw₁, hlaw₂, ← measureReal_def, ← measureReal_def, hS₁_eq, hS₂_eq,
      designUnif_geomVδ_pair_prob hd r Q₁ hδ0 hδ14,
      designUnif_geomVδ_pair_prob hd r Q₂ hδ0 hδ14]
    dsimp only [v_δ]; ring
  have hD_card : (D.card : ℝ) ≤ ((n : ℝ) ^ 2 / 2) ^ 2 := by
    have hD_le : D.card ≤ (Fintype.card E_ord) ^ 2 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_prod, sq])
    have hE_le : (Fintype.card E_ord : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have hc : (2 * Fintype.card E_ord : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have := congrArg (Nat.cast (R := ℝ)) (card_pair_embed_lt n)
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn1] at this
        simpa using this
      nlinarith
    exact (Nat.cast_le.mpr hD_le).trans (by
      rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hE_le 2)
  calc P.real (geomCellSet hd r n Q₁ δ ∩ geomCellSet hd r n Q₂ δ)
      ≤ P.real (⋃ p ∈ D, B₄ p) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ p ∈ D, P.real (B₄ p) := measureReal_biUnion_finset_le D B₄
    _ = (D.card : ℝ) * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2 := by
        rw [Finset.sum_congr rfl hB_prob, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n : ℝ) ^ 2 / 2) ^ 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2 := by gcongr

private lemma directPair_geom_L_bounds {d : ℕ} (hd : 0 < d) {lam0 : ℝ} (hlam : 0 < lam0)
    {n : ℕ} (hn4 : 4 ≤ n) (hlam4 : 4 * lam0 ≤ (n : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4) (hμ : 1 ≤ (n : ℝ) * δ ^ d) :
    let r := dyadicScaleExp lam0 n
    let P := designPiMeasure (pUnif d) n
    let c_L := (lam0 / 16) * Real.exp (-4 * lam0) * (1 / 16 : ℝ) ^ d
    let C_L2 := 2 * lam0 * (1 / 16 : ℝ) ^ d + 4 * lam0 ^ 2 * ((1 / 16 : ℝ) ^ d) ^ 2
    let c' := c_L ^ 2 / (4 * C_L2)
    let μ := (n : ℝ) * δ ^ d
    MeasurableSet {X | (c_L / 2) * μ ≤ geomPairsCount hd r n δ X} ∧
      c' ≤ P.real {X | (c_L / 2) * μ ≤ geomPairsCount hd r n δ X} := by
  classical
  intro r P c_L C_L2 c' μ
  have hlam_n : lam0 ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have : IsProbabilityMeasure (designMeasure (pUnif d)) := isProbabilityMeasure_designUnif d
  have : IsProbabilityMeasure P := by dsimp [P]; rw [designPiMeasure_def]; infer_instance
  obtain ⟨hJ_low, _⟩ := cellCount_asymp hlam hlam_n
  have h2r_low : (n : ℝ) / (2 * lam0) ≤ (2 ^ r : ℝ) := by
    simpa [r, cellCount_def] using hJ_low
  let v_δ : ℝ := 2 * (1 / 16 : ℝ) ^ d * δ ^ d
  have hv_δ_pos : 0 < v_δ := by positivity
  let ξ := fun Q => geomCellInd hd r n Q δ
  have hξ_mem : ∀ Q, MemLp (ξ Q) 2 P := fun Q => memLp_geomCellInd hd r n Q δ P
  let L_n := geomPairsCount hd r n δ
  have hL_meas : Measurable L_n :=
    Finset.measurable_sum Finset.univ fun Q _ => measurable_geomCellInd hd r n Q δ
  have hL_mem : MemLp L_n 2 P := memLp_finsetSum Finset.univ fun Q _ => hξ_mem Q
  have hmean := directPair_geom_xi_mean hd hlam hn4 hlam4 hδ0 hδ14
  have hJ_card : ((Finset.univ : Finset (CellIndex d r)).card : ℝ) = (2 ^ r : ℝ) := by
    rw [Finset.card_univ, card_cellIndex hd r]; push_cast; rfl
  have hL_int : P[L_n] = ∑ Q : CellIndex d r, P[ξ Q] :=
    integral_finsetSum Finset.univ fun Q _ => (hξ_mem Q).integrable one_le_two
  have hL_low : c_L * μ ≤ P[L_n] := by
    rw [hL_int]
    calc c_L * μ = ((n : ℝ) / (2 * lam0)) * ((lam0 ^ 2 / 16) * Real.exp (-4 * lam0) * v_δ) := by
          dsimp [c_L, μ, v_δ]; field_simp [hlam.ne']
      _ ≤ (2 ^ r : ℝ) * ((lam0 ^ 2 / 16) * Real.exp (-4 * lam0) * v_δ) := by gcongr
      _ = ∑ _Q : CellIndex d r, (lam0 ^ 2 / 16) * Real.exp (-4 * lam0) * v_δ := by
          rw [Finset.sum_const, nsmul_eq_mul, hJ_card]
      _ ≤ ∑ Q : CellIndex d r, P[ξ Q] := Finset.sum_le_sum fun Q _ => (hmean Q).2.1
  have hL_upp : P[L_n] ≤ 2 * lam0 * (1 / 16 : ℝ) ^ d * μ := by
    rw [hL_int]
    calc ∑ Q : CellIndex d r, P[ξ Q]
        ≤ ∑ _Q : CellIndex d r, (n : ℝ) ^ 2 / 2 * (2 ^ r : ℝ)⁻¹ ^ 2 * v_δ :=
          Finset.sum_le_sum fun Q _ => (hmean Q).2.2
      _ = (n : ℝ) ^ 2 / 2 * (2 ^ r : ℝ)⁻¹ * v_δ := by
          rw [Finset.sum_const, nsmul_eq_mul, hJ_card]
          have h2r_ne : (2 ^ r : ℝ) ≠ 0 := by positivity
          field_simp [h2r_ne]
      _ ≤ (n : ℝ) ^ 2 / 2 * ((2 * lam0) / (n : ℝ)) * v_δ := by
          gcongr
          have := inv_anti₀ (by positivity : (0 : ℝ) < (n : ℝ) / (2 * lam0)) h2r_low
          rwa [inv_div] at this
      _ = 2 * lam0 * (1 / 16 : ℝ) ^ d * μ := by
          dsimp [μ, v_δ]; field_simp [hn_pos.ne']
  have hL2_upp : P[L_n ^ 2] ≤ C_L2 * μ ^ 2 := by
    have hL2_eq : P[L_n ^ 2] =
        ∑ Q₁ : CellIndex d r, ∑ Q₂ : CellIndex d r, P[fun X => ξ Q₁ X * ξ Q₂ X] := by
      have hsum : (fun X => L_n X ^ 2) =
          fun X => ∑ Q₁ : CellIndex d r, ∑ Q₂ : CellIndex d r, ξ Q₁ X * ξ Q₂ X := by
        ext X; dsimp [L_n, geomPairsCount]; rw [sq, Finset.sum_mul_sum]
      change P[fun X => L_n X ^ 2] = _
      have hint_prod : ∀ Q₁ Q₂ : CellIndex d r, Integrable (fun X => ξ Q₁ X * ξ Q₂ X) P :=
        fun Q₁ Q₂ => (hξ_mem Q₁).integrable_mul (hξ_mem Q₂)
      rw [hsum, integral_finsetSum Finset.univ fun Q₁ _ =>
        integrable_finsetSum Finset.univ fun Q₂ _ => hint_prod Q₁ Q₂]
      refine Finset.sum_congr rfl fun Q₁ _ => ?_
      exact integral_finsetSum Finset.univ fun Q₂ _ => hint_prod Q₁ Q₂
    rw [hL2_eq]
    have hsplit : ∑ Q₁ : CellIndex d r, ∑ Q₂ : CellIndex d r, P[fun X => ξ Q₁ X * ξ Q₂ X] ≤
        P[L_n] + ∑ Q₁ : CellIndex d r, ∑ Q₂ : CellIndex d r,
          (if Q₁ = Q₂ then 0 else ((n : ℝ) ^ 2 / 2) ^ 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2) := by
      have h1 : ∀ Q₁ : CellIndex d r, ∑ Q₂ : CellIndex d r, P[fun X => ξ Q₁ X * ξ Q₂ X] ≤
          P[ξ Q₁] + ∑ Q₂ : CellIndex d r,
            (if Q₁ = Q₂ then 0 else ((n : ℝ) ^ 2 / 2) ^ 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2) := by
        intro Q₁
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Q₁),
          ← Finset.add_sum_erase _ (fun Q₂ => if Q₁ = Q₂ then 0 else _) (Finset.mem_univ Q₁)]
        simp only [↓reduceIte, zero_add]
        rw [geomCellInd_mul_self hd r n Q₁ δ]
        change P[ξ Q₁] + _ ≤ P[ξ Q₁] + _
        refine add_le_add le_rfl (Finset.sum_le_sum fun Q₂ hQ₂ => ?_)
        have hne : Q₁ ≠ Q₂ := (Finset.mem_erase.mp hQ₂).1.symm
        simp only [hne, ↓reduceIte]
        exact directPair_geom_xi_cross hd r n (by omega) hδ0 hδ14 hne
      calc ∑ Q₁ : CellIndex d r, ∑ Q₂ : CellIndex d r, P[fun X => ξ Q₁ X * ξ Q₂ X]
          ≤ ∑ Q₁ : CellIndex d r, (P[ξ Q₁] + ∑ Q₂ : CellIndex d r,
              (if Q₁ = Q₂ then 0 else
                ((n : ℝ) ^ 2 / 2) ^ 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2)) :=
            Finset.sum_le_sum fun Q₁ _ => h1 Q₁
        _ = P[L_n] + _ := by rw [Finset.sum_add_distrib, hL_int]
    have hoff_upp : ∑ Q₁ : CellIndex d r, ∑ Q₂ : CellIndex d r,
        (if Q₁ = Q₂ then (0 : ℝ) else ((n : ℝ) ^ 2 / 2) ^ 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2) ≤
        4 * lam0 ^ 2 * ((1 / 16 : ℝ) ^ d) ^ 2 * μ ^ 2 := by
      have hterm : ∑ Q₁ : CellIndex d r, ∑ Q₂ : CellIndex d r,
          (if Q₁ = Q₂ then (0 : ℝ) else ((n : ℝ) ^ 2 / 2) ^ 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2) ≤
          (2 ^ r : ℝ) ^ 2 * (((n : ℝ) ^ 2 / 2) ^ 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2) := by
        calc ∑ Q₁ : CellIndex d r, ∑ Q₂ : CellIndex d r, _
            ≤ ∑ _Q₁ : CellIndex d r, ∑ _Q₂ : CellIndex d r,
                ((n : ℝ) ^ 2 / 2) ^ 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2 :=
              Finset.sum_le_sum fun Q₁ _ => Finset.sum_le_sum fun Q₂ _ => by
                split_ifs
                · positivity
                · exact le_rfl
          _ = (2 ^ r : ℝ) ^ 2 * (((n : ℝ) ^ 2 / 2) ^ 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hcard_r : (Fintype.card (CellIndex d r) : ℝ) = (2 ^ r : ℝ) := by
                rw [card_cellIndex hd r]; push_cast; rfl
              rw [hcard_r]; ring
      have h2r_inv_upp : (2 ^ r : ℝ)⁻¹ ≤ (2 * lam0) / (n : ℝ) := by
        have := inv_anti₀ (by positivity : (0 : ℝ) < (n : ℝ) / (2 * lam0)) h2r_low
        rwa [inv_div] at this
      calc _ ≤ (2 ^ r : ℝ) ^ 2 * (((n : ℝ) ^ 2 / 2) ^ 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * v_δ) ^ 2) := hterm
        _ = (n : ℝ) ^ 4 / 4 * (2 ^ r : ℝ)⁻¹ ^ 2 * v_δ ^ 2 := by
            have h2r_ne : (2 ^ r : ℝ) ≠ 0 := by positivity
            field_simp [h2r_ne]; norm_num
        _ ≤ (n : ℝ) ^ 4 / 4 * ((2 * lam0) / (n : ℝ)) ^ 2 * v_δ ^ 2 := by gcongr
        _ = 4 * lam0 ^ 2 * ((1 / 16 : ℝ) ^ d) ^ 2 * μ ^ 2 := by
            dsimp [μ, v_δ]; field_simp [hn_pos.ne']; norm_num
    have hL_upp_sq : P[L_n] ≤ 2 * lam0 * (1 / 16 : ℝ) ^ d * μ ^ 2 := by
      calc P[L_n] ≤ 2 * lam0 * (1 / 16 : ℝ) ^ d * μ := hL_upp
        _ = (2 * lam0 * (1 / 16 : ℝ) ^ d * μ) * 1 := (mul_one _).symm
        _ ≤ (2 * lam0 * (1 / 16 : ℝ) ^ d * μ) * μ := by gcongr
        _ = 2 * lam0 * (1 / 16 : ℝ) ^ d * μ ^ 2 := by ring
    linarith [show C_L2 * μ ^ 2 = 2 * lam0 * (1 / 16 : ℝ) ^ d * μ ^ 2 +
      4 * lam0 ^ 2 * ((1 / 16 : ℝ) ^ d) ^ 2 * μ ^ 2 by dsimp [C_L2]; ring]
  have hE_L_pos : 0 < P[L_n] := lt_of_lt_of_le (by positivity) hL_low
  have hcant := ProbabilityTheory.cantelli_paley_zygmund_ge hL_mem hE_L_pos
    (θ := (1 / 2 : ℝ)) (by norm_num)
  have hvar_sub : Var[L_n; P] + (1 - 1 / 2 : ℝ) ^ 2 * P[L_n] ^ 2 ≤ C_L2 * μ ^ 2 := by
    have hv_eq : Var[L_n; P] = P[L_n ^ 2] - P[L_n] ^ 2 := variance_eq_sub hL_mem
    linarith [hL2_upp, sq_nonneg P[L_n]]
  have hden_pos : 0 < Var[L_n; P] + (1 - 1 / 2 : ℝ) ^ 2 * P[L_n] ^ 2 := by
    have : 0 < (1 - 1 / 2 : ℝ) ^ 2 * P[L_n] ^ 2 := by positivity
    linarith [variance_nonneg L_n P]
  have hc'_le_cant : c' ≤ (1 - 1 / 2 : ℝ) ^ 2 * P[L_n] ^ 2 /
      (Var[L_n; P] + (1 - 1 / 2 : ℝ) ^ 2 * P[L_n] ^ 2) := by
    have hnum_ge : (1 / 4 : ℝ) * (c_L * μ) ^ 2 ≤ (1 - 1 / 2 : ℝ) ^ 2 * P[L_n] ^ 2 := by
      have : (c_L * μ) ^ 2 ≤ P[L_n] ^ 2 := pow_le_pow_left₀ (by positivity) hL_low 2
      linarith [show (1 - 1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    calc c' = ((1 / 4 : ℝ) * (c_L * μ) ^ 2) / (C_L2 * μ ^ 2) := by
          dsimp [c']; field_simp [show μ ≠ 0 by positivity]
      _ ≤ ((1 - 1 / 2 : ℝ) ^ 2 * P[L_n] ^ 2) /
            (Var[L_n; P] + (1 - 1 / 2 : ℝ) ^ 2 * P[L_n] ^ 2) :=
          div_le_div₀ (by positivity) hnum_ge hden_pos hvar_sub
  let E_low : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {X | (c_L / 2) * μ ≤ L_n X}
  have hE_low_meas : MeasurableSet E_low := measurableSet_le measurable_const hL_meas
  have hE_low_sub : {X | (1 / 2 : ℝ) * P[L_n] ≤ L_n X} ⊆ E_low := fun X hX => by
    change (c_L / 2) * μ ≤ L_n X
    linarith [hL_low, show (1 / 2 : ℝ) * P[L_n] ≤ L_n X from hX]
  exact ⟨hE_low_meas, hc'_le_cant.trans (hcant.trans (measureReal_mono hE_low_sub))⟩

private lemma directPair_geom_M_upper {d : ℕ} (hd : 0 < d) {lam0 : ℝ} (hlam : 0 < lam0)
    {n : ℕ} (hlam_n : lam0 ≤ (n : ℝ)) {δ : ℝ} (hδ0 : 0 < δ)
    {c' C₁ : ℝ} (hc' : 0 < c') (hC₁ : 4 * lam0 * (2 : ℝ) ^ d / c' ≤ C₁) :
    let r := dyadicScaleExp lam0 n
    let P := designPiMeasure (pUnif d) n
    let μ := (n : ℝ) * δ ^ d
    MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) |
        ((directClosePairs hd r X δ).card : ℝ) ≤ C₁ * μ} ∧
      P.real {X : Fin n → EuclideanSpace ℝ (Fin d) |
        ((directClosePairs hd r X δ).card : ℝ) ≤ C₁ * μ}ᶜ ≤ c' / 2 := by
  classical
  intro r P μ
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hlam hlam_n
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) hC₁
  let μ₀ := designMeasure (pUnif d)
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_designUnif d
  have : IsProbabilityMeasure P := by dsimp [P]; rw [designPiMeasure_def]; infer_instance
  obtain ⟨hJ_low, _⟩ := cellCount_asymp hlam hlam_n
  have h2r_low : (n : ℝ) / (2 * lam0) ≤ (2 ^ r : ℝ) := by
    simpa [r, cellCount_def] using hJ_low
  have hJ_card : ((Finset.univ : Finset (CellIndex d r)).card : ℝ) = (2 ^ r : ℝ) := by
    rw [Finset.card_univ, card_cellIndex hd r]; push_cast; rfl
  let pairInd (Q : CellIndex d r) (i j : Fin n) (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
    if i < j ∧ X i ∈ cellSet hd r Q ∧ X j ∈ cellSet hd r Q ∧
        linfNorm (normCoord Q (X i) - normCoord Q (X j)) ≤ δ then 1 else 0
  have hpairInd_meas : ∀ Q i j, Measurable (pairInd Q i j) := fun Q i j => by
    by_cases hij : i < j
    · have heq : pairInd Q i j = fun X =>
          if X i ∈ cellSet hd r Q ∧ X j ∈ cellSet hd r Q ∧
            linfNorm (normCoord Q (X i) - normCoord Q (X j)) ≤ δ then 1 else 0 := by
        ext X; simp [pairInd, hij]
      have hS : MeasurableSet {X : Fin n → EuclideanSpace ℝ (Fin d) |
          X i ∈ cellSet hd r Q ∧ X j ∈ cellSet hd r Q ∧
            linfNorm (normCoord Q (X i) - normCoord Q (X j)) ≤ δ} :=
        ((measurableSet_cellSet hd r Q).preimage (measurable_pi_apply i)).inter
          (((measurableSet_cellSet hd r Q).preimage (measurable_pi_apply j)).inter
            (measurableSet_le ((measurable_linfNorm d).comp
              (((measurable_normCoord Q).comp (measurable_pi_apply i)).sub
                ((measurable_normCoord Q).comp (measurable_pi_apply j)))) measurable_const))
      rw [heq]; exact Measurable.ite hS measurable_const measurable_const
    · have h0 : pairInd Q i j = fun _ => 0 := by ext X; simp [pairInd, hij]
      rw [h0]; exact measurable_const
  have hM_le_sum : ∀ X : Fin n → EuclideanSpace ℝ (Fin d),
      ((directClosePairs hd r X δ).card : ℝ) ≤
        ∑ Q : CellIndex d r, ∑ i : Fin n, ∑ j : Fin n, pairInd Q i j X := fun X => by
    calc ((directClosePairs hd r X δ).card : ℝ)
        = ∑ _e ∈ directClosePairs hd r X δ, (1 : ℝ) := by simp
      _ ≤ ∑ e ∈ directClosePairs hd r X δ, pairInd e.1 e.2.1 e.2.2 X := by
          refine Finset.sum_le_sum fun e he => ?_
          obtain ⟨hi, hj, _, _, _, hclose⟩ := (mem_directClosePairs_iff hd r X δ e).mp he
          have hlt := lt_of_mem_directClosePairs he
          have hci := (mem_cellIndices_iff hd r e.1 X e.2.1).mp hi
          have hcj := (mem_cellIndices_iff hd r e.1 X e.2.2).mp hj
          simp [pairInd, hlt, hci, hcj, hclose]
      _ ≤ ∑ e : CellIndex d r × Fin n × Fin n, pairInd e.1 e.2.1 e.2.2 X :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => by
            dsimp [pairInd]; split_ifs <;> norm_num
      _ = ∑ Q : CellIndex d r, ∑ i : Fin n, ∑ j : Fin n, pairInd Q i j X := by
          simp_rw [Fintype.sum_prod_type]
  have hpair_exp : ∀ Q i j,
      P[pairInd Q i j] ≤ if i < j then (2 ^ r : ℝ)⁻¹ ^ 2 * (2 * δ) ^ d else 0 := by
    intro Q i j
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      let P_δ := (unitCube d ×ˢ unitCube d) ∩
        {uv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | linfNorm (uv.1 - uv.2) ≤ δ}
      have hPδ_meas : MeasurableSet P_δ :=
        ((measurableSet_unitCube d).prod (measurableSet_unitCube d)).inter
          (measurableSet_closePairSet d δ)
      let S_Q := (cellSet hd r Q ×ˢ cellSet hd r Q) ∩
        (Prod.map (normCoord Q) (normCoord Q) ⁻¹' P_δ)
      have hS_meas : MeasurableSet S_Q :=
        ((measurableSet_cellSet hd r Q).prod (measurableSet_cellSet hd r Q)).inter
          (hPδ_meas.preimage ((measurable_normCoord Q).prodMap (measurable_normCoord Q)))
      have hind_eq : pairInd Q i j = ((fun X => (X i, X j)) ⁻¹' S_Q).indicator 1 := by
        ext X
        by_cases hA : X i ∈ cellSet hd r Q ∧ X j ∈ cellSet hd r Q ∧
            linfNorm (normCoord Q (X i) - normCoord Q (X j)) ≤ δ
        · have hB : (X i, X j) ∈ S_Q := ⟨⟨hA.1, hA.2.1⟩,
            ⟨normCoord_mem_unitCube_of_mem_cellSet hA.1,
             normCoord_mem_unitCube_of_mem_cellSet hA.2.1⟩, hA.2.2⟩
          rw [Set.indicator_of_mem (show X ∈ (fun X => (X i, X j)) ⁻¹' S_Q from hB)]
          simp [pairInd, hij, hA]
        · have hB : (X i, X j) ∉ S_Q := fun h => hA ⟨h.1.1, h.1.2, h.2.2⟩
          rw [Set.indicator_of_notMem (show X ∉ (fun X => (X i, X j)) ⁻¹' S_Q from hB)]
          simp [pairInd, hij, hA]
      have hP_eq : P = Measure.pi (fun _ : Fin n => μ₀) := by dsimp [P]; rw [designPiMeasure_def]
      have hind_ij : (fun X : Fin n → EuclideanSpace ℝ (Fin d) => X i) ⟂ᵢ[P] (fun X => X j) := by
        rw [hP_eq]; exact (iIndepFun_pi fun _ => aemeasurable_id).indepFun hij.ne
      have hlaw : P.map (fun X => (X i, X j)) = μ₀.prod μ₀ := by
        have hmp := hind_ij.map_prod_eq_prod_map_map
          (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
        rw [hP_eq, (measurePreserving_eval (fun _ : Fin n => μ₀) i).map_eq,
          (measurePreserving_eval (fun _ : Fin n => μ₀) j).map_eq] at hmp
        rw [hP_eq]; exact hmp
      have hS_eq' : S_Q = {p | p.1 ∈ cellSet hd r Q ∧ p.2 ∈ cellSet hd r Q ∧
          (normCoord Q p.1, normCoord Q p.2) ∈ P_δ} := by
        ext ⟨u, v⟩
        simp only [S_Q, Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage, Prod.map_apply,
          Set.mem_ofPred_eq]
        tauto
      rw [hind_eq, integral_indicator_one (hS_meas.preimage ((measurable_pi_apply i).prodMk
        (measurable_pi_apply j))), measureReal_def,
        ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hS_meas, hlaw,
        hS_eq', designUnif_prod_cellPairSet hd r Q hPδ_meas Set.inter_subset_left]
      have hvol_le : ((2 ^ r : ℝ≥0∞)⁻¹ * (2 ^ r : ℝ≥0∞)⁻¹) * (volume.prod volume) P_δ ≤
          ENNReal.ofReal ((2 ^ r : ℝ)⁻¹ ^ 2 * (2 * δ) ^ d) := by
        calc ((2 ^ r : ℝ≥0∞)⁻¹ * (2 ^ r : ℝ≥0∞)⁻¹) * (volume.prod volume) P_δ
            ≤ ((2 ^ r : ℝ≥0∞)⁻¹ * (2 ^ r : ℝ≥0∞)⁻¹) * ENNReal.ofReal ((2 * δ) ^ d) := by
              gcongr; exact volume_prod_unitCube_closePair_le d hδ0.le
          _ = ENNReal.ofReal ((2 ^ r : ℝ)⁻¹ ^ 2 * (2 * δ) ^ d) := by
              have h2r : (2 ^ r : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 ^ r : ℝ)⁻¹ := by
                rw [ENNReal.ofReal_inv_of_pos (by positivity)]
                congr 1; simp [ENNReal.ofReal_pow]
              rw [h2r, ← ENNReal.ofReal_mul (by positivity), ← sq,
                ← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    · have h0 : pairInd Q i j = fun _ => 0 := by ext X; simp [pairInd, hij]
      simp [h0, hij]
  have hM_meas : Measurable (fun X => ((directClosePairs hd r X δ).card : ℝ)) :=
    measurable_from_top.comp (measurable_directClosePairs_card hd r n δ)
  have hM_int : Integrable (fun X => ((directClosePairs hd r X δ).card : ℝ)) P := by
    refine (integrable_const ((CellIndex d r) |> Fintype.card |> fun k => (k * n * n : ℝ))).mono'
      hM_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hc : (directClosePairs hd r X δ).card ≤ Fintype.card (CellIndex d r × Fin n × Fin n) :=
      Finset.card_le_univ _
    have hcard_prod : (Fintype.card (CellIndex d r × Fin n × Fin n) : ℝ) =
        (Fintype.card (CellIndex d r) : ℝ) * n * n := by
      simp [Fintype.card_prod]; ring
    exact (Nat.cast_le.mpr hc).trans_eq hcard_prod
  have hsum_int : Integrable (fun X =>
      ∑ Q : CellIndex d r, ∑ i : Fin n, ∑ j : Fin n, pairInd Q i j X) P :=
    integrable_finsetSum Finset.univ fun Q _ =>
      integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ =>
          Integrable.of_mem_Icc 0 1 (hpairInd_meas Q i j).aemeasurable
            (Filter.Eventually.of_forall fun X => by dsimp [pairInd]; split_ifs <;> norm_num)
  have hEM_le : P[fun X => ((directClosePairs hd r X δ).card : ℝ)] ≤ lam0 * (2 : ℝ) ^ d * μ := by
    change ∫ X, ((directClosePairs hd r X δ).card : ℝ) ∂P ≤ lam0 * (2 : ℝ) ^ d * μ
    calc ∫ X, ((directClosePairs hd r X δ).card : ℝ) ∂P
        ≤ ∫ X, (∑ Q : CellIndex d r, ∑ i : Fin n, ∑ j : Fin n, pairInd Q i j X) ∂P :=
          integral_mono hM_int hsum_int hM_le_sum
      _ = ∑ Q : CellIndex d r, ∑ i : Fin n, ∑ j : Fin n, P[pairInd Q i j] := by
          rw [integral_finsetSum Finset.univ fun Q _ =>
            integrable_finsetSum Finset.univ fun i _ =>
              integrable_finsetSum Finset.univ fun j _ =>
                Integrable.of_mem_Icc 0 1 (hpairInd_meas Q i j).aemeasurable
                  (Filter.Eventually.of_forall fun _ => by
                    dsimp [pairInd]; split_ifs <;> norm_num)]
          refine Finset.sum_congr rfl fun Q _ => ?_
          rw [integral_finsetSum Finset.univ fun i _ =>
            integrable_finsetSum Finset.univ fun j _ =>
              Integrable.of_mem_Icc 0 1 (hpairInd_meas Q i j).aemeasurable
                (Filter.Eventually.of_forall fun _ => by dsimp [pairInd]; split_ifs <;> norm_num)]
          refine Finset.sum_congr rfl fun i _ => integral_finsetSum Finset.univ fun j _ =>
            Integrable.of_mem_Icc 0 1 (hpairInd_meas Q i j).aemeasurable
              (Filter.Eventually.of_forall fun _ => by dsimp [pairInd]; split_ifs <;> norm_num)
      _ ≤ ∑ _Q : CellIndex d r, ∑ i : Fin n, ∑ j : Fin n,
            (if i < j then (2 ^ r : ℝ)⁻¹ ^ 2 * (2 * δ) ^ d else 0) :=
          Finset.sum_le_sum fun Q _ => Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hpair_exp Q i j
      _ ≤ (2 ^ r : ℝ) * ((n : ℝ) ^ 2 / 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * (2 * δ) ^ d)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hJ_card]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpair_cnt : ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card : ℝ) ≤
              (n : ℝ) ^ 2 / 2 := by
            have h2c : 2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card ≤
                n * n := by
              let filt := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
              let filt' := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1
              have hdisj_f : Disjoint filt filt' := Finset.disjoint_filter.mpr fun p _ h1 h2 =>
                lt_asymm h1 h2
              have hcard_f : filt'.card = filt.card := Finset.card_bij (fun p _ => (p.2, p.1))
                (fun p hp => by simp only [filt', filt, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hp ⊢; exact hp)
                (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
                (fun p hp => ⟨(p.2, p.1), by simp only [filt, filt', Finset.mem_filter,
                  Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
              have hle_u : (filt ∪ filt').card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
                Finset.card_le_univ _
              rw [Finset.card_union_of_disjoint hdisj_f, hcard_f, Finset.card_univ,
                Fintype.card_prod, Fintype.card_fin, ← two_mul] at hle_u
              exact hle_u
            have h2c_r : 2 * ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card : ℝ) ≤
                (n : ℝ) ^ 2 := by exact_mod_cast (by linarith : _);
            linarith
          calc ∑ i : Fin n, ∑ j : Fin n, (if i < j then (2 ^ r : ℝ)⁻¹ ^ 2 * (2 * δ) ^ d else 0)
              = ∑ p : Fin n × Fin n,
                  (if p.1 < p.2 then (2 ^ r : ℝ)⁻¹ ^ 2 * (2 * δ) ^ d else 0) :=
                (Fintype.sum_prod_type fun p : Fin n × Fin n =>
                  if p.1 < p.2 then (2 ^ r : ℝ)⁻¹ ^ 2 * (2 * δ) ^ d else 0).symm
            _ = ((Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card : ℝ) *
                  ((2 ^ r : ℝ)⁻¹ ^ 2 * (2 * δ) ^ d) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) ^ 2 / 2 * ((2 ^ r : ℝ)⁻¹ ^ 2 * (2 * δ) ^ d) := by gcongr
      _ = ((n : ℝ) / (2 * (2 ^ r : ℝ))) * (2 : ℝ) ^ d * μ := by
          have h2r_ne : (2 ^ r : ℝ) ≠ 0 := by positivity
          dsimp [μ]; rw [mul_pow]; field_simp [h2r_ne]
      _ ≤ lam0 * (2 : ℝ) ^ d * μ := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          linarith [show (n : ℝ) ≤ (2 * lam0) * (2 ^ r : ℝ) by
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * lam0)).mp h2r_low; linarith]
  let E_hi : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {X | ((directClosePairs hd r X δ).card : ℝ) ≤ C₁ * μ}
  have hE_hi_meas : MeasurableSet E_hi := measurableSet_le hM_meas measurable_const
  refine ⟨hE_hi_meas, ?_⟩
  have hsub : E_hiᶜ ⊆ {X | C₁ * μ ≤ ((directClosePairs hd r X δ).card : ℝ)} := fun X hX => by
    change ¬ ((directClosePairs hd r X δ).card : ℝ) ≤ C₁ * μ at hX
    exact (not_le.mp hX).le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _) hM_int (C₁ * μ)
  have hmarkov' : (C₁ * μ) * P.real {X | C₁ * μ ≤ ((directClosePairs hd r X δ).card : ℝ)} ≤
      P[fun X => ((directClosePairs hd r X δ).card : ℝ)] := by
    simpa only [Measure.real, smul_eq_mul] using hmarkov
  have hle : P.real {X | C₁ * μ ≤ ((directClosePairs hd r X δ).card : ℝ)} ≤
      (lam0 * (2 : ℝ) ^ d * μ) / (C₁ * μ) :=
    (le_div_iff₀' (by positivity : 0 < C₁ * μ)).mpr (hmarkov'.trans hEM_le)
  have hdiv_le : (lam0 * (2 : ℝ) ^ d * μ) / (C₁ * μ) ≤ c' / 2 := by
    rw [mul_div_mul_right _ _ (by positivity : μ ≠ 0), div_le_iff₀ hC₁_pos]
    have hmul := mul_le_mul_of_nonneg_right hC₁ hc'.le
    rw [div_mul_cancel₀ _ hc'.ne'] at hmul
    nlinarith
  exact (measureReal_mono hsub).trans (hle.trans hdiv_le)

/-- Fixed-sample geometric count and directional spread lemma (`lem:direct-pair-geometry`,
`m.tex:2596--2677`): under the uniform design `p ≡ 1`, whenever `0 < δ ≤ δ₀` and `1 ≤ n δ^d`,
there is a design event `E` of probability at least `c₂ > 0` on which `c₁ μ ≤ M_n(δ) ≤ C₁ μ`
and `M_n(δ)⁻¹ ∑_{(i,j) ∈ 𝒜_n(δ)} (X_{i,0} - X_{j,0})² ≥ c₁ H_n² δ²`. -/
theorem directPair_geometry {d : ℕ} (hd : 0 < d) {lam0 : ℝ} (hlam : 0 < lam0) :
    ∃ c₁ > 0, ∃ C₁ > c₁, ∃ c₂ > 0, ∃ δ₀ > 0,
      ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ δ₀ → 1 ≤ (n : ℝ) * δ ^ d →
        ∃ E : Set (Fin n → EuclideanSpace ℝ (Fin d)),
          MeasurableSet E ∧ c₂ ≤ (designPiMeasure (pUnif d) n).real E ∧
          ∀ X ∈ E,
            let r := dyadicScaleExp lam0 n
            let A := directClosePairs hd r X δ
            let H := cellScale d lam0 n
            c₁ * ((n : ℝ) * δ ^ d) ≤ (A.card : ℝ) ∧
            (A.card : ℝ) ≤ C₁ * ((n : ℝ) * δ ^ d) ∧
            c₁ * H ^ 2 * δ ^ 2 ≤
              (A.card : ℝ)⁻¹ * ∑ e ∈ A, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2 := by
  classical
  let N_min : ℕ := max 4 (Nat.ceil (4 * lam0) + 1)
  have hN_min_pos : 0 < N_min := by omega
  let δ₀ : ℝ := min (1 / 4) ((N_min : ℝ)⁻¹)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (inv_pos.mpr (Nat.cast_pos.mpr hN_min_pos))
  let c_L : ℝ := (lam0 / 16) * Real.exp (-4 * lam0) * (1 / 16 : ℝ) ^ d
  have hc_L_pos : 0 < c_L := by positivity
  let C_L2 : ℝ := 2 * lam0 * (1 / 16 : ℝ) ^ d + 4 * lam0 ^ 2 * ((1 / 16 : ℝ) ^ d) ^ 2
  have hCL2_pos : 0 < C_L2 := by positivity
  let c' : ℝ := c_L ^ 2 / (4 * C_L2)
  have hc'_pos : 0 < c' := by positivity
  let C₁ : ℝ := max (4 * lam0 * (2 : ℝ) ^ d / c') (c_L / 2 + 1)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let c₁ : ℝ := min (c_L / 2) (c_L / (32 * C₁))
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_lt : c₁ < C₁ := lt_of_le_of_lt (min_le_left _ _) (by
    linarith [le_max_right (4 * lam0 * (2 : ℝ) ^ d / c') (c_L / 2 + 1)])
  refine ⟨c₁, hc₁_pos, C₁, hc₁_lt, c' / 2, by positivity, δ₀, hδ₀_pos,
    fun n δ hδ0 hδ_le hμ => ?_⟩
  have hδ14 : δ ≤ 1 / 4 := hδ_le.trans (min_le_left _ _)
  have hδN : δ ≤ (N_min : ℝ)⁻¹ := hδ_le.trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := hδ14.trans (by norm_num)
  have hδpow_le : δ ^ d ≤ δ :=
    (pow_le_pow_of_le_one hδ0.le hδ1 (Nat.succ_le_of_lt hd)).trans_eq (pow_one δ)
  have hn_ge_Nmin : (N_min : ℝ) ≤ (n : ℝ) := by
    have h1 : 1 ≤ (n : ℝ) * (N_min : ℝ)⁻¹ := hμ.trans
      (mul_le_mul_of_nonneg_left (hδpow_le.trans hδN) (Nat.cast_nonneg n))
    rwa [← div_eq_mul_inv, one_le_div (Nat.cast_pos.mpr hN_min_pos)] at h1
  have hn_ge_4 : 4 ≤ n := le_trans (le_max_left _ _) (by exact_mod_cast hn_ge_Nmin)
  have hlam4_n : 4 * lam0 ≤ (n : ℝ) := by
    have hceil : 4 * lam0 ≤ (Nat.ceil (4 * lam0) : ℝ) := Nat.le_ceil (4 * lam0)
    have hN_ceil : (Nat.ceil (4 * lam0) : ℝ) ≤ (N_min : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 4 (Nat.ceil (4 * lam0) + 1))
    linarith
  have hlam_n : lam0 ≤ (n : ℝ) := by linarith
  let r := dyadicScaleExp lam0 n
  let P := designPiMeasure (pUnif d) n
  let μ : ℝ := (n : ℝ) * δ ^ d
  let L_n := geomPairsCount hd r n δ
  let E_low := {X | (c_L / 2) * μ ≤ L_n X}
  let E_hi : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {X | ((directClosePairs hd r X δ).card : ℝ) ≤ C₁ * μ}
  obtain ⟨hE_low_meas, hP_low⟩ := directPair_geom_L_bounds hd hlam hn_ge_4 hlam4_n hδ0 hδ14 hμ
  obtain ⟨hE_hi_meas, hP_hi_compl⟩ :=
    directPair_geom_M_upper hd hlam hlam_n hδ0 hc'_pos (le_max_left _ _)
  have : IsProbabilityMeasure (designMeasure (pUnif d)) := isProbabilityMeasure_designUnif d
  have : IsProbabilityMeasure P := by dsimp [P]; rw [designPiMeasure_def]; infer_instance
  refine ⟨E_low ∩ E_hi, hE_low_meas.inter hE_hi_meas, ?_, fun X ⟨hX_lo, hX_hi⟩ => ?_⟩
  · have hdisj : Disjoint (E_low ∩ E_hi) (E_low \ E_hi) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hcompl_eq : P.real E_low = P.real (E_low ∩ E_hi) + P.real (E_low \ E_hi) := by
      rw [← measureReal_union hdisj (hE_low_meas.diff hE_hi_meas)
        (measure_ne_top P _) (measure_ne_top P _), Set.inter_union_sdiff]
    have hdiff_le : P.real (E_low \ E_hi) ≤ P.real E_hiᶜ :=
      measureReal_mono (fun _ h => h.2) (measure_ne_top P _)
    linarith
  · change (c_L / 2) * μ ≤ L_n X at hX_lo
    change ((directClosePairs hd r X δ).card : ℝ) ≤ C₁ * μ at hX_hi
    let Q_good := Finset.univ.filter fun Q : CellIndex d r => X ∈ geomCellSet hd r n Q δ
    have hL_card_eq : L_n X = (Q_good.card : ℝ) := by
      simp [L_n, geomPairsCount, geomCellInd, Set.indicator_apply, Finset.sum_boole, Q_good]
    have hQ_inj : ∀ Q ∈ Q_good, ∃ p : Fin n × Fin n,
        (Q, p.1, p.2) ∈ directClosePairs hd r X δ ∧
        (1 / 16 : ℝ) * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / d)) ^ 2 * δ ^ 2 ≤
          (X p.1 ⟨0, hd⟩ - X p.2 ⟨0, hd⟩) ^ 2 := fun Q hQ => by
      obtain ⟨i, j, hij⟩ :=
        mem_geomCellSet_implies_directClosePairs hd r n Q hδ0 hδ14 (Finset.mem_filter.mp hQ).2
      exact ⟨(i, j), hij⟩
    let fQ : CellIndex d r → CellIndex d r × Fin n × Fin n := fun Q =>
      if hQ : Q ∈ Q_good then
        (Q, (Classical.choose (hQ_inj Q hQ)).1, (Classical.choose (hQ_inj Q hQ)).2)
      else (Q, ⟨0, by omega⟩, ⟨0, by omega⟩)
    have hfQ_mem : ∀ Q ∈ Q_good, fQ Q ∈ directClosePairs hd r X δ := fun Q hQ => by
      simp only [fQ, hQ, ↓reduceDIte]; exact (Classical.choose_spec (hQ_inj Q hQ)).1
    have hfQ_inj : Set.InjOn fQ Q_good := fun Q₁ hQ₁ Q₂ hQ₂ heq => by
      have h1 : (fQ Q₁).1 = Q₁ := by dsimp [fQ]; split_ifs <;> rfl
      have h2 : (fQ Q₂).1 = Q₂ := by dsimp [fQ]; split_ifs <;> rfl
      rw [← h1, ← h2, heq]
    have hL_le_M : L_n X ≤ (directClosePairs hd r X δ).card := by
      rw [hL_card_eq]
      exact_mod_cast Finset.card_le_card_of_injOn fQ hfQ_mem hfQ_inj
    have hM_ge_cL : (c_L / 2) * μ ≤ (directClosePairs hd r X δ).card := hX_lo.trans hL_le_M
    have hc1_le_M : c₁ * μ ≤ (directClosePairs hd r X δ).card :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hM_ge_cL
    have hsum_dir : (Q_good.card : ℝ) *
        ((1 / 16 : ℝ) * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / d)) ^ 2 * δ ^ 2) ≤
        ∑ e ∈ directClosePairs hd r X δ, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2 := by
      have h1 : (Q_good.card : ℝ) *
          ((1 / 16 : ℝ) * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / d)) ^ 2 * δ ^ 2) ≤
          ∑ Q ∈ Q_good, (X (fQ Q).2.1 ⟨0, hd⟩ - X (fQ Q).2.2 ⟨0, hd⟩) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun Q hQ => ?_
        simp only [fQ, hQ, ↓reduceDIte]
        exact (Classical.choose_spec (hQ_inj Q hQ)).2
      have h2 : ∑ Q ∈ Q_good, (X (fQ Q).2.1 ⟨0, hd⟩ - X (fQ Q).2.2 ⟨0, hd⟩) ^ 2 =
          ∑ e ∈ Q_good.image fQ, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2 :=
        (Finset.sum_image (f := fun e : CellIndex d r × Fin n × Fin n =>
          (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2)
          fun Q₁ h₁ Q₂ h₂ heq => hfQ_inj h₁ h₂ heq).symm
      have h3 : ∑ e ∈ Q_good.image fQ, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2 ≤
          ∑ e ∈ directClosePairs hd r X δ, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hfQ_mem)
          fun _ _ _ => sq_nonneg _
      exact h1.trans (h2.trans_le h3)
    refine ⟨hc1_le_M, hX_hi, ?_⟩
    have hM_pos : (0 : ℝ) < (directClosePairs hd r X δ).card :=
      lt_of_lt_of_le (by positivity) hc1_le_M
    rw [cellScale_eq_two_pow d lam0 n]
    calc c₁ * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / d)) ^ 2 * δ ^ 2
        ≤ (c_L / (32 * C₁)) * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / d)) ^ 2 * δ ^ 2 := by
          gcongr; exact min_le_right _ _
      _ = (C₁ * μ)⁻¹ * (((c_L / 2) * μ) *
            ((1 / 16 : ℝ) * ((2 ^ r : ℝ) ^ (-(1 : ℝ) / d)) ^ 2 * δ ^ 2)) := by
          field_simp [hC₁_pos.ne', show μ ≠ 0 by positivity]; norm_num
      _ ≤ ((directClosePairs hd r X δ).card : ℝ)⁻¹ *
            ∑ e ∈ directClosePairs hd r X δ, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2 := by
          refine mul_le_mul (inv_anti₀ hM_pos hX_hi) ?_ (by positivity) (by positivity)
          exact (mul_le_mul_of_nonneg_right (hL_card_eq ▸ hX_lo) (by positivity)).trans hsum_dir

end Papers.arxiv_2609_08783
