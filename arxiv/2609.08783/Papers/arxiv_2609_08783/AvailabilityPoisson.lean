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
public import Papers.arxiv_2609_08783.DyadicPartition
public import Papers.arxiv_2609_08783.ModelAndDesign
public import Papers.arxiv_2609_08783.PolySpace
public import Papers.arxiv_2609_08783.TiltedDePoissonization
public import Papers.arxiv_2609_08783.WitnessScreen
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Exponential Availability of Certified Witness Cells via Tilted De-Poissonization

Formalizes `lem:pe-availability` (`eq:pe-availability`, `m.tex:684--693, 1190--1346`) from
Dobriban, Mukherjee, Robins, and Wang (`arXiv:2609.08783v1`): partitioning the close-pair box `B₀`
into disjoint normalized subboxes of side `h / 2` yields a cellwise Poisson certificate event whose
probability is bounded below by `c_cert h^d` uniformly over `θ ∈ Θ(β_b, β_g, d)`, and applying
`designPiMeasure_cellSet_tilted_depoissonization` yields the exponential availability tail bound
`P(|𝒞_n(t_n)| < c₀ n t_n^d) ≤ C exp(-c₁ n t_n^d)`.

## Main declarations

* `Papers.«arxiv-2609.08783».fixed_sample_availability_poisson`: finite-sample exponential
  availability bound for `goodWitnessCells` (`m.tex:1223--1345`).
* `Papers.«arxiv-2609.08783».availability_poisson_of_pos`,
  `Papers.«arxiv-2609.08783».availability_poisson`: asymptotic exponential availability bound
  (`lem:pe-availability`, `eq:pe-availability`).

## Source correspondence

* `m.tex`, Section 3.3 (`lem:pe-availability`, `eq:pe-availability`, lines 684--693).
* `m.tex`, Appendix A.2
  (`eq:poisson-cell-intensity-bounds-new`--`eq:joint-poisson-certificate-tail-new`,
  lines 1223--1346).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_08783

/-! ### 1. Disjoint subbox grid inside `certBox0` and normalized cell preimages -/

private noncomputable def certGridCount {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (h : ℝ) : ℕ :=
  ⌊4 * certRadius hd ψ / h⌋₊

private lemma certGridCount_bounds {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {h : ℝ} (hh_pos : 0 < h)
    (hh_le : h ≤ certRadius hd ψ) :
    1 ≤ certGridCount hd ψ h ∧
      2 * certRadius hd ψ / h ≤ (certGridCount hd ψ h : ℝ) ∧
      (certGridCount hd ψ h : ℝ) ≤ 4 * certRadius hd ψ / h := by
  have h4 : 4 ≤ 4 * certRadius hd ψ / h := (le_div_iff₀ hh_pos).mpr (by linarith)
  have hlt : 4 * certRadius hd ψ / h - 1 < (certGridCount hd ψ h : ℝ) :=
    Nat.sub_one_lt_floor _
  have hle : (certGridCount hd ψ h : ℝ) ≤ 4 * certRadius hd ψ / h :=
    Nat.floor_le (by positivity)
  have h1 : 1 ≤ certGridCount hd ψ h :=
    Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ 4 * certRadius hd ψ / h))
  have h2 : 2 * certRadius hd ψ / h ≤ 4 * certRadius hd ψ / h - 1 := by
    have h1_le : 1 ≤ certRadius hd ψ / h := (one_le_div hh_pos).mpr hh_le
    have hmul : 2 * (certRadius hd ψ / h) ≤ 4 * (certRadius hd ψ / h) - 1 := by linarith
    simpa [mul_div_assoc] using hmul
  exact ⟨h1, h2.trans hlt.le, hle⟩

private noncomputable def certSubBox {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (h : ℝ)
    (α : Fin d → Fin (certGridCount hd ψ h)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ j : Fin d,
    certCenter0 hd ψ j - certRadius hd ψ + (α j : ℝ) * (h / 2) ≤ u j ∧
      u j < certCenter0 hd ψ j - certRadius hd ψ + ((α j : ℝ) + 1) * (h / 2)}

private lemma certSubBox_subset_certBox0 {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {h : ℝ} (hh_pos : 0 < h)
    (hh_le : h ≤ certRadius hd ψ) (α : Fin d → Fin (certGridCount hd ψ h)) :
    certSubBox hd ψ h α ⊆ certBox0 hd ψ := by
  intro u hu
  rw [certBox0_def, mem_closedLinfBox_iff, linfNorm_le_iff (certRadius_pos hd ψ).le]
  intro j
  have huj := hu j
  have hle_grid : (α j : ℝ) + 1 ≤ (certGridCount hd ψ h : ℝ) := by
    exact_mod_cast (α j).isLt
  have hupp_mul : ((α j : ℝ) + 1) * (h / 2) ≤ 2 * certRadius hd ψ := by
    have hle4 := hle_grid.trans (certGridCount_bounds hd ψ hh_pos hh_le).2.2
    calc
      ((α j : ℝ) + 1) * (h / 2) ≤ (4 * certRadius hd ψ / h) * (h / 2) :=
        mul_le_mul_of_nonneg_right hle4 (by positivity)
      _ = 2 * certRadius hd ψ := by field_simp [hh_pos.ne']; ring
  have hα_nn : 0 ≤ (α j : ℝ) * (h / 2) := by positivity
  rw [PiLp.sub_apply, abs_sub_le_iff]
  constructor <;> linarith [huj.1, huj.2, hupp_mul, hα_nn]

private lemma pairwise_disjoint_certSubBox {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {h : ℝ} (hh_pos : 0 < h) :
    Pairwise (Function.onFun Disjoint (certSubBox hd ψ h)) := by
  intro α β hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro u huα huβ
  have hex : ∃ j : Fin d, (α j : ℕ) ≠ (β j : ℕ) := by
    by_contra hall
    push Not at hall
    apply hne
    ext j
    exact hall j
  rcases hex with ⟨j, hne_j⟩
  have hαj := huα j
  have hβj := huβ j
  rcases lt_or_gt_of_ne hne_j with hlt | hlt
  · have hcast : (α j : ℝ) + 1 ≤ (β j : ℝ) := by exact_mod_cast hlt
    have hmul : ((α j : ℝ) + 1) * (h / 2) ≤ (β j : ℝ) * (h / 2) :=
      mul_le_mul_of_nonneg_right hcast (by positivity)
    linarith [hαj.2, hβj.1, hmul]
  · have hcast : (β j : ℝ) + 1 ≤ (α j : ℝ) := by exact_mod_cast hlt
    have hmul : ((β j : ℝ) + 1) * (h / 2) ≤ (α j : ℝ) * (h / 2) :=
      mul_le_mul_of_nonneg_right hcast (by positivity)
    linarith [hβj.2, hαj.1, hmul]

private lemma linfNorm_sub_le_of_mem_certSubBox {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {h : ℝ} (hh_pos : 0 < h)
    {α : Fin d → Fin (certGridCount hd ψ h)} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ certSubBox hd ψ h α) (hv : v ∈ certSubBox hd ψ h α) :
    linfNorm (u - v) ≤ h / 2 := by
  rw [linfNorm_le_iff (by positivity)]
  intro j
  have huj := hu j
  have hvj := hv j
  have hmul_eq : ((α j : ℝ) + 1) * (h / 2) - (α j : ℝ) * (h / 2) = h / 2 := by ring
  rw [PiLp.sub_apply, abs_sub_le_iff]
  constructor <;> linarith [huj.1, huj.2, hvj.1, hvj.2, hmul_eq]

private lemma measurableSet_certSubBox {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (h : ℝ)
    (α : Fin d → Fin (certGridCount hd ψ h)) :
    MeasurableSet (certSubBox hd ψ h α) := by
  have heq : certSubBox hd ψ h α =
      ⋂ j : Fin d, (fun u : EuclideanSpace ℝ (Fin d) => u j) ⁻¹'
        Set.Ico (certCenter0 hd ψ j - certRadius hd ψ + (α j : ℝ) * (h / 2))
          (certCenter0 hd ψ j - certRadius hd ψ + ((α j : ℝ) + 1) * (h / 2)) := by
    ext u
    simp [certSubBox, Set.mem_iInter, Set.mem_Ico]
  rw [heq]
  exact MeasurableSet.iInter fun j =>
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) j).measurable

private lemma volume_certSubBox {d ℓ q : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) {h : ℝ} (hh_pos : 0 < h)
    (α : Fin d → Fin (certGridCount hd ψ h)) :
    volume (certSubBox hd ψ h α) = ENNReal.ofReal ((h / 2) ^ d) := by
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hpre : (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.univ.pi (fun j : Fin d =>
        Set.Ico (certCenter0 hd ψ j - certRadius hd ψ + (α j : ℝ) * (h / 2))
          (certCenter0 hd ψ j - certRadius hd ψ + ((α j : ℝ) + 1) * (h / 2))) =
      certSubBox hd ψ h α := by
    ext u
    simp [certSubBox, Set.mem_preimage, Set.mem_pi, Set.mem_Ico]
  rw [← hpre,
    hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
    volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ico,
    show ∀ j : Fin d,
      (certCenter0 hd ψ j - certRadius hd ψ + ((α j : ℝ) + 1) * (h / 2)) -
        (certCenter0 hd ψ j - certRadius hd ψ + (α j : ℝ) * (h / 2)) = h / 2 from
      fun j => by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

private noncomputable def cellPreBox {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    (A : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ cellSet hd r Q | normCoord Q x ∈ A}

private lemma cellPreBox_subset_cellSet {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    cellPreBox hd r Q A ⊆ cellSet hd r Q :=
  fun _ hx => hx.1

private lemma measurableSet_cellPreBox {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    MeasurableSet (cellPreBox hd r Q A) :=
  (measurableSet_cellSet hd r Q).inter (hA.preimage (measurable_normCoord Q))

private lemma disjoint_cellPreBox {d : ℕ} (hd : 0 < d) (r : ℕ) (Q : CellIndex d r)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : Disjoint A B) :
    Disjoint (cellPreBox hd r Q A) (cellPreBox hd r Q B) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  exact Set.disjoint_left.mp hAB hxA.2 hxB.2

/-! ### 2. Cellwise Poisson certificate event and deterministic witness screening -/

private noncomputable def certCellBoxSet {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (j : Fin q) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  cellPreBox hd r Q (certBox hd ψ j)

private noncomputable def certSubCellSet {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ)
    (α : Fin d → Fin (certGridCount hd ψ h)) : Set (EuclideanSpace ℝ (Fin d)) :=
  cellPreBox hd r Q (certSubBox hd ψ h α)

private noncomputable def certRemCellSet {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ)
    (α : Fin d → Fin (certGridCount hd ψ h)) : Set (EuclideanSpace ℝ (Fin d)) :=
  cellSet hd r Q \ ((⋃ j : Fin q, certCellBoxSet hd ψ Q j) ∪ certSubCellSet hd ψ Q h α)

private noncomputable def certCellParts {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ)
    (α : Fin d → Fin (certGridCount hd ψ h)) :
    Option (Option (Fin q)) → Set (EuclideanSpace ℝ (Fin d))
  | some (some j) => certCellBoxSet hd ψ Q j
  | some none => certSubCellSet hd ψ Q h α
  | none => certRemCellSet hd ψ Q h α

private lemma measurableSet_certCellParts {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ)
    (α : Fin d → Fin (certGridCount hd ψ h)) (t : Option (Option (Fin q))) :
    MeasurableSet (certCellParts hd ψ Q h α t) := by
  have hB : ∀ j : Fin q, MeasurableSet (certCellBoxSet hd ψ Q j) := fun j =>
    measurableSet_cellPreBox hd r Q (measurableSet_certBox hd ψ j)
  have hS : MeasurableSet (certSubCellSet hd ψ Q h α) :=
    measurableSet_cellPreBox hd r Q (measurableSet_certSubBox hd ψ h α)
  rcases t with _ | _ | j
  · exact (measurableSet_cellSet hd r Q).diff ((MeasurableSet.iUnion hB).union hS)
  · exact hS
  · exact hB j

private lemma certCellParts_subset_cellSet {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ)
    (α : Fin d → Fin (certGridCount hd ψ h)) (t : Option (Option (Fin q))) :
    certCellParts hd ψ Q h α t ⊆ cellSet hd r Q := by
  rcases t with _ | _ | j
  · exact Set.sdiff_subset
  · exact cellPreBox_subset_cellSet hd r Q _
  · exact cellPreBox_subset_cellSet hd r Q _

private lemma iUnion_certCellParts_eq {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ)
    (α : Fin d → Fin (certGridCount hd ψ h)) :
    (⋃ t : Option (Option (Fin q)), certCellParts hd ψ Q h α t) = cellSet hd r Q := by
  refine Set.Subset.antisymm (Set.iUnion_subset (certCellParts_subset_cellSet hd ψ Q h α)) ?_
  intro x hx
  by_cases hU : x ∈ (⋃ j : Fin q, certCellBoxSet hd ψ Q j) ∪ certSubCellSet hd ψ Q h α
  · rcases hU with hxB | hxS
    · rw [Set.mem_iUnion] at hxB
      rcases hxB with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨some (some j), hj⟩
    · exact Set.mem_iUnion.mpr ⟨some none, hxS⟩
  · exact Set.mem_iUnion.mpr ⟨none, hx, hU⟩

private lemma pairwise_disjoint_certCellParts {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) {h : ℝ}
    (hh_pos : 0 < h) (hh_le : h ≤ certRadius hd ψ)
    (α : Fin d → Fin (certGridCount hd ψ h)) :
    Pairwise (Function.onFun Disjoint (certCellParts hd ψ Q h α)) := by
  intro t₁ t₂ hne
  dsimp only [Function.onFun]
  have hsub0 : certSubBox hd ψ h α ⊆ certBox0 hd ψ :=
    certSubBox_subset_certBox0 hd ψ hh_pos hh_le α
  have hdisj_BS : ∀ j : Fin q,
      Disjoint (certCellBoxSet hd ψ Q j) (certSubCellSet hd ψ Q h α) := fun j =>
    disjoint_cellPreBox hd r Q ((disjoint_certBox0_certBox hd ψ j).symm.mono_right hsub0)
  have hdisj_BB : ∀ j₁ j₂ : Fin q, j₁ ≠ j₂ →
      Disjoint (certCellBoxSet hd ψ Q j₁) (certCellBoxSet hd ψ Q j₂) := fun j₁ j₂ hj =>
    disjoint_cellPreBox hd r Q (pairwise_disjoint_certBox hd ψ (Set.mem_univ j₁)
      (Set.mem_univ j₂) hj)
  have hdisj_BR : ∀ j : Fin q, Disjoint (certCellBoxSet hd ψ Q j) (certRemCellSet hd ψ Q h α) :=
    fun j => Set.disjoint_left.mpr fun x hxB hxR =>
      hxR.2 (Or.inl (Set.mem_iUnion.mpr ⟨j, hxB⟩))
  have hdisj_SR : Disjoint (certSubCellSet hd ψ Q h α) (certRemCellSet hd ψ Q h α) :=
    Set.disjoint_left.mpr fun _ hxS hxR => hxR.2 (Or.inr hxS)
  rcases t₁ with _ | _ | j₁ <;> rcases t₂ with _ | _ | j₂
  · exact absurd rfl hne
  · exact hdisj_SR.symm
  · exact (hdisj_BR j₂).symm
  · exact hdisj_SR
  · exact absurd rfl hne
  · exact (hdisj_BS j₂).symm
  · exact hdisj_BR j₁
  · exact hdisj_BS j₁
  · exact hdisj_BB j₁ j₂ (fun hj => hne (by rw [hj]))

private noncomputable def certPoissonEvent {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ)
    (α : Fin d → Fin (certGridCount hd ψ h)) : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {ξ | (∀ j : Fin q, ξ (certCellBoxSet hd ψ Q j) = 1) ∧
       ξ (certSubCellSet hd ψ Q h α) = 2 ∧
       ξ (certRemCellSet hd ψ Q h α) = 0}

private lemma measurableSet_certPoissonEvent {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ)
    (α : Fin d → Fin (certGridCount hd ψ h)) :
    MeasurableSet (certPoissonEvent hd ψ Q h α) := by
  have heq : certPoissonEvent hd ψ Q h α =
      (⋂ j : Fin q, {ξ : Measure (EuclideanSpace ℝ (Fin d)) | ξ (certCellBoxSet hd ψ Q j) = 1}) ∩
      ({ξ : Measure (EuclideanSpace ℝ (Fin d)) | ξ (certSubCellSet hd ψ Q h α) = 2} ∩
       {ξ : Measure (EuclideanSpace ℝ (Fin d)) | ξ (certRemCellSet hd ψ Q h α) = 0}) := by
    ext ξ
    simp [certPoissonEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact (MeasurableSet.iInter fun j =>
    (Measure.measurable_coe (measurableSet_certCellParts hd ψ Q h α (some (some j))))
      (measurableSet_singleton 1)).inter
    (((Measure.measurable_coe (measurableSet_certCellParts hd ψ Q h α (some none)))
      (measurableSet_singleton 2)).inter
     ((Measure.measurable_coe (measurableSet_certCellParts hd ψ Q h α none))
      (measurableSet_singleton 0)))

private lemma pairwise_disjoint_certPoissonEvent {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) {h : ℝ}
    (hh_pos : 0 < h) (hh_le : h ≤ certRadius hd ψ) :
    Pairwise (Function.onFun Disjoint (certPoissonEvent hd ψ Q h)) := by
  intro α β hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro ξ hα hβ
  have hsub : certSubCellSet hd ψ Q h β ⊆ certRemCellSet hd ψ Q h α := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rintro (hxB | hxS)
    · rw [Set.mem_iUnion] at hxB
      rcases hxB with ⟨j, hj⟩
      exact Set.disjoint_left.mp (disjoint_certBox0_certBox hd ψ j)
        (certSubBox_subset_certBox0 hd ψ hh_pos hh_le β hx.2) hj.2
    · exact Set.disjoint_left.mp (pairwise_disjoint_certSubBox hd ψ hh_pos hne.symm) hx.2 hxS.2
  have hle : ξ (certSubCellSet hd ψ Q h β) ≤ ξ (certRemCellSet hd ψ Q h α) :=
    measure_mono hsub
  rw [hβ.2.1, hα.2.2] at hle
  norm_num at hle

private noncomputable def certPoissonInd {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin d))) : Bool := by
  classical
  exact decide (ξ ∈ ⋃ α : Fin d → Fin (certGridCount hd ψ h), certPoissonEvent hd ψ Q h α)

private lemma certPoissonInd_eq_true_iff {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    certPoissonInd hd ψ Q h ξ = true ↔
      ∃ α : Fin d → Fin (certGridCount hd ψ h), ξ ∈ certPoissonEvent hd ψ Q h α := by
  classical
  simp [certPoissonInd, Set.mem_iUnion]

private lemma measurable_certPoissonInd {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ) :
    Measurable (certPoissonInd hd ψ Q h) := by
  apply measurable_to_countable'
  intro b
  have htrue : MeasurableSet ((certPoissonInd hd ψ Q h) ⁻¹' {true}) := by
    have hpre : (certPoissonInd hd ψ Q h) ⁻¹' {true} =
        ⋃ α : Fin d → Fin (certGridCount hd ψ h), certPoissonEvent hd ψ Q h α := by
      ext ξ
      simp [certPoissonInd_eq_true_iff, Set.mem_iUnion]
    rw [hpre]
    exact MeasurableSet.iUnion fun α => measurableSet_certPoissonEvent hd ψ Q h α
  cases b
  · have hfalse : (certPoissonInd hd ψ Q h) ⁻¹' {false} =
        ((certPoissonInd hd ψ Q h) ⁻¹' {true})ᶜ := by
      ext ξ; simp
    rw [hfalse]
    exact htrue.compl
  · exact htrue

private lemma certPoissonInd_restrict_cellSet {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) (h : ℝ)
    (ξ : Measure (EuclideanSpace ℝ (Fin d))) :
    certPoissonInd hd ψ Q h ξ = certPoissonInd hd ψ Q h (ξ.restrict (cellSet hd r Q)) := by
  have hres : ∀ A : Set (EuclideanSpace ℝ (Fin d)), A ⊆ cellSet hd r Q →
      (ξ.restrict (cellSet hd r Q)) A = ξ A := fun A hA => by
    rw [Measure.restrict_apply' (measurableSet_cellSet hd r Q), Set.inter_eq_left.mpr hA]
  have hev : ∀ α : Fin d → Fin (certGridCount hd ψ h),
      ξ ∈ certPoissonEvent hd ψ Q h α ↔
        ξ.restrict (cellSet hd r Q) ∈ certPoissonEvent hd ψ Q h α := fun α => by
    simp only [certPoissonEvent, Set.mem_ofPred_eq]
    have h1 : ∀ j : Fin q,
        (ξ.restrict (cellSet hd r Q)) (certCellBoxSet hd ψ Q j) =
          ξ (certCellBoxSet hd ψ Q j) := fun j =>
      hres _ (cellPreBox_subset_cellSet hd r Q _)
    have h2 : (ξ.restrict (cellSet hd r Q)) (certSubCellSet hd ψ Q h α) =
        ξ (certSubCellSet hd ψ Q h α) :=
      hres _ (cellPreBox_subset_cellSet hd r Q _)
    have h3 : (ξ.restrict (cellSet hd r Q)) (certRemCellSet hd ψ Q h α) =
        ξ (certRemCellSet hd ψ Q h α) :=
      hres _ Set.sdiff_subset
    simp only [h1, h2, h3]
  apply Bool.eq_iff_iff.mpr
  simp only [certPoissonInd_eq_true_iff]
  exact exists_congr hev

private lemma cellSet_measure_of_mem_certPoissonEvent {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) {h : ℝ}
    (hh_pos : 0 < h) (hh_le : h ≤ certRadius hd ψ)
    {α : Fin d → Fin (certGridCount hd ψ h)}
    {ξ : Measure (EuclideanSpace ℝ (Fin d))} (hξ : ξ ∈ certPoissonEvent hd ψ Q h α) :
    ξ (cellSet hd r Q) = ((q + 2 : ℕ) : ℝ≥0∞) := by
  rw [← iUnion_certCellParts_eq hd ψ Q h α,
    measure_iUnion (pairwise_disjoint_certCellParts hd ψ Q hh_pos hh_le α)
      (measurableSet_certCellParts hd ψ Q h α),
    tsum_fintype]
  have hsum_opt : (∑ t : Option (Option (Fin q)), ξ (certCellParts hd ψ Q h α t)) =
      ξ (certRemCellSet hd ψ Q h α) +
        (ξ (certSubCellSet hd ψ Q h α) + ∑ j : Fin q, ξ (certCellBoxSet hd ψ Q j)) := by
    rw [Fintype.sum_option, Fintype.sum_option]
    rfl
  rw [hsum_opt, hξ.2.2, hξ.2.1]
  have hB : ∑ j : Fin q, ξ (certCellBoxSet hd ψ Q j) = (q : ℝ≥0∞) := by
    calc
      ∑ j : Fin q, ξ (certCellBoxSet hd ψ Q j) = ∑ _j : Fin q, (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun j _ => hξ.1 j
      _ = (q : ℝ≥0∞) := by simp
  rw [hB, zero_add]
  push_cast
  ring

private lemma certPoissonInd_count_ne {d ℓ q r : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) {h : ℝ}
    (hh_pos : 0 < h) (hh_le : h ≤ certRadius hd ψ)
    {ξ : Measure (EuclideanSpace ℝ (Fin d))} (hI : certPoissonInd hd ψ Q h ξ = true) :
    ξ (cellSet hd r Q) ≠ 0 ∧ ξ (cellSet hd r Q) ≠ 1 := by
  obtain ⟨α, hα⟩ := (certPoissonInd_eq_true_iff hd ψ Q h ξ).mp hI
  have hcard := cellSet_measure_of_mem_certPoissonEvent hd ψ Q hh_pos hh_le hα
  rw [hcard]
  exact ⟨by exact_mod_cast (by omega : q + 2 ≠ 0), by exact_mod_cast (by omega : q + 2 ≠ 1)⟩

private lemma sum_dirac_apply_eq_card {X : Type*} [MeasurableSpace X] {n : ℕ}
    (X_samp : Fin n → X) {E : Set X} [DecidablePred fun i => X_samp i ∈ E]
    (hE : MeasurableSet E) :
    (∑ i : Fin n, Measure.dirac (X_samp i)) E =
      ((Finset.univ.filter fun i : Fin n => X_samp i ∈ E).card : ℝ≥0∞) := by
  have hsum : ∀ s : Finset (Fin n),
      (∑ i ∈ s, Measure.dirac (X_samp i)) E = ∑ i ∈ s, Measure.dirac (X_samp i) E := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.dirac_apply' _ hE]
  by_cases hi : X_samp i ∈ E <;> simp [hi]

private lemma certPoissonInd_le_isGoodWitnessCell {d ℓ q r n : ℕ} (hd : 0 < d)
    (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule d ℓ)) (Q : CellIndex d r) {h : ℝ}
    (hh_pos : 0 < h) (hh_le : h ≤ certH0 hd ψ)
    (X : Fin n → EuclideanSpace ℝ (Fin d))
    (hI : certPoissonInd hd ψ Q h (∑ i : Fin n, Measure.dirac (X i)) = true) :
    isGoodWitnessCell hd r ψ Q X (certKappa hd ψ) h certV0 := by
  classical
  have hh_rad : h ≤ certRadius hd ψ := hh_le.trans (certH0_le_certRadius hd ψ)
  obtain ⟨α, hα⟩ := (certPoissonInd_eq_true_iff hd ψ Q h _).mp hI
  have hcell_eq := cellSet_measure_of_mem_certPoissonEvent hd ψ Q hh_pos hh_rad hα
  rw [sum_dirac_apply_eq_card X (measurableSet_cellSet hd r Q)] at hcell_eq
  have hfilt : (Finset.univ.filter fun i : Fin n => X i ∈ cellSet hd r Q) =
      cellIndices hd r Q X := by
    ext i
    simp [mem_cellIndices_iff]
  rw [hfilt] at hcell_eq
  have hocc : cellOccupancy hd r Q X = q + 2 := by
    rw [cellOccupancy_def]
    exact_mod_cast hcell_eq
  have hchoose_B : ∀ j : Fin q,
      ∃ i : Fin n, i ∈ cellIndices hd r Q X ∧ normCoord Q (X i) ∈ certBox hd ψ j := by
    intro j
    have hBj := hα.1 j
    have hBj_meas : MeasurableSet (certCellBoxSet hd ψ Q j) :=
      measurableSet_cellPreBox hd r Q (measurableSet_certBox hd ψ j)
    rw [sum_dirac_apply_eq_card X hBj_meas] at hBj
    have hcard_pos :
        0 < (Finset.univ.filter fun i : Fin n => X i ∈ certCellBoxSet hd ψ Q j).card := by
      have hc1 :
          (Finset.univ.filter fun i : Fin n => X i ∈ certCellBoxSet hd ψ Q j).card = 1 := by
        exact_mod_cast hBj
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
    have hmem := (Finset.mem_filter.mp hi).2
    exact ⟨i, (mem_cellIndices_iff hd r Q X i).mpr hmem.1, hmem.2⟩
  let S : Fin q → Fin (cellOccupancy hd r Q X) := fun j =>
    (cellOrderIso hd r Q X).symm ⟨Classical.choose (hchoose_B j),
      (Classical.choose_spec (hchoose_B j)).1⟩
  have hS : ∀ j : Fin q, cellNormCoords hd r Q X (S j) ∈ certBox hd ψ j := fun j => by
    have heq : (cellOrderIso hd r Q X (S j)).1 = Classical.choose (hchoose_B j) :=
      congrArg Subtype.val ((cellOrderIso hd r Q X).apply_symm_apply _)
    rw [cellNormCoords_apply, heq]
    exact (Classical.choose_spec (hchoose_B j)).2
  have hS0 := hα.2.1
  have hS0_meas : MeasurableSet (certSubCellSet hd ψ Q h α) :=
    measurableSet_cellPreBox hd r Q (measurableSet_certSubBox hd ψ h α)
  rw [sum_dirac_apply_eq_card X hS0_meas] at hS0
  have hcard_two :
      1 < (Finset.univ.filter fun i : Fin n => X i ∈ certSubCellSet hd ψ Q h α).card := by
    have hc2 :
        (Finset.univ.filter fun i : Fin n => X i ∈ certSubCellSet hd ψ Q h α).card = 2 := by
      exact_mod_cast hS0
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard_two
  have ha_mem := (Finset.mem_filter.mp ha).2
  have hb_mem := (Finset.mem_filter.mp hb).2
  let ka : Fin (cellOccupancy hd r Q X) :=
    (cellOrderIso hd r Q X).symm ⟨a, (mem_cellIndices_iff hd r Q X a).mpr ha_mem.1⟩
  let kb : Fin (cellOccupancy hd r Q X) :=
    (cellOrderIso hd r Q X).symm ⟨b, (mem_cellIndices_iff hd r Q X b).mpr hb_mem.1⟩
  have hkab_ne : ka ≠ kb := by
    intro heq
    apply hab
    exact congrArg Subtype.val ((cellOrderIso hd r Q X).symm.injective heq)
  let r₀ : Fin (cellOccupancy hd r Q X) := min ka kb
  let s₀ : Fin (cellOccupancy hd r Q X) := max ka kb
  have hr₀s₀ : r₀ < s₀ := lt_of_le_of_ne min_le_max (by
    rcases lt_or_gt_of_ne hkab_ne with hlt | hlt
    · simp only [r₀, s₀, min_eq_left hlt.le, max_eq_right hlt.le]
      exact hlt.ne
    · simp only [r₀, s₀, min_eq_right hlt.le, max_eq_left hlt.le]
      exact hlt.ne)
  have hnorm_in_sub : ∀ k : Fin (cellOccupancy hd r Q X), k = ka ∨ k = kb →
      cellNormCoords hd r Q X k ∈ certSubBox hd ψ h α := by
    intro k hk
    rcases hk with rfl | rfl
    · have heq : (cellOrderIso hd r Q X ka).1 = a :=
        congrArg Subtype.val ((cellOrderIso hd r Q X).apply_symm_apply _)
      rw [cellNormCoords_apply, heq]; exact ha_mem.2
    · have heq : (cellOrderIso hd r Q X kb).1 = b :=
        congrArg Subtype.val ((cellOrderIso hd r Q X).apply_symm_apply _)
      rw [cellNormCoords_apply, heq]; exact hb_mem.2
  have hr₀_sub : cellNormCoords hd r Q X r₀ ∈ certSubBox hd ψ h α :=
    hnorm_in_sub r₀ (min_choice ka kb)
  have hs₀_sub : cellNormCoords hd r Q X s₀ ∈ certSubBox hd ψ h α :=
    hnorm_in_sub s₀ (max_choice ka kb)
  refine certified_cell_isGoodWitnessCell hd ψ Q X hocc S hS hr₀s₀
    (certSubBox_subset_certBox0 hd ψ hh_pos hh_rad α hr₀_sub)
    (certSubBox_subset_certBox0 hd ψ hh_pos hh_rad α hs₀_sub)
    hh_pos hh_le ?_
  exact linfNorm_sub_le_of_mem_certSubBox hd ψ hh_pos hr₀_sub hs₀_sub

/-! ### 3. Uniform Poisson certificate lower bound and finite/asymptotic availability -/

private lemma certPoissonInd_prob_lower_bound {c : ModelConstants} (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) :
    ∃ c_cert > 0, ∀ (n : ℕ), lam0 ≤ n → ∀ (θ : RegressionParam c.d), InTheta c θ →
      ∀ (h : ℝ), 0 < h → h ≤ certRadius hd ψ →
        ∀ Q : CellIndex c.d (dyadicScaleExp lam0 n),
          c_cert * h ^ c.d ≤
            (TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) (designMeasure θ.p)).real
              {ξ | certPoissonInd hd ψ Q h ξ = true} := by
  let r := fun n : ℕ => dyadicScaleExp lam0 n
  let boxVolProd : ℝ := ∏ j : Fin q, (volume (certBox hd ψ j)).toReal
  have hboxVol_pos : 0 < boxVolProd := Finset.prod_pos fun j _ =>
    ENNReal.toReal_pos (volume_certBox_pos hd ψ j).ne' (volume_certBox_ne_top hd ψ j)
  let c_single : ℝ :=
    Real.exp (-((q : ℝ) + 2) * (2 * lam0 * c.pMax)) *
      ((lam0 / 2 * c.pMin) ^ q * boxVolProd) *
      (((lam0 / 2 * c.pMin) * (1 / 2 : ℝ) ^ c.d) ^ 2 / 2)
  have hc_single_pos : 0 < c_single := by
    have hp1 : 0 < lam0 / 2 * c.pMin := mul_pos (half_pos hlam) c.zero_lt_pMin
    positivity
  let c_cert : ℝ := (2 * certRadius hd ψ) ^ c.d * c_single
  have hc_cert_pos : 0 < c_cert := mul_pos (pow_pos (mul_pos zero_lt_two (certRadius_pos hd ψ)) _)
    hc_single_pos
  refine ⟨c_cert, hc_cert_pos, fun n hlam_n θ hθ h hh_pos hh_rad Q => ?_⟩
  let P_X := designMeasure θ.p
  have : IsProbabilityMeasure P_X := isProbabilityMeasure_designMeasure_of_inTheta hθ
  let P_po := TauCeti.Probability.finitePoissonLaw (n : ℝ≥0) P_X
  have hPRM := TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw (n : ℝ≥0) P_X
  obtain ⟨_, hJ_upp⟩ := cellCount_asymp hlam hlam_n
  have hJ_pos : (0 : ℝ) < (cellCount lam0 n : ℝ) := Nat.cast_pos.mpr (cellCount_pos lam0 n)
  have hn_low : lam0 / 2 ≤ (n : ℝ) / (2 ^ r n : ℝ) := by
    rw [show (2 ^ r n : ℝ) = (cellCount lam0 n : ℝ) by rw [cellCount_def]; push_cast; rfl,
      le_div_iff₀ hJ_pos]
    have h1 := mul_le_mul_of_nonneg_left hJ_upp (by positivity : (0 : ℝ) ≤ lam0 / 2)
    linarith [show lam0 / 2 * (2 * (n : ℝ) / lam0) = (n : ℝ) by field_simp [hlam.ne']]
  have hQ_hi : (n : ℝ) * P_X.real (cellSet hd (r n) Q) ≤ 2 * lam0 * c.pMax := by
    obtain ⟨hJ_low, _⟩ := cellCount_asymp hlam hlam_n
    have hn_upp : (n : ℝ) / (2 ^ r n : ℝ) ≤ 2 * lam0 := by
      rw [show (2 ^ r n : ℝ) = (cellCount lam0 n : ℝ) by rw [cellCount_def]; push_cast; rfl,
        div_le_iff₀ hJ_pos]
      have h1 := mul_le_mul_of_nonneg_left hJ_low (by positivity : (0 : ℝ) ≤ 2 * lam0)
      linarith [show 2 * lam0 * ((n : ℝ) / (2 * lam0)) = (n : ℝ) by field_simp [hlam.ne']]
    have hQb := (designMeasure_real_cellSet_bounds hθ hd (r n) Q).2
    calc
      (n : ℝ) * P_X.real (cellSet hd (r n) Q) ≤ (n : ℝ) * (c.pMax / (2 ^ r n : ℝ)) :=
        mul_le_mul_of_nonneg_left hQb (Nat.cast_nonneg n)
      _ = ((n : ℝ) / (2 ^ r n : ℝ)) * c.pMax := by ring
      _ ≤ (2 * lam0) * c.pMax :=
        mul_le_mul_of_nonneg_right hn_upp (lt_trans c.zero_lt_pMin c.pMin_lt_pMax).le
  have hpre_bound : ∀ {A : Set (EuclideanSpace ℝ (Fin c.d))}, MeasurableSet A →
      A ⊆ unitCube c.d → volume A ≠ ⊤ →
      (lam0 / 2 * c.pMin) * (volume A).toReal ≤
        (n : ℝ) * P_X.real (cellPreBox hd (r n) Q A) ∧
      (n : ℝ) * P_X.real (cellPreBox hd (r n) Q A) ≤ 2 * lam0 * c.pMax := by
    intro A hA hA_sub hA_top
    have hb := designMeasure_cellSet_bounds hθ hd (r n) Q hA hA_sub
    have htop : ENNReal.ofReal (c.pMax / (2 ^ r n : ℝ)) * volume A ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_top
    have hfin : P_X (cellPreBox hd (r n) Q A) ≠ ⊤ := ne_top_of_le_ne_top htop hb.2
    have hpMin : 0 ≤ c.pMin / (2 ^ r n : ℝ) := div_nonneg c.zero_lt_pMin.le (by positivity)
    have hlo_real : (c.pMin / (2 ^ r n : ℝ)) * (volume A).toReal ≤
        P_X.real (cellPreBox hd (r n) Q A) := by
      rw [measureReal_def]
      have h1 := ENNReal.toReal_mono hfin hb.1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpMin] at h1
    refine ⟨?_, ?_⟩
    · calc
        (lam0 / 2 * c.pMin) * (volume A).toReal
            ≤ (((n : ℝ) / (2 ^ r n : ℝ)) * c.pMin) * (volume A).toReal := by
              gcongr
              exact c.zero_lt_pMin.le
        _ = (n : ℝ) * ((c.pMin / (2 ^ r n : ℝ)) * (volume A).toReal) := by ring
        _ ≤ (n : ℝ) * P_X.real (cellPreBox hd (r n) Q A) :=
              mul_le_mul_of_nonneg_left hlo_real (Nat.cast_nonneg n)
    · have hmono : P_X.real (cellPreBox hd (r n) Q A) ≤ P_X.real (cellSet hd (r n) Q) :=
        measureReal_mono (cellPreBox_subset_cellSet hd (r n) Q A)
      exact (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg n)).trans hQ_hi
  have hev_prob : ∀ α : Fin c.d → Fin (certGridCount hd ψ h),
      c_single * h ^ (2 * c.d) ≤ P_po.real (certPoissonEvent hd ψ Q h α) := by
    intro α
    let parts := certCellParts hd ψ Q h α
    have hparts_meas : ∀ t, MeasurableSet (parts t) :=
      measurableSet_certCellParts hd ψ Q h α
    have hparts_disj : Pairwise (Function.onFun Disjoint parts) :=
      pairwise_disjoint_certCellParts hd ψ Q hh_pos hh_rad α
    have hInd : iIndepFun (fun t ξ => ξ (parts t)) P_po :=
      hPRM.iIndepFun_eval hparts_meas hparts_disj
    let targets : Option (Option (Fin q)) → ℝ≥0∞
      | some (some _) => 1
      | some none => 2
      | none => 0
    have hev_inter : certPoissonEvent hd ψ Q h α =
        ⋂ t : Option (Option (Fin q)), (fun ξ : Measure (EuclideanSpace ℝ (Fin c.d)) =>
          ξ (parts t)) ⁻¹' {targets t} := by
      ext ξ
      simp only [certPoissonEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, h0⟩ t
        rcases t with _ | _ | j <;> simp [targets, parts, certCellParts, h1, h2, h0]
      · intro ht
        exact ⟨fun j => ht (some (some j)), ht (some none), ht none⟩
    have hmeas_comap : ∀ t,
        MeasurableSet[(inferInstance : MeasurableSpace ℝ≥0∞).comap
          fun ξ : Measure (EuclideanSpace ℝ (Fin c.d)) => ξ (parts t)]
          ((fun ξ : Measure (EuclideanSpace ℝ (Fin c.d)) => ξ (parts t)) ⁻¹'
            {targets t}) := fun t =>
      ⟨{targets t}, measurableSet_singleton _, rfl⟩
    have hprod_eq : P_po (certPoissonEvent hd ψ Q h α) =
        ∏ t : Option (Option (Fin q)), P_po {ξ | ξ (parts t) = targets t} := by
      rw [hev_inter, hInd.meas_iInter hmeas_comap]
      rfl
    have hrate_eq : ∀ t : Option (Option (Fin q)),
        (((n : ℝ≥0) * (P_X (parts t)).toNNReal : ℝ≥0) : ℝ) = (n : ℝ) * P_X.real (parts t) :=
      fun t => by
        rw [NNReal.coe_mul, NNReal.coe_natCast, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]
    have hpo_real : ∀ (t : Option (Option (Fin q))) (k : ℕ),
        P_po.real {ξ | ξ (parts t) = (k : ℝ≥0∞)} =
          Real.exp (-((n : ℝ) * P_X.real (parts t))) *
            ((n : ℝ) * P_X.real (parts t)) ^ k / (k.factorial : ℝ) := fun t k => by
      rw [finitePoissonLaw_real_eval_eq (n : ℝ≥0) P_X (hparts_meas t) k,
        ProbabilityTheory.poissonMeasure_real_singleton, hrate_eq t]
    have hpmin_pos : 0 < lam0 / 2 * c.pMin := mul_pos (half_pos hlam) c.zero_lt_pMin
    have hexp_ge : ∀ t : Option (Option (Fin q)),
        Real.exp (-(2 * lam0 * c.pMax)) ≤ Real.exp (-((n : ℝ) * P_X.real (parts t))) := by
      intro t
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have hmono : P_X.real (parts t) ≤ P_X.real (cellSet hd (r n) Q) :=
        measureReal_mono (certCellParts_subset_cellSet hd ψ Q h α t)
      exact (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg n)).trans hQ_hi
    have hbox_ge : ∀ j : Fin q,
        Real.exp (-(2 * lam0 * c.pMax)) * ((lam0 / 2 * c.pMin) * (volume (certBox hd ψ j)).toReal) ≤
          P_po.real {ξ | ξ (parts (some (some j))) = targets (some (some j))} := by
      intro j
      dsimp only [targets]
      rw [← Nat.cast_one (R := ℝ≥0∞), hpo_real _ 1, pow_one, Nat.factorial_one, Nat.cast_one,
        div_one]
      have hlam_j := (hpre_bound (measurableSet_certBox hd ψ j)
        (certBox_subset_unitCube hd ψ j) (volume_certBox_ne_top hd ψ j)).1
      exact mul_le_mul (hexp_ge _) hlam_j (mul_nonneg hpmin_pos.le ENNReal.toReal_nonneg)
        (Real.exp_pos _).le
    have hsub_ge :
        Real.exp (-(2 * lam0 * c.pMax)) *
            (((lam0 / 2 * c.pMin) * (h / 2) ^ c.d) ^ 2 / 2) ≤
          P_po.real {ξ | ξ (parts (some none)) = targets (some none)} := by
      dsimp only [targets]
      have h2_eq := hpo_real (some none) 2
      simp only [Nat.cast_ofNat] at h2_eq
      rw [h2_eq]
      have hS_bd := (hpre_bound (measurableSet_certSubBox hd ψ h α)
        ((certSubBox_subset_certBox0 hd ψ hh_pos hh_rad α).trans (certBox0_subset_unitCube hd ψ))
        (by rw [volume_certSubBox hd ψ hh_pos α]; exact ENNReal.ofReal_ne_top)).1
      rw [volume_certSubBox hd ψ hh_pos α, ENNReal.toReal_ofReal (by positivity)] at hS_bd
      have hsq_bd : ((lam0 / 2 * c.pMin) * (h / 2) ^ c.d) ^ 2 / 2 ≤
          ((n : ℝ) * P_X.real (parts (some none))) ^ 2 / 2 :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀
            (mul_nonneg hpmin_pos.le (pow_nonneg (div_nonneg hh_pos.le zero_le_two) _))
            hS_bd 2)
          (by norm_num)
      rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num]
      calc
        Real.exp (-(2 * lam0 * c.pMax)) * (((lam0 / 2 * c.pMin) * (h / 2) ^ c.d) ^ 2 / 2)
            ≤ Real.exp (-((n : ℝ) * P_X.real (parts (some none)))) *
                (((n : ℝ) * P_X.real (parts (some none))) ^ 2 / 2) :=
              mul_le_mul (hexp_ge _) hsq_bd (div_nonneg (sq_nonneg _) zero_le_two)
                (Real.exp_pos _).le
        _ = Real.exp (-((n : ℝ) * P_X.real (parts (some none)))) *
              ((n : ℝ) * P_X.real (parts (some none))) ^ 2 / 2 := (mul_div_assoc _ _ _).symm
    have hrem_ge :
        Real.exp (-(2 * lam0 * c.pMax)) ≤
          P_po.real {ξ | ξ (parts none) = targets none} := by
      dsimp only [targets]
      rw [← Nat.cast_zero (R := ℝ≥0∞), hpo_real _ 0, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, div_one]
      exact hexp_ge none
    have hreal_prod : P_po.real (certPoissonEvent hd ψ Q h α) =
        P_po.real {ξ | ξ (parts none) = targets none} *
          (P_po.real {ξ | ξ (parts (some none)) = targets (some none)} *
            ∏ j : Fin q, P_po.real {ξ | ξ (parts (some (some j))) = targets (some (some j))}) := by
      rw [measureReal_def, hprod_eq, ENNReal.toReal_prod, Fintype.prod_option, Fintype.prod_option]
      simp only [measureReal_def]
    have hbox_prod_ge :
        (Real.exp (-(2 * lam0 * c.pMax))) ^ q * ((lam0 / 2 * c.pMin) ^ q * boxVolProd) ≤
          ∏ j : Fin q, P_po.real {ξ | ξ (parts (some (some j))) = targets (some (some j))} := by
      have hle := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin q)))
        (fun j _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg hpmin_pos.le ENNReal.toReal_nonneg))
        fun j _ => hbox_ge j
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    have hsub_nn : 0 ≤ Real.exp (-(2 * lam0 * c.pMax)) *
        (((lam0 / 2 * c.pMin) * (h / 2) ^ c.d) ^ 2 / 2) :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg (sq_nonneg _) zero_le_two)
    have hbox_nn : 0 ≤ (Real.exp (-(2 * lam0 * c.pMax))) ^ q *
        ((lam0 / 2 * c.pMin) ^ q * boxVolProd) :=
      mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
        (mul_nonneg (pow_nonneg hpmin_pos.le _) hboxVol_pos.le)
    have hprod_lb := mul_le_mul hrem_ge (mul_le_mul hsub_ge hbox_prod_ge hbox_nn measureReal_nonneg)
      (mul_nonneg hsub_nn hbox_nn) measureReal_nonneg
    have hpow_h : ((lam0 / 2 * c.pMin) * (h / 2) ^ c.d) ^ 2 / 2 =
        (((lam0 / 2 * c.pMin) * (1 / 2 : ℝ) ^ c.d) ^ 2 / 2) * h ^ (2 * c.d) := by
      rw [show h / 2 = (1 / 2 : ℝ) * h by ring, mul_pow, mul_pow, ← pow_mul, mul_comm c.d 2]
      ring
    have hexp_eq :
        Real.exp (-(2 * lam0 * c.pMax)) *
          (Real.exp (-(2 * lam0 * c.pMax)) * (Real.exp (-(2 * lam0 * c.pMax))) ^ q) =
        Real.exp (-((q : ℝ) + 2) * (2 * lam0 * c.pMax)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hreal_prod]
    calc
      c_single * h ^ (2 * c.d)
          = (Real.exp (-(2 * lam0 * c.pMax)) *
              (Real.exp (-(2 * lam0 * c.pMax)) * (Real.exp (-(2 * lam0 * c.pMax))) ^ q)) *
              (((lam0 / 2 * c.pMin) ^ q * boxVolProd) *
                (((lam0 / 2 * c.pMin) * (1 / 2 : ℝ) ^ c.d) ^ 2 / 2) * h ^ (2 * c.d)) := by
            dsimp only [c_single]; rw [hexp_eq]; ring
      _ = Real.exp (-(2 * lam0 * c.pMax)) *
            ((Real.exp (-(2 * lam0 * c.pMax)) *
                (((lam0 / 2 * c.pMin) * (h / 2) ^ c.d) ^ 2 / 2)) *
              ((Real.exp (-(2 * lam0 * c.pMax))) ^ q *
                ((lam0 / 2 * c.pMin) ^ q * boxVolProd))) := by
            rw [hpow_h]; ring
      _ ≤ P_po.real {ξ | ξ (parts none) = targets none} *
            (P_po.real {ξ | ξ (parts (some none)) = targets (some none)} *
              ∏ j : Fin q, P_po.real {ξ | ξ (parts (some (some j))) = targets (some (some j))}) :=
            hprod_lb
  have hsum_eq :
      P_po.real {ξ | certPoissonInd hd ψ Q h ξ = true} =
        ∑ α : Fin c.d → Fin (certGridCount hd ψ h), P_po.real (certPoissonEvent hd ψ Q h α) := by
    have hset_eq : {ξ : Measure (EuclideanSpace ℝ (Fin c.d)) | certPoissonInd hd ψ Q h ξ = true} =
        ⋃ α : Fin c.d → Fin (certGridCount hd ψ h), certPoissonEvent hd ψ Q h α := by
      ext ξ; simp [certPoissonInd_eq_true_iff, Set.mem_iUnion]
    rw [hset_eq]
    exact measureReal_iUnion_fintype
      (fun α β hne => pairwise_disjoint_certPoissonEvent hd ψ Q hh_pos hh_rad hne)
      (fun α => measurableSet_certPoissonEvent hd ψ Q h α)
  have hcard_grid : ((2 * certRadius hd ψ) ^ c.d) / h ^ c.d ≤
      (Fintype.card (Fin c.d → Fin (certGridCount hd ψ h)) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, ← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (mul_nonneg zero_le_two (certRadius_pos hd ψ).le) hh_pos.le)
      (certGridCount_bounds hd ψ hh_pos hh_rad).2.1 c.d
  rw [hsum_eq]
  calc
    c_cert * h ^ c.d
        = (((2 * certRadius hd ψ) ^ c.d) / h ^ c.d) * (c_single * h ^ (2 * c.d)) := by
          have hpow2d : h ^ (2 * c.d) = h ^ c.d * h ^ c.d := by
            rw [two_mul, pow_add]
          have hhd_ne : h ^ c.d ≠ 0 := (pow_pos hh_pos _).ne'
          dsimp only [c_cert]
          rw [hpow2d]
          field_simp [hhd_ne]
    _ ≤ (Fintype.card (Fin c.d → Fin (certGridCount hd ψ h)) : ℝ) *
          (c_single * h ^ (2 * c.d)) :=
        mul_le_mul_of_nonneg_right hcard_grid (by positivity)
    _ = ∑ _α : Fin c.d → Fin (certGridCount hd ψ h), c_single * h ^ (2 * c.d) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ α : Fin c.d → Fin (certGridCount hd ψ h),
          P_po.real (certPoissonEvent hd ψ Q h α) :=
        Finset.sum_le_sum fun α _ => hev_prob α

/-- Finite-sample exponential availability bound (`m.tex:1223--1345`): there exist positive
constants `c₀, C, c₁ > 0` and `N₀ : ℕ` (depending only on `c`, `lam0`, `ψ`) such that for all
`n ≥ N₀`, all `0 < h ≤ certH0 hd ψ`, and all `θ ∈ Θ(β_b, β_g, d)`,
`P(|𝒞_n(h)| < c₀ n h^d) ≤ C exp(-c₁ n h^d)`. -/
theorem fixed_sample_availability_poisson {c : ModelConstants} (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ)) :
    ∃ c₀ > 0, ∃ C > 0, ∃ c₁ > 0, ∃ N₀ : ℕ,
      ∀ n : ℕ, N₀ ≤ n → ∀ θ : RegressionParam c.d, InTheta c θ →
        ∀ h : ℝ, 0 < h → h ≤ certH0 hd ψ →
          (designPiMeasure θ.p n).real
            {X | ((goodWitnessCells hd (dyadicScaleExp lam0 n) ψ X
              (certKappa hd ψ) h certV0).card : ℝ) < c₀ * n * h ^ c.d} ≤
            C * Real.exp (-(c₁ * n * h ^ c.d)) := by
  obtain ⟨c_cert, hc_cert, hpo_lb⟩ := certPoissonInd_prob_lower_bound hd hlam ψ
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let c₀ : ℝ := ((1 - Real.exp (-1)) / 2) * (1 / (2 * lam0)) * c_cert
  let C : ℝ := depoissonizationConst
    (Real.exp (-(2 * lam0 * c.pMax)))
    ((lam0 / 2 * c.pMin) * Real.exp (-(2 * lam0 * c.pMax)))
    (2 * lam0)
  have hc₀_pos : 0 < c₀ := by positivity
  have hC_pos : 0 < C :=
    depoissonizationConst_pos (Real.exp_pos _)
      (mul_pos (mul_pos (half_pos hlam) c.zero_lt_pMin) (Real.exp_pos _))
      (mul_pos zero_lt_two hlam)
  let N₀ : ℕ := max 1 (Nat.ceil lam0)
  refine ⟨c₀, hc₀_pos, C, hC_pos, c₀, hc₀_pos, N₀, fun n hn θ hθ h hh_pos hh_le => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
  have hlam_n : lam0 ≤ n :=
    (Nat.le_ceil lam0).trans (by exact_mod_cast le_trans (le_max_right 1 _) hn)
  have hh_rad : h ≤ certRadius hd ψ := hh_le.trans (certH0_le_certRadius hd ψ)
  let r := dyadicScaleExp lam0 n
  let I : CellIndex c.d r → Measure (EuclideanSpace ℝ (Fin c.d)) → Bool :=
    fun Q ξ => certPoissonInd hd ψ Q h ξ
  let s : ℝ := c₀ * (n : ℝ) * h ^ c.d
  let p_lo : ℝ := c_cert * h ^ c.d
  obtain ⟨hJ_low, _⟩ := cellCount_asymp hlam hlam_n
  have hs_le : s ≤ ((1 - Real.exp (-1)) / 2) * (cellCount lam0 n : ℝ) * p_lo := by
    calc
      s = ((1 - Real.exp (-1)) / 2) * ((n : ℝ) / (2 * lam0)) * p_lo := by
          dsimp only [s, p_lo, c₀]; ring
      _ ≤ ((1 - Real.exp (-1)) / 2) * (cellCount lam0 n : ℝ) * p_lo := by
          gcongr
  have hdepo := designPiMeasure_cellSet_tilted_depoissonization hd hθ hlam hlam_n hn1
    (fun Q => measurable_certPoissonInd hd ψ Q h)
    (fun Q ξ => certPoissonInd_restrict_cellSet hd ψ Q h ξ)
    (fun Q ξ hI => certPoissonInd_count_ne hd ψ Q hh_pos hh_rad hI)
    (fun Q => hpo_lb n hlam_n θ hθ h hh_pos hh_rad Q) hs_le
  have hsub :
      {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
        ((goodWitnessCells hd r ψ X (certKappa hd ψ) h certV0).card : ℝ) < c₀ * n * h ^ c.d} ⊆
      {X : Fin n → EuclideanSpace ℝ (Fin c.d) |
        ((Finset.univ.filter fun Q =>
          I Q (∑ j : Fin n, Measure.dirac (X j)) = true).card : ℝ) < s} := by
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    have hcard_le :
        (Finset.univ.filter fun Q =>
          I Q (∑ j : Fin n, Measure.dirac (X j)) = true).card ≤
          (goodWitnessCells hd r ψ X (certKappa hd ψ) h certV0).card := by
      refine Finset.card_le_card fun Q hQ => ?_
      rw [Finset.mem_filter] at hQ
      exact (mem_goodWitnessCells_iff hd r ψ X (certKappa hd ψ) h certV0 Q).mpr
        (certPoissonInd_le_isGoodWitnessCell hd ψ Q hh_pos hh_le X hQ.2)
    have hcard_real :
        ((Finset.univ.filter fun Q =>
          I Q (∑ j : Fin n, Measure.dirac (X j)) = true).card : ℝ) ≤
          ((goodWitnessCells hd r ψ X (certKappa hd ψ) h certV0).card : ℝ) := by
      exact_mod_cast hcard_le
    exact hcard_real.trans_lt hX
  have hexp_le :
      Real.exp (-((1 - Real.exp (-1)) / 2) * (cellCount lam0 n : ℝ) * p_lo) ≤
        Real.exp (-(c₀ * n * h ^ c.d)) := by
    refine Real.exp_le_exp.mpr ?_
    have hs' : c₀ * (n : ℝ) * h ^ c.d ≤
        ((1 - Real.exp (-1)) / 2) * (cellCount lam0 n : ℝ) * p_lo :=
      hs_le
    linarith
  have : IsProbabilityMeasure (designMeasure θ.p) :=
    isProbabilityMeasure_designMeasure_of_inTheta hθ
  have : IsProbabilityMeasure (designPiMeasure θ.p n) := by
    rw [designPiMeasure_def]; infer_instance
  exact (measureReal_mono hsub).trans (hdepo.trans (mul_le_mul_of_nonneg_left hexp_le hC_pos.le))

/-- Asymptotic exponential availability bound for positive bandwidth sequences `t_n > 0` with
`t_n → 0` (`lem:pe-availability`). -/
theorem availability_poisson_of_pos {c : ModelConstants} (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ))
    {t_n : ℕ → ℝ} (ht_pos : ∀ᶠ n in atTop, 0 < t_n n) (ht_zero : Tendsto t_n atTop (𝓝 0)) :
    ∃ c₀ > 0, ∃ C > 0, ∃ c₁ > 0, ∀ᶠ n in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
      (designPiMeasure θ.p n).real
        {X | ((goodWitnessCells hd (dyadicScaleExp lam0 n) ψ X
          (certKappa hd ψ) (t_n n) certV0).card : ℝ) < c₀ * n * t_n n ^ c.d} ≤
        C * Real.exp (-(c₁ * n * t_n n ^ c.d)) := by
  obtain ⟨c₀, hc₀, C, hC, c₁, hc₁, N₀, hbound⟩ := fixed_sample_availability_poisson hd hlam ψ
  refine ⟨c₀, hc₀, C, hC, c₁, hc₁, ?_⟩
  have hle_h0 : ∀ᶠ n in atTop, t_n n ≤ certH0 hd ψ :=
    ht_zero.eventually (eventually_le_nhds (certH0_pos hd ψ))
  filter_upwards [eventually_ge_atTop N₀, ht_pos, hle_h0] with n hn ht0 hth0 θ hθ
  exact hbound n hn θ hθ (t_n n) ht0 hth0

/-- Exponential availability of projected close-pair witness cells (`lem:pe-availability`,
`eq:pe-availability`, `m.tex:684--693`): whenever `t_n ≥ 0`, `t_n → 0`, and `n t_n^d → ∞`,
`P(|𝒞_n(t_n)| < c₀ n t_n^d) ≤ C exp(-c₁ n t_n^d)` eventually, uniformly over
`θ ∈ Θ(β_b, β_g, d)`. -/
theorem availability_poisson {c : ModelConstants} (hd : 0 < c.d) {lam0 : ℝ}
    (hlam : 0 < lam0) {ℓ q : ℕ} (ψ : Module.Basis (Fin q) ℝ (polyDegLeSubmodule c.d ℓ))
    {t_n : ℕ → ℝ} (ht_nn : ∀ᶠ n in atTop, 0 ≤ t_n n) (ht_zero : Tendsto t_n atTop (𝓝 0))
    (ht_scale : Tendsto (fun n : ℕ => (n : ℝ) * t_n n ^ c.d) atTop atTop) :
    ∃ c₀ > 0, ∃ C > 0, ∃ c₁ > 0, ∀ᶠ n in atTop, ∀ θ : RegressionParam c.d, InTheta c θ →
      (designPiMeasure θ.p n).real
        {X | ((goodWitnessCells hd (dyadicScaleExp lam0 n) ψ X
          (certKappa hd ψ) (t_n n) certV0).card : ℝ) < c₀ * n * t_n n ^ c.d} ≤
        C * Real.exp (-(c₁ * n * t_n n ^ c.d)) := by
  have ht_pos : ∀ᶠ n in atTop, 0 < t_n n := by
    have hgt : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) * t_n n ^ c.d :=
      ht_scale.eventually (eventually_gt_atTop 0)
    filter_upwards [ht_nn, hgt] with n hnn hpos
    by_contra hle
    have h0 : t_n n = 0 := le_antisymm (not_lt.mp hle) hnn
    rw [h0, zero_pow hd.ne', mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact availability_poisson_of_pos hd hlam ψ ht_pos ht_zero

end Papers.arxiv_2609_08783
