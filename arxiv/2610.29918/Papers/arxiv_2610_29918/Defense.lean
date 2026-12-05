module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam N. Elmachtoub, Tianyi Lin, Wenxuan
   Liu, "Preventing Model Extraction in Contextual Linear Optimization", arXiv:2610.29918 (v1),
   https://arxiv.org/abs/2610.29918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29918.PolytopeGeometry
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Defenses Against Model Extraction in Contextual Linear Optimization

Formalization of Section 4 of `arXiv:2610.29918v1`: prediction perturbation
(`ppdmResponseMeasure`), measurable tie-broken vertex selectors
(`exists_measurable_isOptimalVertexSelector`), cached decision perturbation (`candidateSet`,
`CacheSpace`, `cacheMeasure`, `decisionDefense`, `perturbedCostSet`), regret bound
(`prop_DM_regret`), and security lower bound (`coneBoundaryMargin`, `thm_DM_def_BS_pointwise`,
`thm_DM_def_BS_pointwise_decisionDefense`, `thm_DM_def_BS_fitting_condition`,
`defenseLowerBound`, `thm_DM_def_BS_expected`, `defenseLowerBound_mono`).

## Source correspondence

- `sec/defender.tex` (`\label{algo:PPDM-strategy}`,
  `\label{algo:DM-strategy}`, `\label{prop:DM-regret}`, `\label{thm:DM-def-BS}`,
  `\label{eq:fitting-condition}`): `arXiv:2610.29918v1`.
- `sec/app-proof.tex` (L119–L164).

## Formalization notes

None.
-/

public section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace Matrix ProbabilityTheory ENNReal NNReal

namespace Papers.arxiv_2610_29918

private abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Mat (n d : ℕ) := Matrix (Fin n) (Fin d) ℝ

private lemma wStar_mem_optSet {n m : ℕ} {P : LinearPolytope n m} {wStar : Vec n → Vec n}
    (hw : IsOptimalVertexSelector P.carrier wStar) (c : Vec n) : wStar c ∈ optSet P.carrier c :=
  ((isOptimalVertexSelector_iff.mp hw) c).1

private lemma wStar_mem_vertices {n m : ℕ} {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {wStar : Vec n → Vec n}
    (hw : IsOptimalVertexSelector P.carrier wStar) (c : Vec n) : wStar c ∈ hP.vertices :=
  hP.mem_vertices_iff.mpr ((isOptimalVertexSelector_iff.mp hw) c).2

/-! ### Prediction perturbation scheme (`algo:PPDM-strategy`) -/

section PredictionPerturbation

variable {n m d : ℕ} (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (P_DM : Matrix (Fin n) (Fin d) ℝ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d))

/-- Response distribution of the prediction perturbation baseline (`algo:PPDM-strategy`):
sample $\eta \sim \mathcal{N}(0, I_n)$ and return $w^\star(P^{DM} x + \sigma \eta)$. -/
noncomputable def ppdmResponseMeasure : Measure (EuclideanSpace ℝ (Fin n)) :=
  (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map
    (fun η ↦ wStar (P_DM.toEuclideanLin x + σ • η))

theorem ppdmResponseMeasure_def : ppdmResponseMeasure wStar P_DM σ x =
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun η ↦ wStar (P_DM.toEuclideanLin x + σ • η)) := (rfl)

theorem isProbabilityMeasure_ppdmResponseMeasure :
    IsProbabilityMeasure (ppdmResponseMeasure wStar P_DM σ x) := by
  rw [ppdmResponseMeasure_def]; infer_instance

theorem ppdmResponseMeasure_apply {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : Measurable wStar) {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    ppdmResponseMeasure wStar P_DM σ x s = ProbabilityTheory.stdGaussian
      (EuclideanSpace ℝ (Fin n)) ((fun η ↦ wStar (P_DM.toEuclideanLin x + σ • η)) ⁻¹' s) :=
  Measure.map_apply (hwStar.comp (by fun_prop : Continuous
    fun η : Vec n ↦ P_DM.toEuclideanLin x + σ • η).measurable) hs

theorem ppdmResponseMeasure_vertices_eq_one {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (hwStar_meas : Measurable wStar) :
    ppdmResponseMeasure wStar P_DM σ x (hP.vertices : Set (EuclideanSpace ℝ (Fin n))) = 1 := by
  rw [ppdmResponseMeasure_apply P_DM σ x hwStar_meas hP.vertices.measurableSet]
  have huniv : (fun η ↦ wStar (P_DM.toEuclideanLin x + σ • η)) ⁻¹'
      (hP.vertices : Set (Vec n)) = Set.univ := by
    ext η; simp [wStar_mem_vertices hP hwStar]
  rw [huniv, measure_univ]

end PredictionPerturbation

/-! ### Measurable optimal vertex selector and cached decision perturbation (`algo:DM-strategy`) -/

section SelectorExistence

private noncomputable def firstOptVertex {n : ℕ} (S : Set (Vec n)) (dflt : Vec n) :
    List (Vec n) → Vec n → Vec n
  | [], _ => dflt
  | v :: vs, c => @ite _ (c ∈ normalConeVertex S v) (Classical.propDecidable _) v
      (firstOptVertex S dflt vs c)

private lemma measurable_firstOptVertex {n : ℕ} {S : Set (Vec n)} (dflt : Vec n)
    (l : List (Vec n)) : Measurable (firstOptVertex S dflt l) := by
  induction l with
  | nil => exact measurable_const
  | cons v vs ih => simpa [firstOptVertex] using
      Measurable.ite (normalConeVertex_isClosed S v).measurableSet measurable_const ih

private lemma firstOptVertex_spec {n : ℕ} {S : Set (Vec n)} (dflt : Vec n) {l : List (Vec n)}
    {c : Vec n} (hex : ∃ v ∈ l, c ∈ normalConeVertex S v) :
    firstOptVertex S dflt l c ∈ l ∧ c ∈ normalConeVertex S (firstOptVertex S dflt l c) := by
  induction l with
  | nil => simp at hex
  | cons v vs ih =>
    by_cases hv : c ∈ normalConeVertex S v
    · simp [firstOptVertex, hv]
    · simp only [firstOptVertex, hv, ↓reduceIte]; obtain ⟨u, hu, hcu⟩ := hex
      obtain ⟨hm, hc⟩ :=
        ih ⟨u, (List.mem_cons.mp hu).resolve_left (fun heq ↦ hv (heq ▸ hcu)), hcu⟩
      exact ⟨List.mem_cons_of_mem v hm, hc⟩

/-- Every nonempty convex polytope in $\mathbb{R}^n$ admits a Borel-measurable tie-broken
optimal vertex selector. -/
theorem exists_measurable_isOptimalVertexSelector {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSne : S.Nonempty) (hS : Convex.IsPolytope S) :
    ∃ wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsOptimalVertexSelector S wStar ∧ Measurable wStar := by
  classical
  have hcomp := hS.isCompact; let V := hS.extremePoints_finite.toFinset
  obtain ⟨dflt, _⟩ : V.Nonempty := let ⟨v, hv⟩ := hcomp.extremePoints_nonempty hSne
    ⟨v, hS.extremePoints_finite.mem_toFinset.mpr hv⟩
  refine ⟨firstOptVertex S dflt V.toList, (isOptimalVertexSelector_iff).mpr fun c ↦ ?_,
    measurable_firstOptVertex dflt V.toList⟩
  obtain ⟨v, hv⟩ :=
    (isCompact_optSet hcomp c).extremePoints_nonempty (optSet_nonempty hSne hcomp c)
  have hv_ext : v ∈ S.extremePoints ℝ :=
    (by rw [optSet_def]; exact Convex.isFace_supportFaceSet S (-c) :
      Convex.IsFace S (optSet S c)).isExtreme.extremePoints_subset_extremePoints hv
  have hs := firstOptVertex_spec dflt ⟨v,
    Finset.mem_toList.mpr (hS.extremePoints_finite.mem_toFinset.mpr hv_ext),
    mem_normalConeVertex_iff.mpr hv.1⟩
  exact ⟨mem_normalConeVertex_iff.mp hs.2,
    hS.extremePoints_finite.mem_toFinset.mp (Finset.mem_toList.mp hs.1)⟩

end SelectorExistence

section DecisionPerturbation

variable {n m d : ℕ} {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
  (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (P_DM : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d))

/-- Candidate decision set $\mathcal{W}_\epsilon(x)$ (`sec/defender.tex:51`): $\{w_0\}$ when
$P^{DM} x = 0$ or $\epsilon \le 0$, and $\{w_0\} \cup \{w \in N_V(w_0) :
\angle(P^{DM} x, \mathrm{cone}(w)) \le \epsilon\}$ otherwise. -/
noncomputable def candidateSet : Finset (EuclideanSpace ℝ (Fin n)) :=
  let c := P_DM.toEuclideanLin x
  (((Set.finite_singleton (wStar c)).union (neighborVertices hP (wStar c)).finite_toSet).subset
    (fun _ hw ↦ hw.elim Or.inl fun h ↦ Or.inr (Finset.mem_coe.mpr h.2.2.1)) :
    ({w | w = wStar c ∨ (c ≠ 0 ∧ 0 < ε ∧ w ∈ neighborVertices hP (wStar c) ∧
      angularDistToCone c (normalConeVertex P.carrier w) ≤ ε)}).Finite).toFinset

theorem candidateSet_def : candidateSet hP wStar P_DM ε x =
    let c := P_DM.toEuclideanLin x
    (((Set.finite_singleton (wStar c)).union (neighborVertices hP (wStar c)).finite_toSet).subset
      (fun _ hw ↦ hw.elim Or.inl fun h ↦ Or.inr (Finset.mem_coe.mpr h.2.2.1)) :
      ({w | w = wStar c ∨ (c ≠ 0 ∧ 0 < ε ∧ w ∈ neighborVertices hP (wStar c) ∧
        angularDistToCone c (normalConeVertex P.carrier w) ≤ ε)}).Finite).toFinset := (rfl)

@[simp, grind =]
theorem mem_candidateSet_iff {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P_DM : Matrix (Fin n) (Fin d) ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ candidateSet hP wStar P_DM ε x ↔ w = wStar (P_DM.toEuclideanLin x) ∨
      (P_DM.toEuclideanLin x ≠ 0 ∧ 0 < ε ∧
        w ∈ neighborVertices hP (wStar (P_DM.toEuclideanLin x)) ∧
        angularDistToCone (P_DM.toEuclideanLin x) (normalConeVertex P.carrier w) ≤ ε) := by
  rw [candidateSet_def, Set.Finite.mem_toFinset]; rfl

theorem wStar_mem_candidateSet :
    wStar (P_DM.toEuclideanLin x) ∈ candidateSet hP wStar P_DM ε x :=
  (mem_candidateSet_iff hP).mpr (Or.inl rfl)

theorem candidateSet_nonempty : (candidateSet hP wStar P_DM ε x).Nonempty :=
  ⟨wStar (P_DM.toEuclideanLin x), wStar_mem_candidateSet hP wStar P_DM ε x⟩

theorem candidateSet_eq_singleton_of_zero_or_nonpos {ε : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (h : P_DM.toEuclideanLin x = 0 ∨ ε ≤ 0) :
    candidateSet hP wStar P_DM ε x = {wStar (P_DM.toEuclideanLin x)} := by
  ext w; rw [mem_candidateSet_iff hP, Finset.mem_singleton]
  refine ⟨fun h1 ↦ h1.elim id fun ⟨hc0, hε, _⟩ ↦ False.elim ?_, Or.inl⟩
  rcases h with h0 | hle; exacts [hc0 h0, by linarith]

theorem candidateSet_subset_vertices {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) :
    candidateSet hP wStar P_DM ε x ⊆ hP.vertices := fun _ hw ↦
  ((mem_candidateSet_iff hP).mp hw).elim (fun h ↦ h ▸ wStar_mem_vertices hP hwStar _)
    (fun h ↦ ((mem_neighborVertices_iff hP).mp h.2.2.1).1)

theorem candidateSet_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    candidateSet hP wStar P_DM ε₁ x ⊆ candidateSet hP wStar P_DM ε₂ x := fun _ hw ↦
  ((mem_candidateSet_iff hP).mp hw).elim (fun h ↦ h ▸ wStar_mem_candidateSet hP wStar P_DM ε₂ x)
    (fun ⟨h0, h1, h2, h3⟩ ↦ (mem_candidateSet_iff hP).mpr
      (Or.inr ⟨h0, lt_of_lt_of_le h1 hε, h2, h3.trans hε⟩))

/-- A nonempty subset of `hP.vertices` indexing an entry of the defense cache
(`algo:DM-strategy`). -/
@[ext] structure NonemptyVertexSubset where
  /-- Underlying nonempty finset of polytope vertices. -/
  carrier : Finset (EuclideanSpace ℝ (Fin n))
  /-- Every vertex in the subset belongs to `hP.vertices`. -/
  subset_vertices : carrier ⊆ hP.vertices
  /-- The subset is nonempty. -/
  nonempty : carrier.Nonempty

noncomputable instance instFintypeNonemptyVertexSubset : Fintype (NonemptyVertexSubset hP) :=
  let S : Set (Finset (EuclideanSpace ℝ (Fin n))) := {W | W ⊆ hP.vertices ∧ W.Nonempty}
  let _ : Fintype S := (hP.vertices.powerset.finite_toSet.subset (t := S)
    fun _ hW ↦ Finset.mem_coe.mpr (Finset.mem_powerset.mpr hW.1)).fintype
  Fintype.ofEquiv S ⟨fun W ↦ ⟨W.1, W.2.1, W.2.2⟩,
    fun W ↦ ⟨W.carrier, W.subset_vertices, W.nonempty⟩, fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩

/-- Canonical cache realization space $\Omega = \prod_{W \in \mathcal{P}_+(V)} W$ assigning one
vertex choice independently to each nonempty candidate vertex subset (`algo:DM-strategy`). -/
abbrev CacheSpace : Type := Π W : NonemptyVertexSubset hP, ↥W.carrier

private lemma isProbabilityMeasure_uniform_univ {hP : IsIrredundantCompactPolytope P}
    (W : NonemptyVertexSubset hP) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset ↥W.carrier)) := by
  refine ⟨?_⟩; rw [Measure.uniformOfFinset, _root_.sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
    Finset.sum_const, nsmul_eq_mul]
  obtain ⟨w, hw⟩ := W.nonempty
  have hne : (Finset.univ : Finset ↥W.carrier).Nonempty := ⟨⟨w, hw⟩, Finset.mem_univ _⟩
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- Canonical product probability measure on `CacheSpace hP`, drawing each candidate set's
cached output independently and uniformly (`algo:DM-strategy`). -/
noncomputable def cacheMeasure : Measure (CacheSpace hP) :=
  Measure.pi (fun W ↦ Measure.uniformOfFinset (Finset.univ : Finset ↥W.carrier))

theorem cacheMeasure_def : cacheMeasure hP = Measure.pi (fun W : NonemptyVertexSubset hP ↦
    Measure.uniformOfFinset (Finset.univ : Finset ↥W.carrier)) := (rfl)

instance instIsProbabilityMeasureCacheMeasure : IsProbabilityMeasure (cacheMeasure hP) := by
  rw [cacheMeasure_def]
  have (W : NonemptyVertexSubset hP) :
      IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset ↥W.carrier)) :=
    isProbabilityMeasure_uniform_univ W
  infer_instance

/-- The candidate set at `x` packaged as a `NonemptyVertexSubset hP`. -/
noncomputable def candidateVertexSubset
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) : NonemptyVertexSubset hP :=
  ⟨candidateSet hP wStar P_DM ε x, candidateSet_subset_vertices hP P_DM ε x hwStar,
    candidateSet_nonempty hP wStar P_DM ε x⟩

/-- Cached decision-perturbation response $\tilde{w}_\omega(x)$ (`algo:DM-strategy`): look up the
entry cached at `candidateSet hP wStar P_DM ε x`. -/
noncomputable def decisionDefense {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (ω : CacheSpace hP) :
    EuclideanSpace ℝ (Fin n) :=
  (ω (candidateVertexSubset hP P_DM ε x hwStar)).1

theorem decisionDefense_def {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (ω : CacheSpace hP) :
    decisionDefense hP P_DM ε x hwStar ω =
      (ω (candidateVertexSubset hP P_DM ε x hwStar)).1 := (rfl)

theorem decisionDefense_mem_candidateSet
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (ω : CacheSpace hP) :
    decisionDefense hP P_DM ε x hwStar ω ∈ candidateSet hP wStar P_DM ε x :=
  (ω (candidateVertexSubset hP P_DM ε x hwStar)).2

theorem decisionDefense_mem_vertices {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (ω : CacheSpace hP) :
    decisionDefense hP P_DM ε x hwStar ω ∈ hP.vertices :=
  candidateSet_subset_vertices hP P_DM ε x hwStar
    (decisionDefense_mem_candidateSet hP P_DM ε x hwStar ω)

theorem prob_decisionDefense_ne_wStar
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) :
    cacheMeasure hP {ω | decisionDefense hP P_DM ε x hwStar ω ≠ wStar (P_DM.toEuclideanLin x)} =
      ENNReal.ofReal (1 - ((candidateSet hP wStar P_DM ε x).card : ℝ)⁻¹) := by
  let W := candidateVertexSubset hP P_DM ε x hwStar
  let w0 : ↥W.carrier := ⟨wStar (P_DM.toEuclideanLin x), wStar_mem_candidateSet hP wStar P_DM ε x⟩
  have hpre : {ω : CacheSpace hP |
      decisionDefense hP P_DM ε x hwStar ω ≠ wStar (P_DM.toEuclideanLin x)} =
      Function.eval W ⁻¹' ({w0}ᶜ : Set ↥W.carrier) := by
    ext ω; simp [decisionDefense_def, W, w0, Subtype.ext_iff]
  let μ : ∀ V : NonemptyVertexSubset hP, Measure ↥V.carrier :=
    fun V ↦ Measure.uniformOfFinset (Finset.univ : Finset ↥V.carrier)
  have (V : NonemptyVertexSubset hP) : IsProbabilityMeasure (μ V) :=
    isProbabilityMeasure_uniform_univ V
  rw [hpre, cacheMeasure_def, (measurePreserving_eval μ W).measure_preimage
    (measurableSet_singleton w0).compl.nullMeasurableSet,
    prob_compl_eq_one_sub (measurableSet_singleton w0)]
  have hsing : μ W {w0} = ((candidateSet hP wStar P_DM ε x).card : ℝ≥0∞)⁻¹ := by
    change Measure.uniformOfFinset (Finset.univ : Finset ↥W.carrier) {w0} = _
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ w0),
      Finset.card_univ, Fintype.card_coe]; rfl
  have hpos : (0 : ℝ) < (candidateSet hP wStar P_DM ε x).card :=
    Nat.cast_pos.mpr (candidateSet_nonempty hP wStar P_DM ε x).card_pos
  rw [hsing, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]

theorem real_prob_decisionDefense_ne_wStar
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) :
    (cacheMeasure hP).real
        {ω | decisionDefense hP P_DM ε x hwStar ω ≠ wStar (P_DM.toEuclideanLin x)} =
      1 - ((candidateSet hP wStar P_DM ε x).card : ℝ)⁻¹ := by
  rw [Measure.real_def, prob_decisionDefense_ne_wStar hP P_DM ε x hwStar, ENNReal.toReal_ofReal]
  have hge1 : (1 : ℝ) ≤ (candidateSet hP wStar P_DM ε x).card := by
    exact_mod_cast (candidateSet_nonempty hP wStar P_DM ε x).card_pos
  linarith [inv_le_one_of_one_le₀ hge1]

end DecisionPerturbation

/-! ### Regret bound (`prop:DM-regret`) and measurability -/

section RegretBound

variable {n m d : ℕ} {P : LinearPolytope n m}

/-- Decision regret $\mathrm{Regret}(w; x) = (P^{DM} x)^\top (w - w^\star(P^{DM} x))$
(`prop:DM-regret`). -/
noncomputable def regret (P_DM : Matrix (Fin n) (Fin d) ℝ)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪P_DM.toEuclideanLin x, w - wStar (P_DM.toEuclideanLin x)⟫_ℝ

theorem regret_def (P_DM : Matrix (Fin n) (Fin d) ℝ)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    regret P_DM wStar w x = ⟪P_DM.toEuclideanLin x, w - wStar (P_DM.toEuclideanLin x)⟫_ℝ := (rfl)

theorem regret_nonneg_of_mem_carrier {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (P_DM : Matrix (Fin n) (Fin d) ℝ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ P.carrier) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ regret P_DM wStar w x := by
  rw [regret_def, inner_sub_right, sub_nonneg]
  exact ((mem_optSet_iff).mp (wStar_mem_optSet hwStar _)).2 w hw

private lemma measurable_toEuclideanLin (P_DM : Mat n d) : Measurable P_DM.toEuclideanLin :=
  P_DM.toEuclideanLin.continuous_of_finiteDimensional.measurable

private lemma exists_unit_mem_normalConeVertex_angle_le (hP : IsIrredundantCompactPolytope P)
    {w c : Vec n} (hw : w ∈ hP.vertices) (hc : c ≠ 0) :
    ∃ u ∈ normalConeVertex P.carrier w, ‖u‖ = 1 ∧
      InnerProductGeometry.angle c u ≤ angularDistToCone c (normalConeVertex P.carrier w) := by
  have hn : 1 ≤ n := by
    by_contra hlt; have hn0 : n = 0 := by omega
    subst hn0; exact hc (Subsingleton.elim c 0)
  let K : Set (Vec n) := normalConeVertex P.carrier w ∩ Metric.sphere 0 1
  obtain ⟨v₀, hv₀_int⟩ := interior_normalConeVertex_nonempty hP hw
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    rw [h0, mem_interior_normalConeVertex_iff hP hw, optSet_zero] at hv₀_int
    obtain ⟨v₁, hv₁, hne⟩ := exists_ne_vertex hP hn w
    exact hne (mem_singleton_iff.mp (hv₀_int ▸ hP.vertices_subset_carrier hv₁))
  have hK_ne : K.Nonempty := ⟨(‖v₀‖)⁻¹ • v₀,
    smul_mem_normalConeVertex (by positivity) (interior_subset hv₀_int), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]⟩
  have hcont : ContinuousOn (fun u : Vec n ↦ InnerProductGeometry.angle c u) K := fun u hu ↦ by
    have hu0 : u ≠ 0 := fun h0 ↦ by
      have h1 := hu.2; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at h1
      exact zero_ne_one h1
    exact ((InnerProductGeometry.continuousAt_angle (x := (c, u)) hc hu0).comp
      (Continuous.continuousAt (continuous_const.prodMk continuous_id :
        Continuous fun y ↦ (c, y)))).continuousWithinAt
  obtain ⟨u, huK, hu_min⟩ :=
    ((isCompact_sphere _ 1).inter_left (normalConeVertex_isClosed _ _)).exists_isMinOn hK_ne hcont
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using huK.2
  refine ⟨u, huK.1, hu_norm, ?_⟩; rw [angularDistToCone_def]
  refine le_csInf ⟨InnerProductGeometry.angle c u,
    ⟨u, huK.1, fun h0 ↦ by simp [h0] at hu_norm, rfl⟩⟩ ?_
  rintro _ ⟨z, hz_cone, hz0, rfl⟩
  have hle : InnerProductGeometry.angle c u ≤ InnerProductGeometry.angle c ((‖z‖)⁻¹ • z) :=
    hu_min ⟨smul_mem_normalConeVertex (by positivity) hz_cone, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]⟩
  rwa [InnerProductGeometry.angle_smul_right_of_pos _ _
    (inv_pos.mpr (norm_pos_iff.mpr hz0))] at hle

/-- Pointwise regret bound (`prop:DM-regret`): for $\epsilon \ge 0$, every cache realization
`ω`, and every context `x`, $\mathrm{Regret}(\tilde{w}_\omega(x); x) \le L_e \epsilon
\|P^{DM} x\|$. -/
theorem regret_decisionDefense_le (hP : IsIrredundantCompactPolytope P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (P_DM : Matrix (Fin n) (Fin d) ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (ω : CacheSpace hP) (x : EuclideanSpace ℝ (Fin d)) :
    regret P_DM wStar (decisionDefense hP P_DM ε x hwStar ω) x ≤
      maxVertexDiam hP * ε * ‖P_DM.toEuclideanLin x‖ := by
  let c := P_DM.toEuclideanLin x; let w0 := wStar c
  let w := decisionDefense hP P_DM ε x hwStar ω
  have hdiam_nn : 0 ≤ maxVertexDiam hP := by
    obtain ⟨v, hv⟩ := hP.vertices_nonempty
    simpa [sub_self, norm_zero] using norm_sub_le_maxVertexDiam hP hv hv
  by_cases htrivial : c = 0 ∨ w = w0
  · rcases htrivial with hc0 | hww0
    · simp [regret_def, c, hc0]
    · simp only [regret_def, w, w0, c, hww0, sub_self, inner_zero_right]; positivity
  · push Not at htrivial; rcases htrivial with ⟨hc0, hw_ne⟩
    rcases (mem_candidateSet_iff hP).mp (decisionDefense_mem_candidateSet hP P_DM ε x hwStar ω)
      with heq | ⟨_, _, hnv, hang⟩
    · exact False.elim (hw_ne heq)
    have hw_vert := ((mem_neighborVertices_iff hP).mp hnv).1
    have hw0_vert := wStar_mem_vertices hP hwStar c
    obtain ⟨u, hu_cone, hu_norm, hu_ang⟩ :=
      exists_unit_mem_normalConeVertex_angle_le hP hw_vert hc0
    have hu_opt : ⟪u, w - w0⟫_ℝ ≤ 0 := by
      rw [mem_normalConeVertex_iff, mem_optSet_iff] at hu_cone
      rw [inner_sub_right, sub_nonpos]; exact hu_cone.2 w0 (hP.vertices_subset_carrier hw0_vert)
    let c_hat := (‖c‖)⁻¹ • c; have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hc_hat_norm : ‖c_hat‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hc_pos.ne']
    have h1 : ⟪c, w - w0⟫_ℝ ≤ ‖c‖ * ⟪c_hat - u, w - w0⟫_ℝ := by
      have hc_eq : c = ‖c‖ • c_hat := by
        dsimp [c_hat]; rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
      nth_rw 1 [hc_eq]; rw [real_inner_smul_left, inner_sub_left]; nlinarith [hc_pos.le, hu_opt]
    have h2 := real_inner_le_norm (c_hat - u) (w - w0)
    set θ := InnerProductGeometry.angle c_hat u with hθ_def
    have hθ_nn : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
    have hθ_le : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    have h_sub_ang : ‖c_hat - u‖ ≤ θ := by
      have hsq : ‖c_hat - u‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
        rw [norm_sub_pow_two_real, hc_hat_norm, hu_norm,
          InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hc_hat_norm hu_norm]
        have h := Real.cos_two_mul' (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h
        rw [show Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 by linarith]; ring
      have hsn : 0 ≤ Real.sin (θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hrt := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
      linarith [Real.sin_le (by linarith : 0 ≤ θ / 2)]
    have h3 : ‖c_hat - u‖ ≤ ε := by
      rw [hθ_def, InnerProductGeometry.angle_smul_left_of_pos c u (inv_pos.mpr hc_pos)]
        at h_sub_ang
      linarith [h_sub_ang, hu_ang, hang]
    have hmul := mul_le_mul h3 (norm_sub_le_maxVertexDiam hP hw_vert hw0_vert) (norm_nonneg _) hε
    change ⟪c, w - w0⟫_ℝ ≤ maxVertexDiam hP * ε * ‖c‖; nlinarith [hc_pos.le]

private lemma measurable_angularDistToCone_normalConeVertex
    (hP : IsIrredundantCompactPolytope P) {v : Vec n} (hv : v ∈ hP.vertices) :
    Measurable (fun c : Vec n ↦ angularDistToCone c (normalConeVertex P.carrier v)) := by
  refine measurable_of_Iio fun r ↦ ?_
  change MeasurableSet {c : Vec n | angularDistToCone c (normalConeVertex P.carrier v) < r}
  have h_open : IsOpen {c : Vec n |
      c ≠ 0 ∧ angularDistToCone c (normalConeVertex P.carrier v) < r} := by
    rw [isOpen_iff_mem_nhds]; rintro c ⟨hc0, hlt⟩
    obtain ⟨u₀, hu₀_cone, hu₀_norm, hu₀_ang⟩ :=
      exists_unit_mem_normalConeVertex_angle_le hP hv hc0
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
    have hcont : ContinuousAt (fun y : Vec n ↦ InnerProductGeometry.angle y u₀) c := by
      simp only [InnerProductGeometry.angle]
      exact Real.continuous_arccos.continuousAt.comp
        ((continuous_id.inner continuous_const).continuousAt.div
          (continuous_norm.mul continuous_const).continuousAt
          (mul_ne_zero (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hu₀_ne)))
    filter_upwards [hcont.eventually_lt continuousAt_const (lt_of_le_of_lt hu₀_ang hlt),
      isOpen_ne.mem_nhds hc0] with y hy_lt hy0
    exact ⟨hy0, lt_of_le_of_lt (angularDistToCone_le_angle hu₀_cone hu₀_ne) hy_lt⟩
  by_cases h0 : angularDistToCone (0 : Vec n) (normalConeVertex P.carrier v) < r
  · have hs : {c : Vec n | angularDistToCone c (normalConeVertex P.carrier v) < r} =
        {c | c ≠ 0 ∧ angularDistToCone c (normalConeVertex P.carrier v) < r} ∪ {0} := by
      ext c; by_cases hc : c = 0 <;> simp [hc, h0]
    rw [hs]; exact h_open.measurableSet.union (measurableSet_singleton 0)
  · have hs : {c : Vec n | angularDistToCone c (normalConeVertex P.carrier v) < r} =
        {c | c ≠ 0 ∧ angularDistToCone c (normalConeVertex P.carrier v) < r} := by
      ext c; by_cases hc : c = 0 <;> simp [hc, h0]
    rw [hs]; exact h_open.measurableSet

private lemma measurableSet_candidateVertexSubset_eq (hP : IsIrredundantCompactPolytope P)
    {wStar : Vec n → Vec n} (hwStar : IsOptimalVertexSelector P.carrier wStar)
    (hwStar_meas : Measurable wStar) (P_DM : Mat n d) (ε : ℝ) (W : NonemptyVertexSubset hP) :
    MeasurableSet {x : Vec d | candidateVertexSubset hP P_DM ε x hwStar = W} := by
  have hL := measurable_toEuclideanLin P_DM
  have h_mem : ∀ v ∈ hP.vertices,
      MeasurableSet {x : Vec d | v ∈ candidateSet hP wStar P_DM ε x} := fun v hv ↦ by
    have heq : {x : Vec d | v ∈ candidateSet hP wStar P_DM ε x} =
        {x | wStar (P_DM.toEuclideanLin x) = v} ∪ ({x | P_DM.toEuclideanLin x ≠ 0} ∩
          {x : Vec d | 0 < ε} ∩
          {x | angularDistToCone (P_DM.toEuclideanLin x) (normalConeVertex P.carrier v) ≤ ε} ∩
          ⋃ u ∈ hP.vertices, {x : Vec d | v ∈ neighborVertices hP u} ∩
            {x | wStar (P_DM.toEuclideanLin x) = u}) := by
      ext x; simp only [mem_ofPred_eq, mem_candidateSet_iff hP, mem_union, mem_inter_iff,
        mem_iUnion, exists_prop]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun ⟨hc0, hε, hnv, hang⟩ ↦
          Or.inr ⟨⟨⟨hc0, hε⟩, hang⟩, wStar (P_DM.toEuclideanLin x),
            wStar_mem_vertices hP hwStar _, hnv, rfl⟩,
        fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) fun ⟨⟨⟨hc0, hε⟩, hang⟩, u, _, hnv, he⟩ ↦
          Or.inr ⟨hc0, hε, he ▸ hnv, hang⟩⟩
    rw [heq]; refine ((measurableSet_singleton v).preimage (hwStar_meas.comp hL)).union
      (((((measurableSet_singleton 0).compl.preimage hL).inter
        (by by_cases h : 0 < ε <;> simp [h] : MeasurableSet {x : Vec d | 0 < ε})).inter
        ((measurableSet_Iic : MeasurableSet (Iic ε)).preimage
          ((measurable_angularDistToCone_normalConeVertex hP hv).comp hL))).inter
        (Finset.measurableSet_biUnion _ fun u _ ↦
          (by by_cases h : v ∈ neighborVertices hP u <;> simp [h] :
            MeasurableSet {x : Vec d | v ∈ neighborVertices hP u}).inter
            ((measurableSet_singleton u).preimage (hwStar_meas.comp hL))))
  have hset : {x : Vec d | candidateVertexSubset hP P_DM ε x hwStar = W} =
      (⋂ v ∈ W.carrier, {x | v ∈ candidateSet hP wStar P_DM ε x}) ∩
      (⋂ v ∈ hP.vertices, {x : Vec d | v ∈ W.carrier} ∪
        {x | v ∈ candidateSet hP wStar P_DM ε x}ᶜ) := by
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    refine ⟨fun hW ↦ ⟨fun v hv ↦ by
      have hcar : candidateSet hP wStar P_DM ε x = W.carrier :=
        congrArg NonemptyVertexSubset.carrier hW
      rwa [hcar], fun v _ ↦ (em (v ∈ W.carrier)).imp_right fun hvW hc ↦ by
        have hcar : candidateSet hP wStar P_DM ε x = W.carrier :=
          congrArg NonemptyVertexSubset.carrier hW
        exact hvW (hcar ▸ hc)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    ext1; ext v
    exact ⟨fun hvc ↦ (h2 v (candidateSet_subset_vertices hP P_DM ε x hwStar hvc)).elim
      id fun hnc ↦ False.elim (hnc hvc), h1 v⟩
  rw [hset]
  exact (Finset.measurableSet_biInter _ fun v hv ↦ h_mem v (W.subset_vertices hv)).inter
    (Finset.measurableSet_biInter _ fun v hv ↦
      (by by_cases h : v ∈ W.carrier <;> simp [h] :
        MeasurableSet {x : Vec d | v ∈ W.carrier}).union (h_mem v hv).compl)

private lemma measurable_comp_candidateVertexSubset {β : Type*} [MeasurableSpace β]
    (hP : IsIrredundantCompactPolytope P) {wStar : Vec n → Vec n}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (hwStar_meas : Measurable wStar)
    (P_DM : Mat n d) (ε : ℝ) (F : NonemptyVertexSubset hP → β) :
    Measurable (fun x ↦ F (candidateVertexSubset hP P_DM ε x hwStar)) := fun s _ ↦ by
  have hpre : (fun x ↦ F (candidateVertexSubset hP P_DM ε x hwStar)) ⁻¹' s =
      ⋃ W : NonemptyVertexSubset hP,
        {x | candidateVertexSubset hP P_DM ε x hwStar = W} ∩ {x : Vec d | F W ∈ s} := by
    ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨_, rfl, hx⟩, fun ⟨_, hW, hx⟩ ↦ hW ▸ hx⟩
  rw [hpre]; exact MeasurableSet.iUnion fun W ↦
    (measurableSet_candidateVertexSubset_eq hP hwStar hwStar_meas P_DM ε W).inter
      (by by_cases h : F W ∈ s <;> simp [h])

private lemma measurable_decisionDefense_prod (hP : IsIrredundantCompactPolytope P)
    {wStar : Vec n → Vec n} (hwStar : IsOptimalVertexSelector P.carrier wStar)
    (hwStar_meas : Measurable wStar) (P_DM : Mat n d) (ε : ℝ) :
    Measurable (fun p : CacheSpace hP × Vec d ↦ decisionDefense hP P_DM ε p.2 hwStar p.1) :=
  fun s hs ↦ by
  have hpre : (fun p : CacheSpace hP × Vec d ↦
        decisionDefense hP P_DM ε p.2 hwStar p.1) ⁻¹' s = ⋃ W : NonemptyVertexSubset hP,
      {ω : CacheSpace hP | (ω W).1 ∈ s} ×ˢ
        {x : Vec d | candidateVertexSubset hP P_DM ε x hwStar = W} := by
    ext ⟨ω, x⟩; simp only [mem_preimage, decisionDefense_def, mem_iUnion, mem_prod, mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨_, hω, hW⟩ ↦ hW ▸ hω⟩
  rw [hpre]; exact MeasurableSet.iUnion fun W ↦
    ((measurable_subtype_coe.comp (measurable_pi_apply W)) hs).prod
      (measurableSet_candidateVertexSubset_eq hP hwStar hwStar_meas P_DM ε W)

/-- **Regret bound (`prop:DM-regret`)**: for every cache realization `ω` and every test
distribution `Q` with $\mathbb{E}_{x \sim Q}[\|P^{DM} x\|] < +\infty$, the expected regret of
the cached decision-perturbation scheme is at most
$L_e \epsilon \mathbb{E}_{x \sim Q}[\|P^{DM} x\|]$. -/
theorem prop_DM_regret (hP : IsIrredundantCompactPolytope P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (hwStar_meas : Measurable wStar)
    (P_DM : Matrix (Fin n) (Fin d) ℝ) {ε : ℝ} (hε : 0 ≤ ε) (ω : CacheSpace hP)
    (Q : Measure (EuclideanSpace ℝ (Fin d)))
    (hQ : Integrable (fun x ↦ ‖P_DM.toEuclideanLin x‖) Q) :
    ∫ x, regret P_DM wStar (decisionDefense hP P_DM ε x hwStar ω) x ∂Q ≤
      maxVertexDiam hP * ε * ∫ x, ‖P_DM.toEuclideanLin x‖ ∂Q := by
  have hω : Measurable (fun _ : Vec d ↦ ω) := measurable_const
  have hw := (measurable_decisionDefense_prod hP hwStar hwStar_meas P_DM ε).comp
    (hω.prodMk measurable_id)
  have hreg : Measurable (fun x ↦ regret P_DM wStar (decisionDefense hP P_DM ε x hwStar ω) x) :=
    continuous_inner.measurable.comp ((measurable_toEuclideanLin P_DM).prodMk
      (hw.sub (hwStar_meas.comp (measurable_toEuclideanLin P_DM))))
  have h_int :
      Integrable (fun x ↦ regret P_DM wStar (decisionDefense hP P_DM ε x hwStar ω) x) Q :=
    (hQ.const_mul (maxVertexDiam hP * ε)).mono' hreg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (regret_nonneg_of_mem_carrier hwStar P_DM
          (hP.vertices_subset_carrier (decisionDefense_mem_vertices hP P_DM ε x hwStar ω)) x)]
        exact regret_decisionDefense_le hP hwStar P_DM hε ω x)
  simpa [integral_const_mul] using integral_mono h_int (hQ.const_mul (maxVertexDiam hP * ε))
    (fun x ↦ regret_decisionDefense_le hP hwStar P_DM hε ω x)

end RegretBound

/-! ### Boundary margin and security theorem (`thm:DM-def-BS`) -/

section SecurityLowerBound

variable {n m d : ℕ} {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
  (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (c : EuclideanSpace ℝ (Fin n))

/-- Boundary angular margin $\phi, \psi$ of `c` inside the normal cone of $w^\star(c)$
(`sec/defender.tex:55`): `0` at ties (when another vertex of `P` is also optimal), and otherwise
the minimum angular distance from `c` to the neighboring cones $N_V(w^\star(c))$. -/
noncomputable def coneBoundaryMargin : ℝ :=
  sInf {θ : ℝ | (∃ v ∈ hP.vertices, v ≠ wStar c ∧ v ∈ optSet P.carrier c ∧ θ = 0) ∨
    (∃ v ∈ neighborVertices hP (wStar c), θ = angularDistToCone c (normalConeVertex P.carrier v))}

theorem coneBoundaryMargin_def : coneBoundaryMargin hP wStar c = sInf {θ : ℝ |
    (∃ v ∈ hP.vertices, v ≠ wStar c ∧ v ∈ optSet P.carrier c ∧ θ = 0) ∨
    (∃ v ∈ neighborVertices hP (wStar c),
      θ = angularDistToCone c (normalConeVertex P.carrier v))} := (rfl)

theorem coneBoundaryMargin_nonneg : 0 ≤ coneBoundaryMargin hP wStar c := by
  rw [coneBoundaryMargin_def]; apply Real.sInf_nonneg
  rintro θ (⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩); exacts [le_rfl, angularDistToCone_nonneg _ _]

theorem coneBoundaryMargin_eq_zero_of_tie {c : EuclideanSpace ℝ (Fin n)}
    (htie : ∃ v ∈ hP.vertices, v ≠ wStar c ∧ v ∈ optSet P.carrier c) :
    coneBoundaryMargin hP wStar c = 0 := by
  refine le_antisymm ?_ (coneBoundaryMargin_nonneg hP wStar c)
  obtain ⟨v, hv, hne, hopt⟩ := htie; rw [coneBoundaryMargin_def]
  refine csInf_le ⟨0, ?_⟩ (Or.inl ⟨v, hv, hne, hopt, rfl⟩)
  rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩); exacts [le_rfl, angularDistToCone_nonneg _ _]

theorem coneBoundaryMargin_eq_sInf_of_mem_interior
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) {c : EuclideanSpace ℝ (Fin n)}
    (hc : c ∈ interior (normalConeVertex P.carrier (wStar c))) :
    coneBoundaryMargin hP wStar c = sInf {θ : ℝ | ∃ v ∈ neighborVertices hP (wStar c),
      θ = angularDistToCone c (normalConeVertex P.carrier v)} := by
  have hopt := (mem_interior_normalConeVertex_iff hP (wStar_mem_vertices hP hwStar c)).mp hc
  rw [coneBoundaryMargin_def]; congr 1; ext θ; simp only [mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun ⟨_, _, hne, hm, _⟩ ↦
    False.elim (hne (mem_singleton_iff.mp (hopt ▸ hm)))) id, Or.inr⟩

private lemma mem_interior_normalConeVertex_of_no_tie {wStar : Vec n → Vec n}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) {c : Vec n}
    (hnt : ¬ ∃ v ∈ hP.vertices, v ≠ wStar c ∧ v ∈ optSet P.carrier c) :
    c ∈ interior (normalConeVertex P.carrier (wStar c)) := by
  rw [mem_interior_normalConeVertex_iff hP (wStar_mem_vertices hP hwStar c)]
  have hface : Convex.IsFace P.carrier (optSet P.carrier c) := by
    rw [optSet_def]; exact Convex.isFace_supportFaceSet P.carrier (-c)
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (wStar_mem_optSet hwStar c))
  rw [hface.eq_convexHull_extremePoints hP.isPolytope]
  refine convexHull_min (fun v ⟨hv_ext, hv_opt⟩ ↦ ?_) (convex_singleton _)
  by_contra hne; exact hnt ⟨v, hP.mem_vertices_iff.mpr hv_ext, hne, hv_opt⟩

theorem coneBoundaryMargin_le_angularDistToCone {c v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ neighborVertices hP (wStar c)) :
    coneBoundaryMargin hP wStar c ≤ angularDistToCone c (normalConeVertex P.carrier v) := by
  rw [coneBoundaryMargin_def]; refine csInf_le ⟨0, ?_⟩ (Or.inr ⟨v, hv, rfl⟩)
  rintro _ (⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩); exacts [le_rfl, angularDistToCone_nonneg _ _]

theorem coneBoundaryMargin_lt_pi_div_two (hn2 : 2 ≤ n)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) {c : EuclideanSpace ℝ (Fin n)}
    (hc0 : c ≠ 0) : coneBoundaryMargin hP wStar c < Real.pi / 2 := by
  have hw0 := wStar_mem_vertices hP hwStar c
  obtain ⟨b, hb_fr, hb0, hb_ang⟩ :=
    exists_frontier_normalConeVertex_angle_lt_pi_div_two hP hn2 hw0
      (mem_normalConeVertex_iff.mpr (wStar_mem_optSet hwStar c)) hc0
  have hb_cone : b ∈ normalConeVertex P.carrier (wStar c) :=
    (normalConeVertex_isClosed P.carrier (wStar c)).closure_eq ▸ frontier_subset_closure hb_fr
  have hb_nint : b ∉ interior (normalConeVertex P.carrier (wStar c)) := fun hmem ↦ by
    rw [frontier_eq_closure_inter_closure] at hb_fr
    obtain ⟨_, hy1, hy2⟩ := (mem_closure_iff_nhds.mp hb_fr.2) _ (isOpen_interior.mem_nhds hmem)
    exact hy2 (interior_subset hy1)
  obtain ⟨v, hv, hbv⟩ :=
    frontier_normalConeVertex_subset_biUnion_neighborVertices hP hw0 hb_cone hb_nint
  exact (coneBoundaryMargin_le_angularDistToCone hP wStar hv).trans_lt
    ((angularDistToCone_le_angle hbv hb0).trans_lt hb_ang)

private lemma coneBoundaryMargin_le_pi_div_two (hn2 : 2 ≤ n) {wStar : Vec n → Vec n}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (c : Vec n) :
    coneBoundaryMargin hP wStar c ≤ Real.pi / 2 := by
  by_cases hc0 : c = 0
  · obtain ⟨v, hv, hne⟩ := exists_ne_vertex hP (by omega) (wStar c)
    rw [coneBoundaryMargin_eq_zero_of_tie hP wStar
      ⟨v, hv, hne, by simp [hc0, hP.vertices_subset_carrier hv]⟩]; exact Real.pi_div_two_pos.le
  · exact (coneBoundaryMargin_lt_pi_div_two hP hn2 hwStar hc0).le

private lemma margin_le_angle_exit {wStar : Vec n → Vec n}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) {c b : Vec n}
    (hc0 : c ≠ 0) (hb0 : b ≠ 0) (hc_int : c ∈ interior (normalConeVertex P.carrier (wStar c)))
    (hb_nint : b ∉ interior (normalConeVertex P.carrier (wStar c)))
    (hpi : InnerProductGeometry.angle c b < Real.pi) :
    ∃ t ∈ Ioc (0 : ℝ) 1,
      (∀ s ∈ Ico (0 : ℝ) t,
        (1 - s) • c + s • b ∈ interior (normalConeVertex P.carrier (wStar c))) ∧
      ((1 - t) • c + t • b ≠ 0) ∧ ((1 - t) • c + t • b ∈ Submodule.span ℝ≥0 {c, b}) ∧
      coneBoundaryMargin hP wStar c ≤ InnerProductGeometry.angle c ((1 - t) • c + t • b) := by
  have hw := wStar_mem_vertices hP hwStar c
  let γ : ℝ → Vec n := fun s ↦ (1 - s) • c + s • b
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_ne0 : ∀ s ∈ Icc (0 : ℝ) 1, γ s ≠ 0 := fun s ⟨hs0, hs1⟩ h0 ↦ by
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp only [γ, sub_zero, zero_smul, one_smul, add_zero] at h0; exact hc0 h0
    rcases eq_or_lt_of_le hs1 with rfl | hs_lt1
    · simp only [γ, sub_self, zero_smul, one_smul, zero_add] at h0; exact hb0 h0
    have hneg : b = -((1 - s) / s) • c := by
      have h1 : s • b = -((1 - s) • c) := eq_neg_of_add_eq_zero_right h0
      calc b = s⁻¹ • (s • b) := by rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
        _ = -((1 - s) / s) • c := by rw [h1, ← neg_smul, smul_smul]; ring_nf
    linarith [InnerProductGeometry.angle_eq_pi_iff.mpr
      ⟨hc0, -((1 - s) / s), neg_lt_zero.mpr (div_pos (sub_pos.mpr hs_lt1) hs_pos), hneg⟩]
  let S : Set ℝ := {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ γ s ∈ normalConeVertex P.carrier (wStar c)}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter ((normalConeVertex_isClosed _ _).preimage hγ_cont)
  have hS_bdd : BddAbove S := ⟨1, fun _ hs ↦ hs.1.2⟩
  let t := sSup S; have htS : t ∈ S := hS_closed.csSup_mem
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using interior_subset hc_int⟩ hS_bdd
  have ht1 : t ≤ 1 := (mem_Icc.mp htS.1).2
  have h_step : ∀ r ∈ Ico (0 : ℝ) 1, γ r ∈ interior (normalConeVertex P.carrier (wStar c)) →
      ∃ s ∈ Ioc r 1, s ∈ S := fun r ⟨hr0, hr1⟩ hr_int ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((hγ_cont.continuousAt (x := r)).eventually (isOpen_interior.mem_nhds hr_int))
    have hlt1 : min 1 (r + δ / 2) ≤ 1 := min_le_left _ _
    have hgt : r < min 1 (r + δ / 2) := lt_min hr1 (by linarith)
    refine ⟨min 1 (r + δ / 2), ⟨hgt, hlt1⟩, ⟨by linarith, hlt1⟩, interior_subset (hδ ?_)⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [min_le_right 1 (r + δ / 2)]
  obtain ⟨s₀, ⟨hs₀_pos, _⟩, hs₀_mem⟩ := h_step 0 ⟨le_rfl, zero_lt_one⟩ (by simpa [γ] using hc_int)
  have ht_pos : 0 < t := lt_of_lt_of_le hs₀_pos (le_csSup hS_bdd hs₀_mem)
  have hu_nint : γ t ∉ interior (normalConeVertex P.carrier (wStar c)) := by
    rcases eq_or_lt_of_le ht1 with ht_eq | ht_lt1
    · simpa [γ, ht_eq] using hb_nint
    · intro hu_int
      obtain ⟨s₁, ⟨hs₁_gt, _⟩, hs₁_mem⟩ := h_step t ⟨ht_pos.le, ht_lt1⟩ hu_int
      exact not_lt_of_ge (le_csSup hS_bdd hs₁_mem) hs₁_gt
  obtain ⟨v, hv, huv⟩ :=
    frontier_normalConeVertex_subset_biUnion_neighborVertices hP hw htS.2 hu_nint
  refine ⟨t, ⟨ht_pos, ht1⟩, fun s ⟨hs0, hst⟩ ↦ ?_, hγ_ne0 t htS.1, ?_,
    (coneBoundaryMargin_le_angularDistToCone hP wStar hv).trans
      (angularDistToCone_le_angle huv (hγ_ne0 t htS.1))⟩
  · have hcomb := add_smul_mem_interior_normalConeVertex_of_mem_interior hP hw hc_int htS.2
      (sub_pos.mpr ((div_lt_one ht_pos).mpr hst)) (div_nonneg hs0 ht_pos.le)
    have heq : (1 - s / t) • c + (s / t) • γ t = γ s := by
      dsimp only [γ]; match_scalars <;> field_simp [ht_pos.ne']; ring
    rwa [heq] at hcomb
  · rw [Submodule.mem_span_pair]; refine ⟨(1 - t).toNNReal, t.toNNReal, ?_⟩
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (sub_nonneg.mpr ht1),
      Real.coe_toNNReal _ ht_pos.le]

private lemma margin_le_angle_of_no_tie {wStar : Vec n → Vec n}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) {a b : Vec n} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hnt : ¬ ∃ v ∈ hP.vertices, v ≠ wStar a ∧ v ∈ optSet P.carrier a)
    (hb_nint : b ∉ interior (normalConeVertex P.carrier (wStar a)))
    (hpi : InnerProductGeometry.angle a b < Real.pi) :
    coneBoundaryMargin hP wStar a ≤ InnerProductGeometry.angle a b := by
  obtain ⟨t, _, _, hu_ne, hu_span, hm⟩ := margin_le_angle_exit hP hwStar ha0 hb0
    (mem_interior_normalConeVertex_of_no_tie hP hwStar hnt) hb_nint hpi
  have hsplit := InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hu_ne hu_span
  linarith [InnerProductGeometry.angle_nonneg ((1 - t) • a + t • b) b]

/-- **Pointwise security lower bound (`thm:DM-def-BS`)**: when both costs are nonzero,
$\tilde{w} \in W^\star(P^a x)$, and $\tilde{w} \neq w^\star(P^{DM} x)$, the prediction loss is
at least $\psi(x) + \phi(x)$. -/
theorem thm_DM_def_BS_pointwise (hn2 : 2 ≤ n)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (ha0 : P_a.toEuclideanLin x ≠ 0) (hdm0 : P_DM.toEuclideanLin x ≠ 0)
    {w_tilde : EuclideanSpace ℝ (Fin n)}
    (hw_fit : w_tilde ∈ optSet P.carrier (P_a.toEuclideanLin x))
    (hw_ne : w_tilde ≠ wStar (P_DM.toEuclideanLin x)) :
    coneBoundaryMargin hP wStar (P_DM.toEuclideanLin x) +
      coneBoundaryMargin hP wStar (P_a.toEuclideanLin x) ≤ predLoss P_a P_DM x := by
  let c := P_DM.toEuclideanLin x; let c_a := P_a.toEuclideanLin x
  let w0 := wStar c; let w_a := wStar c_a
  rw [predLoss_def, extAngle_of_ne_zero_left ha0, InnerProductGeometry.angle_comm]
  change coneBoundaryMargin hP wStar c + coneBoundaryMargin hP wStar c_a ≤
    InnerProductGeometry.angle c c_a
  have hlt_pi_sum :
      coneBoundaryMargin hP wStar c + coneBoundaryMargin hP wStar c_a < Real.pi := by
    linarith [coneBoundaryMargin_lt_pi_div_two hP hn2 hwStar hdm0,
      coneBoundaryMargin_lt_pi_div_two hP hn2 hwStar ha0]
  by_cases hpi : InnerProductGeometry.angle c c_a = Real.pi; · linarith
  have hlt_pi := lt_of_le_of_ne (InnerProductGeometry.angle_le_pi c c_a) hpi
  have hw0_vert := wStar_mem_vertices hP hwStar c
  have hwa_vert := wStar_mem_vertices hP hwStar c_a
  by_cases htie_c : ∃ v ∈ hP.vertices, v ≠ w0 ∧ v ∈ optSet P.carrier c
  · rw [coneBoundaryMargin_eq_zero_of_tie hP wStar htie_c, zero_add]
    by_cases htie_a : ∃ v ∈ hP.vertices, v ≠ w_a ∧ v ∈ optSet P.carrier c_a
    · rw [coneBoundaryMargin_eq_zero_of_tie hP wStar htie_a]
      exact InnerProductGeometry.angle_nonneg _ _
    · have hca_int := mem_interior_normalConeVertex_of_no_tie hP hwStar htie_a
      have hwa_eq : w_tilde = w_a := mem_singleton_iff.mp
        (((mem_interior_normalConeVertex_iff hP hwa_vert).mp hca_int) ▸ hw_fit)
      have hc_nint : c ∉ interior (normalConeVertex P.carrier w_a) := fun hc_in ↦ by
        have hw0_opt := wStar_mem_optSet hwStar c
        rw [(mem_interior_normalConeVertex_iff hP hwa_vert).mp hc_in,
          mem_singleton_iff] at hw0_opt
        exact hw_ne (hwa_eq.trans hw0_opt.symm)
      rw [InnerProductGeometry.angle_comm]
      exact margin_le_angle_of_no_tie hP hwStar ha0 hdm0 htie_a hc_nint
        (by rwa [InnerProductGeometry.angle_comm])
  · have hc_int := mem_interior_normalConeVertex_of_no_tie hP hwStar htie_c
    have hca_nint : c_a ∉ interior (normalConeVertex P.carrier w0) := fun hca_in ↦ hw_ne
      (mem_singleton_iff.mp
        (((mem_interior_normalConeVertex_iff hP hw0_vert).mp hca_in) ▸ hw_fit))
    by_cases htie_a : ∃ v ∈ hP.vertices, v ≠ w_a ∧ v ∈ optSet P.carrier c_a
    · rw [coneBoundaryMargin_eq_zero_of_tie hP wStar htie_a, add_zero]
      exact margin_le_angle_of_no_tie hP hwStar hdm0 ha0 htie_c hca_nint hlt_pi
    · obtain ⟨t₁, ⟨_, ht₁_le⟩, hIco₁, hu₁_ne, hu₁_span, hm₁⟩ :=
        margin_le_angle_exit hP hwStar hdm0 ha0 hc_int hca_nint hlt_pi
      have hca_int := mem_interior_normalConeVertex_of_no_tie hP hwStar htie_a
      have hwa_eq : w_tilde = w_a := mem_singleton_iff.mp
        (((mem_interior_normalConeVertex_iff hP hwa_vert).mp hca_int) ▸ hw_fit)
      have hne_vert : w0 ≠ w_a := fun h ↦ hw_ne (hwa_eq.trans h.symm)
      have hc_nint : c ∉ interior (normalConeVertex P.carrier w_a) := fun hc_in ↦
        Set.disjoint_left.mp (disjoint_interior_normalConeVertex hP hw0_vert hwa_vert hne_vert)
          hc_int hc_in
      obtain ⟨s₁, ⟨hs₁_pos, _⟩, hIco₂, hu₂_ne, _, hm₂⟩ := margin_le_angle_exit hP hwStar
        ha0 hdm0 hca_int hc_nint (by rwa [InnerProductGeometry.angle_comm])
      let u₁ := (1 - t₁) • c + t₁ • c_a; let u₂ := (1 - s₁) • c_a + s₁ • c
      have ht_le : t₁ ≤ 1 - s₁ := by
        by_contra hlt; push Not at hlt; let tm : ℝ := (1 - s₁ + t₁) / 2
        have h1 := hIco₁ tm ⟨by dsimp only [tm]; linarith, by dsimp only [tm]; linarith⟩
        have h2 := hIco₂ (1 - tm) ⟨by dsimp only [tm]; linarith, by dsimp only [tm]; linarith⟩
        have heq : (1 - (1 - tm)) • c_a + (1 - tm) • c = (1 - tm) • c + tm • c_a := by
          match_scalars <;> ring
        exact Set.disjoint_left.mp
          (disjoint_interior_normalConeVertex hP hw0_vert hwa_vert hne_vert) h1 (heq ▸ h2)
      have h1mt₁_pos : 0 < 1 - t₁ := by linarith
      have hu₂_span : u₂ ∈ Submodule.span ℝ≥0 {u₁, c_a} := by
        rw [Submodule.mem_span_pair]
        refine ⟨(s₁ / (1 - t₁)).toNNReal, ((1 - s₁ - t₁) / (1 - t₁)).toNNReal, ?_⟩
        have hs1 : (s₁ / (1 - t₁)).toNNReal • u₁ = (s₁ / (1 - t₁)) • u₁ := by
          rw [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg hs₁_pos.le h1mt₁_pos.le)]
        have hs2 : ((1 - s₁ - t₁) / (1 - t₁)).toNNReal • c_a =
            ((1 - s₁ - t₁) / (1 - t₁)) • c_a := by
          rw [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (by linarith) h1mt₁_pos.le)]
        rw [hs1, hs2]; dsimp only [u₁, u₂]; simp only [smul_add, smul_smul]
        match_scalars <;> [field_simp [h1mt₁_pos.ne']; (field_simp [h1mt₁_pos.ne']; ring)]
      have hsplit₁ :=
        InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hu₁_ne hu₁_span
      have hsplit₂ :=
        InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hu₂_ne hu₂_span
      rw [InnerProductGeometry.angle_comm c_a u₂] at hm₂
      linarith [hm₁, hm₂, hsplit₁, hsplit₂, InnerProductGeometry.angle_nonneg u₁ u₂]

theorem thm_DM_def_BS_ge_eps (hn2 : 2 ≤ n)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ}
    (ha0 : P_a.toEuclideanLin x ≠ 0) (hdm0 : P_DM.toEuclideanLin x ≠ 0)
    {w_tilde : EuclideanSpace ℝ (Fin n)}
    (hw_fit : w_tilde ∈ optSet P.carrier (P_a.toEuclideanLin x))
    (hw_ne : w_tilde ≠ wStar (P_DM.toEuclideanLin x))
    (hφ : ε ≤ coneBoundaryMargin hP wStar (P_a.toEuclideanLin x)) : ε ≤ predLoss P_a P_DM x := by
  linarith [thm_DM_def_BS_pointwise hP hn2 hwStar P_a P_DM x ha0 hdm0 hw_fit hw_ne,
    coneBoundaryMargin_nonneg hP wStar (P_DM.toEuclideanLin x)]

/-- Set $\mathcal{E}$ of predicted cost vectors at which the cached decision-perturbation scheme
returns a vertex different from $w^\star(c)$ (`sec/defender.tex:53`). -/
noncomputable def perturbedCostSet
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (ε : ℝ) (ω : CacheSpace hP) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {c | decisionDefense hP (1 : Matrix (Fin n) (Fin n) ℝ) ε c hwStar ω ≠ wStar c}

theorem perturbedCostSet_def
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (ε : ℝ) (ω : CacheSpace hP) :
    perturbedCostSet hP hwStar ε ω =
      {c | decisionDefense hP (1 : Matrix (Fin n) (Fin n) ℝ) ε c hwStar ω ≠ wStar c} := (rfl)

@[simp, grind =]
theorem mem_perturbedCostSet_iff
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (P_DM : Matrix (Fin n) (Fin d) ℝ)
    (ε : ℝ) (ω : CacheSpace hP) (x : EuclideanSpace ℝ (Fin d)) :
    P_DM.toEuclideanLin x ∈ perturbedCostSet hP hwStar ε ω ↔
      decisionDefense hP P_DM ε x hwStar ω ≠ wStar (P_DM.toEuclideanLin x) := by
  have hcand : candidateVertexSubset hP (1 : Matrix (Fin n) (Fin n) ℝ) ε
      (P_DM.toEuclideanLin x) hwStar = candidateVertexSubset hP P_DM ε x hwStar := by
    ext1; ext w
    simp [candidateVertexSubset, mem_candidateSet_iff]
  rw [perturbedCostSet_def, Set.mem_ofPred_eq, decisionDefense_def, decisionDefense_def, hcand]

/-- Specialization of `thm_DM_def_BS_pointwise` directly to `decisionDefense` and
`P_DM.toEuclideanLin x ∈ perturbedCostSet hP hwStar ε ω` (`thm:DM-def-BS`,
`sec/defender.tex:55-59`). -/
theorem thm_DM_def_BS_pointwise_decisionDefense (hn2 : 2 ≤ n)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ) (ω : CacheSpace hP)
    (x : EuclideanSpace ℝ (Fin d))
    (ha0 : P_a.toEuclideanLin x ≠ 0) (hdm0 : P_DM.toEuclideanLin x ≠ 0)
    (hw_fit : decisionDefense hP P_DM ε x hwStar ω ∈ optSet P.carrier (P_a.toEuclideanLin x))
    (hE : P_DM.toEuclideanLin x ∈ perturbedCostSet hP hwStar ε ω) :
    coneBoundaryMargin hP wStar (P_DM.toEuclideanLin x) +
      coneBoundaryMargin hP wStar (P_a.toEuclideanLin x) ≤ predLoss P_a P_DM x :=
  thm_DM_def_BS_pointwise hP hn2 hwStar P_a P_DM x ha0 hdm0 hw_fit
    ((mem_perturbedCostSet_iff hP hwStar P_DM ε ω x).mp hE)

/-- Specialization of `thm_DM_def_BS_ge_eps` directly to `decisionDefense` and
`perturbedCostSet` (`thm:DM-def-BS`, `sec/defender.tex:59`). -/
theorem thm_DM_def_BS_ge_eps_decisionDefense (hn2 : 2 ≤ n)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ) (ω : CacheSpace hP)
    (x : EuclideanSpace ℝ (Fin d))
    (ha0 : P_a.toEuclideanLin x ≠ 0) (hdm0 : P_DM.toEuclideanLin x ≠ 0)
    (hw_fit : decisionDefense hP P_DM ε x hwStar ω ∈ optSet P.carrier (P_a.toEuclideanLin x))
    (hE : P_DM.toEuclideanLin x ∈ perturbedCostSet hP hwStar ε ω)
    (hφ : ε ≤ coneBoundaryMargin hP wStar (P_a.toEuclideanLin x)) :
    ε ≤ predLoss P_a P_DM x :=
  thm_DM_def_BS_ge_eps hP hn2 hwStar P_a P_DM x ha0 hdm0 hw_fit
    ((mem_perturbedCostSet_iff hP hwStar P_DM ε ω x).mp hE) hφ

/-- Sufficient fitting condition (`eq:fitting-condition`): for any vertex `w_tilde ∈ hP.vertices`,
if $(P^a x)^\top (\tilde{w} - w^\star(P^a x)) < \|P^a x\| \ell_e \sin(\phi(x))$, then
$\tilde{w} = w^\star(P^a x) \in W^\star(P^a x)$. -/
theorem thm_DM_def_BS_fitting_condition (hn2 : 2 ≤ n)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (P_a : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ha0 : P_a.toEuclideanLin x ≠ 0)
    {w_tilde : EuclideanSpace ℝ (Fin n)} (hw_vert : w_tilde ∈ hP.vertices)
    (hfit : ⟪P_a.toEuclideanLin x, w_tilde - wStar (P_a.toEuclideanLin x)⟫_ℝ <
      ‖P_a.toEuclideanLin x‖ * minVertexDist hP *
        Real.sin (coneBoundaryMargin hP wStar (P_a.toEuclideanLin x))) :
    w_tilde = wStar (P_a.toEuclideanLin x) ∧
      w_tilde ∈ optSet P.carrier (P_a.toEuclideanLin x) := by
  let c_a := P_a.toEuclideanLin x; let w_a := wStar c_a; let φ := coneBoundaryMargin hP wStar c_a
  have hwa_opt := wStar_mem_optSet hwStar c_a; have hwa_vert := wStar_mem_vertices hP hwStar c_a
  have hgap_nn : 0 ≤ ⟪c_a, w_tilde - w_a⟫_ℝ := by
    rw [inner_sub_right, sub_nonneg]
    exact ((mem_optSet_iff).mp hwa_opt).2 w_tilde (hP.vertices_subset_carrier hw_vert)
  have hsin_pos : 0 < Real.sin φ := by
    by_contra hle; push Not at hle
    have : ‖c_a‖ * minVertexDist hP * Real.sin φ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (norm_nonneg _) (minVertexDist_pos hP (by omega)).le) hle
    linarith
  have hφ_pos : 0 < φ := lt_of_le_of_ne (coneBoundaryMargin_nonneg hP wStar c_a) fun h0 ↦ by
    rw [← h0, Real.sin_zero] at hsin_pos; exact lt_irrefl 0 hsin_pos
  have hφ_lt := coneBoundaryMargin_lt_pi_div_two hP hn2 hwStar ha0
  have hnt : ¬ ∃ v ∈ hP.vertices, v ≠ w_a ∧ v ∈ optSet P.carrier c_a := fun htie ↦ by
    have h0 := coneBoundaryMargin_eq_zero_of_tie hP wStar htie; change φ = 0 at h0; linarith
  have hca_int := mem_interior_normalConeVertex_of_no_tie hP hwStar hnt
  have hca_opt := (mem_interior_normalConeVertex_iff hP hwa_vert).mp hca_int
  have hw_eq : w_tilde = w_a := by
    by_contra hne
    let d_vec := w_tilde - w_a; have hd0 : d_vec ≠ 0 := sub_ne_zero.mpr hne
    have hca_norm_pos := norm_pos_iff.mpr ha0; have hd_norm_pos := norm_pos_iff.mpr hd0
    have hd_ge := minVertexDist_le_norm_sub hP hw_vert hwa_vert hne
    have hgap_pos : 0 < ⟪c_a, d_vec⟫_ℝ := lt_of_le_of_ne hgap_nn fun heq ↦ hne <| by
      have hw_opt : w_tilde ∈ optSet P.carrier c_a := mem_optSet_iff.mpr
        ⟨hP.vertices_subset_carrier hw_vert, fun y hy ↦ by
          rw [inner_sub_right] at heq; linarith [((mem_optSet_iff).mp hwa_opt).2 y hy]⟩
      rwa [hca_opt, mem_singleton_iff] at hw_opt
    let u₀ : Vec n := ‖d_vec‖ ^ 2 • c_a - ⟪c_a, d_vec⟫_ℝ • d_vec
    by_cases hu₀0 : u₀ = 0
    · have hnorm_eq := congrArg norm (sub_eq_zero.mp hu₀0)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg hgap_pos.le] at hnorm_eq
      have hinner_eq : ⟪c_a, d_vec⟫_ℝ = ‖c_a‖ * ‖d_vec‖ :=
        (mul_right_cancel₀ hd_norm_pos.ne' (by nlinarith)).symm
      have hbound : ‖c_a‖ * minVertexDist hP * Real.sin φ ≤ ⟪c_a, d_vec⟫_ℝ := by
        rw [hinner_eq]; calc ‖c_a‖ * minVertexDist hP * Real.sin φ
            ≤ ‖c_a‖ * ‖d_vec‖ * Real.sin φ := by gcongr
          _ ≤ ‖c_a‖ * ‖d_vec‖ * 1 := by gcongr; exact Real.sin_le_one φ
          _ = ‖c_a‖ * ‖d_vec‖ := by ring
      linarith
    · have hu₀_orth : ⟪u₀, d_vec⟫_ℝ = 0 := by
        simp only [u₀, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
      have hu₀_nint : u₀ ∉ interior (normalConeVertex P.carrier w_a) := fun hu₀_in ↦ by
        have hopt := (mem_interior_normalConeVertex_iff hP hwa_vert).mp hu₀_in
        have hopt_mem : w_a ∈ optSet P.carrier u₀ := by rw [hopt]; exact mem_singleton w_a
        have hw_opt : w_tilde ∈ optSet P.carrier u₀ := mem_optSet_iff.mpr
          ⟨hP.vertices_subset_carrier hw_vert, fun y hy ↦ by
            rw [inner_sub_right] at hu₀_orth; linarith [((mem_optSet_iff).mp hopt_mem).2 y hy]⟩
        rw [hopt, mem_singleton_iff] at hw_opt; exact hne hw_opt
      have hc_span : c_a ∈ Submodule.span ℝ≥0 {d_vec, u₀} := by
        rw [Submodule.mem_span_pair]
        refine ⟨(⟪c_a, d_vec⟫_ℝ / ‖d_vec‖ ^ 2).toNNReal, ((‖d_vec‖ ^ 2)⁻¹).toNNReal, ?_⟩
        dsimp only [u₀]; simp only [NNReal.smul_def, smul_sub, smul_smul,
          Real.coe_toNNReal _ (div_nonneg hgap_pos.le (sq_nonneg _)),
          Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg _))]
        match_scalars <;> field_simp [pow_ne_zero 2 hd_norm_pos.ne'] <;> ring
      have hsplit := InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span ha0 hc_span
      have hpi2 : InnerProductGeometry.angle d_vec u₀ = Real.pi / 2 :=
        (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two d_vec u₀).mp
          (by rw [real_inner_comm]; exact hu₀_orth)
      have hang_eq : InnerProductGeometry.angle c_a u₀ =
          Real.pi / 2 - InnerProductGeometry.angle c_a d_vec := by
        rw [InnerProductGeometry.angle_comm c_a d_vec]; linarith
      obtain ⟨t, _, _, hb0, hb_span, hφ_le_b⟩ := margin_le_angle_exit hP hwStar ha0 hu₀0
        hca_int hu₀_nint (by linarith [Real.pi_pos, InnerProductGeometry.angle_nonneg c_a d_vec])
      have hφ_le : φ ≤ Real.pi / 2 - InnerProductGeometry.angle c_a d_vec := by
        have h2 := InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hb0 hb_span
        linarith [InnerProductGeometry.angle_nonneg ((1 - t) • c_a + t • u₀) u₀]
      have hsin_le : Real.sin φ ≤ Real.cos (InnerProductGeometry.angle c_a d_vec) := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos, hφ_pos], hφ_lt.le⟩
          ⟨by linarith [Real.pi_pos, hφ_pos, hφ_le],
            by linarith [InnerProductGeometry.angle_nonneg c_a d_vec]⟩ hφ_le
      rw [InnerProductGeometry.cos_angle] at hsin_le
      have hmul_le : ‖c_a‖ * ‖d_vec‖ * Real.sin φ ≤ ⟪c_a, d_vec⟫_ℝ := by
        rw [mul_comm (‖c_a‖ * ‖d_vec‖)]
        exact (le_div_iff₀ (mul_pos hca_norm_pos hd_norm_pos)).mp hsin_le
      have : ‖c_a‖ * minVertexDist hP * Real.sin φ ≤ ‖c_a‖ * ‖d_vec‖ * Real.sin φ := by gcongr
      linarith
  exact ⟨hw_eq, hw_eq ▸ hwa_opt⟩

theorem thm_DM_def_BS_fitting_condition_decisionDefense (hn2 : 2 ≤ n)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (P_a P_DM : Matrix (Fin n) (Fin d) ℝ)
    (ε : ℝ) (ω : CacheSpace hP) (x : EuclideanSpace ℝ (Fin d)) (ha0 : P_a.toEuclideanLin x ≠ 0)
    (hfit : ⟪P_a.toEuclideanLin x,
        decisionDefense hP P_DM ε x hwStar ω - wStar (P_a.toEuclideanLin x)⟫_ℝ <
      ‖P_a.toEuclideanLin x‖ * minVertexDist hP *
        Real.sin (coneBoundaryMargin hP wStar (P_a.toEuclideanLin x))) :
    decisionDefense hP P_DM ε x hwStar ω = wStar (P_a.toEuclideanLin x) ∧
      decisionDefense hP P_DM ε x hwStar ω ∈ optSet P.carrier (P_a.toEuclideanLin x) :=
  thm_DM_def_BS_fitting_condition hP hn2 hwStar P_a x ha0
    (decisionDefense_mem_vertices hP P_DM ε x hwStar ω) hfit

variable (P_DM : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin d)))

/-- Expected prediction-loss lower bound $B_\epsilon(Q) =
\mathbb{E}_{x \sim Q}[\psi(x)(1 - 1/|\mathcal{W}_\epsilon(x)|)]$ (`thm:DM-def-BS`). -/
noncomputable def defenseLowerBound : ℝ :=
  ∫ x, coneBoundaryMargin hP wStar (P_DM.toEuclideanLin x) *
    (1 - ((candidateSet hP wStar P_DM ε x).card : ℝ)⁻¹) ∂Q

theorem defenseLowerBound_def : defenseLowerBound hP wStar P_DM ε Q =
    ∫ x, coneBoundaryMargin hP wStar (P_DM.toEuclideanLin x) *
      (1 - ((candidateSet hP wStar P_DM ε x).card : ℝ)⁻¹) ∂Q := (rfl)

private lemma one_sub_inv_card_nonneg (x : Vec d) :
    0 ≤ 1 - ((candidateSet hP wStar P_DM ε x).card : ℝ)⁻¹ := by
  have hge1 : (1 : ℝ) ≤ (candidateSet hP wStar P_DM ε x).card := by
    exact_mod_cast (candidateSet_nonempty hP wStar P_DM ε x).card_pos
  linarith [inv_le_one_of_one_le₀ hge1]

theorem defenseLowerBound_nonneg : 0 ≤ defenseLowerBound hP wStar P_DM ε Q :=
  integral_nonneg fun x ↦ mul_nonneg (coneBoundaryMargin_nonneg hP wStar _)
    (one_sub_inv_card_nonneg hP wStar P_DM ε x)

private lemma measurable_coneBoundaryMargin (hn2 : 2 ≤ n) {wStar : Vec n → Vec n}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (hwStar_meas : Measurable wStar) :
    Measurable (coneBoundaryMargin hP wStar) := by
  refine measurable_of_Iio fun r ↦ ?_
  change MeasurableSet {c : Vec n | coneBoundaryMargin hP wStar c < r}
  let tie : Vec n → Set (Vec n) := fun u ↦ {c | ∃ v ∈ hP.vertices, v ≠ u ∧ v ∈ optSet P.carrier c}
  have htie_meas : ∀ u, MeasurableSet (tie u) := fun u ↦ by
    have heq : tie u = ⋃ v ∈ hP.vertices, {c : Vec n | v ≠ u} ∩ normalConeVertex P.carrier v := by
      ext c; simp only [tie, mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop,
        mem_normalConeVertex_iff]
    rw [heq]; exact Finset.measurableSet_biUnion _ fun v _ ↦
      (by by_cases h : v ≠ u <;> simp [h] : MeasurableSet {c : Vec n | v ≠ u}).inter
        (normalConeVertex_isClosed _ _).measurableSet
  have hsInf_meas : ∀ u ∈ hP.vertices, MeasurableSet {c : Vec n |
      sInf {θ : ℝ | ∃ v ∈ neighborVertices hP u,
        θ = angularDistToCone c (normalConeVertex P.carrier v)} < r} := fun u hu ↦ by
    have hs : {c : Vec n | sInf {θ : ℝ | ∃ v ∈ neighborVertices hP u,
          θ = angularDistToCone c (normalConeVertex P.carrier v)} < r} =
        ⋃ v ∈ neighborVertices hP u,
          {c | angularDistToCone c (normalConeVertex P.carrier v) < r} := by
      ext c; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      have hne : {θ : ℝ | ∃ v ∈ neighborVertices hP u,
          θ = angularDistToCone c (normalConeVertex P.carrier v)}.Nonempty :=
        let ⟨v₀, hv₀⟩ := neighborVertices_nonempty hP (by omega) hu; ⟨_, v₀, hv₀, rfl⟩
      have hbdd : BddBelow {θ : ℝ | ∃ v ∈ neighborVertices hP u,
          θ = angularDistToCone c (normalConeVertex P.carrier v)} :=
        ⟨0, by rintro _ ⟨_, _, rfl⟩; exact angularDistToCone_nonneg _ _⟩
      rw [csInf_lt_iff hbdd hne]
      exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hlt⟩ ↦ ⟨v, hv, hlt⟩, fun ⟨v, hv, hlt⟩ ↦ ⟨_, ⟨v, hv, rfl⟩, hlt⟩⟩
    rw [hs]; exact Finset.measurableSet_biUnion _ fun v hv ↦
      (measurable_angularDistToCone_normalConeVertex hP
        ((mem_neighborVertices_iff hP).mp hv).1) measurableSet_Iio
  have hset : {c : Vec n | coneBoundaryMargin hP wStar c < r} =
      ⋃ u ∈ hP.vertices, {c | wStar c = u} ∩
        ((tie u ∩ {c : Vec n | (0 : ℝ) < r}) ∪ ((tie u)ᶜ ∩
          {c | sInf {θ : ℝ | ∃ v ∈ neighborVertices hP u,
            θ = angularDistToCone c (normalConeVertex P.carrier v)} < r})) := by
    ext c; simp only [tie, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_union, mem_compl_iff,
      exists_prop]
    refine ⟨fun hlt ↦ ⟨wStar c, wStar_mem_vertices hP hwStar c, rfl, ?_⟩, ?_⟩
    · by_cases htie : ∃ v ∈ hP.vertices, v ≠ wStar c ∧ v ∈ optSet P.carrier c
      · exact Or.inl ⟨htie, by rwa [coneBoundaryMargin_eq_zero_of_tie hP wStar htie] at hlt⟩
      · exact Or.inr ⟨htie, by rwa [coneBoundaryMargin_eq_sInf_of_mem_interior hP hwStar
          (mem_interior_normalConeVertex_of_no_tie hP hwStar htie)] at hlt⟩
    · rintro ⟨u, _, rfl, (⟨htie, _⟩ | ⟨hnt, _⟩)⟩
      · rwa [coneBoundaryMargin_eq_zero_of_tie hP wStar htie]
      · rwa [coneBoundaryMargin_eq_sInf_of_mem_interior hP hwStar
          (mem_interior_normalConeVertex_of_no_tie hP hwStar hnt)]
  rw [hset]; refine Finset.measurableSet_biUnion _ fun u hu ↦
    ((measurableSet_singleton u).preimage hwStar_meas).inter
      (((htie_meas u).inter (by by_cases hr : (0 : ℝ) < r <;> simp [hr] :
        MeasurableSet {c : Vec n | (0 : ℝ) < r})).union
        ((htie_meas u).compl.inter (hsInf_meas u hu)))

private lemma integrable_defenseLowerBound_integrand (hn2 : 2 ≤ n) {wStar : Vec n → Vec n}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (hwStar_meas : Measurable wStar)
    [IsFiniteMeasure Q] :
    Integrable (fun x ↦ coneBoundaryMargin hP wStar (P_DM.toEuclideanLin x) *
      (1 - ((candidateSet hP wStar P_DM ε x).card : ℝ)⁻¹)) Q := by
  have hm := (measurable_coneBoundaryMargin hP hn2 hwStar hwStar_meas).comp
    (measurable_toEuclideanLin P_DM)
  have hc := measurable_comp_candidateVertexSubset hP hwStar hwStar_meas P_DM ε
    (fun W ↦ 1 - (W.carrier.card : ℝ)⁻¹)
  refine Integrable.of_bound (hm.mul hc).aestronglyMeasurable (Real.pi / 2)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1 := coneBoundaryMargin_nonneg hP wStar (P_DM.toEuclideanLin x)
  have h2 := one_sub_inv_card_nonneg hP wStar P_DM ε x
  have h3 : 1 - ((candidateSet hP wStar P_DM ε x).card : ℝ)⁻¹ ≤ 1 := by
    have : 0 ≤ ((candidateSet hP wStar P_DM ε x).card : ℝ)⁻¹ := by positivity
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg h1 h2)]
  nlinarith [coneBoundaryMargin_le_pi_div_two hP hn2 hwStar (P_DM.toEuclideanLin x)]

theorem defenseLowerBound_mono (hn2 : 2 ≤ n)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (hwStar_meas : Measurable wStar)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) [IsFiniteMeasure Q] :
    defenseLowerBound hP wStar P_DM ε₁ Q ≤ defenseLowerBound hP wStar P_DM ε₂ Q := by
  rw [defenseLowerBound_def, defenseLowerBound_def]
  refine integral_mono
    (integrable_defenseLowerBound_integrand hP P_DM ε₁ Q hn2 hwStar hwStar_meas)
    (integrable_defenseLowerBound_integrand hP P_DM ε₂ Q hn2 hwStar hwStar_meas) fun x ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (coneBoundaryMargin_nonneg hP wStar _)
  have hcard_le := Finset.card_le_card (candidateSet_mono hP wStar P_DM x hε)
  have hpos₁ : (0 : ℝ) < (candidateSet hP wStar P_DM ε₁ x).card :=
    Nat.cast_pos.mpr (candidateSet_nonempty hP wStar P_DM ε₁ x).card_pos
  have hinv : ((candidateSet hP wStar P_DM ε₂ x).card : ℝ)⁻¹ ≤
      ((candidateSet hP wStar P_DM ε₁ x).card : ℝ)⁻¹ := by gcongr
  linarith

private lemma measurable_matrix_toEuclideanLin {α : Type*} [MeasurableSpace α]
    {f : α → Mat n d} {g : α → Vec d} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ (f x).toEuclideanLin (g x)) := by
  have heq : (fun x ↦ (f x).toEuclideanLin (g x)) =
      fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ ∑ j : Fin d, f x i j * g x j) := by
    ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]; exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).mul
        ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hg)))

private lemma measurable_extAngle : Measurable (fun q : Vec n × Vec n ↦ extAngle q.1 q.2) := by
  have h_ang : Measurable (fun q : Vec n × Vec n ↦ InnerProductGeometry.angle q.1 q.2) := by
    simp only [InnerProductGeometry.angle]
    exact Real.continuous_arccos.measurable.comp
      ((continuous_fst.inner continuous_snd).measurable.div
        (continuous_fst.norm.measurable.mul continuous_snd.norm.measurable))
  have heq : (fun q : Vec n × Vec n ↦ extAngle q.1 q.2) =
      fun q ↦ if q = (0, 0) then 0 else InnerProductGeometry.angle q.1 q.2 := by
    ext ⟨u, v⟩; simp [extAngle_def, Prod.ext_iff]
  rw [heq]; exact Measurable.ite (measurableSet_singleton (0, 0)) measurable_const h_ang

/-- **Expected security lower bound (`thm:DM-def-BS`)**: when $Q$ is independent of the cache
and attacker randomness, and for almost every realization `(ω, ω_att, x)` both costs are nonzero
and the defended response $\tilde{w}_\omega(x)$ belongs to $W^\star(P^a x)$, the expected
prediction loss is at least `defenseLowerBound hP wStar P_DM ε Q`. -/
theorem thm_DM_def_BS_expected (hn2 : 2 ≤ n)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (hwStar_meas : Measurable wStar)
    {Ω_att : Type*} [MeasurableSpace Ω_att] (ν_att : Measure Ω_att) [IsProbabilityMeasure ν_att]
    (P_a : CacheSpace hP → Ω_att → Matrix (Fin n) (Fin d) ℝ)
    (hPa_meas : Measurable (Function.uncurry P_a)) [IsProbabilityMeasure Q]
    (h_ae : ∀ᵐ p : (CacheSpace hP × Ω_att) × EuclideanSpace ℝ (Fin d)
        ∂(((cacheMeasure hP).prod ν_att).prod Q),
      (P_a p.1.1 p.1.2).toEuclideanLin p.2 ≠ 0 ∧ P_DM.toEuclideanLin p.2 ≠ 0 ∧
      decisionDefense hP P_DM ε p.2 hwStar p.1.1 ∈
        optSet P.carrier ((P_a p.1.1 p.1.2).toEuclideanLin p.2)) :
    defenseLowerBound hP wStar P_DM ε Q ≤
      ∫ ω_att, ∫ ω, ∫ x, predLoss (P_a ω ω_att) P_DM x ∂Q ∂(cacheMeasure hP) ∂ν_att := by
  let μC := cacheMeasure hP
  let g0 : CacheSpace hP × Vec d → ℝ := fun q ↦
    if decisionDefense hP P_DM ε q.2 hwStar q.1 = wStar (P_DM.toEuclideanLin q.2) then 0
    else coneBoundaryMargin hP wStar (P_DM.toEuclideanLin q.2)
  have hmp : MeasurePreserving (MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)) :
      Ω_att × (CacheSpace hP × Vec d) ≃ᵐ (CacheSpace hP × Ω_att) × Vec d)
      (ν_att.prod (μC.prod Q)) ((μC.prod ν_att).prod Q) :=
    ((Measure.measurePreserving_swap (μ := ν_att) (ν := μC)).prod (MeasurePreserving.id Q)).comp
      (measurePreserving_prodAssoc ν_att μC Q).symm
  let f : Ω_att × (CacheSpace hP × Vec d) → ℝ := fun p ↦ predLoss (P_a p.2.1 p.1) P_DM p.2.2
  have hf_meas : Measurable f := by
    simp only [f, predLoss_def]
    exact measurable_extAngle.comp
      ((measurable_matrix_toEuclideanLin
        (hPa_meas.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
        (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_toEuclideanLin P_DM).comp (measurable_snd.comp measurable_snd)))
  have hg0_meas : Measurable g0 := by
    have hL : Measurable (fun q : CacheSpace hP × Vec d ↦ P_DM.toEuclideanLin q.2) :=
      (measurable_toEuclideanLin P_DM).comp measurable_snd
    have hw_eq : MeasurableSet {q : CacheSpace hP × Vec d |
        decisionDefense hP P_DM ε q.2 hwStar q.1 = wStar (P_DM.toEuclideanLin q.2)} := by
      convert (measurableSet_singleton 0).preimage
        ((measurable_decisionDefense_prod hP hwStar hwStar_meas P_DM ε).sub (hwStar_meas.comp hL))
        using 1; ext q; simp [sub_eq_zero]
    exact Measurable.ite hw_eq measurable_const
      ((measurable_coneBoundaryMargin hP hn2 hwStar hwStar_meas).comp hL)
  have hf_int : Integrable f (ν_att.prod (μC.prod Q)) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable Real.pi
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (predLoss_nonneg _ _ _)]; exact predLoss_le_pi _ _ _)
  have hg0_int : Integrable g0 (μC.prod Q) :=
    Integrable.of_bound hg0_meas.aestronglyMeasurable Real.pi
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [g0]; split_ifs
        · simp [Real.pi_nonneg]
        · rw [Real.norm_of_nonneg (coneBoundaryMargin_nonneg hP wStar _)]
          linarith [coneBoundaryMargin_le_pi_div_two hP hn2 hwStar (P_DM.toEuclideanLin q.2),
            Real.pi_pos])
  have hg_int : Integrable (fun p : Ω_att × (CacheSpace hP × Vec d) ↦ g0 p.2)
      (ν_att.prod (μC.prod Q)) := hg0_int.comp_snd ν_att
  have hmono := integral_mono_ae hg_int hf_int (by
    filter_upwards [hmp.quasiMeasurePreserving.tendsto_ae.eventually h_ae]
      with p ⟨ha0, hdm0, hfit⟩
    dsimp only [g0, f]; split_ifs with heq
    · exact predLoss_nonneg _ _ _
    · linarith
        [thm_DM_def_BS_pointwise hP hn2 hwStar (P_a p.2.1 p.1) P_DM p.2.2 ha0 hdm0 hfit heq,
          coneBoundaryMargin_nonneg hP wStar ((P_a p.2.1 p.1).toEuclideanLin p.2.2)])
  have hrhs : ∫ p, f p ∂(ν_att.prod (μC.prod Q)) =
      ∫ ω_att, ∫ ω, ∫ x, predLoss (P_a ω ω_att) P_DM x ∂Q ∂μC ∂ν_att := by
    rw [integral_prod _ hf_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω_att ↦ integral_prod _ ?_)
    exact Integrable.of_bound
      (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable Real.pi
      (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (predLoss_nonneg _ _ _)]; exact predLoss_le_pi _ _ _)
  have hlhs : ∫ p : Ω_att × (CacheSpace hP × Vec d), g0 p.2 ∂(ν_att.prod (μC.prod Q)) =
      defenseLowerBound hP wStar P_DM ε Q := by
    rw [integral_prod _ hg_int]; dsimp only
    rw [integral_const, probReal_univ, one_smul, integral_prod_symm g0 hg0_int]
    rw [defenseLowerBound_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    let E_x : Set (CacheSpace hP) :=
      {ω | decisionDefense hP P_DM ε x hwStar ω ≠ wStar (P_DM.toEuclideanLin x)}
    have hg_ind : (fun ω ↦ g0 (ω, x)) =
        E_x.indicator (fun _ ↦ coneBoundaryMargin hP wStar (P_DM.toEuclideanLin x)) := by
      ext ω; dsimp only [g0, E_x, Set.indicator, mem_ofPred_eq]; split_ifs <;> simp_all
    let W := candidateVertexSubset hP P_DM ε x hwStar
    let w0 : ↥W.carrier :=
      ⟨wStar (P_DM.toEuclideanLin x), wStar_mem_candidateSet hP wStar P_DM ε x⟩
    have hE_meas : MeasurableSet E_x := by
      have hpre : E_x = Function.eval W ⁻¹' ({w0}ᶜ : Set ↥W.carrier) := by
        ext ω; simp [E_x, decisionDefense_def, W, w0, Subtype.ext_iff]
      rw [hpre]; exact (measurableSet_singleton w0).compl.preimage (measurable_pi_apply W)
    rw [hg_ind, integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm,
      real_prob_decisionDefense_ne_wStar hP P_DM ε x hwStar]
  rwa [hlhs, hrhs] at hmono

end SecurityLowerBound

end Papers.arxiv_2610_29918
