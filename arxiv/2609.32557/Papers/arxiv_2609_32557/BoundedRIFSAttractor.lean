module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavjeet Singh, Vinay Kumar, S. K. Katiyar,
   "Recurrent Histopolating Fractal Functions", arXiv:2609.32557,
   https://arxiv.org/abs/2609.32557v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.Compacts
public import Papers.arxiv_2609_32557.BoundedRFF
public import Papers.arxiv_2609_32557.Defs

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Recurrent Iterated Function System Attractor for Bounded Recurrent Fractal Functions

Formalizes the recurrent iterated function system (RIFS) Hutchinson operator, weighted metric
contractivity, unique recurrent attractor, and half-open graph closure identification for bounded
recurrent fractal functions from Section 3 of `arXiv:2609.32557v1`
(`RFH_Arxive.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), directly on the canonical weighted skew-product carrier
`Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ` and its hyperspace of nonempty compact subsets
`TopologicalSpace.NonemptyCompacts`:
- Admissible branch maps `boundedRIFSBranchMap` (`W_{im} : I_m ×_θ ℝ → I_i ×_θ ℝ` for `m ∈ I(i)`),
  branch Lipschitz bounds via `Dynamics.skewContractionFactor`, and the recurrent Hutchinson
  operator `boundedRIFSOp` on `∀ i : Fin N,
  TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)`.
- Strict contractivity (`boundedRIFSOp_contractingWith` and
  `boundedRIFSOp_contractingWith_of_lt_div`) in the `d_θ`-Hausdorff product metric and existence
  and uniqueness of the recurrent attractor `boundedRIFSAttractor`
  (`boundedRIFSAttractor_isFixedPt`, `boundedRIFSAttractor_unique`) and its planar union
  `boundedRIFSAttractorUnion`.
- Unconditional identification of each attractor component `A_i` with
  `closure {(x, f(x)) : x ∈ [x_{i-1}, x_i)}` and of `⋃_{i=1}^N A_i` with
  `closure {(x, f(x)) : x ∈ [x_0, x_N)}` (`boundedRIFSAttractor_eq_closure_Ico`).

Full-graph closure criteria at the right endpoint `x_N`, continuous graph equality, and the
`l(N) < N` right-endpoint jump counterexample are established in
`Papers.arxiv_2609_32557.BoundedRIFSClosure`.

## Main declarations

- `Papers.arxiv_2609_32557.boundedRIFSBranchMap`,
  `Papers.arxiv_2609_32557.rifsContractionFactor`,
  `Papers.arxiv_2609_32557.boundedRIFSOp`.
- `Papers.arxiv_2609_32557.boundedRIFSOp_contractingWith`,
  `Papers.arxiv_2609_32557.boundedRIFSOp_contractingWith_of_lt_div`.
- `Papers.arxiv_2609_32557.boundedRIFSAttractor`,
  `Papers.arxiv_2609_32557.boundedRIFSAttractor_isFixedPt`,
  `Papers.arxiv_2609_32557.boundedRIFSAttractor_unique`,
  `Papers.arxiv_2609_32557.boundedRIFSAttractorUnion`.
- `Papers.arxiv_2609_32557.boundedRIFSAttractor_eq_closure_Ico`.

## Source correspondence

Corresponds to `arXiv:2609.32557v1` (version tag `v1` inferred from `SOURCE_LICENSE.txt`
publication date `2026-09-26`; `arxiv_metadata.json` absent;
`RFH_Arxive.tex`), Section 3 (`\label{sec3}`, lines 533–546).
-/

public section

open scoped NNReal Topology

namespace Papers.arxiv_2609_32557

/-! ### Branch Maps, Contraction Factor, and Recurrent Hutchinson Operator -/

/-- Admissible recurrent IFS branch map `W_{im} : I_m ×_θ ℝ → I_i ×_θ ℝ` defined for
`m ∈ I(i)` (`I_m ⊆ J_i`) by `W_{im}(x, y) = (L_i(x), α_i y + q_i(x))`. -/
noncomputable def boundedRIFSBranchMap {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (θ : ℝ) {i m : Fin N}
    (hm : m ∈ P.recurrentIndices i)
    (u : Dynamics.WeightedSkewProd (P.subInterval m) ℝ θ) :
    Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ :=
  let hx : u.toProd.1.1 ∈ P.recurrentDomain i :=
    (P.mem_recurrentIndices_iff i m).mp hm u.toProd.1.2
  Dynamics.WeightedSkewProd.ofProd
    (⟨P.domainMap i u.toProd.1.1, P.mapsTo_domainMap i hx⟩,
      α i * u.toProd.2 + q i ⟨u.toProd.1.1, hx⟩)

lemma boundedRIFSBranchMap_def {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (θ : ℝ) {i m : Fin N}
    (hm : m ∈ P.recurrentIndices i) :
    boundedRIFSBranchMap P α q θ hm =
      fun (u : Dynamics.WeightedSkewProd (P.subInterval m) ℝ θ) ↦
        let hx : u.toProd.1.1 ∈ P.recurrentDomain i :=
          (P.mem_recurrentIndices_iff i m).mp hm u.toProd.1.2
        Dynamics.WeightedSkewProd.ofProd
          (⟨P.domainMap i u.toProd.1.1, P.mapsTo_domainMap i hx⟩,
            α i * u.toProd.2 + q i ⟨u.toProd.1.1, hx⟩) := by
  rfl

@[simp]
theorem toProd_boundedRIFSBranchMap {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) (θ : ℝ) {i m : Fin N}
    (hm : m ∈ P.recurrentIndices i)
    (u : Dynamics.WeightedSkewProd (P.subInterval m) ℝ θ) :
    (boundedRIFSBranchMap P α q θ hm u).toProd =
      (⟨P.domainMap i u.toProd.1.1,
          P.mapsTo_domainMap i ((P.mem_recurrentIndices_iff i m).mp hm u.toProd.1.2)⟩,
        α i * u.toProd.2 +
          q i ⟨u.toProd.1.1, (P.mem_recurrentIndices_iff i m).mp hm u.toProd.1.2⟩) := by
  rfl

/-- Global contraction factor `s = max {a + θ Q, |α|_∞}` for the recurrent IFS in the
`θ`-weighted metric `d_θ`. -/
noncomputable def rifsContractionFactor {N : ℕ} (P : RecurrentPartition N)
    (α : Fin N → ℝ) (Q : Fin N → ℝ≥0) (θ : ℝ) : ℝ :=
  max (maxScaleA P + θ * maxLipQ P Q) (alphaInf P α)

lemma rifsContractionFactor_def {N : ℕ} (P : RecurrentPartition N)
    (α : Fin N → ℝ) (Q : Fin N → ℝ≥0) :
    rifsContractionFactor P α Q =
      fun θ ↦ max (maxScaleA P + θ * maxLipQ P Q) (alphaInf P α) := by
  rfl

@[simp]
lemma rifsContractionFactor_apply {N : ℕ} (P : RecurrentPartition N)
    (α : Fin N → ℝ) (Q : Fin N → ℝ≥0) (θ : ℝ) :
    rifsContractionFactor P α Q θ = max (maxScaleA P + θ * maxLipQ P Q) (alphaInf P α) := by
  rfl

lemma rifsContractionFactor_nonneg {N : ℕ} (P : RecurrentPartition N)
    (α : Fin N → ℝ) (Q : Fin N → ℝ≥0) (θ : ℝ) :
    0 ≤ rifsContractionFactor P α Q θ :=
  (alphaInf_nonneg P α).trans (le_max_right _ _)

lemma rifsContractionFactor_lt_one {N : ℕ} (P : RecurrentPartition N)
    {α : Fin N → ℝ} {Q : Fin N → ℝ≥0} {θ : ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hθ_lt : maxScaleA P + θ * maxLipQ P Q < 1) :
    rifsContractionFactor P α Q θ < 1 :=
  max_lt hθ_lt (alphaInf_lt_one P hα)

/-- Equivalence between `a + θ Q < 1` and `θ < (1 - a) / Q` when `Q > 0`. -/
theorem maxScaleA_add_mul_maxLipQ_lt_one_iff {N : ℕ} (P : RecurrentPartition N)
    {Q : Fin N → ℝ≥0} {θ : ℝ} (hQ_pos : 0 < maxLipQ P Q) :
    maxScaleA P + θ * maxLipQ P Q < 1 ↔ θ < (1 - maxScaleA P) / maxLipQ P Q := by
  rw [lt_div_iff₀ hQ_pos]
  constructor <;> intro h <;> linarith

/-- When `Q > 0` and `θ < (1 - a) / Q`, the horizontal-shear sum satisfies `a + θ Q < 1`. -/
theorem maxScaleA_add_mul_maxLipQ_lt_one {N : ℕ} (P : RecurrentPartition N)
    {Q : Fin N → ℝ≥0} {θ : ℝ} (hQ_pos : 0 < maxLipQ P Q)
    (hθ_lt : θ < (1 - maxScaleA P) / maxLipQ P Q) :
    maxScaleA P + θ * maxLipQ P Q < 1 :=
  (maxScaleA_add_mul_maxLipQ_lt_one_iff P hQ_pos).mpr hθ_lt

/-- Each branch contraction factor `s_i = max {a_i + θ Q_i, |α_i|}` is bounded above by the
global contraction factor `rifsContractionFactor P α Q θ` when `θ ≥ 0`. -/
private lemma skewContractionFactor_le_rifsContractionFactor {N : ℕ} (P : RecurrentPartition N)
    (α : Fin N → ℝ) (Q : Fin N → ℝ≥0) {θ : ℝ} (hθ : 0 ≤ θ) (i : Fin N) :
    Dynamics.skewContractionFactor (P.scaleA i) (α i) θ (Q i) ≤
      rifsContractionFactor P α Q θ := by
  rw [Dynamics.skewContractionFactor_apply, rifsContractionFactor_apply]
  exact max_le_max
    (add_le_add (scaleA_le_maxScaleA P i)
      (mul_le_mul_of_nonneg_left (lipQ_le_maxLipQ P Q i) hθ))
    (abs_le_alphaInf P α i)

/-- Branchwise weighted distance estimate
`d_θ(W_{im}(u), W_{im}(v)) ≤ max(a_i + θ Q_i, |α_i|) * d_θ(u, v)` on `I_m ×_θ ℝ`. -/
theorem boundedRIFSBranchMap_dist_le_skewContractionFactor {N : ℕ} (P : RecurrentPartition N)
    (α : Fin N → ℝ) {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i)) (θ : ℝ) [Fact (0 < θ)]
    {i m : Fin N} (hm : m ∈ P.recurrentIndices i)
    (u v : Dynamics.WeightedSkewProd (P.subInterval m) ℝ θ) :
    dist (boundedRIFSBranchMap P α q θ hm u) (boundedRIFSBranchMap P α q θ hm v) ≤
      Dynamics.skewContractionFactor (P.scaleA i) (α i) θ (Q i) * dist u v := by
  have hθ : 0 < θ := Fact.out
  let tu : P.recurrentDomain i :=
    ⟨u.toProd.1.1, (P.mem_recurrentIndices_iff i m).mp hm u.toProd.1.2⟩
  let tv : P.recurrentDomain i :=
    ⟨v.toProd.1.1, (P.mem_recurrentIndices_iff i m).mp hm v.toProd.1.2⟩
  rw [Dynamics.WeightedSkewProd.dist_eq, Dynamics.WeightedSkewProd.dist_eq,
    toProd_boundedRIFSBranchMap, toProd_boundedRIFSBranchMap,
    Dynamics.weightedSkewDist_apply, Dynamics.weightedSkewDist_apply]
  change dist (⟨P.domainMap i tu.1, P.mapsTo_domainMap i tu.2⟩ : P.subInterval i)
      ⟨P.domainMap i tv.1, P.mapsTo_domainMap i tv.2⟩ +
    θ * dist (α i * u.toProd.2 + q i tu) (α i * v.toProd.2 + q i tv) ≤
    Dynamics.skewContractionFactor (P.scaleA i) (α i) θ (Q i) *
      (dist u.toProd.1 v.toProd.1 + θ * dist u.toProd.2 v.toProd.2)
  have hL : dist (⟨P.domainMap i tu.1, P.mapsTo_domainMap i tu.2⟩ : P.subInterval i)
      ⟨P.domainMap i tv.1, P.mapsTo_domainMap i tv.2⟩ =
      P.scaleA i * dist u.toProd.1 v.toProd.1 := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      P.domainMap_sub_domainMap i, abs_mul, abs_of_pos (P.scaleA_pos i)]
  have hq_dist : |q i tu - q i tv| ≤ (Q i : ℝ) * dist u.toProd.1 v.toProd.1 := by
    simpa [Real.dist_eq, Subtype.dist_eq] using (hq_lip i).dist_le_mul tu tv
  have hF : dist (α i * u.toProd.2 + q i tu) (α i * v.toProd.2 + q i tv) ≤
      |α i| * dist u.toProd.2 v.toProd.2 + (Q i : ℝ) * dist u.toProd.1 v.toProd.1 := by
    rw [Real.dist_eq, Real.dist_eq]
    have hsplit : (α i * u.toProd.2 + q i tu) - (α i * v.toProd.2 + q i tv) =
        α i * (u.toProd.2 - v.toProd.2) + (q i tu - q i tv) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by rw [abs_mul]; exact add_le_add le_rfl hq_dist)
  have hs1 : P.scaleA i + θ * (Q i : ℝ) ≤
      Dynamics.skewContractionFactor (P.scaleA i) (α i) θ (Q i) := le_max_left _ _
  have hs2 : |α i| ≤
      Dynamics.skewContractionFactor (P.scaleA i) (α i) θ (Q i) := le_max_right _ _
  calc
    dist (⟨P.domainMap i tu.1, P.mapsTo_domainMap i tu.2⟩ : P.subInterval i)
        ⟨P.domainMap i tv.1, P.mapsTo_domainMap i tv.2⟩ +
        θ * dist (α i * u.toProd.2 + q i tu) (α i * v.toProd.2 + q i tv)
      ≤ (P.scaleA i + θ * (Q i : ℝ)) * dist u.toProd.1 v.toProd.1 +
          |α i| * (θ * dist u.toProd.2 v.toProd.2) := by
        rw [hL]
        linarith [mul_le_mul_of_nonneg_left hF hθ.le]
    _ ≤ Dynamics.skewContractionFactor (P.scaleA i) (α i) θ (Q i) * dist u.toProd.1 v.toProd.1 +
          Dynamics.skewContractionFactor (P.scaleA i) (α i) θ (Q i) *
            (θ * dist u.toProd.2 v.toProd.2) :=
        add_le_add (mul_le_mul_of_nonneg_right hs1 dist_nonneg)
          (mul_le_mul_of_nonneg_right hs2 (mul_nonneg hθ.le dist_nonneg))
    _ = Dynamics.skewContractionFactor (P.scaleA i) (α i) θ (Q i) *
          (dist u.toProd.1 v.toProd.1 + θ * dist u.toProd.2 v.toProd.2) := by ring

/-- Every admissible branch map `boundedRIFSBranchMap P α q θ hm` is Lipschitz with constant
`rifsContractionFactor P α Q θ`. -/
theorem lipschitzWith_boundedRIFSBranchMap {N : ℕ} (P : RecurrentPartition N)
    (α : Fin N → ℝ) {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i)) (θ : ℝ) [Fact (0 < θ)]
    {i m : Fin N} (hm : m ∈ P.recurrentIndices i) :
    LipschitzWith ⟨rifsContractionFactor P α Q θ, rifsContractionFactor_nonneg P α Q θ⟩
      (boundedRIFSBranchMap P α q θ hm) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦
    (boundedRIFSBranchMap_dist_le_skewContractionFactor P α hq_lip θ hm u v).trans ?_
  exact mul_le_mul_of_nonneg_right
    (skewContractionFactor_le_rifsContractionFactor P α Q (Fact.out : 0 < θ).le i) dist_nonneg

private lemma recurrentIndices_nonempty {N : ℕ} (P : RecurrentPartition N) (i : Fin N) :
    (P.recurrentIndices i).Nonempty := by
  have hdom_lt : (P.domLeft i).val < (P.domRight i).val := Fin.lt_def.mp (P.dom_lt i)
  let m : Fin N := ⟨(P.domLeft i).val,
    Nat.lt_of_lt_of_le hdom_lt (Nat.le_of_lt_succ (P.domRight i).isLt)⟩
  refine ⟨m, (P.mem_recurrentIndices_iff i m).mpr ?_⟩
  rw [P.subInterval_subset_recurrentDomain_iff]
  exact ⟨le_rfl, Nat.succ_le_of_lt hdom_lt⟩

/-- The recurrent IFS Hutchinson operator `𝒲` on
`∀ i : Fin N, TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)`
sending `(B_1, …, B_N)` to `i ↦ ⋃_{m ∈ I(i)} W_{im}(B_m)`. -/
noncomputable def boundedRIFSOp {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i)) (θ : ℝ) [Fact (0 < θ)]
    (B : ∀ i : Fin N,
      TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)) :
    ∀ i : Fin N,
      TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ) :=
  fun i ↦
    { toCompacts :=
        { carrier := ⋃ (m : Fin N) (hm : m ∈ P.recurrentIndices i),
            boundedRIFSBranchMap P α q θ hm '' (B m : Set _)
          isCompact' := isCompact_iUnion fun m ↦ isCompact_iUnion fun hm ↦
            (B m).isCompact.image
              (lipschitzWith_boundedRIFSBranchMap P α hq_lip θ hm).continuous }
      nonempty' :=
        let ⟨m₀, hm₀⟩ := recurrentIndices_nonempty P i
        let ⟨u₀, hu₀⟩ := (B m₀).nonempty
        ⟨boundedRIFSBranchMap P α q θ hm₀ u₀, Set.mem_iUnion₂.mpr ⟨m₀, hm₀, u₀, hu₀, rfl⟩⟩ }

@[simp]
theorem coe_boundedRIFSOp {N : ℕ} (P : RecurrentPartition N) (α : Fin N → ℝ)
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i)) (θ : ℝ) [Fact (0 < θ)]
    (B : ∀ i : Fin N,
      TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ))
    (i : Fin N) :
    ((boundedRIFSOp P α hq_lip θ B i :
        TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)) :
      Set (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)) =
      ⋃ (m : Fin N) (hm : m ∈ P.recurrentIndices i),
        boundedRIFSBranchMap P α q θ hm '' (B m : Set _) := by
  rfl

/-- Contraction of the recurrent IFS Hutchinson operator `boundedRIFSOp` in the product
`d_θ`-Hausdorff metric whenever `|α_i| < 1` and `a + θ Q < 1`. -/
theorem boundedRIFSOp_contractingWith {N : ℕ} (P : RecurrentPartition N) {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i))
    (θ : ℝ) [Fact (0 < θ)] (hθ_lt : maxScaleA P + θ * maxLipQ P Q < 1) :
    ContractingWith ⟨rifsContractionFactor P α Q θ, rifsContractionFactor_nonneg P α Q θ⟩
      (boundedRIFSOp P α hq_lip θ) := by
  refine ⟨by exact_mod_cast rifsContractionFactor_lt_one P hα hθ_lt,
    LipschitzWith.of_dist_le_mul fun B B' ↦ ?_⟩
  change dist (boundedRIFSOp P α hq_lip θ B) (boundedRIFSOp P α hq_lip θ B') ≤
    rifsContractionFactor P α Q θ * dist B B'
  rw [dist_pi_le_iff (mul_nonneg (rifsContractionFactor_nonneg P α Q θ) dist_nonneg)]
  intro i
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  have hside : ∀ (A C : ∀ j : Fin N,
        TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval j) ℝ θ))
      (z : Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ),
      z ∈ (boundedRIFSOp P α hq_lip θ A i : Set _) →
      ∃ z' ∈ (boundedRIFSOp P α hq_lip θ C i : Set _),
        dist z z' ≤ rifsContractionFactor P α Q θ * dist A C := by
    intro A C z hz
    simp only [coe_boundedRIFSOp, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe] at hz ⊢
    obtain ⟨m, hm, u, hu, rfl⟩ := hz
    obtain ⟨u', hu', hdist_u⟩ := (C m).isCompact.exists_infDist_eq_dist (C m).nonempty u
    refine ⟨boundedRIFSBranchMap P α q θ hm u', ⟨m, hm, u', hu', rfl⟩, ?_⟩
    have hinf_le : dist u u' ≤ dist A C := by
      refine le_trans ?_ (dist_le_pi_dist A C m)
      rw [← hdist_u, TopologicalSpace.NonemptyCompacts.dist_eq]
      exact Metric.infDist_le_hausdorffDist_of_mem hu
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (A m).nonempty (C m).nonempty
          (A m).isCompact.isBounded (C m).isCompact.isBounded)
    calc
      dist (boundedRIFSBranchMap P α q θ hm u) (boundedRIFSBranchMap P α q θ hm u')
        ≤ rifsContractionFactor P α Q θ * dist u u' :=
          (lipschitzWith_boundedRIFSBranchMap P α hq_lip θ hm).dist_le_mul u u'
      _ ≤ rifsContractionFactor P α Q θ * dist A C :=
          mul_le_mul_of_nonneg_left hinf_le (rifsContractionFactor_nonneg P α Q θ)
  refine Metric.hausdorffDist_le_of_mem_dist
    (mul_nonneg (rifsContractionFactor_nonneg P α Q θ) dist_nonneg) (hside B B') fun z' hz' ↦ ?_
  obtain ⟨z, hz, hd⟩ := hside B' B z' hz'
  exact ⟨z, hz, by simpa only [dist_comm] using hd⟩

/-- Contraction of `boundedRIFSOp` under `Q > 0` and `0 < θ < (1 - a) / Q`. -/
theorem boundedRIFSOp_contractingWith_of_lt_div {N : ℕ} (P : RecurrentPartition N)
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i))
    (hQ_pos : 0 < maxLipQ P Q) (θ : ℝ) [Fact (0 < θ)]
    (hθ_lt : θ < (1 - maxScaleA P) / maxLipQ P Q) :
    ContractingWith ⟨rifsContractionFactor P α Q θ, rifsContractionFactor_nonneg P α Q θ⟩
      (boundedRIFSOp P α hq_lip θ) :=
  boundedRIFSOp_contractingWith P hα hq_lip θ (maxScaleA_add_mul_maxLipQ_lt_one P hQ_pos hθ_lt)

/-- The unique recurrent attractor `A = (A_1, …, A_N)` of `boundedRIFSOp` in the product
hyperspace of nonempty compact subsets of `Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ`. -/
noncomputable def boundedRIFSAttractor {N : ℕ} (P : RecurrentPartition N) {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i))
    (θ : ℝ) [Fact (0 < θ)] (hθ_lt : maxScaleA P + θ * maxLipQ P Q < 1) :
    ∀ i : Fin N,
      TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ) :=
  (boundedRIFSOp_contractingWith P hα hq_lip θ hθ_lt).fixedPoint (boundedRIFSOp P α hq_lip θ)

/-- Fixed-point invariance `𝒲(A) = A` of `boundedRIFSAttractor`. -/
theorem boundedRIFSAttractor_isFixedPt {N : ℕ} (P : RecurrentPartition N) {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i))
    (θ : ℝ) [Fact (0 < θ)] (hθ_lt : maxScaleA P + θ * maxLipQ P Q < 1) :
    boundedRIFSOp P α hq_lip θ (boundedRIFSAttractor P hα hq_lip θ hθ_lt) =
      boundedRIFSAttractor P hα hq_lip θ hθ_lt :=
  (boundedRIFSOp_contractingWith P hα hq_lip θ hθ_lt).fixedPoint_isFixedPt

/-- Uniqueness of `boundedRIFSAttractor` among compact families invariant under
`boundedRIFSOp`. -/
theorem boundedRIFSAttractor_unique {N : ℕ} (P : RecurrentPartition N) {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i))
    (θ : ℝ) [Fact (0 < θ)] (hθ_lt : maxScaleA P + θ * maxLipQ P Q < 1)
    {A : ∀ i : Fin N,
      TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)}
    (hA : boundedRIFSOp P α hq_lip θ A = A) :
    A = boundedRIFSAttractor P hα hq_lip θ hθ_lt :=
  (boundedRIFSOp_contractingWith P hα hq_lip θ hθ_lt).fixedPoint_unique hA

/-- Planar union `⋃_{i=1}^N A_i ⊆ ℝ × ℝ` of all recurrent attractor components. -/
noncomputable def boundedRIFSAttractorUnion {N : ℕ} (P : RecurrentPartition N) {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i))
    (θ : ℝ) [Fact (0 < θ)] (hθ_lt : maxScaleA P + θ * maxLipQ P Q < 1) : Set (ℝ × ℝ) :=
  ⋃ i : Fin N, (fun u ↦ (u.toProd.1.1, u.toProd.2)) ''
    (boundedRIFSAttractor P hα hq_lip θ hθ_lt i :
      Set (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ))

lemma boundedRIFSAttractorUnion_def {N : ℕ} (P : RecurrentPartition N) {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i))
    (θ : ℝ) [Fact (0 < θ)] (hθ_lt : maxScaleA P + θ * maxLipQ P Q < 1) :
    boundedRIFSAttractorUnion P hα hq_lip θ hθ_lt =
      ⋃ i : Fin N, (fun u ↦ (u.toProd.1.1, u.toProd.2)) ''
        (boundedRIFSAttractor P hα hq_lip θ hθ_lt i :
          Set (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)) := by
  rfl

/-! ### Half-Open Graph Closure Identification -/

private lemma closure_iUnion_finite {α ι : Type*} [TopologicalSpace α] [Finite ι]
    (s : ι → Set α) : closure (⋃ i, s i) = ⋃ i, closure (s i) := by
  have hcl : IsClosed (⋃ i, closure (s i)) := isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
  exact subset_antisymm (hcl.closure_subset_iff.mpr (Set.iUnion_mono fun _ ↦ subset_closure))
    (Set.iUnion_subset fun i ↦ closure_mono (Set.subset_iUnion s i))

private lemma image_closure_eq_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {ψ : X → Y} (hψ : Continuous ψ) {S : Set X}
    (hS : IsCompact (closure S)) :
    ψ '' closure S = closure (ψ '' S) :=
  subset_antisymm (image_closure_subset_closure_image hψ)
    ((hS.image hψ).isClosed.closure_subset_iff.mpr (Set.image_mono subset_closure))

private lemma iUnion_Ico_recurrentIndices {N : ℕ} (P : RecurrentPartition N) (i : Fin N) :
    (⋃ m ∈ P.recurrentIndices i, Set.Ico (P.knot m.castSucc) (P.knot m.succ)) =
      Set.Ico (P.knot (P.domLeft i)) (P.knot (P.domRight i)) := by
  ext t
  simp only [Set.mem_iUnion, exists_prop, P.mem_recurrentIndices_iff,
    P.subInterval_subset_recurrentDomain_iff, Set.mem_Ico]
  constructor
  · rintro ⟨m, ⟨hl, hr⟩, htm1, htm2⟩
    exact ⟨(P.strictMono_knot.monotone hl).trans htm1,
      htm2.trans_le (P.strictMono_knot.monotone hr)⟩
  · rintro ⟨ht1, ht2⟩
    have ht_base : t ∈ P.baseInterval :=
      ⟨(P.strictMono_knot.monotone (Fin.zero_le _)).trans ht1,
       ht2.le.trans (P.strictMono_knot.monotone (Fin.le_last _))⟩
    let m := P.branchIndex ht_base
    have hm_half : t ∈ P.halfOpenSubInterval m := P.mem_halfOpenSubInterval_branchIndex ht_base
    have hm_sub : t ∈ P.subInterval m := P.halfOpenSubInterval_subset_subInterval m hm_half
    rw [P.subInterval_def, Set.mem_Icc] at hm_sub
    have htm2 : t < P.knot m.succ := by
      rw [P.halfOpenSubInterval_def] at hm_half
      split_ifs at hm_half with hm_lt
      · exact hm_half.2
      · have hm_last : m.succ = Fin.last N :=
          Fin.ext (by have := m.isLt; change m.val + 1 = N; omega)
        rw [hm_last]
        exact ht2.trans_le (P.strictMono_knot.monotone (Fin.le_last _))
    exact ⟨m, ⟨Nat.le_of_lt_succ (P.strictMono_knot.lt_iff_lt.mp (ht1.trans_lt htm2)),
      Nat.succ_le_of_lt (P.strictMono_knot.lt_iff_lt.mp (hm_sub.1.trans_lt ht2))⟩,
      hm_sub.1, htm2⟩

/-- Identification of the recurrent IFS attractor: each component `A_i` projects to
`closure {(x, f(x)) : x ∈ [x_{i-1}, x_i)}`, and the union `⋃_{i=1}^N A_i` equals
`closure {(x, f(x)) : x ∈ [x_0, x_N)}`. -/
theorem boundedRIFSAttractor_eq_closure_Ico {N : ℕ} (P : RecurrentPartition N) {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i))
    (θ : ℝ) [Fact (0 < θ)] (hθ_lt : maxScaleA P + θ * maxLipQ P Q < 1) :
    let hq_bdd := exists_bound_of_lipschitzWith P q Q hq_lip
    let f := boundedRFF hα hq_bdd
    (∀ i : Fin N,
      (fun u ↦ (u.toProd.1.1, u.toProd.2)) ''
        (boundedRIFSAttractor P hα hq_lip θ hθ_lt i :
          Set (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)) =
      closure {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ Set.Ico (P.knot i.castSucc) (P.knot i.succ)),
        p = (x, evalBounded f ⟨x,
          P.subInterval_subset_baseInterval i (Set.Ico_subset_Icc_self hx)⟩)}) ∧
    boundedRIFSAttractorUnion P hα hq_lip θ hθ_lt =
      closure {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ Set.Ico (P.knot 0) (P.knot (Fin.last N))),
        p = (x, evalBounded f ⟨x, Set.Ico_subset_Icc_self hx⟩)} := by
  have hq_bdd := exists_bound_of_lipschitzWith P q Q hq_lip
  let f := boundedRFF hα hq_bdd
  let G : ∀ i : Fin N, Set (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ) := fun i ↦
    {u | u.toProd.1.1 ∈ Set.Ico (P.knot i.castSucc) (P.knot i.succ) ∧
      u.toProd.2 = evalBounded f ⟨u.toProd.1.1, P.subInterval_subset_baseInterval i u.toProd.1.2⟩}
  have hG_inv : ∀ i : Fin N,
      G i = ⋃ (m : Fin N) (hm : m ∈ P.recurrentIndices i),
        boundedRIFSBranchMap P α q θ hm '' G m := by
    intro i
    ext u
    simp only [G, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨hu_ico, hu_y⟩
      have ht_ico : P.domainMapInv i u.toProd.1.1 ∈
          Set.Ico (P.knot (P.domLeft i)) (P.knot (P.domRight i)) := by
        rw [Set.mem_Ico, ← P.domainMapInv_left i, ← P.domainMapInv_right i]
        exact ⟨(P.strictMono_domainMapInv i).monotone hu_ico.1,
          P.strictMono_domainMapInv i hu_ico.2⟩
      rw [← iUnion_Ico_recurrentIndices P i, Set.mem_iUnion] at ht_ico
      obtain ⟨m, ht_ico⟩ := ht_ico
      rw [Set.mem_iUnion] at ht_ico
      obtain ⟨hm, ht_m⟩ := ht_ico
      have ht_sub : P.domainMapInv i u.toProd.1.1 ∈ P.subInterval m :=
        Set.Ico_subset_Icc_self ht_m
      have ht_base : P.domainMapInv i u.toProd.1.1 ∈ P.baseInterval :=
        P.subInterval_subset_baseInterval m ht_sub
      let v : Dynamics.WeightedSkewProd (P.subInterval m) ℝ θ :=
        Dynamics.WeightedSkewProd.ofProd
          (⟨P.domainMapInv i u.toProd.1.1, ht_sub⟩,
            evalBounded f ⟨P.domainMapInv i u.toProd.1.1, ht_base⟩)
      refine ⟨m, hm, v, ⟨ht_m, rfl⟩, ?_⟩
      have hu_half : P.domainMap i v.toProd.1.1 ∈ P.halfOpenSubInterval i := by
        rw [P.domainMap_domainMapInv i u.toProd.1.1, P.halfOpenSubInterval_def]
        split_ifs
        · exact hu_ico
        · exact Set.Ico_subset_Icc_self hu_ico
      have hdom_v : v.toProd.1.1 ∈ P.recurrentDomain i :=
        (P.mem_recurrentIndices_iff i m).mp hm ht_sub
      have hself := boundedRFF_eq_of_mem_halfOpen hα hq_bdd i ⟨v.toProd.1.1, hdom_v⟩ hu_half
      apply Dynamics.WeightedSkewProd.ext
      rw [toProd_boundedRIFSBranchMap]
      apply Prod.ext
      · exact Subtype.ext (P.domainMap_domainMapInv i u.toProd.1.1)
      · have hpt : (⟨P.domainMap i v.toProd.1.1,
            P.halfOpenSubInterval_subset_baseInterval i hu_half⟩ : P.baseInterval) =
          ⟨u.toProd.1.1, P.subInterval_subset_baseInterval i u.toProd.1.2⟩ :=
          Subtype.ext (P.domainMap_domainMapInv i u.toProd.1.1)
        rw [hu_y, ← hpt]
        exact hself.symm
    · rintro ⟨m, hm, v, ⟨hv_ico, hv_y⟩, rfl⟩
      rw [toProd_boundedRIFSBranchMap]
      have hv_dom : v.toProd.1.1 ∈ P.recurrentDomain i :=
        (P.mem_recurrentIndices_iff i m).mp hm v.toProd.1.2
      have hLu_ico :
          P.domainMap i v.toProd.1.1 ∈ Set.Ico (P.knot i.castSucc) (P.knot i.succ) := by
        rw [Set.mem_Ico, ← P.domainMap_left i, ← P.domainMap_right i]
        have hv_dom_ico : v.toProd.1.1 ∈
            Set.Ico (P.knot (P.domLeft i)) (P.knot (P.domRight i)) := by
          rw [← iUnion_Ico_recurrentIndices P i]
          exact Set.mem_biUnion hm hv_ico
        exact ⟨(P.strictMono_domainMap i).monotone hv_dom_ico.1,
          P.strictMono_domainMap i hv_dom_ico.2⟩
      have hLu_half : P.domainMap i v.toProd.1.1 ∈ P.halfOpenSubInterval i := by
        rw [P.halfOpenSubInterval_def]
        split_ifs
        · exact hLu_ico
        · exact Set.Ico_subset_Icc_self hLu_ico
      refine ⟨hLu_ico, ?_⟩
      dsimp only
      rw [hv_y]
      exact (boundedRFF_eq_of_mem_halfOpen hα hq_bdd i ⟨v.toProd.1.1, hv_dom⟩ hLu_half).symm
  have hG_compact : ∀ i : Fin N, IsCompact (closure (G i)) := fun i ↦ by
    let box : Set (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ) :=
      (Dynamics.WeightedSkewProd.homeomorphProd (P.subInterval i) ℝ θ).symm ''
        (Set.univ ×ˢ Set.Icc (-‖f‖) ‖f‖)
    have hbox_compact : IsCompact box :=
      (isCompact_univ.prod isCompact_Icc).image
        (Dynamics.WeightedSkewProd.homeomorphProd (P.subInterval i) ℝ θ).symm.continuous
    have hG_sub : G i ⊆ box := by
      rintro u ⟨_, hu_y⟩
      refine ⟨u.toProd, ⟨ trivial, ?_ ⟩, Dynamics.WeightedSkewProd.ofProd_toProd u⟩
      rw [hu_y, Set.mem_Icc, ← abs_le]
      exact abs_evalBounded_le f _
    exact hbox_compact.of_isClosed_subset isClosed_closure
      (hbox_compact.isClosed.closure_subset_iff.mpr hG_sub)
  let Gbar : ∀ i : Fin N,
      TopologicalSpace.NonemptyCompacts (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ) :=
    fun i ↦
      { toCompacts := ⟨closure (G i), hG_compact i⟩
        nonempty' := by
          have hlt : P.knot i.castSucc < P.knot i.succ := P.strictMono_knot Fin.castSucc_lt_succ
          refine ⟨Dynamics.WeightedSkewProd.ofProd
            (⟨P.knot i.castSucc, ⟨le_rfl, hlt.le⟩⟩,
              evalBounded f ⟨P.knot i.castSucc, P.knot_mem_baseInterval i.castSucc⟩),
            subset_closure ⟨⟨le_rfl, hlt⟩, rfl⟩⟩ }
  have hGbar_fix : boundedRIFSOp P α hq_lip θ Gbar = Gbar := by
    funext i
    apply TopologicalSpace.NonemptyCompacts.ext
    rw [coe_boundedRIFSOp]
    have hunion_eq :
        (⋃ (m : Fin N) (hm : m ∈ P.recurrentIndices i),
          boundedRIFSBranchMap P α q θ hm '' (Gbar m : Set _)) =
        closure (⋃ (m : Fin N) (hm : m ∈ P.recurrentIndices i),
          boundedRIFSBranchMap P α q θ hm '' G m) := by
      dsimp only [Gbar]
      rw [closure_iUnion_finite]
      refine Set.iUnion_congr fun m ↦ ?_
      by_cases hm : m ∈ P.recurrentIndices i
      · simp only [hm, Set.iUnion_true]
        exact image_closure_eq_of_isCompact
          (lipschitzWith_boundedRIFSBranchMap P α hq_lip θ hm).continuous (hG_compact m)
      · simp only [hm, Set.iUnion_of_empty, closure_empty]
    rw [hunion_eq]
    exact congrArg closure (hG_inv i).symm
  have hattr_eq : boundedRIFSAttractor P hα hq_lip θ hθ_lt = Gbar :=
    (boundedRIFSAttractor_unique P hα hq_lip θ hθ_lt hGbar_fix).symm
  have hcomp_eq : ∀ i : Fin N,
      (fun u ↦ (u.toProd.1.1, u.toProd.2)) ''
        (boundedRIFSAttractor P hα hq_lip θ hθ_lt i :
          Set (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)) =
      closure {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ Set.Ico (P.knot i.castSucc) (P.knot i.succ)),
        p = (x, evalBounded f ⟨x,
          P.subInterval_subset_baseInterval i (Set.Ico_subset_Icc_self hx)⟩)} := by
    intro i
    rw [hattr_eq]
    let φ : Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ → ℝ × ℝ :=
      fun u ↦ (u.toProd.1.1, u.toProd.2)
    have hφ_cont : Continuous φ := by
      have hto : Continuous
          (Dynamics.WeightedSkewProd.toProd :
            Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ → P.subInterval i × ℝ) :=
        Dynamics.WeightedSkewProd.lipschitzWith_toProd.continuous
      exact (continuous_subtype_val.comp (continuous_fst.comp hto)).prodMk
        (continuous_snd.comp hto)
    change φ '' closure (G i) = _
    rw [image_closure_eq_of_isCompact hφ_cont (hG_compact i)]
    congr 1
    ext p
    simp only [φ, Set.mem_image, G, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨hu_ico, hu_y⟩, rfl⟩
      exact ⟨u.toProd.1.1, hu_ico, Prod.ext rfl hu_y⟩
    · rintro ⟨x, hx_ico, rfl⟩
      have hx_sub : x ∈ P.subInterval i := Set.Ico_subset_Icc_self hx_ico
      refine ⟨Dynamics.WeightedSkewProd.ofProd
        (⟨x, hx_sub⟩, evalBounded f ⟨x, P.subInterval_subset_baseInterval i hx_sub⟩),
        ⟨hx_ico, rfl⟩, rfl⟩
  refine ⟨hcomp_eq, ?_⟩
  rw [boundedRIFSAttractorUnion_def, Set.iUnion_congr hcomp_eq, ← closure_iUnion_finite]
  congr 1
  ext p
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, x, hx_ico, rfl⟩
    exact ⟨x, ⟨(P.strictMono_knot.monotone (Fin.zero_le _)).trans hx_ico.1,
      hx_ico.2.trans_le (P.strictMono_knot.monotone (Fin.le_last _))⟩, rfl⟩
  · rintro ⟨x, hx_ico, rfl⟩
    have hx_base : x ∈ P.baseInterval := Set.Ico_subset_Icc_self hx_ico
    let i := P.branchIndex hx_base
    have hi_half : x ∈ P.halfOpenSubInterval i := P.mem_halfOpenSubInterval_branchIndex hx_base
    have hi_sub : x ∈ P.subInterval i := P.halfOpenSubInterval_subset_subInterval i hi_half
    rw [P.subInterval_def, Set.mem_Icc] at hi_sub
    have hxi2 : x < P.knot i.succ := by
      rw [P.halfOpenSubInterval_def] at hi_half
      split_ifs at hi_half with hi_lt
      · exact hi_half.2
      · have hi_last : i.succ = Fin.last N :=
          Fin.ext (by have := i.isLt; change i.val + 1 = N; omega)
        rw [hi_last]
        exact hx_ico.2
    exact Set.mem_iUnion.mpr ⟨i, ⟨x, ⟨hi_sub.1, hxi2⟩, rfl⟩⟩

end Papers.arxiv_2609_32557
