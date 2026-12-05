module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragnya Das, "Piecewise Linear Functions and
   Neural Network Expressivity via Discriminantal Arrangements", arXiv:2604.02480,
   https://arxiv.org/abs/2604.02480. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2604_02480.ArrangementCPWL

import PaperLib.Topology.PL.Gluing
import Mathlib.LinearAlgebra.AffineSpace.Basis
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Glued Indicator Realization and Dimension Bounds for Compatible CPWL Spaces

Formalization of the glued realization theorem (`\label{thm:indicator}`, `lines 271–330`) and
dimension bounds (`lines 354–384`) of Pragnya Das, *Piecewise Linear Functions and Neural Network
Expressivity via Discriminantal Arrangements* (`arXiv:2604.02480`), proving that chamber closures
of finite hyperplane arrangements are convex polyhedra covering $\mathbb{R}^n$, establishing glued
CPWL realization for both hyperplane arrangements and polyhedral fans under explicit local affine
realizability and overlap-spanning hypotheses, proving finite-dimensionality of $\mathcal{V}_A$,
and establishing the repaired dimension bounds $\dim(\mathcal{V}_A) \le \dim(F_M)$ and
$\dim(\mathcal{V}_A) \le \sum_{i=0}^k \binom{n}{i}$.

## Main declarations

- **Chamber decomposition and glued realization**:
  - `Papers.arxiv_2604_02480.isConvexPolyhedron_closure_face`,
    `Papers.arxiv_2604_02480.faceDim_eq_finrank_of_isOpen`,
    `Papers.arxiv_2604_02480.iUnion_closure_faceOfDim_eq_univ`,
    `Papers.arxiv_2604_02480.exists_arrangementCompatible_realization`,
    `Papers.arxiv_2604_02480.exists_arrangementCompatible_realization_of_affineBasis`,
    `Papers.arxiv_2604_02480.exists_fanCompatible_realization`,
    `Papers.arxiv_2604_02480.fanCPWLSubmodule_eq_arrangementCPWLSubmodule`.
- **Finite-dimensionality and dimension bounds**:
  - `Papers.arxiv_2604_02480.finite_arrangementCPWLSubmodule`,
    `Papers.arxiv_2604_02480.finrank_arrangementCPWLSubmodule_le_circuitSpace`,
    `Papers.arxiv_2604_02480.finrank_arrangementCPWLSubmodule_le_of_indepSupport`.

## Source correspondence

In `main.tex`:

- Section 3.2 (`lines 271–330`):
  `isConvexPolyhedron_closure_face`, `iUnion_closure_faceOfDim_eq_univ`,
  `exists_arrangementCompatible_realization`,
  `exists_arrangementCompatible_realization_of_affineBasis`, `exists_fanCompatible_realization`,
  `fanCPWLSubmodule_eq_arrangementCPWLSubmodule`.
- Section 3.3 (`lines 354–384`): `finite_arrangementCPWLSubmodule`,
  `finrank_arrangementCPWLSubmodule_le_circuitSpace`,
  `finrank_arrangementCPWLSubmodule_le_of_indepSupport`.

## Formalization Notes

- **Local affine realizability and overlap compatibility (`lines 271–325`)**: Global realization
  requires both local affine realizability on
  each chamber closure `closure K.1.1` and indicator-spanning on pairwise overlaps
  `closure K₁.1.1 ∩ closure K₂.1.1`.
- **Codomain and dimension bounds (`lines 282, 354–384`)**:
  Bounding `dim(V_A)` by `dim(F_M)` or `\sum_{i=0}^k \binom{n}{i}` requires `setFunOf` to map
  `arrangementCPWLSubmodule A` into `circuitSpace M` (respectively `indepSupportSpace
  (discriminantalMatroid n k)`) together with full chamber indicator span.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_02480

/-! ### 1. Chamber Closures and Glued Realization Theorem -/

section Realization

/-- The closure of every face `F : HyperplaneArrangement.Face A` of a finite arrangement `A` is a
convex polyhedron, defined by the non-strict sign inequalities of `A` on `F`. -/
theorem isConvexPolyhedron_closure_face {ι : Type*} [Finite ι] {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (F : HyperplaneArrangement.Face A) :
    TauCeti.IsConvexPolyhedron (closure F.1) := by
  classical
  let σ : ι → SignType := HyperplaneArrangement.signOfFace A F
  let faceAffine (i : ι) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    ⟨(A i).1.toAffineMap - AffineMap.const ℝ (Fin n → ℝ) (A i).2,
      (A i).1.continuous_of_finiteDimensional.sub continuous_const⟩
  have hfaceAffine (i : ι) (x : Fin n → ℝ) :
      faceAffine i x = HyperplaneArrangement.eval (A i) x :=
    rfl
  let g : ι ⊕ ι → (Fin n → ℝ) →ᴬ[ℝ] ℝ := fun s ↦ match s with
    | Sum.inl i => match σ i with
      | 0 => faceAffine i
      | 1 => -faceAffine i
      | -1 => faceAffine i
    | Sum.inr i => match σ i with
      | 0 => -faceAffine i
      | 1 => -faceAffine i
      | -1 => faceAffine i
  have hP : {x : Fin n → ℝ | ∀ s, g s x ≤ 0} =
      {x : Fin n → ℝ | ∀ i, match σ i with
        | 0 => HyperplaneArrangement.eval (A i) x = 0
        | 1 => 0 ≤ HyperplaneArrangement.eval (A i) x
        | -1 => HyperplaneArrangement.eval (A i) x ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Sum.forall, g]
    refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · have ha1 := h1 i
      have ha2 := h2 i
      cases hσ : σ i with
      | zero =>
        rw [hσ] at ha1 ha2
        change faceAffine i x ≤ 0 at ha1
        change -(faceAffine i x) ≤ 0 at ha2
        rw [hfaceAffine] at ha1 ha2
        linarith
      | pos =>
        rw [hσ] at ha1
        change -(faceAffine i x) ≤ 0 at ha1
        rw [hfaceAffine] at ha1
        linarith
      | neg =>
        rw [hσ] at ha1
        change faceAffine i x ≤ 0 at ha1
        rw [hfaceAffine] at ha1
        exact ha1
    · have hi := h i
      cases hσ : σ i with
      | zero =>
        rw [hσ] at hi
        change faceAffine i x ≤ 0
        rw [hfaceAffine]; linarith
      | pos =>
        rw [hσ] at hi
        change -(faceAffine i x) ≤ 0
        rw [hfaceAffine]; linarith
      | neg =>
        rw [hσ] at hi
        change faceAffine i x ≤ 0
        rw [hfaceAffine]; exact hi
    · have hi := h i
      cases hσ : σ i with
      | zero =>
        rw [hσ] at hi
        change -(faceAffine i x) ≤ 0
        rw [hfaceAffine]; linarith
      | pos =>
        rw [hσ] at hi
        change -(faceAffine i x) ≤ 0
        rw [hfaceAffine]; linarith
      | neg =>
        rw [hσ] at hi
        change faceAffine i x ≤ 0
        rw [hfaceAffine]; exact hi
  have hpoly : TauCeti.IsConvexPolyhedron {x : Fin n → ℝ | ∀ s, g s x ≤ 0} :=
    TauCeti.isConvexPolyhedron_setOf_forall g
  have hcl : closure F.1 = {x : Fin n → ℝ | ∀ s, g s x ≤ 0} := by
    refine subset_antisymm ?_ ?_
    · refine hpoly.isClosed.closure_subset_iff.mpr fun x hx ↦ ?_
      rw [hP, Set.mem_ofPred_eq]
      intro i
      have hxi : SignType.sign (HyperplaneArrangement.eval (A i) x) = σ i := by
        simpa [σ] using (congrFun (HyperplaneArrangement.signOfFace_eq_signVector hx) i).symm
      cases hσ : σ i with
      | zero => exact sign_eq_zero_iff.mp (hxi.trans hσ)
      | pos => exact (sign_eq_one_iff.mp (hxi.trans hσ)).le
      | neg => exact (sign_eq_neg_one_iff.mp (hxi.trans hσ)).le
    · intro x hx
      rw [hP, Set.mem_ofPred_eq] at hx
      obtain ⟨x₀, hx₀⟩ := F.2.1
      have hconv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • x + t • x₀ ∈ F.1 := by
        intro t ht
        rw [← HyperplaneArrangement.faceOfSign_signOfFace A F]
        change HyperplaneArrangement.signVector A ((1 - t) • x + t • x₀) = σ
        funext i
        rw [HyperplaneArrangement.signVector_apply,
          HyperplaneArrangement.eval_convex_combo (A i) (by ring)]
        have hxi := hx i
        have hx₀i : SignType.sign (HyperplaneArrangement.eval (A i) x₀) = σ i := by
          simpa [σ] using (congrFun (HyperplaneArrangement.signOfFace_eq_signVector hx₀) i).symm
        cases hσ : σ i with
        | zero =>
          rw [hσ] at hxi
          have hx₀0 : HyperplaneArrangement.eval (A i) x₀ = 0 := sign_eq_zero_iff.mp (hx₀i.trans hσ)
          simp [hxi, hx₀0]
        | pos =>
          rw [hσ] at hxi
          have hx₀p : 0 < HyperplaneArrangement.eval (A i) x₀ :=
            sign_eq_one_iff.mp (hx₀i.trans hσ)
          rw [SignType.pos_eq_one, sign_eq_one_iff]
          nlinarith [ht.1, ht.2]
        | neg =>
          rw [hσ] at hxi
          have hx₀n : HyperplaneArrangement.eval (A i) x₀ < 0 :=
            sign_eq_neg_one_iff.mp (hx₀i.trans hσ)
          rw [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
          nlinarith [ht.1, ht.2]
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun m : ℕ ↦ (1 - (1 / ((m : ℝ) + 2))) • x + (1 / ((m : ℝ) + 2)) • x₀,
        fun m ↦ ?_, ?_⟩
      · refine hconv _ ⟨by positivity, ?_⟩
        rw [div_lt_one (by positivity)]
        linarith
      · have htend : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2))
            Filter.atTop (nhds 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat 1)).congr fun m ↦ by
              simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
              rw [add_assoc, one_add_one_eq_two]
        have h1 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) - 1 / ((m : ℝ) + 2))
            Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub htend
        have hlim :=
          (h1.smul (tendsto_const_nhds (x := x))).add (htend.smul (tendsto_const_nhds (x := x₀)))
        simpa [one_smul, zero_smul, add_zero] using hlim
  exact hcl ▸ hpoly

/-- Any open face of a hyperplane arrangement in `Fin n → ℝ` has full affine dimension `n`. -/
theorem faceDim_eq_finrank_of_isOpen {ι : Type*} {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (F : HyperplaneArrangement.Face A)
    (hopen : IsOpen F.1) : HyperplaneArrangement.faceDim F.1 = n := by
  refine le_antisymm ?_ ?_
  · simpa [Module.finrank_fin_fun] using HyperplaneArrangement.faceDim_le_finrank F.1
  · obtain ⟨x₀, hx₀⟩ := F.2.1
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
    have hbox : (fun w : Fin n → ℝ ↦ x₀ + (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) w) ''
        Set.pi Set.univ (fun _ ↦ Set.Ioo (-(r / 2)) (r / 2)) ⊆ F.1 := by
      rintro _ ⟨w, hw, rfl⟩
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_)
        (half_lt_self hr)
      exact (abs_lt.mpr (hw i (Set.mem_univ i))).le
    exact HyperplaneArrangement.le_faceDim_of_translate_openBox Function.injective_id x₀
      (fun _ ↦ by linarith) hbox

/-- For any finite proper hyperplane arrangement `A` in `Fin n → ℝ` (`∀ i, (A i).1 ≠ 0`), the
closures of its full-dimensional faces cover `Fin n → ℝ`. -/
theorem iUnion_closure_faceOfDim_eq_univ {ι : Type*} [Finite ι] {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hproper : ∀ i, (A i).1 ≠ 0) :
    (⋃ F : HyperplaneArrangement.FaceOfDim A n, closure F.1.1) = Set.univ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hdir : ∃ v : Fin n → ℝ, ∀ i : ι, (A i).1 v ≠ 0 := by
    have haux : ∀ s : Finset ι, ∃ v : Fin n → ℝ, ∀ i ∈ s, (A i).1 v ≠ 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
      | @insert a s ha ih =>
        obtain ⟨v, hv⟩ := ih
        obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, (A a).1 w ≠ 0 := by
          by_contra h
          push Not at h
          exact hproper a (LinearMap.ext h)
        let bad : Finset ℝ := (insert a s).image fun i ↦ -((A i).1 v) / (A i).1 w
        obtain ⟨t, -, ht⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ bad
        refine ⟨v + t • w, fun i hi ↦ ?_⟩
        rw [map_add, map_smul, smul_eq_mul]
        by_cases hiw : (A i).1 w = 0
        · rcases Finset.mem_insert.mp hi with rfl | his
          · exact (hw hiw).elim
          · rw [hiw, mul_zero, add_zero]
            exact hv i his
        · intro hzero
          exact ht (Finset.mem_image.mpr ⟨i, hi, ((eq_div_iff hiw).mpr (by linarith)).symm⟩)
    obtain ⟨v, hv⟩ := haux Finset.univ
    exact ⟨v, fun i ↦ hv i (Finset.mem_univ i)⟩
  obtain ⟨v, hv⟩ := hdir
  let badT : Finset ℝ :=
    Finset.univ.image fun i : ι ↦ -HyperplaneArrangement.eval (A i) x / (A i).1 v
  have hne : ∀ t : ℝ, t ∉ badT →
      ∀ i : ι, HyperplaneArrangement.eval (A i) (x + t • v) ≠ 0 := by
    intro t ht i heq
    rw [HyperplaneArrangement.eval_add_smul] at heq
    exact ht (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
      ((eq_div_iff (hv i)).mpr (by linarith)).symm⟩)
  have hface_open : ∀ t : ℝ, t ∉ badT →
      HyperplaneArrangement.faceDim (HyperplaneArrangement.faceAt A (x + t • v)).1 = n := by
    intro t ht
    refine faceDim_eq_finrank_of_isOpen A (HyperplaneArrangement.faceAt A (x + t • v)) ?_
    have hset : (HyperplaneArrangement.faceAt A (x + t • v)).1 =
        ⋂ i : ι, {y : Fin n → ℝ |
          0 < (if 0 < HyperplaneArrangement.eval (A i) (x + t • v) then (1 : ℝ) else -1) *
            HyperplaneArrangement.eval (A i) y} := by
      ext y
      simp only [HyperplaneArrangement.coe_faceAt, HyperplaneArrangement.mem_faceOfPoint_iff,
        funext_iff, HyperplaneArrangement.signVector_apply, Set.mem_iInter, Set.mem_ofPred_eq]
      refine forall_congr' fun i ↦ ?_
      have hti := hne t ht i
      by_cases hpos : 0 < HyperplaneArrangement.eval (A i) (x + t • v)
      · simp [hpos, sign_eq_one_iff]
      · have hneg : HyperplaneArrangement.eval (A i) (x + t • v) < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) hti
        simp [hpos, hneg, sign_eq_neg_one_iff]
    rw [hset]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
    exact continuous_const.mul ((A i).1.continuous_of_finiteDimensional.sub continuous_const)
  have hseq : ∀ N : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((N : ℝ) + 1) ∧ t ∉ badT := by
    intro N
    have hinf : (Set.Ioo (0 : ℝ) (1 / ((N : ℝ) + 1))).Infinite :=
      Set.Ioo_infinite (by positivity)
    obtain ⟨t, htIoo, htbad⟩ := hinf.exists_notMem_finset badT
    exact ⟨t, htIoo.1, htIoo.2, htbad⟩
  choose seq hseq_pos hseq_lt hseq_bad using hseq
  let fseq : ℕ → HyperplaneArrangement.FaceOfDim A n :=
    fun m ↦ ⟨HyperplaneArrangement.faceAt A (x + seq m • v), hface_open (seq m) (hseq_bad m)⟩
  obtain ⟨F, hFinf⟩ := Finite.exists_infinite_fiber fseq
  refine Set.mem_iUnion.mpr ⟨F, ?_⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / (‖v‖ + 1) by positivity)
  have hinfN : (fseq ⁻¹' {F} ∩ Set.Ici (N + 1)).Nonempty := by
    by_contra hnone
    rw [Set.not_nonempty_iff_eq_empty] at hnone
    have hsub : (fseq ⁻¹' {F} : Set ℕ) ⊆ Finset.range (N + 1) := fun m hm ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      rw [not_lt] at hge
      have hmem : m ∈ fseq ⁻¹' {F} ∩ Set.Ici (N + 1) := ⟨hm, Set.mem_Ici.mpr hge⟩
      rw [hnone] at hmem
      exact hmem
    exact hFinf.not_finite ((Finset.finite_toSet (Finset.range (N + 1))).subset hsub)
  obtain ⟨m, hmF, hmge⟩ := hinfN
  have hmemF : x + seq m • v ∈ F.1.1 := by
    have hFm : fseq m = F := hmF
    rw [← hFm]
    exact HyperplaneArrangement.self_mem_faceOfPoint A (x + seq m • v)
  refine ⟨x + seq m • v, hball ?_, hmemF⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (hseq_pos m).le]
  have hm_lt : seq m < 1 / ((N : ℝ) + 1) := by
    refine (hseq_lt m).trans_le ?_
    have hm_le : N ≤ m := le_trans (Nat.le_succ N) (Set.mem_Ici.mp hmge)
    have hle : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm_le
    exact one_div_le_one_div_of_le (by positivity) hle
  have hbound : (1 / ((N : ℝ) + 1)) * ‖v‖ < ε := by
    have h1 : (1 / ((N : ℝ) + 1)) * (‖v‖ + 1) < ε := by
      have hpos : 0 < ‖v‖ + 1 := by positivity
      exact (lt_div_iff₀ hpos).mp hN
    have h2 : (1 / ((N : ℝ) + 1)) * ‖v‖ ≤ (1 / ((N : ℝ) + 1)) * (‖v‖ + 1) := by
      have hnn : 0 ≤ (1 : ℝ) / ((N : ℝ) + 1) := by positivity
      nlinarith
    linarith
  have hmul : seq m * ‖v‖ ≤ (1 / ((N : ℝ) + 1)) * ‖v‖ :=
    mul_le_mul_of_nonneg_right hm_lt.le (norm_nonneg v)
  exact hmul.trans_lt hbound

/-- Repaired `\label{thm:indicator}` realization theorem on a finite proper hyperplane
arrangement: if `F : Finset (Fin n) → ℝ` admits an affine interpolant on the indicator set of each
full-dimensional chamber closure, and the indicator vectors on every pairwise overlap
`closure F₁.1.1 ∩ closure F₂.1.1` affinely span `closure F₁.1.1 ∩ closure F₂.1.1`, then `F` is
realized by an arrangement-compatible CPWL function `f ∈ arrangementCPWLSubmodule A`. -/
theorem exists_arrangementCompatible_realization {ι : Type*} [Finite ι] {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hproper : ∀ i, (A i).1 ≠ 0)
    (F : Finset (Fin n) → ℝ)
    (hlocal : ∀ K : HyperplaneArrangement.FaceOfDim A n,
      ∃ g : (Fin n → ℝ) →ᴬ[ℝ] ℝ,
        ∀ S : Finset (Fin n), indicatorVec S ∈ closure K.1.1 → g (indicatorVec S) = F S)
    (hoverlap : ∀ K₁ K₂ : HyperplaneArrangement.FaceOfDim A n,
      affineSpan ℝ (coneIndicatorSet (closure K₁.1.1 ∩ closure K₂.1.1)) =
        affineSpan ℝ (closure K₁.1.1 ∩ closure K₂.1.1)) :
    ∃ f ∈ arrangementCPWLSubmodule A, setFunOf f = F := by
  classical
  choose g hg using hlocal
  have hagree : ∀ K₁ K₂ : HyperplaneArrangement.FaceOfDim A n,
      Set.EqOn (g K₁) (g K₂) (closure K₁.1.1 ∩ closure K₂.1.1) := by
    intro K₁ K₂ x hx
    have hx_aff : x ∈ (affineSpan ℝ (closure K₁.1.1 ∩ closure K₂.1.1) : Set (Fin n → ℝ)) :=
      subset_affineSpan ℝ _ hx
    rw [← hoverlap K₁ K₂] at hx_aff
    refine eqOn_affineSpan_of_continuousAffineMap_eqOn ?_ hx_aff
    rintro _ ⟨⟨hmem1, hmem2⟩, T, rfl⟩
    exact (hg K₁ T hmem1).trans (hg K₂ T hmem2).symm
  have hcov : (Set.univ : Set (Fin n → ℝ)) ⊆
      ⋃ K : HyperplaneArrangement.FaceOfDim A n, closure K.1.1 := by
    rw [iUnion_closure_faceOfDim_eq_univ A hproper]
  let f : (Fin n → ℝ) → ℝ := fun x ↦
    let K := (Set.mem_iUnion.mp (hcov (Set.mem_univ x))).choose
    g K x
  have hf_eq : ∀ K : HyperplaneArrangement.FaceOfDim A n,
      Set.EqOn f (g K) (closure K.1.1) := by
    intro K x hx
    dsimp only [f]
    let K' := (Set.mem_iUnion.mp (hcov (Set.mem_univ x))).choose
    have hx' : x ∈ closure K'.1.1 := (Set.mem_iUnion.mp (hcov (Set.mem_univ x))).choose_spec
    exact hagree K' K ⟨hx', hx⟩
  have hf_pa : TauCeti.IsPiecewiseAffineOn f Set.univ := by
    refine TauCeti.isPiecewiseAffineOn_of_finite
      (C := fun K : HyperplaneArrangement.FaceOfDim A n ↦ closure K.1.1)
      (A := g) (fun K ↦ isConvexPolyhedron_closure_face A K.1) hcov ?_
    intro K x hx
    exact hf_eq K hx.2
  refine ⟨f, ⟨hf_pa, fun K ↦ ⟨g K, (hf_eq K).mono subset_closure⟩⟩, ?_⟩
  ext T
  rw [setFunOf_apply]
  obtain ⟨K, hKT⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (indicatorVec T)))
  rw [hf_eq K hKT, hg K T hKT]

/-- Corollary of `\label{thm:indicator}` when every full-dimensional chamber closure contains an
affine basis of `n + 1` indicator vectors (and no others), and pairwise overlaps are spanned by
their indicator vectors: every set function `F : Finset (Fin n) → ℝ` is realized. -/
theorem exists_arrangementCompatible_realization_of_affineBasis {ι : Type*} [Finite ι] {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hproper : ∀ i, (A i).1 ≠ 0)
    (Sbasis : HyperplaneArrangement.FaceOfDim A n → Fin (n + 1) → Finset (Fin n))
    (hbasis : ∀ K, AffineIndependent ℝ (fun j ↦ indicatorVec (Sbasis K j)))
    (hmem : ∀ K j, indicatorVec (Sbasis K j) ∈ closure K.1.1)
    (hexact : ∀ K (T : Finset (Fin n)), indicatorVec T ∈ closure K.1.1 → ∃ j, Sbasis K j = T)
    (hoverlap : ∀ K₁ K₂ : HyperplaneArrangement.FaceOfDim A n,
      affineSpan ℝ (coneIndicatorSet (closure K₁.1.1 ∩ closure K₂.1.1)) =
        affineSpan ℝ (closure K₁.1.1 ∩ closure K₂.1.1))
    (F : Finset (Fin n) → ℝ) :
    ∃ f ∈ arrangementCPWLSubmodule A, setFunOf f = F := by
  refine exists_arrangementCompatible_realization A hproper F (fun K ↦ ?_) hoverlap
  let _ := hmem K 0
  let p : Fin (n + 1) → (Fin n → ℝ) := fun j ↦ indicatorVec (Sbasis K j)
  have hlin : LinearIndependent ℝ (fun i : {j : Fin (n + 1) // j ≠ 0} ↦ p i.1 - p 0) := by
    simpa [vsub_eq_sub] using (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mp (hbasis K)
  have hsp :
      ⊤ ≤ Submodule.span ℝ (Set.range (fun i : {j : Fin (n + 1) // j ≠ 0} ↦ p i.1 - p 0)) := by
    rw [top_le_iff]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hlin]
    have hcard : Fintype.card {j : Fin (n + 1) // j ≠ 0} = n := by
      rw [Fintype.card_subtype_compl]
      have heq1 : Fintype.card {j : Fin (n + 1) // j = 0} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨j, hj⟩ ↦ Subtype.ext hj⟩
      rw [Fintype.card_fin, heq1, Nat.add_sub_cancel]
    rw [hcard, Module.finrank_fin_fun]
  let B : Module.Basis {j : Fin (n + 1) // j ≠ 0} ℝ (Fin n → ℝ) := Module.Basis.mk hlin hsp
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := B.constr ℝ fun i ↦ F (Sbasis K i.1) - F (Sbasis K 0)
  let g_aff : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
    L.toAffineMap + AffineMap.const ℝ (Fin n → ℝ) (F (Sbasis K 0) - L (p 0))
  let g : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    ⟨g_aff, L.continuous_of_finiteDimensional.add continuous_const⟩
  refine ⟨g, fun T hT ↦ ?_⟩
  obtain ⟨j, rfl⟩ := hexact K T hT
  have hmap : g (p j) = L (p j - p 0) + F (Sbasis K 0) := by
    change L (p j) + (F (Sbasis K 0) - L (p 0)) = L (p j - p 0) + F (Sbasis K 0)
    rw [map_sub]
    ring
  change g (p j) = F (Sbasis K j)
  rw [hmap]
  by_cases hj : j = 0
  · subst hj
    simp
  · have hB : p j - p 0 = B ⟨j, hj⟩ := by
      simp [B, Module.Basis.coe_mk]
    rw [hB, B.constr_basis]
    ring

private lemma isConvexPolyhedron_of_pointedCone_fg {n : ℕ} {σ : PointedCone ℝ (Fin n → ℝ)}
    (hσ : σ.FG) : TauCeti.IsConvexPolyhedron (σ : Set (Fin n → ℝ)) := by
  classical
  obtain ⟨S, hS⟩ := (PointedCone.fg_iff_dualFG (C := σ)).mp hσ
  let g : S → (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    fun f ↦ (-f.1.toContinuousLinearMap).toContinuousAffineMap
  have hset : (σ : Set (Fin n → ℝ)) = {x | ∀ f : S, g f x ≤ 0} := by
    ext x
    rw [← hS]
    simp [g, PointedCone.mem_dual]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- Glued indicator realization on a polyhedral fan `Δ : Convex.PolyhedralFan (Fin n → ℝ)` whose
full-dimensional cones cover `ℝ^n`. -/
theorem exists_fanCompatible_realization {n : ℕ} (Δ : Convex.PolyhedralFan (Fin n → ℝ))
    (hcov : (⋃ σ ∈ {σ ∈ Δ.cones | HyperplaneArrangement.faceDim (σ : Set (Fin n → ℝ)) = n},
      (σ : Set (Fin n → ℝ))) = Set.univ)
    (F : Finset (Fin n) → ℝ)
    (hlocal : ∀ σ ∈ Δ.cones, HyperplaneArrangement.faceDim (σ : Set (Fin n → ℝ)) = n →
      ∃ g : (Fin n → ℝ) →ᴬ[ℝ] ℝ,
        ∀ S : Finset (Fin n), indicatorVec S ∈ (σ : Set (Fin n → ℝ)) → g (indicatorVec S) = F S)
    (hoverlap : ∀ σ₁ ∈ Δ.cones, HyperplaneArrangement.faceDim (σ₁ : Set (Fin n → ℝ)) = n →
      ∀ σ₂ ∈ Δ.cones, HyperplaneArrangement.faceDim (σ₂ : Set (Fin n → ℝ)) = n →
        affineSpan ℝ (coneIndicatorSet ((σ₁ : Set (Fin n → ℝ)) ∩ (σ₂ : Set (Fin n → ℝ)))) =
          affineSpan ℝ ((σ₁ : Set (Fin n → ℝ)) ∩ (σ₂ : Set (Fin n → ℝ)))) :
    ∃ f ∈ fanCPWLSubmodule Δ, setFunOf f = F := by
  classical
  let FullCone := {σ : PointedCone ℝ (Fin n → ℝ) //
    σ ∈ Δ.cones ∧ HyperplaneArrangement.faceDim (σ : Set (Fin n → ℝ)) = n}
  have hsub : {σ : PointedCone ℝ (Fin n → ℝ) |
      σ ∈ Δ.cones ∧ HyperplaneArrangement.faceDim (σ : Set (Fin n → ℝ)) = n} ⊆ Δ.cones :=
    fun _ h ↦ h.1
  have _ : Finite FullCone := (Δ.finite_cones.subset hsub).to_subtype
  have hloc' : ∀ K : FullCone, ∃ g : (Fin n → ℝ) →ᴬ[ℝ] ℝ,
      ∀ S : Finset (Fin n), indicatorVec S ∈ (K.1 : Set (Fin n → ℝ)) → g (indicatorVec S) = F S :=
    fun K ↦ hlocal K.1 K.2.1 K.2.2
  choose g hg using hloc'
  have hagree : ∀ K₁ K₂ : FullCone,
      Set.EqOn (g K₁) (g K₂) ((K₁.1 : Set (Fin n → ℝ)) ∩ (K₂.1 : Set (Fin n → ℝ))) := by
    intro K₁ K₂ x hx
    have hx_aff : x ∈
        (affineSpan ℝ ((K₁.1 : Set (Fin n → ℝ)) ∩ (K₂.1 : Set (Fin n → ℝ))) : Set (Fin n → ℝ)) :=
      subset_affineSpan ℝ _ hx
    rw [← hoverlap K₁.1 K₁.2.1 K₁.2.2 K₂.1 K₂.2.1 K₂.2.2] at hx_aff
    refine eqOn_affineSpan_of_continuousAffineMap_eqOn ?_ hx_aff
    rintro _ ⟨⟨hmem1, hmem2⟩, T, rfl⟩
    exact (hg K₁ T hmem1).trans (hg K₂ T hmem2).symm
  have hcov' : (Set.univ : Set (Fin n → ℝ)) ⊆ ⋃ K : FullCone, (K.1 : Set (Fin n → ℝ)) := by
    intro x _
    have hx : x ∈ ⋃ σ ∈ {σ ∈ Δ.cones | HyperplaneArrangement.faceDim (σ : Set (Fin n → ℝ)) = n},
        (σ : Set (Fin n → ℝ)) := hcov.symm ▸ Set.mem_univ x
    obtain ⟨σ, ⟨hσ, hdim⟩, hxσ⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨σ, hσ, hdim⟩, hxσ⟩
  let f : (Fin n → ℝ) → ℝ := fun x ↦
    let K := (Set.mem_iUnion.mp (hcov' (Set.mem_univ x))).choose
    g K x
  have hf_eq : ∀ K : FullCone, Set.EqOn f (g K) (K.1 : Set (Fin n → ℝ)) := by
    intro K x hx
    dsimp only [f]
    let K' := (Set.mem_iUnion.mp (hcov' (Set.mem_univ x))).choose
    have hx' : x ∈ (K'.1 : Set (Fin n → ℝ)) :=
      (Set.mem_iUnion.mp (hcov' (Set.mem_univ x))).choose_spec
    exact hagree K' K ⟨hx', hx⟩
  have hf_pa : TauCeti.IsPiecewiseAffineOn f Set.univ := by
    refine TauCeti.isPiecewiseAffineOn_of_finite
      (C := fun K : FullCone ↦ (K.1 : Set (Fin n → ℝ)))
      (A := g) (fun K ↦ isConvexPolyhedron_of_pointedCone_fg (Δ.isFG K.2.1)) hcov' ?_
    intro K x hx
    exact hf_eq K hx.2
  refine ⟨f, (mem_fanCPWLSubmodule_iff Δ f).mpr ⟨hf_pa, fun σ hσ hdim ↦ ⟨g ⟨σ, hσ, hdim⟩,
    hf_eq ⟨σ, hσ, hdim⟩⟩⟩, ?_⟩
  ext T
  rw [setFunOf_apply]
  obtain ⟨K, hKT⟩ := Set.mem_iUnion.mp (hcov' (Set.mem_univ (indicatorVec T)))
  rw [hf_eq K hKT, hg K T hKT]

/-- When the full-dimensional cones of a polyhedral fan `Δ` coincide with the closures of the
full-dimensional chambers of `A`, `fanCPWLSubmodule Δ` coincides with `arrangementCPWLSubmodule A`.
-/
theorem fanCPWLSubmodule_eq_arrangementCPWLSubmodule {ι : Type*} {n : ℕ}
    (Δ : Convex.PolyhedralFan (Fin n → ℝ)) (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ)
    (hfan : ∀ σ ∈ Δ.cones, HyperplaneArrangement.faceDim (σ : Set (Fin n → ℝ)) = n →
      ∃ K : HyperplaneArrangement.FaceOfDim A n, (σ : Set (Fin n → ℝ)) = closure K.1.1)
    (harr : ∀ K : HyperplaneArrangement.FaceOfDim A n,
      ∃ σ ∈ Δ.cones, HyperplaneArrangement.faceDim (σ : Set (Fin n → ℝ)) = n ∧
        (σ : Set (Fin n → ℝ)) = closure K.1.1) :
    fanCPWLSubmodule Δ = arrangementCPWLSubmodule A := by
  ext f
  rw [mem_fanCPWLSubmodule_iff, mem_arrangementCPWLSubmodule_iff,
    isFanCompatible_iff, isArrangementCompatible_iff]
  refine and_congr_right fun hpa ↦ ⟨fun h K ↦ ?_, fun h σ hσ hdim ↦ ?_⟩
  · obtain ⟨σ, hσ, hdim, hcl⟩ := harr K
    obtain ⟨g, hg⟩ := h σ hσ hdim
    exact ⟨g, fun x hx ↦ hg (hcl ▸ subset_closure hx)⟩
  · obtain ⟨K, hcl⟩ := hfan σ hσ hdim
    obtain ⟨g, hg⟩ := (IsArrangementCompatible.eqOn_closure ⟨hpa, h⟩ K)
    exact ⟨g, hcl ▸ hg⟩

/-! ### 2. Finite-Dimensionality and Dimension Bounds for `V_A` -/

private lemma faceOfDim_affineSpan_eq_top {ι : Type*} {n : ℕ}
    {A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ} (K : HyperplaneArrangement.FaceOfDim A n) :
    affineSpan ℝ K.1.1 = ⊤ := by
  have hdir : vectorSpan ℝ K.1.1 = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hk := K.2
    rw [HyperplaneArrangement.faceDim_def] at hk
    rw [hk, Module.finrank_fin_fun]
  obtain ⟨x₀, hx₀⟩ := K.1.2.1
  rw [eq_top_iff]
  intro x _
  have hxdir : x -ᵥ x₀ ∈ (affineSpan ℝ K.1.1).direction := by
    rw [direction_affineSpan, hdir]; trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction hxdir (subset_affineSpan ℝ _ hx₀)

/-- For any finite proper hyperplane arrangement `A`, `arrangementCPWLSubmodule A` is
finite-dimensional over `ℝ`. -/
theorem finite_arrangementCPWLSubmodule {ι : Type*} [Finite ι] {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hproper : ∀ i, (A i).1 ≠ 0) :
    Module.Finite ℝ (arrangementCPWLSubmodule A) := by
  classical
  have huniq : ∀ {f : (Fin n → ℝ) → ℝ} (K : HyperplaneArrangement.FaceOfDim A n)
      {g₁ g₂ : (Fin n → ℝ) →ᴬ[ℝ] ℝ},
      Set.EqOn f g₁ K.1.1 → Set.EqOn f g₂ K.1.1 → g₁ = g₂ := by
    intro f K g₁ g₂ h₁ h₂
    exact eq_of_affine_eqOn_affineSpan_eq_top (faceOfDim_affineSpan_eq_top K)
      fun x hx ↦ (h₁ hx).symm.trans (h₂ hx)
  let piece (f : arrangementCPWLSubmodule A) (K : HyperplaneArrangement.FaceOfDim A n) :
      (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    Classical.choose (f.2.2 K)
  have hpiece (f : arrangementCPWLSubmodule A) (K : HyperplaneArrangement.FaceOfDim A n) :
      Set.EqOn f.1 (piece f K) K.1.1 :=
    Classical.choose_spec (f.2.2 K)
  let ψ : arrangementCPWLSubmodule A →ₗ[ℝ]
      (HyperplaneArrangement.FaceOfDim A n → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) :=
    { toFun := fun f K ↦ ((piece f K).contLinear.toLinearMap, piece f K 0)
      map_add' := fun f₁ f₂ ↦ by
        refine funext fun K ↦ ?_
        have hadd : piece (f₁ + f₂) K = piece f₁ K + piece f₂ K :=
          huniq K (hpiece (f₁ + f₂) K) fun x hx ↦ by
            simp [hpiece f₁ K hx, hpiece f₂ K hx]
        rw [hadd]
        exact Prod.ext (LinearMap.ext fun v ↦ rfl) rfl
      map_smul' := fun c f ↦ by
        refine funext fun K ↦ ?_
        have hsm : piece (c • f) K = c • piece f K :=
          huniq K (hpiece (c • f) K) fun x hx ↦ by
            simp [hpiece f K hx]
        rw [hsm]
        exact Prod.ext (LinearMap.ext fun v ↦ rfl) rfl }
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro f hf0
    ext x
    have hcov : x ∈ ⋃ K : HyperplaneArrangement.FaceOfDim A n, closure K.1.1 := by
      rw [iUnion_closure_faceOfDim_eq_univ A hproper]; exact Set.mem_univ x
    obtain ⟨K, hKx⟩ := Set.mem_iUnion.mp hcov
    have hK : ψ f K = 0 := congr_fun hf0 K
    have hlin : (piece f K).contLinear = 0 := by
      ext v
      exact congrArg (fun p : ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ ↦ p.1 v) hK
    have hconst : piece f K 0 = 0 := congrArg Prod.snd hK
    have hcl : Set.EqOn f.1 (piece f K) (closure K.1.1) :=
      (hpiece f K).closure f.2.continuous (piece f K).continuous
    have hg0 : piece f K x = 0 := by
      have hm := (piece f K).map_vadd 0 x
      simp only [vadd_eq_add, add_zero, hlin, zero_apply, hconst] at hm
      exact hm
    exact (hcl hKx).trans hg0
  exact Module.Finite.of_injective ψ hψ

private lemma setFunOf_injective_of_span {ι : Type*} [Finite ι] {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hproper : ∀ i, (A i).1 ≠ 0)
    (hspan : ∀ K : HyperplaneArrangement.FaceOfDim A n,
      affineSpan ℝ (coneIndicatorSet (closure K.1.1)) = ⊤) :
    Function.Injective (fun f : arrangementCPWLSubmodule A ↦ setFunOf f.1) := by
  intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hfeq
  ext x
  have hdiff : f₁ - f₂ ∈ arrangementCPWLSubmodule A :=
    (arrangementCPWLSubmodule A).sub_mem hf₁ hf₂
  have hF0 : setFunOf (f₁ - f₂) = 0 := by
    ext T
    have hT := congr_fun hfeq T
    simpa [setFunOf_apply] using sub_eq_zero.mpr hT
  have hcov : x ∈ ⋃ K : HyperplaneArrangement.FaceOfDim A n, closure K.1.1 := by
    rw [iUnion_closure_faceOfDim_eq_univ A hproper]; exact Set.mem_univ x
  obtain ⟨K, hKx⟩ := Set.mem_iUnion.mp hcov
  obtain ⟨g, hg⟩ := hdiff.eqOn_closure K
  have hg0 : g = 0 := by
    refine eq_of_affine_eqOn_affineSpan_eq_top (hspan K) ?_
    rintro _ ⟨hmem, T, rfl⟩
    calc
      g (indicatorVec T) = (f₁ - f₂) (indicatorVec T) := (hg hmem).symm
      _ = setFunOf (f₁ - f₂) T := rfl
      _ = 0 := congr_fun hF0 T
  have hsub0 : (f₁ - f₂) x = 0 := by
    calc
      (f₁ - f₂) x = g x := hg hKx
      _ = 0 := by rw [hg0]; rfl
  exact sub_eq_zero.mp hsub0

/-- Repaired Section 3.3 inequality `\dim(V_A) \le \dim(F_M)`: if `setFunOf` maps
`arrangementCPWLSubmodule A` into `circuitSpace M` and every full-dimensional chamber closure
has `coneIndicatorSet (closure K.1.1)` affinely spanning `ℝ^n`, then
`dim(arrangementCPWLSubmodule A) ≤ dim(circuitSpace M)`. -/
theorem finrank_arrangementCPWLSubmodule_le_circuitSpace {ι : Type*} [Finite ι] {n : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hproper : ∀ i, (A i).1 ≠ 0) (M : Matroid (Fin n))
    (hmaps : ∀ f ∈ arrangementCPWLSubmodule A, setFunOf f ∈ circuitSpace M)
    (hspan : ∀ K : HyperplaneArrangement.FaceOfDim A n,
      affineSpan ℝ (coneIndicatorSet (closure K.1.1)) = ⊤) :
    Module.finrank ℝ (arrangementCPWLSubmodule A) ≤ Module.finrank ℝ (circuitSpace M) := by
  let φ : arrangementCPWLSubmodule A →ₗ[ℝ] circuitSpace M :=
    { toFun := fun f ↦ ⟨setFunOf f.1, hmaps f.1 f.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective φ := fun f₁ f₂ h ↦
    setFunOf_injective_of_span A hproper hspan (congrArg Subtype.val h)
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- Repaired Section 3.3 dimension bound: if `setFunOfLinearMap n` maps `arrangementCPWLSubmodule A`
into `indepSupportSpace (discriminantalMatroid n k)` and every full-dimensional chamber closure
has `coneIndicatorSet (closure K.1.1)` affinely spanning `ℝ^n` (making `setFunOf` injective on
`arrangementCPWLSubmodule A`), then
`dim(arrangementCPWLSubmodule A) ≤ ∑ i ∈ Finset.range (k + 1), Nat.choose n i`. -/
theorem finrank_arrangementCPWLSubmodule_le_of_indepSupport {ι : Type*} [Finite ι] {n k : ℕ}
    (A : ι → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hproper : ∀ i, (A i).1 ≠ 0)
    (hmaps : ∀ f ∈ arrangementCPWLSubmodule A,
      setFunOf f ∈ indepSupportSpace (discriminantalMatroid n k))
    (hspan : ∀ K : HyperplaneArrangement.FaceOfDim A n,
      affineSpan ℝ (coneIndicatorSet (closure K.1.1)) = ⊤) :
    Module.finrank ℝ (arrangementCPWLSubmodule A) ≤
      ∑ i ∈ Finset.range (k + 1), Nat.choose n i := by
  let φ : arrangementCPWLSubmodule A →ₗ[ℝ] indepSupportSpace (discriminantalMatroid n k) :=
    { toFun := fun f ↦ ⟨setFunOf f.1, hmaps f.1 f.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective φ := fun f₁ f₂ h ↦
    setFunOf_injective_of_span A hproper hspan (congrArg Subtype.val h)
  have hle : Module.finrank ℝ (arrangementCPWLSubmodule A) ≤
      Module.finrank ℝ (indepSupportSpace (discriminantalMatroid n k)) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_indepSupportSpace_unif] at hle

end Realization

end Papers.arxiv_2604_02480

end
