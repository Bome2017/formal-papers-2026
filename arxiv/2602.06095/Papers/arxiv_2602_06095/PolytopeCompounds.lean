module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, Eugene Sargent, "The
   {\em 4DLO} and other tubing models of $S^3$ symmetry", arXiv:2602.06095 (v2),
   https://arxiv.org/abs/2602.06095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06095.Vertices

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inscribed Tesseract and 16-Cell Compounds on the Dual 24-Cell Pair

This module builds on `Papers.«arxiv-2602.06095».Vertices` to formalize the edge graphs of the
inscribed tesseracts and 16-cells on the dual 24-cell pair `v24` and `v24Dual` in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2602.06095».tesseractEdges`, `Papers.«arxiv-2602.06095».edges24`,
  `Papers.«arxiv-2602.06095».tesseract0`, `Papers.«arxiv-2602.06095».tesseract1`,
  `Papers.«arxiv-2602.06095».tesseract2`: edge sets of chord length $1$ (inner product $1/2$),
  4-regularity and bipartiteness of `v16`, and decomposition of the 96 edges of `v24` into three
  32-edge inscribed tesseracts.
* `Papers.«arxiv-2602.06095».sixteenCellEdges`, `Papers.«arxiv-2602.06095».v24Dual0`,
  `Papers.«arxiv-2602.06095».v24Dual1`, `Papers.«arxiv-2602.06095».v24Dual2`: 16-cell edge graph
  (orthogonal unit pairs, chord length $\sqrt{2}$), 6-regularity, and partitioning of `v24` and
  `v24Dual` into two dual compounds of three 16-cells.
* `Papers.«arxiv-2602.06095».sphericalMidpoint`, `Papers.«arxiv-2602.06095».edgeSphericalMidpoint`:
  bijection between the 24 spherical midpoints of `v8` edges and `v24Dual`, and dual bijection
  on the three 16-cell compounds (`24 + 24 + 24 = 72` edges total).
* `Papers.«arxiv-2602.06095».geodesicQuarterArc`, `Papers.«arxiv-2602.06095».edgeGeodesicArc`,
  `Papers.«arxiv-2602.06095».sixteenCellGeodesicLocus`,
  `Papers.«arxiv-2602.06095».compound16CellGeodesicLocus_v24_eq_v24Dual`: spherical great-circle
  quarter-arcs between orthogonal unit quaternions and equality of the 16-cell compound geodesic
  edge loci of `v24` and `v24Dual` on $S^3$.

## Source correspondence

* `4DLO_bridges.tex`, lines 185–208, 258, 265–271 in
  `arXiv:2602.06095v2`.
-/

public section

open scoped Quaternion InnerProductSpace

namespace Papers.arxiv_2602_06095

/-! ### Edge Sets of the Tesseract and Three Inscribed Tesseracts in the 24-Cell -/

/-- The finite set of unordered edges (`Sym2 ℍ`) on a vertex set `V` determined by a symmetric
adjacency predicate `adj : ℍ → ℍ → Prop`. -/
private noncomputable def sym2Edges (V : Finset ℍ) (adj : ℍ → ℍ → Prop) : Finset (Sym2 ℍ) := by
  classical exact V.sym2.filter (Sym2.lift ⟨fun p q => adj p q ∧ adj q p, fun _ _ => by
    ext; exact and_comm⟩)

/-- Unordered pairs of vertices in `V` with inner product `1/2` (equivalently chord length `1`
on the unit sphere), forming the edge set of an inscribed tesseract on `v16` or of the 24-cell
on `v24`. -/
noncomputable def tesseractEdges (V : Finset ℍ) : Finset (Sym2 ℍ) :=
  sym2Edges V fun p q => ⟪p, q⟫_ℝ = 1 / 2

/-- The 96 edges of the vertex-down 24-cell `v24`. -/
noncomputable def edges24 : Finset (Sym2 ℍ) :=
  tesseractEdges v24

/-- First inscribed tesseract in `v24`, spanning `v16Plus ∪ v16Minus = v16`. -/
noncomputable def tesseract0 : Finset ℍ := v16

/-- Second inscribed tesseract in `v24`, spanning `v8 ∪ v16Plus`. -/
noncomputable def tesseract1 : Finset ℍ := by classical exact v8 ∪ v16Plus

/-- Third inscribed tesseract in `v24`, spanning `v8 ∪ v16Minus`. -/
noncomputable def tesseract2 : Finset ℍ := by classical exact v8 ∪ v16Minus

theorem tesseract0_def : tesseract0 = v16 := by rfl
theorem tesseract1_def : tesseract1 = (by classical exact v8 ∪ v16Plus) := by rfl
theorem tesseract2_def : tesseract2 = (by classical exact v8 ∪ v16Minus) := by rfl

@[simp, grind =] theorem mem_tesseractEdges_iff {V : Finset ℍ} {p q : ℍ} :
    s(p, q) ∈ tesseractEdges V ↔ p ∈ V ∧ q ∈ V ∧ ⟪p, q⟫_ℝ = 1 / 2 := by
  classical
  simp only [tesseractEdges, sym2Edges, Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff,
    Sym2.lift_mk]
  constructor
  · rintro ⟨hmem, hip, _⟩
    exact ⟨hmem p (Or.inl rfl), hmem q (Or.inr rfl), hip⟩
  · rintro ⟨hp, hq, hip⟩
    refine ⟨?_, hip, by rw [real_inner_comm, hip]⟩
    rintro x (rfl | rfl) <;> assumption

/-- On unit quaternions, inner product `1/2` is equivalent to Euclidean chord length `1`. -/
theorem norm_sub_eq_one_iff_inner_eq_half {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p - q‖ = 1 ↔ ⟪p, q⟫_ℝ = 1 / 2 := by
  have hsq : ‖p - q‖ ^ 2 = 1 ↔ ‖p - q‖ = 1 :=
    ⟨fun h => by nlinarith [norm_nonneg (p - q)], fun h => by rw [h, one_pow]⟩
  rw [← hsq, norm_sub_sq_real, hp, hq]
  constructor <;> intro h <;> linarith

/-- Every tesseract edge inside `v16` connects a vertex in `v16Plus` to one in `v16Minus`. -/
theorem mem_v16Plus_v16Minus_of_mem_tesseractEdges {p q : ℍ}
    (he : s(p, q) ∈ tesseractEdges v16) :
    (p ∈ v16Plus ∧ q ∈ v16Minus) ∨ (p ∈ v16Minus ∧ q ∈ v16Plus) := by
  obtain ⟨hp16, hq16, hip⟩ := mem_tesseractEdges_iff.mp he
  have hp24 : p ∈ v24 := (mem_v24_iff p).mpr (Or.inl hp16)
  have hq24 : q ∈ v24 := (mem_v24_iff q).mpr (Or.inl hq16)
  have hne_ti : trialityIndex p ≠ trialityIndex q := by
    rw [← mul_star_mem_v16_iff_trialityIndex_ne hp24 hq24, ← abs_inner_eq_half_iff hp24 hq24, hip]
    norm_num
  classical
  rw [v16_def, Finset.mem_union] at hp16 hq16
  rcases hp16 with hpP | hpM <;> rcases hq16 with hqP | hqM
  · exfalso; apply hne_ti
    rw [trialityIndex_eq_one_iff.mpr hpP, trialityIndex_eq_one_iff.mpr hqP]
  · exact Or.inl ⟨hpP, hqM⟩
  · exact Or.inr ⟨hpM, hqP⟩
  · exfalso; apply hne_ti
    rw [trialityIndex_eq_two_iff.mpr hpM, trialityIndex_eq_two_iff.mpr hqM]

private lemma inner_v16_eq_half_iff {p q : ℍ} (hp : p ∈ v16) (hq : q ∈ v16) :
    ⟪p, q⟫_ℝ = 1 / 2 ↔
      (p.re ≠ q.re ∧ p.imI = q.imI ∧ p.imJ = q.imJ ∧ p.imK = q.imK) ∨
      (p.re = q.re ∧ p.imI ≠ q.imI ∧ p.imJ = q.imJ ∧ p.imK = q.imK) ∨
      (p.re = q.re ∧ p.imI = q.imI ∧ p.imJ ≠ q.imJ ∧ p.imK = q.imK) ∨
      (p.re = q.re ∧ p.imI = q.imI ∧ p.imJ = q.imJ ∧ p.imK ≠ q.imK) := by
  rcases (mem_v16_iff p).mp hp with ⟨hp0, hp1, hp2, hp3⟩
  rcases (mem_v16_iff q).mp hq with ⟨hq0, hq1, hq2, hq3⟩
  have hterm (x y : ℝ) (hx : x = 1 / 2 ∨ x = -1 / 2) (hy : y = 1 / 2 ∨ y = -1 / 2) :
      x * y = if x = y then 1 / 4 else -1 / 4 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  have hip : ⟪p, q⟫_ℝ = p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by
    rw [Quaternion.inner_def]; simp
  rw [hip, hterm p.re q.re hp0 hq0, hterm p.imI q.imI hp1 hq1, hterm p.imJ q.imJ hp2 hq2,
    hterm p.imK q.imK hp3 hq3]
  by_cases h0 : p.re = q.re <;> by_cases h1 : p.imI = q.imI <;>
    by_cases h2 : p.imJ = q.imJ <;> by_cases h3 : p.imK = q.imK <;>
    simp [h0, h1, h2, h3] <;> norm_num

private lemma tesseractEdges_degree_four_v16 {p : ℍ} (hp : p ∈ v16) :
    (by classical exact (v16.filter fun q => ⟪p, q⟫_ℝ = 1 / 2).card) = 4 := by
  classical
  rcases (mem_v16_iff p).mp hp with ⟨h0, h1, h2, h3⟩
  let flip (i : Fin 4) : ℍ := match i with
    | 0 => ⟨-p.re, p.imI, p.imJ, p.imK⟩
    | 1 => ⟨p.re, -p.imI, p.imJ, p.imK⟩
    | 2 => ⟨p.re, p.imI, -p.imJ, p.imK⟩
    | 3 => ⟨p.re, p.imI, p.imJ, -p.imK⟩
  have hflip_mem (i : Fin 4) : flip i ∈ v16.filter fun q => ⟪p, q⟫_ℝ = 1 / 2 := by
    have hn (r : ℝ) (hr : r = 1 / 2 ∨ r = -1 / 2) : -r = 1 / 2 ∨ -r = -1 / 2 := by
      rcases hr with rfl | rfl <;> norm_num
    have hv16 : flip i ∈ v16 := by
      rw [mem_v16_iff]
      fin_cases i
      · exact ⟨hn _ h0, h1, h2, h3⟩
      · exact ⟨h0, hn _ h1, h2, h3⟩
      · exact ⟨h0, h1, hn _ h2, h3⟩
      · exact ⟨h0, h1, h2, hn _ h3⟩
    have hneq (r : ℝ) (hr : r = 1 / 2 ∨ r = -1 / 2) : r ≠ -r := by
      rcases hr with rfl | rfl <;> norm_num
    refine Finset.mem_filter.mpr ⟨hv16, (inner_v16_eq_half_iff hp hv16).mpr ?_⟩
    fin_cases i
    · exact Or.inl ⟨hneq p.re h0, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, hneq p.imI h1, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hneq p.imJ h2, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hneq p.imK h3⟩))
  have hflip_inj : Function.Injective flip := by
    intro a b hab
    have hneq (r : ℝ) (hr : r = 1 / 2 ∨ r = -1 / 2) : r ≠ -r := by
      rcases hr with rfl | rfl <;> norm_num
    fin_cases a <;> fin_cases b <;> simp only [flip, QuaternionAlgebra.ext_iff] at hab <;>
      first | rfl | exact False.elim (hneq _ (by assumption) hab.1) |
        exact False.elim (hneq _ (by assumption) hab.2.1) |
        exact False.elim (hneq _ (by assumption) hab.2.2.1) |
        exact False.elim (hneq _ (by assumption) hab.2.2.2)
  have heq : (v16.filter fun q => ⟪p, q⟫_ℝ = 1 / 2) = Finset.univ.image flip := by
    ext q; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hq, hip⟩
      rcases (inner_v16_eq_half_iff hp hq).mp hip with
        ⟨hn0, he1, he2, he3⟩ | ⟨he0, hn1, he2, he3⟩ | ⟨he0, he1, hn2, he3⟩ | ⟨he0, he1, he2, hn3⟩
      · refine ⟨0, ?_⟩
        have hq0 : q.re = -p.re := by
          rcases h0 with hp0 | hp0 <;> rcases ((mem_v16_iff q).mp hq).1 with hq0' | hq0' <;>
            simp_all <;> norm_num
        ext <;> simp [flip, hq0, he1, he2, he3]
      · refine ⟨1, ?_⟩
        have hq1 : q.imI = -p.imI := by
          rcases h1 with hp1 | hp1 <;> rcases ((mem_v16_iff q).mp hq).2.1 with hq1' | hq1' <;>
            simp_all <;> norm_num
        ext <;> simp [flip, he0, hq1, he2, he3]
      · refine ⟨2, ?_⟩
        have hq2 : q.imJ = -p.imJ := by
          rcases h2 with hp2 | hp2 <;> rcases ((mem_v16_iff q).mp hq).2.2.1 with hq2' | hq2' <;>
            simp_all <;> norm_num
        ext <;> simp [flip, he0, he1, hq2, he3]
      · refine ⟨3, ?_⟩
        have hq3 : q.imK = -p.imK := by
          rcases h3 with hp3 | hp3 <;> rcases ((mem_v16_iff q).mp hq).2.2.2 with hq3' | hq3' <;>
            simp_all <;> norm_num
        ext <;> simp [flip, he0, he1, he2, hq3]
    · rintro ⟨i, rfl⟩; exact Finset.mem_filter.mp (hflip_mem i)
  rw [heq, Finset.card_image_of_injective _ hflip_inj, Finset.card_fin]

private lemma card_tesseractEdges_eq_of_bipartite {A B : Finset ℍ}
    (hdisj : Disjoint A B) (hcardA : A.card = 8)
    (hbip : ∀ {p q : ℍ},
      s(p, q) ∈ tesseractEdges (by classical exact A ∪ B) →
      (p ∈ A ∧ q ∈ B) ∨ (p ∈ B ∧ q ∈ A))
    (hdeg : ∀ p ∈ A, (by classical exact (B.filter fun q => ⟪p, q⟫_ℝ = 1 / 2).card) = 4) :
    (tesseractEdges (by classical exact A ∪ B)).card = 32 := by
  classical
  let E : Finset (ℍ × ℍ) := (A ×ˢ B).filter fun pq => ⟪pq.1, pq.2⟫_ℝ = 1 / 2
  have hE_card : E.card = 32 := by
    have hpart : E = A.biUnion fun p => (B.filter fun q => ⟪p, q⟫_ℝ = 1 / 2).map
        ⟨fun q => (p, q), fun _ _ h => (Prod.ext_iff.mp h).2⟩ := by
      ext ⟨p, q⟩
      simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨hp, hq⟩, hip⟩; exact ⟨p, hp, q, ⟨hq, hip⟩, rfl⟩
      · rintro ⟨p', hp', q', ⟨hq', hip'⟩, heq⟩
        rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; exact ⟨⟨hp', hq'⟩, hip'⟩
    rw [hpart, Finset.card_biUnion]
    · calc
        ∑ p ∈ A, ((B.filter fun q => ⟪p, q⟫_ℝ = 1 / 2).map _).card
            = ∑ p ∈ A, (B.filter fun q => ⟪p, q⟫_ℝ = 1 / 2).card := by
                refine Finset.sum_congr rfl fun p _ => Finset.card_map _
        _ = ∑ _p ∈ A, 4 := Finset.sum_congr rfl hdeg
        _ = A.card * 4 := by simp
        _ = 32 := by rw [hcardA]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨p, q⟩ hmem1 hmem2
      simp only [Finset.mem_map] at hmem1 hmem2
      rcases hmem1 with ⟨q₁, _, h1⟩; rcases hmem2 with ⟨q₂, _, h2⟩
      exact hne ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
  have hbij : E.image (fun pq => s(pq.1, pq.2)) = tesseractEdges (A ∪ B) := by
    ext e; induction e using Sym2.ind with | _ p q =>
    simp only [Finset.mem_image, E, Finset.mem_filter, Finset.mem_product, mem_tesseractEdges_iff]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hip⟩, he⟩
      rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_right _ hb, hip⟩
      · rw [real_inner_comm] at hip
        exact ⟨Finset.mem_union_right _ hb, Finset.mem_union_left _ ha, hip⟩
    · rintro ⟨hp, hq, hip⟩
      rcases hbip (mem_tesseractEdges_iff.mpr ⟨hp, hq, hip⟩) with ⟨hpA, hqB⟩ | ⟨hpB, hqA⟩
      · exact ⟨(p, q), ⟨⟨hpA, hqB⟩, hip⟩, rfl⟩
      · rw [real_inner_comm] at hip
        exact ⟨(q, p), ⟨⟨hqA, hpB⟩, hip⟩, Sym2.eq_swap⟩
  have hinj : Set.InjOn (fun pq : ℍ × ℍ => s(pq.1, pq.2)) (E : Set (ℍ × ℍ)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    have ha₁ : a₁ ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1
    have hb₂ : b₂ ∈ B := (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exfalso; exact Finset.disjoint_left.mp hdisj ha₁ hb₂
  rw [← hbij, Finset.card_image_of_injOn hinj, hE_card]

/-- The cell-down tesseract `v16` has exactly 32 edges (`tesseractEdges v16`). -/
@[simp, grind =] theorem card_tesseractEdges_v16 : (tesseractEdges v16).card = 32 := by
  classical
  have hunion : v16 = v16Plus ∪ v16Minus := v16_def
  rw [hunion]
  refine card_tesseractEdges_eq_of_bipartite disjoint_v16Plus_v16Minus card_v16Plus
    (fun he => mem_v16Plus_v16Minus_of_mem_tesseractEdges (by rwa [v16_def])) (fun p hp => ?_)
  have hp16 : p ∈ v16 := by rw [v16_def]; exact Finset.mem_union_left _ hp
  have hfilt : v16Minus.filter (fun q => ⟪p, q⟫_ℝ = 1 / 2) =
      v16.filter (fun q => ⟪p, q⟫_ℝ = 1 / 2) := by
    ext q; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hqM, hip⟩; exact ⟨by rw [v16_def]; exact Finset.mem_union_right _ hqM, hip⟩
    · rintro ⟨hq16, hip⟩
      have he : s(p, q) ∈ tesseractEdges v16 := mem_tesseractEdges_iff.mpr ⟨hp16, hq16, hip⟩
      rcases mem_v16Plus_v16Minus_of_mem_tesseractEdges he with ⟨_, hqM⟩ | ⟨hpM, _⟩
      · exact ⟨hqM, hip⟩
      · exact absurd hpM (Finset.disjoint_left.mp disjoint_v16Plus_v16Minus hp)
  rw [hfilt]; exact tesseractEdges_degree_four_v16 hp16

/-- The 32-edge subgraph on `tesseract0` (`v16`) equals `tesseractEdges tesseract0`. -/
@[simp, grind =] theorem card_tesseractEdges_tesseract0 :
    (tesseractEdges tesseract0).card = 32 := card_tesseractEdges_v16

private lemma mul_left_image_tesseractEdges {r : ℍ} (hr : ‖r‖ = 1) (V : Finset ℍ) :
    (by classical exact (tesseractEdges V).image (Sym2.map (r * ·))) =
      tesseractEdges (by classical exact V.image (r * ·)) := by
  classical
  have hisom (p q : ℍ) : ⟪r * p, r * q⟫_ℝ = ⟪p, q⟫_ℝ := by
    have hns : Quaternion.normSq r = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hr, mul_one]
    rw [Quaternion.inner_def, Quaternion.inner_def, star_mul]
    have hcomm : ((r * p) * (star q * star r)).re = ((p * star q) * (star r * r)).re := by
      simp; ring
    rw [hcomm, Quaternion.star_mul_self, hns, Quaternion.coe_one, mul_one]
  ext e; induction e using Sym2.ind with | _ a b =>
  simp only [Finset.mem_image, mem_tesseractEdges_iff]
  constructor
  · rintro ⟨e', he', hee'⟩
    induction e' using Sym2.ind with | _ p q =>
    obtain ⟨hp, hq, hip⟩ := mem_tesseractEdges_iff.mp he'
    change s(r * p, r * q) = s(a, b) at hee'
    rw [Sym2.eq_iff] at hee'
    rcases hee' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, (hisom p q).trans hip⟩
    · exact ⟨⟨q, hq, rfl⟩, ⟨p, hp, rfl⟩, by rw [real_inner_comm, hisom p q, hip]⟩
  · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hip⟩
    refine ⟨s(p, q), mem_tesseractEdges_iff.mpr ⟨hp, hq, ?_⟩, rfl⟩
    rwa [← hisom p q]

/-- Left multiplication by `omegaQuat` maps `tesseract0` (`v16`) bijectively onto `tesseract2`
(`v8 ∪ v16Minus`), and `omegaQuat ^ 2` maps `tesseract0` bijectively onto `tesseract1`
(`v8 ∪ v16Plus`). -/
theorem image_omegaQuat_mul_tesseract0 :
    (by classical exact tesseract0.image (omegaQuat * ·)) = tesseract2 := by
  classical
  rw [tesseract0_def, v16_def, Finset.image_union, image_omegaQuat_mul_v16Plus,
    image_omegaQuat_mul_v16Minus, tesseract2_def, Finset.union_comm]

theorem image_omegaQuat_sq_mul_tesseract0 :
    (by classical exact tesseract0.image (omegaQuat ^ 2 * ·)) = tesseract1 := by
  classical
  have hcomp : (v16.image (omegaQuat ^ 2 * ·)) =
      (v16.image (omegaQuat * ·)).image (omegaQuat * ·) := by
    rw [Finset.image_image]; congr 1; funext x; simp [sq, mul_assoc]
  rw [tesseract0_def, hcomp, ← tesseract0_def, image_omegaQuat_mul_tesseract0, tesseract2_def,
    Finset.image_union, image_omegaQuat_mul_v8, image_omegaQuat_mul_v16Minus, tesseract1_def,
    Finset.union_comm]

@[simp, grind =] theorem card_tesseractEdges_tesseract1 :
    (tesseractEdges tesseract1).card = 32 := by
  classical
  have hn : ‖omegaQuat ^ 2‖ = 1 := by rw [norm_pow, norm_omegaQuat, one_pow]
  rw [← image_omegaQuat_sq_mul_tesseract0, ← mul_left_image_tesseractEdges hn,
    Finset.card_image_of_injective _ (Sym2.map.injective (mul_right_injective₀ (by
      intro h; simp [h] at hn))), card_tesseractEdges_tesseract0]

@[simp, grind =] theorem card_tesseractEdges_tesseract2 :
    (tesseractEdges tesseract2).card = 32 := by
  classical
  rw [← image_omegaQuat_mul_tesseract0, ← mul_left_image_tesseractEdges norm_omegaQuat,
    Finset.card_image_of_injective _ (Sym2.map.injective (mul_right_injective₀ (by
      intro h; have hn := norm_omegaQuat; simp [h] at hn))), card_tesseractEdges_tesseract0]

/-- Disjointness of the three 32-edge inscribed tesseracts partitioning `edges24`. -/
theorem disjoint_tesseractEdges_01 :
    Disjoint (tesseractEdges tesseract0) (tesseractEdges tesseract1) := by
  rw [Finset.disjoint_left]; intro e h0 h1
  induction e using Sym2.ind with | _ p q =>
  obtain ⟨hp0, hq0, hip⟩ := mem_tesseractEdges_iff.mp h0
  obtain ⟨hp1, hq1, _⟩ := mem_tesseractEdges_iff.mp h1
  have hti : trialityIndex p ≠ trialityIndex q :=
    (mul_star_mem_v16_iff_trialityIndex_ne ((mem_v24_iff _).mpr (Or.inl hp0))
      ((mem_v24_iff _).mpr (Or.inl hq0))).mp ((abs_inner_eq_half_iff
        ((mem_v24_iff _).mpr (Or.inl hp0)) ((mem_v24_iff _).mpr (Or.inl hq0))).mp (by simp [hip]))
  classical
  rw [tesseract1_def, Finset.mem_union] at hp1 hq1
  have hpP : p ∈ v16Plus := hp1.elim
    (fun h8 => absurd h8 (Finset.disjoint_left.mp disjoint_v16_v8 hp0)) id
  have hqP : q ∈ v16Plus := hq1.elim
    (fun h8 => absurd h8 (Finset.disjoint_left.mp disjoint_v16_v8 hq0)) id
  apply hti; rw [trialityIndex_eq_one_iff.mpr hpP, trialityIndex_eq_one_iff.mpr hqP]

theorem disjoint_tesseractEdges_02 :
    Disjoint (tesseractEdges tesseract0) (tesseractEdges tesseract2) := by
  rw [Finset.disjoint_left]; intro e h0 h2
  induction e using Sym2.ind with | _ p q =>
  obtain ⟨hp0, hq0, hip⟩ := mem_tesseractEdges_iff.mp h0
  obtain ⟨hp2, hq2, _⟩ := mem_tesseractEdges_iff.mp h2
  have hti : trialityIndex p ≠ trialityIndex q :=
    (mul_star_mem_v16_iff_trialityIndex_ne ((mem_v24_iff _).mpr (Or.inl hp0))
      ((mem_v24_iff _).mpr (Or.inl hq0))).mp ((abs_inner_eq_half_iff
        ((mem_v24_iff _).mpr (Or.inl hp0)) ((mem_v24_iff _).mpr (Or.inl hq0))).mp (by simp [hip]))
  classical
  rw [tesseract2_def, Finset.mem_union] at hp2 hq2
  have hpM : p ∈ v16Minus := hp2.elim
    (fun h8 => absurd h8 (Finset.disjoint_left.mp disjoint_v16_v8 hp0)) id
  have hqM : q ∈ v16Minus := hq2.elim
    (fun h8 => absurd h8 (Finset.disjoint_left.mp disjoint_v16_v8 hq0)) id
  apply hti; rw [trialityIndex_eq_two_iff.mpr hpM, trialityIndex_eq_two_iff.mpr hqM]

theorem disjoint_tesseractEdges_12 :
    Disjoint (tesseractEdges tesseract1) (tesseractEdges tesseract2) := by
  rw [Finset.disjoint_left]; intro e h1 h2
  induction e using Sym2.ind with | _ p q =>
  obtain ⟨hp1, hq1, hip⟩ := mem_tesseractEdges_iff.mp h1
  obtain ⟨hp2, hq2, _⟩ := mem_tesseractEdges_iff.mp h2
  classical
  rw [tesseract1_def, Finset.mem_union] at hp1 hq1
  rw [tesseract2_def, Finset.mem_union] at hp2 hq2
  have hp8 : p ∈ v8 := hp1.elim id fun hpP => hp2.elim id fun hpM =>
    absurd hpM (Finset.disjoint_left.mp disjoint_v16Plus_v16Minus hpP)
  have hq8 : q ∈ v8 := hq1.elim id fun hqP => hq2.elim id fun hqM =>
    absurd hqM (Finset.disjoint_left.mp disjoint_v16Plus_v16Minus hqP)
  have hti : trialityIndex p ≠ trialityIndex q :=
    (mul_star_mem_v16_iff_trialityIndex_ne ((mem_v24_iff _).mpr (Or.inr hp8))
      ((mem_v24_iff _).mpr (Or.inr hq8))).mp ((abs_inner_eq_half_iff
        ((mem_v24_iff _).mpr (Or.inr hp8)) ((mem_v24_iff _).mpr (Or.inr hq8))).mp (by simp [hip]))
  apply hti; rw [trialityIndex_of_mem_v8 hp8, trialityIndex_of_mem_v8 hq8]

/-- The 96 edges of the 24-cell `v24` are the pairwise-disjoint union of the three 32-edge
inscribed tesseracts `tesseract0`, `tesseract1`, and `tesseract2`. -/
theorem edges24_eq_union_tesseracts :
    edges24 = (by classical exact
      (tesseractEdges tesseract0 ∪ tesseractEdges tesseract1 ∪ tesseractEdges tesseract2)) := by
  classical
  ext e; induction e using Sym2.ind with | _ p q =>
  simp only [edges24, Finset.mem_union, mem_tesseractEdges_iff]
  constructor
  · rintro ⟨hp, hq, hip⟩
    have hne : trialityIndex p ≠ trialityIndex q :=
      (mul_star_mem_v16_iff_trialityIndex_ne hp hq).mp
        ((abs_inner_eq_half_iff hp hq).mp (by simp [hip]))
    rw [mem_v24_iff, v16_def, Finset.mem_union] at hp hq
    rcases hp with (hpP | hpM) | hp8 <;> rcases hq with (hqP | hqM) | hq8
    · exact False.elim (hne (by
        rw [trialityIndex_eq_one_iff.mpr hpP, trialityIndex_eq_one_iff.mpr hqP]))
    · exact Or.inl (Or.inl ⟨by rw [tesseract0_def, v16_def]; exact Finset.mem_union_left _ hpP,
        by rw [tesseract0_def, v16_def]; exact Finset.mem_union_right _ hqM, hip⟩)
    · exact Or.inl (Or.inr ⟨by rw [tesseract1_def]; exact Finset.mem_union_right _ hpP,
        by rw [tesseract1_def]; exact Finset.mem_union_left _ hq8, hip⟩)
    · exact Or.inl (Or.inl ⟨by rw [tesseract0_def, v16_def]; exact Finset.mem_union_right _ hpM,
        by rw [tesseract0_def, v16_def]; exact Finset.mem_union_left _ hqP, hip⟩)
    · exact False.elim (hne (by
        rw [trialityIndex_eq_two_iff.mpr hpM, trialityIndex_eq_two_iff.mpr hqM]))
    · exact Or.inr ⟨by rw [tesseract2_def]; exact Finset.mem_union_right _ hpM,
        by rw [tesseract2_def]; exact Finset.mem_union_left _ hq8, hip⟩
    · exact Or.inl (Or.inr ⟨by rw [tesseract1_def]; exact Finset.mem_union_left _ hp8,
        by rw [tesseract1_def]; exact Finset.mem_union_right _ hqP, hip⟩)
    · exact Or.inr ⟨by rw [tesseract2_def]; exact Finset.mem_union_left _ hp8,
        by rw [tesseract2_def]; exact Finset.mem_union_right _ hqM, hip⟩
    · exact False.elim (hne (by rw [trialityIndex_of_mem_v8 hp8, trialityIndex_of_mem_v8 hq8]))
  · have sub0 : tesseract0 ⊆ v24 := fun x hx => (mem_v24_iff x).mpr (Or.inl hx)
    have sub1 : tesseract1 ⊆ v24 := by
      intro x hx; rw [tesseract1_def, Finset.mem_union] at hx
      exact (mem_v24_iff x).mpr (hx.elim Or.inr fun hP =>
        Or.inl (by rw [v16_def]; exact Finset.mem_union_left _ hP))
    have sub2 : tesseract2 ⊆ v24 := by
      intro x hx; rw [tesseract2_def, Finset.mem_union] at hx
      exact (mem_v24_iff x).mpr (hx.elim Or.inr fun hM =>
        Or.inl (by rw [v16_def]; exact Finset.mem_union_right _ hM))
    rintro ((⟨hp, hq, hip⟩ | ⟨hp, hq, hip⟩) | ⟨hp, hq, hip⟩)
    · exact ⟨sub0 hp, sub0 hq, hip⟩
    · exact ⟨sub1 hp, sub1 hq, hip⟩
    · exact ⟨sub2 hp, sub2 hq, hip⟩

/-- The vertex-down 24-cell `v24` has exactly 96 edges (`3 × 32`). -/
@[simp, grind =] theorem card_edges24 : edges24.card = 96 := by
  classical
  rw [edges24_eq_union_tesseracts, Finset.card_union_of_disjoint]
  · rw [Finset.card_union_of_disjoint disjoint_tesseractEdges_01, card_tesseractEdges_tesseract0,
      card_tesseractEdges_tesseract1, card_tesseractEdges_tesseract2]
  · exact Finset.disjoint_union_left.mpr ⟨disjoint_tesseractEdges_02, disjoint_tesseractEdges_12⟩

/-- Membership characterization for `edges24`: unordered pairs in `v24` with inner product `1/2`. -/
@[simp, grind =] theorem mem_edges24_iff {p q : ℍ} :
    s(p, q) ∈ edges24 ↔ p ∈ v24 ∧ q ∈ v24 ∧ ⟪p, q⟫_ℝ = 1 / 2 := by
  classical
  rw [edges24_eq_union_tesseracts, Finset.mem_union, Finset.mem_union, mem_tesseractEdges_iff,
    mem_tesseractEdges_iff, mem_tesseractEdges_iff]
  have sub0 : tesseract0 ⊆ v24 := fun x hx =>
    (mem_v24_iff x).mpr (Or.inl (tesseract0_def ▸ hx))
  have sub1 : tesseract1 ⊆ v24 := by
    intro x hx; rw [tesseract1_def, Finset.mem_union] at hx
    exact (mem_v24_iff x).mpr (hx.elim Or.inr fun hP =>
      Or.inl (by rw [v16_def]; exact Finset.mem_union_left _ hP))
  have sub2 : tesseract2 ⊆ v24 := by
    intro x hx; rw [tesseract2_def, Finset.mem_union] at hx
    exact (mem_v24_iff x).mpr (hx.elim Or.inr fun hM =>
      Or.inl (by rw [v16_def]; exact Finset.mem_union_right _ hM))
  constructor
  · rintro ((⟨hp, hq, hip⟩ | ⟨hp, hq, hip⟩) | ⟨hp, hq, hip⟩)
    · exact ⟨sub0 hp, sub0 hq, hip⟩
    · exact ⟨sub1 hp, sub1 hq, hip⟩
    · exact ⟨sub2 hp, sub2 hq, hip⟩
  · rintro ⟨hp, hq, hip⟩
    have hne : trialityIndex p ≠ trialityIndex q :=
      (mul_star_mem_v16_iff_trialityIndex_ne hp hq).mp
        ((abs_inner_eq_half_iff hp hq).mp (by simp [hip]))
    rw [mem_v24_iff, v16_def, Finset.mem_union] at hp hq
    rcases hp with (hpP | hpM) | hp8 <;> rcases hq with (hqP | hqM) | hq8
    · exact False.elim (hne (by
        rw [trialityIndex_eq_one_iff.mpr hpP, trialityIndex_eq_one_iff.mpr hqP]))
    · exact Or.inl (Or.inl ⟨by rw [tesseract0_def, v16_def]; exact Finset.mem_union_left _ hpP,
        by rw [tesseract0_def, v16_def]; exact Finset.mem_union_right _ hqM, hip⟩)
    · exact Or.inl (Or.inr ⟨by rw [tesseract1_def]; exact Finset.mem_union_right _ hpP,
        by rw [tesseract1_def]; exact Finset.mem_union_left _ hq8, hip⟩)
    · exact Or.inl (Or.inl ⟨by rw [tesseract0_def, v16_def]; exact Finset.mem_union_right _ hpM,
        by rw [tesseract0_def, v16_def]; exact Finset.mem_union_left _ hqP, hip⟩)
    · exact False.elim (hne (by
        rw [trialityIndex_eq_two_iff.mpr hpM, trialityIndex_eq_two_iff.mpr hqM]))
    · exact Or.inr ⟨by rw [tesseract2_def]; exact Finset.mem_union_right _ hpM,
        by rw [tesseract2_def]; exact Finset.mem_union_left _ hq8, hip⟩
    · exact Or.inl (Or.inr ⟨by rw [tesseract1_def]; exact Finset.mem_union_left _ hp8,
        by rw [tesseract1_def]; exact Finset.mem_union_right _ hqP, hip⟩)
    · exact Or.inr ⟨by rw [tesseract2_def]; exact Finset.mem_union_left _ hp8,
        by rw [tesseract2_def]; exact Finset.mem_union_right _ hqM, hip⟩
    · exact False.elim (hne (by rw [trialityIndex_of_mem_v8 hp8, trialityIndex_of_mem_v8 hq8]))

/-! ### Dual Compounds of Three 16-Cells, Spherical Midpoints, and Geodesic Loci -/

/-- The 24 edges of a 16-cell on a vertex set `V`: unordered orthogonal pairs (`⟪p, q⟫_ℝ = 0`),
equivalently pairs at chord length `√2` on $S^3$. -/
noncomputable def sixteenCellEdges (V : Finset ℍ) : Finset (Sym2 ℍ) :=
  sym2Edges V fun p q => ⟪p, q⟫_ℝ = 0

/-- First 16-cell in the dual 24-cell `v24Dual`: `dualShift * v8`. -/
noncomputable def v24Dual0 : Finset ℍ := by classical exact v8.image (dualShift * ·)

/-- Second 16-cell in the dual 24-cell `v24Dual`: `(dualShift * omegaQuat) * v8`. -/
noncomputable def v24Dual1 : Finset ℍ := by classical exact v8.image ((dualShift * omegaQuat) * ·)

/-- Third 16-cell in the dual 24-cell `v24Dual`: `(dualShift * omegaQuat^2) * v8`. -/
noncomputable def v24Dual2 : Finset ℍ := by
  classical exact v8.image ((dualShift * omegaQuat ^ 2) * ·)

theorem v24Dual0_def : v24Dual0 = (by classical exact v8.image (dualShift * ·)) := by rfl
theorem v24Dual1_def : v24Dual1 = (by classical exact v8.image ((dualShift * omegaQuat) * ·)) := by
  rfl
theorem v24Dual2_def :
    v24Dual2 = (by classical exact v8.image ((dualShift * omegaQuat ^ 2) * ·)) := by rfl

@[simp, grind =] theorem mem_sixteenCellEdges_iff {V : Finset ℍ} {p q : ℍ} :
    s(p, q) ∈ sixteenCellEdges V ↔ p ∈ V ∧ q ∈ V ∧ ⟪p, q⟫_ℝ = 0 := by
  classical
  simp only [sixteenCellEdges, sym2Edges, Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff,
    Sym2.lift_mk]
  constructor
  · rintro ⟨hmem, hip, _⟩; exact ⟨hmem p (Or.inl rfl), hmem q (Or.inr rfl), hip⟩
  · rintro ⟨hp, hq, hip⟩; refine ⟨?_, hip, by rw [real_inner_comm, hip]⟩
    rintro x (rfl | rfl) <;> assumption

/-- On unit quaternions, orthogonality `⟪p, q⟫_ℝ = 0` is equivalent to chord length `√2`. -/
theorem norm_sub_eq_sqrt_two_iff_inner_eq_zero {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p - q‖ = Real.sqrt 2 ↔ ⟪p, q⟫_ℝ = 0 := by
  have hsq : ‖p - q‖ ^ 2 = 2 ↔ ‖p - q‖ = Real.sqrt 2 :=
    ⟨fun h => by rw [← h, Real.sqrt_sq (norm_nonneg _)],
     fun h => by rw [h, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]⟩
  rw [← hsq, norm_sub_sq_real, hp, hq]
  constructor <;> intro h <;> linarith

/-- Every orthogonal pair in `v8` consists of two distinct basis elements `± e_a` and `± e_b`
with `a ≠ b`, giving `24` edges for the 16-cell `v8`. -/
theorem card_sixteenCellEdges_v8 : (sixteenCellEdges v8).card = 24 := by
  classical
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2
  let E : Finset ((Fin 4 × Fin 4) × Bool × Bool) := pairs ×ˢ Finset.univ
  have hpairs_card : pairs.card = 6 := by decide
  have hE_card : E.card = 24 := by rw [Finset.card_product, hpairs_card, Finset.card_univ]; decide
  let sgn : Bool → ℝ := fun b => if b then -1 else 1
  let f : (Fin 4 × Fin 4) × Bool × Bool → Sym2 ℍ :=
    fun x => s(sgn x.2.1 • quatBasis x.1.1, sgn x.2.2 • quatBasis x.1.2)
  have hf_mem (x : (Fin 4 × Fin 4) × Bool × Bool) (hx : x ∈ E) :
      f x ∈ sixteenCellEdges v8 := by
    have hlt : x.1.1 < x.1.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2
    have hs (b : Bool) (c : Fin 4) : sgn b • quatBasis c ∈ v8 := by
      cases b <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul]
      · exact quatBasis_mem_v8 c
      · exact neg_quatBasis_mem_v8 c
    refine mem_sixteenCellEdges_iff.mpr ⟨hs _ _, hs _ _, ?_⟩
    simp [real_inner_smul_left, real_inner_smul_right, inner_quatBasis, ne_of_lt hlt]
  have heq : E.image f = sixteenCellEdges v8 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e he
      rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
      exact hf_mem x hx
    · have hsub : sixteenCellEdges v8 ⊆ E.image f := by
        intro e he
        induction e using Sym2.ind with | _ p q =>
        obtain ⟨hp, hq, hip⟩ := mem_sixteenCellEdges_iff.mp he
        have hrep (r : ℍ) (hr : r ∈ v8) :
            ∃ (c : Fin 4) (b : Bool), r = sgn b • quatBasis c := by
          rcases (mem_v8_iff r).mp hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, false, by simp [sgn]⟩
          · exact ⟨0, true, by simp [sgn]⟩
          · exact ⟨1, false, by simp [sgn]⟩
          · exact ⟨1, true, by simp [sgn]⟩
          · exact ⟨2, false, by simp [sgn]⟩
          · exact ⟨2, true, by simp [sgn]⟩
          · exact ⟨3, false, by simp [sgn]⟩
          · exact ⟨3, true, by simp [sgn]⟩
        obtain ⟨a, b1, rfl⟩ := hrep p hp
        obtain ⟨b, b2, rfl⟩ := hrep q hq
        have hab : a ≠ b := by
          intro h; subst h
          simp only [real_inner_smul_left, real_inner_smul_right, inner_quatBasis, ↓reduceIte,
            mul_one] at hip
          cases b1 <;> cases b2 <;> simp [sgn] at hip
        rw [Finset.mem_image]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨((a, b), b1, b2), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.mem_univ _⟩, rfl⟩
        · exact ⟨((b, a), b2, b1), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.mem_univ _⟩, Sym2.eq_swap⟩
      exact Finset.card_le_card hsub
  have hinj : Set.InjOn f (E : Set ((Fin 4 × Fin 4) × Bool × Bool)) := by
    rintro ⟨⟨a₁, b₁⟩, s₁, t₁⟩ h₁ ⟨⟨a₂, b₂⟩, s₂, t₂⟩ h₂ hfeq
    have ha₁b₁ : a₁ < b₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2
    have ha₂b₂ : a₂ < b₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2
    have hsgn_inj : Function.Injective sgn := by
      intro x y h; cases x <;> cases y <;> simp [sgn] at h ⊢ <;> norm_num at h
    have hbasis_eq {x y : Bool} {i j : Fin 4}
        (h : sgn x • quatBasis i = sgn y • quatBasis j) : i = j ∧ x = y := by
      have hij : i = j := by
        by_contra hne
        have hip := congrArg (⟪·, quatBasis j⟫_ℝ) h
        simp only [real_inner_smul_left, inner_quatBasis, ite_eq_right_iff.mpr fun heq =>
          absurd heq hne, ↓reduceIte, mul_one] at hip
        cases y <;> simp [sgn] at hip
      subst hij
      have hsxy : sgn x = sgn y := by
        have hip := congrArg (⟪·, quatBasis i⟫_ℝ) h
        simpa [real_inner_smul_left, inner_quatBasis] using hip
      exact ⟨rfl, hsgn_inj hsxy⟩
    simp only [f, Sym2.eq_iff] at hfeq
    rcases hfeq with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · obtain ⟨rfl, rfl⟩ := hbasis_eq hL
      obtain ⟨rfl, rfl⟩ := hbasis_eq hR
      rfl
    · obtain ⟨h1, _⟩ := hbasis_eq hL
      obtain ⟨h2, _⟩ := hbasis_eq hR
      exact False.elim (lt_asymm (h1 ▸ ha₁b₁) (h2 ▸ ha₂b₂))
  rw [← heq, Finset.card_image_of_injOn hinj, hE_card]

private lemma mul_left_image_sixteenCellEdges {r : ℍ} (hr : ‖r‖ = 1) (V : Finset ℍ) :
    (by classical exact (sixteenCellEdges V).image (Sym2.map (r * ·))) =
      sixteenCellEdges (by classical exact V.image (r * ·)) := by
  classical
  have hisom (p q : ℍ) : ⟪r * p, r * q⟫_ℝ = ⟪p, q⟫_ℝ := by
    have hns : Quaternion.normSq r = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hr, mul_one]
    rw [Quaternion.inner_def, Quaternion.inner_def, star_mul]
    have hcomm : ((r * p) * (star q * star r)).re = ((p * star q) * (star r * r)).re := by
      simp; ring
    rw [hcomm, Quaternion.star_mul_self, hns, Quaternion.coe_one, mul_one]
  ext e; induction e using Sym2.ind with | _ a b =>
  simp only [Finset.mem_image, mem_sixteenCellEdges_iff]
  constructor
  · rintro ⟨e', he', hee'⟩
    induction e' using Sym2.ind with | _ p q =>
    obtain ⟨hp, hq, hip⟩ := mem_sixteenCellEdges_iff.mp he'
    change s(r * p, r * q) = s(a, b) at hee'
    rw [Sym2.eq_iff] at hee'
    rcases hee' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, (hisom p q).trans hip⟩
    · exact ⟨⟨q, hq, rfl⟩, ⟨p, hp, rfl⟩, by rw [real_inner_comm, hisom p q, hip]⟩
  · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, hip⟩
    refine ⟨s(p, q), mem_sixteenCellEdges_iff.mpr ⟨hp, hq, ?_⟩, rfl⟩
    rwa [← hisom p q]

@[simp, grind =] theorem card_v24Dual0 : v24Dual0.card = 8 := by
  classical
  rw [v24Dual0_def, Finset.card_image_of_injective _ (mul_right_injective₀ dualShift_ne_zero),
    card_v8]

@[simp, grind =] theorem card_v24Dual1 : v24Dual1.card = 8 := by
  classical
  have hne : dualShift * omegaQuat ≠ 0 := by
    intro h
    have hn : ‖dualShift * omegaQuat‖ = 1 := by simp [norm_dualShift, norm_omegaQuat]
    simp [h] at hn
  rw [v24Dual1_def, Finset.card_image_of_injective _ (mul_right_injective₀ hne), card_v8]

@[simp, grind =] theorem card_v24Dual2 : v24Dual2.card = 8 := by
  classical
  have hne : dualShift * omegaQuat ^ 2 ≠ 0 := by
    intro h
    have hn : ‖dualShift * omegaQuat ^ 2‖ = 1 := by simp [norm_dualShift, norm_omegaQuat]
    simp [h] at hn
  rw [v24Dual2_def, Finset.card_image_of_injective _ (mul_right_injective₀ hne), card_v8]

theorem v24Dual0_eq_image_dualShift :
    v24Dual0 = (by classical exact v8.image (dualShift * ·)) := by
  classical rw [v24Dual0_def]

theorem v24Dual1_eq_image_dualShift :
    v24Dual1 = (by classical exact v16Plus.image (dualShift * ·)) := by
  classical
  rw [v24Dual1_def, ← image_omegaQuat_mul_v8, Finset.image_image]
  congr 1; funext u; simp [mul_assoc]

theorem v24Dual2_eq_image_dualShift :
    v24Dual2 = (by classical exact v16Minus.image (dualShift * ·)) := by
  classical
  rw [v24Dual2_def, ← image_omegaQuat_sq_mul_v8, Finset.image_image]
  congr 1; funext u; simp [mul_assoc]

/-- `v24Dual` partitions into the three pairwise-disjoint 8-vertex 16-cells `v24Dual0`,
`v24Dual1`, `v24Dual2`. -/
theorem v24Dual_eq_union_sixteenCells :
    v24Dual = (by classical exact v24Dual0 ∪ v24Dual1 ∪ v24Dual2) := by
  classical
  have h01 : Disjoint v24Dual0 v24Dual1 := by
    rw [v24Dual0_eq_image_dualShift, v24Dual1_eq_image_dualShift, Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, heq⟩
    have hab : b = a := mul_right_injective₀ dualShift_ne_zero heq
    exact Finset.disjoint_left.mp disjoint_v16_v8
      (by rw [v16_def]; exact Finset.mem_union_left _ hb) (hab ▸ ha)
  have h02 : Disjoint v24Dual0 v24Dual2 := by
    rw [v24Dual0_eq_image_dualShift, v24Dual2_eq_image_dualShift, Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, heq⟩
    have hab : b = a := mul_right_injective₀ dualShift_ne_zero heq
    exact Finset.disjoint_left.mp disjoint_v16_v8
      (by rw [v16_def]; exact Finset.mem_union_right _ hb) (hab ▸ ha)
  have h12 : Disjoint v24Dual1 v24Dual2 := by
    rw [v24Dual1_eq_image_dualShift, v24Dual2_eq_image_dualShift, Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, heq⟩
    exact Finset.disjoint_left.mp disjoint_v16Plus_v16Minus ha
      ((mul_right_injective₀ dualShift_ne_zero heq) ▸ hb)
  have hsub : v24Dual0 ∪ v24Dual1 ∪ v24Dual2 ⊆ v24Dual := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_union] at hx
    rcases hx with (h0 | h1) | h2
    · rw [v24Dual0_eq_image_dualShift, Finset.mem_image] at h0
      rcases h0 with ⟨u, hu, rfl⟩
      exact mul_mem_v24Dual_of_v24Dual_v24 dualShift_mem_v24Dual ((mem_v24_iff _).mpr (Or.inr hu))
    · rw [v24Dual1_eq_image_dualShift, Finset.mem_image] at h1
      rcases h1 with ⟨u, hu, rfl⟩
      exact mul_mem_v24Dual_of_v24Dual_v24 dualShift_mem_v24Dual
        ((mem_v24_iff _).mpr (Or.inl (by rw [v16_def]; exact Finset.mem_union_left _ hu)))
    · rw [v24Dual2_eq_image_dualShift, Finset.mem_image] at h2
      rcases h2 with ⟨u, hu, rfl⟩
      exact mul_mem_v24Dual_of_v24Dual_v24 dualShift_mem_v24Dual
        ((mem_v24_iff _).mpr (Or.inl (by rw [v16_def]; exact Finset.mem_union_right _ hu)))
  refine Finset.eq_of_subset_of_card_le hsub ?_ |>.symm
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
    Finset.card_union_of_disjoint h01, card_v24Dual0, card_v24Dual1, card_v24Dual2, card_v24Dual]

@[simp, grind =] theorem card_sixteenCellEdges_v16Plus :
    (sixteenCellEdges v16Plus).card = 24 := by
  classical
  rw [← image_omegaQuat_mul_v8, ← mul_left_image_sixteenCellEdges norm_omegaQuat,
    Finset.card_image_of_injective _ (Sym2.map.injective (mul_right_injective₀ (by
      intro h; have hn := norm_omegaQuat; simp [h] at hn))), card_sixteenCellEdges_v8]

@[simp, grind =] theorem card_sixteenCellEdges_v16Minus :
    (sixteenCellEdges v16Minus).card = 24 := by
  classical
  have hn : ‖omegaQuat ^ 2‖ = 1 := by rw [norm_pow, norm_omegaQuat, one_pow]
  rw [← image_omegaQuat_sq_mul_v8, ← mul_left_image_sixteenCellEdges hn,
    Finset.card_image_of_injective _ (Sym2.map.injective (mul_right_injective₀ (by
      intro h; simp [h] at hn))), card_sixteenCellEdges_v8]

@[simp, grind =] theorem card_sixteenCellEdges_v24Dual0 :
    (sixteenCellEdges v24Dual0).card = 24 := by
  classical
  rw [v24Dual0_def, ← mul_left_image_sixteenCellEdges norm_dualShift,
    Finset.card_image_of_injective _ (Sym2.map.injective (mul_right_injective₀ dualShift_ne_zero)),
    card_sixteenCellEdges_v8]

@[simp, grind =] theorem card_sixteenCellEdges_v24Dual1 :
    (sixteenCellEdges v24Dual1).card = 24 := by
  classical
  have hn : ‖dualShift * omegaQuat‖ = 1 := by simp [norm_dualShift, norm_omegaQuat]
  rw [v24Dual1_def, ← mul_left_image_sixteenCellEdges hn,
    Finset.card_image_of_injective _ (Sym2.map.injective (mul_right_injective₀ (by
      intro h; simp [h] at hn))), card_sixteenCellEdges_v8]

@[simp, grind =] theorem card_sixteenCellEdges_v24Dual2 :
    (sixteenCellEdges v24Dual2).card = 24 := by
  classical
  have hn : ‖dualShift * omegaQuat ^ 2‖ = 1 := by simp [norm_dualShift, norm_omegaQuat]
  rw [v24Dual2_def, ← mul_left_image_sixteenCellEdges hn,
    Finset.card_image_of_injective _ (Sym2.map.injective (mul_right_injective₀ (by
      intro h; simp [h] at hn))), card_sixteenCellEdges_v8]

/-- Spherical midpoint $\frac{p + q}{\|p + q\|}$ of two quaternions on $S^3$. -/
@[expose] noncomputable def sphericalMidpoint (p q : ℍ) : ℍ :=
  ‖p + q‖⁻¹ • (p + q)

/-- Symmetric edge midpoint `edgeSphericalMidpoint` defined on `Sym2 ℍ`. -/
@[expose] noncomputable def edgeSphericalMidpoint : Sym2 ℍ → ℍ :=
  Sym2.lift ⟨sphericalMidpoint, fun p q => by simp [sphericalMidpoint, add_comm]⟩

theorem sphericalMidpoint_def (p q : ℍ) :
    sphericalMidpoint p q = ‖p + q‖⁻¹ • (p + q) := by rfl

@[simp, grind =] theorem edgeSphericalMidpoint_mk (p q : ℍ) :
    edgeSphericalMidpoint s(p, q) = sphericalMidpoint p q := by rfl

private lemma norm_add_eq_sqrt_two_of_orth {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hip : ⟪p, q⟫_ℝ = 0) : ‖p + q‖ = Real.sqrt 2 := by
  have hsq : ‖p + q‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, hp, hq, hip]; norm_num
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma sphericalMidpoint_orth {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hip : ⟪p, q⟫_ℝ = 0) : sphericalMidpoint p q = (1 / Real.sqrt 2) • (p + q) := by
  rw [sphericalMidpoint, norm_add_eq_sqrt_two_of_orth hp hq hip, one_div]

private lemma sphericalMidpoint_norm_one_of_orth {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hip : ⟪p, q⟫_ℝ = 0) : ‖sphericalMidpoint p q‖ = 1 := by
  rw [sphericalMidpoint, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (by rw [norm_add_eq_sqrt_two_of_orth hp hq hip]; positivity)]

private lemma sphericalMidpoint_mem_v24Dual_of_v8 {p q : ℍ} (hp : p ∈ v8) (hq : q ∈ v8)
    (hip : ⟪p, q⟫_ℝ = 0) : sphericalMidpoint p q ∈ v24Dual := by
  have hrep (r : ℍ) (hr : r ∈ v8) :
      ∃ (c : Fin 4) (s : ℝ), (s = 1 ∨ s = -1) ∧ r = s • quatBasis c := by
    rcases (mem_v8_iff r).mp hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 1, Or.inl rfl, by simp⟩
    · exact ⟨0, -1, Or.inr rfl, by simp⟩
    · exact ⟨1, 1, Or.inl rfl, by simp⟩
    · exact ⟨1, -1, Or.inr rfl, by simp⟩
    · exact ⟨2, 1, Or.inl rfl, by simp⟩
    · exact ⟨2, -1, Or.inr rfl, by simp⟩
    · exact ⟨3, 1, Or.inl rfl, by simp⟩
    · exact ⟨3, -1, Or.inr rfl, by simp⟩
  obtain ⟨a, s₁, hs₁, rfl⟩ := hrep p hp
  obtain ⟨b, s₂, hs₂, rfl⟩ := hrep q hq
  have hne : a ≠ b := by
    intro h; subst h
    simp only [real_inner_smul_left, real_inner_smul_right, inner_quatBasis, ↓reduceIte,
      mul_one] at hip
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num at hip
  rw [sphericalMidpoint_orth (norm_eq_one_of_mem_v8 hp) (norm_eq_one_of_mem_v8 hq) hip,
    mem_v24Dual_iff]
  exact ⟨a, b, hne, s₁, s₂, hs₁, hs₂, rfl⟩

/-- `edgeSphericalMidpoint` maps the 24 edges of `v8` bijectively onto `v24Dual`. -/
theorem image_edgeSphericalMidpoint_v8 :
    (by classical exact (sixteenCellEdges v8).image edgeSphericalMidpoint) = v24Dual := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
    induction e using Sym2.ind with | _ p q =>
    obtain ⟨hp, hq, hip⟩ := mem_sixteenCellEdges_iff.mp he
    exact sphericalMidpoint_mem_v24Dual_of_v8 hp hq hip
  · have hsub : v24Dual ⊆ (sixteenCellEdges v8).image edgeSphericalMidpoint := by
      intro q hq
      rcases (mem_v24Dual_iff q).mp hq with ⟨a, b, hne, s₁, s₂, hs₁, hs₂, rfl⟩
      have hsgn_mem (s : ℝ) (hs : s = 1 ∨ s = -1) (c : Fin 4) : s • quatBasis c ∈ v8 := by
        rcases hs with rfl | rfl
        · simpa using quatBasis_mem_v8 c
        · simpa using neg_quatBasis_mem_v8 c
      have hip : ⟪s₁ • quatBasis a, s₂ • quatBasis b⟫_ℝ = 0 := by
        simp [real_inner_smul_left, real_inner_smul_right, inner_quatBasis, hne]
      have hp := hsgn_mem s₁ hs₁ a
      have hq' := hsgn_mem s₂ hs₂ b
      refine Finset.mem_image.mpr ⟨s(s₁ • quatBasis a, s₂ • quatBasis b),
        mem_sixteenCellEdges_iff.mpr ⟨hp, hq', hip⟩, ?_⟩
      rw [edgeSphericalMidpoint_mk, sphericalMidpoint_orth (norm_eq_one_of_mem_v8 hp)
        (norm_eq_one_of_mem_v8 hq') hip]
    exact Finset.card_le_card hsub

/-- `edgeSphericalMidpoint` gives a bijection between the 24 edges of each 16-cell in `v24`
and `v24Dual` (each vertex of `v24Dual` is the midpoint of three edges, one from each 16-cell). -/
theorem image_edgeSphericalMidpoint_v16Plus :
    (by classical exact (sixteenCellEdges v16Plus).image edgeSphericalMidpoint) = v24Dual := by
  classical
  have heq : (sixteenCellEdges v16Plus).image edgeSphericalMidpoint =
      v24Dual.image (omegaQuat * ·) := by
    rw [← image_omegaQuat_mul_v8, ← mul_left_image_sixteenCellEdges norm_omegaQuat,
      Finset.image_image, ← image_edgeSphericalMidpoint_v8, Finset.image_image]
    refine Finset.image_congr fun e he => ?_
    induction e using Sym2.ind with | _ p q =>
    obtain ⟨hp, hq, hip⟩ := mem_sixteenCellEdges_iff.mp he
    have hp' : ‖omegaQuat * p‖ = 1 := by
      rw [norm_mul, norm_omegaQuat, norm_eq_one_of_mem_v8 hp, one_mul]
    have hq' : ‖omegaQuat * q‖ = 1 := by
      rw [norm_mul, norm_omegaQuat, norm_eq_one_of_mem_v8 hq, one_mul]
    have hip' : ⟪omegaQuat * p, omegaQuat * q⟫_ℝ = 0 := by
      rw [Quaternion.inner_def, star_mul]
      have hcomm : ((omegaQuat * p) * (star q * star omegaQuat)).re =
          ((p * star q) * (star omegaQuat * omegaQuat)).re := by
        simp; ring
      rw [hcomm, Quaternion.star_mul_self, normSq_omegaQuat, Quaternion.coe_one, mul_one,
        ← Quaternion.inner_def, hip]
    change edgeSphericalMidpoint s(omegaQuat * p, omegaQuat * q) =
      omegaQuat * edgeSphericalMidpoint s(p, q)
    rw [edgeSphericalMidpoint_mk, edgeSphericalMidpoint_mk, sphericalMidpoint_orth hp' hq' hip',
      sphericalMidpoint_orth (norm_eq_one_of_mem_v8 hp) (norm_eq_one_of_mem_v8 hq) hip,
      mul_smul_comm, mul_add]
  rw [heq]
  have hinj : Function.Injective (omegaQuat * · : ℍ → ℍ) :=
    mul_right_injective₀ (by intro h; have hn := norm_omegaQuat; simp [h] at hn)
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    exact mul_mem_v24Dual_of_v24_v24Dual omegaQuat_mem_v24 hz
  · rw [Finset.card_image_of_injective _ hinj]

theorem image_edgeSphericalMidpoint_v16Minus :
    (by classical exact (sixteenCellEdges v16Minus).image edgeSphericalMidpoint) = v24Dual := by
  classical
  have hom2_norm : ‖omegaQuat ^ 2‖ = 1 := by rw [norm_pow, norm_omegaQuat, one_pow]
  have hom2_mem : omegaQuat ^ 2 ∈ v24 := by
    rw [sq]; exact mul_mem_v24 omegaQuat_mem_v24 omegaQuat_mem_v24
  have heq : (sixteenCellEdges v16Minus).image edgeSphericalMidpoint =
      v24Dual.image (omegaQuat ^ 2 * ·) := by
    rw [← image_omegaQuat_sq_mul_v8, ← mul_left_image_sixteenCellEdges hom2_norm,
      Finset.image_image, ← image_edgeSphericalMidpoint_v8, Finset.image_image]
    refine Finset.image_congr fun e he => ?_
    induction e using Sym2.ind with | _ p q =>
    obtain ⟨hp, hq, hip⟩ := mem_sixteenCellEdges_iff.mp he
    have hp' : ‖omegaQuat ^ 2 * p‖ = 1 := by
      rw [norm_mul, hom2_norm, norm_eq_one_of_mem_v8 hp, one_mul]
    have hq' : ‖omegaQuat ^ 2 * q‖ = 1 := by
      rw [norm_mul, hom2_norm, norm_eq_one_of_mem_v8 hq, one_mul]
    have hip' : ⟪omegaQuat ^ 2 * p, omegaQuat ^ 2 * q⟫_ℝ = 0 := by
      rw [Quaternion.inner_def, star_mul]
      have hcomm : ((omegaQuat ^ 2 * p) * (star q * star (omegaQuat ^ 2))).re =
          ((p * star q) * (star (omegaQuat ^ 2) * omegaQuat ^ 2)).re := by
        simp; ring
      have hns : Quaternion.normSq (omegaQuat ^ 2) = 1 := by
        rw [map_pow, normSq_omegaQuat, one_pow]
      rw [hcomm, Quaternion.star_mul_self, hns, Quaternion.coe_one, mul_one,
        ← Quaternion.inner_def, hip]
    change edgeSphericalMidpoint s(omegaQuat ^ 2 * p, omegaQuat ^ 2 * q) =
      omegaQuat ^ 2 * edgeSphericalMidpoint s(p, q)
    rw [edgeSphericalMidpoint_mk, edgeSphericalMidpoint_mk, sphericalMidpoint_orth hp' hq' hip',
      sphericalMidpoint_orth (norm_eq_one_of_mem_v8 hp) (norm_eq_one_of_mem_v8 hq) hip,
      mul_smul_comm, mul_add]
  rw [heq]
  have hinj : Function.Injective (omegaQuat ^ 2 * · : ℍ → ℍ) :=
    mul_right_injective₀ (by intro h; simp [h] at hom2_norm)
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    exact mul_mem_v24Dual_of_v24_v24Dual hom2_mem hz
  · rw [Finset.card_image_of_injective _ hinj]

/-- Dually, `edgeSphericalMidpoint` maps the 24 edges of each 16-cell in `v24Dual` bijectively
onto `v24`. -/
private lemma image_edgeSphericalMidpoint_mul_left_v8 {r : ℍ} (hr : r ∈ v24Dual) :
    (by classical exact (sixteenCellEdges (v8.image (r * ·))).image edgeSphericalMidpoint) =
      v24 := by
  classical
  have hrn : ‖r‖ = 1 := norm_eq_one_of_mem_v24Dual hr
  have heq : (sixteenCellEdges (v8.image (r * ·))).image edgeSphericalMidpoint =
      v24Dual.image (r * ·) := by
    rw [← mul_left_image_sixteenCellEdges hrn, Finset.image_image,
      ← image_edgeSphericalMidpoint_v8, Finset.image_image]
    refine Finset.image_congr fun e he => ?_
    induction e using Sym2.ind with | _ p q =>
    obtain ⟨hp, hq, hip⟩ := mem_sixteenCellEdges_iff.mp he
    have hp' : ‖r * p‖ = 1 := by rw [norm_mul, hrn, norm_eq_one_of_mem_v8 hp, one_mul]
    have hq' : ‖r * q‖ = 1 := by rw [norm_mul, hrn, norm_eq_one_of_mem_v8 hq, one_mul]
    have hip' : ⟪r * p, r * q⟫_ℝ = 0 := by
      rw [Quaternion.inner_def, star_mul]
      have hcomm : ((r * p) * (star q * star r)).re = ((p * star q) * (star r * r)).re := by
        simp; ring
      rw [hcomm, Quaternion.star_mul_self, normSq_eq_one_of_mem_v24Dual hr, Quaternion.coe_one,
        mul_one, ← Quaternion.inner_def, hip]
    change edgeSphericalMidpoint s(r * p, r * q) = r * edgeSphericalMidpoint s(p, q)
    rw [edgeSphericalMidpoint_mk, edgeSphericalMidpoint_mk, sphericalMidpoint_orth hp' hq' hip',
      sphericalMidpoint_orth (norm_eq_one_of_mem_v8 hp) (norm_eq_one_of_mem_v8 hq) hip,
      mul_smul_comm, mul_add]
  rw [heq, image_mul_left_v24Dual_eq_v24 hr]

theorem image_edgeSphericalMidpoint_v24Dual0 :
    (by classical exact (sixteenCellEdges v24Dual0).image edgeSphericalMidpoint) = v24 := by
  classical
  have h0 : (sixteenCellEdges v24Dual0).image edgeSphericalMidpoint =
      (sixteenCellEdges (v8.image (dualShift * ·))).image edgeSphericalMidpoint := by
    rw [v24Dual0_def]
  rw [h0]
  exact image_edgeSphericalMidpoint_mul_left_v8 dualShift_mem_v24Dual

theorem image_edgeSphericalMidpoint_v24Dual1 :
    (by classical exact (sixteenCellEdges v24Dual1).image edgeSphericalMidpoint) = v24 := by
  classical
  have h1 : (sixteenCellEdges v24Dual1).image edgeSphericalMidpoint =
      (sixteenCellEdges (v8.image ((dualShift * omegaQuat) * ·))).image
        edgeSphericalMidpoint := by
    rw [v24Dual1_def]
  rw [h1]
  exact image_edgeSphericalMidpoint_mul_left_v8
    (mul_mem_v24Dual_of_v24Dual_v24 dualShift_mem_v24Dual omegaQuat_mem_v24)

theorem image_edgeSphericalMidpoint_v24Dual2 :
    (by classical exact (sixteenCellEdges v24Dual2).image edgeSphericalMidpoint) = v24 := by
  classical
  have h2 : (sixteenCellEdges v24Dual2).image edgeSphericalMidpoint =
      (sixteenCellEdges (v8.image ((dualShift * omegaQuat ^ 2) * ·))).image
        edgeSphericalMidpoint := by
    rw [v24Dual2_def]
  rw [h2]
  have hom2 : omegaQuat ^ 2 ∈ v24 := by
    rw [sq]; exact mul_mem_v24 omegaQuat_mem_v24 omegaQuat_mem_v24
  exact image_edgeSphericalMidpoint_mul_left_v8
    (mul_mem_v24Dual_of_v24Dual_v24 dualShift_mem_v24Dual hom2)

/-- Shortest great-circle quarter-arc on $S^3$ between two orthogonal unit quaternions `p` and `q`:
$\{\cos \theta \, p + \sin \theta \, q \mid \theta \in [0, \pi / 2]\}$. -/
@[expose] noncomputable def geodesicQuarterArc (p q : ℍ) : Set ℍ :=
  {x | ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), x = Real.cos θ • p + Real.sin θ • q}

theorem geodesicQuarterArc_def (p q : ℍ) :
    geodesicQuarterArc p q =
      {x | ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), x = Real.cos θ • p + Real.sin θ • q} := by rfl

theorem geodesicQuarterArc_symm (p q : ℍ) :
    geodesicQuarterArc p q = geodesicQuarterArc q p := by
  ext x; simp only [geodesicQuarterArc, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨θ, hθ, rfl⟩
  · refine ⟨Real.pi / 2 - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm]
  · refine ⟨Real.pi / 2 - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm]

/-- Symmetric great-circle geodesic edge arc for an edge in `Sym2 ℍ`. -/
@[expose] noncomputable def edgeGeodesicArc : Sym2 ℍ → Set ℍ :=
  Sym2.lift ⟨geodesicQuarterArc, geodesicQuarterArc_symm⟩

@[simp, grind =] theorem edgeGeodesicArc_mk (p q : ℍ) :
    edgeGeodesicArc s(p, q) = geodesicQuarterArc p q := by rfl

/-- The union of spherical geodesic arcs of all edges of the 16-cell on `V`. -/
noncomputable def sixteenCellGeodesicLocus (V : Finset ℍ) : Set ℍ :=
  ⋃ e ∈ sixteenCellEdges V, edgeGeodesicArc e

/-- Every point on `geodesicQuarterArc p q` for orthogonal unit quaternions lies on $S^3$. -/
theorem mem_sphere_of_mem_geodesicQuarterArc {p q x : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hip : ⟪p, q⟫_ℝ = 0) (hx : x ∈ geodesicQuarterArc p q) :
    x ∈ Metric.sphere (0 : ℍ) 1 := by
  rcases hx with ⟨θ, _, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖Real.cos θ • p + Real.sin θ • q‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hp, hq, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, hip, mul_zero, mul_zero, mul_zero,
      add_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (Real.cos θ • p + Real.sin θ • q)]

/-- Splitting a quarter-arc between orthogonal unit quaternions `p` and `q` at $\pi/4$ exhibits
it inside the union of the two dual quarter-arcs bridging `sphericalMidpoint p q` to
`sphericalMidpoint p (-q)` and `sphericalMidpoint (-p) q`. -/
private lemma geodesicQuarterArc_subset_dual_pair {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hip : ⟪p, q⟫_ℝ = 0) :
    geodesicQuarterArc p q ⊆
      geodesicQuarterArc (sphericalMidpoint p q) (sphericalMidpoint p (-q)) ∪
      geodesicQuarterArc (sphericalMidpoint p q) (sphericalMidpoint (-p) q) := by
  have hip_neg_q : ⟪p, -q⟫_ℝ = 0 := by simp [hip]
  have hip_neg_p : ⟪-p, q⟫_ℝ = 0 := by simp [hip]
  have hm := sphericalMidpoint_orth hp hq hip
  have hm1 := sphericalMidpoint_orth hp (by simp [hq]) hip_neg_q
  have hm2 := sphericalMidpoint_orth (by simp [hp]) hq hip_neg_p
  have hsqrt_half : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    rw [one_div]; apply eq_inv_of_mul_eq_one_left
    calc
      Real.sqrt 2 / 2 * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
      _ = 1 := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hcos4 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four, hsqrt_half]
  have hsin4 : Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.sin_pi_div_four, hsqrt_half]
  have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h_rearrange (a b : ℝ) :
      a • ((1 / Real.sqrt 2) • (p + q)) + b • ((1 / Real.sqrt 2) • (p + -q)) =
        ((a + b) * (1 / Real.sqrt 2)) • p + ((a - b) * (1 / Real.sqrt 2)) • q := by
    ext <;> simp <;> ring
  have h_rearrange2 (a b : ℝ) :
      a • ((1 / Real.sqrt 2) • (p + q)) + b • ((1 / Real.sqrt 2) • (-p + q)) =
        ((a - b) * (1 / Real.sqrt 2)) • p + ((a + b) * (1 / Real.sqrt 2)) • q := by
    ext <;> simp <;> ring
  intro x hx
  rcases hx with ⟨θ, ⟨h0, hpi2⟩, rfl⟩
  rcases le_or_gt θ (Real.pi / 4) with hle | hgt
  · left
    refine ⟨Real.pi / 4 - θ, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hm, hm1, h_rearrange, Real.cos_sub, Real.sin_sub, hcos4, hsin4]
    have hp_c : ((1 / Real.sqrt 2 * Real.cos θ + 1 / Real.sqrt 2 * Real.sin θ) +
        (1 / Real.sqrt 2 * Real.cos θ - 1 / Real.sqrt 2 * Real.sin θ)) *
        (1 / Real.sqrt 2) = Real.cos θ := by
      calc
        ((1 / Real.sqrt 2 * Real.cos θ + 1 / Real.sqrt 2 * Real.sin θ) +
            (1 / Real.sqrt 2 * Real.cos θ - 1 / Real.sqrt 2 * Real.sin θ)) * (1 / Real.sqrt 2)
            = 2 * Real.cos θ * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
        _ = Real.cos θ := by rw [h2]; ring
    have hq_c : ((1 / Real.sqrt 2 * Real.cos θ + 1 / Real.sqrt 2 * Real.sin θ) -
        (1 / Real.sqrt 2 * Real.cos θ - 1 / Real.sqrt 2 * Real.sin θ)) *
        (1 / Real.sqrt 2) = Real.sin θ := by
      calc
        ((1 / Real.sqrt 2 * Real.cos θ + 1 / Real.sqrt 2 * Real.sin θ) -
            (1 / Real.sqrt 2 * Real.cos θ - 1 / Real.sqrt 2 * Real.sin θ)) * (1 / Real.sqrt 2)
            = 2 * Real.sin θ * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
        _ = Real.sin θ := by rw [h2]; ring
    rw [hp_c, hq_c]
  · right
    refine ⟨θ - Real.pi / 4, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hm, hm2, h_rearrange2, Real.cos_sub, Real.sin_sub, hcos4, hsin4]
    have hp_c : ((Real.cos θ * (1 / Real.sqrt 2) + Real.sin θ * (1 / Real.sqrt 2)) -
        (Real.sin θ * (1 / Real.sqrt 2) - Real.cos θ * (1 / Real.sqrt 2))) *
        (1 / Real.sqrt 2) = Real.cos θ := by
      calc
        ((Real.cos θ * (1 / Real.sqrt 2) + Real.sin θ * (1 / Real.sqrt 2)) -
            (Real.sin θ * (1 / Real.sqrt 2) - Real.cos θ * (1 / Real.sqrt 2))) * (1 / Real.sqrt 2)
            = 2 * Real.cos θ * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
        _ = Real.cos θ := by rw [h2]; ring
    have hq_c : ((Real.cos θ * (1 / Real.sqrt 2) + Real.sin θ * (1 / Real.sqrt 2)) +
        (Real.sin θ * (1 / Real.sqrt 2) - Real.cos θ * (1 / Real.sqrt 2))) *
        (1 / Real.sqrt 2) = Real.sin θ := by
      calc
        ((Real.cos θ * (1 / Real.sqrt 2) + Real.sin θ * (1 / Real.sqrt 2)) +
            (Real.sin θ * (1 / Real.sqrt 2) - Real.cos θ * (1 / Real.sqrt 2))) * (1 / Real.sqrt 2)
            = 2 * Real.sin θ * ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) := by ring
        _ = Real.sin θ := by rw [h2]; ring
    rw [hp_c, hq_c]

private lemma v24Dual_of_v8_midpoint {p q : ℍ} (hp : p ∈ v8) (hq : q ∈ v8)
    (hip : ⟪p, q⟫_ℝ = 0) :
    sphericalMidpoint p q ∈ v24Dual ∧
    sphericalMidpoint p (-q) ∈ v24Dual ∧
    sphericalMidpoint (-p) q ∈ v24Dual := by
  have hm {x y : ℍ} (hx : x ∈ v8) (hy : y ∈ v8) (hxy : ⟪x, y⟫_ℝ = 0) :
      sphericalMidpoint x y ∈ v24Dual := by
    have hrep (r : ℍ) (hr : r ∈ v8) :
        ∃ (c : Fin 4) (s : ℝ), (s = 1 ∨ s = -1) ∧ r = s • quatBasis c := by
      rcases (mem_v8_iff r).mp hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, 1, Or.inl rfl, by simp⟩
      · exact ⟨0, -1, Or.inr rfl, by simp⟩
      · exact ⟨1, 1, Or.inl rfl, by simp⟩
      · exact ⟨1, -1, Or.inr rfl, by simp⟩
      · exact ⟨2, 1, Or.inl rfl, by simp⟩
      · exact ⟨2, -1, Or.inr rfl, by simp⟩
      · exact ⟨3, 1, Or.inl rfl, by simp⟩
      · exact ⟨3, -1, Or.inr rfl, by simp⟩
    obtain ⟨a, s₁, hs₁, rfl⟩ := hrep x hx
    obtain ⟨b, s₂, hs₂, rfl⟩ := hrep y hy
    have hne : a ≠ b := by
      intro h; subst h
      simp only [real_inner_smul_left, real_inner_smul_right, inner_quatBasis, ↓reduceIte,
        mul_one] at hxy
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num at hxy
    rw [sphericalMidpoint_orth (norm_eq_one_of_mem_v8 hx) (norm_eq_one_of_mem_v8 hy) hxy,
      mem_v24Dual_iff]
    exact ⟨a, b, hne, s₁, s₂, hs₁, hs₂, rfl⟩
  exact ⟨hm hp hq hip, hm hp (neg_mem_v8_iff.mpr hq) (by simp [hip]),
    hm (neg_mem_v8_iff.mpr hp) hq (by simp [hip])⟩

private lemma dual_pair_same_coset_v24Dual {m₁ m₂ : ℍ} (hm₁ : m₁ ∈ v24Dual) (hm₂ : m₂ ∈ v24Dual)
    (hm8 : m₁ * star m₂ ∈ v8) :
    (m₁ ∈ v24Dual0 ∧ m₂ ∈ v24Dual0) ∨
    (m₁ ∈ v24Dual1 ∧ m₂ ∈ v24Dual1) ∨
    (m₁ ∈ v24Dual2 ∧ m₂ ∈ v24Dual2) := by
  have hmem (m : ℍ) :
      (m ∈ v24Dual0 ↔ star dualShift * m ∈ v8) ∧
      (m ∈ v24Dual1 ↔ star dualShift * m ∈ v16Plus) ∧
      (m ∈ v24Dual2 ↔ star dualShift * m ∈ v16Minus) := by
    have hinj : Function.Injective (dualShift * · : ℍ → ℍ) :=
      mul_right_injective₀ dualShift_ne_zero
    have heq : dualShift * (star dualShift * m) = m := by
      rw [← mul_assoc, Quaternion.self_mul_star, normSq_dualShift, Quaternion.coe_one, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [v24Dual0_eq_image_dualShift]; classical rw [Finset.mem_image]
      exact ⟨fun ⟨u, hu, h⟩ => by
          have : u = star dualShift * m := hinj (h.trans heq.symm); exact this ▸ hu,
        fun h => ⟨star dualShift * m, h, heq⟩⟩
    · rw [v24Dual1_eq_image_dualShift]; classical rw [Finset.mem_image]
      exact ⟨fun ⟨u, hu, h⟩ => by
          have : u = star dualShift * m := hinj (h.trans heq.symm); exact this ▸ hu,
        fun h => ⟨star dualShift * m, h, heq⟩⟩
    · rw [v24Dual2_eq_image_dualShift]; classical rw [Finset.mem_image]
      exact ⟨fun ⟨u, hu, h⟩ => by
          have : u = star dualShift * m := hinj (h.trans heq.symm); exact this ▸ hu,
        fun h => ⟨star dualShift * m, h, heq⟩⟩
  have hr₁ : star dualShift * m₁ ∈ v24 :=
    mul_mem_v24_of_v24Dual (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual) hm₁
  have hr₂ : star dualShift * m₂ ∈ v24 :=
    mul_mem_v24_of_v24Dual (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual) hm₂
  have hprod8 : (star dualShift * m₁) * star (star dualShift * m₂) ∈ v8 := by
    have heq : (star dualShift * m₁) * star (star dualShift * m₂) =
        star dualShift * (m₁ * star m₂) * dualShift := by
      rw [star_mul, star_star]; simp [mul_assoc]
    rw [heq]
    have hconj := conj_v24Dual_mem_v24_and_trialityIndex
      (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual) ((mem_v24_iff _).mpr (Or.inr hm8))
    rw [star_star] at hconj
    exact (mem_v8_iff_trialityIndex_eq_zero hconj.1).mpr
      (by rw [hconj.2, trialityIndex_of_mem_v8 hm8, neg_zero])
  have hti : trialityIndex (star dualShift * m₁) = trialityIndex (star dualShift * m₂) :=
    (mul_star_mem_v8_iff_trialityIndex_eq hr₁ hr₂).mp hprod8
  classical
  have hm₁' : m₁ ∈ v24Dual0 ∪ v24Dual1 ∪ v24Dual2 := v24Dual_eq_union_sixteenCells ▸ hm₁
  rw [Finset.mem_union, Finset.mem_union] at hm₁'
  rcases hm₁' with (h0 | h1) | h2
  · left; refine ⟨h0, (hmem m₂).1.mpr ((mem_v8_iff_trialityIndex_eq_zero hr₂).mpr ?_)⟩
    rw [← hti]; exact (mem_v8_iff_trialityIndex_eq_zero hr₁).mp ((hmem m₁).1.mp h0)
  · right; left; refine ⟨h1, (hmem m₂).2.1.mpr (trialityIndex_eq_one_iff.mp ?_)⟩
    rw [← hti]; exact trialityIndex_eq_one_iff.mpr ((hmem m₁).2.1.mp h1)
  · right; right; refine ⟨h2, (hmem m₂).2.2.mpr (trialityIndex_eq_two_iff.mp ?_)⟩
    rw [← hti]; exact trialityIndex_eq_two_iff.mpr ((hmem m₁).2.2.mp h2)

private lemma orth_midpoint_mul_star_mem_v8 {p q : ℍ} (hp : p ∈ v8) (hq : q ∈ v8)
    (hip : ⟪p, q⟫_ℝ = 0) :
    sphericalMidpoint p q * star (sphericalMidpoint p (-q)) ∈ v8 ∧
    sphericalMidpoint p q * star (sphericalMidpoint (-p) q) ∈ v8 ∧
    ⟪sphericalMidpoint p q, sphericalMidpoint p (-q)⟫_ℝ = 0 ∧
    ⟪sphericalMidpoint p q, sphericalMidpoint (-p) q⟫_ℝ = 0 := by
  have hp1 := norm_eq_one_of_mem_v8 hp
  have hq1 := norm_eq_one_of_mem_v8 hq
  rw [sphericalMidpoint_orth hp1 hq1 hip,
    sphericalMidpoint_orth hp1 (by simp [hq1]) (by simp [hip]),
    sphericalMidpoint_orth (by simp [hp1]) hq1 (by simp [hip])]
  have h2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hp_sq : p * star p = 1 := by
    rw [Quaternion.self_mul_star, normSq_eq_one_of_mem_v8 hp, Quaternion.coe_one]
  have hq_sq : q * star q = 1 := by
    rw [Quaternion.self_mul_star, normSq_eq_one_of_mem_v8 hq, Quaternion.coe_one]
  have hanti : q * star p = -(p * star q) := by
    have hre : (p * star q).re = 0 := by rw [← Quaternion.inner_def, hip]
    have hstar : star (p * star q) = -(p * star q) := by
      rw [star_eq_two_mul_re_sub, hre, mul_zero, Quaternion.coe_zero, zero_sub]
    simpa [star_mul, star_star] using hstar
  have hid1 :
      (1 / Real.sqrt 2) • (p + q) * star ((1 / Real.sqrt 2) • (p + -q)) = -(p * star q) := by
    rw [Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, h2, star_add, star_neg,
      add_mul, mul_add, mul_add, mul_neg, mul_neg, hp_sq, hq_sq, hanti]
    have hsum : (1 + -(p * star q) + (-(p * star q) + -1) : ℍ) = (-2 : ℝ) • (p * star q) := by
      calc
        (1 + -(p * star q) + (-(p * star q) + -1) : ℍ)
            = -(p * star q + p * star q) := by abel
        _ = -((2 : ℝ) • (p * star q)) := by rw [← two_smul ℝ]
        _ = (-2 : ℝ) • (p * star q) := by rw [neg_smul]
    rw [hsum, smul_smul]; norm_num
  have hid2 :
      (1 / Real.sqrt 2) • (p + q) * star ((1 / Real.sqrt 2) • (-p + q)) = p * star q := by
    rw [Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, h2, star_add, star_neg,
      add_mul, mul_add, mul_add, mul_neg, mul_neg, hp_sq, hq_sq, hanti]
    have hsum : (-(1 : ℍ) + p * star q + (- -(p * star q) + 1) : ℍ) =
        (2 : ℝ) • (p * star q) := by
      rw [neg_neg, two_smul]; abel
    rw [hsum, smul_smul]; norm_num
  have h8_pq : p * star q ∈ v8 := mul_mem_v8 hp (star_mem_v8_iff.mpr hq)
  have hre_pq : (p * star q).re = 0 := by rw [← Quaternion.inner_def, hip]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hid1]; exact neg_mem_v8_iff.mpr h8_pq
  · rw [hid2]; exact h8_pq
  · rw [Quaternion.inner_def, hid1, Quaternion.re_neg, hre_pq, neg_zero]
  · rw [Quaternion.inner_def, hid2, hre_pq]

private lemma left_mul_sixteenCellGeodesicLocus {r : ℍ} (hr : ‖r‖ = 1) (V : Finset ℍ) :
    (r * ·) '' sixteenCellGeodesicLocus V =
      sixteenCellGeodesicLocus (by classical exact V.image (r * ·)) := by
  classical
  have hmul_arc (p q : ℍ) :
      (r * ·) '' geodesicQuarterArc p q = geodesicQuarterArc (r * p) (r * q) := by
    ext x; simp only [Set.mem_image, geodesicQuarterArc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨θ, hθ, rfl⟩, rfl⟩
      exact ⟨θ, hθ, by simp [mul_add]⟩
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨Real.cos θ • p + Real.sin θ • q, ⟨θ, hθ, rfl⟩, by simp [mul_add]⟩
  rw [sixteenCellGeodesicLocus, Set.image_iUnion₂]
  simp only [sixteenCellGeodesicLocus, ← mul_left_image_sixteenCellEdges hr]
  ext x; simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
  constructor
  · rintro ⟨e, he, hx⟩
    refine ⟨Sym2.map (r * ·) e, ⟨e, he, rfl⟩, ?_⟩
    induction e using Sym2.ind with | _ p q =>
    simpa [edgeGeodesicArc_mk, hmul_arc] using hx
  · rintro ⟨e', ⟨e, he, rfl⟩, hx⟩
    refine ⟨e, he, ?_⟩
    induction e using Sym2.ind with | _ p q =>
    simpa [edgeGeodesicArc_mk, hmul_arc] using hx

/-- Equality of the two dual 16-cell compound geodesic edge loci: the union of all 72 geodesic
quarter-arcs of the three inscribed 16-cells `{v8, v16Plus, v16Minus}` in `v24` coincides with
that of the three inscribed 16-cells `{v24Dual0, v24Dual1, v24Dual2}` in `v24Dual` on $S^3$. -/
theorem compound16CellGeodesicLocus_v24_eq_v24Dual :
    (sixteenCellGeodesicLocus v8 ∪ sixteenCellGeodesicLocus v16Plus ∪
      sixteenCellGeodesicLocus v16Minus) =
    (sixteenCellGeodesicLocus v24Dual0 ∪ sixteenCellGeodesicLocus v24Dual1 ∪
      sixteenCellGeodesicLocus v24Dual2) := by
  let L := sixteenCellGeodesicLocus v8 ∪ sixteenCellGeodesicLocus v16Plus ∪
      sixteenCellGeodesicLocus v16Minus
  let R := sixteenCellGeodesicLocus v24Dual0 ∪ sixteenCellGeodesicLocus v24Dual1 ∪
      sixteenCellGeodesicLocus v24Dual2
  change L = R
  have hv8_sub_R : sixteenCellGeodesicLocus v8 ⊆ R := by
    intro x hx
    simp only [sixteenCellGeodesicLocus, Set.mem_iUnion] at hx
    rcases hx with ⟨e, he, hxe⟩
    induction e using Sym2.ind with | _ p q =>
    obtain ⟨hp, hq, hip⟩ := mem_sixteenCellEdges_iff.mp he
    rw [edgeGeodesicArc_mk] at hxe
    have hsplit := geodesicQuarterArc_subset_dual_pair
      (norm_eq_one_of_mem_v8 hp) (norm_eq_one_of_mem_v8 hq) hip hxe
    obtain ⟨hm, hm1, hm2⟩ := v24Dual_of_v8_midpoint hp hq hip
    obtain ⟨h8_1, h8_2, hip1, hip2⟩ := orth_midpoint_mul_star_mem_v8 hp hq hip
    have hin_R {a b : ℍ} (ha : a ∈ v24Dual) (hb : b ∈ v24Dual) (h8 : a * star b ∈ v8)
        (hab : ⟪a, b⟫_ℝ = 0) (hxab : x ∈ geodesicQuarterArc a b) : x ∈ R := by
      have hed (V : Finset ℍ) (haV : a ∈ V) (hbV : b ∈ V) :
          x ∈ sixteenCellGeodesicLocus V := by
        simp only [sixteenCellGeodesicLocus, Set.mem_iUnion]
        exact ⟨s(a, b), mem_sixteenCellEdges_iff.mpr ⟨haV, hbV, hab⟩, by simpa using hxab⟩
      rcases dual_pair_same_coset_v24Dual ha hb h8 with
        ⟨ha0, hb0⟩ | ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩
      · exact Or.inl (Or.inl (hed v24Dual0 ha0 hb0))
      · exact Or.inl (Or.inr (hed v24Dual1 ha1 hb1))
      · exact Or.inr (hed v24Dual2 ha2 hb2)
    rcases hsplit with hx1 | hx2
    · exact hin_R hm hm1 h8_1 hip1 hx1
    · exact hin_R hm hm2 h8_2 hip2 hx2
  have hmul_R_image_dualShift : (dualShift * ·) '' L = R := by
    simp only [L, R, Set.image_union, left_mul_sixteenCellGeodesicLocus norm_dualShift,
      ← v24Dual0_eq_image_dualShift, ← v24Dual1_eq_image_dualShift,
      ← v24Dual2_eq_image_dualShift]
  have hv8_image_qi : (by classical exact v8.image (qi * ·)) = v8 := by
    classical
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩; exact mul_mem_v8 qi_mem_v8 hu
    · rw [Finset.card_image_of_injective _ (mul_right_injective₀ (by
        intro h; have hn := norm_qi; simp [h] at hn))]
  have hv16P_image_qi : (by classical exact v16Plus.image (qi * ·)) = v16Plus := by
    classical
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have hu24 : u ∈ v24 := (mem_v24_iff _).mpr (Or.inl (by
        rw [v16_def]; exact Finset.mem_union_left _ hu))
      have hqi24 : qi ∈ v24 := (mem_v24_iff _).mpr (Or.inr qi_mem_v8)
      rw [← trialityIndex_eq_one_iff, trialityIndex_mul hqi24 hu24,
        trialityIndex_of_mem_v8 qi_mem_v8, zero_add, trialityIndex_eq_one_iff]
      exact hu
    · rw [Finset.card_image_of_injective _ (mul_right_injective₀ (by
        intro h; have hn := norm_qi; simp [h] at hn))]
  have hv16M_image_qi : (by classical exact v16Minus.image (qi * ·)) = v16Minus := by
    classical
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have hu24 : u ∈ v24 := (mem_v24_iff _).mpr (Or.inl (by
        rw [v16_def]; exact Finset.mem_union_right _ hu))
      have hqi24 : qi ∈ v24 := (mem_v24_iff _).mpr (Or.inr qi_mem_v8)
      rw [← trialityIndex_eq_two_iff, trialityIndex_mul hqi24 hu24,
        trialityIndex_of_mem_v8 qi_mem_v8, zero_add, trialityIndex_eq_two_iff]
      exact hu
    · rw [Finset.card_image_of_injective _ (mul_right_injective₀ (by
        intro h; have hn := norm_qi; simp [h] at hn))]
  have hmul_L_image_qi : (qi * ·) '' L = L := by
    simp only [L, Set.image_union, left_mul_sixteenCellGeodesicLocus norm_qi,
      hv8_image_qi, hv16P_image_qi, hv16M_image_qi]
  have hmul_R_image_dualShift' : (dualShift * ·) '' R = L := by
    rw [← hmul_R_image_dualShift, Set.image_image]
    have hcomp : (fun x => dualShift * (dualShift * x)) = (qi * ·) := by
      funext x; rw [← mul_assoc, ← sq, dualShift_sq]
    rw [hcomp, hmul_L_image_qi]
  have hmul_R_image_omega : (omegaQuat * ·) '' R = R := by
    let r := star dualShift * omegaQuat * dualShift
    have hr_mem : r ∈ v16Minus := by
      have hom_dual :=
        conj_v24Dual_mem_v24_and_trialityIndex dualShift_mem_v24Dual omegaQuat_mem_v24
      have hom_m : dualShift * omegaQuat * star dualShift ∈ v16Minus := by
        rw [← trialityIndex_eq_two_iff, hom_dual.2, trialityIndex_omegaQuat]; decide
      have hsd : star dualShift = -qi * dualShift := by ext <;> simp
      have hd : dualShift = star dualShift * qi := by ext <;> simp
      have heq : r = -qi * (dualShift * omegaQuat * star dualShift) * qi := by
        calc
          r = (-qi * dualShift) * omegaQuat * (star dualShift * qi) := by
                dsimp [r]; rw [← hsd, ← hd]
          _ = -qi * (dualShift * omegaQuat * star dualShift) * qi := by simp [mul_assoc]
      have h24 := (mem_v24_iff _).mpr (Or.inl (by
        classical rw [v16_def]; exact Finset.mem_union_right _ hom_m))
      have hqi24 : qi ∈ v24 := (mem_v24_iff _).mpr (Or.inr qi_mem_v8)
      have hnqi24 : -qi ∈ v24 := neg_mem_v24_iff.mpr hqi24
      rw [heq, ← trialityIndex_eq_two_iff, trialityIndex_mul (mul_mem_v24 hnqi24 h24) hqi24,
        trialityIndex_mul hnqi24 h24, trialityIndex_neg, trialityIndex_of_mem_v8 qi_mem_v8,
        zero_add, add_zero, trialityIndex_eq_two_iff]
      exact hom_m
    have hr_norm : ‖r‖ = 1 := norm_eq_one_of_mem_v16Minus hr_mem
    have hr_ne : r ≠ 0 := by intro h; simp [h] at hr_norm
    have hr_v24 : r ∈ v24 := (mem_v24_iff _).mpr (Or.inl (by
      classical rw [v16_def]; exact Finset.mem_union_right _ hr_mem))
    have hr_img_v8 : (by classical exact v8.image (r * ·)) = v16Minus := by
      classical
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        rw [← trialityIndex_eq_two_iff, trialityIndex_mul hr_v24 ((mem_v24_iff _).mpr (Or.inr hu)),
          trialityIndex_of_mem_v8 hu, add_zero, trialityIndex_eq_two_iff]
        exact hr_mem
      · rw [Finset.card_image_of_injective _ (mul_right_injective₀ hr_ne), card_v8, card_v16Minus]
    have hr_img_v16P : (by classical exact v16Plus.image (r * ·)) = v8 := by
      classical
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        have hu24 : u ∈ v24 := (mem_v24_iff _).mpr (Or.inl (by
          rw [v16_def]; exact Finset.mem_union_left _ hu))
        refine (mem_v8_iff_trialityIndex_eq_zero (mul_mem_v24 hr_v24 hu24)).mpr ?_
        rw [trialityIndex_mul hr_v24 hu24, trialityIndex_eq_two_iff.mpr hr_mem,
          trialityIndex_eq_one_iff.mpr hu]
        decide
      · rw [Finset.card_image_of_injective _ (mul_right_injective₀ hr_ne), card_v16Plus, card_v8]
    have hr_img_v16M : (by classical exact v16Minus.image (r * ·)) = v16Plus := by
      classical
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
        have hu24 : u ∈ v24 := (mem_v24_iff _).mpr (Or.inl (by
          rw [v16_def]; exact Finset.mem_union_right _ hu))
        rw [← trialityIndex_eq_one_iff, trialityIndex_mul hr_v24 hu24,
          trialityIndex_eq_two_iff.mpr hr_mem, trialityIndex_eq_two_iff.mpr hu]
        decide
      · rw [Finset.card_image_of_injective _ (mul_right_injective₀ hr_ne), card_v16Minus,
          card_v16Plus]
    have hmul_L_r : (r * ·) '' L = L := by
      simp only [L, Set.image_union, left_mul_sixteenCellGeodesicLocus hr_norm,
        hr_img_v8, hr_img_v16P, hr_img_v16M]
      ext x; simp only [Set.mem_union]; tauto
    calc
      (omegaQuat * ·) '' R
          = (omegaQuat * ·) '' ((dualShift * ·) '' L) := by rw [hmul_R_image_dualShift]
      _ = (dualShift * ·) '' ((r * ·) '' L) := by
            rw [Set.image_image, Set.image_image]
            refine Set.image_congr fun x _ => ?_
            dsimp [r]
            calc
              omegaQuat * (dualShift * x)
                  = (dualShift * star dualShift) * (omegaQuat * (dualShift * x)) := by
                      rw [Quaternion.self_mul_star, normSq_dualShift, Quaternion.coe_one, one_mul]
              _ = dualShift * (star dualShift * omegaQuat * dualShift * x) := by
                      simp [mul_assoc]
      _ = R := by rw [hmul_L_r, hmul_R_image_dualShift]
  have hv16P_sub_R : sixteenCellGeodesicLocus v16Plus ⊆ R := by
    rw [← image_omegaQuat_mul_v8, ← left_mul_sixteenCellGeodesicLocus norm_omegaQuat,
      ← hmul_R_image_omega]
    exact Set.image_mono hv8_sub_R
  have hv16M_sub_R : sixteenCellGeodesicLocus v16Minus ⊆ R := by
    rw [← image_omegaQuat_mul_v16Plus, ← left_mul_sixteenCellGeodesicLocus norm_omegaQuat,
      ← hmul_R_image_omega]
    exact Set.image_mono hv16P_sub_R
  have hL_sub_R : L ⊆ R := Set.union_subset (Set.union_subset hv8_sub_R hv16P_sub_R) hv16M_sub_R
  have hR_sub_L : R ⊆ L := by
    calc
      R = (dualShift * ·) '' L := hmul_R_image_dualShift.symm
      _ ⊆ (dualShift * ·) '' R := Set.image_mono hL_sub_R
      _ = L := hmul_R_image_dualShift'
  exact Set.Subset.antisymm hL_sub_R hR_sub_L

end Papers.arxiv_2602_06095
