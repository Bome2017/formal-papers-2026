module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.PolytopeRealizability
public import Papers.arxiv_2604_04097.StraightLinePerturb
import Mathlib.Tactic.FinCases

/-!
# Straight-Line Arrangement Extraction from Realizable 2D Grid Orientations

This module proves the forward direction of **Theorem 1 (Part 2)**
(`\label{thm:felsnerGaertnerTschirschnitz}`, Section 2, line 144) of Sandro M. Roch,
*Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`): every
polytope-realizable 2D grid orientation (`IsRealizableGridOrientation`) is isomorphic to the
orientation induced by a simple non-parallel `BlockStraightLineArrangement r b`.

## Main declarations

* `Papers.arxiv_2604_04097.exists_straightLine_of_isRealizableGridOrientation`: forward
  Gale-dual construction from a compact simple $H$-polytope realization of $\Delta_{b-1} \times
  \Delta_{r-1}$ to a `BlockStraightLineArrangement r b`.

## Source correspondence

* Section 2, line 144:
  `exists_straightLine_of_isRealizableGridOrientation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset
open scoped Matrix

/-! ### 1. Gale-dual coordinate extraction -/

private lemma span_normals_eq_top_of_card_eq {F : Type*} [Fintype F] {d : ℕ}
    {P : GeomHPolytope F d} (hP : P.IsCompactSimpleHPolytope) {τ : Finset F}
    (hτ : (P.faceSet τ).Nonempty) (hcard : τ.card = d) :
    Submodule.span ℝ (Set.range fun f : τ ↦ P.normal f.1) = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card (hP.geomSimple τ hτ), Fintype.card_coe, hcard, Module.finrank_fin_fun])

private lemma dotProduct_self_eq_zero_iff {d : ℕ} (z : Fin d → ℝ) : z ⬝ᵥ z = 0 ↔ z = 0 :=
  ⟨fun hz ↦ funext fun i ↦ mul_self_eq_zero.mp <| le_antisymm
    (hz ▸ Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (z j)) (Finset.mem_univ i))
    (mul_self_nonneg _), fun hz ↦ by simp [hz]⟩

private lemma vec2_eq_zero_of_perp {v : Fin 2 → ℝ} (h : (![-(v 1), v 0] : Fin 2 → ℝ) = 0) :
    v = 0 := by
  have h1 : v 1 = 0 := by
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
    linarith
  have h0 : v 0 = 0 := by simpa using congrFun h 1
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma gale_forward_kernel_coords {F : Type*} [Fintype F] {d : ℕ}
    (hcardF : Fintype.card F = d + 2)
    (normal : F → (Fin d → ℝ)) (bound : F → ℝ) (c : Fin d → ℝ)
    (hsurj : Submodule.span ℝ (Set.range normal) = ⊤) :
    ∃ (u : F → Fin 2 → ℝ) (y₀ : F → ℝ) (b₀ : Fin 2 → ℝ),
      (∀ z : Fin 2 → ℝ, (∀ f : F, z ⬝ᵥ u f = 0) → z = 0) ∧
      (∀ x : Fin d → ℝ, ∑ f : F, (normal f ⬝ᵥ x) • u f = 0) ∧
      (∀ (x : Fin d → ℝ) (s : F → ℝ), (∀ f, s f = bound f - normal f ⬝ᵥ x) →
        ∑ f : F, s f • u f = b₀ ∧
        c ⬝ᵥ x = (∑ f, bound f * y₀ f) - ∑ f, s f * y₀ f) := by
  classical
  let M : (F → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun y ↦ ∑ f : F, y f • normal f
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by simp [mul_smul, Finset.smul_sum] }
  have hMrange : LinearMap.range M = ⊤ := eq_top_iff.mpr <| by
    rw [← hsurj]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, rfl⟩
    exact ⟨Pi.single f 1, by simp [M, Pi.single_apply]⟩
  obtain ⟨y₀, hy₀⟩ : c ∈ LinearMap.range M := hMrange ▸ Submodule.mem_top
  have hrank : Module.finrank ℝ (LinearMap.ker M) = 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker M
    rw [hMrange, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card, hcardF] at h1
    omega
  let B : Module.Basis (Fin 2) ℝ (LinearMap.ker M) := Module.finBasisOfFinrankEq ℝ _ hrank
  let u : F → Fin 2 → ℝ := fun f i ↦ (B i).1 f
  have hlin_rows : ∀ z : Fin 2 → ℝ, (∀ f : F, z ⬝ᵥ u f = 0) → z = 0 := by
    intro z hz
    have hsum_ker : ∑ i : Fin 2, z i • B i = 0 := by
      ext f
      change (∑ i : Fin 2, z i • (B i).1) f = 0
      rw [Finset.sum_apply]
      simpa [u, dotProduct, smul_eq_mul] using hz f
    exact funext fun i ↦ Fintype.linearIndependent_iff.mp B.linearIndependent z hsum_ker i
  have hnorm_sum : ∀ x : Fin d → ℝ, ∑ f : F, (normal f ⬝ᵥ x) • u f = 0 := by
    intro x
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, u]
    have hBi : ∑ f : F, (B i).1 f • normal f = 0 := LinearMap.mem_ker.mp (B i).2
    calc
      ∑ f : F, (normal f ⬝ᵥ x) * (B i).1 f
          = ∑ f : F, ((B i).1 f • normal f) ⬝ᵥ x := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [smul_dotProduct, smul_eq_mul, mul_comm]
      _ = (∑ f : F, (B i).1 f • normal f) ⬝ᵥ x := by rw [← sum_dotProduct]
      _ = 0 := by rw [hBi, zero_dotProduct]
  refine ⟨u, y₀, ∑ f : F, bound f • u f, hlin_rows, hnorm_sum, fun x s hs ↦ ⟨?_, ?_⟩⟩
  · calc
      ∑ f : F, s f • u f = ∑ f : F, (bound f - normal f ⬝ᵥ x) • u f :=
        Finset.sum_congr rfl fun f _ ↦ by rw [hs f]
      _ = ∑ f : F, bound f • u f - ∑ f : F, (normal f ⬝ᵥ x) • u f := by
        simp_rw [sub_smul]; rw [Finset.sum_sub_distrib]
      _ = ∑ f : F, bound f • u f := by rw [hnorm_sum x, sub_zero]
  · have hc_eq : c = ∑ f : F, y₀ f • normal f := hy₀.symm
    calc
      c ⬝ᵥ x = (∑ f : F, y₀ f • normal f) ⬝ᵥ x := by rw [hc_eq]
      _ = ∑ f : F, (normal f ⬝ᵥ x) * y₀ f := by
        rw [sum_dotProduct]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [smul_dotProduct, smul_eq_mul, mul_comm]
      _ = ∑ f : F, (bound f - s f) * y₀ f :=
        Finset.sum_congr rfl fun f _ ↦ by rw [hs f]; ring_nf
      _ = (∑ f : F, bound f * y₀ f) - ∑ f : F, s f * y₀ f := by
        simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]

/-! ### 2. Slope/intercept extraction from polytope realization -/

private def prodSimplex2Vertex (n : Fin 2 → ℕ) (q : Fin (n 0 + 1)) (p : Fin (n 1 + 1)) :
    (simplexGrid n).verts :=
  ⟨![q.1, p.1], Subgrid.mem_verts.mpr fun i ↦ by
    fin_cases i <;> simp only [simplexGrid_blocks, Finset.mem_range] <;> [exact q.2; exact p.2]⟩

private structure ExtractedLineData (r b : ℕ) {F : Type} [Fintype F] [DecidableEq F]
    {d : ℕ} (P : GeomHPolytope F d) (n : Fin 2 → ℕ) (hP : P.IsCompactSimpleHPolytope)
    (hn : ∀ i, 0 < n i)
    (φ : CombPolytope.CombEquiv (prodSimplexCombPolytope n) (combPolytopeOfGeom P))
    (c : Fin d → ℝ) where
  hr0 : r = n 1 + 1
  hb0 : b = n 0 + 1
  vp : Fin b → Fin r → P.vertices
  hvp_eq : ∀ q p, vp q p = vertexEquivOfCombEquiv n hn hP φ
    (prodSimplex2Vertex n ⟨q.1, by omega⟩ ⟨p.1, by omega⟩)
  hvp_inj : Function.Injective (fun qp : Fin b × Fin r ↦ vp qp.1 qp.2)
  C₀ : ℝ
  mR : Fin r → ℝ
  gR : Fin r → ℝ
  mB : Fin b → ℝ
  gB : Fin b → ℝ
  hm_lt : ∀ p q, mR p < mB q
  hc_cross : ∀ q p, c ⬝ᵥ (vp q p).1 = C₀ - (gR p - gB q) / (mB q - mR p)

private lemma extracted_line_helpers {n : Fin 2 → ℕ} (hn : ∀ i, 0 < n i)
    {F : Type} [Fintype F] {d : ℕ} {P : GeomHPolytope F d}
    (hP : P.IsCompactSimpleHPolytope)
    (φ : CombPolytope.CombEquiv (prodSimplexCombPolytope n) (combPolytopeOfGeom P)) :
    let b := n 0 + 1
    let r := n 1 + 1
    let fB : Fin b → F := fun q ↦ φ.facetEquiv ⟨0, q⟩
    let fR : Fin r → F := fun p ↦ φ.facetEquiv ⟨1, p⟩
    let vp (q : Fin b) (p : Fin r) : P.vertices :=
      vertexEquivOfCombEquiv n hn hP φ (prodSimplex2Vertex n q p)
    (∀ q p, fB q ≠ fR p) ∧
    (∀ f : F, (∃ q : Fin b, fB q = f) ∨ (∃ p : Fin r, fR p = f)) ∧
    Function.Injective (fun qp : Fin b × Fin r ↦ vp qp.1 qp.2) ∧
    (∀ q p f, f ∈ P.activeFacets (vp q p).1 ↔ f ≠ fB q ∧ f ≠ fR p) := by
  classical
  let b := n 0 + 1
  let r := n 1 + 1
  let fB : Fin b → F := fun q ↦ φ.facetEquiv ⟨0, q⟩
  let fR : Fin r → F := fun p ↦ φ.facetEquiv ⟨1, p⟩
  let vp (q : Fin b) (p : Fin r) : P.vertices :=
    vertexEquivOfCombEquiv n hn hP φ (prodSimplex2Vertex n q p)
  have hfBR_disj : ∀ q p, fB q ≠ fR p := fun q p h ↦ by
    have hEq := φ.facetEquiv.injective h; simp at hEq
  have hfB_inj : Function.Injective fB := fun q₁ q₂ h ↦ by
    have hEq := φ.facetEquiv.injective h
    exact Fin.ext (by simpa using congrArg (fun z : Σ i : Fin 2, Fin (n i + 1) ↦ z.2.1) hEq)
  have hfR_inj : Function.Injective fR := fun p₁ p₂ h ↦ by
    have hEq := φ.facetEquiv.injective h
    exact Fin.ext (by simpa using congrArg (fun z : Σ i : Fin 2, Fin (n i + 1) ↦ z.2.1) hEq)
  have hF_cover : ∀ f : F, (∃ q : Fin b, fB q = f) ∨ (∃ p : Fin r, fR p = f) := fun f ↦ by
    obtain ⟨⟨i, j⟩, hij⟩ := φ.facetEquiv.surjective f
    fin_cases i
    · exact Or.inl ⟨j, hij⟩
    · exact Or.inr ⟨j, hij⟩
  have hvp_inj : Function.Injective (fun qp : Fin b × Fin r ↦ vp qp.1 qp.2) := by
    rintro ⟨q₁, p₁⟩ ⟨q₂, p₂⟩ hEq
    have h1 := congrArg (fun z : (simplexGrid n).verts ↦ z.1)
      ((vertexEquivOfCombEquiv n hn hP φ).injective hEq)
    exact Prod.ext
      (Fin.ext (by simpa [prodSimplex2Vertex] using congrFun h1 0))
      (Fin.ext (by simpa [prodSimplex2Vertex] using congrFun h1 1))
  refine ⟨hfBR_disj, hF_cover, hvp_inj, fun q p f ↦ ?_⟩
  rw [activeFacets_vertexEquivOfCombEquiv n hn hP φ _, Finset.mem_map]
  rcases hF_cover f with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · refine ⟨fun ⟨s, hs, hEq⟩ ↦ ⟨fun hB ↦ ?_, fun hR ↦ hfBR_disj q' _ hR⟩,
        fun ⟨hne, _⟩ ↦ ⟨⟨0, q'⟩, (mem_prodSimplexVertexFacets_iff n _ _).mpr ?_, rfl⟩⟩
    · obtain rfl : s = ⟨0, q'⟩ := φ.facetEquiv.injective hEq
      have hne := (mem_prodSimplexVertexFacets_iff n _ _).mp hs
      have hq : q' = q := hfB_inj hB
      exact hne (by simp [prodSimplex2Vertex, hq])
    · intro hval; apply hne
      exact congrArg fB (Fin.ext (by simpa [prodSimplex2Vertex] using hval))
  · refine ⟨fun ⟨s, hs, hEq⟩ ↦ ⟨fun hB ↦ hfBR_disj _ p' hB.symm, fun hR ↦ ?_⟩,
        fun ⟨_, hne⟩ ↦ ⟨⟨1, p'⟩, (mem_prodSimplexVertexFacets_iff n _ _).mpr ?_, rfl⟩⟩
    · obtain rfl : s = ⟨1, p'⟩ := φ.facetEquiv.injective hEq
      have hne := (mem_prodSimplexVertexFacets_iff n _ _).mp hs
      have hp : p' = p := hfR_inj hR
      exact hne (by simp [prodSimplex2Vertex, hp])
    · intro hval; apply hne
      exact congrArg fR (Fin.ext (by simpa [prodSimplex2Vertex] using hval))

private lemma extractedLineData_of_polytope {n : Fin 2 → ℕ} (hn : ∀ i, 0 < n i)
    {F : Type} [Fintype F] [DecidableEq F] {d : ℕ} {P : GeomHPolytope F d}
    (hP : P.IsCompactSimpleHPolytope)
    (φ : CombPolytope.CombEquiv (prodSimplexCombPolytope n) (combPolytopeOfGeom P))
    (c : Fin d → ℝ) :
    Nonempty (ExtractedLineData (n 1 + 1) (n 0 + 1) P n hP hn φ c) := by
  classical
  let b := n 0 + 1
  let r := n 1 + 1
  have hb0 : 1 ≤ b := Nat.succ_pos _
  have hr0 : 1 ≤ r := Nat.succ_pos _
  have hd_eq : d = n 0 + n 1 := by
    have := φ.dim_eq
    rw [dim_prodSimplexCombPolytope, dim_combPolytopeOfGeom, Fin.sum_univ_two] at this
    exact this.symm
  have hcardF : Fintype.card F = d + 2 := by
    have heq := Fintype.card_congr φ.facetEquiv
    rw [Fintype.card_sigma, Fin.sum_univ_two, Fintype.card_fin, Fintype.card_fin] at heq
    omega
  obtain ⟨x₀, _⟩ := hP.interior_nonempty
  let bound' : F → ℝ := fun f ↦ P.bound f - P.normal f ⬝ᵥ x₀
  have hsurj : Submodule.span ℝ (Set.range P.normal) = ⊤ := by
    obtain ⟨w₀, hw₀v, _⟩ := hP.exists_vertex_superset (σ := ∅) (by simpa using hP.nonempty)
    have hw₀_v := GeomHPolytope.mem_vertices_iff.mp hw₀v
    have hact_ne : (P.faceSet (P.activeFacets w₀)).Nonempty :=
      ⟨w₀, (GeomHPolytope.subset_activeFacets_iff_mem_faceSet hw₀_v.1).mp Finset.Subset.rfl⟩
    rw [eq_top_iff, ← span_normals_eq_top_of_card_eq hP hact_ne hw₀_v.2]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, rfl⟩
    exact ⟨f.1, rfl⟩
  obtain ⟨u, y₀, b₀, hlin_rows, _, hgale⟩ :=
    gale_forward_kernel_coords hcardF P.normal bound' c hsurj
  obtain ⟨hfBR_disj, hF_cover, hvp_inj, hact_vp⟩ := extracted_line_helpers hn hP φ
  let fB : Fin b → F := fun q ↦ φ.facetEquiv ⟨0, q⟩
  let fR : Fin r → F := fun p ↦ φ.facetEquiv ⟨1, p⟩
  let vp (q : Fin b) (p : Fin r) : P.vertices :=
    vertexEquivOfCombEquiv n hn hP φ (prodSimplex2Vertex n q p)
  let slack (q : Fin b) (p : Fin r) (f : F) : ℝ := bound' f - P.normal f ⬝ᵥ ((vp q p).1 - x₀)
  have hslack_eq : ∀ q p f,
      slack q p f = P.bound f - P.normal f ⬝ᵥ (vp q p).1 := fun q p f ↦ by
    dsimp [slack, bound']; rw [dotProduct_sub]; ring
  have hslack_zero : ∀ q p f, f ≠ fB q → f ≠ fR p → slack q p f = 0 := fun q p f h1 h2 ↦ by
    rw [hslack_eq, sub_eq_zero, eq_comm, ← GeomHPolytope.mem_activeFacets_iff]
    exact (hact_vp q p f).mpr ⟨h1, h2⟩
  have hslack_pos_B : ∀ q p, 0 < slack q p (fB q) := fun q p ↦ by
    rw [hslack_eq, sub_pos]
    have hv_v := GeomHPolytope.mem_vertices_iff.mp (vp q p).2
    refine (GeomHPolytope.mem_carrier_iff.mp hv_v.1 (fB q)).lt_of_ne fun heq ↦ ?_
    exact ((hact_vp q p (fB q)).mp (GeomHPolytope.mem_activeFacets_iff.mpr heq)).1 rfl
  have hslack_pos_R : ∀ q p, 0 < slack q p (fR p) := fun q p ↦ by
    rw [hslack_eq, sub_pos]
    have hv_v := GeomHPolytope.mem_vertices_iff.mp (vp q p).2
    refine (GeomHPolytope.mem_carrier_iff.mp hv_v.1 (fR p)).lt_of_ne fun heq ↦ ?_
    exact ((hact_vp q p (fR p)).mp (GeomHPolytope.mem_activeFacets_iff.mpr heq)).2 rfl
  have hgale_vp : ∀ q p,
      slack q p (fB q) • u (fB q) + slack q p (fR p) • u (fR p) = b₀ ∧
      c ⬝ᵥ ((vp q p).1 - x₀) = (∑ f, bound' f * y₀ f) -
        (slack q p (fB q) * y₀ (fB q) + slack q p (fR p) * y₀ (fR p)) := fun q p ↦ by
    obtain ⟨h1, h2⟩ := hgale ((vp q p).1 - x₀) (slack q p) (fun _ ↦ rfl)
    have hsum_u : ∑ f : F, slack q p f • u f =
        slack q p (fB q) • u (fB q) + slack q p (fR p) • u (fR p) := by
      have heq_f : ∀ f : F, f ∉ ({fB q, fR p} : Finset F) → slack q p f • u f = 0 := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
        rw [hslack_zero q p f hf.1 hf.2, zero_smul]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun f _ hf ↦ heq_f f hf),
        Finset.sum_pair (hfBR_disj q p)]
    have hsum_y : ∑ f : F, slack q p f * y₀ f =
        slack q p (fB q) * y₀ (fB q) + slack q p (fR p) * y₀ (fR p) := by
      have heq_f : ∀ f : F, f ∉ ({fB q, fR p} : Finset F) → slack q p f * y₀ f = 0 := by
        intro f hf
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
        rw [hslack_zero q p f hf.1 hf.2, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun f _ hf ↦ heq_f f hf),
        Finset.sum_pair (hfBR_disj q p)]
    rw [hsum_u] at h1; rw [hsum_y] at h2; exact ⟨h1, h2⟩
  let q0 : Fin b := ⟨0, hb0⟩
  let p0 : Fin r := ⟨0, hr0⟩
  have hb₀_ne : b₀ ≠ 0 := by
    intro hb0_eq
    have hcol : ∀ q p,
        slack q p (fB q) • u (fB q) + slack q p (fR p) • u (fR p) = 0 := fun q p ↦
      (hgale_vp q p).1.trans hb0_eq
    have hperp : ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ z ⬝ᵥ u (fB q0) = 0 := by
      let u0 := u (fB q0)
      by_cases hu0 : u0 = 0
      · exact ⟨![1, 0], fun h ↦ by simpa using congrFun h 0, by simp [u0, hu0]⟩
      · exact ⟨![-(u0 1), u0 0], fun h ↦ hu0 (vec2_eq_zero_of_perp h), by
          change (![-(u0 1), u0 0] : Fin 2 → ℝ) ⬝ᵥ u0 = 0
          simp [dotProduct]; ring⟩
    obtain ⟨z, hz_ne, hz_B0⟩ := hperp
    have hz_all : ∀ f : F, z ⬝ᵥ u f = 0 := by
      have hz_R : ∀ p : Fin r, z ⬝ᵥ u (fR p) = 0 := fun p ↦ by
        have hdot := congrArg (z ⬝ᵥ ·) (hcol q0 p)
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_zero, smul_eq_mul,
          smul_eq_mul, hz_B0, mul_zero, zero_add, mul_eq_zero] at hdot
        exact hdot.resolve_left (hslack_pos_R q0 p).ne'
      have hz_B : ∀ q : Fin b, z ⬝ᵥ u (fB q) = 0 := fun q ↦ by
        have hdot := congrArg (z ⬝ᵥ ·) (hcol q p0)
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_zero, smul_eq_mul,
          smul_eq_mul, hz_R p0, mul_zero, add_zero, mul_eq_zero] at hdot
        exact hdot.resolve_left (hslack_pos_B q p0).ne'
      intro f
      rcases hF_cover f with ⟨q, rfl⟩ | ⟨p, rfl⟩
      · exact hz_B q
      · exact hz_R p
    exact hz_ne (hlin_rows z hz_all)
  let w0₀ : Fin 2 → ℝ := ![-(b₀ 1), b₀ 0]
  have hw0₀_ne : w0₀ ≠ 0 := fun h ↦ hb₀_ne (vec2_eq_zero_of_perp h)
  have hw0₀_dot : w0₀ ⬝ᵥ b₀ = 0 := by simp [w0₀, dotProduct]; ring
  have hα_ne : ∀ f : F, w0₀ ⬝ᵥ u f ≠ 0 := by
    have hzero_pair : ∀ q p,
        slack q p (fB q) * (w0₀ ⬝ᵥ u (fB q)) + slack q p (fR p) * (w0₀ ⬝ᵥ u (fR p)) = 0 :=
      fun q p ↦ by
        have h := congrArg (w0₀ ⬝ᵥ ·) (hgale_vp q p).1
        rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hw0₀_dot] at h
    intro f hfz
    have hall : ∀ g : F, w0₀ ⬝ᵥ u g = 0 := by
      rcases hF_cover f with ⟨q₀, rfl⟩ | ⟨p₀, rfl⟩
      · have hR : ∀ p : Fin r, w0₀ ⬝ᵥ u (fR p) = 0 := fun p ↦ by
          have h := hzero_pair q₀ p
          rw [hfz, mul_zero, zero_add, mul_eq_zero] at h
          exact h.resolve_left (hslack_pos_R q₀ p).ne'
        have hB : ∀ q : Fin b, w0₀ ⬝ᵥ u (fB q) = 0 := fun q ↦ by
          have h := hzero_pair q p0
          rw [hR p0, mul_zero, add_zero, mul_eq_zero] at h
          exact h.resolve_left (hslack_pos_B q p0).ne'
        intro g; rcases hF_cover g with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> [exact hB q; exact hR p]
      · have hB : ∀ q : Fin b, w0₀ ⬝ᵥ u (fB q) = 0 := fun q ↦ by
          have h := hzero_pair q p₀
          rw [hfz, mul_zero, add_zero, mul_eq_zero] at h
          exact h.resolve_left (hslack_pos_B q p₀).ne'
        have hR : ∀ p : Fin r, w0₀ ⬝ᵥ u (fR p) = 0 := fun p ↦ by
          have h := hzero_pair q0 p
          rw [hB q0, mul_zero, zero_add, mul_eq_zero] at h
          exact h.resolve_left (hslack_pos_R q0 p).ne'
        intro g; rcases hF_cover g with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> [exact hB q; exact hR p]
    exact hw0₀_ne (hlin_rows w0₀ hall)
  let w₀ : Fin 2 → ℝ := if 0 < w0₀ ⬝ᵥ u (fB q0) then w0₀ else -w0₀
  let α : F → ℝ := fun f ↦ w₀ ⬝ᵥ u f
  have hw₀_dot : w₀ ⬝ᵥ b₀ = 0 := by dsimp [w₀]; split_ifs <;> simp [hw0₀_dot]
  have hα_rel : ∀ q p, slack q p (fB q) * α (fB q) + slack q p (fR p) * α (fR p) = 0 := by
    intro q p
    have h := congrArg (w₀ ⬝ᵥ ·) (hgale_vp q p).1
    rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hw₀_dot] at h
  have hα_B0 : 0 < α (fB q0) := by
    dsimp [α, w₀]
    split_ifs with hpos
    · exact hpos
    · rw [neg_dotProduct]; exact neg_pos.mpr ((hα_ne (fB q0)).lt_or_gt.resolve_right hpos)
  have hα_R : ∀ p : Fin r, α (fR p) < 0 := fun p ↦ by
    have h := hα_rel q0 p
    have h1 : 0 < slack q0 p (fB q0) * α (fB q0) := mul_pos (hslack_pos_B q0 p) hα_B0
    nlinarith [hslack_pos_R q0 p]
  have hα_B : ∀ q : Fin b, 0 < α (fB q) := fun q ↦ by
    have h := hα_rel q p0
    have h1 : slack q p0 (fR p0) * α (fR p0) < 0 :=
      mul_neg_of_pos_of_neg (hslack_pos_R q p0) (hα_R p0)
    nlinarith [hslack_pos_B q p0]
  let β : F → ℝ := fun f ↦ b₀ ⬝ᵥ u f
  let bnorm2 : ℝ := b₀ ⬝ᵥ b₀
  have hbnorm2 : 0 < bnorm2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (b₀ i))
      (fun h ↦ hb₀_ne ((dotProduct_self_eq_zero_iff b₀).mp h.symm))
  let mR (p : Fin r) : ℝ := β (fR p) / α (fR p)
  let mB (q : Fin b) : ℝ := β (fB q) / α (fB q)
  have hm_lt : ∀ (p : Fin r) (q : Fin b), mR p < mB q := fun p q ↦ by
    have hα_sum := hα_rel q p
    have hβ_sum : slack q p (fB q) * β (fB q) + slack q p (fR p) * β (fR p) = bnorm2 := by
      have h := congrArg (b₀ ⬝ᵥ ·) (hgale_vp q p).1
      rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    have hβB : β (fB q) = mB q * α (fB q) := (div_mul_cancel₀ _ (hα_B q).ne').symm
    have hβR : β (fR p) = mR p * α (fR p) := (div_mul_cancel₀ _ (hα_R p).ne).symm
    have hdiff : slack q p (fB q) * α (fB q) * (mB q - mR p) = bnorm2 := by
      have h1 : slack q p (fR p) * α (fR p) = -(slack q p (fB q) * α (fB q)) := by linarith
      rw [hβB, hβR] at hβ_sum
      linear_combination hβ_sum - mR p * h1
    have hpos_coeff : 0 < slack q p (fB q) * α (fB q) := mul_pos (hslack_pos_B q p) (hα_B q)
    nlinarith
  let gR (p : Fin r) : ℝ := bnorm2 * y₀ (fR p) / (-α (fR p))
  let gB (q : Fin b) : ℝ := -(bnorm2 * y₀ (fB q) / α (fB q))
  have hc_cross : ∀ (q : Fin b) (p : Fin r),
      c ⬝ᵥ (vp q p).1 = (c ⬝ᵥ x₀ + ∑ f, bound' f * y₀ f) -
        (gR p - gB q) / (mB q - mR p) := fun q p ↦ by
    have hα_sum := hα_rel q p
    have hβ_sum : slack q p (fB q) * β (fB q) + slack q p (fR p) * β (fR p) = bnorm2 := by
      have h := congrArg (b₀ ⬝ᵥ ·) (hgale_vp q p).1
      rwa [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    have hβB : β (fB q) = mB q * α (fB q) := (div_mul_cancel₀ _ (hα_B q).ne').symm
    have hβR : β (fR p) = mR p * α (fR p) := (div_mul_cancel₀ _ (hα_R p).ne).symm
    have hdiff_ne : mB q - mR p ≠ 0 := (sub_pos.mpr (hm_lt p q)).ne'
    have hsB : slack q p (fB q) = bnorm2 / (α (fB q) * (mB q - mR p)) := by
      have hdiff : slack q p (fB q) * α (fB q) * (mB q - mR p) = bnorm2 := by
        have h1 : slack q p (fR p) * α (fR p) = -(slack q p (fB q) * α (fB q)) := by linarith
        rw [hβB, hβR] at hβ_sum
        linear_combination hβ_sum - mR p * h1
      have hne1 : α (fB q) * (mB q - mR p) ≠ 0 := mul_ne_zero (hα_B q).ne' hdiff_ne
      rw [eq_div_iff hne1]; linear_combination hdiff
    have hsR : slack q p (fR p) = bnorm2 / ((-α (fR p)) * (mB q - mR p)) := by
      have hdiff : slack q p (fR p) * (-α (fR p)) * (mB q - mR p) = bnorm2 := by
        have h1 : slack q p (fB q) * α (fB q) = -(slack q p (fR p) * α (fR p)) := by linarith
        rw [hβB, hβR] at hβ_sum
        linear_combination hβ_sum - mB q * h1
      have hne2 : (-α (fR p)) * (mB q - mR p) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (hα_R p).ne) hdiff_ne
      rw [eq_div_iff hne2]; linear_combination hdiff
    have hsy : slack q p (fB q) * y₀ (fB q) + slack q p (fR p) * y₀ (fR p) =
        (gR p - gB q) / (mB q - mR p) := by
      rw [hsB, hsR]
      have hgR' : gR p = bnorm2 * y₀ (fR p) / (-α (fR p)) := rfl
      have hgB' : gB q = -(bnorm2 * y₀ (fB q) / α (fB q)) := rfl
      rw [hgR', hgB']
      have haB : α (fB q) ≠ 0 := (hα_B q).ne'
      have haR : -α (fR p) ≠ 0 := neg_ne_zero.mpr (hα_R p).ne
      field_simp [haB, haR, hdiff_ne]
      ring
    have hvp_eq := (hgale_vp q p).2
    have hdot : c ⬝ᵥ (vp q p).1 = c ⬝ᵥ x₀ + c ⬝ᵥ ((vp q p).1 - x₀) := by
      rw [dotProduct_sub]; ring
    rw [hdot, hvp_eq, hsy]; ring
  exact ⟨{
    hr0 := rfl
    hb0 := rfl
    vp := vp
    hvp_eq := fun _ _ ↦ rfl
    hvp_inj := hvp_inj
    C₀ := c ⬝ᵥ x₀ + ∑ f, bound' f * y₀ f
    mR := mR
    gR := gR
    mB := mB
    gB := gB
    hm_lt := hm_lt
    hc_cross := hc_cross }⟩

/-! ### 3. Grid isomorphism to perturbed arrangement and forward Theorem 1 (Part 2) -/

private noncomputable def simplexGridToPlaEquiv {r b : ℕ} (n : Fin 2 → ℕ)
    (hb0 : b = n 0 + 1) (hr0 : r = n 1 + 1)
    (πB : Equiv.Perm (Fin b)) (πR : Equiv.Perm (Fin r))
    (L : BlockStraightLineArrangement r b) :
    (simplexGrid n).verts ≃ L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid.verts where
  toFun x :=
    let q : Fin b := ⟨x.1 0, by
      have := Finset.mem_range.mp (simplexGrid_blocks n 0 ▸ Subgrid.mem_verts.mp x.2 0); omega⟩
    let p : Fin r := ⟨x.1 1, by
      have := Finset.mem_range.mp (simplexGrid_blocks n 1 ▸ Subgrid.mem_verts.mp x.2 1); omega⟩
    ⟨![r + 1 + (πB.symm q).1, 1 + (πR.symm p).1], by
      rw [Subgrid.mem_verts, Fin.forall_fin_two]
      change r + 1 + (πB.symm q).1 ∈ Finset.Icc (r + 1) (r + b) ∧
        1 + (πR.symm p).1 ∈ Finset.Icc 1 r
      rw [Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨by omega, by have := (πB.symm q).2; omega⟩,
        ⟨by omega, by have := (πR.symm p).2; omega⟩⟩⟩
  invFun y :=
    let q : Fin b := πB ⟨y.1 0 - (r + 1), by
      have := Finset.mem_Icc.mp (Subgrid.mem_verts.mp y.2 0)
      change r + 1 ≤ y.1 0 ∧ y.1 0 ≤ r + b at this; omega⟩
    let p : Fin r := πR ⟨y.1 1 - 1, by
      have := Finset.mem_Icc.mp (Subgrid.mem_verts.mp y.2 1)
      change 1 ≤ y.1 1 ∧ y.1 1 ≤ r at this; omega⟩
    ⟨![q.1, p.1], by
      rw [Subgrid.mem_verts, Fin.forall_fin_two, simplexGrid_blocks, simplexGrid_blocks,
        Finset.mem_range, Finset.mem_range]
      exact ⟨by change q.1 < n 0 + 1; have := q.2; omega,
        by change p.1 < n 1 + 1; have := p.2; omega⟩⟩
  left_inv x := Subtype.ext <| by
    ext i; fin_cases i
    · dsimp
      have hx0 : x.1 0 < b := by
        have := Finset.mem_range.mp (simplexGrid_blocks n 0 ▸ Subgrid.mem_verts.mp x.2 0); omega
      have harg : (⟨r + 1 + (πB.symm ⟨x.1 0, hx0⟩).1 - (r + 1), by
          have := (πB.symm ⟨x.1 0, hx0⟩).2; omega⟩ : Fin b) = πB.symm ⟨x.1 0, hx0⟩ :=
        Fin.ext (by dsimp; omega)
      change (πB ⟨r + 1 + (πB.symm ⟨x.1 0, hx0⟩).1 - (r + 1), _⟩).1 = x.1 0
      rw [harg, πB.apply_symm_apply]
    · dsimp
      have hx1 : x.1 1 < r := by
        have := Finset.mem_range.mp (simplexGrid_blocks n 1 ▸ Subgrid.mem_verts.mp x.2 1); omega
      have harg : (⟨1 + (πR.symm ⟨x.1 1, hx1⟩).1 - 1, by
          have := (πR.symm ⟨x.1 1, hx1⟩).2; omega⟩ : Fin r) = πR.symm ⟨x.1 1, hx1⟩ :=
        Fin.ext (by dsimp; omega)
      change (πR ⟨1 + (πR.symm ⟨x.1 1, hx1⟩).1 - 1, _⟩).1 = x.1 1
      rw [harg, πR.apply_symm_apply]
  right_inv y := Subtype.ext <| by
    ext i; fin_cases i
    · dsimp
      have hy := Finset.mem_Icc.mp (Subgrid.mem_verts.mp y.2 0)
      change r + 1 ≤ y.1 0 ∧ y.1 0 ≤ r + b at hy
      have harg : (⟨(πB ⟨y.1 0 - (r + 1), by omega⟩).1, by
          have := (πB ⟨y.1 0 - (r + 1), by omega⟩).2; omega⟩ : Fin b) =
          πB ⟨y.1 0 - (r + 1), by omega⟩ := Fin.ext rfl
      change r + 1 + (πB.symm ⟨(πB ⟨y.1 0 - (r + 1), by omega⟩).1, _⟩).1 = y.1 0
      rw [harg, πB.symm_apply_apply]; dsimp; omega
    · dsimp
      have hy := Finset.mem_Icc.mp (Subgrid.mem_verts.mp y.2 1)
      change 1 ≤ y.1 1 ∧ y.1 1 ≤ r at hy
      have harg : (⟨(πR ⟨y.1 1 - 1, by omega⟩).1, by
          have := (πR ⟨y.1 1 - 1, by omega⟩).2; omega⟩ : Fin r) =
          πR ⟨y.1 1 - 1, by omega⟩ := Fin.ext rfl
      change 1 + (πR.symm ⟨(πR ⟨y.1 1 - 1, by omega⟩).1, _⟩).1 = y.1 1
      rw [harg, πR.symm_apply_apply]; dsimp; omega

private lemma exists_straightLine_of_extracted {r b : ℕ} {n : Fin 2 → ℕ}
    {F : Type} [Fintype F] [DecidableEq F] {d : ℕ} {P : GeomHPolytope F d}
    {hP : P.IsCompactSimpleHPolytope} {hn : ∀ i, 0 < n i}
    {φ : CombPolytope.CombEquiv (prodSimplexCombPolytope n) (combPolytopeOfGeom P)}
    {c : Fin d → ℝ} (hc : ∀ u v : P.vertices, u ≠ v → c ⬝ᵥ u.1 ≠ c ⬝ᵥ v.1)
    (E : ExtractedLineData r b P n hP hn φ c) :
    ∃ L : BlockStraightLineArrangement r b,
      IsGridIso (realizedGridOrientation n hn hP φ c hc) (simplexGrid n)
        L.toBlockColoredArrangement.toBlockSignotope.plaInducedOrientation
        L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid := by
  classical
  have hr0 := E.hr0
  have hb0 := E.hb0
  have hr1 : 1 ≤ r := by omega
  have hb1 : 1 ≤ b := by omega
  let q0 : Fin b := ⟨0, by omega⟩
  let p0 : Fin r := ⟨0, by omega⟩
  have hmR_inj : ∀ p₁ p₂ : Fin r, E.mR p₁ = E.mR p₂ → E.gR p₁ = E.gR p₂ → p₁ = p₂ :=
    fun p₁ p₂ hm hg ↦ by
      have hv_eq : c ⬝ᵥ (E.vp q0 p₁).1 = c ⬝ᵥ (E.vp q0 p₂).1 := by
        rw [E.hc_cross q0 p₁, E.hc_cross q0 p₂, hm, hg]
      by_contra hpne
      have hvp_ne : E.vp q0 p₁ ≠ E.vp q0 p₂ :=
        fun h ↦ hpne (congrArg (Prod.snd : Fin b × Fin r → Fin r)
          (@E.hvp_inj (q0, p₁) (q0, p₂) h))
      exact hc (E.vp q0 p₁) (E.vp q0 p₂) hvp_ne hv_eq
  have hmB_inj : ∀ q₁ q₂ : Fin b, E.mB q₁ = E.mB q₂ → E.gB q₁ = E.gB q₂ → q₁ = q₂ :=
    fun q₁ q₂ hm hg ↦ by
      have hv_eq : c ⬝ᵥ (E.vp q₁ p0).1 = c ⬝ᵥ (E.vp q₂ p0).1 := by
        rw [E.hc_cross q₁ p0, E.hc_cross q₂ p0, hm, hg]
      by_contra hqne
      have hvp_ne : E.vp q₁ p0 ≠ E.vp q₂ p0 :=
        fun h ↦ hqne (congrArg (Prod.fst : Fin b × Fin r → Fin b)
          (@E.hvp_inj (q₁, p0) (q₂, p0) h))
      exact hc (E.vp q₁ p0) (E.vp q₂ p0) hvp_ne hv_eq
  obtain ⟨πR, hπR⟩ := exists_sort_strictMono hmR_inj
  obtain ⟨πB, hπB⟩ := exists_sort_strictMono hmB_inj
  let D : PerturbedLineData r b :=
    { hr := hr1, hb := hb1, mR := E.mR, gR := E.gR, mB := E.mB, gB := E.gB,
      πR := πR, πB := πB, hm_lt := E.hm_lt, hπR := hπR, hπB := hπB }
  obtain ⟨ε, _, L, hcross_L, hstrict_L⟩ := exists_perturbed_arrangement D
  let toPlaE := simplexGridToPlaEquiv n E.hb0 E.hr0 πB πR L
  have h0_eq : ∀ u v : (simplexGrid n).verts,
      u.1 0 = v.1 0 ↔ (toPlaE u).1 0 = (toPlaE v).1 0 := fun u v ↦ by
    have hu0 : u.1 0 < b := by
      have := Finset.mem_range.mp (simplexGrid_blocks n 0 ▸ Subgrid.mem_verts.mp u.2 0); omega
    have hv0 : v.1 0 < b := by
      have := Finset.mem_range.mp (simplexGrid_blocks n 0 ▸ Subgrid.mem_verts.mp v.2 0); omega
    change u.1 0 = v.1 0 ↔
      r + 1 + (πB.symm ⟨u.1 0, hu0⟩).1 = r + 1 + (πB.symm ⟨v.1 0, hv0⟩).1
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hfin : (⟨u.1 0, hu0⟩ : Fin b) = ⟨v.1 0, hv0⟩ := Fin.ext h
      rw [hfin]
    · have h1 : (πB.symm ⟨u.1 0, hu0⟩).1 = (πB.symm ⟨v.1 0, hv0⟩).1 := by omega
      exact congrArg Fin.val (πB.symm.injective (Fin.ext h1))
  have h1_eq : ∀ u v : (simplexGrid n).verts,
      u.1 1 = v.1 1 ↔ (toPlaE u).1 1 = (toPlaE v).1 1 := fun u v ↦ by
    have hu1 : u.1 1 < r := by
      have := Finset.mem_range.mp (simplexGrid_blocks n 1 ▸ Subgrid.mem_verts.mp u.2 1); omega
    have hv1 : v.1 1 < r := by
      have := Finset.mem_range.mp (simplexGrid_blocks n 1 ▸ Subgrid.mem_verts.mp v.2 1); omega
    change u.1 1 = v.1 1 ↔
      1 + (πR.symm ⟨u.1 1, hu1⟩).1 = 1 + (πR.symm ⟨v.1 1, hv1⟩).1
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hfin : (⟨u.1 1, hu1⟩ : Fin r) = ⟨v.1 1, hv1⟩ := Fin.ext h
      rw [hfin]
    · have h1 : (πR.symm ⟨u.1 1, hu1⟩).1 = (πR.symm ⟨v.1 1, hv1⟩).1 := by omega
      exact congrArg Fin.val (πR.symm.injective (Fin.ext h1))
  have hadj0 : ∀ u v : (simplexGrid n).verts,
      AdjInDim 0 u.1 v.1 ↔ AdjInDim 0 (toPlaE u).1 (toPlaE v).1 := fun u v ↦
    ⟨fun ⟨hn0, he⟩ ↦ ⟨mt (h0_eq u v).mpr hn0, fun j hj ↦ by
        fin_cases j <;> [exact absurd rfl hj; exact (h1_eq u v).mp (he 1 (by decide))]⟩,
     fun ⟨hn0, he⟩ ↦ ⟨mt (h0_eq u v).mp hn0, fun j hj ↦ by
        fin_cases j <;> [exact absurd rfl hj; exact (h1_eq u v).mpr (he 1 (by decide))]⟩⟩
  have hadj1 : ∀ u v : (simplexGrid n).verts,
      AdjInDim 1 u.1 v.1 ↔ AdjInDim 1 (toPlaE u).1 (toPlaE v).1 := fun u v ↦
    ⟨fun ⟨hn1, he⟩ ↦ ⟨mt (h1_eq u v).mpr hn1, fun j hj ↦ by
        fin_cases j <;> [exact (h0_eq u v).mp (he 0 (by decide)); exact absurd rfl hj]⟩,
     fun ⟨hn1, he⟩ ↦ ⟨mt (h1_eq u v).mp hn1, fun j hj ↦ by
        fin_cases j <;> [exact (h0_eq u v).mpr (he 0 (by decide)); exact absurd rfl hj]⟩⟩
  refine ⟨L, ⟨{
    toEquiv := toPlaE
    arc_iff := fun x₁ x₂ ↦ by
      have hx10 : x₁.1 0 < b := by
        have := Finset.mem_range.mp (simplexGrid_blocks n 0 ▸ Subgrid.mem_verts.mp x₁.2 0); omega
      have hx11 : x₁.1 1 < r := by
        have := Finset.mem_range.mp (simplexGrid_blocks n 1 ▸ Subgrid.mem_verts.mp x₁.2 1); omega
      have hx20 : x₂.1 0 < b := by
        have := Finset.mem_range.mp (simplexGrid_blocks n 0 ▸ Subgrid.mem_verts.mp x₂.2 0); omega
      have hx21 : x₂.1 1 < r := by
        have := Finset.mem_range.mp (simplexGrid_blocks n 1 ▸ Subgrid.mem_verts.mp x₂.2 1); omega
      let q₁ : Fin b := ⟨x₁.1 0, hx10⟩
      let p₁ : Fin r := ⟨x₁.1 1, hx11⟩
      let q₂ : Fin b := ⟨x₂.1 0, hx20⟩
      let p₂ : Fin r := ⟨x₂.1 1, hx21⟩
      have hadj_iff : GridAdj x₁.1 x₂.1 ↔ GridAdj (toPlaE x₁).1 (toPlaE x₂).1 := by
        rw [gridAdj_def, gridAdj_def, Fin.exists_fin_two, Fin.exists_fin_two,
          hadj0 x₁ x₂, hadj1 x₁ x₂]
      have hO_arc : (realizedGridOrientation n hn hP φ c hc).arc x₁.1 x₂.1 ↔
          GridAdj x₁.1 x₂.1 ∧ c ⬝ᵥ (E.vp q₁ p₁).1 < c ⬝ᵥ (E.vp q₂ p₂).1 := by
        change (if hmem : x₁.1 ∈ (simplexGrid n).verts ∧ x₂.1 ∈ (simplexGrid n).verts then _
          else _) ↔ _
        rw [dite_eq_left ⟨x₁.2, x₂.2⟩, E.hvp_eq q₁ p₁, E.hvp_eq q₂ p₂]
        have h1 : prodSimplex2Vertex n ⟨q₁.1, by omega⟩ ⟨p₁.1, by omega⟩ = x₁ :=
          Subtype.ext (by ext i; fin_cases i <;> rfl)
        have h2 : prodSimplex2Vertex n ⟨q₂.1, by omega⟩ ⟨p₂.1, by omega⟩ = x₂ :=
          Subtype.ext (by ext i; fin_cases i <;> rfl)
        simp only [h1, h2]
      rw [hO_arc, L.plaInducedOrientation_arc_iff_crossX (toPlaE x₁).2 (toPlaE x₂).2]
      have hidx1 : (⟨(toPlaE x₁).1 1 - 1, by
          have := Finset.mem_Icc.mp (Subgrid.mem_verts.mp (toPlaE x₁).2 1); omega⟩ : Fin (r + b)) =
          ⟨(πR.symm p₁).1, by have := (πR.symm p₁).2; omega⟩ := by
        apply Fin.ext
        change (1 + (πR.symm p₁).1) - 1 = (πR.symm p₁).1
        omega
      have hidx01 : (⟨(toPlaE x₁).1 0 - 1, by
          have := Finset.mem_Icc.mp (Subgrid.mem_verts.mp (toPlaE x₁).2 0); omega⟩ : Fin (r + b)) =
          ⟨r + (πB.symm q₁).1, by have := (πB.symm q₁).2; omega⟩ := by
        apply Fin.ext
        change (r + 1 + (πB.symm q₁).1) - 1 = r + (πB.symm q₁).1
        omega
      have hidx2 : (⟨(toPlaE x₂).1 1 - 1, by
          have := Finset.mem_Icc.mp (Subgrid.mem_verts.mp (toPlaE x₂).2 1); omega⟩ : Fin (r + b)) =
          ⟨(πR.symm p₂).1, by have := (πR.symm p₂).2; omega⟩ := by
        apply Fin.ext
        change (1 + (πR.symm p₂).1) - 1 = (πR.symm p₂).1
        omega
      have hidx02 : (⟨(toPlaE x₂).1 0 - 1, by
          have := Finset.mem_Icc.mp (Subgrid.mem_verts.mp (toPlaE x₂).2 0); omega⟩ : Fin (r + b)) =
          ⟨r + (πB.symm q₂).1, by have := (πB.symm q₂).2; omega⟩ := by
        apply Fin.ext
        change (r + 1 + (πB.symm q₂).1) - 1 = r + (πB.symm q₂).1
        omega
      rw [hidx1, hidx01, hidx2, hidx02, hcross_L q₁ p₁, hcross_L q₂ p₂, ← hadj_iff]
      refine and_congr_right fun hadj ↦ ?_
      have hne_qp : (q₁, p₁) ≠ (q₂, p₂) := fun h ↦ hadj.ne (by
        ext i; fin_cases i
        · exact congrArg (fun z : Fin b × Fin r ↦ z.1.1) h
        · exact congrArg (fun z : Fin b × Fin r ↦ z.2.1) h)
      have hne_c := hc (E.vp q₁ p₁) (E.vp q₂ p₂) (fun h ↦ hne_qp (E.hvp_inj h))
      rw [E.hc_cross q₁ p₁, E.hc_cross q₂ p₂] at hne_c ⊢
      refine ⟨fun hlt ↦ hstrict_L (q₂, p₂) (q₁, p₁) (by dsimp [D]; linarith), fun hlt ↦ ?_⟩
      rcases lt_or_gt_of_ne hne_c with hc_lt | hc_gt
      · exact hc_lt
      · have hcontra := hstrict_L (q₁, p₁) (q₂, p₂) (by dsimp [D]; linarith)
        linarith
    sameDim_iff := fun x₁ x₂ x₃ x₄ ↦ by
      rw [sameDim_def, sameDim_def, Fin.exists_fin_two, Fin.exists_fin_two,
        hadj0 x₁ x₂, hadj0 x₃ x₄, hadj1 x₁ x₂, hadj1 x₃ x₄] }⟩⟩

/-- **Theorem 1 (Part 2, forward)**: every polytope-realizable 2D grid orientation `(O, S₀)` has
`S₀.gridDim = 2` and is isomorphic to the orientation induced by a simple non-parallel
`BlockStraightLineArrangement r b` (Section 2, line 144). -/
theorem exists_straightLine_of_isRealizableGridOrientation {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hR : IsRealizableGridOrientation O S₀) :
    S₀.gridDim = 2 ∧
      ∃ r b : ℕ, ∃ L : BlockStraightLineArrangement r b,
        IsGridIso O S₀ L.toBlockColoredArrangement.toBlockSignotope.plaInducedOrientation
          L.toBlockColoredArrangement.toBlockSignotope.plaSubgrid := by
  classical
  rcases hR with ⟨n, hn, F, _, _, d, P, hP, φ, c, hc, ⟨eIso⟩⟩
  refine ⟨eIso.gridDim_eq.trans (simplexGrid_gridDim n hn), ?_⟩
  obtain ⟨E⟩ := extractedLineData_of_polytope hn hP φ c
  obtain ⟨L, ⟨hL⟩⟩ := exists_straightLine_of_extracted hc E
  exact ⟨n 1 + 1, n 0 + 1, L, ⟨eIso.trans hL⟩⟩

end Papers.arxiv_2604_04097
