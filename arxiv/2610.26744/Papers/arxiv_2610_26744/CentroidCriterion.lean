module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "Finite convexification by
   Minkowski summation", arXiv:2610.26744v1, https://arxiv.org/abs/2610.26744. Original paper
   copyright (c) 2026 Mark Meyer, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26744.Defs
public import Papers.arxiv_2610_26744.LowerDimensional
public import Papers.arxiv_2610_26744.UniversalTranslate

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Iterated Face Centroid Criterion for Finite Convexification

Formalization of Section 4 and Theorem 1.2 of Mark Meyer's paper
"Finite convexification by Minkowski summation" (`arXiv:2610.26744`):

- **Lemma 4.1 (`lemma_covering_bound_schneider` and `lemma_iterative_bound_schneider`)**:
  For nonempty compact $B$ and nonempty compact convex $G$, any translate $\tilde{G} = v +ᵥ G$
  containing $0$ in its relative interior satisfies $\rho^{(\tilde{G})}(B) \le c^{(G)}(B)$, and
  $\Lambda^{(G)}(B) = \sup_{v \in \mathbb{S}^{n-1}} c^{(G_v)}(B_v) \le c^{(G)}(B)$.
- **Lemma 4.2 (`lemma_iterative_bounded_faces`)**: If $\Lambda^{(K)}(A) \le M$, then for all
  $1 \le j \le n - 1$ and every orthonormal $j$-frame $\mathbf{u} \in O_j$,
  $c^{(K_{\mathbf{u}})}(A_{\mathbf{u}}) \le M$ and $\rho^{(\tilde{K}_{\mathbf{u}})}(A_{\mathbf{u}})
  \le M$ whenever $0 \in \mathrm{relint}(\tilde{K}_{\mathbf{u}})$.
- **Theorem 1.2 (`theorem_main_centroid_criterion`)**: For $n \ge 2$, compact convex
  $K \subset \mathbb{R}^n$ with $\dim(K) \ge 1$, and nonempty compact $A \subset \mathbb{R}^n$,
  $c^{(K)}(A) < \infty \iff \sup_{\mathbf{u} \in O_j} \rho^{(K_{\mathbf{u}}^*)}(A_{\mathbf{u}})
  < \infty$ for all $1 \le j \le n - 1$.

## Main declarations

- `Papers.arxiv_2610_26744.lemma_covering_bound_schneider`
- `Papers.arxiv_2610_26744.lemma_iterative_bound_schneider`
- `Papers.arxiv_2610_26744.lemma_iterative_bounded_faces`
- `Papers.arxiv_2610_26744.theorem_main_centroid_criterion`

## Source correspondence

Compiled source:
`generalized_schneider_index/2_MEYER_generalized_index.tex`
(`arXiv:2610.26744`).

- Section 1, Theorem 1.2 (lines 68–73):
  `theorem_main_centroid_criterion`.
- Section 4, Lemma 4.1 (Equations (4)–(5), lines 444–467):
  `lemma_covering_bound_schneider`, `lemma_iterative_bound_schneider`.
- Section 4, Lemma 4.2 (lines 469–498):
  `lemma_iterative_bounded_faces`.
- Section 4, Proof of Theorem 1.2 (lines 500–516): `theorem_main_centroid_criterion`.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Papers.arxiv_2610_26744

/-! ### 1. Covering and first-level face bounds (Lemma 4.1) -/

section CoveringAndFaceBounds

/-- Lemma 4.1, first inequality (`\eqref{eq:covering_bound_schneider}`):
If `G` is convex and `0 ∈ relint (v +ᵥ G)`, then `ρ^{(v +ᵥ G)}(B) ≤ c^{(G)}(B)`. -/
theorem lemma_covering_bound_schneider {n : ℕ}
    {B G : Set (EuclideanSpace ℝ (Fin n))} (hG_conv : Convex ℝ G)
    (v : EuclideanSpace ℝ (Fin n))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ intrinsicInterior ℝ (v +ᵥ G)) :
    coveringRadius (v +ᵥ G) B ≤ convexificationIndex G B := by
  rcases eq_top_or_lt_top (convexificationIndex G B) with htop | hlt
  · rw [htop]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt_add : convexificationIndex G B < convexificationIndex G B + (ε : ℝ≥0∞) :=
      ENNReal.lt_add_right hlt.ne (ENNReal.coe_ne_zero.mpr hε.ne')
    let t : ℝ := (convexificationIndex G B + (ε : ℝ≥0∞)).toReal
    have ht_eq : ENNReal.ofReal t = convexificationIndex G B + (ε : ℝ≥0∞) :=
      ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hlt.ne, ENNReal.coe_ne_top⟩)
    have ht_pos : 0 < t := by rw [← ENNReal.ofReal_pos, ht_eq]; exact pos_of_gt hlt_add
    have hidx_vadd : convexificationIndex (v +ᵥ G) B < ENNReal.ofReal t := by
      rw [convexificationIndex_vadd_left, ht_eq]
      exact hlt_add
    have hconv : Convex ℝ (B + t • (v +ᵥ G)) :=
      convex_add_smul_of_convexificationIndex_lt (hG_conv.vadd v) ht_pos hidx_vadd
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ v +ᵥ G := intrinsicInterior_subset h0
    have hB_sub : B ⊆ B + t • (v +ᵥ G) := fun b hb ↦
      ⟨b, hb, 0, ⟨0, h0_mem, smul_zero t⟩, add_zero b⟩
    calc coveringRadius (v +ᵥ G) B
      _ ≤ ENNReal.ofReal t := coveringRadius_le_of_subset ht_pos (convexHull_min hB_sub hconv)
      _ = convexificationIndex G B + (ε : ℝ≥0∞) := ht_eq

/-- Lemma 4.1, second inequality (`\eqref{eq:interative_bound_schneider}`):
For nonempty compact `B` and nonempty compact convex `G`,
`Λ^{(G)}(B) = sup_{v ∈ S^{n-1}} c^{(G_v)}(B_v) ≤ c^{(G)}(B)`. -/
theorem lemma_iterative_bound_schneider {n : ℕ}
    {B G : Set (EuclideanSpace ℝ (Fin n))}
    (hB_comp : IsCompact B) (hB_ne : B.Nonempty)
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G) :
    faceConvexificationSup n G B ≤ convexificationIndex G B := by
  rcases eq_top_or_lt_top (convexificationIndex G B) with htop | hlt
  · rw [htop]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt_add : convexificationIndex G B < convexificationIndex G B + (ε : ℝ≥0∞) :=
      ENNReal.lt_add_right hlt.ne (ENNReal.coe_ne_zero.mpr hε.ne')
    let t : ℝ := (convexificationIndex G B + (ε : ℝ≥0∞)).toReal
    have ht_eq : ENNReal.ofReal t = convexificationIndex G B + (ε : ℝ≥0∞) :=
      ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hlt.ne, ENNReal.coe_ne_top⟩)
    have ht_pos : 0 < t := by rw [← ENNReal.ofReal_pos, ht_eq]; exact pos_of_gt hlt_add
    have hconv : Convex ℝ (B + t • G) :=
      convex_add_smul_of_convexificationIndex_lt hG_conv ht_pos (ht_eq ▸ hlt_add)
    rw [faceConvexificationSup_def]
    refine (iSup_le fun v ↦ convexificationIndex_le_of_convex ht_pos ?_).trans_eq ht_eq
    have hexp_eq : exposedSet (B + t • G) v.1 = exposedSet B v.1 + t • exposedSet G v.1 := by
      rw [exposedSet_add hB_comp hB_ne (hG_comp.smul t) hG_ne.smul_set v.1,
        exposedSet_smul_pos hG_comp hG_ne v.1 ht_pos]
    rw [← hexp_eq]
    exact convex_exposedSet (hB_comp.add (hG_comp.smul t)) (hB_ne.add hG_ne.smul_set) hconv v.1

end CoveringAndFaceBounds

/-! ### 2. Uniform bounds on iterated exposed faces (Lemma 4.2) -/

section IteratedFaceBounds

/-- Lemma 4.2:
If `Λ^{(K)}(A) ≤ M`, then for all `1 ≤ j ≤ n - 1` and every `u ∈ O_j`,
`c^{(K_u)}(A_u) ≤ M` and `ρ^{(v +ᵥ K_u)}(A_u) ≤ M` whenever `0 ∈ relint (v +ᵥ K_u)`. -/
theorem lemma_iterative_bounded_faces {n : ℕ}
    {K A : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    {M : ℝ≥0∞} (hM : faceConvexificationSup n K A ≤ M)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) (u : OrthoFrame n j) :
    convexificationIndex (iteratedExposedSet K u.1) (iteratedExposedSet A u.1) ≤ M ∧
      ∀ v : EuclideanSpace ℝ (Fin n),
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          intrinsicInterior ℝ (v +ᵥ iteratedExposedSet K u.1) →
        coveringRadius (v +ᵥ iteratedExposedSet K u.1) (iteratedExposedSet A u.1) ≤ M := by
  have hfirst : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → ∀ w : OrthoFrame n k,
      convexificationIndex (iteratedExposedSet K w.1) (iteratedExposedSet A w.1) ≤ M := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ m ih =>
        intro w
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · rw [iteratedExposedSet_one, iteratedExposedSet_one]
          have hle : convexificationIndex (exposedSet K (w.1 0)) (exposedSet A (w.1 0)) ≤
              faceConvexificationSup n K A := by
            rw [faceConvexificationSup_def]
            exact le_iSup (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
              convexificationIndex (exposedSet K v.1) (exposedSet A v.1)) ⟨w.1 0, w.2.1 0⟩
          exact hle.trans hM
        · let w' : OrthoFrame n m :=
            ⟨Fin.init w.1, fun i ↦ w.2.1 (Fin.castSucc i),
              fun i₁ i₂ hne ↦ w.2.2 (Fin.castSucc i₁) (Fin.castSucc i₂)
                (fun h ↦ hne (Fin.castSucc_injective m h))⟩
          have h_ih := ih hm_pos (by omega) w'
          rw [iteratedExposedSet_succ, iteratedExposedSet_succ]
          have hle : convexificationIndex
              (exposedSet (iteratedExposedSet K w'.1) (w.1 (Fin.last m)))
              (exposedSet (iteratedExposedSet A w'.1) (w.1 (Fin.last m))) ≤
              faceConvexificationSup n (iteratedExposedSet K w'.1) (iteratedExposedSet A w'.1) := by
            rw [faceConvexificationSup_def]
            exact le_iSup (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
              convexificationIndex (exposedSet (iteratedExposedSet K w'.1) v.1)
                (exposedSet (iteratedExposedSet A w'.1) v.1))
              ⟨w.1 (Fin.last m), w.2.1 (Fin.last m)⟩
          exact hle.trans ((lemma_iterative_bound_schneider
            (isCompact_iteratedExposedSet hA_comp hA_ne w'.1)
            (iteratedExposedSet_nonempty hA_comp hA_ne w'.1)
            (isCompact_iteratedExposedSet hK_comp hK_ne w'.1)
            (iteratedExposedSet_nonempty hK_comp hK_ne w'.1)
            (convex_iteratedExposedSet hK_comp hK_ne hK_conv w'.1)).trans h_ih)
  refine ⟨hfirst j hj1 hjn u, fun v h0 ↦ ?_⟩
  exact (lemma_covering_bound_schneider
    (convex_iteratedExposedSet hK_comp hK_ne hK_conv u.1) v h0).trans (hfirst j hj1 hjn u)

end IteratedFaceBounds

/-! ### 3. Orthogonality bounds and 1-dimensional base case for Theorem 1.2 -/

section OrthogonalityAndOneDim

private lemma vectorSpan_vadd_eq_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) (S : Set E) :
    vectorSpan ℝ (v +ᵥ S) = vectorSpan ℝ S := by
  simp only [vectorSpan_def]
  congr 1; ext z
  simp only [Set.mem_vsub, mem_vadd_set, vadd_eq_add, vsub_eq_sub]
  exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x, hx, y, hy, by abel⟩,
    by rintro ⟨x, hx, y, hy, rfl⟩
       exact ⟨v + x, ⟨x, hx, rfl⟩, v + y, ⟨y, hy, rfl⟩, by abel⟩⟩

private lemma vectorSpan_iteratedExposedSet_le_orthogonal {n : ℕ} :
    ∀ {j : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
      (u : Fin j → EuclideanSpace ℝ (Fin n)),
      vectorSpan ℝ (iteratedExposedSet S u) ≤ (Submodule.span ℝ (Set.range u))ᗮ
  | 0, _, u => by
      intro z _
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_left _)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hw
      obtain ⟨i, _⟩ := hy
      exact Fin.elim0 i
  | j + 1, S, u => by
      have h_ih := vectorSpan_iteratedExposedSet_le_orthogonal S (Fin.init u)
      rw [vectorSpan_def, Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      rw [iteratedExposedSet_succ, exposedSet_def] at hx hy
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction (fun y' hy' ↦ ?_) (inner_zero_left _)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hw
      obtain ⟨i, rfl⟩ := hy'
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · change ⟪u (Fin.last j), x - y⟫ = 0
        have h1 : ⟪u (Fin.last j), x⟫ = ⟪x, u (Fin.last j)⟫ := real_inner_comm _ _
        have h2 : ⟪u (Fin.last j), y⟫ = ⟪y, u (Fin.last j)⟫ := real_inner_comm _ _
        rw [inner_sub_right, h1, h2, hx.2, hy.2, sub_self]
      · have hk_mem : Fin.init u k ∈ Submodule.span ℝ (Set.range (Fin.init u)) :=
          Submodule.subset_span ⟨k, rfl⟩
        have hxy_mem : x -ᵥ y ∈ vectorSpan ℝ (iteratedExposedSet S (Fin.init u)) := by
          rw [vectorSpan_def]
          exact Submodule.subset_span (vsub_mem_vsub hx.1 hy.1)
        exact (h_ih hxy_mem) (Fin.init u k) hk_mem

private lemma finrank_orthogonal_span_orthoFrame {n j : ℕ} (u : OrthoFrame n j) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range u.1))ᗮ = n - j := by
  have hu_orth : Orthonormal ℝ u.1 :=
    ⟨fun i ↦ mem_sphere_zero_iff_norm.mp (u.2.1 i), fun i₁ i₂ hne ↦ u.2.2 i₁ i₂ hne⟩
  have hspan_fr : Module.finrank ℝ (Submodule.span ℝ (Set.range u.1)) = j := by
    rw [finrank_span_eq_card hu_orth.linearIndependent, Fintype.card_fin]
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range u.1))
  rw [hspan_fr, finrank_euclideanSpace_fin] at hsum
  omega

private lemma finrank_vectorSpan_iteratedExposedSet_le {n j : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (u : OrthoFrame n j) :
    Module.finrank ℝ (vectorSpan ℝ (iteratedExposedSet S u.1)) ≤ n - j :=
  (Submodule.finrank_mono (vectorSpan_iteratedExposedSet_le_orthogonal S u.1)).trans_eq
    (finrank_orthogonal_span_orthoFrame u)

private lemma convexHull_real_eq_Icc_of_isCompact {S : Set ℝ}
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) :
    convexHull ℝ S = Icc (sInf S) (sSup S) := by
  apply subset_antisymm
  · exact convexHull_min
      (fun x hx ↦ ⟨csInf_le hS_comp.bddBelow hx, le_csSup hS_comp.bddAbove hx⟩) (convex_Icc _ _)
  · intro y hy
    have ha_mem : sInf S ∈ S := hS_comp.sInf_mem hS_ne
    have hb_mem : sSup S ∈ S := hS_comp.sSup_mem hS_ne
    have hab : sInf S ≤ sSup S := csInf_le hS_comp.bddBelow hb_mem
    rcases eq_or_lt_of_le hab with heq | hlt
    · have hya : y = sInf S := le_antisymm (hy.2.trans_eq heq.symm) hy.1
      rw [hya]
      exact subset_convexHull ℝ S ha_mem
    · have hden : 0 < sSup S - sInf S := sub_pos.mpr hlt
      let t : ℝ := (y - sInf S) / (sSup S - sInf S)
      have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) hden.le
      have ht_le : t ≤ 1 := (div_le_one hden).mpr (by linarith [hy.2])
      have hcomb : (1 - t) • sInf S + t • sSup S = y := by
        simp only [smul_eq_mul, t]
        field_simp [hden.ne']
        ring
      rw [← hcomb]
      exact (convex_convexHull ℝ S) (subset_convexHull ℝ S ha_mem)
        (subset_convexHull ℝ S hb_mem) (sub_nonneg.mpr ht_le) ht_nn (sub_add_cancel 1 t)

private lemma convexificationIndex_le_coveringRadius_one_dim {n : ℕ}
    {H : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hH_fr : Module.finrank ℝ H = 1)
    {G B : Set (EuclideanSpace ℝ (Fin n))}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_sub_H : vectorSpan ℝ G ≤ H)
    (hB_comp : IsCompact B) (hB_ne : B.Nonempty)
    (hB_sub_H : vectorSpan ℝ B ≤ H)
    (hR : coveringRadius (centeredSet G) B < ⊤) :
    convexificationIndex G B ≤ coveringRadius (centeredSet G) B := by
  set G₀ : Set (EuclideanSpace ℝ (Fin n)) := centeredSet G
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (vectorSpan ℝ G)) with hm0 | hm_pos
  · have hG₀_eq : G₀ = {0} :=
      centeredSet_eq_singleton_zero_of_finrank_zero hG_comp hG_ne hG_conv hm0
    have hB_conv : Convex ℝ B := coveringRadius_singleton_zero_lt_top_iff.mp (hG₀_eq ▸ hR)
    rw [convexificationIndex_eq_zero_of_convex hG_conv hB_conv]
    exact bot_le
  · have hm1 : Module.finrank ℝ (vectorSpan ℝ G) = 1 :=
      le_antisymm ((Submodule.finrank_mono hG_sub_H).trans_eq hH_fr) hm_pos
    have hvspan_eq_H : vectorSpan ℝ G = H :=
      Submodule.eq_of_le_of_finrank_eq hG_sub_H (hm1.trans hH_fr.symm)
    have hG₀_def : G₀ = (-relativeCentroid G) +ᵥ G := centeredSet_def G
    have hG₀_comp : IsCompact G₀ := hG₀_def ▸ hG_comp.vadd _
    have hG₀_ne : G₀.Nonempty := hG₀_def ▸ hG_ne.vadd_set
    have hG₀_conv : Convex ℝ G₀ := hG₀_def ▸ hG_conv.vadd _
    have h0_ri : (0 : EuclideanSpace ℝ (Fin n)) ∈ intrinsicInterior ℝ G₀ :=
      zero_mem_intrinsicInterior_centeredSet hG_comp hG_ne hG_conv
    have h0_G₀ : (0 : EuclideanSpace ℝ (Fin n)) ∈ G₀ := intrinsicInterior_subset h0_ri
    have hvspan_G₀ : vectorSpan ℝ G₀ = H :=
      (hG₀_def ▸ vectorSpan_vadd_eq_self (-relativeCentroid G) G).trans hvspan_eq_H
    have _ : Nontrivial H := Module.nontrivial_of_finrank_pos (hH_fr ▸ zero_lt_one)
    obtain ⟨e₀, he₀_ne⟩ := exists_ne (0 : H)
    have he₀_val_ne : (e₀ : EuclideanSpace ℝ (Fin n)) ≠ 0 := Subtype.coe_ne_coe.mpr he₀_ne
    obtain ⟨e, he_H, he_norm⟩ : ∃ e ∈ H, ‖e‖ = 1 :=
      ⟨‖(e₀ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (e₀ : EuclideanSpace ℝ (Fin n)),
        H.smul_mem _ e₀.2, by
          simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
          exact inv_mul_cancel₀ (norm_pos_iff.mpr he₀_val_ne).ne'⟩
    have hspan_e : (ℝ ∙ e) = H :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he_H))
        (by rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [he_norm]; exact one_ne_zero)),
          hH_fr])
    have hcoord_H : ∀ y ∈ H, y = ⟪e, y⟫ • e := fun y hy ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan_e.symm ▸ hy)
      simp [inner_smul_right, he_norm]
    let IG : Set ℝ := (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪e, y⟫) '' G₀
    have hIG_comp : IsCompact IG := hG₀_comp.image (continuous_const.inner continuous_id)
    have hIG_ne : IG.Nonempty := ⟨0, 0, h0_G₀, inner_zero_right e⟩
    have hIG_conv : Convex ℝ IG := hG₀_conv.linear_image (innerₛₗ ℝ e)
    have hIG_eq : IG = Icc (sInf IG) (sSup IG) :=
      hIG_conv.convexHull_eq.symm.trans (convexHull_real_eq_Icc_of_isCompact hIG_comp hIG_ne)
    set a : ℝ := -sInf IG
    set b : ℝ := sSup IG
    have hIG_ab : IG = Icc (-a) b := by dsimp only [a]; rw [neg_neg]; exact hIG_eq
    have h0_ab : (0 : ℝ) ∈ Icc (-a) b :=
      hIG_ab ▸ (⟨0, h0_G₀, inner_zero_right e⟩ : (0 : ℝ) ∈ IG)
    have ha_nn : 0 ≤ a := by linarith [h0_ab.1]
    have hb_nn : 0 ≤ b := h0_ab.2
    have hG₀_char : ∀ y : EuclideanSpace ℝ (Fin n), y ∈ G₀ ↔ ∃ s ∈ Icc (-a) b, y = s • e := by
      intro y
      constructor
      · intro hy
        have hyH : y ∈ H := by
          rw [← hvspan_G₀, vectorSpan_def]
          simpa using Submodule.subset_span (vsub_mem_vsub hy h0_G₀)
        refine ⟨⟪e, y⟫, hIG_ab ▸ ⟨y, hy, rfl⟩, hcoord_H y hyH⟩
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨z, hzG₀, hzs⟩ := hIG_ab.symm ▸ hs
        have hzH : z ∈ H := by
          rw [← hvspan_G₀, vectorSpan_def]
          simpa using Submodule.subset_span (vsub_mem_vsub hzG₀ h0_G₀)
        have hzeq : s • e = z := by rw [← hzs, ← hcoord_H z hzH]
        rwa [hzeq]
    obtain ⟨x₀, hx₀B⟩ := hB_ne
    let SB : Set ℝ := (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪e, z - x₀⟫) '' B
    have hSB_comp : IsCompact SB :=
      hB_comp.image (continuous_const.inner (continuous_id.sub continuous_const))
    have hSB_ne : SB.Nonempty := ⟨0, x₀, hx₀B, by simp⟩
    have hB_char : ∀ z : EuclideanSpace ℝ (Fin n), z ∈ B ↔ ∃ r ∈ SB, z = x₀ + r • e := by
      intro z
      constructor
      · intro hz
        have hzx_H : z - x₀ ∈ H := hB_sub_H (vectorSpan_def ℝ B ▸ Submodule.subset_span
          (vsub_mem_vsub hz hx₀B))
        refine ⟨⟪e, z - x₀⟫, ⟨z, hz, rfl⟩, ?_⟩
        rw [← hcoord_H (z - x₀) hzx_H]
        abel
      · rintro ⟨r, ⟨w, hwB, rfl⟩, rfl⟩
        have hwx_H : w - x₀ ∈ H := hB_sub_H (vectorSpan_def ℝ B ▸ Submodule.subset_span
          (vsub_mem_vsub hwB hx₀B))
        have hweq : x₀ + ⟪e, w - x₀⟫ • e = w := by
          rw [← hcoord_H (w - x₀) hwx_H]
          abel
        rwa [hweq]
    rw [← convexificationIndex_vadd_left (-relativeCentroid G) G B, coveringRadius_def]
    refine le_sInf ?_
    rintro _ ⟨t, ht_pos, rfl, hsub⟩
    refine convexificationIndex_le_of_convex ht_pos ?_
    have hSB_hull_sub : Icc (sInf SB) (sSup SB) ⊆ SB + Icc (-t * a) (t * b) := by
      rw [← convexHull_real_eq_Icc_of_isCompact hSB_comp hSB_ne]
      intro y hy
      have hy_vec : x₀ + y • e ∈ convexHull ℝ B := by
        rw [mem_convexHull_iff_exists_fintype] at hy ⊢
        obtain ⟨ι, _, α, c, hα_nn, hα_sum, hc_mem, rfl⟩ := hy
        refine ⟨ι, inferInstance, α, fun i ↦ x₀ + c i • e, hα_nn, hα_sum,
          fun i ↦ (hB_char _).mpr ⟨c i, hc_mem i, rfl⟩, ?_⟩
        simp only [smul_eq_mul]
        simp_rw [smul_add, smul_smul]
        rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, hα_sum, one_smul]
      obtain ⟨b₁, hb₁B, _, ⟨g₁, hg₁G₀, rfl⟩, hxy⟩ := hsub hy_vec
      obtain ⟨r₁, hr₁SB, rfl⟩ := (hB_char b₁).mp hb₁B
      obtain ⟨s₁, hs₁ab, rfl⟩ := (hG₀_char g₁).mp hg₁G₀
      have hcoord_eq : y = r₁ + t * s₁ := by
        have h1 : (y - (r₁ + t * s₁)) • e = 0 := by
          have h2 : (x₀ + y • e) - (x₀ + r₁ • e + t • (s₁ • e)) = 0 := sub_eq_zero.mpr hxy.symm
          have h3 : (y - (r₁ + t * s₁)) • e =
              (x₀ + y • e) - (x₀ + r₁ • e + t • (s₁ • e)) := by
            rw [smul_smul, sub_smul, add_smul]
            abel
          exact h3.trans h2
        have h3 := congr_arg norm h1
        rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one, norm_zero, abs_eq_zero] at h3
        exact sub_eq_zero.mp h3
      rw [hcoord_eq]
      exact ⟨r₁, hr₁SB, t * s₁,
        ⟨by nlinarith [hs₁ab.1], by nlinarith [hs₁ab.2]⟩, rfl⟩
    have hsum_Icc : SB + Icc (-t * a) (t * b) = Icc (sInf SB - t * a) (sSup SB + t * b) := by
      apply subset_antisymm
      · rintro _ ⟨r, hr, u, hu, rfl⟩
        exact ⟨by linarith [csInf_le hSB_comp.bddBelow hr, hu.1],
          by linarith [le_csSup hSB_comp.bddAbove hr, hu.2]⟩
      · intro y hy
        by_cases hlt_inf : y < sInf SB
        · refine ⟨sInf SB, hSB_comp.sInf_mem hSB_ne, y - sInf SB,
            ⟨by linarith [hy.1], by nlinarith⟩, add_sub_cancel _ _⟩
        · push Not at hlt_inf
          by_cases hgt_sup : sSup SB < y
          · refine ⟨sSup SB, hSB_comp.sSup_mem hSB_ne, y - sSup SB,
              ⟨by nlinarith, by linarith [hy.2]⟩, add_sub_cancel _ _⟩
          · push Not at hgt_sup
            exact hSB_hull_sub ⟨hlt_inf, hgt_sup⟩
    have himg_eq : (fun y : ℝ ↦ x₀ + y • e) '' Icc (sInf SB - t * a) (sSup SB + t * b) =
        B + t • G₀ := by
      rw [← hsum_Icc]
      ext z
      simp only [mem_image, Set.mem_add, mem_smul_set]
      constructor
      · rintro ⟨_, ⟨r, hr, u, hu, rfl⟩, rfl⟩
        refine ⟨x₀ + r • e, (hB_char _).mpr ⟨r, hr, rfl⟩,
          t • ((u / t) • e), ⟨(u / t) • e, (hG₀_char _).mpr ⟨u / t, ?_, rfl⟩, rfl⟩, ?_⟩
        · constructor
          · rw [le_div_iff₀ ht_pos]; linarith [hu.1]
          · rw [div_le_iff₀ ht_pos]; linarith [hu.2]
        · rw [smul_smul, mul_div_cancel₀ _ ht_pos.ne', add_smul, add_assoc]
      · rintro ⟨b₁, hb₁, _, ⟨g₁, hg₁, rfl⟩, rfl⟩
        obtain ⟨r, hr, rfl⟩ := (hB_char b₁).mp hb₁
        obtain ⟨s, hs, rfl⟩ := (hG₀_char g₁).mp hg₁
        refine ⟨r + t * s, ⟨r, hr, t * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, rfl⟩, ?_⟩
        rw [smul_smul, add_smul, add_assoc]
    rw [← hG₀_def, ← himg_eq]
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ w₁ w₂ hw₁ hw₂ hwsum
    refine ⟨w₁ * y₁ + w₂ * y₂, (convex_Icc _ _) hy₁ hy₂ hw₁ hw₂ hwsum, ?_⟩
    dsimp only
    rw [add_smul, smul_add, smul_add, smul_smul, smul_smul]
    have hx₀_sum : w₁ • x₀ + w₂ • x₀ = x₀ := by rw [← add_smul, hwsum, one_smul]
    nth_rw 1 [← hx₀_sum]
    abel

end OrthogonalityAndOneDim

/-! ### 4. Isometric transport and backward induction for Theorem 1.2 -/

section InductiveStepAndMain

private lemma convexificationIndex_image_linearIsometry {m n : ℕ}
    (ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K A : Set (EuclideanSpace ℝ (Fin m))) :
    convexificationIndex (ι '' K) (ι '' A) = convexificationIndex K A := by
  have heq : ∀ lam : ℝ, Convex ℝ ((ι '' A) + lam • (ι '' K)) ↔ Convex ℝ (A + lam • K) := by
    intro lam
    have hset : (ι '' A) + lam • (ι '' K) = ι '' (A + lam • K) := by
      ext z
      simp only [Set.mem_add, mem_smul_set, mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
        exact ⟨a + lam • k, ⟨a, ha, lam • k, ⟨k, hk, rfl⟩, rfl⟩, by rw [map_add, map_smul]⟩
      · rintro ⟨_, ⟨a, ha, _, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
        exact ⟨ι a, ⟨a, ha, rfl⟩, lam • ι k, ⟨ι k, ⟨k, hk, rfl⟩, rfl⟩, by rw [map_add, map_smul]⟩
    rw [hset]
    refine ⟨fun h x hx y hy a b ha hb hab ↦ ?_, fun h ↦ h.linear_image ι.toLinearMap⟩
    obtain ⟨z, hz, hzeq⟩ := h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ha hb hab
    have hzeq' : ι z = ι (a • x + b • y) := by rw [hzeq, map_add, map_smul, map_smul]
    exact ι.injective hzeq' ▸ hz
  simp only [convexificationIndex_def, heq]

private lemma coveringRadius_image_linearIsometry {m n : ℕ}
    (ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (G B : Set (EuclideanSpace ℝ (Fin m))) :
    coveringRadius (ι '' G) (ι '' B) = coveringRadius G B := by
  have heq : ∀ t : ℝ, convexHull ℝ (ι '' B) ⊆ (ι '' B) + t • (ι '' G) ↔
      convexHull ℝ B ⊆ B + t • G := by
    intro t
    have hset : (ι '' B) + t • (ι '' G) = ι '' (B + t • G) := by
      ext z
      simp only [Set.mem_add, mem_smul_set, mem_image]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, _, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
        exact ⟨b + t • g, ⟨b, hb, t • g, ⟨g, hg, rfl⟩, rfl⟩, by rw [map_add, map_smul]⟩
      · rintro ⟨_, ⟨b, hb, _, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
        exact ⟨ι b, ⟨b, hb, rfl⟩, t • ι g, ⟨ι g, ⟨g, hg, rfl⟩, rfl⟩, by rw [map_add, map_smul]⟩
    change convexHull ℝ (ι.toLinearMap '' B) ⊆ (ι '' B) + t • (ι '' G) ↔
      convexHull ℝ B ⊆ B + t • G
    rw [← LinearMap.image_convexHull, hset]
    change ι '' (convexHull ℝ B) ⊆ ι '' (B + t • G) ↔ convexHull ℝ B ⊆ B + t • G
    rw [Set.image_subset_image_iff ι.injective]
  simp only [coveringRadius_def, heq]

private lemma relativeCentroid_image_linearIsometry {m n : ℕ}
    (ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {G : Set (EuclideanSpace ℝ (Fin m))}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (_hG_conv : Convex ℝ G) :
    relativeCentroid (ι '' G) = ι (relativeCentroid G) := by
  obtain ⟨x₀, hx₀⟩ := hG_ne
  set F₁ : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := vectorSpan ℝ G
  set F₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := vectorSpan ℝ (ι '' G)
  have hF₂_eq : F₂ = F₁.map ι.toLinearMap := by
    simp only [F₁, F₂, vectorSpan_def, Submodule.map_span]
    congr 1; ext z
    simp only [Set.mem_vsub, mem_image, vsub_eq_sub]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, map_sub ι a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨ι a, ⟨a, ha, rfl⟩, ι b, ⟨b, hb, rfl⟩, (map_sub ι a b).symm⟩
  have hbij : Function.Bijective (fun v : F₁ ↦ (⟨ι v.1, hF₂_eq ▸ ⟨v.1, v.2, rfl⟩⟩ : F₂)) := by
    refine ⟨fun u v huv ↦ Subtype.ext (ι.injective (congr_arg Subtype.val huv)), fun w ↦ ?_⟩
    have hw2 : w.1 ∈ F₁.map ι.toLinearMap := by
      rw [← hF₂_eq]
      exact w.2
    obtain ⟨v, hv, hvw⟩ := hw2
    exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩
  let eLin : F₁ ≃ₗ[ℝ] F₂ :=
    LinearEquiv.ofBijective
      { toFun := fun v ↦ ⟨ι v.1, hF₂_eq ▸ ⟨v.1, v.2, rfl⟩⟩
        map_add' := fun u v ↦ Subtype.ext (map_add ι u.1 v.1)
        map_smul' := fun r v ↦ Subtype.ext (map_smul ι r v.1) } hbij
  let e : F₁ ≃ₗᵢ[ℝ] F₂ :=
    { eLin with norm_map' := fun v ↦ ι.norm_map v.1 }
  have he_proj : ∀ g : EuclideanSpace ℝ (Fin m),
      e (F₁.orthogonalProjectionOnto g) = F₂.orthogonalProjectionOnto (ι g) := by
    intro g
    have horth : (e (F₁.orthogonalProjectionOnto g) : EuclideanSpace ℝ (Fin n)) - ι g ∈ F₂ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hw_map : w ∈ F₁.map ι.toLinearMap := by rw [← hF₂_eq]; exact hw
      obtain ⟨v, hv, rfl⟩ := hw_map
      rw [real_inner_comm]
      change ⟪ι (F₁.orthogonalProjectionOnto g : EuclideanSpace ℝ (Fin m)) - ι g, ι v⟫ = 0
      rw [← map_sub, ι.inner_map_map, real_inner_comm]
      have hmem1 : (F₁.orthogonalProjectionOnto g : EuclideanSpace ℝ (Fin m)) - g ∈ F₁ᗮ := by
        have hsub := F₁ᗮ.neg_mem (Submodule.sub_starProjection_mem_orthogonal (K := F₁) g)
        have heq : -(g - F₁.starProjection g) =
            (F₁.orthogonalProjectionOnto g : EuclideanSpace ℝ (Fin m)) - g := by
          rw [Submodule.starProjection_apply_eq_isComplProjection,
            Submodule.orthogonalProjectionOnto_apply_eq_projectionOnto]
          abel
        rwa [heq] at hsub
      exact hmem1 v hv
    have hdiff : (e (F₁.orthogonalProjectionOnto g) : EuclideanSpace ℝ (Fin n)) -
        (F₂.orthogonalProjectionOnto (ι g) : EuclideanSpace ℝ (Fin n)) ∈ F₂ᗮ := by
      have hsub2 : (F₂.orthogonalProjectionOnto (ι g) : EuclideanSpace ℝ (Fin n)) - ι g ∈ F₂ᗮ := by
        have hsub := F₂ᗮ.neg_mem (Submodule.sub_starProjection_mem_orthogonal (K := F₂) (ι g))
        have heq : -(ι g - F₂.starProjection (ι g)) =
            (F₂.orthogonalProjectionOnto (ι g) : EuclideanSpace ℝ (Fin n)) - ι g := by
          rw [Submodule.starProjection_apply_eq_isComplProjection,
            Submodule.orthogonalProjectionOnto_apply_eq_projectionOnto]
          abel
        rwa [heq] at hsub
      have h1 : (e (F₁.orthogonalProjectionOnto g) : EuclideanSpace ℝ (Fin n)) -
          (F₂.orthogonalProjectionOnto (ι g) : EuclideanSpace ℝ (Fin n)) =
          ((e (F₁.orthogonalProjectionOnto g) : EuclideanSpace ℝ (Fin n)) - ι g) -
          ((F₂.orthogonalProjectionOnto (ι g) : EuclideanSpace ℝ (Fin n)) - ι g) := by abel
      rw [h1]
      exact F₂ᗮ.sub_mem horth hsub2
    have hmemF₂ : (e (F₁.orthogonalProjectionOnto g) : EuclideanSpace ℝ (Fin n)) -
        (F₂.orthogonalProjectionOnto (ι g) : EuclideanSpace ℝ (Fin n)) ∈ F₂ :=
      F₂.sub_mem (e (F₁.orthogonalProjectionOnto g)).2 (F₂.orthogonalProjectionOnto (ι g)).2
    have hbot : (e (F₁.orthogonalProjectionOnto g) : EuclideanSpace ℝ (Fin n)) -
        (F₂.orthogonalProjectionOnto (ι g) : EuclideanSpace ℝ (Fin n)) ∈
        (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
      rw [← Submodule.inf_orthogonal_eq_bot F₂]
      exact ⟨hmemF₂, hdiff⟩
    exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot (R := ℝ)).mp hbot))
  let b₁ := stdOrthonormalBasis ℝ F₁
  let b₂ := stdOrthonormalBasis ℝ F₂
  let ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ F₁)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ F₂)) :=
    b₁.repr.symm.trans (e.trans b₂.repr)
  let coord₁ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ F₁))) :=
    b₁.repr '' (F₁.orthogonalProjectionOnto '' G)
  let coord₂ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ F₂))) :=
    b₂.repr '' (F₂.orthogonalProjectionOnto '' (ι '' G))
  have hcoord_eq : coord₂ = ψ '' coord₁ := by
    ext z
    simp only [coord₁, coord₂, ψ, LinearIsometryEquiv.trans_apply, mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      refine ⟨b₁.repr (F₁.orthogonalProjectionOnto g),
        ⟨F₁.orthogonalProjectionOnto g, ⟨g, hg, rfl⟩, rfl⟩, ?_⟩
      rw [b₁.repr.symm_apply_apply, he_proj g]
    · rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
      refine ⟨F₂.orthogonalProjectionOnto (ι g), ⟨ι g, ⟨g, hg, rfl⟩, rfl⟩, ?_⟩
      rw [b₁.repr.symm_apply_apply, he_proj g]
  have hcoord₁_comp : IsCompact coord₁ :=
    (hG_comp.image F₁.orthogonalProjectionOnto.continuous).image b₁.repr.continuous
  have hcoord₁_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ F₁)) ↦ x)
      coord₁ volume :=
    continuous_id.continuousOn.integrableOn_compact hcoord₁_comp
  have hψ_mp : MeasurePreserving ψ volume volume := ψ.measurePreserving
  have hvol_eq : volume.real coord₂ = volume.real coord₁ := by
    rw [hcoord_eq, Measure.real, Measure.real]
    have hpre := hψ_mp.measure_preimage_emb ψ.toHomeomorph.measurableEmbedding (ψ '' coord₁)
    rw [Set.preimage_image_eq _ ψ.injective] at hpre
    exact congr_arg ENNReal.toReal hpre.symm
  have hint_eq : ∫ y in coord₂, y = ψ (∫ x in coord₁, x) := by
    rw [hcoord_eq,
      hψ_mp.setIntegral_image_emb ψ.toHomeomorph.measurableEmbedding (fun y ↦ y) coord₁]
    have hcoe : ∀ x : EuclideanSpace ℝ (Fin (Module.finrank ℝ F₁)),
        (ψ.toContinuousLinearEquiv.toContinuousLinearMap : _ → _) x = ψ x := fun _ ↦ rfl
    simp_rw [← hcoe]
    exact ψ.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hcoord₁_int
  have hcent_eq : Convex.centroid coord₂ = ψ (Convex.centroid coord₁) := by
    rw [Convex.centroid_def, Convex.centroid_def, hvol_eq, hint_eq, map_smul]
  rw [relativeCentroid_eq_add_centroid (show ι x₀ ∈ ι '' G from ⟨x₀, hx₀, rfl⟩),
    relativeCentroid_eq_add_centroid hx₀, map_add]
  congr 1
  change F₂.subtypeL (b₂.repr.symm (Convex.centroid coord₂) - F₂.orthogonalProjectionOnto (ι x₀)) =
    ι (F₁.subtypeL (b₁.repr.symm (Convex.centroid coord₁) - F₁.orthogonalProjectionOnto x₀))
  rw [hcent_eq, ← he_proj x₀]
  have hb₂_eq :
      b₂.repr.symm (ψ (Convex.centroid coord₁)) = e (b₁.repr.symm (Convex.centroid coord₁)) := by
    dsimp only [ψ]
    simp only [LinearIsometryEquiv.trans_apply, b₂.repr.symm_apply_apply]
  rw [hb₂_eq, ← map_sub]
  rfl

private lemma centeredSet_image_linearIsometry {m n : ℕ}
    (ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {G : Set (EuclideanSpace ℝ (Fin m))}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G) :
    centeredSet (ι '' G) = ι '' (centeredSet G) := by
  rw [centeredSet_def, centeredSet_def,
    relativeCentroid_image_linearIsometry ι hG_comp hG_ne hG_conv]
  ext z
  simp only [mem_vadd_set, mem_image, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨-relativeCentroid G + g, ⟨g, hg, rfl⟩, by rw [map_add, map_neg]⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨ι g, ⟨g, hg, rfl⟩, by rw [map_add, map_neg]⟩

private lemma exposedSet_image_linearIsometry {m n : ℕ}
    (ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin m))) (w : EuclideanSpace ℝ (Fin m)) :
    ι '' exposedSet S w = exposedSet (ι '' S) (ι w) := by
  have hsupp : supportFun (ι '' S) (ι w) = supportFun S w := by
    simp only [supportFun_def]
    congr 1; ext r; simp only [mem_image]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, ι.inner_map_map y w ▸ h⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨ι y, ⟨y, hy, rfl⟩, (ι.inner_map_map y w).symm ▸ h⟩⟩
  ext z
  simp only [mem_image, exposedSet_def, mem_ofPred_eq, hsupp]
  exact ⟨fun ⟨x, ⟨hxS, hxw⟩, hxz⟩ ↦ ⟨⟨x, hxS, hxz⟩, hxz ▸ (ι.inner_map_map x w).trans hxw⟩,
    fun ⟨⟨x, hxS, hxz⟩, hzw⟩ ↦ ⟨x, ⟨hxS, (ι.inner_map_map x w).symm.trans (hxz ▸ hzw)⟩, hxz⟩⟩

private lemma inductive_step_bound {n j : ℕ}
    {K A : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hR : (⨆ u : OrthoFrame n j,
      coveringRadius (centeredSet (iteratedExposedSet K u.1)) (iteratedExposedSet A u.1)) < ⊤)
    (hC_succ : (⨆ u : OrthoFrame n (j + 1),
      convexificationIndex (iteratedExposedSet K u.1) (iteratedExposedSet A u.1)) < ⊤) :
    (⨆ u : OrthoFrame n j,
      convexificationIndex (iteratedExposedSet K u.1) (iteratedExposedSet A u.1)) < ⊤ := by
  set Rj : ℝ≥0∞ := ⨆ u : OrthoFrame n j,
    coveringRadius (centeredSet (iteratedExposedSet K u.1)) (iteratedExposedSet A u.1)
  set Csucc : ℝ≥0∞ := ⨆ u : OrthoFrame n (j + 1),
    convexificationIndex (iteratedExposedSet K u.1) (iteratedExposedSet A u.1)
  set B_rhs : ℝ≥0∞ := max Rj (ENNReal.ofReal ((n - j : ℕ) + 1) * Csucc)
  have hB_lt : B_rhs < ⊤ := max_lt hR (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_succ)
  have hu_bound : ∀ u : OrthoFrame n j,
      convexificationIndex (iteratedExposedSet K u.1) (iteratedExposedSet A u.1) ≤ B_rhs := by
    intro u
    set Ku := iteratedExposedSet K u.1
    set Au := iteratedExposedSet A u.1
    have hKu_comp : IsCompact Ku := isCompact_iteratedExposedSet hK_comp hK_ne u.1
    have hKu_ne : Ku.Nonempty := iteratedExposedSet_nonempty hK_comp hK_ne u.1
    have hKu_conv : Convex ℝ Ku := convex_iteratedExposedSet hK_comp hK_ne hK_conv u.1
    have hAu_comp : IsCompact Au := isCompact_iteratedExposedSet hA_comp hA_ne u.1
    have hAu_ne : Au.Nonempty := iteratedExposedSet_nonempty hA_comp hA_ne u.1
    have hRu_lt : coveringRadius (centeredSet Ku) Au < ⊤ :=
      (le_iSup (fun w : OrthoFrame n j ↦
        coveringRadius (centeredSet (iteratedExposedSet K w.1))
          (iteratedExposedSet A w.1)) u).trans_lt hR
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ (vectorSpan ℝ Ku)) with hm0 | hm_pos
    · have hKu_cent : centeredSet Ku = {0} :=
        centeredSet_eq_singleton_zero_of_finrank_zero hKu_comp hKu_ne hKu_conv hm0
      have hAu_conv : Convex ℝ Au :=
        coveringRadius_singleton_zero_lt_top_iff.mp (hKu_cent ▸ hRu_lt)
      rw [convexificationIndex_eq_zero_of_convex hKu_conv hAu_conv]
      exact bot_le
    · set Hu : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ (Set.range u.1))ᗮ
      have hKu_le_Hu : vectorSpan ℝ Ku ≤ Hu := vectorSpan_iteratedExposedSet_le_orthogonal K u.1
      have hAu_le_Hu : vectorSpan ℝ Au ≤ Hu := vectorSpan_iteratedExposedSet_le_orthogonal A u.1
      have hHu_fr : Module.finrank ℝ Hu = n - j := finrank_orthogonal_span_orthoFrame u
      obtain ⟨pK, hpK⟩ := hKu_ne
      obtain ⟨pA, hpA⟩ := hAu_ne
      set K' : Set (EuclideanSpace ℝ (Fin n)) := (-pK) +ᵥ Ku
      set A' : Set (EuclideanSpace ℝ (Fin n)) := (-pA) +ᵥ Au
      have hK'_sub : K' ⊆ Hu := by
        rintro _ ⟨x, hx, rfl⟩
        have hx_sub : x - pK ∈ Hu :=
          hKu_le_Hu (vectorSpan_def ℝ Ku ▸ Submodule.subset_span (vsub_mem_vsub hx hpK))
        have heq : -pK +ᵥ x = x - pK := by rw [vadd_eq_add]; abel
        change -pK +ᵥ x ∈ Hu
        rw [heq]
        exact hx_sub
      have hA'_sub : A' ⊆ Hu := by
        rintro _ ⟨x, hx, rfl⟩
        have hx_sub : x - pA ∈ Hu :=
          hAu_le_Hu (vectorSpan_def ℝ Au ▸ Submodule.subset_span (vsub_mem_vsub hx hpA))
        have heq : -pA +ᵥ x = x - pA := by rw [vadd_eq_add]; abel
        change -pA +ᵥ x ∈ Hu
        rw [heq]
        exact hx_sub
      let b := stdOrthonormalBasis ℝ Hu
      let ι : EuclideanSpace ℝ (Fin (Module.finrank ℝ Hu)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
        Hu.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
      let K'' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ Hu))) :=
        b.repr '' (Hu.orthogonalProjectionOnto '' K')
      let A'' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ Hu))) :=
        b.repr '' (Hu.orthogonalProjectionOnto '' A')
      have hK'_comp : IsCompact K' := hKu_comp.vadd (-pK)
      have hK'_ne : K'.Nonempty := ⟨-pK +ᵥ pK, pK, hpK, rfl⟩
      have hK'_conv : Convex ℝ K' := hKu_conv.vadd (-pK)
      have hA'_comp : IsCompact A' := hAu_comp.vadd (-pA)
      have hA'_ne : A'.Nonempty := ⟨-pA +ᵥ pA, pA, hpA, rfl⟩
      have hι_K'' : ι '' K'' = K' := by
        ext z
        simp only [K'', ι, LinearIsometry.coe_comp, Submodule.coe_subtypeₗᵢ,
          LinearIsometryEquiv.coe_toLinearIsometry, Function.comp_apply, mem_image]
        constructor
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          rw [b.repr.symm_apply_apply]
          have hproj := congr_arg Subtype.val
            (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hK'_sub hx⟩)
          change (Hu.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) ∈ K'
          rwa [hproj]
        · intro hz
          refine ⟨b.repr (Hu.orthogonalProjectionOnto z),
            ⟨Hu.orthogonalProjectionOnto z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
          rw [b.repr.symm_apply_apply]
          exact congr_arg Subtype.val
            (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨z, hK'_sub hz⟩)
      have hι_A'' : ι '' A'' = A' := by
        ext z
        simp only [A'', ι, LinearIsometry.coe_comp, Submodule.coe_subtypeₗᵢ,
          LinearIsometryEquiv.coe_toLinearIsometry, Function.comp_apply, mem_image]
        constructor
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          rw [b.repr.symm_apply_apply]
          have hproj := congr_arg Subtype.val
            (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hA'_sub hx⟩)
          change (Hu.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin n)) ∈ A'
          rwa [hproj]
        · intro hz
          refine ⟨b.repr (Hu.orthogonalProjectionOnto z),
            ⟨Hu.orthogonalProjectionOnto z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
          rw [b.repr.symm_apply_apply]
          exact congr_arg Subtype.val
            (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨z, hA'_sub hz⟩)
      have hK''_comp : IsCompact K'' :=
        (hK'_comp.image Hu.orthogonalProjectionOnto.continuous).image b.repr.continuous
      have hK''_ne : K''.Nonempty := (hK'_ne.image _).image _
      have hK''_conv : Convex ℝ K'' :=
        (hK'_conv.linear_image Hu.orthogonalProjectionOnto.toLinearMap).linear_image
          b.repr.toLinearMap
      have hA''_comp : IsCompact A'' :=
        (hA'_comp.image Hu.orthogonalProjectionOnto.continuous).image b.repr.continuous
      have hA''_ne : A''.Nonempty := (hA'_ne.image _).image _
      have hK''_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ K'') := by
        have hv1 : vectorSpan ℝ K' = vectorSpan ℝ Ku := vectorSpan_vadd_eq_self (-pK) Ku
        have hle_fr : Module.finrank ℝ (vectorSpan ℝ K') ≤ Module.finrank ℝ (vectorSpan ℝ K'') := by
          have hmap : vectorSpan ℝ (ι '' K'') ≤ (vectorSpan ℝ K'').map ι.toLinearMap := by
            rw [vectorSpan_def, Submodule.span_le]
            rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
            exact ⟨x - y, vectorSpan_def ℝ K'' ▸ Submodule.subset_span (vsub_mem_vsub hx hy),
              map_sub ι x y⟩
          rw [hι_K''] at hmap
          exact (Submodule.finrank_mono hmap).trans (Submodule.finrank_map_le _ _)
        rw [hv1] at hle_fr
        exact hm_pos.trans_le hle_fr
      have hΛ''_le : faceConvexificationSup (Module.finrank ℝ Hu) K'' A'' ≤ Csucc := by
        rw [faceConvexificationSup_def]
        refine iSup_le fun w ↦ ?_
        let v : EuclideanSpace ℝ (Fin n) := ι w.1
        have hv_sph : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [mem_sphere_zero_iff_norm]
          dsimp only [v]
          rw [ι.norm_map]
          exact mem_sphere_zero_iff_norm.mp w.2
        have hv_Hu : v ∈ Hu := (b.repr.symm w.1).2
        let u' : OrthoFrame n (j + 1) :=
          ⟨Fin.snoc u.1 v,
            fun i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hv_sph)
              (fun k ↦ by simpa [Fin.snoc_castSucc] using u.2.1 k) i,
            fun i₁ ↦ Fin.lastCases
              (fun i₂ ↦ Fin.lastCases (fun h ↦ absurd rfl h) (fun k₂ _ ↦ by
                simp only [Fin.snoc_last, Fin.snoc_castSucc]
                rw [real_inner_comm]
                exact hv_Hu (u.1 k₂) (Submodule.subset_span ⟨k₂, rfl⟩)) i₂)
              (fun k₁ i₂ ↦ Fin.lastCases (fun _ ↦ by
                simp only [Fin.snoc_last, Fin.snoc_castSucc]
                exact hv_Hu (u.1 k₁) (Submodule.subset_span ⟨k₁, rfl⟩))
                (fun k₂ hne ↦ by
                  simp only [Fin.snoc_castSucc]
                  exact u.2.2 k₁ k₂ (fun h ↦ hne (congr_arg Fin.castSucc h))) i₂) i₁⟩
        have hinit : Fin.init u'.1 = u.1 := by dsimp only [u']; exact Fin.init_snoc _ _
        have hlast : u'.1 (Fin.last j) = v := by dsimp only [u']; exact Fin.snoc_last _ _
        have hexp_K : ι '' (exposedSet K'' w.1) = (-pK) +ᵥ iteratedExposedSet K u'.1 := by
          rw [exposedSet_image_linearIsometry, hι_K'']
          change exposedSet ((-pK) +ᵥ Ku) v = (-pK) +ᵥ iteratedExposedSet K u'.1
          rw [exposedSet_vadd hKu_comp ⟨pK, hpK⟩ (-pK) v, iteratedExposedSet_succ,
            hinit, hlast]
        have hexp_A : ι '' (exposedSet A'' w.1) = (-pA) +ᵥ iteratedExposedSet A u'.1 := by
          rw [exposedSet_image_linearIsometry, hι_A'']
          change exposedSet ((-pA) +ᵥ Au) v = (-pA) +ᵥ iteratedExposedSet A u'.1
          rw [exposedSet_vadd hAu_comp ⟨pA, hpA⟩ (-pA) v, iteratedExposedSet_succ,
            hinit, hlast]
        calc convexificationIndex (exposedSet K'' w.1) (exposedSet A'' w.1)
          _ = convexificationIndex (ι '' exposedSet K'' w.1) (ι '' exposedSet A'' w.1) :=
              (convexificationIndex_image_linearIsometry ι _ _).symm
          _ = convexificationIndex ((-pK) +ᵥ iteratedExposedSet K u'.1)
                ((-pA) +ᵥ iteratedExposedSet A u'.1) := by rw [hexp_K, hexp_A]
          _ = convexificationIndex (iteratedExposedSet K u'.1) (iteratedExposedSet A u'.1) := by
              rw [convexificationIndex_vadd_left, convexificationIndex_vadd_right]
          _ ≤ Csucc := le_iSup (fun z : OrthoFrame n (j + 1) ↦
              convexificationIndex (iteratedExposedSet K z.1) (iteratedExposedSet A z.1)) u'
      have hΛ''_lt : faceConvexificationSup (Module.finrank ℝ Hu) K'' A'' < ⊤ :=
        hΛ''_le.trans_lt hC_succ
      obtain ⟨_, hbound''⟩ := (lemma_finite_convex_faces_condition
        hK''_comp hK''_conv hK''_dim hA''_comp hA''_ne).2 hΛ''_lt
      have hcov_eq : coveringRadius (centeredSet K'') A'' = coveringRadius (centeredSet Ku) Au := by
        rw [← coveringRadius_image_linearIsometry ι (centeredSet K'') A'',
          ← centeredSet_image_linearIsometry ι hK''_comp hK''_ne hK''_conv, hι_K'', hι_A'',
          centeredSet_vadd hKu_comp ⟨pK, hpK⟩ hKu_conv (-pK)]
        simp only [coveringRadius_def]
        congr 1; ext r
        simp only [mem_ofPred_eq]
        refine exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
        have hhull : convexHull ℝ ((-pA) +ᵥ Au) = (-pA) +ᵥ convexHull ℝ Au := by
          let φ := (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) (-pA)).toAffineMap
          change convexHull ℝ (φ '' Au) = φ '' convexHull ℝ Au
          exact (AffineMap.image_convexHull φ Au).symm
        have hadd : ((-pA) +ᵥ Au) + t • centeredSet Ku = (-pA) +ᵥ (Au + t • centeredSet Ku) := by
          ext z
          simp only [Set.mem_add, mem_vadd_set, vadd_eq_add]
          exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, g, hg, rfl⟩
                    exact ⟨a + g, ⟨a, ha, g, hg, rfl⟩, (add_assoc (-pA) a g).symm⟩,
                 by rintro ⟨_, ⟨a, ha, g, hg, rfl⟩, rfl⟩
                    exact ⟨-pA + a, ⟨a, ha, rfl⟩, g, hg, add_assoc (-pA) a g⟩⟩
        rw [hhull, hadd, Set.vadd_set_subset_vadd_set_iff]
      have hdim_le : Module.finrank ℝ (vectorSpan ℝ K'') ≤ n - j :=
        ((Submodule.finrank_le (vectorSpan ℝ K'')).trans_eq finrank_euclideanSpace_fin).trans_eq
          hHu_fr
      have hidx_eq : convexificationIndex Ku Au = convexificationIndex K'' A'' := by
        rw [← convexificationIndex_image_linearIsometry ι K'' A'', hι_K'', hι_A'',
          convexificationIndex_vadd_left, convexificationIndex_vadd_right]
      calc convexificationIndex Ku Au
        _ = convexificationIndex K'' A'' := hidx_eq
        _ ≤ max (coveringRadius (centeredSet K'') A'')
              (ENNReal.ofReal ((Module.finrank ℝ (vectorSpan ℝ K'') : ℝ) + 1) *
                faceConvexificationSup (Module.finrank ℝ Hu) K'' A'') := hbound''
        _ ≤ max Rj (ENNReal.ofReal ((n - j : ℕ) + 1) * Csucc) := by
            rw [hcov_eq]
            refine max_le_max
              (le_iSup (fun w : OrthoFrame n j ↦
                coveringRadius (centeredSet (iteratedExposedSet K w.1))
                  (iteratedExposedSet A w.1)) u) ?_
            have hcast :
                ((Module.finrank ℝ (vectorSpan ℝ K'') : ℝ) + 1) ≤ ((n - j : ℕ) : ℝ) + 1 := by
              have : (Module.finrank ℝ (vectorSpan ℝ K'') : ℝ) ≤ ((n - j : ℕ) : ℝ) :=
                Nat.cast_le.mpr hdim_le
              linarith
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal hcast) hΛ''_le
  exact (iSup_le hu_bound).trans_lt hB_lt

/-- Theorem 1.2:
For `n ≥ 2`, compact convex `K ⊂ ℝ^n` with `dim(K) ≥ 1`, and nonempty compact `A ⊂ ℝ^n`,
`c^{(K)}(A) < ∞` if and only if `sup_{u ∈ O_j} ρ^{(K_u^*)}(A_u) < ∞` for all `1 ≤ j ≤ n - 1`. -/
theorem theorem_main_centroid_criterion {n : ℕ} (hn : 2 ≤ n)
    {K A : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (hK_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ K))
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty) :
    convexificationIndex K A < ⊤ ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
        (⨆ u : OrthoFrame n j,
          coveringRadius (centeredSet (iteratedExposedSet K u.1))
            (iteratedExposedSet A u.1)) < ⊤ := by
  constructor
  · intro hidx j hj1 hjn
    set M : ℝ≥0∞ := convexificationIndex K A
    have hΛ_le : faceConvexificationSup n K A ≤ M :=
      lemma_iterative_bound_schneider hA_comp hA_ne hK_comp hK_ne hK_conv
    have hu_le : ∀ u : OrthoFrame n j,
        coveringRadius (centeredSet (iteratedExposedSet K u.1)) (iteratedExposedSet A u.1) ≤ M := by
      intro u
      have h0_ri := zero_mem_intrinsicInterior_centeredSet
        (isCompact_iteratedExposedSet hK_comp hK_ne u.1)
        (iteratedExposedSet_nonempty hK_comp hK_ne u.1)
        (convex_iteratedExposedSet hK_comp hK_ne hK_conv u.1)
      rw [centeredSet_def] at h0_ri ⊢
      exact (lemma_iterative_bounded_faces hK_comp hK_ne hK_conv hA_comp hA_ne hΛ_le hj1 hjn u).2
        (-relativeCentroid (iteratedExposedSet K u.1)) h0_ri
    exact (iSup_le hu_le).trans_lt hidx
  · intro hR_all
    let R : ℕ → ℝ≥0∞ := fun j ↦ ⨆ u : OrthoFrame n j,
      coveringRadius (centeredSet (iteratedExposedSet K u.1)) (iteratedExposedSet A u.1)
    let C : ℕ → ℝ≥0∞ := fun j ↦ ⨆ u : OrthoFrame n j,
      convexificationIndex (iteratedExposedSet K u.1) (iteratedExposedSet A u.1)
    have hbase : C (n - 1) < ⊤ := by
      have hRn1 : R (n - 1) < ⊤ := hR_all (n - 1) (by omega) le_rfl
      have hle : C (n - 1) ≤ R (n - 1) := by
        refine iSup_le fun u ↦ ?_
        have hRu : coveringRadius (centeredSet (iteratedExposedSet K u.1))
            (iteratedExposedSet A u.1) ≤ R (n - 1) :=
          le_iSup (fun w : OrthoFrame n (n - 1) ↦
            coveringRadius (centeredSet (iteratedExposedSet K w.1))
              (iteratedExposedSet A w.1)) u
        set Hu : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ (Set.range u.1))ᗮ
        have hHu_fr : Module.finrank ℝ Hu = 1 := by
          rw [finrank_orthogonal_span_orthoFrame u]; omega
        exact (convexificationIndex_le_coveringRadius_one_dim hHu_fr
          (isCompact_iteratedExposedSet hK_comp hK_ne u.1)
          (iteratedExposedSet_nonempty hK_comp hK_ne u.1)
          (convex_iteratedExposedSet hK_comp hK_ne hK_conv u.1)
          (vectorSpan_iteratedExposedSet_le_orthogonal K u.1)
          (isCompact_iteratedExposedSet hA_comp hA_ne u.1)
          (iteratedExposedSet_nonempty hA_comp hA_ne u.1)
          (vectorSpan_iteratedExposedSet_le_orthogonal A u.1)
          (hRu.trans_lt hRn1)).trans hRu
      exact hle.trans_lt hRn1
    have hback : ∀ k : ℕ, k + 2 ≤ n → C (n - 1 - k) < ⊤ := by
      intro k
      induction k with
      | zero => intro _; simpa using hbase
      | succ m ih =>
          intro hm
          have h_ih : C (n - 1 - m) < ⊤ := ih (by omega)
          have hstep : n - 1 - (m + 1) + 1 = n - 1 - m := by omega
          have hC_succ : C (n - 1 - (m + 1) + 1) < ⊤ := by rwa [hstep]
          exact inductive_step_bound hK_comp hK_ne hK_conv hA_comp hA_ne
            (hR_all (n - 1 - (m + 1)) (by omega) (by omega)) hC_succ
    have hC1 : C 1 < ⊤ := by
      have h := hback (n - 2) (by omega)
      have heq : n - 1 - (n - 2) = 1 := by omega
      rwa [heq] at h
    have hΛ_le_C1 : faceConvexificationSup n K A ≤ C 1 := by
      rw [faceConvexificationSup_def]
      refine iSup_le fun v ↦ ?_
      let u1 : OrthoFrame n 1 :=
        ⟨fun _ ↦ v.1, fun _ ↦ v.2, fun i₁ i₂ hne ↦ absurd (Subsingleton.elim i₁ i₂) hne⟩
      have heq_idx : convexificationIndex (exposedSet K v.1) (exposedSet A v.1) =
          convexificationIndex (iteratedExposedSet K u1.1) (iteratedExposedSet A u1.1) := by
        rw [iteratedExposedSet_one, iteratedExposedSet_one]
      rw [heq_idx]
      exact le_iSup (fun w : OrthoFrame n 1 ↦
        convexificationIndex (iteratedExposedSet K w.1) (iteratedExposedSet A w.1)) u1
    exact (lemma_finite_convex_faces_condition hK_comp hK_conv hK_dim hA_comp hA_ne).1.mpr
      (hΛ_le_C1.trans_lt hC1)

end InductiveStepAndMain

end Papers.arxiv_2610_26744
