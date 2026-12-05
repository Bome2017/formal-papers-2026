module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Grid
public import Papers.arxiv_2606_25854.Defs
import Mathlib.Analysis.Convex.Combination

/-!
# Cumulative-Grid Vertex Embedding for $k$-Fold Edgewise Subdivision

Affine embedding `edgewiseVertexMap` of `CumulativeGridPoint d k`, its identification with all
$k$-fold barycenters (`range_edgewiseVertexMap`, `euclideanSteinerPoints_edgewise_eq_range_sdiff`),
injectivity for affinely independent vertices (`edgewiseVertexMap_injective`), and auxiliary
convex-hull / cumulative-weight lemmas for `arXiv:2606.25854v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.edgewiseVertexMap`,
  `Papers.arxiv_2606_25854.range_edgewiseVertexMap`,
  `Papers.arxiv_2606_25854.euclideanSteinerPoints_edgewise_eq_range_sdiff`,
  `Papers.arxiv_2606_25854.edgewiseVertexMap_injective`:
  affine embedding of the cumulative simplex grid $V_{d, k}$ into $E$, identification of its image
  with the $k$-fold barycenters of $v$, and injectivity when $v$ is affinely independent.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`, Section 2 and
  Appendix B.1): `edgewiseVertexMap`, `range_edgewiseVertexMap`,
  `euclideanSteinerPoints_edgewise_eq_range_sdiff`, `edgewiseVertexMap_injective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset

theorem card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m).card = m := by
  let emb : Fin m ↪ Fin n := ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦
    Fin.ext (by simpa using congrArg Fin.val h)⟩
  have heq : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m) = Finset.univ.map emb := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

theorem mem_convexHull_finset_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset E} {x : E} :
    x ∈ convexHull ℝ (s : Set E) ↔
      ∃ w : E → ℝ, (∀ y ∈ s, 0 ≤ w y) ∧ ∑ y ∈ s, w y = 1 ∧ ∑ y ∈ s, w y • y = x := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.coe_empty, convexHull_empty, Set.mem_empty_iff_false, Finset.sum_empty,
      zero_ne_one, false_and]
    exact ⟨False.elim, fun ⟨_, _, h⟩ ↦ h⟩
  · let S : Set E := {z | ∃ w : E → ℝ, (∀ y ∈ s, 0 ≤ w y) ∧ ∑ y ∈ s, w y = 1 ∧
      ∑ y ∈ s, w y • y = z}
    have hsub : (s : Set E) ⊆ S := fun y₀ hy₀ ↦ by
      refine ⟨fun y ↦ if y = y₀ then 1 else 0, fun y _ ↦ ?_, ?_, ?_⟩
      · dsimp only; split_ifs <;> norm_num
      · simpa [Finset.sum_ite_eq'] using hy₀
      · simp only [ite_smul, zero_smul]
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_coe.mp hy₀]
    have hconv : Convex ℝ S := by
      rintro z₁ ⟨w₁, h0₁, h1₁, rfl⟩ z₂ ⟨w₂, h0₂, h1₂, rfl⟩ a b ha hb hab
      refine ⟨fun y ↦ a * w₁ y + b * w₂ y,
        fun y hy ↦ add_nonneg (mul_nonneg ha (h0₁ y hy)) (mul_nonneg hb (h0₂ y hy)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1₁, h1₂, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    refine ⟨fun hx ↦ convexHull_min hsub hconv hx, ?_⟩
    rintro ⟨w, hw0, hw1, rfl⟩
    have hcm := Finset.centerMass_mem_convexHull s (w := w) (z := id) hw0 (by linarith)
      fun _ hy ↦ hy
    rwa [Finset.centerMass_eq_of_sum_1 s id hw1] at hcm

theorem mem_convexHull_range_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    {v : Fin (m + 1) → E} {y : E} :
    y ∈ convexHull ℝ (Set.range v) ↔
      ∃ lam : Fin (m + 1) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • v i = y := by
  let S : Set E :=
    {z | ∃ lam : Fin (m + 1) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • v i = z}
  have hsub : Set.range v ⊆ S := by
    rintro _ ⟨i₀, rfl⟩
    refine ⟨Pi.single i₀ 1, fun _ ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num,
      by simp, by simp [Pi.single_apply]⟩
  have hconv : Convex ℝ S := by
    rintro z₁ ⟨lam₁, h0₁, h1₁, rfl⟩ z₂ ⟨lam₂, h0₂, h1₂, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ a * lam₁ i + b * lam₂ i,
      fun i ↦ add_nonneg (mul_nonneg ha (h0₁ i)) (mul_nonneg hb (h0₂ i)), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1₁, h1₂, mul_one, hab]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  refine ⟨fun hy ↦ convexHull_min hsub hconv hy, ?_⟩
  rintro ⟨lam, h0, h1, rfl⟩
  have hcm := Finset.centerMass_mem_convexHull Finset.univ (w := lam) (z := v)
    (fun i _ ↦ h0 i) (by linarith) (fun i _ ↦ Set.mem_range_self i)
  rwa [Finset.centerMass_eq_of_sum_1 Finset.univ v h1] at hcm

theorem dist_comb_le_of_forall_dist_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    {w₁ : ι₁ → ℝ} {w₂ : ι₂ → ℝ} (hw₁0 : ∀ a ∈ s₁, 0 ≤ w₁ a) (hw₁1 : ∑ a ∈ s₁, w₁ a = 1)
    (hw₂0 : ∀ b ∈ s₂, 0 ≤ w₂ b) (hw₂1 : ∑ b ∈ s₂, w₂ b = 1)
    (f₁ : ι₁ → E) (f₂ : ι₂ → E) {D : ℝ}
    (hD : ∀ a ∈ s₁, ∀ b ∈ s₂, dist (f₁ a) (f₂ b) ≤ D) :
    dist (∑ a ∈ s₁, w₁ a • f₁ a) (∑ b ∈ s₂, w₂ b • f₂ b) ≤ D := by
  have hdiff : (∑ a ∈ s₁, w₁ a • f₁ a) - ∑ b ∈ s₂, w₂ b • f₂ b =
      ∑ a ∈ s₁, ∑ b ∈ s₂, (w₁ a * w₂ b) • (f₁ a - f₂ b) := by
    have hL : ∑ a ∈ s₁, w₁ a • f₁ a = ∑ a ∈ s₁, ∑ b ∈ s₂, (w₁ a * w₂ b) • f₁ a := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [mul_smul, ← Finset.smul_sum, ← Finset.sum_smul, hw₂1, one_smul]
    have hR : ∑ b ∈ s₂, w₂ b • f₂ b = ∑ a ∈ s₁, ∑ b ∈ s₂, (w₁ a * w₂ b) • f₂ b := by
      simp_rw [mul_smul, ← Finset.smul_sum]
      rw [← Finset.sum_smul, hw₁1, one_smul]
    rw [hL, hR, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_sub_distrib]; simp_rw [smul_sub]
  rw [dist_eq_norm, hdiff]
  calc
    ‖∑ a ∈ s₁, ∑ b ∈ s₂, (w₁ a * w₂ b) • (f₁ a - f₂ b)‖
      ≤ ∑ a ∈ s₁, ∑ b ∈ s₂, ‖(w₁ a * w₂ b) • (f₁ a - f₂ b)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ a ∈ s₁, ∑ b ∈ s₂, (w₁ a * w₂ b) * D := by
        refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ ?_
        have hnn := mul_nonneg (hw₁0 a ha) (hw₂0 b hb)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hD a ha b hb) hnn
    _ = D := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hw₂1, mul_one, hw₁1, one_mul]

private theorem sum_kuhnBarycentricWeight_lt {d k : ℕ} (z : Fin d → ℤ) (m : Fin (d + 2)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) < (m : ℕ)),
      kuhnBarycentricWeight d k z i = kuhnExtendedCoord d k z m := by
  induction m using Fin.induction with
  | zero =>
    have hempty : (Finset.univ.filter fun i : Fin (d + 1) ↦ (i : ℕ) < ((0 : Fin (d + 2)) : ℕ)) =
        ∅ := by ext i; simp
    rw [hempty, Finset.sum_empty]
    simp
  | succ i₀ ih =>
    have hset : (Finset.univ.filter fun i : Fin (d + 1) ↦ (i : ℕ) < (i₀.succ : ℕ)) =
        insert i₀ (Finset.univ.filter fun i : Fin (d + 1) ↦ (i : ℕ) < (i₀ : ℕ)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
        Fin.ext_iff]; omega
    have hnot : i₀ ∉ Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) < (i₀ : ℕ)) := by simp
    rw [hset, Finset.sum_insert hnot]
    simp only [Fin.val_castSucc] at ih
    rw [ih, kuhnBarycentricWeight_def]; ring

theorem z_apply_eq_mul_sum_kuhnToSimplex {d k : ℕ} (hk : 1 ≤ k)
    (z : CumulativeGridPoint d k) (r : Fin d) :
    (z.1 r : ℝ) = (k : ℝ) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) ≤ (r : ℕ)), kuhnToSimplex z i := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := sum_kuhnBarycentricWeight_lt (k := k) z.1 r.castSucc.succ
  rw [kuhnExtendedCoord_succ_castSucc] at h1
  have hset : (Finset.univ.filter fun i : Fin (d + 1) ↦ (i : ℕ) ≤ (r : ℕ)) =
      Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) < (r.castSucc.succ : ℕ)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
      Fin.val_castSucc]; omega
  rw [hset]
  simp only [kuhnToSimplex_apply, div_eq_mul_inv, ← Finset.sum_mul]
  have hcast : (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) < (r.castSucc.succ : ℕ)),
      (kuhnBarycentricWeight d k z.1 i : ℝ)) = (z.1 r : ℝ) := by exact_mod_cast h1
  rw [hcast]; field_simp

/-! ### Section 1: Canonical $k$-Fold Edgewise Subdivision Carrier -/

/-- Affine vertex embedding $V_{d, k} \to E$ mapping a cumulative grid point $z \in V_{d, k}$ to
$\sum_{i=0}^d \iota_{d, k}(z)_i\, v_i$. -/
noncomputable def edgewiseVertexMap {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (k : ℕ) (v : Fin (d + 1) → E) (z : CumulativeGridPoint d k) : E :=
  ∑ i : Fin (d + 1), kuhnToSimplex z i • v i

theorem edgewiseVertexMap_def {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (k : ℕ) (v : Fin (d + 1) → E) :
    edgewiseVertexMap k v = fun z ↦ ∑ i : Fin (d + 1), kuhnToSimplex z i • v i := by
  rfl

@[simp]
theorem edgewiseVertexMap_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (k : ℕ) (v : Fin (d + 1) → E) (z : CumulativeGridPoint d k) :
    edgewiseVertexMap k v z = ∑ i : Fin (d + 1), kuhnToSimplex z i • v i := by
  rfl

/-- Cumulative grid point in $V_{d, k}$ associated to a $k$-tuple of vertex indices
$u : \mathrm{Fin}(k) \to \mathrm{Fin}(d + 1)$, counting entries $\le r$ for each $r < d$. -/
def gridPointOfTuple {d k : ℕ} (u : Fin k → Fin (d + 1)) : CumulativeGridPoint d k :=
  ⟨fun r ↦ ((Finset.univ.filter fun ℓ : Fin k ↦ (u ℓ : ℕ) ≤ (r : ℕ)).card : ℤ),
   ⟨fun r₁ r₂ hr ↦ by
      have hcard : (Finset.univ.filter fun ℓ : Fin k ↦ (u ℓ : ℕ) ≤ (r₁ : ℕ)).card ≤
          (Finset.univ.filter fun ℓ : Fin k ↦ (u ℓ : ℕ) ≤ (r₂ : ℕ)).card :=
        Finset.card_le_card fun ℓ hℓ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
          have hr' : (r₁ : ℕ) ≤ (r₂ : ℕ) := hr
          omega
      exact Int.ofNat_le.mpr hcard,
    fun r ↦ ⟨Nat.cast_nonneg _, by
      have hle : (Finset.univ.filter fun ℓ : Fin k ↦ (u ℓ : ℕ) ≤ (r : ℕ)).card ≤ k :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      exact Int.ofNat_le.mpr hle⟩⟩⟩

theorem gridPointOfTuple_apply {d k : ℕ} (u : Fin k → Fin (d + 1)) (r : Fin d) :
    (gridPointOfTuple u).1 r =
      ((Finset.univ.filter fun ℓ : Fin k ↦ (u ℓ : ℕ) ≤ (r : ℕ)).card : ℤ) := by
  rfl

theorem edgewiseVertexMap_gridPointOfTuple {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d k : ℕ} (hk : 1 ≤ k) (v : Fin (d + 1) → E) (u : Fin k → Fin (d + 1)) :
    edgewiseVertexMap k v (gridPointOfTuple u) = (k : ℝ)⁻¹ • ∑ ℓ : Fin k, v (u ℓ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hext : ∀ p : Fin (d + 2), kuhnExtendedCoord d k (gridPointOfTuple u).1 p =
      ((Finset.univ.filter fun ℓ : Fin k ↦ (u ℓ : ℕ) < (p : ℕ)).card : ℤ) := by
    intro p
    cases p using Fin.cases with
    | zero => simp
    | succ p' =>
      cases p' using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, kuhnExtendedCoord_last]
        have hall : (Finset.univ.filter fun ℓ : Fin k ↦ (u ℓ : ℕ) < (Fin.last (d + 1) : ℕ)) =
            Finset.univ := by
          ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.val_last]
          exact (u ℓ).isLt
        rw [hall, Finset.card_univ, Fintype.card_fin]
      | cast r =>
        rw [kuhnExtendedCoord_succ_castSucc]; dsimp only [gridPointOfTuple]
        congr 2
  have hw : ∀ i : Fin (d + 1), kuhnBarycentricWeight d k (gridPointOfTuple u).1 i =
      ((Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card : ℤ) := by
    intro i
    rw [kuhnBarycentricWeight_def, hext i.succ, hext i.castSucc]
    let A := Finset.univ.filter fun ℓ : Fin k ↦ (u ℓ : ℕ) < (i.castSucc : ℕ)
    let B := Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun ℓ _ hlt heq ↦ by
      rw [heq] at hlt; simp at hlt
    have hunion : (Finset.univ.filter fun ℓ : Fin k ↦ (u ℓ : ℕ) < (i.succ : ℕ)) = A ∪ B := by
      ext ℓ
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]; push_cast; ring
  rw [edgewiseVertexMap_apply]
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := u) (fun _ _ ↦ Finset.mem_univ _) (fun ℓ ↦ v (u ℓ))).symm
  rw [hfib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin k ↦ u ℓ = i), v (u ℓ) =
      ((Finset.univ.filter fun ℓ : Fin k ↦ u ℓ = i).card : ℝ) • v i := by
    trans ∑ _ℓ ∈ Finset.univ.filter (fun ℓ : Fin k ↦ u ℓ = i), v i
    · exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [(Finset.mem_filter.mp hℓ).2]
    · rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hconst, smul_smul, kuhnToSimplex_apply, hw i]
  congr 1; push_cast; field_simp

/-- For $k \ge 1$, the image of `edgewiseVertexMap k v` equals the set of all $k$-fold barycenters
$\{\frac{1}{k}\sum_{\ell=1}^k v_{u_\ell}\}$ (with repetitions allowed). -/
theorem range_edgewiseVertexMap {E : Type*} [AddCommGroup E] [Module ℝ E] {d k : ℕ}
    (hk : 1 ≤ k) (v : Fin (d + 1) → E) :
    Set.range (edgewiseVertexMap k v) =
      {x : E | ∃ u : Fin k → Fin (d + 1), x = (k : ℝ)⁻¹ • ∑ ℓ : Fin k, v (u ℓ)} := by
  ext x; constructor
  · rintro ⟨z, rfl⟩
    have hmono := isCumulativeGridPoint_iff_monotone_kuhnExtendedCoord.mp z.2
    let S : Fin k → Finset (Fin (d + 2)) :=
      fun ℓ ↦ Finset.univ.filter fun p ↦ kuhnExtendedCoord d k z.1 p ≤ (ℓ : ℤ)
    have hS_ne : ∀ ℓ : Fin k, (S ℓ).Nonempty := fun ℓ ↦
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩⟩
    have hmax_lt : ∀ ℓ : Fin k, ((S ℓ).max' (hS_ne ℓ) : ℕ) < d + 1 := fun ℓ ↦ by
      have hle := (Finset.mem_filter.mp (Finset.max'_mem (S ℓ) (hS_ne ℓ))).2
      have hne : (S ℓ).max' (hS_ne ℓ) ≠ Fin.last (d + 1) := fun heq ↦ by
        rw [heq, kuhnExtendedCoord_last] at hle; have := ℓ.isLt; omega
      have := ((S ℓ).max' (hS_ne ℓ)).isLt; have := Fin.val_ne_of_ne hne
      simp only [Fin.val_last] at this; omega
    let u : Fin k → Fin (d + 1) := fun ℓ ↦ ⟨((S ℓ).max' (hS_ne ℓ) : ℕ), hmax_lt ℓ⟩
    have hu_bounds : ∀ ℓ : Fin k,
        kuhnExtendedCoord d k z.1 (u ℓ).castSucc ≤ (ℓ : ℤ) ∧
          (ℓ : ℤ) < kuhnExtendedCoord d k z.1 (u ℓ).succ := fun ℓ ↦ by
      have hp_eq : (S ℓ).max' (hS_ne ℓ) = (u ℓ).castSucc := by ext; rfl
      have hmem := (Finset.mem_filter.mp (Finset.max'_mem (S ℓ) (hS_ne ℓ))).2
      rw [hp_eq] at hmem
      refine ⟨hmem, ?_⟩
      by_contra! hle_succ
      have hle_max := Finset.le_max' (S ℓ) (u ℓ).succ
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_succ⟩)
      rw [hp_eq, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hle_max; omega
    have hz_eq : gridPointOfTuple u = z := by
      ext r; dsimp only [gridPointOfTuple]
      have hset : (Finset.univ.filter fun ℓ : Fin k ↦ (u ℓ : ℕ) ≤ (r : ℕ)) =
          Finset.univ.filter (fun ℓ : Fin k ↦ (ℓ : ℤ) < z.1 r) := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
        · have hm := hmono (Fin.succ_le_succ_iff.mpr (Fin.le_def.mpr hle) :
            (u ℓ).succ ≤ r.castSucc.succ)
          rw [kuhnExtendedCoord_succ_castSucc] at hm
          linarith [(hu_bounds ℓ).2]
        · by_contra! hgt
          have hstep : r.castSucc.succ ≤ (u ℓ).castSucc := Fin.le_def.mpr (by
            simp only [Fin.val_succ, Fin.val_castSucc]; omega)
          have hm := hmono hstep
          rw [kuhnExtendedCoord_succ_castSucc] at hm
          linarith [(hu_bounds ℓ).1]
      rw [hset]
      have hzr0 := (z.2.2 r).1; have hzrk := (z.2.2 r).2
      let m : ℕ := (z.1 r).toNat
      have hm_cast : (m : ℤ) = z.1 r := Int.toNat_of_nonneg hzr0
      have hfilt : (Finset.univ.filter fun ℓ : Fin k ↦ (ℓ : ℤ) < z.1 r) =
          Finset.univ.filter (fun ℓ : Fin k ↦ (ℓ : ℕ) < m) := by
        ext ℓ; simp [← hm_cast]
      rw [hfilt, card_filter_val_lt (by omega), hm_cast]
    exact ⟨u, by rw [← hz_eq, edgewiseVertexMap_gridPointOfTuple hk v u]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨gridPointOfTuple u, edgewiseVertexMap_gridPointOfTuple hk v u⟩

/-- Bridge identifying `euclideanSteinerPoints (.edgewise k) v` with the non-corner image of
`edgewiseVertexMap k v` for $k \ge 1$. -/
theorem euclideanSteinerPoints_edgewise_eq_range_sdiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {d k : ℕ} (hk : 1 ≤ k) (v : Fin (d + 1) → E) :
    euclideanSteinerPoints (.edgewise k) v = Set.range (edgewiseVertexMap k v) \ Set.range v := by
  rw [euclideanSteinerPoints_edgewise, range_edgewiseVertexMap hk]

/-- When $v$ is affinely independent over $\mathbb{R}$ and $k \ge 1$, `edgewiseVertexMap k v` is
injective on `CumulativeGridPoint d k`. -/
theorem edgewiseVertexMap_injective {E : Type*} [AddCommGroup E] [Module ℝ E] {d k : ℕ}
    (hk : 1 ≤ k) {v : Fin (d + 1) → E} (hv : AffineIndependent ℝ v) :
    Function.Injective (edgewiseVertexMap k v) := by
  intro z₁ z₂ heq
  have hc0 : ∑ i : Fin (d + 1), (kuhnToSimplex z₁ i - kuhnToSimplex z₂ i) = 0 := by
    rw [Finset.sum_sub_distrib, sum_kuhnToSimplex hk z₁, sum_kuhnToSimplex hk z₂, sub_self]
  have hcomb : ∑ i : Fin (d + 1), (kuhnToSimplex z₁ i - kuhnToSimplex z₂ i) • v i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← edgewiseVertexMap_apply, heq, sub_self]
  have hw_eq : ∀ i, kuhnToSimplex z₁ i = kuhnToSimplex z₂ i := fun i ↦
    sub_eq_zero.mp (affineIndependent_iff.mp hv Finset.univ _ hc0 hcomb i (Finset.mem_univ i))
  ext r
  have hzr : (z₁.1 r : ℝ) = (z₂.1 r : ℝ) := by
    rw [z_apply_eq_mul_sum_kuhnToSimplex hk z₁ r, z_apply_eq_mul_sum_kuhnToSimplex hk z₂ r]
    simp_rw [hw_eq]
  exact_mod_cast hzr


end Papers.arxiv_2606_25854
