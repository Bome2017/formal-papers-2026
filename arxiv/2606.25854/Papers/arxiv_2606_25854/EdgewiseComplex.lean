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

public import PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Pseudomanifold
public import Papers.arxiv_2606_25854.EdgewiseMap
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Geometric Simplicial Complex for $k$-Fold Edgewise Subdivision

Embedded geometric `Geometry.SimplicialComplex ℝ E` of the $k$-fold Coxeter–Freudenthal–Kuhn
(edgewise) subdivision $\mathrm{sub}_k(\sigma)$, identification of its geometric realization with
$\mathrm{conv}(\mathrm{range}\,v)$, and its maximal simplex diameter for `arXiv:2606.25854v1`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.edgewiseSubdivisionComplex`,
  `Papers.arxiv_2606_25854.edgewiseSubdivisionComplex_faces`,
  `Papers.arxiv_2606_25854.space_edgewiseSubdivisionComplex`,
  `Papers.arxiv_2606_25854.edgewiseSubdivisionMaxDiam`,
  `Papers.arxiv_2606_25854.edgewiseSubdivisionMaxDiam_eq_sSup_faces`,
  `Papers.arxiv_2606_25854.edgewiseSubdivisionMaxDiam_eq_sSup_convexHull`:
  embedded geometric `Geometry.SimplicialComplex ℝ E` triangulating
  $\mathrm{conv}(\mathrm{range}\,v)$ and its maximal simplex diameter
  $\mathrm{max\,diam}(\mathrm{sub}_k(\sigma))$.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`, Section 2 and
  Appendix B.1): `edgewiseSubdivisionComplex`, `space_edgewiseSubdivisionComplex`,
  `edgewiseSubdivisionMaxDiam`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset

/-! ### Private Kuhn Simplex Intersection and Affine Independence Infrastructure -/

private theorem cumul_sum_eq_of_edgewise_comb_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d k : ℕ} (hk : 1 ≤ k) {v : Fin (d + 1) → E} (hv : AffineIndependent ℝ v)
    {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (g₁ : ι₁ → CumulativeGridPoint d k) (g₂ : ι₂ → CumulativeGridPoint d k)
    (α₁ : ι₁ → ℝ) (α₂ : ι₂ → ℝ)
    (hsum : ∑ a ∈ s₁, α₁ a = ∑ b ∈ s₂, α₂ b)
    (hcomb : ∑ a ∈ s₁, α₁ a • edgewiseVertexMap k v (g₁ a) =
      ∑ b ∈ s₂, α₂ b • edgewiseVertexMap k v (g₂ b)) (r : Fin d) :
    ∑ a ∈ s₁, α₁ a * ((g₁ a).1 r : ℝ) = ∑ b ∈ s₂, α₂ b * ((g₂ b).1 r : ℝ) := by
  let c : Fin (d + 1) → ℝ := fun i ↦
    (∑ a ∈ s₁, α₁ a * kuhnToSimplex (g₁ a) i) - ∑ b ∈ s₂, α₂ b * kuhnToSimplex (g₂ b) i
  have hc0 : ∑ i : Fin (d + 1), c i = 0 := by
    dsimp only [c]
    rw [Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ),
      Finset.sum_comm (s := Finset.univ)]
    simp_rw [← Finset.mul_sum, sum_kuhnToSimplex hk, mul_one]; linarith
  have hc_vec : ∑ i : Fin (d + 1), c i • v i = 0 := by
    have hL : ∑ i : Fin (d + 1), (∑ a ∈ s₁, α₁ a * kuhnToSimplex (g₁ a) i) • v i =
        ∑ a ∈ s₁, α₁ a • edgewiseVertexMap k v (g₁ a) := by
      simp_rw [Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.smul_sum, edgewiseVertexMap_apply]
    have hR : ∑ i : Fin (d + 1), (∑ b ∈ s₂, α₂ b * kuhnToSimplex (g₂ b) i) • v i =
        ∑ b ∈ s₂, α₂ b • edgewiseVertexMap k v (g₂ b) := by
      simp_rw [Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.smul_sum, edgewiseVertexMap_apply]
    dsimp only [c]; simp_rw [sub_smul, Finset.sum_sub_distrib, hL, hR, hcomb, sub_self]
  have hci : ∀ i : Fin (d + 1),
      ∑ a ∈ s₁, α₁ a * kuhnToSimplex (g₁ a) i = ∑ b ∈ s₂, α₂ b * kuhnToSimplex (g₂ b) i :=
    fun i ↦ sub_eq_zero.mp (affineIndependent_iff.mp hv Finset.univ c hc0 hc_vec i
      (Finset.mem_univ i))
  simp_rw [z_apply_eq_mul_sum_kuhnToSimplex hk, ← mul_assoc, mul_comm _ (k : ℝ), mul_assoc,
    ← Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := s₂)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp_rw [← Finset.mul_sum]; rw [hci i]

private def kuhnTailSum {d : ℕ} (α : Fin (d + 1) → ℝ) (p : Fin (d + 2)) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) ↦ (p : ℕ) ≤ (m : ℕ)), α m

private theorem kuhnTailSum_zero {d : ℕ} (α : Fin (d + 1) → ℝ) :
    kuhnTailSum α 0 = ∑ m : Fin (d + 1), α m := by simp [kuhnTailSum]

private theorem kuhnTailSum_last {d : ℕ} (α : Fin (d + 1) → ℝ) :
    kuhnTailSum α (Fin.last (d + 1)) = 0 := by
  have hempty : (Finset.univ.filter fun m : Fin (d + 1) ↦ (Fin.last (d + 1) : ℕ) ≤ (m : ℕ)) =
      ∅ := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last,
      Finset.notMem_empty, iff_false, not_le]; exact m.isLt
  rw [kuhnTailSum, hempty, Finset.sum_empty]

private theorem kuhnTailSum_castSucc_sub_succ {d : ℕ} (α : Fin (d + 1) → ℝ) (m : Fin (d + 1)) :
    kuhnTailSum α m.castSucc - kuhnTailSum α m.succ = α m := by
  have hset : (Finset.univ.filter fun n : Fin (d + 1) ↦ (m.castSucc : ℕ) ≤ (n : ℕ)) =
      insert m (Finset.univ.filter fun n : Fin (d + 1) ↦ (m.succ : ℕ) ≤ (n : ℕ)) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
  have hnot : m ∉ Finset.univ.filter (fun n : Fin (d + 1) ↦ (m.succ : ℕ) ≤ (n : ℕ)) := by simp
  dsimp only [kuhnTailSum]; rw [hset, Finset.sum_insert hnot]; ring

private theorem antitone_kuhnTailSum {d : ℕ} {α : Fin (d + 1) → ℝ} (hα0 : ∀ m, 0 ≤ α m) :
    Antitone (kuhnTailSum α) := fun _ _ hp ↦
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ m,
      le_trans (Fin.le_def.mp hp) (Finset.mem_filter.mp hm).2⟩)
    fun m _ _ ↦ hα0 m

private theorem sum_mul_kuhnVertex_eq {d : ℕ} (b : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (α : Fin (d + 1) → ℝ) (r : Fin d) :
    ∑ m : Fin (d + 1), α m * (kuhnVertex b π m r : ℝ) =
      (b r : ℝ) * (∑ m, α m) + kuhnTailSum α (π.symm r).castSucc.succ := by
  simp only [kuhnVertex_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    mul_comm (b r : ℝ)]
  congr 1; dsimp only [kuhnTailSum]
  have h1 : ∀ m : Fin (d + 1),
      α m * ((if (π.symm r : ℕ) < (m : ℕ) then (1 : ℤ) else 0 : ℤ) : ℝ) =
        if (π.symm r : ℕ) < (m : ℕ) then α m else 0 := fun m ↦ by split_ifs <;> simp
  simp_rw [h1, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
    Fin.val_castSucc]; omega

private theorem affineIndependent_edgewise_gridKuhnVertex {E : Type*} [AddCommGroup E]
    [Module ℝ E] {d k : ℕ} (hk : 1 ≤ k) {v : Fin (d + 1) → E} (hv : AffineIndependent ℝ v)
    {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)} (h : IsGridKuhnSimplex d k b π) :
    AffineIndependent ℝ (fun m : Fin (d + 1) ↦ edgewiseVertexMap k v (gridKuhnVertex h m)) := by
  rw [affineIndependent_iff]
  intro s c hc0 hcomb m hm
  let c' : Fin (d + 1) → ℝ := fun n ↦ if n ∈ s then c n else 0
  have hc'0 : ∑ n : Fin (d + 1), c' n = 0 := by
    simpa [c', ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using hc0
  have hc'_comb : ∑ n : Fin (d + 1), c' n • edgewiseVertexMap k v (gridKuhnVertex h n) = 0 := by
    simpa [c', ite_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter] using hcomb
  have hcumul : ∀ r : Fin d, ∑ n : Fin (d + 1), c' n * (kuhnVertex b π n r : ℝ) = 0 := fun r ↦ by
    have h0 := cumul_sum_eq_of_edgewise_comb_eq hk hv Finset.univ (∅ : Finset (Fin (d + 1)))
      (gridKuhnVertex h) (gridKuhnVertex h) c' 0
      (by simpa using hc'0) (by simpa using hc'_comb) r
    simpa using h0
  have htail : ∀ p : Fin (d + 2), kuhnTailSum c' p = 0 := by
    intro p
    cases p using Fin.cases with
    | zero => rw [kuhnTailSum_zero, hc'0]
    | succ p' =>
      cases p' using Fin.lastCases with
      | last => rw [Fin.succ_last, kuhnTailSum_last]
      | cast j =>
        have hr := hcumul (π j)
        rwa [sum_mul_kuhnVertex_eq, hc'0, mul_zero, zero_add, π.symm_apply_apply] at hr
  have hcm : c' m = 0 := by rw [← kuhnTailSum_castSucc_sub_succ c' m, htail, htail, sub_zero]
  simpa [c', hm] using hcm

private theorem exists_threshold_avoiding {d : ℕ} {a c : ℝ} (hac : a < c)
    (f : Fin (d + 2) → ℝ) :
    ∃ t : ℝ, a < t ∧ t < c ∧ ∀ p : Fin (d + 2), t ≠ f p := by
  classical
  let B : Finset ℝ := (Finset.univ.image f).filter fun y ↦ a < y ∧ y < c
  by_cases hB : B.Nonempty
  · let m := B.min' hB
    have hm : a < m ∧ m < c := (Finset.mem_filter.mp (Finset.min'_mem B hB)).2
    refine ⟨(a + m) / 2, by linarith, by linarith, fun p hp ↦ ?_⟩
    have hmem : (a + m) / 2 ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp.symm⟩, by linarith, by linarith⟩
    linarith [Finset.min'_le B _ hmem]
  · refine ⟨(a + c) / 2, by linarith, by linarith, fun p hp ↦ hB ⟨(a + c) / 2, ?_⟩⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp.symm⟩, by linarith, by linarith⟩

private theorem kuhnVertex_interval_of_threshold {d : ℕ} (b : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    {α : Fin (d + 1) → ℝ} (hα0 : ∀ m, 0 ≤ α m) (hα1 : ∑ m, α m = 1)
    {m : Fin (d + 1)} {t : ℝ}
    (ht_lo : kuhnTailSum α m.succ < t) (ht_hi : t < kuhnTailSum α m.castSucc) (r : Fin d) :
    (kuhnVertex b π m r : ℝ) - 1 < (∑ n, α n * (kuhnVertex b π n r : ℝ)) - t ∧
      (∑ n, α n * (kuhnVertex b π n r : ℝ)) - t < (kuhnVertex b π m r : ℝ) := by
  have hanti := antitone_kuhnTailSum hα0
  have ht0 : 0 < t := lt_of_le_of_lt (by rw [← kuhnTailSum_last α]; exact hanti (Fin.le_last _))
    ht_lo
  have ht1 : t < 1 := lt_of_lt_of_le ht_hi
    (calc kuhnTailSum α m.castSucc ≤ kuhnTailSum α 0 := hanti (Fin.zero_le _)
      _ = 1 := by rw [kuhnTailSum_zero, hα1])
  rw [sum_mul_kuhnVertex_eq, hα1, mul_one, kuhnVertex_apply]
  by_cases hlt : (π.symm r : ℕ) < (m : ℕ)
  · have hle_idx : (π.symm r).castSucc.succ ≤ m.castSucc :=
      Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
    have hS_gt : t < kuhnTailSum α (π.symm r).castSucc.succ := lt_of_lt_of_le ht_hi (hanti hle_idx)
    have hS_le1 : kuhnTailSum α (π.symm r).castSucc.succ ≤ 1 := by
      calc
        kuhnTailSum α (π.symm r).castSucc.succ ≤ kuhnTailSum α 0 := hanti (Fin.zero_le _)
        _ = 1 := by rw [kuhnTailSum_zero, hα1]
    simp only [hlt, ↓reduceIte, Int.cast_add, Int.cast_one]
    exact ⟨by linarith, by linarith⟩
  · have hle_idx : m.succ ≤ (π.symm r).castSucc.succ :=
      Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
    have hS_lt : kuhnTailSum α (π.symm r).castSucc.succ < t := lt_of_le_of_lt (hanti hle_idx) ht_lo
    have hS_nn : 0 ≤ kuhnTailSum α (π.symm r).castSucc.succ := by
      rw [← kuhnTailSum_last α]; exact hanti (Fin.le_last _)
    simp only [hlt, ↓reduceIte, add_zero]
    exact ⟨by linarith, by linarith⟩

private theorem lift_face_weights {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {d k : ℕ} (hk : 1 ≤ k) {v : Fin (d + 1) → E} (hv : AffineIndependent ℝ v)
    {τ : Finset (CumulativeGridPoint d k)} {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)}
    (h : IsGridKuhnSimplex d k b π) (hsub : τ ⊆ gridKuhnSimplexFinset h)
    {w : E → ℝ} {x : E}
    (hw0 : ∀ y ∈ τ.image (edgewiseVertexMap k v), 0 ≤ w y)
    (hw1 : ∑ y ∈ τ.image (edgewiseVertexMap k v), w y = 1)
    (hwx : ∑ y ∈ τ.image (edgewiseVertexMap k v), w y • y = x) :
    let α : Fin (d + 1) → ℝ := fun m ↦
      if gridKuhnVertex h m ∈ τ then w (edgewiseVertexMap k v (gridKuhnVertex h m)) else 0
    τ.image (edgewiseVertexMap k v) =
      (Finset.univ.filter fun m : Fin (d + 1) ↦ gridKuhnVertex h m ∈ τ).image
        (fun m ↦ edgewiseVertexMap k v (gridKuhnVertex h m)) ∧
    (∀ m, 0 ≤ α m) ∧ ∑ m, α m = 1 ∧
      ∑ m, α m • edgewiseVertexMap k v (gridKuhnVertex h m) = x := by
  let f := edgewiseVertexMap k v
  have hinj := edgewiseVertexMap_injective hk hv
  have hmap : τ.image f =
      (Finset.univ.filter fun m : Fin (d + 1) ↦ gridKuhnVertex h m ∈ τ).image
        (fun m ↦ f (gridKuhnVertex h m)) := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨z, hz, hy⟩ ↦ ?_, fun ⟨m, hm, hy⟩ ↦ ⟨gridKuhnVertex h m, hm, hy⟩⟩
    obtain ⟨m, rfl⟩ := mem_gridKuhnSimplexFinset_iff.mp (hsub hz)
    exact ⟨m, hz, hy⟩
  refine ⟨hmap, fun m ↦ ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with hm
    · exact hw0 _ (Finset.mem_image_of_mem f hm)
    · exact le_rfl
  · rw [← hw1, hmap, Finset.sum_image (fun a _ c _ hac ↦ gridKuhnVertex_injective h (hinj hac))]
    simp [← Finset.sum_filter]
  · rw [← hwx, hmap, Finset.sum_image (fun a _ c _ hac ↦ gridKuhnVertex_injective h (hinj hac))]
    simp [ite_smul, ← Finset.sum_filter]

/-! ### Section 1 (cont.): Embedded Geometric Simplicial Complex and Maximal Diameter -/

/-- Embedded geometric `Geometry.SimplicialComplex ℝ E` of the $k$-fold edgewise subdivision
$\mathrm{sub}_k(\sigma)$ for $k \ge 1$ and an affinely independent $(d + 1)$-tuple $v$ in $E$. -/
noncomputable def edgewiseSubdivisionComplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {d k : ℕ} (hk : 1 ≤ k) {v : Fin (d + 1) → E} (hv : AffineIndependent ℝ v) :
    Geometry.SimplicialComplex ℝ E where
  faces := (fun τ : Finset (CumulativeGridPoint d k) ↦ τ.image (edgewiseVertexMap k v)) ''
    (PreAbstractSimplicialComplex.kuhnComplex d k).faces
  isRelLowerSet_faces := by
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ_ne := ((PreAbstractSimplicialComplex.kuhnComplex d k).isRelLowerSet_faces hτ).1
    refine ⟨hτ_ne.image _, fun ω hω_sub hω_ne ↦ ?_⟩
    let τ' := τ.filter fun z ↦ edgewiseVertexMap k v z ∈ ω
    have himg : τ'.image (edgewiseVertexMap k v) = ω := by
      ext y; simp only [τ', Finset.mem_image, Finset.mem_filter]
      refine ⟨by rintro ⟨z, ⟨_, hy⟩, rfl⟩; exact hy, fun hy ↦ ?_⟩
      obtain ⟨z, hzτ, rfl⟩ := Finset.mem_image.mp (hω_sub hy)
      exact ⟨z, ⟨hzτ, hy⟩, rfl⟩
    have hτ'_ne : τ'.Nonempty := by
      obtain ⟨y, hy⟩ := hω_ne; rw [← himg] at hy
      obtain ⟨z, hz, _⟩ := Finset.mem_image.mp hy; exact ⟨z, hz⟩
    exact ⟨τ', ((PreAbstractSimplicialComplex.kuhnComplex d k).isRelLowerSet_faces hτ).2
      (Finset.filter_subset _ τ) hτ'_ne, himg⟩
  indep := by
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨_, b, π, hgrid, hsub⟩ := PreAbstractSimplicialComplex.mem_kuhnComplex_iff.mp hτ
    have hfull := affineIndependent_edgewise_gridKuhnVertex hk hv hgrid
    let f := edgewiseVertexMap k v
    have hsub_range : ((τ.image f : Finset E) : Set E) ⊆
        Set.range (fun m : Fin (d + 1) ↦ f (gridKuhnVertex hgrid m)) := by
      rintro y hy
      obtain ⟨z, hzτ, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨m, rfl⟩ := mem_gridKuhnSimplexFinset_iff.mp (hsub hzτ)
      exact ⟨m, rfl⟩
    choose idx hidx using fun x : (τ.image f : Finset E) ↦ hsub_range x.2
    have hidx_inj : Function.Injective idx := fun x₁ x₂ heq ↦ Subtype.ext (by
      have h1 := hidx x₁; have h2 := hidx x₂; rw [heq] at h1; exact h1.symm.trans h2)
    convert hfull.comp_embedding ⟨idx, hidx_inj⟩ using 1
    ext x; exact congrArg Subtype.val (rfl : x = x) |> fun _ ↦ (hidx x).symm
  inter_subset_convexHull := by
    rintro _ _ ⟨τ₁, hτ₁, rfl⟩ ⟨τ₂, hτ₂, rfl⟩ x ⟨hx₁, hx₂⟩
    let f := edgewiseVertexMap k v
    obtain ⟨_, b₁, π₁, h₁, hsub₁⟩ := PreAbstractSimplicialComplex.mem_kuhnComplex_iff.mp hτ₁
    obtain ⟨_, b₂, π₂, h₂, hsub₂⟩ := PreAbstractSimplicialComplex.mem_kuhnComplex_iff.mp hτ₂
    obtain ⟨w₁, hw₁0, hw₁1, hw₁x⟩ := mem_convexHull_finset_iff.mp hx₁
    obtain ⟨w₂, hw₂0, hw₂1, hw₂x⟩ := mem_convexHull_finset_iff.mp hx₂
    obtain ⟨hmap₁, hα₁0, hα₁1, hα₁x⟩ := lift_face_weights hk hv h₁ hsub₁ hw₁0 hw₁1 hw₁x
    obtain ⟨_, hα₂0, hα₂1, hα₂x⟩ := lift_face_weights hk hv h₂ hsub₂ hw₂0 hw₂1 hw₂x
    let α₁ : Fin (d + 1) → ℝ := fun m ↦
      if gridKuhnVertex h₁ m ∈ τ₁ then w₁ (f (gridKuhnVertex h₁ m)) else 0
    let α₂ : Fin (d + 1) → ℝ := fun n ↦
      if gridKuhnVertex h₂ n ∈ τ₂ then w₂ (f (gridKuhnVertex h₂ n)) else 0
    have hcumul : ∀ r : Fin d, ∑ m, α₁ m * (kuhnVertex b₁ π₁ m r : ℝ) =
        ∑ n, α₂ n * (kuhnVertex b₂ π₂ n r : ℝ) := fun r ↦
      cumul_sum_eq_of_edgewise_comb_eq hk hv Finset.univ Finset.univ
        (gridKuhnVertex h₁) (gridKuhnVertex h₂) α₁ α₂ (hα₁1.trans hα₂1.symm)
        (hα₁x.trans hα₂x.symm) r
    have hactive_mem : ∀ y ∈ τ₁.image f, 0 < w₁ y → y ∈ τ₂.image f := by
      intro y hy₁ hpos
      rw [hmap₁] at hy₁
      obtain ⟨m, hm_filt, rfl⟩ := Finset.mem_image.mp hy₁
      have hm_τ₁ : gridKuhnVertex h₁ m ∈ τ₁ := (Finset.mem_filter.mp hm_filt).2
      have hα₁_pos : 0 < α₁ m := by
        dsimp only [α₁, f]
        rw [ite_eq_left hm_τ₁]
        exact hpos
      have hlt_S : kuhnTailSum α₁ m.succ < kuhnTailSum α₁ m.castSucc := by
        linarith [kuhnTailSum_castSucc_sub_succ α₁ m]
      obtain ⟨t, ht_lo, ht_hi, ht_avoid⟩ := exists_threshold_avoiding hlt_S (kuhnTailSum α₂)
      have ht1 : t < 1 := lt_of_lt_of_le ht_hi
        (calc kuhnTailSum α₁ m.castSucc ≤ kuhnTailSum α₁ 0 :=
            antitone_kuhnTailSum hα₁0 (Fin.zero_le _)
          _ = 1 := by rw [kuhnTailSum_zero, hα₁1])
      let S₂_set := Finset.univ.filter fun p : Fin (d + 2) ↦ t < kuhnTailSum α₂ p
      have hS₂_ne : S₂_set.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [kuhnTailSum_zero, hα₂1]; exact ht1⟩⟩
      let p₂ := S₂_set.max' hS₂_ne
      have hp₂_lt : (p₂ : ℕ) < d + 1 := by
        have hmem : t < kuhnTailSum α₂ p₂ :=
          (Finset.mem_filter.mp (Finset.max'_mem S₂_set hS₂_ne)).2
        have hne : p₂ ≠ Fin.last (d + 1) := fun heq ↦ by
          rw [heq, kuhnTailSum_last] at hmem
          have h0 : 0 ≤ kuhnTailSum α₁ m.succ := by
            rw [← kuhnTailSum_last α₁]
            exact antitone_kuhnTailSum hα₁0 (Fin.le_last _)
          linarith
        have := p₂.isLt; have := Fin.val_ne_of_ne hne
        simp only [Fin.val_last] at this; omega
      let n : Fin (d + 1) := ⟨(p₂ : ℕ), hp₂_lt⟩
      have hp₂_eq : p₂ = n.castSucc := by ext; rfl
      have ht_hi₂ : t < kuhnTailSum α₂ n.castSucc := by
        rw [← hp₂_eq]; exact (Finset.mem_filter.mp (Finset.max'_mem S₂_set hS₂_ne)).2
      have ht_lo₂ : kuhnTailSum α₂ n.succ < t := by
        have hnot : n.succ ∉ S₂_set := fun hmem ↦ by
          have hle : n.succ ≤ p₂ := Finset.le_max' S₂_set n.succ hmem
          rw [hp₂_eq, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hle; omega
        exact lt_of_le_of_ne (not_lt.mp (by simpa [S₂_set] using hnot)) (ht_avoid n.succ).symm
      have hα₂_pos : 0 < α₂ n := by linarith [kuhnTailSum_castSucc_sub_succ α₂ n]
      have hn_τ₂ : gridKuhnVertex h₂ n ∈ τ₂ := by by_contra hnot; simp [α₂, hnot] at hα₂_pos
      have hv_eq : gridKuhnVertex h₁ m = gridKuhnVertex h₂ n := by
        ext r
        have hb₁ := kuhnVertex_interval_of_threshold b₁ π₁ hα₁0 hα₁1 ht_lo ht_hi r
        have hb₂ := kuhnVertex_interval_of_threshold b₂ π₂ hα₂0 hα₂1 ht_lo₂ ht_hi₂ r
        rw [hcumul r] at hb₁
        have hlt1 : ((kuhnVertex b₁ π₁ m r - kuhnVertex b₂ π₂ n r : ℤ) : ℝ) < 1 := by
          push_cast; linarith [hb₁.1, hb₂.2]
        have hgt1 : (-1 : ℝ) < ((kuhnVertex b₁ π₁ m r - kuhnVertex b₂ π₂ n r : ℤ) : ℝ) := by
          push_cast; linarith [hb₁.2, hb₂.1]
        have hilt1 : kuhnVertex b₁ π₁ m r - kuhnVertex b₂ π₂ n r < 1 := by exact_mod_cast hlt1
        have higt1 : -1 < kuhnVertex b₁ π₁ m r - kuhnVertex b₂ π₂ n r := by exact_mod_cast hgt1
        change kuhnVertex b₁ π₁ m r = kuhnVertex b₂ π₂ n r; omega
      rw [hv_eq]; exact Finset.mem_image_of_mem f hn_τ₂
    rw [(Finset.coe_inter (τ₁.image f) (τ₂.image f)).symm, mem_convexHull_finset_iff]
    let S_inter : Finset E := τ₁.image f ∩ τ₂.image f
    have hsub_inter : S_inter ⊆ τ₁.image f := Finset.inter_subset_left
    have hzero_off : ∀ y ∈ τ₁.image f, y ∉ S_inter → w₁ y = 0 := fun y hy₁ hnot ↦ by
      by_contra hne
      exact hnot (Finset.mem_inter.mpr
        ⟨hy₁, hactive_mem y hy₁ (lt_of_le_of_ne (hw₁0 y hy₁) (Ne.symm hne))⟩)
    refine ⟨w₁, fun y hy ↦ hw₁0 y (hsub_inter hy), ?_, ?_⟩
    · rw [Finset.sum_subset hsub_inter hzero_off, hw₁1]
    · rw [Finset.sum_subset hsub_inter (fun y hy hnot ↦ by simp [hzero_off y hy hnot]), hw₁x]

theorem edgewiseSubdivisionComplex_faces {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {d k : ℕ} (hk : 1 ≤ k) {v : Fin (d + 1) → E} (hv : AffineIndependent ℝ v) :
    (edgewiseSubdivisionComplex hk hv).faces =
      (fun τ : Finset (CumulativeGridPoint d k) ↦ τ.image (edgewiseVertexMap k v)) ''
        (PreAbstractSimplicialComplex.kuhnComplex d k).faces := by
  rfl

/-- The geometric realization `(edgewiseSubdivisionComplex hk hv).space` coincides with
$\mathrm{conv}(\mathrm{range}\,v)$. -/
theorem space_edgewiseSubdivisionComplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {d k : ℕ} (hk : 1 ≤ k) {v : Fin (d + 1) → E} (hv : AffineIndependent ℝ v) :
    (edgewiseSubdivisionComplex hk hv).space = convexHull ℝ (Set.range v) := by
  ext x; rw [Geometry.SimplicialComplex.mem_space_iff]; constructor
  · rintro ⟨s, hs, hx⟩
    rw [edgewiseSubdivisionComplex_faces] at hs
    rcases hs with ⟨τ, _, rfl⟩
    refine convexHull_min ?_ (convex_convexHull ℝ (Set.range v)) hx
    rintro y hy; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact mem_convexHull_range_iff.mpr
      ⟨kuhnToSimplex z, kuhnToSimplex_nonneg z, sum_kuhnToSimplex hk z,
        (edgewiseVertexMap_apply k v z).symm⟩
  · intro hx
    obtain ⟨lam, hlam0, hlam1, rfl⟩ := mem_convexHull_range_iff.mp hx
    let u : Fin d → ℝ := fun r ↦
      (k : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) ≤ (r : ℕ)), lam i
    have hu_mono : Monotone u := fun r₁ r₂ hr ↦
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            le_trans (Finset.mem_filter.mp hi).2 (Fin.le_def.mp hr)⟩)
          fun i _ _ ↦ hlam0 i) (Nat.cast_nonneg k)
    have hu0 : ∀ r : Fin d, 0 ≤ u r := fun r ↦
      mul_nonneg (Nat.cast_nonneg k) (Finset.sum_nonneg fun i _ ↦ hlam0 i)
    have huk : ∀ r : Fin d, u r ≤ (k : ℝ) := fun r ↦ by
      calc
        u r ≤ (k : ℝ) * ∑ i : Fin (d + 1), lam i :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun i _ _ ↦ hlam0 i) (Nat.cast_nonneg k)
        _ = (k : ℝ) := by rw [hlam1, mul_one]
    let b : Fin d → ℤ := fun r ↦ min ⌊u r⌋ ((k : ℤ) - 1)
    have hb_mono : Monotone b := fun r₁ r₂ hr ↦ min_le_min_right _ (Int.floor_mono (hu_mono hr))
    have hb0 : ∀ r : Fin d, 0 ≤ b r := fun r ↦ le_min (Int.floor_nonneg.mpr (hu0 r)) (by omega)
    have hbk : ∀ r : Fin d, b r ≤ (k : ℤ) - 1 := fun _ ↦ min_le_right _ _
    let frac : Fin d → ℝ := fun r ↦ u r - (b r : ℝ)
    have hfrac0 : ∀ r : Fin d, 0 ≤ frac r := fun r ↦ by
      have hle : (b r : ℝ) ≤ (⌊u r⌋ : ℝ) := by exact_mod_cast min_le_left _ _
      linarith [Int.floor_le (u r)]
    have hfrac1 : ∀ r : Fin d, frac r ≤ 1 := fun r ↦ by
      by_cases hfl : ⌊u r⌋ ≤ (k : ℤ) - 1
      · dsimp only [frac, b]; rw [min_eq_left hfl]; linarith [Int.lt_floor_add_one (u r)]
      · dsimp only [frac, b]; rw [min_eq_right (le_of_not_ge hfl)]; push_cast; linarith [huk r]
    let π : Equiv.Perm (Fin d) := Tuple.sort fun r : Fin d ↦
      toLex (OrderDual.toDual (frac r), OrderDual.toDual r)
    have hπ_sort := Tuple.monotone_sort fun r : Fin d ↦
      toLex (OrderDual.toDual (frac r), OrderDual.toDual r)
    have hfrac_anti : Antitone (frac ∘ π) := fun j₁ j₂ hj ↦ by
      rcases Prod.Lex.toLex_le_toLex.mp (hπ_sort hj) with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq (congrArg OrderDual.ofDual heq).symm
    have hgrid : IsGridKuhnSimplex d k b π := fun m ↦ ⟨fun r₁ r₂ hr ↦ by
      simp only [kuhnVertex_apply]
      rcases eq_or_lt_of_le hr with rfl | hlt_r
      · exact le_rfl
      · rcases lt_or_eq_of_le (hb_mono hr) with hblt | hbeq
        · split_ifs <;> omega
        · have hf_le : frac r₁ ≤ frac r₂ := by dsimp [frac]; rw [hbeq]; linarith [hu_mono hr]
          have hsymm_gt : π.symm r₂ < π.symm r₁ := by
            by_contra! hle_symm
            have hlex := hπ_sort hle_symm
            simp only [Function.comp_apply] at hlex
            rcases Prod.Lex.toLex_le_toLex.mp hlex with hflt | ⟨_, hrle⟩
            · have hflt' : OrderDual.toDual (frac (π (π.symm r₁))) <
                  OrderDual.toDual (frac (π (π.symm r₂))) := hflt
              rw [π.apply_symm_apply, π.apply_symm_apply] at hflt'
              have : frac r₂ < frac r₁ := hflt'
              linarith
            · have hrle' : OrderDual.toDual (π (π.symm r₁)) ≤ OrderDual.toDual (π (π.symm r₂)) :=
                hrle
              rw [π.apply_symm_apply, π.apply_symm_apply] at hrle'
              have : r₂ ≤ r₁ := hrle'
              exact not_le_of_gt hlt_r this
          have hval_gt : (π.symm r₂ : ℕ) < (π.symm r₁ : ℕ) := hsymm_gt
          split_ifs <;> omega,
      fun r ↦ by simp only [kuhnVertex_apply]; have := hb0 r; have := hbk r; split_ifs <;> omega⟩
    let S_ext : Fin (d + 2) → ℝ := Fin.cons 1 (Fin.snoc (α := fun _ ↦ ℝ) (frac ∘ π) 0)
    have hS_zero : S_ext 0 = 1 := Fin.cons_zero _ _
    have hS_mid : ∀ j : Fin d, S_ext j.castSucc.succ = frac (π j) := fun j ↦ by
      dsimp only [S_ext]; rw [Fin.cons_succ, Fin.snoc_castSucc]; rfl
    have hS_last : S_ext (Fin.last (d + 1)) = 0 := by
      dsimp only [S_ext]; rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
    have hS_anti : ∀ m : Fin (d + 1), S_ext m.succ ≤ S_ext m.castSucc := fun m ↦ by
      cases m using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, hS_zero]
        cases d with
        | zero => change S_ext (Fin.last 1) ≤ 1; rw [hS_last]; norm_num
        | succ d' =>
          have h0 : (0 : Fin (d' + 2)).succ = (0 : Fin (d' + 1)).castSucc.succ := rfl
          rw [h0, hS_mid]; exact hfrac1 _
      | succ j =>
        by_cases hlast : (j : ℕ) + 1 = d
        · have hj_last : j.succ.succ = Fin.last (d + 1) := by ext; simp [hlast]
          have hj_mid : j.succ.castSucc = j.castSucc.succ := by ext; simp
          rw [hj_last, hj_mid, hS_last, hS_mid]; exact hfrac0 _
        · have hj1_lt : (j : ℕ) + 1 < d := by have := j.isLt; omega
          let j' : Fin d := ⟨(j : ℕ) + 1, hj1_lt⟩
          have hj_eq : j.succ.succ = j'.castSucc.succ := by ext; simp [j']
          have hj_mid : j.succ.castSucc = j.castSucc.succ := by ext; simp
          rw [hj_eq, hj_mid, hS_mid, hS_mid]
          exact hfrac_anti (Fin.le_def.mpr (by simp [j']))
    let α : Fin (d + 1) → ℝ := fun m ↦ S_ext m.castSucc - S_ext m.succ
    have hα0 : ∀ m, 0 ≤ α m := fun m ↦ sub_nonneg.mpr (hS_anti m)
    have htail_eq : ∀ p : Fin (d + 2), kuhnTailSum α p = S_ext p := fun p ↦ by
      induction p using Fin.reverseInduction with
      | last => rw [kuhnTailSum_last, hS_last]
      | cast m ih =>
        have hstep := kuhnTailSum_castSucc_sub_succ α m
        rw [ih] at hstep; dsimp only [α] at hstep; linarith
    have hα1 : ∑ m, α m = 1 := by rw [← kuhnTailSum_zero, htail_eq, hS_zero]
    have hcomb_eq : ∑ m, α m • edgewiseVertexMap k v (gridKuhnVertex hgrid m) =
        ∑ i, lam i • v i := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let w : Fin (d + 1) → ℝ := fun i ↦ ∑ m, α m * kuhnToSimplex (gridKuhnVertex hgrid m) i
      have hw_sum : ∑ i, w i = 1 := by
        dsimp only [w]; rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, sum_kuhnToSimplex hk, mul_one, hα1]
      have hcumul_w : ∀ r : Fin d,
          (k : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) ≤ (r : ℕ)), w i =
            u r := fun r ↦ by
        dsimp only [w]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        have h1 : (∑ m : Fin (d + 1), ∑ i ∈ Finset.univ.filter
            (fun i : Fin (d + 1) ↦ (i : ℕ) ≤ (r : ℕ)),
            (k : ℝ) * (α m * kuhnToSimplex (gridKuhnVertex hgrid m) i)) =
            ∑ m : Fin (d + 1), α m * (kuhnVertex b π m r : ℝ) :=
          Finset.sum_congr rfl fun m _ ↦ by
            have hz := z_apply_eq_mul_sum_kuhnToSimplex hk (gridKuhnVertex hgrid m) r
            change (kuhnVertex b π m r : ℝ) = _ at hz
            rw [hz, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, sum_mul_kuhnVertex_eq, hα1, mul_one, htail_eq, hS_mid, π.apply_symm_apply]
        dsimp only [frac]; ring
      have hw_le_eq : ∀ p : Fin (d + 2),
          ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) < (p : ℕ)), w i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) < (p : ℕ)), lam i := by
        intro p
        cases p using Fin.cases with
        | zero =>
          have hempty : (Finset.univ.filter fun i : Fin (d + 1) ↦
              (i : ℕ) < ((0 : Fin (d + 2)) : ℕ)) = ∅ := by ext i; simp
          rw [hempty, Finset.sum_empty, Finset.sum_empty]
        | succ p' =>
          cases p' using Fin.lastCases with
          | last =>
            have hall : (Finset.univ.filter fun i : Fin (d + 1) ↦
                (i : ℕ) < (Fin.last (d + 1) : ℕ)) = Finset.univ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
                Fin.val_last]; exact i.isLt
            rw [Fin.succ_last, hall, hw_sum, hlam1]
          | cast r =>
            have hset : (Finset.univ.filter fun i : Fin (d + 1) ↦
                (i : ℕ) < (r.castSucc.succ : ℕ)) =
                Finset.univ.filter (fun i : Fin (d + 1) ↦ (i : ℕ) ≤ (r : ℕ)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
                Fin.val_castSucc]; omega
            rw [hset]; exact mul_left_cancel₀ hk_ne (hcumul_w r)
      have hw_eq_lam : ∀ i : Fin (d + 1), w i = lam i := fun i ↦ by
        have hset : (Finset.univ.filter fun j : Fin (d + 1) ↦ (j : ℕ) < (i.succ : ℕ)) =
            insert i (Finset.univ.filter fun j : Fin (d + 1) ↦ (j : ℕ) < (i.castSucc : ℕ)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]; omega
        have hnot : i ∉ Finset.univ.filter (fun j : Fin (d + 1) ↦
            (j : ℕ) < (i.castSucc : ℕ)) := by simp
        have hs1 := hw_le_eq i.succ; have hs0 := hw_le_eq i.castSucc
        rw [hset, Finset.sum_insert hnot, Finset.sum_insert hnot, hs0] at hs1; linarith
      calc
        ∑ m, α m • edgewiseVertexMap k v (gridKuhnVertex hgrid m) = ∑ i, w i • v i := by
          dsimp only [w]; simp_rw [Finset.sum_smul, mul_smul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.smul_sum, edgewiseVertexMap_apply]
        _ = ∑ i, lam i • v i := Finset.sum_congr rfl fun i _ ↦ by rw [hw_eq_lam i]
    let σ_face : Finset E := (gridKuhnSimplexFinset hgrid).image (edgewiseVertexMap k v)
    refine ⟨σ_face, ?_, ?_⟩
    · rw [edgewiseSubdivisionComplex_faces]
      exact ⟨gridKuhnSimplexFinset hgrid,
        PreAbstractSimplicialComplex.gridKuhnSimplexFinset_mem_kuhnComplex hgrid, rfl⟩
    have hσ_eq : σ_face =
        Finset.univ.image (fun m ↦ edgewiseVertexMap k v (gridKuhnVertex hgrid m)) := by
      ext y; simp only [σ_face, Finset.mem_image, Finset.mem_univ, true_and,
        mem_gridKuhnSimplexFinset_iff]
      exact ⟨by rintro ⟨z, ⟨m, rfl⟩, rfl⟩; exact ⟨m, rfl⟩,
        by rintro ⟨m, rfl⟩; exact ⟨gridKuhnVertex hgrid m, ⟨m, rfl⟩, rfl⟩⟩
    rw [mem_convexHull_finset_iff]
    have hinj_m : Function.Injective (fun m ↦ edgewiseVertexMap k v (gridKuhnVertex hgrid m)) :=
      (edgewiseVertexMap_injective hk hv).comp (gridKuhnVertex_injective hgrid)
    let w_pt : E → ℝ := fun y ↦
      if hy : ∃ m : Fin (d + 1), edgewiseVertexMap k v (gridKuhnVertex hgrid m) = y then
        α hy.choose else 0
    have hw_pt_apply : ∀ m : Fin (d + 1),
        w_pt (edgewiseVertexMap k v (gridKuhnVertex hgrid m)) = α m := fun m ↦ by
      have hex : ∃ n, edgewiseVertexMap k v (gridKuhnVertex hgrid n) =
          edgewiseVertexMap k v (gridKuhnVertex hgrid m) := ⟨m, rfl⟩
      simp only [w_pt, hex, ↓reduceDIte]; rw [hinj_m hex.choose_spec]
    refine ⟨w_pt, fun y hy ↦ ?_, ?_, ?_⟩
    · rw [hσ_eq] at hy; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hy
      rw [hw_pt_apply]; exact hα0 m
    · rw [hσ_eq, Finset.sum_image (fun a _ c _ hac ↦ hinj_m hac)]
      simp_rw [hw_pt_apply]; exact hα1
    · rw [hσ_eq, Finset.sum_image (fun a _ c _ hac ↦ hinj_m hac)]
      simp_rw [hw_pt_apply]; exact hcomb_eq

/-- Maximal simplex Euclidean diameter $\mathrm{max\,diam}(\mathrm{sub}_k(\sigma))$ of the $k$-fold
edgewise subdivision of a $(d + 1)$-tuple $v : \mathrm{Fin}(d + 1) \to E$. -/
noncomputable def edgewiseSubdivisionMaxDiam {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PseudoMetricSpace E] [DecidableEq E] {d : ℕ} (k : ℕ) (v : Fin (d + 1) → E) : ℝ :=
  sSup ((fun τ : Finset (CumulativeGridPoint d k) ↦
    Metric.diam ((τ.image (edgewiseVertexMap k v) : Finset E) : Set E)) ''
    (PreAbstractSimplicialComplex.kuhnComplex d k).faces)

theorem edgewiseSubdivisionMaxDiam_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PseudoMetricSpace E] [DecidableEq E] {d : ℕ} (k : ℕ) (v : Fin (d + 1) → E) :
    edgewiseSubdivisionMaxDiam k v =
      sSup ((fun τ : Finset (CumulativeGridPoint d k) ↦
        Metric.diam ((τ.image (edgewiseVertexMap k v) : Finset E) : Set E)) ''
        (PreAbstractSimplicialComplex.kuhnComplex d k).faces) := by
  rfl

private theorem diam_convexHull_finset {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset E) :
    Metric.diam (convexHull ℝ (s : Set E)) = Metric.diam (s : Set E) := by
  have hpair : ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ convexHull ℝ (s : Set E),
      dist x y ≤ Metric.diam (s : Set E) := by
    intro x hx y hy
    obtain ⟨w₁, hw₁0, hw₁1, rfl⟩ := mem_convexHull_finset_iff.mp hx
    obtain ⟨w₂, hw₂0, hw₂1, rfl⟩ := mem_convexHull_finset_iff.mp hy
    exact dist_comb_le_of_forall_dist_le s s hw₁0 hw₁1 hw₂0 hw₂1 id id fun a ha b hb ↦
      Metric.dist_le_diam_of_mem s.finite_toSet.isBounded ha hb
  exact le_antisymm (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg hpair)
    (Metric.diam_mono (subset_convexHull ℝ (s : Set E))
      (Metric.isBounded_iff.mpr ⟨Metric.diam (s : Set E), hpair⟩))

/-- When $v$ is affinely independent and $k \ge 1$, `edgewiseSubdivisionMaxDiam k v` coincides with
the supremum of vertex-set diameters over `(edgewiseSubdivisionComplex hk hv).faces`. -/
theorem edgewiseSubdivisionMaxDiam_eq_sSup_faces {E : Type*} [AddCommGroup E] [Module ℝ E]
    [PseudoMetricSpace E] [DecidableEq E] {d k : ℕ} (hk : 1 ≤ k) {v : Fin (d + 1) → E}
    (hv : AffineIndependent ℝ v) :
    edgewiseSubdivisionMaxDiam k v =
      sSup ((fun σ : Finset E ↦ Metric.diam (σ : Set E)) ''
        (edgewiseSubdivisionComplex hk hv).faces) := by
  rw [edgewiseSubdivisionComplex_faces, Set.image_image, edgewiseSubdivisionMaxDiam_def]

/-- In any normed space $E$, when $v$ is affinely independent and $k \ge 1$,
`edgewiseSubdivisionMaxDiam k v` coincides with the supremum of geometric simplex diameters
`Metric.diam (convexHull ℝ (σ : Set E))` over `(edgewiseSubdivisionComplex hk hv).faces`. -/
theorem edgewiseSubdivisionMaxDiam_eq_sSup_convexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq E] {d k : ℕ} (hk : 1 ≤ k) {v : Fin (d + 1) → E}
    (hv : AffineIndependent ℝ v) :
    edgewiseSubdivisionMaxDiam k v =
      sSup ((fun σ : Finset E ↦ Metric.diam (convexHull ℝ (σ : Set E))) ''
        (edgewiseSubdivisionComplex hk hv).faces) := by
  rw [edgewiseSubdivisionMaxDiam_eq_sSup_faces hk hv]
  congr 1; ext r; simp only [Set.mem_image]
  exact exists_congr fun σ ↦ and_congr_right fun _ ↦ by rw [diam_convexHull_finset]


end Papers.arxiv_2606_25854
