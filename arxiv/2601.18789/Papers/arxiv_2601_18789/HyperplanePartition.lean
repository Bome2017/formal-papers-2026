module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Agnijo Banerjee and Lawrence Hollom,
"Uniformly balanced $H$-factors in multicoloured complete graphs", arXiv:2601.18789 (v1),
https://arxiv.org/abs/2601.18789. Original paper copyright (c) 2026 Agnijo Banerjee and
Lawrence Hollom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2601_18789.SwapSpace

/-!
# Angle Cones, Perturbed Hyperplanes, and Translate Partitions (`arXiv:2601.18789v1`)

This module formalizes the subspace geometry of angle cones $W_\theta$, the angle $\phi(\theta)$
between $w$ and $W_\theta^\perp$, the small-swap threshold, the codimension and angle-relation
bounds, the pigeonhole angle-jump observation, the perturbed hyperplane $W$ with normal $w'$, the
translate partition $\mathcal{Z}$ of $Y$, and the total-order swap characterization from
Section 3.2 of Agnijo Banerjee and Lawrence Hollom, *Uniformly
balanced $H$-factors in multicoloured complete graphs* (`arXiv:2601.18789v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_18789.angleConeSpan`, `Papers.arxiv_2601_18789.angleToConeOrthogonal`,
  `Papers.arxiv_2601_18789.sin_angleToConeOrthogonal_eq`: span $\mathrm{span}(g(W_\theta))$ and
  angle $\phi(\theta)$ between $w$ and $W_\theta^\perp$.
- `Papers.arxiv_2601_18789.exists_angle_small_swaps`,
  `Papers.arxiv_2601_18789.exists_angle_relation`,
  `Papers.arxiv_2601_18789.exists_angle_codim`, `Papers.arxiv_2601_18789.exists_angle_jump`:
  angle-cone thresholds and pigeonhole jump selection.
- `Papers.arxiv_2601_18789.perturbedNormal`, `Papers.arxiv_2601_18789.perturbedHyperplane`,
  `Papers.arxiv_2601_18789.translateClass`, `Papers.arxiv_2601_18789.translatePartition`,
  `Papers.arxiv_2601_18789.isIncreasingSwap_iff_inner_perturbedNormal_pos`:
  perturbed hyperplane $W$, normal $w'$, partition $\mathcal{Z}$, and swap order equivalence.

## Source correspondence & errata

Corresponds to `main.tex`, Section 3.2 (,
lines 435–574), line 584, and `\eqref{eq:sin_phi_equals}` (line 690). Errata: None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2601_18789

section AngleConeAndSmallSwaps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pythagorean identity for orthogonal projection onto a submodule `U`. -/
theorem norm_starProjection_sq_add_norm_sub_sq (U : Submodule ℝ E)
    [U.HasOrthogonalProjection] (w : E) :
    ‖U.starProjection w‖ ^ 2 + ‖w - U.starProjection w‖ ^ 2 = ‖w‖ ^ 2 := by
  have horth : ⟪U.starProjection w, w - U.starProjection w⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal U _).mp (Submodule.sub_starProjection_mem_orthogonal w) _
      (Submodule.starProjection_apply_mem U w)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [add_sub_cancel] at hpyth
  linarith [sq ‖U.starProjection w‖, sq ‖w - U.starProjection w‖, sq ‖w‖]

/-- Orthogonal projection onto a submodule never increases norm. -/
theorem norm_starProjection_le_self (U : Submodule ℝ E) [U.HasOrthogonalProjection] (w : E) :
    ‖U.starProjection w‖ ≤ ‖w‖ := by
  have hsq : ‖U.starProjection w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    linarith [norm_starProjection_sq_add_norm_sub_sq U w, sq_nonneg ‖w - U.starProjection w‖]
  nlinarith [norm_nonneg (U.starProjection w), norm_nonneg w]

/-- Explicit expansion of `U.starProjection w` in any finite orthonormal family spanning `U`. -/
theorem starProjection_eq_sum_of_orthonormal {ι : Type*} [Fintype ι] {U : Submodule ℝ E}
    [U.HasOrthogonalProjection] {y : ι → E} (hy : Orthonormal ℝ y)
    (hspan : Submodule.span ℝ (Set.range y) = U) (w : E) :
    U.starProjection w = ∑ i : ι, ⟪y i, w⟫_ℝ • y i := by
  let u := ∑ i : ι, ⟪y i, w⟫_ℝ • y i
  have hmem : u ∈ U := hspan ▸ Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hsub : w - u ∈ Uᗮ := by
    rw [← hspan, Submodule.mem_orthogonal]; intro v hv
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hv
    rintro _ ⟨j, rfl⟩; classical
    rw [inner_sub_right, show u = ∑ i : ι, ⟪y i, w⟫_ℝ • y i from rfl, inner_sum]
    have hterm : ∀ i : ι, ⟪y j, ⟪y i, w⟫_ℝ • y i⟫_ℝ = if j = i then ⟪y i, w⟫_ℝ else 0 := fun i ↦ by
      rw [real_inner_smul_right]; split_ifs with hji
      · subst hji; rw [real_inner_self_eq_norm_sq, hy.1 j, one_pow, mul_one]
      · rw [hy.2 hji, mul_zero]
    simp_rw [hterm]; simp
  have hself := Submodule.starProjection_eq_self_iff.mpr hsub
  rw [Submodule.starProjection_orthogonal_val] at hself
  nth_rw 1 [(add_sub_cancel u w).symm]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem, sub_eq_self.mp hself, add_zero]

/-- Norm bound `‖U.starProjection w‖ ≤ ∑ i, |⟪y i, w⟫_ℝ|` for an orthonormal spanning family. -/
theorem norm_starProjection_le_sum_of_orthonormal {ι : Type*} [Fintype ι] {U : Submodule ℝ E}
    [U.HasOrthogonalProjection] {y : ι → E} (hy : Orthonormal ℝ y)
    (hspan : Submodule.span ℝ (Set.range y) = U) (w : E) :
    ‖U.starProjection w‖ ≤ ∑ i : ι, |⟪y i, w⟫_ℝ| := by
  rw [starProjection_eq_sum_of_orthonormal hy hspan w]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [norm_smul, Real.norm_eq_abs, hy.1 i, mul_one]

/-- The linear subspace $\mathrm{span}(g(W_\theta)) \le E$ spanned by swap vectors in $W_\theta$. -/
noncomputable def angleConeSpan (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) : Submodule ℝ E :=
  Submodule.span ℝ (swapVec s '' (angleCone k r s w θ : Set (Fin k → ℤ)))

/-- Definitional expansion of `angleConeSpan`. -/
theorem angleConeSpan_def (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) :
    angleConeSpan k r s w θ =
      Submodule.span ℝ (swapVec s '' (angleCone k r s w θ : Set (Fin k → ℤ))) := by rfl

/-- Every swap vector of an element in `angleCone k r s w θ` lies in `angleConeSpan k r s w θ`. -/
theorem swapVec_mem_angleConeSpan {k r : ℕ} {s : Fin k → E} {w : E} {θ : ℝ} {x : Fin k → ℤ}
    (hx : x ∈ angleCone k r s w θ) : swapVec s x ∈ angleConeSpan k r s w θ :=
  Submodule.subset_span (Set.mem_image_of_mem (swapVec s) hx)

/-- The angle $\phi(\theta) \in [0, \pi / 2]$ between $w$ and $W_\theta^\perp$. -/
noncomputable def angleToConeOrthogonal [FiniteDimensional ℝ E]
    (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) : ℝ := by
  classical
  exact if w = 0 then 0 else Real.arcsin (‖(angleConeSpan k r s w θ).starProjection w‖ / ‖w‖)

/-- Definitional expansion of `angleToConeOrthogonal`. -/
theorem angleToConeOrthogonal_def [FiniteDimensional ℝ E]
    (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) :
    angleToConeOrthogonal k r s w θ = by
      classical exact if w = 0 then 0
        else Real.arcsin (‖(angleConeSpan k r s w θ).starProjection w‖ / ‖w‖) := by rfl

/-- Explicit `arcsin` formula for `angleToConeOrthogonal` when `w ≠ 0`. -/
theorem angleToConeOrthogonal_of_ne_zero [FiniteDimensional ℝ E]
    {k r : ℕ} {s : Fin k → E} {w : E} {θ : ℝ} (hw : w ≠ 0) :
    angleToConeOrthogonal k r s w θ =
      Real.arcsin (‖(angleConeSpan k r s w θ).starProjection w‖ / ‖w‖) := by
  classical simp [angleToConeOrthogonal_def, hw]

/-- `angleToConeOrthogonal` is always non-negative. -/
theorem angleToConeOrthogonal_nonneg [FiniteDimensional ℝ E]
    (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) : 0 ≤ angleToConeOrthogonal k r s w θ := by
  classical rw [angleToConeOrthogonal_def]; split_ifs
  · exact le_rfl
  · exact Real.arcsin_nonneg.mpr (div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- `angleToConeOrthogonal` is always at most $\pi / 2$. -/
theorem angleToConeOrthogonal_le_pi_div_two [FiniteDimensional ℝ E]
    (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) :
    angleToConeOrthogonal k r s w θ ≤ Real.pi / 2 := by
  classical rw [angleToConeOrthogonal_def]; split_ifs
  · positivity
  · exact Real.arcsin_le_pi_div_two _

/-- Normalized projection formula for `Real.sin (angleToConeOrthogonal k r s w θ)` when `w ≠ 0`. -/
theorem sin_angleToConeOrthogonal_eq [FiniteDimensional ℝ E]
    {k r : ℕ} {s : Fin k → E} {w : E} {θ : ℝ} (hw : w ≠ 0) :
    Real.sin (angleToConeOrthogonal k r s w θ) =
      ‖(angleConeSpan k r s w θ).starProjection w‖ / ‖w‖ := by
  rw [angleToConeOrthogonal_of_ne_zero hw]
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  exact Real.sin_arcsin ((by norm_num : (-1 : ℝ) ≤ 0).trans (div_nonneg (norm_nonneg _) hpos.le))
    ((div_le_one hpos).mpr (norm_starProjection_le_self _ w))

/-- Product identity `sin φ * ‖w‖ = ‖(angleConeSpan k r s w θ).starProjection w‖`. -/
theorem sin_angleToConeOrthogonal_mul_norm_eq [FiniteDimensional ℝ E]
    (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) :
    Real.sin (angleToConeOrthogonal k r s w θ) * ‖w‖ =
      ‖(angleConeSpan k r s w θ).starProjection w‖ := by
  by_cases hw : w = 0
  · classical simp [angleToConeOrthogonal_def, hw]
  · rw [sin_angleToConeOrthogonal_eq hw, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)]

/-- Existence of $\beta_0(S, r) > 0$ such that $\beta_0 / \|w\| \le \sin \theta$ forces all small
swaps into $W_\theta$. -/
theorem exists_angle_small_swaps {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    {s : Fin k → E} (hs_inj : Function.Injective s) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ {w : E} {θ : ℝ}, w ≠ 0 → β₀ / ‖w‖ ≤ Real.sin θ →
      ∀ {x : Fin k → ℤ}, IsSmallSwap r s w x → x ∈ angleCone k r s w θ := by
  classical
  let X_nz := (swapDiffSet k r).filter fun x ↦ swapVec s x ≠ 0
  obtain ⟨x₀, hx₀, hgx₀⟩ := exists_ne_zero_swapVec hk hr hs_inj
  have hne : X_nz.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hgx₀⟩⟩
  let m₀ : ℝ := X_nz.inf' hne fun x ↦ ‖swapVec s x‖
  have hm₀ : 0 < m₀ :=
    (Finset.lt_inf'_iff hne).mpr fun x hx ↦ norm_pos_iff.mpr (Finset.mem_filter.mp hx).2
  let L : ℝ := 8 * ((r : ℝ) - 1) ^ 2
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hL : 0 < L := by dsimp [L]; nlinarith
  refine ⟨2 * L / m₀, div_pos (by positivity) hm₀, fun {w θ} hw hθ {x} hsmall ↦ ?_⟩
  rcases (isSmallSwap_iff r s w x).mp hsmall with ⟨hx, hinner⟩
  refine mem_angleCone_iff.mpr ⟨hx, ?_⟩
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  by_cases hgx : swapVec s x = 0
  · rw [swapAngle_of_swapVec_eq_zero w hgx, Real.sin_zero]
    exact (div_pos (div_pos (by positivity) hm₀) hw_pos).trans_le hθ
  · have hm_le : m₀ ≤ ‖swapVec s x‖ :=
      Finset.inf'_le (fun z ↦ ‖swapVec s z‖) (show x ∈ X_nz from Finset.mem_filter.mpr ⟨hx, hgx⟩)
    rw [sin_swapAngle_eq hgx hw]
    exact (((div_le_div_of_nonneg_right (real_inner_comm w _ ▸ hinner)
      (mul_nonneg (norm_nonneg _) hw_pos.le)).trans
      (div_le_div_of_nonneg_left hL.le (mul_pos hm₀ hw_pos)
        (mul_le_mul_of_nonneg_right hm_le hw_pos.le))).trans_lt
      (div_lt_div_of_pos_right (by linarith) (mul_pos hm₀ hw_pos))).trans_le
      ((div_div (2 * L) m₀ ‖w‖).symm.trans_le hθ)

end AngleConeAndSmallSwaps

section CodimAndAngleRelation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Reusable finite-basis bound on `‖U.starProjection w‖` when `y i = ∑ j, c i j • v j`. -/
theorem norm_starProjection_span_le_of_basis {ι κ : Type*} [Fintype ι] [Fintype κ]
    {U : Submodule ℝ E} {y : ι → E} (hy : Orthonormal ℝ y)
    (hspan : Submodule.span ℝ (Set.range y) = U) {v : κ → E} {c : ι → κ → ℝ}
    (hy_eq : ∀ i, y i = ∑ j : κ, c i j • v j) (w : E) :
    ‖U.starProjection w‖ ≤ ∑ i : ι, ∑ j : κ, |c i j| * |⟪v j, w⟫_ℝ| := by
  refine (norm_starProjection_le_sum_of_orthonormal hy hspan w).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [hy_eq i, sum_inner]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
  rw [real_inner_smul_left, abs_mul]

/-- Unified finite-powerset constant `η ≥ 2` strictly bounding any non-zero projection onto
`angleConeSpan`. -/
private theorem exists_uniform_projection_const (k r : ℕ) (s : Fin k → E) :
    ∃ η : ℝ, 2 ≤ η ∧ ∀ {w : E} {θ : ℝ}, w ≠ 0 →
      (angleConeSpan k r s w θ).starProjection w ≠ 0 →
      ‖(angleConeSpan k r s w θ).starProjection w‖ < η * ‖w‖ * Real.sin θ := by
  classical
  have hsub : ∀ A : Finset (Fin k → ℤ), ∃ K : ℝ, 2 ≤ K ∧
      ∀ {w : E} {θ : ℝ}, w ≠ 0 → A ⊆ angleCone k r s w θ →
        (Submodule.span ℝ (swapVec s '' (A : Set (Fin k → ℤ)))).starProjection w ≠ 0 →
        ‖(Submodule.span ℝ (swapVec s '' (A : Set (Fin k → ℤ)))).starProjection w‖ <
          K * ‖w‖ * Real.sin θ := fun A ↦ by
    obtain ⟨B, hBT, hspanB, hliB⟩ := exists_linearIndependent ℝ (swapVec s '' (A : Set _))
    let _ : Fintype B := ((A.finite_toSet.image (swapVec s)).subset hBT).fintype
    let U' : Submodule ℝ E := Submodule.span ℝ (Set.range ((↑) : B → E))
    have hU' : U' = Submodule.span ℝ (swapVec s '' (A : Set _)) := by
      simpa [U', Subtype.range_coe] using hspanB
    let bBasis : Module.Basis B ℝ U' := Module.Basis.span hliB
    let yU := stdOrthonormalBasis ℝ U'
    let y : Fin (Module.finrank ℝ U') → E := fun i ↦ (yU i : E)
    have hy : Orthonormal ℝ y := yU.orthonormal.comp_linearIsometry U'.subtypeₗᵢ
    have hspan_y : Submodule.span ℝ (Set.range y) = U' := by
      have htop := yU.toBasis.span_eq; rw [yU.coe_toBasis] at htop
      have hmap : (Submodule.span ℝ (Set.range yU)).map U'.subtype = U' := by rw [htop]; ext z; simp
      rw [Submodule.map_span] at hmap; convert hmap using 2; ext z; simp [y]
    let c : Fin (Module.finrank ℝ U') → B → ℝ := fun i b ↦ bBasis.repr (yU i) b
    have hy_eq : ∀ i, y i = ∑ b : B, c i b • (b : E) := fun i ↦ by
      have hsum := congrArg (U'.subtype : U' → E) (bBasis.sum_repr (yU i))
      simp only [map_sum, map_smul, Submodule.coe_subtype] at hsum
      simp_rw [show ∀ b : B, ((bBasis b : U') : E) = (b : E) from Module.Basis.coe_span_apply hliB]
        at hsum
      simpa [y, c] using hsum.symm
    let S : ℝ := ∑ i : Fin (Module.finrank ℝ U'), ∑ b : B, |c i b| * ‖(b : E)‖
    have hb_lt : ∀ {w : E} {θ : ℝ}, w ≠ 0 → A ⊆ angleCone k r s w θ →
        ∀ b : B, |⟪(b : E), w⟫_ℝ| < ‖(b : E)‖ * ‖w‖ * Real.sin θ := fun {w θ} hw hA b ↦ by
      obtain ⟨x, hxA, hgx⟩ := hBT b.2; have hne : (b : E) ≠ 0 := hliB.ne_zero b
      rw [← hgx] at hne ⊢; exact abs_inner_lt_of_mem_angleCone hw (hA hxA) hne
    refine ⟨max 2 S, le_max_left 2 S, fun {w θ} hw hA hproj_ne ↦ ?_⟩
    rw [← hU'] at hproj_ne ⊢
    obtain ⟨i₀, hi₀⟩ : ∃ i, ⟪y i, w⟫_ℝ ≠ 0 := by
      by_contra! h; exact hproj_ne ((starProjection_eq_sum_of_orthonormal hy hspan_y w).trans
        (by simp [h]))
    obtain ⟨b₀, hb₀⟩ : ∃ b : B, c i₀ b ≠ 0 := by
      by_contra! h; exact hi₀ (by rw [hy_eq i₀]; simp [h])
    have hsin_pos : 0 < Real.sin θ := pos_of_mul_pos_right
      ((abs_nonneg _).trans_lt (hb_lt hw hA b₀))
      (mul_pos (norm_pos_iff.mpr (hliB.ne_zero b₀)) (norm_pos_iff.mpr hw)).le
    have hterm := fun i (b : B) ↦
      mul_le_mul_of_nonneg_left (hb_lt hw hA b).le (abs_nonneg (c i b))
    have hstrict_sum : ∑ i, ∑ b : B, |c i b| * |⟪(b : E), w⟫_ℝ| < S * ‖w‖ * Real.sin θ := by
      refine (Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun b _ ↦ hterm i b)
        ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun b _ ↦ hterm i₀ b)
          ⟨b₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hb_lt hw hA b₀)
            (abs_pos.mpr hb₀)⟩⟩).trans_eq ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul]; rw [mul_assoc]
    refine (norm_starProjection_span_le_of_basis hy hspan_y hy_eq w).trans_lt
      (hstrict_sum.trans_le ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right 2 S) (mul_nonneg (norm_nonneg w) hsin_pos.le)
  choose K hK2 hKlt using hsub
  have hPne : (swapDiffSet k r).powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (by simp)⟩
  let η : ℝ := (swapDiffSet k r).powerset.sup' hPne K
  refine ⟨η, (hK2 ∅).trans (Finset.le_sup' K (Finset.mem_powerset.mpr (by simp))),
    fun {w θ} hw hproj_ne ↦ ?_⟩
  let A := angleCone k r s w θ
  have hKA : K A ≤ η := Finset.le_sup' K (Finset.mem_powerset.mpr angleCone_subset_swapDiffSet)
  have hlt := hKlt A hw Finset.Subset.rfl hproj_ne
  have hsin_pos : 0 < Real.sin θ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hlt)
    (mul_pos (by linarith [hK2 A]) (norm_pos_iff.mpr hw)).le
  exact hlt.trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKA (norm_nonneg w)) hsin_pos.le)

/-- Existence of $\eta(S, r) \ge 1$ such that $\sin \phi(\theta) \le \eta \sin \theta$ for all
$w \neq 0$ and $\theta \in [0, \pi / 2]$. -/
theorem exists_angle_relation (k r : ℕ) (s : Fin k → E) :
    ∃ η : ℝ, 1 ≤ η ∧ ∀ {w : E} {θ : ℝ}, w ≠ 0 → 0 ≤ θ → θ ≤ Real.pi / 2 →
      Real.sin (angleToConeOrthogonal k r s w θ) ≤ η * Real.sin θ := by
  obtain ⟨η, hη2, hlt⟩ := exists_uniform_projection_const k r s
  refine ⟨η, by linarith, fun {w θ} hw hθ₀ hθ ↦ ?_⟩
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ (by linarith [Real.pi_pos])
  rw [sin_angleToConeOrthogonal_eq hw, div_le_iff₀ (norm_pos_iff.mpr hw)]
  by_cases hproj : (angleConeSpan k r s w θ).starProjection w = 0
  · rw [hproj, norm_zero]; exact mul_nonneg (mul_nonneg (by linarith) hsin) (norm_nonneg w)
  · exact (hlt hw hproj).le.trans_eq (by ring)

/-- Existence of $\beta_1(S, r) \in (0, 1 / 2]$ such that for all $w \neq 0$ and
$0 \le \theta < \arcsin \beta_1$, $\mathrm{span}(g(W_\theta))$ has codimension at least $1$. -/
theorem exists_angle_codim (k r : ℕ) (s : Fin k → E) :
    ∃ β₁ : ℝ, 0 < β₁ ∧ β₁ ≤ 1 / 2 ∧
      ∀ {w : E} {θ : ℝ}, w ≠ 0 → 0 ≤ θ → θ < Real.arcsin β₁ →
        Module.finrank ℝ (angleConeSpan k r s w θ) + 1 ≤ Module.finrank ℝ E := by
  obtain ⟨η, hη2, hlt⟩ := exists_uniform_projection_const k r s
  have hη_pos : 0 < η := by linarith
  have hβ₁_le : η⁻¹ ≤ 1 / 2 :=
    (show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num).symm ▸ inv_anti₀ (by norm_num) hη2
  refine ⟨η⁻¹, inv_pos.mpr hη_pos, hβ₁_le, fun {w θ} hw hθ₀ hθ_lt ↦ ?_⟩
  have hne_top : angleConeSpan k r s w θ ≠ ⊤ := fun htop ↦ by
    have hproj : (angleConeSpan k r s w θ).starProjection w = w := by
      rw [htop, Submodule.starProjection_top]; rfl
    have hstrict := hproj ▸ hlt hw (hproj.symm ▸ hw)
    have hθ_mem : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], hθ_lt.le.trans (Real.arcsin_le_pi_div_two _)⟩
    have hsin_lt : Real.sin θ < η⁻¹ :=
      (Real.strictMonoOn_sin hθ_mem
        ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩ hθ_lt).trans_eq
        (Real.sin_arcsin (by linarith [inv_pos.mpr hη_pos]) (by linarith))
    have hcontra := hstrict.trans (mul_lt_mul_of_pos_left hsin_lt
      (mul_pos hη_pos (norm_pos_iff.mpr hw)))
    rw [show η * ‖w‖ * η⁻¹ = (η * η⁻¹) * ‖w‖ by ring, mul_inv_cancel₀ hη_pos.ne', one_mul]
      at hcontra
    exact lt_irrefl _ hcontra
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
  rw [finrank_top] at hfin_lt; omega

end CodimAndAngleRelation

section AngleJump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pigeonhole selection of an angle $\theta \in (0, \pi / 2]$ with
$\beta_0 / \|w\| \le \sin \theta \le \beta_0 \eta^{|X| - 1} / \|w\|$ such that every
$x \in X \setminus W_\theta$ satisfies $\eta \sin \theta \le \sin(\theta(x))$. -/
theorem exists_angle_jump {k r : ℕ} (hr : 1 ≤ r) (s : Fin k → E)
    {β₀ β₁ η : ℝ} (hβ₀ : 0 < β₀) (hβ₁_le : β₁ ≤ 1) (hη : 1 ≤ η) {w : E} (hw : w ≠ 0)
    (hnorm : η ^ (swapDiffSet k r).card ≤ ‖w‖ * β₁ / β₀) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ Real.pi / 2 ∧
      β₀ / ‖w‖ ≤ Real.sin θ ∧
      Real.sin θ ≤ β₀ * η ^ ((swapDiffSet k r).card - 1) / ‖w‖ ∧
      ∀ x ∈ swapDiffSet k r, x ∉ angleCone k r s w θ →
        η * Real.sin θ ≤ Real.sin (swapAngle s w x) := by
  classical
  let N : ℕ := (swapDiffSet k r).card
  have h0_mem : (0 : Fin k → ℤ) ∈ swapDiffSet k r := zero_mem_swapDiffSet hr
  have hN_pos : 1 ≤ N := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hbase_pos : 0 < β₀ / ‖w‖ := div_pos hβ₀ hw_pos
  have htop_le : (β₀ / ‖w‖) * η ^ N ≤ β₁ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hw_pos]; linarith [(le_div_iff₀ hβ₀).mp hnorm]
  let I : ℕ → Finset (Fin k → ℤ) := fun m ↦ (swapDiffSet k r).filter fun x ↦
    (β₀ / ‖w‖) * η ^ m ≤ Real.sin (swapAngle s w x) ∧
      Real.sin (swapAngle s w x) < (β₀ / ‖w‖) * η ^ (m + 1)
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) I := by
    intro m₁ _ m₂ _ hne; change Disjoint (I m₁) (I m₂); rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h₁ := (Finset.mem_filter.mp hx₁).2; have h₂ := (Finset.mem_filter.mp hx₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hη (by omega : m₁ + 1 ≤ m₂))
        hbase_pos.le]
    · linarith [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hη (by omega : m₂ + 1 ≤ m₁))
        hbase_pos.le]
  have hsub : (Finset.range N).biUnion I ⊆ (swapDiffSet k r).erase 0 := fun x hx ↦ by
    rcases Finset.mem_biUnion.mp hx with ⟨m, _, hxm⟩
    rcases Finset.mem_filter.mp hxm with ⟨hxX, hlo, _⟩
    refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, hxX⟩
    rw [h0, swapAngle_of_swapVec_eq_zero w (swapVec_zero s), Real.sin_zero] at hlo
    linarith [mul_pos hbase_pos (pow_pos (by linarith : 0 < η) m)]
  obtain ⟨m, hm_range, hm_empty⟩ : ∃ m ∈ Finset.range N, I m = ∅ := by
    by_contra! hall
    have hcard_ge : N ≤ ((Finset.range N).biUnion I).card := by
      rw [Finset.card_biUnion hdisj]
      calc N = ∑ _ ∈ Finset.range N, 1 := by simp [N]
        _ ≤ ∑ m ∈ Finset.range N, (I m).card :=
          Finset.sum_le_sum fun m hm ↦ Finset.card_pos.mpr (hall m hm)
    have hcard_le := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem h0_mem)
    omega
  have hm_lt : m < N := Finset.mem_range.mp hm_range
  let t : ℝ := (β₀ / ‖w‖) * η ^ m
  have ht_pos : 0 < t := mul_pos hbase_pos (pow_pos (by linarith) m)
  have ht_ge : β₀ / ‖w‖ ≤ t := le_mul_of_one_le_right hbase_pos.le (one_le_pow₀ hη)
  have ht_le_N1 : t ≤ β₀ * η ^ (N - 1) / ‖w‖ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hη (by omega)) hbase_pos.le).trans_eq
      (div_mul_eq_mul_div β₀ ‖w‖ _)
  have ht_le_one : t ≤ 1 := ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hη (by omega : m ≤ N)) hbase_pos.le).trans htop_le).trans hβ₁_le
  have hsin_t : Real.sin (Real.arcsin t) = t := Real.sin_arcsin (by linarith) ht_le_one
  refine ⟨Real.arcsin t, Real.arcsin_pos.mpr ht_pos, Real.arcsin_le_pi_div_two t,
    by rwa [hsin_t], by rwa [hsin_t], fun x hx hx_not ↦ ?_⟩
  rw [mem_angleCone_iff, hsin_t, not_and] at hx_not
  rw [hsin_t]; by_contra! hlt_next
  exact Finset.notMem_empty x (hm_empty ▸ Finset.mem_filter.mpr ⟨hx, not_lt.mp (hx_not hx),
    hlt_next.trans_eq (by simp only [t, pow_succ]; ring)⟩)

omit [InnerProductSpace ℝ E] in
/-- When `1 < η`, any $\theta \in [0, \pi / 2]$ with
$\sin \theta \le \beta_0 \eta^{|X| - 1} / \|w\|$ under the jump norm bound satisfies
$\theta < \arcsin \beta_1$. -/
theorem lt_arcsin_of_sin_le_jump {k r : ℕ} (hr : 1 ≤ r)
    {β₀ β₁ η θ : ℝ} (hβ₀ : 0 < β₀) (hβ₁_le : β₁ ≤ 1) (hη : 1 < η) {w : E} (hw : w ≠ 0)
    (hnorm : η ^ (swapDiffSet k r).card ≤ ‖w‖ * β₁ / β₀) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2)
    (hsin : Real.sin θ ≤ β₀ * η ^ ((swapDiffSet k r).card - 1) / ‖w‖) :
    θ < Real.arcsin β₁ := by
  let N : ℕ := (swapDiffSet k r).card
  have hN_pos : 1 ≤ N := Finset.card_pos.mpr ⟨0, zero_mem_swapDiffSet hr⟩
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have htop_le : β₀ * η ^ N / ‖w‖ ≤ β₁ := by
    rw [div_le_iff₀ hw_pos]; linarith [(le_div_iff₀ hβ₀).mp hnorm]
  have hsin_lt : Real.sin θ < β₁ := hsin.trans_lt
    ((div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hη (by omega)) hβ₀)
      hw_pos).trans_le htop_le)
  have hβ₁_pos : 0 < β₁ :=
    (Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ (by linarith [Real.pi_pos])).trans_lt hsin_lt
  rwa [← Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith [Real.pi_pos], hθ⟩
    ⟨Real.neg_pi_div_two_le_arcsin β₁, Real.arcsin_le_pi_div_two β₁⟩,
    Real.sin_arcsin (by linarith) hβ₁_le]

end AngleJump

section PerturbedHyperplaneAndOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Perturbed normal $w' = (\|w\| / \|w - \pi_{W_\theta}(w)\|) (w - \pi_{W_\theta}(w))$. -/
noncomputable def perturbedNormal (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) : E :=
  (‖w‖ / ‖w - (angleConeSpan k r s w θ).starProjection w‖) •
    (w - (angleConeSpan k r s w θ).starProjection w)

/-- Definitional expansion of `perturbedNormal`. -/
theorem perturbedNormal_def (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) :
    perturbedNormal k r s w θ = (‖w‖ / ‖w - (angleConeSpan k r s w θ).starProjection w‖) •
      (w - (angleConeSpan k r s w θ).starProjection w) := by rfl

/-- The perturbed hyperplane $W = (\mathbb{R} \cdot w')^\perp \le E$. -/
noncomputable def perturbedHyperplane (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) : Submodule ℝ E :=
  (ℝ ∙ perturbedNormal k r s w θ)ᗮ

/-- Definitional expansion of `perturbedHyperplane`. -/
theorem perturbedHyperplane_def (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) :
    perturbedHyperplane k r s w θ = (ℝ ∙ perturbedNormal k r s w θ)ᗮ := by rfl

/-- `perturbedNormal` belongs to the orthogonal complement of `angleConeSpan`. -/
theorem perturbedNormal_mem_orthogonal (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) :
    perturbedNormal k r s w θ ∈ (angleConeSpan k r s w θ)ᗮ := by
  rw [perturbedNormal_def]
  exact Submodule.smul_mem _ _ (Submodule.sub_starProjection_mem_orthogonal w)

/-- Membership characterization for `perturbedHyperplane`. -/
@[simp, grind =]
theorem mem_perturbedHyperplane_iff {k r : ℕ} {s : Fin k → E} {w : E} {θ : ℝ} {v : E} :
    v ∈ perturbedHyperplane k r s w θ ↔ ⟪v, perturbedNormal k r s w θ⟫_ℝ = 0 := by
  rw [perturbedHyperplane_def, Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- `angleConeSpan` is contained in `perturbedHyperplane`. -/
theorem angleConeSpan_le_perturbedHyperplane (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) :
    angleConeSpan k r s w θ ≤ perturbedHyperplane k r s w θ := fun u hu ↦
  mem_perturbedHyperplane_iff.mpr
    ((Submodule.mem_orthogonal _ _).mp (perturbedNormal_mem_orthogonal k r s w θ) u hu)

/-- Exact identity `⟪w, w'⟫_ℝ = ‖w‖ * ‖w - (angleConeSpan k r s w θ).starProjection w‖`. -/
theorem inner_perturbedNormal_self (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) :
    ⟪w, perturbedNormal k r s w θ⟫_ℝ =
      ‖w‖ * ‖w - (angleConeSpan k r s w θ).starProjection w‖ := by
  let A := angleConeSpan k r s w θ
  by_cases hperp : w - A.starProjection w = 0
  · simp [perturbedNormal_def, A] at hperp ⊢; simp [hperp]
  · have horth := (Submodule.mem_orthogonal A _).mp
      (Submodule.sub_starProjection_mem_orthogonal w) _ (Submodule.starProjection_apply_mem A w)
    have hinner : ⟪w, w - A.starProjection w⟫_ℝ = ‖w - A.starProjection w‖ ^ 2 := by
      nth_rw 1 [(add_sub_cancel (A.starProjection w) w).symm]
      rw [inner_add_left, horth, zero_add, real_inner_self_eq_norm_sq]
    rw [perturbedNormal_def, real_inner_smul_right, hinner, sq, ← mul_assoc,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hperp)]

/-- Equivalence class of $y \in Y$ in the partition by translates of `perturbedHyperplane`. -/
noncomputable def translateClass (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ)
    (y : Fin k → ℤ) : Finset (Fin k → ℤ) := by
  classical exact (swapCountSet k r).filter fun y' ↦
    ⟪swapVec s (y' - y), perturbedNormal k r s w θ⟫_ℝ = 0

/-- Definitional expansion of `translateClass`. -/
theorem translateClass_def (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) (y : Fin k → ℤ) :
    translateClass k r s w θ y = by
      classical exact (swapCountSet k r).filter fun y' ↦
        ⟪swapVec s (y' - y), perturbedNormal k r s w θ⟫_ℝ = 0 := by rfl

/-- The partition $\mathcal{Z}$ of `swapCountSet k r` into translates of `perturbedHyperplane`. -/
noncomputable def translatePartition (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) :
    Finset (Finset (Fin k → ℤ)) := by
  classical exact (swapCountSet k r).image (translateClass k r s w θ)

/-- Definitional expansion of `translatePartition`. -/
theorem translatePartition_def (k r : ℕ) (s : Fin k → E) (w : E) (θ : ℝ) :
    translatePartition k r s w θ = by
      classical exact (swapCountSet k r).image (translateClass k r s w θ) := by rfl

variable {k r : ℕ} {s : Fin k → E} {w : E} {θ : ℝ}

/-- Every swap vector in `angleCone k r s w θ` is orthogonal to `perturbedNormal`. -/
theorem inner_swapVec_perturbedNormal_eq_zero_of_mem_angleCone {x : Fin k → ℤ}
    (hx : x ∈ angleCone k r s w θ) : ⟪swapVec s x, perturbedNormal k r s w θ⟫_ℝ = 0 :=
  mem_perturbedHyperplane_iff.mp
    (angleConeSpan_le_perturbedHyperplane k r s w θ (swapVec_mem_angleConeSpan hx))

/-- `w - (angleConeSpan k r s w θ).starProjection w ≠ 0` when `w ≠ 0` and `sin φ < 1`. -/
theorem sub_starProjection_angleConeSpan_ne_zero (hw : w ≠ 0)
    (hsinφ : Real.sin (angleToConeOrthogonal k r s w θ) < 1) :
    w - (angleConeSpan k r s w θ).starProjection w ≠ 0 := fun hsub_zero ↦
  hsinφ.ne (by rw [sin_angleToConeOrthogonal_eq hw, ← sub_eq_zero.mp hsub_zero,
    div_self (norm_ne_zero_iff.mpr hw)])

/-- Whenever `sin (angleToConeOrthogonal k r s w θ) < 1`, `‖perturbedNormal k r s w θ‖ = ‖w‖`. -/
theorem norm_perturbedNormal_eq (hsinφ : Real.sin (angleToConeOrthogonal k r s w θ) < 1) :
    ‖perturbedNormal k r s w θ‖ = ‖w‖ := by
  by_cases hw : w = 0
  · simp [perturbedNormal_def, hw]
  · have hperp_pos : 0 < ‖w - (angleConeSpan k r s w θ).starProjection w‖ :=
      norm_pos_iff.mpr (sub_starProjection_angleConeSpan_ne_zero hw hsinφ)
    rw [perturbedNormal_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg w) hperp_pos.le), div_mul_cancel₀ _ hperp_pos.ne']

/-- When `w ≠ 0` and `Real.sin (angleToConeOrthogonal k r s w θ) < 1`, `perturbedNormal ≠ 0`. -/
theorem perturbedNormal_ne_zero (hw : w ≠ 0)
    (hsinφ : Real.sin (angleToConeOrthogonal k r s w θ) < 1) :
    perturbedNormal k r s w θ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_perturbedNormal_eq hsinφ]; exact norm_ne_zero_iff.mpr hw

/-- Decomposition $W = \mathrm{span}(g(W_\theta)) \sqcup (W_\theta^\perp \sqcap w^\perp)$ when
$w \neq 0$ and $\sin \phi(\theta) < 1$. -/
theorem perturbedHyperplane_eq_sup (hw : w ≠ 0)
    (hsinφ : Real.sin (angleToConeOrthogonal k r s w θ) < 1) :
    perturbedHyperplane k r s w θ =
      angleConeSpan k r s w θ ⊔ ((angleConeSpan k r s w θ)ᗮ ⊓ (ℝ ∙ w)ᗮ) := by
  let A := angleConeSpan k r s w θ
  have hscale_ne : ‖w‖ / ‖w - A.starProjection w‖ ≠ 0 := div_ne_zero (norm_ne_zero_iff.mpr hw)
    (norm_ne_zero_iff.mpr (sub_starProjection_angleConeSpan_ne_zero hw hsinφ))
  apply le_antisymm
  · intro v hv
    rw [mem_perturbedHyperplane_iff, perturbedNormal_def, real_inner_smul_right,
      mul_eq_zero] at hv
    have hv_perp : ⟪v, w - A.starProjection w⟫_ℝ = 0 := hv.resolve_left hscale_ne
    have hv_par_wperp := (Submodule.mem_orthogonal A _).mp
      (Submodule.sub_starProjection_mem_orthogonal w) _ (Submodule.starProjection_apply_mem A v)
    have hv_perp_wpar : ⟪v - A.starProjection v, A.starProjection w⟫_ℝ = 0 :=
      real_inner_comm (A.starProjection w) _ ▸ (Submodule.mem_orthogonal A _).mp
        (Submodule.sub_starProjection_mem_orthogonal v) _ (Submodule.starProjection_apply_mem A w)
    have hv_perp_w : ⟪v - A.starProjection v, w⟫_ℝ = 0 := by
      nth_rw 1 [(add_sub_cancel (A.starProjection w) w).symm]
      rw [inner_add_right, hv_perp_wpar, inner_sub_left, hv_perp, hv_par_wperp, sub_zero, add_zero]
    rw [(add_sub_cancel (A.starProjection v) v).symm]
    exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem A v)
      ⟨Submodule.sub_starProjection_mem_orthogonal v,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hv_perp_w⟩
  · refine sup_le (angleConeSpan_le_perturbedHyperplane k r s w θ) fun u ⟨huA, huw⟩ ↦ ?_
    rw [mem_perturbedHyperplane_iff, perturbedNormal_def, real_inner_smul_right, inner_sub_right]
    have hu_wpar : ⟪u, A.starProjection w⟫_ℝ = 0 := real_inner_comm (A.starProjection w) u ▸
      (Submodule.mem_orthogonal A u).mp huA _ (Submodule.starProjection_apply_mem A w)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left.mp huw, hu_wpar, sub_zero, mul_zero]

/-- Codimension-`1` identity for `perturbedHyperplane` when `w ≠ 0` and `sin φ < 1`. -/
theorem finrank_perturbedHyperplane (hw : w ≠ 0)
    (hsinφ : Real.sin (angleToConeOrthogonal k r s w θ) < 1) :
    Module.finrank ℝ (perturbedHyperplane k r s w θ) + 1 = Module.finrank ℝ E := by
  rw [perturbedHyperplane_def]
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ perturbedNormal k r s w θ)
  have hspan := finrank_span_singleton (K := ℝ) (perturbedNormal_ne_zero hw hsinφ)
  omega

/-- Lower bound `(1 / 2) * ‖w‖ ^ 2 < ⟪w, perturbedNormal k r s w θ⟫_ℝ` when `w ≠ 0` and
`sin φ ≤ 1 / 2`. -/
theorem half_mul_norm_sq_lt_inner_perturbedNormal (hw : w ≠ 0)
    (hsinφ : Real.sin (angleToConeOrthogonal k r s w θ) ≤ 1 / 2) :
    (1 / 2) * ‖w‖ ^ 2 < ⟪w, perturbedNormal k r s w θ⟫_ℝ := by
  let A := angleConeSpan k r s w θ
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hpar_le : ‖A.starProjection w‖ ≤ (1 / 2) * ‖w‖ :=
    sin_angleToConeOrthogonal_mul_norm_eq k r s w θ ▸ mul_le_mul_of_nonneg_right hsinφ hw_pos.le
  have hpyth := norm_starProjection_sq_add_norm_sub_sq A w
  have hpar_sq : ‖A.starProjection w‖ ^ 2 ≤ (1 / 4) * ‖w‖ ^ 2 := by
    nlinarith [norm_nonneg (A.starProjection w)]
  have hperp_gt : (1 / 2) * ‖w‖ < ‖w - A.starProjection w‖ := by
    nlinarith [sq_pos_of_pos hw_pos, norm_nonneg (w - A.starProjection w)]
  rw [inner_perturbedNormal_self]; linarith [mul_lt_mul_of_pos_left hperp_gt hw_pos]

/-- Membership characterization for `translateClass`. -/
@[simp, grind =]
theorem mem_translateClass_iff {y y' : Fin k → ℤ} :
    y' ∈ translateClass k r s w θ y ↔
      y' ∈ swapCountSet k r ∧ ⟪swapVec s (y' - y), perturbedNormal k r s w θ⟫_ℝ = 0 := by
  classical rw [translateClass_def, Finset.mem_filter]

/-- Every element `y ∈ swapCountSet k r` belongs to its own translate class. -/
theorem self_mem_translateClass {y : Fin k → ℤ} (hy : y ∈ swapCountSet k r) :
    y ∈ translateClass k r s w θ y := by rw [mem_translateClass_iff]; simp [hy]

/-- Equality of translate classes when `y₁ ∈ swapCountSet k r`. -/
theorem translateClass_eq_iff {y₁ y₂ : Fin k → ℤ} (hy₁ : y₁ ∈ swapCountSet k r) :
    translateClass k r s w θ y₁ = translateClass k r s w θ y₂ ↔
      ⟪swapVec s (y₁ - y₂), perturbedNormal k r s w θ⟫_ℝ = 0 := by
  refine ⟨fun heq ↦ (mem_translateClass_iff.mp (heq ▸ self_mem_translateClass hy₁)).2,
    fun horth ↦ ?_⟩
  ext y'; simp only [mem_translateClass_iff, and_congr_right_iff]; intro _
  have hdiff : swapVec s (y' - y₁) = swapVec s (y' - y₂) - swapVec s (y₁ - y₂) := by
    rw [← swapVec_sub]; congr 1; abel
  rw [hdiff, inner_sub_left, horth, sub_zero]

/-- Membership characterization for `translatePartition`. -/
@[simp, grind =]
theorem mem_translatePartition_iff {Z : Finset (Fin k → ℤ)} :
    Z ∈ translatePartition k r s w θ ↔
      ∃ y ∈ swapCountSet k r, translateClass k r s w θ y = Z := by
  classical rw [translatePartition_def, Finset.mem_image]

/-- Elements from distinct classes of `translatePartition` have non-orthogonal swap difference. -/
theorem inner_swapVec_sub_perturbedNormal_ne_zero_of_ne {Z₁ Z₂ : Finset (Fin k → ℤ)}
    (hZ₁ : Z₁ ∈ translatePartition k r s w θ) (hZ₂ : Z₂ ∈ translatePartition k r s w θ)
    (hne : Z₁ ≠ Z₂) {y₁ y₂ : Fin k → ℤ} (hy₁ : y₁ ∈ Z₁) (hy₂ : y₂ ∈ Z₂) :
    y₁ ∈ swapCountSet k r ∧ y₂ ∈ swapCountSet k r ∧
      ⟪swapVec s (y₁ - y₂), perturbedNormal k r s w θ⟫_ℝ ≠ 0 := by
  obtain ⟨z₁, _, rfl⟩ := mem_translatePartition_iff.mp hZ₁
  obtain ⟨z₂, _, rfl⟩ := mem_translatePartition_iff.mp hZ₂
  have hy₁_mem : y₁ ∈ swapCountSet k r := (mem_translateClass_iff.mp hy₁).1
  have hy₂_mem : y₂ ∈ swapCountSet k r := (mem_translateClass_iff.mp hy₂).1
  refine ⟨hy₁_mem, hy₂_mem, fun horth ↦ hne ?_⟩
  have heq₁ := (translateClass_eq_iff hy₁_mem).mpr (mem_translateClass_iff.mp hy₁).2
  have heq₂ := (translateClass_eq_iff hy₂_mem).mpr (mem_translateClass_iff.mp hy₂).2
  exact heq₁.symm.trans (((translateClass_eq_iff hy₁_mem).mpr horth).trans heq₂)

/-- `⟪swapVec s (y₁ - y₂), w'⟫_ℝ` depends only on the translate classes of `y₁` and `y₂`. -/
theorem inner_swapVec_sub_perturbedNormal_congr {z₁ z₂ y₁ y₁' y₂ y₂' : Fin k → ℤ}
    (hy₁ : y₁ ∈ translateClass k r s w θ z₁) (hy₁' : y₁' ∈ translateClass k r s w θ z₁)
    (hy₂ : y₂ ∈ translateClass k r s w θ z₂) (hy₂' : y₂' ∈ translateClass k r s w θ z₂) :
    ⟪swapVec s (y₁ - y₂), perturbedNormal k r s w θ⟫_ℝ =
      ⟪swapVec s (y₁' - y₂'), perturbedNormal k r s w θ⟫_ℝ := by
  have h₁ := (mem_translateClass_iff.mp hy₁).2; have h₁' := (mem_translateClass_iff.mp hy₁').2
  have h₂ := (mem_translateClass_iff.mp hy₂).2; have h₂' := (mem_translateClass_iff.mp hy₂').2
  rw [swapVec_sub, inner_sub_left] at h₁ h₁' h₂ h₂' ⊢
  rw [swapVec_sub, inner_sub_left]; linarith

/-- No increasing swap `x ∈ swapDiffSet k r` can satisfy `⟪swapVec s x, w'⟫_ℝ < 0`. -/
private theorem not_inner_perturbedNormal_neg_of_isIncreasingSwap {η : ℝ} (hw : w ≠ 0)
    (hsinφ : Real.sin (angleToConeOrthogonal k r s w θ) < 1)
    (hrel : Real.sin (angleToConeOrthogonal k r s w θ) ≤ η * Real.sin θ)
    (hjump : ∀ x ∈ swapDiffSet k r, x ∉ angleCone k r s w θ →
      η * Real.sin θ ≤ Real.sin (swapAngle s w x))
    {x : Fin k → ℤ} (hinc : IsIncreasingSwap r s w x)
    (hneg : ⟪swapVec s x, perturbedNormal k r s w θ⟫_ℝ < 0) : False := by
  rcases (isIncreasingSwap_iff r s w x).mp hinc with ⟨hx, hL_lt⟩
  let v := swapVec s x; let w_par := (angleConeSpan k r s w θ).starProjection w
  have hx_not_cone : x ∉ angleCone k r s w θ := fun hx_cone ↦
    hneg.ne (inner_swapVec_perturbedNormal_eq_zero_of_mem_angleCone hx_cone)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hperp_pos : 0 < ‖w - w_par‖ :=
    norm_pos_iff.mpr (sub_starProjection_angleConeSpan_ne_zero hw hsinφ)
  have hw_decomp : w = w_par + (‖w - w_par‖ / ‖w‖) • perturbedNormal k r s w θ := by
    rw [perturbedNormal_def, smul_smul, div_mul_div_cancel₀ hw_pos.ne', div_self hperp_pos.ne',
      one_smul, add_sub_cancel]
  have hinner_decomp :
      ⟪w, v⟫_ℝ = ⟪w_par, v⟫_ℝ + (‖w - w_par‖ / ‖w‖) * ⟪v, perturbedNormal k r s w θ⟫_ℝ := by
    nth_rw 1 [hw_decomp]; rw [inner_add_left, real_inner_smul_left, real_inner_comm _ v]
  have hwv_pos : 0 < ⟪w, v⟫_ℝ := (by positivity : (0 : ℝ) ≤ 8 * ((r : ℝ) - 1) ^ 2).trans_lt hL_lt
  have hlow : η * Real.sin θ * (‖v‖ * ‖w‖) ≤ ⟪w, v⟫_ℝ :=
    (mul_le_mul_of_nonneg_right (hjump x hx hx_not_cone)
      (mul_nonneg (norm_nonneg v) hw_pos.le)).trans_eq
      ((sin_swapAngle_mul_norm_eq s w x).trans (real_inner_comm v w ▸ abs_of_pos hwv_pos))
  have hpar_bound : ⟪w_par, v⟫_ℝ ≤ η * Real.sin θ * (‖v‖ * ‖w‖) :=
    ((real_inner_le_norm w_par v).trans
      (mul_le_mul_of_nonneg_right (sin_angleToConeOrthogonal_mul_norm_eq k r s w θ ▸
        mul_le_mul_of_nonneg_right hrel hw_pos.le) (norm_nonneg v))).trans_eq (by ring)
  linarith [mul_neg_of_pos_of_neg (div_pos hperp_pos hw_pos) hneg]

variable {η : ℝ} (hw : w ≠ 0) (hsinφ : Real.sin (angleToConeOrthogonal k r s w θ) < 1)
  (hsmall : ∀ {z : Fin k → ℤ}, IsSmallSwap r s w z → z ∈ angleCone k r s w θ)
  (hrel : Real.sin (angleToConeOrthogonal k r s w θ) ≤ η * Real.sin θ)
  (hjump : ∀ z ∈ swapDiffSet k r, z ∉ angleCone k r s w θ →
    η * Real.sin θ ≤ Real.sin (swapAngle s w z))
include hw hsinφ hsmall hrel hjump

/-- Swap-order sign equivalence for any `x ∈ swapDiffSet k r` not orthogonal to `w'`. -/
theorem isIncreasingSwap_iff_inner_perturbedNormal_pos_of_ne_zero {x : Fin k → ℤ}
    (hx : x ∈ swapDiffSet k r) (hne : ⟪swapVec s x, perturbedNormal k r s w θ⟫_ℝ ≠ 0) :
    IsIncreasingSwap r s w x ↔ 0 < ⟪swapVec s x, perturbedNormal k r s w θ⟫_ℝ := by
  refine ⟨fun hinc ↦ (lt_or_gt_of_ne hne).resolve_left fun hneg ↦
    not_inner_perturbedNormal_neg_of_isIncreasingSwap hw hsinφ hrel hjump hinc hneg, fun hpos ↦ ?_⟩
  have hx_not_cone : x ∉ angleCone k r s w θ := fun hx_cone ↦
    hne (inner_swapVec_perturbedNormal_eq_zero_of_mem_angleCone hx_cone)
  rcases isSmallSwap_or_isIncreasingSwap_or_isDecreasingSwap s w hx with hs_x | hinc | hdec
  · exact False.elim (hx_not_cone (hsmall hs_x))
  · exact hinc
  · have hinc_neg : IsIncreasingSwap r s w (-x) := (isIncreasingSwap_neg_iff r s w x).mpr hdec
    have hneg_neg : ⟪swapVec s (-x), perturbedNormal k r s w θ⟫_ℝ < 0 := by
      rw [swapVec_neg, inner_neg_left]; linarith
    exact False.elim
      (not_inner_perturbedNormal_neg_of_isIncreasingSwap hw hsinφ hrel hjump hinc_neg hneg_neg)

/-- For distinct classes $Z_1, Z_2 \in \mathcal{Z}$ and $y_1 \in Z_1$, $y_2 \in Z_2$, $y_1 - y_2$
is an increasing swap iff $\langle g(y_1 - y_2), w' \rangle > 0$. -/
theorem isIncreasingSwap_iff_inner_perturbedNormal_pos {Z₁ Z₂ : Finset (Fin k → ℤ)}
    (hZ₁ : Z₁ ∈ translatePartition k r s w θ) (hZ₂ : Z₂ ∈ translatePartition k r s w θ)
    (hZ_ne : Z₁ ≠ Z₂) {y₁ y₂ : Fin k → ℤ} (hy₁ : y₁ ∈ Z₁) (hy₂ : y₂ ∈ Z₂) :
    IsIncreasingSwap r s w (y₁ - y₂) ↔
      0 < ⟪swapVec s (y₁ - y₂), perturbedNormal k r s w θ⟫_ℝ := by
  obtain ⟨hy₁_mem, hy₂_mem, hne⟩ :=
    inner_swapVec_sub_perturbedNormal_ne_zero_of_ne hZ₁ hZ₂ hZ_ne hy₁ hy₂
  exact isIncreasingSwap_iff_inner_perturbedNormal_pos_of_ne_zero hw hsinφ hsmall hrel hjump
    (sub_mem_swapDiffSet hy₁_mem hy₂_mem) hne

/-- Any `x ∈ swapDiffSet k r` that is not an increasing swap has `⟪swapVec s x, w'⟫_ℝ ≤ 0`. -/
theorem inner_perturbedNormal_le_of_not_isIncreasingSwap {x : Fin k → ℤ}
    (hx : x ∈ swapDiffSet k r) (hnot : ¬ IsIncreasingSwap r s w x) :
    ⟪swapVec s x, perturbedNormal k r s w θ⟫_ℝ ≤ 0 := by
  by_cases hzero : ⟪swapVec s x, perturbedNormal k r s w θ⟫_ℝ = 0
  · exact hzero.le
  · by_contra! hpos
    exact hnot ((isIncreasingSwap_iff_inner_perturbedNormal_pos_of_ne_zero
      hw hsinφ hsmall hrel hjump hx hzero).mpr hpos)

/-- If `y₁, y₂ ∈ swapCountSet k r` and `y₁ - y₂` is not increasing, then
`⟪swapVec s y₁, w'⟫_ℝ ≤ ⟪swapVec s y₂, w'⟫_ℝ`. -/
theorem inner_swapVec_perturbedNormal_le_of_not_isIncreasingSwap {y₁ y₂ : Fin k → ℤ}
    (hy₁ : y₁ ∈ swapCountSet k r) (hy₂ : y₂ ∈ swapCountSet k r)
    (hnot : ¬ IsIncreasingSwap r s w (y₁ - y₂)) :
    ⟪swapVec s y₁, perturbedNormal k r s w θ⟫_ℝ ≤
      ⟪swapVec s y₂, perturbedNormal k r s w θ⟫_ℝ := by
  have hle := inner_perturbedNormal_le_of_not_isIncreasingSwap hw hsinφ hsmall hrel hjump
    (sub_mem_swapDiffSet hy₁ hy₂) hnot
  rw [swapVec_sub, inner_sub_left] at hle; linarith

end PerturbedHyperplaneAndOrder

end Papers.arxiv_2601_18789
