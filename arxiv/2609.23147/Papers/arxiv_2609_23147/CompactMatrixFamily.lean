module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafal Martynek, Rafal
   Meller, "A Gaussian Chain Rule Proof of the Banach Space Hanson Wright Bound",
   arXiv:2609.23147, https://arxiv.org/abs/2609.23147. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23147.MatrixFamily

/-!
# Compact and Bounded Matrix Families and ALM Conjecture 24

Formalizes Remark 3.2 (extension of Theorem 1.1 to compact and bounded matrix families in finite
dimensions via countable dense approximation and monotone convergence) and Conjecture 24 of
Adamczak, Latała, and Meller under standard Lean axioms for Witold Bednorz, Rafal Martynek, and
Rafal Meller, *A Gaussian Chain-Rule Proof of the Banach-Space Hanson-Wright Bound*
(`arXiv:2609.23147`, Sections 3 and 4).

## Main declarations

- `Papers.arxiv_2609_23147.matrix_family_main_bound_isCompact`,
  `Papers.arxiv_2609_23147.matrix_family_p_bound_isCompact`: Theorem 1.1 (`\eqref{eq:main}` and
  `\eqref{eq:pbound}`) for nonempty compact matrix families `𝒜 ⊆ ℝ^{m × d}`.
- `Papers.arxiv_2609_23147.matrix_family_main_bound_isBounded`,
  `Papers.arxiv_2609_23147.matrix_family_p_bound_isBounded`: Theorem 1.1 (`\eqref{eq:main}` and
  `\eqref{eq:pbound}`) for nonempty bounded matrix families `𝒜 ⊆ ℝ^{m × d}` via compact closure.
- `Papers.arxiv_2609_23147.paramMatrix`, `Papers.arxiv_2609_23147.paramMatrixFamily`,
  `Papers.arxiv_2609_23147.alm_conjecture_24_finset`,
  `Papers.arxiv_2609_23147.alm_conjecture_24_isBounded`: Conjecture 24 of `[ALM]` for
  parameterized matrix families over finite and bounded parameter sets.

## Source correspondence

- `arXiv:2609.23147`, Section 3 (Remark 3.2, compact and bounded families):
  `matrix_family_main_bound_isCompact`, `matrix_family_p_bound_isCompact`,
  `matrix_family_main_bound_isBounded`, `matrix_family_p_bound_isBounded`.
- `arXiv:2609.23147`, Section 4 (Conjecture 24 of `[ALM]`):
  `paramMatrix`, `paramMatrixFamily`, `alm_conjecture_24_finset`, `alm_conjecture_24_isBounded`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace
  Topology

namespace Papers.arxiv_2609_23147

/-! ### Private Density and Closure Helpers -/

private lemma sSup_continuous_eq_iSup_finset_of_dense_seq {α : Type*} [TopologicalSpace α]
    {S : Set α} {u : ℕ → α} (hu_mem : ∀ k, u k ∈ S) (hu_dense : S ⊆ closure (Set.range u))
    {f : α → ℝ} (hf_cont : Continuous f) (hf_bdd : BddAbove (f '' S)) :
    sSup (f '' S) = ⨆ k : ℕ, (by
      classical
      exact ((Finset.range (k + 1)).image u).sup' ((Finset.nonempty_range_add_one).image _) f) := by
  classical
  have hF_ne : ∀ k : ℕ, ((Finset.range (k + 1)).image u).Nonempty := fun _ ↦
    (Finset.nonempty_range_add_one).image _
  have hbdd_nat : BddAbove (Set.range fun k : ℕ ↦
      ((Finset.range (k + 1)).image u).sup' (hF_ne k) f) := by
    refine ⟨sSup (f '' S), ?_⟩
    rintro _ ⟨k, rfl⟩
    refine Finset.sup'_le (hF_ne k) _ fun a ha ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact le_csSup hf_bdd ⟨u j, hu_mem j, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨f (u 0), u 0, hu_mem 0, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem_nhds : {y : α | f x - ε < f y} ∈ 𝓝 x :=
      (isOpen_lt continuous_const hf_cont).mem_nhds (sub_lt_self _ hε)
    obtain ⟨y, hy_open, k, rfl⟩ := mem_closure_iff_nhds.mp (hu_dense hx) _ hmem_nhds
    have hmem_Fk : u k ∈ (Finset.range (k + 1)).image u :=
      Finset.mem_image_of_mem u (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hle1 : f (u k) ≤ ((Finset.range (k + 1)).image u).sup' (hF_ne k) f :=
      Finset.le_sup' f hmem_Fk
    have hle2 : ((Finset.range (k + 1)).image u).sup' (hF_ne k) f ≤
        ⨆ n : ℕ, ((Finset.range (n + 1)).image u).sup' (hF_ne n) f :=
      le_ciSup hbdd_nat k
    linarith [show f x - ε < f (u k) from hy_open]
  · refine ciSup_le fun k ↦ Finset.sup'_le (hF_ne k) _ fun a ha ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact le_csSup hf_bdd ⟨u j, hu_mem j, rfl⟩

private lemma exists_dense_seq_of_nonempty {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] {S : Set α} (hS : S.Nonempty) :
    ∃ u : ℕ → α, (∀ k, u k ∈ S) ∧ S ⊆ closure (Set.range u) := by
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense S
  let D : Set α := Subtype.val '' D₀
  have hD_sub : D ⊆ S := Subtype.coe_image_subset S D₀
  have hD_cnt : D.Countable := hD₀_cnt.image Subtype.val
  have hD_ne : D.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hS
    have hmem : (⟨x₀, hx₀⟩ : S) ∈ closure D₀ := hD₀_dense ⟨x₀, hx₀⟩
    have hD₀_ne : D₀.Nonempty := by
      by_contra h0
      rw [Set.not_nonempty_iff_eq_empty] at h0
      rw [h0, closure_empty] at hmem
      exact hmem
    exact hD₀_ne.image Subtype.val
  have hD_dense : S ⊆ closure D := by
    intro x hx
    have hmem : (⟨x, hx⟩ : S) ∈ closure D₀ := hD₀_dense ⟨x, hx⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hmem, rfl⟩
  obtain ⟨u, hu⟩ := hD_cnt.exists_eq_range hD_ne
  refine ⟨u, fun k ↦ hD_sub (hu ▸ Set.mem_range_self k), ?_⟩
  rwa [← hu]

private lemma sSup_continuous_image_closure {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS : S.Nonempty) {f : α → ℝ} (hf_cont : Continuous f)
    (hf_bdd : BddAbove (f '' closure S)) :
    sSup (f '' closure S) = sSup (f '' S) := by
  refine le_antisymm ?_ (csSup_le_csSup hf_bdd (hS.image f) (Set.image_mono subset_closure))
  refine csSup_le ((hS.closure).image f) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hcl : closure S ⊆ f ⁻¹' Set.Iic (sSup (f '' S)) :=
    closure_minimal (fun y hy ↦ le_csSup (hf_bdd.mono (Set.image_mono subset_closure)) ⟨y, hy, rfl⟩)
      (isClosed_Iic.preimage hf_cont)
  exact hcl hx

private lemma continuous_toEuclideanLin_apply {m d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun A : Matrix (Fin m) (Fin d) ℝ ↦ A.toEuclideanLin x) := by
  have heq : (fun A : Matrix (Fin m) (Fin d) ℝ ↦ A.toEuclideanLin x) =
      (EuclideanSpace.equiv (Fin m) ℝ).symm ∘
        fun (A : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) ↦ ∑ j : Fin d, A i j * x j := by
    ext A i; rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fun_prop

private lemma continuous_transpose_toEuclideanLin_apply {m d : ℕ} (g : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun A : Matrix (Fin m) (Fin d) ℝ ↦ Aᵀ.toEuclideanLin g) := by
  have heq : (fun A : Matrix (Fin m) (Fin d) ℝ ↦ Aᵀ.toEuclideanLin g) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
        fun (A : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) ↦ ∑ i : Fin m, A i j * g i := by
    ext A j; rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
  fun_prop

/-! ### 1. Remark 3.2: Compact and Bounded Matrix Families -/

section CompactAndBounded

/-- **Remark 3.2 (Compact families, `\eqref{eq:main}`).**
Theorem 1.1 extends to every nonempty compact matrix family `𝒜 ⊆ ℝ^{m × d}` with the identical
universal constant `matrixMainConst`. -/
theorem matrix_family_main_bound_isCompact {m d : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)} (hcomp : IsCompact 𝒜) (hne : 𝒜.Nonempty) :
    matrixGaussianWidth 𝒜 ≤
      matrixMainConst *
        (ProbabilityTheory.matrixFrobRadius 𝒜 +
          fixedInputWidth 𝒜 +
          Real.sqrt (ProbabilityTheory.matrixOpRadius 𝒜 * decoupledChaosSup 𝒜)) := by
  classical
  set γ := stdGaussian (EuclideanSpace ℝ (Fin m))
  have hbdd : Bornology.IsBounded 𝒜 := hcomp.isBounded
  obtain ⟨u, hu_mem, hu_dense⟩ := exists_dense_seq_of_nonempty hne
  let 𝒜k : ℕ → Finset (Matrix (Fin m) (Fin d) ℝ) := fun k ↦ (Finset.range (k + 1)).image u
  let 𝒜ks : ℕ → Set (Matrix (Fin m) (Fin d) ℝ) := fun k ↦ (𝒜k k : Set (Matrix (Fin m) (Fin d) ℝ))
  have h𝒜k_ne : ∀ k, (𝒜k k).Nonempty := fun _ ↦ (Finset.nonempty_range_add_one).image _
  have h𝒜k_sub : ∀ k, 𝒜ks k ⊆ 𝒜 := by
    intro k A hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    exact hu_mem j
  have h𝒜k_mono : Monotone 𝒜k := fun i j hij ↦
    Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hij 1))
  let Rhs : ℝ := matrixMainConst *
    (ProbabilityTheory.matrixFrobRadius 𝒜 + fixedInputWidth 𝒜 +
      Real.sqrt (ProbabilityTheory.matrixOpRadius 𝒜 * decoupledChaosSup 𝒜))
  have hk_le : ∀ k : ℕ, matrixGaussianWidth (𝒜ks k) ≤ Rhs :=
    fun k ↦ by
      refine (matrix_family_main_bound_finset (h𝒜k_ne k)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ matrixMainConst_pos.le
      have hH := matrixFrobRadius_mono (h𝒜k_sub k) hbdd
      have hB := fixedInputWidth_mono (h𝒜k_sub k) hbdd
      have hD := matrixOpRadius_mono (h𝒜k_sub k) hbdd
      have hS := decoupledChaosSup_mono (h𝒜k_sub k) hbdd
      have hDS : Real.sqrt (ProbabilityTheory.matrixOpRadius (𝒜ks k) *
            decoupledChaosSup (𝒜ks k)) ≤
          Real.sqrt (ProbabilityTheory.matrixOpRadius 𝒜 * decoupledChaosSup 𝒜) :=
        Real.sqrt_le_sqrt (mul_le_mul hD hS (decoupledChaosSup_nonneg (𝒜ks k))
          (ProbabilityTheory.matrixOpRadius_nonneg 𝒜))
      linarith
  let F : ℕ → EuclideanSpace ℝ (Fin m) → ℝ := fun k g ↦
    (𝒜k k).sup' (h𝒜k_ne k) (fun A ↦ ‖Aᵀ.toEuclideanLin g‖)
  let F_lim : EuclideanSpace ℝ (Fin m) → ℝ := fun g ↦
    sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦ ‖Aᵀ.toEuclideanLin g‖) '' 𝒜)
  have hF_mono : Monotone F := fun i j hij g ↦
    Finset.sup'_mono (fun A ↦ ‖Aᵀ.toEuclideanLin g‖) (h𝒜k_mono hij) (h𝒜k_ne i)
  have hF_tendsto : ∀ g, Tendsto (fun k ↦ F k g) atTop (𝓝 (F_lim g)) := fun g ↦ by
    have hcont : Continuous (fun A : Matrix (Fin m) (Fin d) ℝ ↦ ‖Aᵀ.toEuclideanLin g‖) :=
      continuous_norm.comp (continuous_transpose_toEuclideanLin_apply g)
    have hsup_eq : F_lim g = ⨆ k : ℕ, F k g := by
      convert sSup_continuous_eq_iSup_finset_of_dense_seq hu_mem hu_dense hcont
        (bddAbove_norm_transpose_image hbdd g)
    have hbdd_g : BddAbove (Set.range fun k ↦ F k g) := by
      refine ⟨F_lim g, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact Finset.sup'_le (h𝒜k_ne k) _ fun A hA ↦
        le_csSup (bddAbove_norm_transpose_image hbdd g) ⟨A, h𝒜k_sub k (Finset.mem_coe.mpr hA), rfl⟩
    rw [hsup_eq]
    exact tendsto_atTop_ciSup (fun i j hij ↦ hF_mono hij g) hbdd_g
  have hF_int : ∀ k, Integrable (F k) γ := fun k ↦ by
    have heq : F k = fun g ↦ sSup ((fun A : Matrix (Fin m) (Fin d) ℝ ↦
        ‖Aᵀ.toEuclideanLin g‖) '' (𝒜k k : Set _)) :=
      funext fun g ↦ Finset.sup'_eq_csSup_image (𝒜k k) (h𝒜k_ne k) _
    rw [heq]
    exact integrable_sSup_norm_transpose_stdGaussian (hbdd.subset (h𝒜k_sub k))
  have hF_lim_int : Integrable F_lim γ := integrable_sSup_norm_transpose_stdGaussian hbdd
  have hW_tendsto : Tendsto (fun k ↦ ∫ g, F k g ∂γ) atTop (𝓝 (∫ g, F_lim g ∂γ)) :=
    integral_tendsto_of_tendsto_of_monotone hF_int hF_lim_int
      (ae_of_all _ fun g i j hij ↦ hF_mono hij g) (ae_of_all _ hF_tendsto)
  have hW_eq_k : ∀ k,
      ∫ g, F k g ∂γ = matrixGaussianWidth (𝒜k k : Set (Matrix (Fin m) (Fin d) ℝ)) := fun k ↦
    (matrixGaussianWidth_coe_finset_of_nonempty (h𝒜k_ne k)).symm
  rw [matrixGaussianWidth_def]
  exact le_of_tendsto hW_tendsto (Eventually.of_forall fun k ↦ by rw [hW_eq_k k]; exact hk_le k)

/-- **Remark 3.2 (Compact families, `\eqref{eq:pbound}`).**
Theorem 1.1 (`p ≥ 1` form) extends to every nonempty compact matrix family `𝒜 ⊆ ℝ^{m × d}`. -/
theorem matrix_family_p_bound_isCompact {m d : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)} (hcomp : IsCompact 𝒜) (hne : 𝒜.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) :
    matrixGaussianWidth 𝒜 ≤
      matrixMainConst *
        (decoupledChaosSup 𝒜 / Real.sqrt p +
          fixedInputWidth 𝒜 +
          ProbabilityTheory.matrixFrobRadius 𝒜 +
          Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜) := by
  have hp_pos : 0 < p := by linarith
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsp_ge_one : 1 ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp
  have hS_nn : 0 ≤ decoupledChaosSup 𝒜 := decoupledChaosSup_nonneg 𝒜
  have hD_nn : 0 ≤ ProbabilityTheory.matrixOpRadius 𝒜 := ProbabilityTheory.matrixOpRadius_nonneg 𝒜
  have hS_div_nn : 0 ≤ decoupledChaosSup 𝒜 / Real.sqrt p := div_nonneg hS_nn hsp_pos.le
  have hD_le : ProbabilityTheory.matrixOpRadius 𝒜 ≤
      Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜 :=
    le_mul_of_one_le_left hD_nn hsp_ge_one
  have hamgm : Real.sqrt (ProbabilityTheory.matrixOpRadius 𝒜 * decoupledChaosSup 𝒜) ≤
      (1 / 2 : ℝ) * (decoupledChaosSup 𝒜 / Real.sqrt p +
        Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜) := by
    have hprod : ProbabilityTheory.matrixOpRadius 𝒜 * decoupledChaosSup 𝒜 =
        (decoupledChaosSup 𝒜 / Real.sqrt p) *
          (Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜) := by
      field_simp [hsp_pos.ne']
    rw [hprod]
    have hb_nn : 0 ≤ Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜 :=
      mul_nonneg hsp_pos.le hD_nn
    have hsq : Real.sqrt ((decoupledChaosSup 𝒜 / Real.sqrt p) *
        (Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜)) ^ 2 ≤
        ((1 / 2 : ℝ) * (decoupledChaosSup 𝒜 / Real.sqrt p +
          Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜)) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg hS_div_nn hb_nn)]
      nlinarith [sq_nonneg (decoupledChaosSup 𝒜 / Real.sqrt p -
        Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜)]
    nlinarith [Real.sqrt_nonneg ((decoupledChaosSup 𝒜 / Real.sqrt p) *
      (Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜))]
  refine (matrix_family_main_bound_isCompact hcomp hne).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ matrixMainConst_pos.le
  linarith

/-- **Remark 3.2 (Bounded families in finite dimensions, `\eqref{eq:main}`).**
In finite dimensions, every nonempty bounded matrix family `𝒜 ⊆ ℝ^{m × d}` satisfies Theorem 1.1
via its compact closure. -/
theorem matrix_family_main_bound_isBounded {m d : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)} (hbdd : Bornology.IsBounded 𝒜) (hne : 𝒜.Nonempty) :
    matrixGaussianWidth 𝒜 ≤
      matrixMainConst *
        (ProbabilityTheory.matrixFrobRadius 𝒜 +
          fixedInputWidth 𝒜 +
          Real.sqrt (ProbabilityTheory.matrixOpRadius 𝒜 * decoupledChaosSup 𝒜)) := by
  have hcomp : IsCompact (closure 𝒜) := hbdd.isCompact_closure
  have hbdd_cl : Bornology.IsBounded (closure 𝒜) := hcomp.isBounded
  have hcont_eval := continuous_toEuclideanLin_apply (m := m) (d := d)
  have hcont_teval := continuous_transpose_toEuclideanLin_apply (m := m) (d := d)
  have hW_cl : matrixGaussianWidth (closure 𝒜) = matrixGaussianWidth 𝒜 := by
    rw [matrixGaussianWidth_def, matrixGaussianWidth_def]
    refine integral_congr_ae (ae_of_all _ fun g ↦ sSup_continuous_image_closure hne
      (continuous_norm.comp (hcont_teval g)) (bddAbove_norm_transpose_image hbdd_cl g))
  have hS_cl : decoupledChaosSup (closure 𝒜) = decoupledChaosSup 𝒜 := by
    rw [decoupledChaosSup_def, decoupledChaosSup_def]
    refine integral_congr_ae (ae_of_all _ fun gh ↦ sSup_continuous_image_closure hne
      (continuous_abs.comp (continuous_const.inner (hcont_eval gh.2)))
      (bddAbove_abs_bilinear_image hbdd_cl gh))
  have hB_cl : fixedInputWidth (closure 𝒜) = fixedInputWidth 𝒜 := by
    rw [fixedInputWidth_def, fixedInputWidth_def]
    congr 1; ext y; simp only [Set.mem_image]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ Eq.congr_left ?_
    refine integral_congr_ae (ae_of_all _ fun g ↦ sSup_continuous_image_closure hne
      (continuous_abs.comp (continuous_const.inner (hcont_eval x)))
      (bddAbove_abs_inner_toEuclideanLin_image hbdd_cl x g))
  have hH_cl : ProbabilityTheory.matrixFrobRadius (closure 𝒜) =
      ProbabilityTheory.matrixFrobRadius 𝒜 := by
    rw [ProbabilityTheory.matrixFrobRadius_def, ProbabilityTheory.matrixFrobRadius_def]
    exact sSup_continuous_image_closure hne Matrix.continuous_matrixFrobNorm
      (ProbabilityTheory.bddAbove_matrixFrobNorm_image hbdd_cl)
  have hD_cl : ProbabilityTheory.matrixOpRadius (closure 𝒜) =
      ProbabilityTheory.matrixOpRadius 𝒜 := by
    rw [ProbabilityTheory.matrixOpRadius_def, ProbabilityTheory.matrixOpRadius_def]
    exact sSup_continuous_image_closure hne continuous_norm
      (ProbabilityTheory.bddAbove_l2_opNorm_image hbdd_cl)
  have hmain := matrix_family_main_bound_isCompact hcomp hne.closure
  rwa [hW_cl, hS_cl, hB_cl, hH_cl, hD_cl] at hmain

/-- **Remark 3.2 (Bounded families in finite dimensions, `\eqref{eq:pbound}`).** -/
theorem matrix_family_p_bound_isBounded {m d : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin d) ℝ)} (hbdd : Bornology.IsBounded 𝒜) (hne : 𝒜.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) :
    matrixGaussianWidth 𝒜 ≤
      matrixMainConst *
        (decoupledChaosSup 𝒜 / Real.sqrt p +
          fixedInputWidth 𝒜 +
          ProbabilityTheory.matrixFrobRadius 𝒜 +
          Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜) := by
  have hp_pos : 0 < p := by linarith
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsp_ge_one : 1 ≤ Real.sqrt p := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp
  have hS_nn : 0 ≤ decoupledChaosSup 𝒜 := decoupledChaosSup_nonneg 𝒜
  have hD_nn : 0 ≤ ProbabilityTheory.matrixOpRadius 𝒜 := ProbabilityTheory.matrixOpRadius_nonneg 𝒜
  have hS_div_nn : 0 ≤ decoupledChaosSup 𝒜 / Real.sqrt p := div_nonneg hS_nn hsp_pos.le
  have hD_le : ProbabilityTheory.matrixOpRadius 𝒜 ≤
      Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜 :=
    le_mul_of_one_le_left hD_nn hsp_ge_one
  have hamgm : Real.sqrt (ProbabilityTheory.matrixOpRadius 𝒜 * decoupledChaosSup 𝒜) ≤
      (1 / 2 : ℝ) * (decoupledChaosSup 𝒜 / Real.sqrt p +
        Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜) := by
    have hprod : ProbabilityTheory.matrixOpRadius 𝒜 * decoupledChaosSup 𝒜 =
        (decoupledChaosSup 𝒜 / Real.sqrt p) *
          (Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜) := by
      field_simp [hsp_pos.ne']
    rw [hprod]
    have hb_nn : 0 ≤ Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜 :=
      mul_nonneg hsp_pos.le hD_nn
    have hsq : Real.sqrt ((decoupledChaosSup 𝒜 / Real.sqrt p) *
        (Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜)) ^ 2 ≤
        ((1 / 2 : ℝ) * (decoupledChaosSup 𝒜 / Real.sqrt p +
          Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜)) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg hS_div_nn hb_nn)]
      nlinarith [sq_nonneg (decoupledChaosSup 𝒜 / Real.sqrt p -
        Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜)]
    nlinarith [Real.sqrt_nonneg ((decoupledChaosSup 𝒜 / Real.sqrt p) *
      (Real.sqrt p * ProbabilityTheory.matrixOpRadius 𝒜))]
  refine (matrix_family_main_bound_isBounded hbdd hne).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ matrixMainConst_pos.le
  linarith

end CompactAndBounded

/-! ### 2. Conjecture 24 of Adamczak, Latała, and Meller -/

section ALMConjecture24

/-- Parameterized matrix `A(t)_{i j} = ∑_r a_{i j r} t_r` (`arXiv:2609.23147`, Section 4). -/
def paramMatrix {m d k : ℕ} (a : Fin m → Fin d → Fin k → ℝ)
    (t : EuclideanSpace ℝ (Fin k)) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑ r : Fin k, a i j r * t r

theorem paramMatrix_apply {m d k : ℕ} (a : Fin m → Fin d → Fin k → ℝ)
    (t : EuclideanSpace ℝ (Fin k)) (i : Fin m) (j : Fin d) :
    paramMatrix a t i j = ∑ r : Fin k, a i j r * t r := by rfl

/-- Parameterized matrix family `{A(t) : t ∈ T}` for Conjecture 24 of `[ALM]`. -/
def paramMatrixFamily {m d k : ℕ} (a : Fin m → Fin d → Fin k → ℝ)
    (T : Set (EuclideanSpace ℝ (Fin k))) : Set (Matrix (Fin m) (Fin d) ℝ) :=
  paramMatrix a '' T

theorem paramMatrixFamily_def {m d k : ℕ} (a : Fin m → Fin d → Fin k → ℝ)
    (T : Set (EuclideanSpace ℝ (Fin k))) :
    paramMatrixFamily a T = paramMatrix a '' T := by rfl

theorem continuous_paramMatrix {m d k : ℕ} (a : Fin m → Fin d → Fin k → ℝ) :
    Continuous (paramMatrix a) := by
  have hc : ∀ r : Fin k, Continuous (fun t : EuclideanSpace ℝ (Fin k) ↦ t r) := fun r ↦
    (continuous_apply r).comp (EuclideanSpace.equiv (Fin k) ℝ).continuous
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous (fun t : EuclideanSpace ℝ (Fin k) ↦ ∑ r : Fin k, a i j r * t r)
  fun_prop

/-- **Conjecture 24 of `[ALM]` (finite parameter sets).**
For any 3-tensor `(a_{i j r})` and nonempty finite parameter set `T ⊆ ℝ^k`, the parameterized
matrix family `𝒜_T = {A(t) : t ∈ T}` satisfies `\eqref{eq:pbound}` for all `p ≥ 1`. -/
theorem alm_conjecture_24_finset {m d k : ℕ} (a : Fin m → Fin d → Fin k → ℝ)
    {T : Finset (EuclideanSpace ℝ (Fin k))} (hT : T.Nonempty) {p : ℝ} (hp : 1 ≤ p) :
    matrixGaussianWidth (paramMatrixFamily a (T : Set (EuclideanSpace ℝ (Fin k)))) ≤
      matrixMainConst *
        (decoupledChaosSup (paramMatrixFamily a (T : Set (EuclideanSpace ℝ (Fin k)))) /
            Real.sqrt p +
          fixedInputWidth (paramMatrixFamily a (T : Set (EuclideanSpace ℝ (Fin k)))) +
          ProbabilityTheory.matrixFrobRadius
            (paramMatrixFamily a (T : Set (EuclideanSpace ℝ (Fin k)))) +
          Real.sqrt p *
            ProbabilityTheory.matrixOpRadius
              (paramMatrixFamily a (T : Set (EuclideanSpace ℝ (Fin k))))) := by
  classical
  have hcoe : (paramMatrixFamily a (T : Set (EuclideanSpace ℝ (Fin k)))) =
      ((T.image (paramMatrix a) : Finset (Matrix (Fin m) (Fin d) ℝ)) :
        Set (Matrix (Fin m) (Fin d) ℝ)) := by
    ext A; simp [paramMatrixFamily_def]
  rw [hcoe]
  exact matrix_family_p_bound_finset (hT.image _) hp

/-- **Conjecture 24 of `[ALM]` (bounded parameter sets).**
For any 3-tensor `(a_{i j r})` and nonempty bounded parameter set `T ⊆ ℝ^k`, the parameterized
matrix family `𝒜_T = {A(t) : t ∈ T}` satisfies `\eqref{eq:pbound}` for all `p ≥ 1`. -/
theorem alm_conjecture_24_isBounded {m d k : ℕ} (a : Fin m → Fin d → Fin k → ℝ)
    {T : Set (EuclideanSpace ℝ (Fin k))} (hbdd : Bornology.IsBounded T) (hT : T.Nonempty)
    {p : ℝ} (hp : 1 ≤ p) :
    matrixGaussianWidth (paramMatrixFamily a T) ≤
      matrixMainConst *
        (decoupledChaosSup (paramMatrixFamily a T) / Real.sqrt p +
          fixedInputWidth (paramMatrixFamily a T) +
          ProbabilityTheory.matrixFrobRadius (paramMatrixFamily a T) +
          Real.sqrt p * ProbabilityTheory.matrixOpRadius (paramMatrixFamily a T)) := by
  have hcomp_T : IsCompact (closure T) := hbdd.isCompact_closure
  have hcomp_img : IsCompact (paramMatrix a '' closure T) :=
    hcomp_T.image (continuous_paramMatrix a)
  have hbdd_img : Bornology.IsBounded (paramMatrixFamily a T) :=
    hcomp_img.isBounded.subset (Set.image_mono subset_closure)
  exact matrix_family_p_bound_isBounded hbdd_img (hT.image _) hp

end ALMConjecture24

end Papers.arxiv_2609_23147
