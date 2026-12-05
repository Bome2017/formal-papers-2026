module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Papers.arxiv_2605_16687.Defs.SparseSets

/-!
# Tangent and Normal Cones of Sparsity Sets

Formalizes the variational-analytic characterization of the Bouligand tangent cone, Fréchet
normal cone, and Mordukhovich (limiting) normal cone of the sparsity set
$S(n, s) = \{x \in \mathbb{R}^n \mid \|x\|_0 \le s\}$ (`arXiv:2605.16687`, Section 2.2),
together with the sequential closure property of the limiting normal cone.

## Main declarations

- `tangentConeAt_sparseSet_eq_iUnion`, `tangentConeAt_sparseSet_eq_of_card_eq`: Bouligand tangent
  cone $T_S(x^*) = \bigcup_{J \in \mathcal{J}(x^*)} S_J$ (`main.tex:555-560`).
- `innerFrechetNormalCone_sparseSet_eq_of_card_eq`,
  `innerFrechetNormalCone_sparseSet_eq_singleton_zero_of_card_lt`: Fréchet normal cone
  $\widehat{N}_S(x^*)$ (`main.tex:561-563`).
- `innerLimitingNormalCone_sparseSet_eq_iUnion`,
  `innerLimitingNormalCone_sparseSet_eq_of_card_eq`,
  `tendsto_mem_innerLimitingNormalCone_sparseSet`: Mordukhovich limiting normal cone $N_S(x^*)$
  (`main.tex:564-568`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Section 2.2
(`main.tex:538-570`).
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2605_16687

/-! ### 1. Tangent and Normal Cones of the Sparsity Set $S(n, s)$ -/

section SparseSetCones

private lemma tangentConeAt_union_subset {E : Type*} [AddCommGroup E] [SMul ℝ≥0 E]
    [TopologicalSpace E] (A B : Set E) (x : E) :
    tangentConeAt ℝ≥0 (A ∪ B) x ⊆ tangentConeAt ℝ≥0 A x ∪ tangentConeAt ℝ≥0 B x := by
  intro y hy
  rcases exists_fun_of_mem_tangentConeAt hy with ⟨_, l, _, c, d, hd₀, hmem, hcd⟩
  by_cases hA : ∃ᶠ n in l, x + d n ∈ A
  · exact Or.inl (mem_tangentConeAt_of_frequently l c d hd₀ hA hcd)
  · rw [not_frequently] at hA
    have hB : ∃ᶠ n in l, x + d n ∈ B := (hmem.and hA).frequently.mono fun _ h ↦
      h.1.resolve_left h.2
    exact Or.inr (mem_tangentConeAt_of_frequently l c d hd₀ hB hcd)

private lemma tangentConeAt_biUnion_finset_subset {E ι : Type*} [AddCommGroup E] [SMul ℝ≥0 E]
    [TopologicalSpace E] (F : Finset ι) (A : ι → Set E) (x : E) :
    tangentConeAt ℝ≥0 (⋃ j ∈ F, A j) x ⊆ ⋃ j ∈ F, tangentConeAt ℝ≥0 (A j) x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.subset_empty_iff]
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    rcases exists_fun_of_mem_tangentConeAt hy with ⟨_, l, _, _, _, _, hmem, _⟩
    obtain ⟨_, hn⟩ := hmem.exists
    exact hn
  | @insert a F _ ih =>
    intro y hy
    have heq : (⋃ j ∈ insert a F, A j) = A a ∪ ⋃ j ∈ F, A j := by ext z; simp
    rw [heq] at hy
    simp only [Set.mem_iUnion, exists_prop]
    rcases tangentConeAt_union_subset (A a) (⋃ j ∈ F, A j) x hy with hAa | hF
    · exact ⟨a, Finset.mem_insert_self a F, hAa⟩
    · obtain ⟨j, hjF, hj⟩ := Set.mem_iUnion₂.mp (ih hF)
      exact ⟨j, Finset.mem_insert_of_mem hjF, hj⟩

private lemma tangentConeAt_subspaceOfSupport {n : ℕ} {J : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ subspaceOfSupport J) :
    tangentConeAt ℝ≥0 (subspaceOfSupport J) x = subspaceOfSupport J := by
  refine Subset.antisymm (fun d hd ↦ ?_) (fun d hd ↦ ?_)
  · rcases exists_fun_of_mem_tangentConeAt hd with ⟨_, l, _, c, w, _, hw_mem, hcw⟩
    refine (isClosed_subspaceOfSupport J).mem_of_tendsto hcw (hw_mem.mono fun k hk ↦ ?_)
    rw [mem_subspaceOfSupport_iff] at hx hk ⊢
    intro i hi
    rw [mem_supportSet_iff, PiLp.smul_apply, NNReal.smul_def, smul_eq_mul,
      mul_ne_zero_iff] at hi
    by_contra hiJ
    have hxi : x i = 0 := by
      by_contra hne; exact hiJ (hx (mem_supportSet_iff.mpr hne))
    have hxw : i ∈ supportSet (x + w k) := by
      rw [mem_supportSet_iff, PiLp.add_apply, hxi, zero_add]; exact hi.2
    exact hiJ (hk hxw)
  · refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ≥0)) (c := id)
      (nhdsWithin_mono 0
        (fun (_ : ℝ≥0) (ht : 0 < _) ↦ ne_of_gt ht : Ioi (0 : ℝ≥0) ⊆ {(0 : ℝ≥0)}ᶜ)) ?_
    refine Eventually.of_forall fun t ↦ ?_
    rw [mem_subspaceOfSupport_iff] at hx hd ⊢
    intro i hi
    rw [mem_supportSet_iff, PiLp.add_apply, PiLp.smul_apply] at hi
    by_cases hxi : x i = 0
    · rw [hxi, zero_add, NNReal.smul_def, smul_eq_mul, mul_ne_zero_iff] at hi
      exact hd (mem_supportSet_iff.mpr hi.2)
    · exact hx (mem_supportSet_iff.mpr hxi)

/-- Bouligand tangent cone to the sparsity set $S(n, s)$ at $x^* \in \mathbb{R}^n$:
$T_S(x^*) = \bigcup_{J \in \mathcal{J}(x^*)} S_J$ (`main.tex:555-560`). -/
theorem tangentConeAt_sparseSet_eq_iUnion {n s : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) :
    tangentConeAt ℝ≥0 (sparseSet n s) xStar =
      ⋃ J ∈ superSupportFamily s xStar, subspaceOfSupport J := by
  refine Subset.antisymm (fun d hd ↦ ?_) (fun d hd ↦ ?_)
  · rw [sparseSet_eq_iUnion_subspaceOfSupport] at hd
    obtain ⟨J, hJ_idx, hdJ⟩ := Set.mem_iUnion₂.mp
      (tangentConeAt_biUnion_finset_subset (sparseIndexFamily n s) subspaceOfSupport xStar hd)
    have hxJ : xStar ∈ subspaceOfSupport J := by
      rw [← (isClosed_subspaceOfSupport J).closure_eq]
      exact mem_closure_of_nonempty_tangentConeAt ⟨d, hdJ⟩
    have hJ_sup : J ∈ superSupportFamily s xStar :=
      mem_superSupportFamily_iff.mpr
        ⟨mem_subspaceOfSupport_iff.mp hxJ, mem_sparseIndexFamily_iff.mp hJ_idx⟩
    rw [tangentConeAt_subspaceOfSupport hxJ] at hdJ
    exact Set.mem_iUnion₂.mpr ⟨J, hJ_sup, hdJ⟩
  · obtain ⟨J, hJ_sup, hdJ⟩ := Set.mem_iUnion₂.mp hd
    obtain ⟨hxJ, hJcard⟩ := mem_superSupportFamily_iff.mp hJ_sup
    have hsub : subspaceOfSupport J ⊆ sparseSet n s := fun y hy ↦ by
      rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
      exact (Finset.card_le_card (mem_subspaceOfSupport_iff.mp hy)).trans hJcard
    have hd_tan : d ∈ tangentConeAt ℝ≥0 (subspaceOfSupport J) xStar := by
      rw [tangentConeAt_subspaceOfSupport (mem_subspaceOfSupport_iff.mpr hxJ)]; exact hdJ
    exact tangentConeAt_mono hsub hd_tan

private lemma superSupportFamily_eq_singleton_of_card_eq {n s : ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hcard : (supportSet xStar).card = s) :
    superSupportFamily s xStar = {supportSet xStar} := by
  ext J
  simp only [mem_superSupportFamily_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hsub, hle⟩ ↦ (Finset.eq_of_subset_of_card_le hsub (hcard ▸ hle)).symm, ?_⟩
  rintro rfl
  exact ⟨Finset.Subset.rfl, hcard.le⟩

/-- When $|\Gamma(x^*)| = s$, the Bouligand tangent cone $T_S(x^*)$ coincides with the support
subspace $S_{\Gamma(x^*)}$ (`main.tex:558`). -/
theorem tangentConeAt_sparseSet_eq_of_card_eq {n s : ℕ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hcard : (supportSet xStar).card = s) :
    tangentConeAt ℝ≥0 (sparseSet n s) xStar = subspaceOfSupport (supportSet xStar) := by
  rw [tangentConeAt_sparseSet_eq_iUnion xStar, superSupportFamily_eq_singleton_of_card_eq hcard]
  simp

/-- Fréchet normal cone $\widehat{N}_S(x^*) = S_{\overline{\Gamma(x^*)}}$ at a full-support point
$|\Gamma(x^*)| = s$ (`main.tex:562`). -/
theorem innerFrechetNormalCone_sparseSet_eq_of_card_eq {n s : ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ sparseSet n s)
    (hcard : (supportSet xStar).card = s) :
    VariationalAnalysis.innerFrechetNormalCone (sparseSet n s) xStar =
      subspaceOfSupport (supportSet xStar)ᶜ := by
  refine Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff] at hv
    rw [mem_subspaceOfSupport_iff]
    intro i hi
    have hvi : v i ≠ 0 := mem_supportSet_iff.mp hi
    rw [Finset.mem_compl, mem_supportSet_iff]
    intro hxi
    have hi_supp : i ∈ supportSet xStar := mem_supportSet_iff.mpr hxi
    have hpos_mem : EuclideanSpace.single i (1 : ℝ) ∈ tangentConeAt ℝ≥0 (sparseSet n s) xStar := by
      rw [tangentConeAt_sparseSet_eq_of_card_eq hcard, mem_subspaceOfSupport_iff]
      intro j hj
      rw [mem_supportSet_iff, EuclideanSpace.single, PiLp.single_apply] at hj
      split_ifs at hj with hji
      · exact hji ▸ hi_supp
      · exact absurd rfl hj
    have hneg_mem :
        -(EuclideanSpace.single i (1 : ℝ)) ∈ tangentConeAt ℝ≥0 (sparseSet n s) xStar := by
      rw [tangentConeAt_sparseSet_eq_of_card_eq hcard, mem_subspaceOfSupport_iff]
      intro j hj
      rw [mem_supportSet_iff, PiLp.neg_apply, neg_ne_zero, EuclideanSpace.single,
        PiLp.single_apply] at hj
      split_ifs at hj with hji
      · exact hji ▸ hi_supp
      · exact absurd rfl hj
    have h1 := VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hv
      hpos_mem
    have h2 := VariationalAnalysis.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hv
      hneg_mem
    simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right,
      RCLike.conj_to_real, one_mul, map_neg] at h1 h2
    exact hvi (by linarith)
  · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
    refine ⟨hx, fun ε hε ↦ ?_⟩
    by_cases hne : (supportSet xStar).Nonempty
    · refine ⟨(supportSet xStar).inf' hne fun i ↦ |xStar i|, ?_, fun y hy hdist ↦ ?_⟩
      · change (0 : ℝ) < (supportSet xStar).inf' hne fun i ↦ |xStar i|
        rw [Finset.lt_inf'_iff]
        exact fun i hi ↦ abs_pos.mpr (mem_supportSet_iff.mp hi)
      · have hsub : supportSet xStar ⊆ supportSet y := by
          intro i hi
          rw [mem_supportSet_iff]
          intro hyi
          have hle1 : |y i - xStar i| ≤ ‖y - xStar‖ := by
            simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - xStar) i
          have hle2 : (supportSet xStar).inf' hne (fun j ↦ |xStar j|) ≤ |xStar i| :=
            Finset.inf'_le _ hi
          rw [hyi, zero_sub, abs_neg] at hle1
          linarith
        have heq_supp : supportSet y = supportSet xStar :=
          (Finset.eq_of_subset_of_card_le hsub
            (by rw [hcard, card_supportSet_eq_l0Norm]; exact mem_sparseSet_iff.mp hy)).symm
        have hyx_mem : y - xStar ∈ subspaceOfSupport (supportSet xStar) := by
          rw [mem_subspaceOfSupport_iff]
          intro i hi
          rw [mem_supportSet_iff, PiLp.sub_apply, sub_ne_zero] at hi
          by_contra hnot
          have hyi : y i = 0 := by
            by_contra hne_y; exact hnot (heq_supp ▸ mem_supportSet_iff.mpr hne_y)
          have hxi : xStar i = 0 := by
            by_contra hne_x; exact hnot (mem_supportSet_iff.mpr hne_x)
          exact hi (hyi.trans hxi.symm)
        have hinner : ⟪v, y - xStar⟫_ℝ = 0 := by
          calc ⟪v, y - xStar⟫_ℝ
              = ⟪restrictSupport (supportSet xStar)ᶜ v,
                  restrictSupport (supportSet xStar) (y - xStar)⟫_ℝ := by
                rw [restrictSupport_eq_self_of_supportSet_subset
                      (mem_subspaceOfSupport_iff.mp hv),
                  restrictSupport_eq_self_of_supportSet_subset
                    (mem_subspaceOfSupport_iff.mp hyx_mem)]
            _ = ⟪restrictSupport (supportSet xStar) (y - xStar),
                  restrictSupport (supportSet xStar)ᶜ v⟫_ℝ := real_inner_comm _ _
            _ = 0 := inner_restrictSupport_compl_eq_zero (supportSet xStar) (y - xStar) v
        rw [hinner]
        positivity
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hs0 : s = 0 := by rw [← hcard, hne, Finset.card_empty]
      have hx0 : xStar = 0 := by
        ext i; by_contra hne_i
        have : i ∈ supportSet xStar := mem_supportSet_iff.mpr hne_i
        rw [hne] at this; exact Finset.notMem_empty i this
      refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
      have hy0 : y = 0 := by
        ext i; by_contra hne_i
        have hle : (supportSet y).card ≤ 0 := by
          rw [← hs0, card_supportSet_eq_l0Norm]; exact mem_sparseSet_iff.mp hy
        have hpos : 0 < (supportSet y).card :=
          Finset.card_pos.mpr ⟨i, mem_supportSet_iff.mpr hne_i⟩
        omega
      simp [hx0, hy0]

/-- Fréchet normal cone $\widehat{N}_S(x^*) = \{0\}$ when $|\Gamma(x^*)| < s$
(`main.tex:563`). -/
theorem innerFrechetNormalCone_sparseSet_eq_singleton_zero_of_card_lt {n s : ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ sparseSet n s)
    (hcard : (supportSet xStar).card < s) :
    VariationalAnalysis.innerFrechetNormalCone (sparseSet n s) xStar = {0} := by
  ext v
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos] at hv
    ext i
    simp only [PiLp.zero_apply]
    have hvi_abs : ∀ ε > (0 : ℝ), |v i| ≤ ε := fun ε hε ↦ by
      obtain ⟨δ, hδ, hbound⟩ := hv.2 ε hε
      have hpert_mem : ∀ t : ℝ, xStar + t • EuclideanSpace.single i (1 : ℝ) ∈ sparseSet n s :=
        fun t ↦ by
          rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
          have hsub : supportSet (xStar + t • EuclideanSpace.single i (1 : ℝ)) ⊆
              insert i (supportSet xStar) := by
            intro j hj
            rw [mem_supportSet_iff, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
              PiLp.single_apply] at hj
            rw [Finset.mem_insert, mem_supportSet_iff]
            by_cases hji : j = i
            · exact Or.inl hji
            · simp only [hji, ↓reduceIte, smul_zero, add_zero] at hj
              exact Or.inr hj
          exact (Finset.card_le_card hsub).trans
            ((Finset.card_insert_le i (supportSet xStar)).trans (by omega))
      have hsingle_norm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      have habs_half : |δ / 2| = δ / 2 := abs_of_pos (half_pos hδ)
      have h1 := hbound (xStar + (δ / 2) • EuclideanSpace.single i (1 : ℝ)) (hpert_mem _) (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, habs_half, hsingle_norm, mul_one]
        linarith)
      have h2 := hbound (xStar + (-(δ / 2)) • EuclideanSpace.single i (1 : ℝ)) (hpert_mem _) (by
        rw [add_sub_cancel_left, norm_smul, norm_neg, Real.norm_eq_abs, habs_half, hsingle_norm,
          mul_one]
        linarith)
      simp only [add_sub_cancel_left, inner_smul_right,
        EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, norm_smul, norm_neg,
        Real.norm_eq_abs, habs_half, hsingle_norm] at h1 h2
      have hpos_v : v i ≤ ε := by nlinarith
      have hneg_v : -v i ≤ ε := by nlinarith
      exact abs_le.mpr ⟨by linarith, hpos_v⟩
    by_contra hne
    have hlt := hvi_abs (|v i| / 2) (half_pos (abs_pos.mpr hne))
    linarith [abs_pos.mpr hne]
  · rw [hv]
    exact VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hx

private lemma exists_subseq_const_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, f (φ k) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have hstep : ∀ N : ℕ, ∃ m > N, f m = a := fun N ↦ by
    obtain ⟨m, hm_eq, hm_gt⟩ := (Set.infinite_coe_iff.mp ha).exists_gt N
    exact ⟨m, hm_gt, hm_eq⟩
  choose next hnext_gt hnext_eq using hstep
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
  refine ⟨a, φ, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k), fun k ↦ ?_⟩
  cases k <;> exact hnext_eq _

/-- Mordukhovich (limiting) normal cone to $S(n, s)$ at $x^* \in S(n, s)$ when $s \le n$:
$N_S(x^*) = \bigcup_{J \in \mathcal{J}_{\max}(x^*)} S_{\overline{J}}$ (`main.tex:564-568`,
requiring $|J| = s$ so $S_{\overline{J}}$ lies in the limiting normal cone). -/
theorem innerLimitingNormalCone_sparseSet_eq_iUnion {n s : ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hs : s ≤ n) (hx : xStar ∈ sparseSet n s) :
    VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar =
      ⋃ J ∈ maximalSuperSupportFamily s xStar, subspaceOfSupport Jᶜ := by
  classical
  refine Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq] at hv
    obtain ⟨u, w, hu_in, hu_lim, hw_lim, hw_mem⟩ := hv
    obtain ⟨J₀, φ, hφ_mono, hφ_supp⟩ := exists_subseq_const_of_finite (fun k ↦ supportSet (u k))
    have hx_sub_J₀ : supportSet xStar ⊆ J₀ := by
      intro i hi
      have hxi : xStar i ≠ 0 := mem_supportSet_iff.mp hi
      have hev : ∀ᶠ k in atTop, u (φ k) i ≠ 0 :=
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).continuousAt.tendsto.comp
          (hu_lim.comp hφ_mono.tendsto_atTop)).eventually (isOpen_ne.mem_nhds hxi)
      obtain ⟨k, hk⟩ := hev.exists
      rw [← hφ_supp k]; exact mem_supportSet_iff.mpr hk
    have hJ₀_card : J₀.card ≤ s := by
      rw [← hφ_supp 0, card_supportSet_eq_l0Norm]; exact mem_sparseSet_iff.mp (hu_in (φ 0))
    by_cases hcard_eq : J₀.card = s
    · have hwφ_sub : ∀ k, w (φ k) ∈ subspaceOfSupport J₀ᶜ := fun k ↦ by
        have hsupp_card : (supportSet (u (φ k))).card = s := by rw [hφ_supp k, hcard_eq]
        have hwk := hw_mem (φ k)
        rw [innerFrechetNormalCone_sparseSet_eq_of_card_eq (hu_in (φ k)) hsupp_card,
          hφ_supp k] at hwk
        exact hwk
      have hv_J₀ : v ∈ subspaceOfSupport J₀ᶜ :=
        (isClosed_subspaceOfSupport J₀ᶜ).mem_of_tendsto (hw_lim.comp hφ_mono.tendsto_atTop)
          (Eventually.of_forall hwφ_sub)
      exact Set.mem_iUnion₂.mpr ⟨J₀, mem_maximalSuperSupportFamily_iff.mpr ⟨hx_sub_J₀, hcard_eq⟩,
        hv_J₀⟩
    · have hcard_lt : J₀.card < s := lt_of_le_of_ne hJ₀_card hcard_eq
      have hwφ_zero : ∀ k, w (φ k) = 0 := fun k ↦ by
        have hsupp_lt : (supportSet (u (φ k))).card < s := by rw [hφ_supp k]; exact hcard_lt
        have hwk := hw_mem (φ k)
        rw [innerFrechetNormalCone_sparseSet_eq_singleton_zero_of_card_lt (hu_in (φ k))
          hsupp_lt, Set.mem_singleton_iff] at hwk
        exact hwk
      have hv0 : v = 0 := tendsto_nhds_unique (hw_lim.comp hφ_mono.tendsto_atTop)
        (tendsto_const_nhds.congr fun k ↦ (hwφ_zero k).symm)
      obtain ⟨J', hxJ', hJ'card⟩ := exists_superset_finset_card_eq hs
        (by rw [card_supportSet_eq_l0Norm]; exact mem_sparseSet_iff.mp hx)
      have hv_J' : v ∈ subspaceOfSupport J'ᶜ := by
        rw [hv0, mem_subspaceOfSupport_iff]
        intro i hi
        simp at hi
      exact Set.mem_iUnion₂.mpr ⟨J', mem_maximalSuperSupportFamily_iff.mpr ⟨hxJ', hJ'card⟩,
        hv_J'⟩
  · obtain ⟨J', hJ'_mem, hvJ'⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨hxJ', hJ'card⟩ := mem_maximalSuperSupportFamily_iff.mp hJ'_mem
    let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
      WithLp.toLp 2 fun i ↦ if i ∈ J' then (if xStar i = 0 then (1 : ℝ) / (k + 1) else xStar i)
        else 0
    have hu_supp : ∀ k, supportSet (u k) = J' := fun k ↦ by
      ext i
      simp only [mem_supportSet_iff, u]
      split_ifs with hi hx0
      · simp only [one_div, hi, iff_true]; positivity
      · simp [hx0, hi]
      · simp [hi]
    have hu_in : ∀ k, u k ∈ sparseSet n s := fun k ↦ by
      rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm, hu_supp k, hJ'card]
    have hv_frechet :
        ∀ k, v ∈ VariationalAnalysis.innerFrechetNormalCone (sparseSet n s) (u k) := fun k ↦ by
      rw [innerFrechetNormalCone_sparseSet_eq_of_card_eq (hu_in k) (by rw [hu_supp k, hJ'card]),
        hu_supp k]
      exact hvJ'
    have hu_lim : Tendsto u atTop (𝓝 xStar) := by
      have hofLp : Tendsto (fun k ↦ (u k).ofLp) atTop (𝓝 xStar.ofLp) := by
        rw [tendsto_pi_nhds]
        intro i
        simp only [u]
        split_ifs with hi hx0
        · rw [hx0]; exact tendsto_one_div_add_atTop_nhds_zero_nat
        · exact tendsto_const_nhds
        · have hxi0 : xStar i = 0 := by
            by_contra hne; exact hi (hxJ' (mem_supportSet_iff.mpr hne))
          rw [hxi0]; exact tendsto_const_nhds
      simpa [Function.comp_def] using
        ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).tendsto xStar.ofLp).comp hofLp
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
    exact ⟨u, fun _ ↦ v, hu_in, hu_lim, tendsto_const_nhds, hv_frechet⟩

/-- When $|\Gamma(x^*)| = s$, the Mordukhovich normal cone $N_S(x^*)$ coincides with
$S_{\overline{\Gamma(x^*)}}$ (`main.tex:565`). -/
theorem innerLimitingNormalCone_sparseSet_eq_of_card_eq {n s : ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ sparseSet n s)
    (hcard : (supportSet xStar).card = s) :
    VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar =
      subspaceOfSupport (supportSet xStar)ᶜ := by
  classical
  have hs : s ≤ n := by rw [← hcard]; simpa using (supportSet xStar).card_le_univ
  rw [innerLimitingNormalCone_sparseSet_eq_iUnion hs hx]
  have hfilt : maximalSuperSupportFamily s xStar = {supportSet xStar} := by
    ext J
    simp only [mem_maximalSuperSupportFamily_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hsub, hle⟩ ↦ (Finset.eq_of_subset_of_card_le hsub (hcard ▸ hle.le)).symm, ?_⟩
    rintro rfl
    exact ⟨Finset.Subset.rfl, hcard⟩
  rw [hfilt]
  simp

/-- Sequential closure property of the limiting normal cone of $S(n, s)$ (`main.tex:742`, `761`):
if $x^k \in S(n, s)$ converges to $x^*$ and $w^k \in \widehat{N}_S(x^k)$ converges to $w^*$, then
$x^* \in S(n, s)$ and $w^* \in N_S(x^*)$. -/
theorem tendsto_mem_innerLimitingNormalCone_sparseSet {n s : ℕ}
    {seq : ℕ → EuclideanSpace ℝ (Fin n)} (hseq_mem : ∀ k, seq k ∈ sparseSet n s)
    {xStar : EuclideanSpace ℝ (Fin n)} (hseq_tendsto : Tendsto seq atTop (𝓝 xStar))
    {w : ℕ → EuclideanSpace ℝ (Fin n)}
    (hw_mem : ∀ k, w k ∈ VariationalAnalysis.innerFrechetNormalCone (sparseSet n s) (seq k))
    {wStar : EuclideanSpace ℝ (Fin n)} (hw_tendsto : Tendsto w atTop (𝓝 wStar)) :
    xStar ∈ sparseSet n s ∧
      wStar ∈ VariationalAnalysis.innerLimitingNormalCone (sparseSet n s) xStar := by
  refine ⟨(isClosed_sparseSet n s).mem_of_tendsto hseq_tendsto (Eventually.of_forall hseq_mem), ?_⟩
  exact VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.mpr
    ⟨seq, w, hseq_mem, hseq_tendsto, hw_tendsto, hw_mem⟩

end SparseSetCones

end Papers.arxiv_2605_16687
