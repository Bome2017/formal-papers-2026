module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kąkol, "Normal sequences without
   strongly normal subsequences", arXiv:2609.17432, https://arxiv.org/abs/2609.17432. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17432.Construction

/-!
# Normal Sequences Without Strongly Normal Subsequences on Large $\ell_1(\Gamma)^*$

Formalization of Theorem A of Jerzy Kąkol,
*"Normal sequences without strongly normal subsequences"*, extending the sequence $(y_n^*)$ from
$\ell_1([\mathbb{N}]^\infty)^*$ by zero to $\ell_1(\Gamma)^*$ for every set $\Gamma$ with
$|\Gamma| \ge \mathfrak{c}$ and deducing the failure of property $\mathsf{P}_\kappa$ for all
$\kappa \ge \mathfrak{c}$.

## Main declarations

- `Papers.arxiv_2609_17432.restrictLpOne`: coordinate restriction
  $\ell_1(\beta) \toL[\mathbb{K}] \ell_1(\alpha)$ along an injection
  $\iota : \alpha \hookrightarrow \beta$.
- `Papers.arxiv_2609_17432.extendDualByZero`: linear isometric extension by zero
  $\ell_1(\alpha)^* \to_{\mathrm{li}} \ell_1(\beta)^*$.
- `Papers.arxiv_2609_17432.exists_weaklyNull_normalSequence_no_stronglyNormal_subseq`: Theorem A,
  constructing a normalized weakly null sequence in $\ell_1(\Gamma)^*$ with no strongly normal
  subsequence whenever $|\Gamma| \ge \mathfrak{c}$.
- `Papers.arxiv_2609_17432.not_hasStronglyNormalSubseqProp_of_continuum_le`: failure of
  $\mathsf{P}_\kappa$ for all $\kappa \ge \mathfrak{c}$.
- `Papers.arxiv_2609_17432.not_forall_normalSequence_has_stronglyNormal_subseq`: negative answer
  under standard Lean axioms to Śliwa's unrestricted subsequence question.

## Source correspondence

- `Kakol_normal_sequences_revised.tex`:
  - Section 1, lines 98–103
  - Section 2, lines 191–225 ( proof)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17432

open Cardinal Filter Topology
open scoped ENNReal

section TheoremA

universe u v

private lemma memℓp_comp_embedding_one {𝕜 : Type*} [RCLike 𝕜] {α : Type u} {β : Type v}
    (ι : α ↪ β) (x : lp (fun _ : β ↦ 𝕜) 1) :
    Memℓp (fun a : α ↦ x (ι a)) 1 := by
  refine memℓp_gen ?_
  have hx : Summable (fun b : β ↦ ‖x b‖) := (lp.hasSum_norm_one x).summable
  have hcomp : Summable (fun a : α ↦ ‖x (ι a)‖) := hx.comp_injective ι.injective
  exact hcomp.congr fun a ↦ by rw [ENNReal.toReal_one, Real.rpow_one]

/-- Coordinate restriction $\ell_1(\beta) \toL[\mathbb{K}] \ell_1(\alpha)$ along an injection
$\iota : \alpha \hookrightarrow \beta$. -/
noncomputable def restrictLpOne (𝕜 : Type*) [RCLike 𝕜] {α : Type u} {β : Type v}
    (ι : α ↪ β) :
    lp (fun _ : β ↦ 𝕜) 1 →L[𝕜] lp (fun _ : α ↦ 𝕜) 1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun a ↦ x (ι a), memℓp_comp_embedding_one ι x⟩
      map_add' := fun x z ↦ by
        apply lp.ext
        funext a
        rfl
      map_smul' := fun c x ↦ by
        apply lp.ext
        funext a
        rfl }
    1
    fun x ↦ by
      rw [one_mul, ← (lp.hasSum_norm_one x).tsum_eq]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hx : Summable (fun b : β ↦ ‖x b‖) := (lp.hasSum_norm_one x).summable
      have hres : ‖(⟨fun a ↦ x (ι a), memℓp_comp_embedding_one ι x⟩ :
          lp (fun _ : α ↦ 𝕜) 1)‖ = ∑' a : α, ‖x (ι a)‖ :=
        (lp.hasSum_norm_one _).tsum_eq.symm
      rw [hres]
      exact (hx.comp_injective ι.injective).tsum_le_tsum_of_inj ι ι.injective
        (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) hx

/-- Coordinate evaluation of `restrictLpOne 𝕜 ι x`. -/
@[simp]
theorem restrictLpOne_apply (𝕜 : Type*) [RCLike 𝕜] {α : Type u} {β : Type v}
    (ι : α ↪ β) (x : lp (fun _ : β ↦ 𝕜) 1) (a : α) :
    restrictLpOne 𝕜 ι x a = x (ι a) := by
  dsimp only [restrictLpOne, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Restriction of the basis vector $e_{\iota(a)} \in \ell_1(\beta)$ equals
$e_a \in \ell_1(\alpha)$. -/
theorem restrictLpOne_single_apply (𝕜 : Type*) [RCLike 𝕜] {α : Type u} {β : Type v}
    [DecidableEq α] [DecidableEq β] (ι : α ↪ β) (a : α) :
    restrictLpOne 𝕜 ι (lp.single 1 (ι a) (1 : 𝕜)) = lp.single 1 a (1 : 𝕜) := by
  apply lp.ext
  funext a'
  rw [restrictLpOne_apply]
  by_cases ha : a' = a
  · subst ha
    simp
  · have hne : ι a' ≠ ι a := fun h ↦ ha (ι.injective h)
    rw [lp.single_apply_ne (E := fun _ : β ↦ 𝕜) 1 (ι a) (1 : 𝕜) hne,
      lp.single_apply_ne (E := fun _ : α ↦ 𝕜) 1 a (1 : 𝕜) ha]

/-- Restriction of $e_b \in \ell_1(\beta)$ vanishes when $b \notin \mathrm{range}(\iota)$. -/
theorem restrictLpOne_single_notMem (𝕜 : Type*) [RCLike 𝕜] {α : Type u} {β : Type v}
    [DecidableEq β] (ι : α ↪ β) {b : β} (hb : b ∉ Set.range ι) :
    restrictLpOne 𝕜 ι (lp.single 1 b (1 : 𝕜)) = 0 := by
  apply lp.ext
  funext a
  rw [restrictLpOne_apply]
  have hne : ι a ≠ b := fun h ↦ hb ⟨a, h⟩
  exact lp.single_apply_ne (E := fun _ : β ↦ 𝕜) 1 b (1 : 𝕜) hne

/-- Extension by zero of dual functionals $\ell_1(\alpha)^* \to_{\mathrm{li}} \ell_1(\beta)^*$
along an injection $\iota : \alpha \hookrightarrow \beta$. -/
noncomputable def extendDualByZero (𝕜 : Type*) [RCLike 𝕜] {α : Type u} {β : Type v}
    (ι : α ↪ β) :
    StrongDual 𝕜 (lp (fun _ : α ↦ 𝕜) 1) →ₗᵢ[𝕜] StrongDual 𝕜 (lp (fun _ : β ↦ 𝕜) 1) where
  toFun f := f.comp (restrictLpOne 𝕜 ι)
  map_add' f g := by
    ext x
    rfl
  map_smul' c f := by
    ext x
    rfl
  norm_map' f := by
    classical
    by_cases hα : Nonempty α
    · have hβ : Nonempty β := ⟨ι hα.some⟩
      rw [ContinuousLinearMap.norm_eq_ciSup_norm_lp_single,
        ContinuousLinearMap.norm_eq_ciSup_norm_lp_single]
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun b ↦ ?_
        by_cases hb : b ∈ Set.range ι
        · obtain ⟨a, rfl⟩ := hb
          change ‖f (restrictLpOne 𝕜 ι (lp.single 1 (ι a) 1))‖ ≤ _
          rw [restrictLpOne_single_apply]
          exact le_ciSup ⟨‖f‖, by
            rintro _ ⟨a', rfl⟩
            exact ContinuousLinearMap.norm_apply_lp_single_le f a'⟩ a
        · change ‖f (restrictLpOne 𝕜 ι (lp.single 1 b 1))‖ ≤ _
          rw [restrictLpOne_single_notMem 𝕜 ι hb, map_zero, norm_zero]
          exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
      · refine ciSup_le fun a ↦ ?_
        have heq : ‖f (lp.single 1 a 1)‖ =
            ‖(f.comp (restrictLpOne 𝕜 ι)) (lp.single 1 (ι a) 1)‖ := by
          rw [ContinuousLinearMap.comp_apply, restrictLpOne_single_apply]
        rw [heq]
        exact le_ciSup ⟨‖f.comp (restrictLpOne 𝕜 ι)‖, by
          rintro _ ⟨b, rfl⟩
          exact ContinuousLinearMap.norm_apply_lp_single_le _ b⟩ (ι a)
    · have hempty : IsEmpty α := not_nonempty_iff.mp hα
      have hf0 : f = 0 := by
        ext x
        have hx0 : x = 0 := by
          apply lp.ext
          funext a
          exact hempty.elim a
        rw [hx0, map_zero, zero_apply]
      subst hf0
      simp

/-- Evaluation of `extendDualByZero 𝕜 ι f` on `x`. -/
@[simp]
theorem extendDualByZero_apply (𝕜 : Type*) [RCLike 𝕜] {α : Type u} {β : Type v}
    (ι : α ↪ β) (f : StrongDual 𝕜 (lp (fun _ : α ↦ 𝕜) 1))
    (x : lp (fun _ : β ↦ 𝕜) 1) :
    extendDualByZero 𝕜 ι f x = f (restrictLpOne 𝕜 ι x) := by
  dsimp only [extendDualByZero, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ContinuousLinearMap.comp_apply]

private noncomputable def extendedConstructionSeq (𝕜 : Type*) [RCLike 𝕜] {Γ : Type u}
    (ι : InfNatSubsets ↪ Γ) (n : ℕ) :
    StrongDual 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1) :=
  extendDualByZero 𝕜 ι (constructionSeq 𝕜 n)

private lemma extendedConstructionSeq_apply (𝕜 : Type*) [RCLike 𝕜] {Γ : Type u}
    (ι : InfNatSubsets ↪ Γ) (n : ℕ) (x : lp (fun _ : Γ ↦ 𝕜) 1) :
    extendedConstructionSeq 𝕜 ι n x = constructionSeq 𝕜 n (restrictLpOne 𝕜 ι x) :=
  rfl

/-- **Theorem A**: for every set $\Gamma$ with $|\Gamma| \ge \mathfrak{c}$,
$\ell_1(\Gamma)^*$ contains a normalized weakly null sequence with no strongly normal
subsequence. -/
theorem exists_weaklyNull_normalSequence_no_stronglyNormal_subseq
    (𝕜 : Type*) [RCLike 𝕜] (Γ : Type u) (hΓ : Cardinal.continuum.{u} ≤ #Γ) :
    ∃ y : ℕ → StrongDual 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1),
      (∀ n : ℕ, ‖y n‖ = 1) ∧
        Tendsto (fun n : ℕ ↦ toWeakSpace 𝕜 (StrongDual 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1)) (y n))
          atTop (𝓝 0) ∧
        IsNormalSequence y ∧
        ∀ φ : ℕ → ℕ, StrictMono φ → ¬ IsStronglyNormalSequence (y ∘ φ) := by
  classical
  have hlift : Cardinal.lift.{u, 0} #InfNatSubsets ≤ Cardinal.lift.{0, u} #Γ := by
    have h1 : Cardinal.lift.{0, u} Cardinal.continuum.{u} ≤ Cardinal.lift.{0, u} #Γ :=
      Cardinal.lift_le.mpr hΓ
    rw [Cardinal.lift_continuum] at h1
    rw [mk_infNatSubsets, Cardinal.lift_continuum]
    exact h1
  obtain ⟨ι⟩ := Cardinal.lift_mk_le'.mp hlift
  have hnorm : ∀ n : ℕ, ‖extendedConstructionSeq 𝕜 ι n‖ = 1 := fun n ↦ by
    rw [extendedConstructionSeq, LinearIsometry.norm_map, norm_constructionSeq]
  have hweak : Tendsto
      (fun n : ℕ ↦ toWeakSpace 𝕜 (StrongDual 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1))
        (extendedConstructionSeq 𝕜 ι n))
      atTop (𝓝 0) := by
    have h0 : WeakSpace.map (extendDualByZero 𝕜 ι).toContinuousLinearMap 0 = 0 := map_zero _
    have hcont := ((WeakSpace.map (extendDualByZero 𝕜 ι).toContinuousLinearMap).continuous.tendsto
      0).comp (tendsto_toWeakSpace_constructionSeq_zero 𝕜)
    rw [h0] at hcont
    exact hcont
  have hnormal : IsNormalSequence (extendedConstructionSeq 𝕜 ι) :=
    isNormalSequence_of_tendsto_toWeakSpace_zero hnorm hweak
  have hdist : ∀ B : InfNatSubsets,
      Metric.infDist (lp.single 1 (ι B) (1 : 𝕜))
        (subseqSummabilityDomain (extendedConstructionSeq 𝕜 ι) B :
          Set (lp (fun _ : Γ ↦ 𝕜) 1)) = 1 := by
    intro B
    let v : ℕ → StrongDual 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1) := fun m ↦
      extendDualByZero 𝕜 ι
        ((1 / (harmonicPartial (m + 1) : 𝕜)) • constructionPartialSum 𝕜 B (m + 1))
    refine infDist_eq_one_of_norm_functional_tendsto ?_ _ v ?_ ?_ ?_
    · simp [lp.norm_single]
    · intro m
      have hpos : 0 < harmonicPartial (m + 1) := harmonicPartial_succ_pos m
      dsimp only [v]
      rw [LinearIsometry.norm_map, norm_smul, norm_div, norm_one, RCLike.norm_ofReal,
        abs_of_pos hpos, norm_constructionPartialSum]
      exact le_of_eq (one_div_mul_cancel (ne_of_gt hpos))
    · have hconst : (fun m : ℕ ↦ ‖v m (lp.single 1 (ι B) (1 : 𝕜))‖) = fun _ ↦ (1 : ℝ) := by
        ext m
        have hpos : 0 < harmonicPartial (m + 1) := harmonicPartial_succ_pos m
        have hne : (harmonicPartial (m + 1) : 𝕜) ≠ 0 :=
          RCLike.ofReal_ne_zero.mpr (ne_of_gt hpos)
        change ‖((1 / (harmonicPartial (m + 1) : 𝕜)) • constructionPartialSum 𝕜 B (m + 1))
          (restrictLpOne 𝕜 ι (lp.single 1 (ι B) (1 : 𝕜)))‖ = 1
        rw [restrictLpOne_single_apply, smul_apply, constructionPartialSum_apply_single_self,
          smul_eq_mul, one_div_mul_cancel hne, norm_one]
      rw [hconst]
      exact tendsto_const_nhds
    · intro x hx
      have hx_res : Summable (fun j ↦ ‖constructionSeq 𝕜 (Nat.nth (· ∈ B.1) j)
          (restrictLpOne 𝕜 ι x)‖) := by
        have hx' : Summable (fun j ↦ ‖extendedConstructionSeq 𝕜 ι (Nat.nth (· ∈ B.1) j) x‖) := hx
        exact hx'.congr fun j ↦ by rw [extendedConstructionSeq_apply]
      let M : ℝ := ∑' j : ℕ, ‖constructionSeq 𝕜 (Nat.nth (· ∈ B.1) j) (restrictLpOne 𝕜 ι x)‖
      have hlim : Tendsto (fun m : ℕ ↦ M / harmonicPartial (m + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_harmonicPartial_atTop.comp (tendsto_add_atTop_nat 1))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim
      have hpos : 0 < harmonicPartial (m + 1) := harmonicPartial_succ_pos m
      change ‖((1 / (harmonicPartial (m + 1) : 𝕜)) • constructionPartialSum 𝕜 B (m + 1))
        (restrictLpOne 𝕜 ι x)‖ ≤ M / harmonicPartial (m + 1)
      rw [smul_apply, smul_eq_mul, norm_mul, norm_div, norm_one, RCLike.norm_ofReal,
        abs_of_pos hpos, one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hpos)
      calc
        ‖constructionPartialSum 𝕜 B (m + 1) (restrictLpOne 𝕜 ι x)‖
            ≤ ∑ j ∈ Finset.range (m + 1),
                ‖constructionSeq 𝕜 (Nat.nth (· ∈ B.1) j) (restrictLpOne 𝕜 ι x)‖ := by
          rw [constructionPartialSum_apply]
          exact norm_sum_le _ _
        _ ≤ M := hx_res.sum_le_tsum (Finset.range (m + 1)) (fun _ _ ↦ norm_nonneg _)
  have hnot_dense : ∀ B : InfNatSubsets,
      ¬ Dense (subseqSummabilityDomain (extendedConstructionSeq 𝕜 ι) B :
        Set (lp (fun _ : Γ ↦ 𝕜) 1)) := by
    intro B hdense
    have h0 := Metric.infDist_zero_of_mem (hdense (lp.single 1 (ι B) (1 : 𝕜)))
    rw [Metric.infDist_closure, hdist B] at h0
    norm_num at h0
  exact ⟨extendedConstructionSeq 𝕜 ι, hnorm, hweak, hnormal,
    fun φ hφ ↦ not_isStronglyNormalSequence_subseq_of_forall_not_dense hnot_dense hφ⟩

/-- For every cardinal $\kappa \ge \mathfrak{c}$, property $\mathsf{P}_\kappa$ fails. -/
theorem not_hasStronglyNormalSubseqProp_of_continuum_le (𝕜 : Type*) [RCLike 𝕜]
    {κ : Cardinal.{u}} (hκ : Cardinal.continuum.{u} ≤ κ) :
    ¬ HasStronglyNormalSubseqProp.{u} 𝕜 κ := by
  intro hP
  obtain ⟨y, _, _, hnormal, hno⟩ :=
    exists_weaklyNull_normalSequence_no_stronglyNormal_subseq 𝕜 κ.out
      (by simpa [Cardinal.mk_out] using hκ)
  obtain ⟨φ, hφ, hsn⟩ := hP κ.out (Cardinal.mk_out κ) y hnormal
  exact hno φ hφ hsn

/-- Negative answer under standard Lean axioms to Śliwa's unrestricted subsequence question: there
  exists a Banach
space (namely $\ell_1([\mathbb{N}]^\infty)$) and a normal sequence in its dual having no strongly
normal subsequence. -/
theorem not_forall_normalSequence_has_stronglyNormal_subseq (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (Γ : Type) (y : ℕ → StrongDual 𝕜 (lp (fun _ : Γ ↦ 𝕜) 1)),
      IsNormalSequence y ∧ ∀ φ : ℕ → ℕ, StrictMono φ → ¬ IsStronglyNormalSequence (y ∘ φ) := by
  obtain ⟨y, _, _, hnormal, hno⟩ :=
    exists_weaklyNull_normalSequence_no_stronglyNormal_subseq 𝕜 InfNatSubsets
      (le_of_eq mk_infNatSubsets.symm)
  exact ⟨InfNatSubsets, y, hnormal, hno⟩

end TheoremA

end Papers.arxiv_2609_17432

end
