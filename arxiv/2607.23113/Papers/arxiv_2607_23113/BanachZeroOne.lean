module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_2607_23113.Defs

import PaperLib.Topology.Baire.Pettis
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Rat.Denumerable
import Mathlib.NumberTheory.Real.Irrational

/-!
# Topological Zero-One Laws for Single-Set Translation Stabilizers in Banach Spaces

Single-set category zero-one laws, counterexamples, and one-dimensional sequential and rational
linear-independence characterizations for Marek Balcerzak and Paolo Leonetti, *Linear relations
modulo meager sets* (`arXiv:2607.23113`, `main8.tex`, Sections 2.1
and 4), formalized under standard Lean axioms.

For a Baire-measurable subset $A$ of a real normed space $X$ that is a Baire space (and in
particular of any real Banach space), we show that $A$ is meager or comeager if and only if its
translation stabilizer modulo meager sets $\mathcal{D}(A) = \{x \in X : A + \{x\} =_b A\}$ equals
$X$, if and only if $\mathcal{D}(A)$ is somewhere dense; consequently $\mathcal{D}(A)$ is either
equal to $X$ or nowhere dense. When $\dim_{\mathbb{R}} X = 1$ (and on $\mathbb{R}$), we extend this
to a six-way equivalence involving $0 \in \mathcal{D}(A)'$, $\mathcal{D}(A)' \neq \emptyset$, and
non-cyclicity $\mathcal{D}(A) \neq \mathbb{Z} x$, deduce six sequential equivalences and the
isolated-zero dichotomy on $\mathbb{R}$, prove the $\mathbb{Q}$-linear-independence corollary, and
establish sharpness counterexamples on the Cantor group $(\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ and
on Euclidean spaces $\mathbb{R}^d$ for $d \ge 2$.

## Main declarations

- **Normed Baire-space & Banach-space zero-one laws**:
  - `TopologicalSpace.isMeagre_or_mem_residual_iff_residualEq_empty_or_univ`,
    `TopologicalSpace.meagreStabilizer_normed_baire_tfae`,
    `TopologicalSpace.meagreStabilizer_eq_univ_or_isNowhereDense_of_baireSpace`,
    `TopologicalSpace.meagreStabilizer_banach_tfae`,
    `TopologicalSpace.meagreStabilizer_eq_univ_or_isNowhereDense`.
- **One-dimensional Banach spaces & $\mathbb{R}$**:
  - `TopologicalSpace.exists_meagreStabilizer_eq_range_zsmul_of_not_isMeagre`,
    `TopologicalSpace.meagreStabilizer_real_six_tfae`,
    `TopologicalSpace.meagreStabilizer_real_tfae`,
    `TopologicalSpace.meagreStabilizer_one_dim_tfae`.
- **Sharpness counterexamples on $(\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ and $\mathbb{R}^d$**:
  - `TopologicalSpace.cantorZeroCylinder`, `TopologicalSpace.cantorZeroCylinder_def`,
    `TopologicalSpace.mem_cantorZeroCylinder_iff`,
    `TopologicalSpace.isOpen_cantorZeroCylinder`,
    `TopologicalSpace.baireMeasurableSet_cantorZeroCylinder`,
    `TopologicalSpace.not_isMeagre_cantorZeroCylinder`,
    `TopologicalSpace.not_isMeagre_compl_cantorZeroCylinder`,
    `TopologicalSpace.meagreStabilizer_cantorZeroCylinder`,
    `TopologicalSpace.cantorZeroCylinder_counterexample`.
  - `TopologicalSpace.euclideanSlab`, `TopologicalSpace.euclideanSlab_def`,
    `TopologicalSpace.mem_euclideanSlab_iff`,
    `TopologicalSpace.isOpen_euclideanSlab`,
    `TopologicalSpace.baireMeasurableSet_euclideanSlab`,
    `TopologicalSpace.meagreStabilizer_euclideanSlab`,
    `TopologicalSpace.euclideanSlab_counterexample`.
- **Sequential zero-one characterizations & $\mathbb{Q}$-linear independence on $\mathbb{R}$**:
  - `TopologicalSpace.distinctPairDistInf`, `TopologicalSpace.distinctPairDistInf_def`,
    `TopologicalSpace.distinctPairDistInf_nonneg`,
    `TopologicalSpace.distinctPairDistInf_natCast`,
    `TopologicalSpace.meagreStabilizer_real_seq_tfae`,
    `TopologicalSpace.meagreStabilizer_eq_univ_or_isolated_zero`,
    `TopologicalSpace.meagreStabilizer_eq_univ_or_exists_nhds_inter_eq_singleton_zero`.
  - `TopologicalSpace.residualEq_empty_or_univ_of_mem_meagreStabilizer_of_linearIndependent_rat`,
    `TopologicalSpace.residualEq_empty_or_univ_of_linearIndependent_rat`,
    `TopologicalSpace.residualEq_empty_or_univ_of_linearIndepOn_rat`,
    `TopologicalSpace.linearIndependent_rat_one_sqrt_two`.

## Source correspondence

Coverage of `main8.tex`:
- Section 2.1 (`\label{sec:mainresults}`, `lines 178–276`) and Section 4 (`\label{sec:proofs}`,
  `lines 1088–1336`):
  - Remark 4.1 (`\label{rmk:noncomplete}`, `lines 1242–1248`):
    `TopologicalSpace.isMeagre_or_mem_residual_iff_residualEq_empty_or_univ`,
    `TopologicalSpace.meagreStabilizer_normed_baire_tfae`,
    `TopologicalSpace.meagreStabilizer_eq_univ_or_isNowhereDense_of_baireSpace`.
  - Theorem 2.1, first part (`\label{thm:maincategorycaseone}`, `lines 180–191, 1089–1215`):
    `TopologicalSpace.meagreStabilizer_banach_tfae`,
    `TopologicalSpace.meagreStabilizer_eq_univ_or_isNowhereDense`.
  - Theorem 2.1, one-dimensional part (`\label{thm:maincategorycaseone}`,
    `lines 192–200, 1219–1238`):
    `TopologicalSpace.exists_meagreStabilizer_eq_range_zsmul_of_not_isMeagre`,
    `TopologicalSpace.meagreStabilizer_real_six_tfae`,
    `TopologicalSpace.meagreStabilizer_real_tfae`,
    `TopologicalSpace.meagreStabilizer_one_dim_tfae`.
  - Remark 2.2 (`\label{rmk:notalltopgroups}`, `lines 204–206`):
    `TopologicalSpace.cantorZeroCylinder`, `TopologicalSpace.cantorZeroCylinder_def`,
    `TopologicalSpace.mem_cantorZeroCylinder_iff`,
    `TopologicalSpace.isOpen_cantorZeroCylinder`,
    `TopologicalSpace.baireMeasurableSet_cantorZeroCylinder`,
    `TopologicalSpace.not_isMeagre_cantorZeroCylinder`,
    `TopologicalSpace.not_isMeagre_compl_cantorZeroCylinder`,
    `TopologicalSpace.meagreStabilizer_cantorZeroCylinder`,
    `TopologicalSpace.cantorZeroCylinder_counterexample`.
  - Remark 2.3 (`\label{rmk:notdimensiongreaterone}`, `lines 208–210`):
    `TopologicalSpace.euclideanSlab`, `TopologicalSpace.euclideanSlab_def`,
    `TopologicalSpace.mem_euclideanSlab_iff`,
    `TopologicalSpace.isOpen_euclideanSlab`,
    `TopologicalSpace.baireMeasurableSet_euclideanSlab`,
    `TopologicalSpace.meagreStabilizer_euclideanSlab`,
    `TopologicalSpace.euclideanSlab_counterexample`.
  - Corollary 2.4 (`\label{cor:onedimensional}`, `lines 217–250, 1266–1318`):
    `TopologicalSpace.distinctPairDistInf`, `TopologicalSpace.distinctPairDistInf_def`,
    `TopologicalSpace.distinctPairDistInf_nonneg`,
    `TopologicalSpace.distinctPairDistInf_natCast`,
    `TopologicalSpace.meagreStabilizer_real_seq_tfae`,
    `TopologicalSpace.meagreStabilizer_eq_univ_or_isolated_zero`,
    `TopologicalSpace.meagreStabilizer_eq_univ_or_exists_nhds_inter_eq_singleton_zero`.
  - Corollary 2.5 (`\label{cor:Qlinearlyindependent}`, `lines 268–275, 1330–1335`):
    `TopologicalSpace.residualEq_empty_or_univ_of_mem_meagreStabilizer_of_linearIndependent_rat`,
    `TopologicalSpace.residualEq_empty_or_univ_of_linearIndependent_rat`,
    `TopologicalSpace.residualEq_empty_or_univ_of_linearIndepOn_rat`,
    `TopologicalSpace.linearIndependent_rat_one_sqrt_two`.
-/

public section

open Filter Function Set
open scoped Pointwise Topology

namespace Papers.arxiv_2607_23113

open TopologicalSpace

/-! ### 1. Category zero-one law in normed Baire spaces and Banach spaces -/

section ResidualEmptyOrUniv

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ of a topological space is meager or comeager if and only if $A$ agrees
modulo meager sets with $\emptyset$ or with $X$. -/
theorem isMeagre_or_mem_residual_iff_residualEq_empty_or_univ {A : Set X} :
    (IsMeagre A ∨ A ∈ residual X) ↔ (A =ᵇ (∅ : Set X) ∨ A =ᵇ Set.univ) :=
  or_congr Filter.eventuallyEqSet_empty.symm Filter.eventuallyEqSet_univ.symm

end ResidualEmptyOrUniv

section BaireGroupHelpers

private lemma residualEq_empty_or_univ_of_meagreStabilizer_eq_univ
    {G : Type*} [TopologicalSpace G] [AddGroup G] [IsTopologicalAddGroup G] [BaireSpace G]
    {A : Set G} (hA : BaireMeasurableSet A) (hstab : meagreStabilizer A = Set.univ) :
    A =ᵇ (∅ : Set G) ∨ A =ᵇ Set.univ := by
  rw [← isMeagre_or_mem_residual_iff_residualEq_empty_or_univ]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hAm, hAr⟩
  have hAcm : ¬ IsMeagre Aᶜ := by
    rwa [IsMeagre, compl_compl]
  rcases hA.residualEq_isOpen with ⟨U, hUo, hAU⟩
  rcases hA.compl.residualEq_isOpen with ⟨V, hVo, hAcV⟩
  have hUm : ¬ IsMeagre U := fun h ↦
    hAm (Filter.eventuallyEqSet_empty.mp (hAU.trans (Filter.eventuallyEqSet_empty.mpr h)))
  have hVm : ¬ IsMeagre V := fun h ↦
    hAcm (Filter.eventuallyEqSet_empty.mp (hAcV.trans (Filter.eventuallyEqSet_empty.mpr h)))
  rcases nonempty_of_not_isMeagre hUm with ⟨u, hu⟩
  rcases nonempty_of_not_isMeagre hVm with ⟨v, hv⟩
  let x : G := -u + v
  have hxA : A + {x} =ᵇ A := by
    apply mem_meagreStabilizer_iff.mp
    rw [hstab]
    exact Set.mem_univ x
  have hUx : U + {x} =ᵇ A :=
    ((residualEq_add_singleton_iff x).mpr hAU.symm).trans hxA
  let W : Set G := (U + {x}) ∩ V
  have hWo : IsOpen W := by
    dsimp only [W]
    rw [Set.add_singleton]
    exact (isOpenMap_add_right x U hUo).inter hVo
  have hvU : v ∈ U + {x} := by
    rw [mem_add_singleton_iff]
    have hvx : v - x = u := by
      dsimp only [x]
      rw [sub_eq_add_neg, neg_add_rev, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
    rwa [hvx]
  have hWne : W.Nonempty := ⟨v, hvU, hv⟩
  have hW_eq_empty : W =ᵇ (∅ : Set G) := by
    simpa only [W, Set.inter_compl_self] using hUx.inter hAcV.symm
  exact not_isMeagre_of_isOpen hWo hWne (Filter.eventuallyEqSet_empty.mp hW_eq_empty)

end BaireGroupHelpers

section NormedBaire

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [BaireSpace X]

/-- In a real normed vector space $X$ that is a Baire space, for any subset $A \subseteq X$ with
the Baire property, the following are equivalent:
1. $A =_b \emptyset$ or $A =_b X$;
2. $\mathcal{D}(A) = X$;
3. $\mathcal{D}(A)$ is somewhere dense (`¬ IsNowhereDense (meagreStabilizer A)`). -/
theorem meagreStabilizer_normed_baire_tfae {A : Set X} (hA : BaireMeasurableSet A) :
    List.TFAE
      [ A =ᵇ (∅ : Set X) ∨ A =ᵇ Set.univ,
        meagreStabilizer A = Set.univ,
        ¬ IsNowhereDense (meagreStabilizer A) ] := by
  tfae_have 1 → 2 := by
    intro h
    rcases isMeagre_or_mem_residual_iff_residualEq_empty_or_univ.mpr h with hm | hr
    · exact meagreStabilizer_eq_univ_of_isMeagre hm
    · exact meagreStabilizer_eq_univ_of_mem_residual hr
  tfae_have 2 → 3 := by
    intro h
    rw [h, IsNowhereDense, closure_univ, interior_univ]
    exact Set.univ_nonempty.ne_empty
  tfae_have 3 → 2 := by
    intro hnd
    have hclosed : IsClosed (meagreStabilizer A) := isClosed_meagreStabilizer hA
    rw [hclosed.isNowhereDense_iff] at hnd
    rcases Set.nonempty_iff_ne_empty.mpr hnd with ⟨x₀, hx₀⟩
    rw [← coe_meagreStabilizerAddSubgroup] at hx₀
    have hopen : IsOpen ((meagreStabilizerAddSubgroup A : AddSubgroup X) : Set X) :=
      (meagreStabilizerAddSubgroup A).isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx₀)
    rw [coe_meagreStabilizerAddSubgroup] at hopen
    exact IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, zero_mem_meagreStabilizer A⟩
  tfae_have 2 → 1 := residualEq_empty_or_univ_of_meagreStabilizer_eq_univ hA
  tfae_finish

/-- In a real normed vector space $X$ that is a Baire space, the translation stabilizer modulo
meager sets $\mathcal{D}(A)$ of any Baire-measurable subset $A \subseteq X$ is either the whole
space $X$ or nowhere dense. -/
theorem meagreStabilizer_eq_univ_or_isNowhereDense_of_baireSpace
    {A : Set X} (hA : BaireMeasurableSet A) :
    meagreStabilizer A = Set.univ ∨ IsNowhereDense (meagreStabilizer A) := by
  by_cases hnd : IsNowhereDense (meagreStabilizer A)
  · exact Or.inr hnd
  · exact Or.inl (((meagreStabilizer_normed_baire_tfae hA).out 3 2).mp hnd)

end NormedBaire

section BanachSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- In a real Banach space $X$, for any subset $A \subseteq X$ with the Baire property, the
following are equivalent:
1. $A =_b \emptyset$ or $A =_b X$;
2. $\mathcal{D}(A) = X$;
3. $\mathcal{D}(A)$ is somewhere dense (`¬ IsNowhereDense (meagreStabilizer A)`). -/
theorem meagreStabilizer_banach_tfae {A : Set X} (hA : BaireMeasurableSet A) :
    List.TFAE
      [ A =ᵇ (∅ : Set X) ∨ A =ᵇ Set.univ,
        meagreStabilizer A = Set.univ,
        ¬ IsNowhereDense (meagreStabilizer A) ] :=
  meagreStabilizer_normed_baire_tfae hA

/-- In a real Banach space $X$, the translation stabilizer modulo meager sets $\mathcal{D}(A)$ of
any Baire-measurable subset $A \subseteq X$ is either the whole space $X$ or nowhere dense. -/
theorem meagreStabilizer_eq_univ_or_isNowhereDense {A : Set X} (hA : BaireMeasurableSet A) :
    meagreStabilizer A = Set.univ ∨ IsNowhereDense (meagreStabilizer A) :=
  meagreStabilizer_eq_univ_or_isNowhereDense_of_baireSpace hA

end BanachSpace

/-! ### 2. One-dimensional Banach spaces and the real line $\mathbb{R}$ -/

section DerivedSetHelpers

private lemma derivedSet_range_zsmul_eq_empty
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) :
    derivedSet (Set.range (fun n : ℤ ↦ n • x)) = ∅ := by
  ext η
  simp only [mem_derivedSet, Set.mem_empty_iff_false, iff_false]
  intro hacc
  rw [accPt_iff_nhds] at hacc
  by_cases hx : x = 0
  · subst hx
    have hsub : Set.range (fun n : ℤ ↦ n • (0 : X)) = {0} := by
      ext y
      simp
    rw [hsub] at hacc
    by_cases hη : η = 0
    · subst hη
      rcases hacc Set.univ Filter.univ_mem with ⟨y, ⟨-, hy0⟩, hy_ne⟩
      exact hy_ne (Set.mem_singleton_iff.mp hy0)
    · rcases hacc ({0}ᶜ) (isClosed_singleton.isOpen_compl.mem_nhds hη) with ⟨y, ⟨hyc, hy0⟩, -⟩
      exact hyc hy0
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rcases hacc (Metric.ball η (‖x‖ / 2)) (Metric.ball_mem_nhds η (half_pos hx_pos)) with
      ⟨y₁, ⟨hy₁_ball, m, rfl⟩, hy₁_ne⟩
    have hd_pos : 0 < dist (m • x) η := dist_pos.mpr hy₁_ne
    let δ : ℝ := min (‖x‖ / 2) (dist (m • x) η)
    have hδ_pos : 0 < δ := lt_min (half_pos hx_pos) hd_pos
    rcases hacc (Metric.ball η δ) (Metric.ball_mem_nhds η hδ_pos) with
      ⟨y₂, ⟨hy₂_ball, n, rfl⟩, -⟩
    have hmn_ne : m ≠ n := by
      intro hmn
      subst hmn
      exact lt_irrefl (dist (m • x) η)
        (lt_of_lt_of_le (Metric.mem_ball.mp hy₂_ball) (min_le_right _ _))
    have hdist_lt : ‖m • x - n • x‖ < ‖x‖ := by
      rw [← dist_eq_norm]
      calc dist (m • x) (n • x)
          ≤ dist (m • x) η + dist η (n • x) := dist_triangle _ _ _
        _ = dist (m • x) η + dist (n • x) η := by rw [dist_comm η]
        _ < ‖x‖ / 2 + ‖x‖ / 2 := add_lt_add (Metric.mem_ball.mp hy₁_ball)
            (lt_of_lt_of_le (Metric.mem_ball.mp hy₂_ball) (min_le_left _ _))
        _ = ‖x‖ := add_halves ‖x‖
    have hmn_int : (1 : ℝ) ≤ |(m - n : ℝ)| := by
      have hne_z : m - n ≠ 0 := sub_ne_zero.mpr hmn_ne
      have h1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs hne_z
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|m - n| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa only [Int.cast_one, Int.cast_abs, Int.cast_sub] using hcast
    have hdist_ge : ‖x‖ ≤ ‖m • x - n • x‖ := by
      have hsmul : m • x - n • x = ((m - n : ℝ)) • x := by
        rw [sub_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
      rw [hsmul, norm_smul, Real.norm_eq_abs]
      nlinarith
    linarith

private lemma zero_mem_derivedSet_univ_of_nontrivial
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    (0 : X) ∈ derivedSet (Set.univ : Set X) := by
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  rcases exists_ne (0 : X) with ⟨v, hv⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : X := (ε / (2 * ‖v‖)) • v
  have hw_ne : w ≠ 0 := smul_ne_zero (div_pos hε (by positivity)).ne' hv
  have hw_norm : ‖w‖ < ε := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε (by positivity))]
    have h2 : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by
      field_simp [hv_pos.ne']
    linarith
  exact ⟨w, ⟨hball (by simpa [dist_zero_right] using hw_norm), Set.mem_univ w⟩, hw_ne⟩

private lemma homeomorph_image_derivedSet {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) (S : Set α) :
    derivedSet (e '' S) = e '' derivedSet S := by
  refine Subset.antisymm ?_ (e.continuous.image_derivedSet e.injective)
  intro y hy
  have hsub := e.symm.continuous.image_derivedSet e.symm.injective ⟨y, hy, rfl⟩
  have hpre : e.symm '' (e '' S) = S := by
    ext x
    simp
  rw [hpre] at hsub
  exact ⟨e.symm y, hsub, e.apply_symm_apply y⟩

end DerivedSetHelpers

section RealStabilizer

/-- If $A \subseteq \mathbb{R}$ has the Baire property and is neither meager nor comeager in
$\mathbb{R}$, then its translation stabilizer modulo meager sets is cyclic of the form
$\mathcal{D}(A) = \{n r : n \in \mathbb{Z}\}$ for some $r \in \mathbb{R}$. -/
theorem exists_meagreStabilizer_eq_range_zsmul_of_not_isMeagre
    {A : Set ℝ} (hA : BaireMeasurableSet A) (hAm : ¬ IsMeagre A) (hAr : A ∉ residual ℝ) :
    ∃ r : ℝ, meagreStabilizer A = Set.range (fun n : ℤ ↦ n • r) := by
  have hclosed : IsClosed ((meagreStabilizerAddSubgroup A : AddSubgroup ℝ) : Set ℝ) := by
    rw [coe_meagreStabilizerAddSubgroup]
    exact isClosed_meagreStabilizer hA
  rcases exists_coe_eq_range_zsmul_or_eq_univ_of_isClosed hclosed with hcyc | huniv
  · rwa [coe_meagreStabilizerAddSubgroup] at hcyc
  · rw [coe_meagreStabilizerAddSubgroup] at huniv
    have h01 := ((meagreStabilizer_banach_tfae hA).out 2 1).mp huniv
    rcases isMeagre_or_mem_residual_iff_residualEq_empty_or_univ.mpr h01 with hm | hr
    · exact (hAm hm).elim
    · exact (hAr hr).elim

/-- Six-way category zero-one characterization of $\mathcal{D}(A)$ for a Baire-measurable subset
$A \subseteq \mathbb{R}$, formulated with residual eventual equality $A =_b \emptyset \vee A =_b
\mathbb{R}$:
1. $A =_b \emptyset$ or $A =_b \mathbb{R}$;
2. $\mathcal{D}(A) = \mathbb{R}$;
3. $\mathcal{D}(A)$ is somewhere dense;
4. $0 \in \mathcal{D}(A)'$;
5. $\mathcal{D}(A)' \neq \emptyset$;
6. $\mathcal{D}(A) \neq \{n r : n \in \mathbb{Z}\}$ for all $r \in \mathbb{R}$. -/
theorem meagreStabilizer_real_six_tfae {A : Set ℝ} (hA : BaireMeasurableSet A) :
    List.TFAE
      [ A =ᵇ (∅ : Set ℝ) ∨ A =ᵇ Set.univ,
        meagreStabilizer A = Set.univ,
        ¬ IsNowhereDense (meagreStabilizer A),
        (0 : ℝ) ∈ derivedSet (meagreStabilizer A),
        (derivedSet (meagreStabilizer A)).Nonempty,
        ∀ r : ℝ, meagreStabilizer A ≠ Set.range (fun n : ℤ ↦ n • r) ] := by
  have h123 := meagreStabilizer_banach_tfae hA
  tfae_have 1 ↔ 2 := h123.out 1 2
  tfae_have 2 ↔ 3 := h123.out 2 3
  tfae_have 2 → 4 := by
    intro h
    rw [h]
    exact zero_mem_derivedSet_univ_of_nontrivial
  tfae_have 4 → 5 := fun h ↦ ⟨0, h⟩
  tfae_have 5 → 6 := by
    rintro ⟨η, hη⟩ r hr
    rw [hr, derivedSet_range_zsmul_eq_empty] at hη
    exact hη
  tfae_have 6 → 1 := by
    intro h6
    rw [← isMeagre_or_mem_residual_iff_residualEq_empty_or_univ]
    by_contra hnot
    push Not at hnot
    rcases exists_meagreStabilizer_eq_range_zsmul_of_not_isMeagre hA hnot.1 hnot.2 with ⟨r, hr⟩
    exact h6 r hr
  tfae_finish

/-- Six-way category zero-one characterization of $\mathcal{D}(A)$ for a Baire-measurable subset
$A \subseteq \mathbb{R}$, formulated directly in terms of `IsMeagre A ∨ A ∈ residual ℝ`. -/
theorem meagreStabilizer_real_tfae {A : Set ℝ} (hA : BaireMeasurableSet A) :
    List.TFAE
      [ IsMeagre A ∨ A ∈ residual ℝ,
        meagreStabilizer A = Set.univ,
        ¬ IsNowhereDense (meagreStabilizer A),
        (0 : ℝ) ∈ derivedSet (meagreStabilizer A),
        (derivedSet (meagreStabilizer A)).Nonempty,
        ∀ r : ℝ, meagreStabilizer A ≠ Set.range (fun n : ℤ ↦ n • r) ] := by
  have h6 := meagreStabilizer_real_six_tfae hA
  tfae_have 1 ↔ 2 := isMeagre_or_mem_residual_iff_residualEq_empty_or_univ.trans (h6.out 1 2)
  tfae_have 2 ↔ 3 := h6.out 2 3
  tfae_have 2 ↔ 4 := h6.out 2 4
  tfae_have 4 ↔ 5 := h6.out 4 5
  tfae_have 5 ↔ 6 := h6.out 5 6
  tfae_finish

end RealStabilizer

section OneDimBanach

private noncomputable def continuousLinearEquivRealOfFinrankEqOne
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hdim : Module.finrank ℝ X = 1) :
    X ≃L[ℝ] ℝ := by
  have : Module.Finite ℝ X := Module.finite_of_finrank_pos (by omega)
  exact (LinearEquiv.ofFinrankEq X ℝ
    (hdim.trans (Module.finrank_self ℝ).symm)).toContinuousLinearEquiv

private lemma meagreStabilizer_image_continuousLinearEquiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) (A : Set X) :
    meagreStabilizer (e '' A) = e '' meagreStabilizer A := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [mem_meagreStabilizer_iff, e.injective.mem_set_image]
  have hshift : (e '' A) + {e x} = e '' (A + {x}) := by
    ext w
    simp only [Set.add_singleton, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a + x, ⟨a, ha, rfl⟩, map_add e a x⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨e a, ⟨a, ha, rfl⟩, (map_add e a x).symm⟩
  rw [hshift]
  exact e.toHomeomorph.residualEq_image

/-- In any one-dimensional real Banach space $X$ (`Module.finrank ℝ X = 1`), for a subset
$A \subseteq X$ with the Baire property, the following six conditions are equivalent:
1. $A =_b \emptyset$ or $A =_b X$;
2. $\mathcal{D}(A) = X$;
3. $\mathcal{D}(A)$ is somewhere dense;
4. $0 \in \mathcal{D}(A)'$;
5. $\mathcal{D}(A)' \neq \emptyset$;
6. $\mathcal{D}(A) \neq \{n x : n \in \mathbb{Z}\}$ for all $x \in X$. -/
theorem meagreStabilizer_one_dim_tfae
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hdim : Module.finrank ℝ X = 1) {A : Set X} (hA : BaireMeasurableSet A) :
    List.TFAE
      [ A =ᵇ (∅ : Set X) ∨ A =ᵇ Set.univ,
        meagreStabilizer A = Set.univ,
        ¬ IsNowhereDense (meagreStabilizer A),
        (0 : X) ∈ derivedSet (meagreStabilizer A),
        (derivedSet (meagreStabilizer A)).Nonempty,
        ∀ x : X, meagreStabilizer A ≠ Set.range (fun n : ℤ ↦ n • x) ] := by
  have h123 := meagreStabilizer_banach_tfae hA
  let e : X ≃L[ℝ] ℝ := continuousLinearEquivRealOfFinrankEqOne hdim
  have hB : BaireMeasurableSet (e '' A) := e.toHomeomorph.baireMeasurableSet_image.mpr hA
  have hreal := meagreStabilizer_real_six_tfae hB
  have hstab : meagreStabilizer (e '' A) = e '' meagreStabilizer A :=
    meagreStabilizer_image_continuousLinearEquiv e A
  have hder : derivedSet (meagreStabilizer (e '' A)) = e '' derivedSet (meagreStabilizer A) := by
    rw [hstab]
    exact homeomorph_image_derivedSet e.toHomeomorph (meagreStabilizer A)
  tfae_have 1 ↔ 2 := h123.out 1 2
  tfae_have 2 ↔ 3 := h123.out 2 3
  tfae_have 2 → 4 := by
    intro h2
    have h2' : meagreStabilizer (e '' A) = Set.univ := by
      rw [hstab, h2, Set.image_univ_of_surjective e.surjective]
    have h4' : (0 : ℝ) ∈ derivedSet (meagreStabilizer (e '' A)) := (hreal.out 2 4).mp h2'
    rw [hder, ← map_zero e, e.injective.mem_set_image] at h4'
    exact h4'
  tfae_have 4 → 5 := fun h ↦ ⟨0, h⟩
  tfae_have 5 → 6 := by
    rintro ⟨η, hη⟩ x hx
    rw [hx, derivedSet_range_zsmul_eq_empty] at hη
    exact hη
  tfae_have 6 → 2 := by
    intro h6
    have h6' : ∀ r : ℝ, meagreStabilizer (e '' A) ≠ Set.range (fun n : ℤ ↦ n • r) := by
      intro r hr
      apply h6 (e.symm r)
      apply Set.image_injective.mpr e.injective
      rw [← hstab, hr]
      ext s
      simp only [Set.mem_range, Set.mem_image]
      refine ⟨fun ⟨n, hn⟩ ↦ ⟨n • e.symm r, ⟨n, rfl⟩, by rw [map_zsmul, e.apply_symm_apply, hn]⟩,
        ?_⟩
      rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, by rw [map_zsmul, e.apply_symm_apply]⟩
    have h2' : meagreStabilizer (e '' A) = Set.univ := (hreal.out 6 2).mp h6'
    apply Set.eq_univ_of_forall fun x ↦ ?_
    rw [← e.injective.mem_set_image, ← hstab, h2']
    exact Set.mem_univ (e x)
  tfae_finish

end OneDimBanach

/-! ### 3. Counterexample on the Cantor Polish group $(\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ -/

section CantorGroupCounterexample

/-- The open zero-coordinate cylinder $\{x \in (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}} : x_0 = 0\}$ in
the Cantor group `ℕ → ZMod 2`. -/
def cantorZeroCylinder : Set (ℕ → ZMod 2) :=
  {x | x 0 = 0}

/-- Explicit equational unfolding of `cantorZeroCylinder`. -/
lemma cantorZeroCylinder_def :
    cantorZeroCylinder = {x : ℕ → ZMod 2 | x 0 = 0} := by
  rfl

@[simp, grind =]
lemma mem_cantorZeroCylinder_iff {x : ℕ → ZMod 2} :
    x ∈ cantorZeroCylinder ↔ x 0 = 0 := by
  rfl

/-- The cylinder `cantorZeroCylinder` is open in `ℕ → ZMod 2`. -/
theorem isOpen_cantorZeroCylinder : IsOpen cantorZeroCylinder := by
  rw [cantorZeroCylinder_def]
  exact (isOpen_discrete ({0} : Set (ZMod 2))).preimage
    (continuous_apply 0 : Continuous fun x : ℕ → ZMod 2 ↦ x 0)

/-- The cylinder `cantorZeroCylinder` has the Baire property in `ℕ → ZMod 2`. -/
theorem baireMeasurableSet_cantorZeroCylinder : BaireMeasurableSet cantorZeroCylinder :=
  isOpen_cantorZeroCylinder.baireMeasurableSet

/-- The cylinder `cantorZeroCylinder` is not meager in the Cantor group `ℕ → ZMod 2`. -/
theorem not_isMeagre_cantorZeroCylinder : ¬ IsMeagre cantorZeroCylinder :=
  not_isMeagre_of_isOpen isOpen_cantorZeroCylinder ⟨0, rfl⟩

/-- The complement of `cantorZeroCylinder` is not meager in the Cantor group `ℕ → ZMod 2`. -/
theorem not_isMeagre_compl_cantorZeroCylinder : ¬ IsMeagre cantorZeroCylinderᶜ := by
  have hclosed : IsClosed cantorZeroCylinder := by
    rw [cantorZeroCylinder_def]
    exact isClosed_eq (continuous_apply 0) continuous_const
  exact not_isMeagre_of_isOpen hclosed.isOpen_compl ⟨fun _ ↦ 1, one_ne_zero⟩

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In the Cantor group `ℕ → ZMod 2`, the translation stabilizer modulo meager sets of
`cantorZeroCylinder` equals `cantorZeroCylinder` itself. -/
theorem meagreStabilizer_cantorZeroCylinder :
    meagreStabilizer cantorZeroCylinder = cantorZeroCylinder := by
  ext x
  rw [mem_meagreStabilizer_iff, mem_cantorZeroCylinder_iff]
  refine ⟨fun hx ↦ ?_, fun hx0 ↦ ?_⟩
  · by_contra hx0
    have hshift : cantorZeroCylinder + {x} = cantorZeroCylinderᶜ := by
      ext z
      rw [mem_add_singleton_iff, mem_cantorZeroCylinder_iff, Set.mem_compl_iff,
        mem_cantorZeroCylinder_iff, Pi.sub_apply]
      have hx1 : x 0 = 1 := (zmod_two_eq_zero_or_one (x 0)).resolve_left hx0
      rw [hx1, sub_eq_zero]
      rcases zmod_two_eq_zero_or_one (z 0) with hz | hz <;> simp [hz]
    rw [hshift] at hx
    have h_emp : cantorZeroCylinder =ᵇ (∅ : Set (ℕ → ZMod 2)) := by
      have h1 : cantorZeroCylinder ∩ cantorZeroCylinder =ᵇ
          cantorZeroCylinder ∩ cantorZeroCylinderᶜ :=
        EventuallyEqSet.rfl.inter hx.symm
      simpa only [Set.inter_self, Set.inter_compl_self] using h1
    exact not_isMeagre_cantorZeroCylinder (Filter.eventuallyEqSet_empty.mp h_emp)
  · have hshift : cantorZeroCylinder + {x} = cantorZeroCylinder := by
      ext z
      rw [mem_add_singleton_iff, mem_cantorZeroCylinder_iff, mem_cantorZeroCylinder_iff,
        Pi.sub_apply, hx0, sub_zero]
    rw [hshift]

/-- On the Polish group `ℕ → ZMod 2`, `cantorZeroCylinder` is neither meager nor comeager and its
stabilizer $\mathcal{D}(A) = A$ is a proper subset of the group, yet $\mathcal{D}(A)$ is somewhere
dense. -/
theorem cantorZeroCylinder_counterexample :
    ¬ (cantorZeroCylinder =ᵇ (∅ : Set (ℕ → ZMod 2)) ∨ cantorZeroCylinder =ᵇ Set.univ) ∧
      meagreStabilizer cantorZeroCylinder ≠ Set.univ ∧
      ¬ IsNowhereDense (meagreStabilizer cantorZeroCylinder) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← isMeagre_or_mem_residual_iff_residualEq_empty_or_univ]
    rintro (hm | hr)
    · exact not_isMeagre_cantorZeroCylinder hm
    · exact not_isMeagre_compl_cantorZeroCylinder (by rwa [IsMeagre, compl_compl])
  · rw [meagreStabilizer_cantorZeroCylinder]
    intro huniv
    have hmem : (fun _ : ℕ ↦ (1 : ZMod 2)) ∈ cantorZeroCylinder := huniv ▸ Set.mem_univ _
    exact one_ne_zero (mem_cantorZeroCylinder_iff.mp hmem)
  · rw [meagreStabilizer_cantorZeroCylinder, IsNowhereDense]
    intro hemp
    have h0_int : (0 : ℕ → ZMod 2) ∈ interior cantorZeroCylinder :=
      mem_interior.mpr ⟨cantorZeroCylinder, Subset.rfl, isOpen_cantorZeroCylinder, rfl⟩
    have h0 : (0 : ℕ → ZMod 2) ∈ interior (closure cantorZeroCylinder) :=
      interior_mono subset_closure h0_int
    rw [hemp] at h0
    exact h0

end CantorGroupCounterexample

/-! ### 4. Higher-dimensional counterexample on $\mathbb{R}^d$ ($d \ge 2$) -/

section EuclideanSlabCounterexample

/-- The open coordinate slab $\{x \in \mathbb{R}^d : x_i \in (0, 1)\}$ in
`EuclideanSpace ℝ (Fin d)` along coordinate $i$; for $i = d - 1$ this is
$\mathbb{R}^{d-1} \times (0, 1)$. -/
def euclideanSlab {d : ℕ} (i : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x i ∈ Set.Ioo (0 : ℝ) 1}

/-- Explicit equational unfolding of `euclideanSlab`. -/
lemma euclideanSlab_def {d : ℕ} (i : Fin d) :
    euclideanSlab i = {x : EuclideanSpace ℝ (Fin d) | x i ∈ Set.Ioo (0 : ℝ) 1} := by
  rfl

@[simp, grind =]
lemma mem_euclideanSlab_iff {d : ℕ} {i : Fin d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanSlab i ↔ x i ∈ Set.Ioo (0 : ℝ) 1 := by
  rfl

/-- For every coordinate $i \in \mathrm{Fin}\,d$, the open slab `euclideanSlab i` is open in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_euclideanSlab {d : ℕ} (i : Fin d) : IsOpen (euclideanSlab i) :=
  isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

/-- For every coordinate $i \in \mathrm{Fin}\,d$, `euclideanSlab i` has the Baire property. -/
theorem baireMeasurableSet_euclideanSlab {d : ℕ} (i : Fin d) :
    BaireMeasurableSet (euclideanSlab i) :=
  (isOpen_euclideanSlab i).baireMeasurableSet

private lemma not_mem_meagreStabilizer_euclideanSlab_of_pos {d : ℕ} {i : Fin d}
    {x : EuclideanSpace ℝ (Fin d)} (hxi : 0 < x i) :
    x ∉ meagreStabilizer (euclideanSlab i) := by
  intro hx
  rw [mem_meagreStabilizer_iff] at hx
  let a : ℝ := max (x i) 1
  let b : ℝ := x i + 1
  have hab : a < b := max_lt (by linarith) (by linarith)
  let W : Set (EuclideanSpace ℝ (Fin d)) := {z | z i ∈ Set.Ioo a b}
  have hWo : IsOpen W := isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
  have hWne : W.Nonempty := by
    refine ⟨PiLp.single 2 i ((a + b) / 2), ?_⟩
    simp only [W, Set.mem_ofPred_eq, PiLp.single_apply, ↓reduceIte, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have hW_sub : W ⊆ (euclideanSlab i + {x}) \ euclideanSlab i := by
    intro z hz
    simp only [W, Set.mem_ofPred_eq, Set.mem_Ioo] at hz
    have ha1 : 1 ≤ a := le_max_right (x i) 1
    have hax : x i ≤ a := le_max_left (x i) 1
    refine ⟨?_, ?_⟩
    · rw [mem_add_singleton_iff, mem_euclideanSlab_iff, PiLp.sub_apply, Set.mem_Ioo]
      exact ⟨by linarith, by dsimp [b] at hz; linarith⟩
    · rw [mem_euclideanSlab_iff, Set.mem_Ioo]
      rintro ⟨-, hz1⟩
      linarith
  have hdiff_meagre : IsMeagre ((euclideanSlab i + {x}) \ euclideanSlab i) := by
    rw [IsMeagre]
    filter_upwards [Filter.eventuallyEqSet_iff.mp hx] with z hz
    rintro ⟨hz1, hz2⟩
    exact hz2 (hz.mp hz1)
  exact not_isMeagre_of_isOpen hWo hWne (hdiff_meagre.mono hW_sub)

/-- For every coordinate $i \in \mathrm{Fin}\,d$, the translation stabilizer modulo meager sets of
`euclideanSlab i` is the coordinate hyperplane $\{x \in \mathbb{R}^d : x_i = 0\}$. -/
theorem meagreStabilizer_euclideanSlab {d : ℕ} (i : Fin d) :
    meagreStabilizer (euclideanSlab i) = {x : EuclideanSpace ℝ (Fin d) | x i = 0} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, fun hxi ↦ ?_⟩
  · rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
    · have hpos' : 0 < (-x) i := by
        rw [PiLp.neg_apply]
        linarith
      exact (not_mem_meagreStabilizer_euclideanSlab_of_pos hpos'
        (neg_mem_meagreStabilizer hx)).elim
    · exact hzero
    · exact (not_mem_meagreStabilizer_euclideanSlab_of_pos hpos hx).elim
  · rw [mem_meagreStabilizer_iff]
    have hshift : euclideanSlab i + {x} = euclideanSlab i := by
      ext z
      rw [mem_add_singleton_iff, mem_euclideanSlab_iff, mem_euclideanSlab_iff,
        PiLp.sub_apply, hxi, sub_zero]
    rw [hshift]

/-- For $d \ge 2$ and any coordinate $i \in \mathrm{Fin}\,d$, the open slab `euclideanSlab i` in
`EuclideanSpace ℝ (Fin d)` has the Baire property, fails $A =_b \emptyset \vee A =_b \mathbb{R}^d$,
$\mathcal{D}(A) = \mathbb{R}^d$, and somewhere denseness of $\mathcal{D}(A)$, yet satisfies
$0 \in \mathcal{D}(A)'$, $\mathcal{D}(A)' \neq \emptyset$, and
$\mathcal{D}(A) \neq \{n x : n \in \mathbb{Z}\}$ for all $x \in \mathbb{R}^d$. -/
theorem euclideanSlab_counterexample {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    BaireMeasurableSet (euclideanSlab i) ∧
      ¬ (euclideanSlab i =ᵇ (∅ : Set (EuclideanSpace ℝ (Fin d))) ∨
        euclideanSlab i =ᵇ Set.univ) ∧
      meagreStabilizer (euclideanSlab i) ≠ Set.univ ∧
      IsNowhereDense (meagreStabilizer (euclideanSlab i)) ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ derivedSet (meagreStabilizer (euclideanSlab i)) ∧
      (derivedSet (meagreStabilizer (euclideanSlab i))).Nonempty ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        meagreStabilizer (euclideanSlab i) ≠ Set.range (fun n : ℤ ↦ n • x) := by
  have hbm := baireMeasurableSet_euclideanSlab i
  have h123 := meagreStabilizer_banach_tfae hbm
  have hne_univ : meagreStabilizer (euclideanSlab i) ≠ Set.univ := by
    rw [meagreStabilizer_euclideanSlab]
    intro huniv
    have hmem : PiLp.single 2 i (1 : ℝ) ∈
        {x : EuclideanSpace ℝ (Fin d) | x i = 0} := huniv ▸ Set.mem_univ _
    simp only [Set.mem_ofPred_eq, PiLp.single_apply, ↓reduceIte] at hmem
    exact one_ne_zero hmem
  have hnot_01 : ¬ (euclideanSlab i =ᵇ (∅ : Set (EuclideanSpace ℝ (Fin d))) ∨
      euclideanSlab i =ᵇ Set.univ) :=
    mt (h123.out 1 2).mp hne_univ
  have hnd : IsNowhereDense (meagreStabilizer (euclideanSlab i)) := by
    by_contra hnot_nd
    exact hne_univ ((h123.out 3 2).mp hnot_nd)
  have h0_der : (0 : EuclideanSpace ℝ (Fin d)) ∈
      derivedSet (meagreStabilizer (euclideanSlab i)) := by
    rw [meagreStabilizer_euclideanSlab, mem_derivedSet, accPt_iff_nhds]
    intro U hU
    rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
    let j : Fin d := if hi : i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hji : j ≠ i := by
      dsimp only [j]
      split_ifs with hi <;> intro heq <;> have hval := congrArg Fin.val heq <;> dsimp at hval <;>
        omega
    let v : EuclideanSpace ℝ (Fin d) := PiLp.single 2 j (ε / 2)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hvj : v j = 0 := by rw [hv0, PiLp.zero_apply]
      simp only [v, PiLp.single_apply, ↓reduceIte] at hvj
      linarith
    have hvi : v i = 0 := by
      simp only [v, PiLp.single_apply, hji.symm, ↓reduceIte]
    have hv_ball : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [v]
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
    exact ⟨v, ⟨hball hv_ball, hvi⟩, hv_ne⟩
  refine ⟨hbm, hnot_01, hne_univ, hnd, h0_der, ⟨0, h0_der⟩, ?_⟩
  intro x hx
  rw [hx, derivedSet_range_zsmul_eq_empty] at h0_der
  exact h0_der

end EuclideanSlabCounterexample

/-! ### 5. Sequential zero-one equivalences and isolated-zero dichotomy on $\mathbb{R}$ -/

section SequentialReal

/-- The infimum $\inf_{n \neq k} |s_n - s_k|$ of distances between terms at distinct indices of a
real sequence $s : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def distinctPairDistInf (s : ℕ → ℝ) : ℝ :=
  sInf {d : ℝ | ∃ n k : ℕ, n ≠ k ∧ d = |s n - s k|}

/-- Explicit equational unfolding of `distinctPairDistInf`. -/
lemma distinctPairDistInf_def (s : ℕ → ℝ) :
    distinctPairDistInf s = sInf {d : ℝ | ∃ n k : ℕ, n ≠ k ∧ d = |s n - s k|} := by
  rfl

private lemma nonempty_distinctPairDistSet (s : ℕ → ℝ) :
    {d : ℝ | ∃ n k : ℕ, n ≠ k ∧ d = |s n - s k|}.Nonempty :=
  ⟨|s 0 - s 1|, 0, 1, zero_ne_one, rfl⟩

private lemma bddBelow_distinctPairDistSet (s : ℕ → ℝ) :
    BddBelow {d : ℝ | ∃ n k : ℕ, n ≠ k ∧ d = |s n - s k|} := by
  refine ⟨0, ?_⟩
  rintro d ⟨n, k, -, rfl⟩
  exact abs_nonneg _

/-- For every real sequence $s : \mathbb{N} \to \mathbb{R}$, `distinctPairDistInf s` is
nonnegative. -/
theorem distinctPairDistInf_nonneg (s : ℕ → ℝ) : 0 ≤ distinctPairDistInf s := by
  rw [distinctPairDistInf_def]
  refine le_csInf (nonempty_distinctPairDistSet s) ?_
  rintro d ⟨n, k, -, rfl⟩
  exact abs_nonneg _

/-- Benchmark evaluation: for the natural-number sequence $s_n = n$, the infimum of pairwise
distinct distances equals $1$. -/
theorem distinctPairDistInf_natCast :
    distinctPairDistInf (fun n : ℕ ↦ (n : ℝ)) = 1 := by
  rw [distinctPairDistInf_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le (bddBelow_distinctPairDistSet _) ⟨1, 0, one_ne_zero, ?_⟩
    norm_num
  · refine le_csInf (nonempty_distinctPairDistSet _) ?_
    rintro d ⟨n, k, hnk, rfl⟩
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · have hle : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have hle : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- Sequential category zero-one characterizations for a Baire-measurable subset
$A \subseteq \mathbb{R}$: the following six conditions are equivalent:
1. $A =_b \emptyset$ or $A =_b \mathbb{R}$;
2. there exists an injective sequence $(s_n)$ in $\mathcal{D}(A)$ converging to $0$;
3. there exists a bounded injective sequence $(s_n)$ in $\mathcal{D}(A)$;
4. there exists an injective sequence $(s_n)$ in $\mathcal{D}(A)$ with
   `distinctPairDistInf s = 0`;
5. there exists an injective sequence $(s_n)$ in $\mathcal{D}(A)$ for which no $r > 0$ makes
   $s_n / r \in \mathbb{Z}$ for all $n$;
6. there exists an injective sequence $(s_n)$ in $\mathcal{D}(A)$ with dense range in
   $\mathbb{R}$. -/
theorem meagreStabilizer_real_seq_tfae {A : Set ℝ} (hA : BaireMeasurableSet A) :
    List.TFAE
      [ A =ᵇ (∅ : Set ℝ) ∨ A =ᵇ Set.univ,
        ∃ s : ℕ → ℝ, Function.Injective s ∧ (∀ n, A + {s n} =ᵇ A) ∧
          Filter.Tendsto s Filter.atTop (𝓝 0),
        ∃ s : ℕ → ℝ, Function.Injective s ∧ Bornology.IsBounded (Set.range s) ∧
          ∀ n, A + {s n} =ᵇ A,
        ∃ s : ℕ → ℝ, Function.Injective s ∧ (∀ n, A + {s n} =ᵇ A) ∧
          distinctPairDistInf s = 0,
        ∃ s : ℕ → ℝ, Function.Injective s ∧ (∀ n, A + {s n} =ᵇ A) ∧
          ¬ ∃ r : ℝ, 0 < r ∧ ∀ n, ∃ k : ℤ, s n / r = k,
        ∃ s : ℕ → ℝ, Function.Injective s ∧ (∀ n, A + {s n} =ᵇ A) ∧ DenseRange s ] := by
  have hreal := meagreStabilizer_real_six_tfae hA
  tfae_have 1 → 2 := by
    intro h1
    have huniv : meagreStabilizer A = Set.univ := (hreal.out 1 2).mp h1
    let s : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hinj : Function.Injective s := by
      intro m n hmn
      dsimp only [s] at hmn
      simp only [one_div] at hmn
      have heq : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_inj.mp hmn
      exact_mod_cast add_right_cancel heq
    have hmem : ∀ n, A + {s n} =ᵇ A := fun n ↦
      mem_meagreStabilizer_iff.mp (huniv ▸ Set.mem_univ (s n))
    exact ⟨s, hinj, hmem, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  tfae_have 2 → 3 := by
    rintro ⟨s, hinj, hmem, hlim⟩
    exact ⟨s, hinj, Metric.isBounded_range_of_tendsto s hlim, hmem⟩
  tfae_have 3 → 4 := by
    rintro ⟨s, hinj, hbdd, hmem⟩
    refine ⟨s, hinj, hmem, le_antisymm ?_ (distinctPairDistInf_nonneg s)⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hcomp : IsCompact (closure (Set.range s)) := hbdd.isCompact_closure
    obtain ⟨x, -, φ, hφ_mono, hφ_lim⟩ :=
      hcomp.tendsto_subseq (fun n ↦ subset_closure (Set.mem_range_self n))
    have hcauchy : CauchySeq (s ∘ φ) := hφ_lim.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy ε hε
    have hdist : |s (φ (N + 1)) - s (φ N)| < ε := by
      simpa only [Function.comp_apply, Real.dist_eq] using
        hN (N + 1) (Nat.le_succ N) N (le_refl N)
    have hne : φ (N + 1) ≠ φ N := (hφ_mono (Nat.lt_succ_self N)).ne'
    have hle : distinctPairDistInf s ≤ |s (φ (N + 1)) - s (φ N)| := by
      rw [distinctPairDistInf_def]
      exact csInf_le (bddBelow_distinctPairDistSet s) ⟨φ (N + 1), φ N, hne, rfl⟩
    exact hle.trans hdist.le
  tfae_have 4 → 5 := by
    rintro ⟨s, hinj, hmem, hinf⟩
    refine ⟨s, hinj, hmem, ?_⟩
    rintro ⟨r, hr, hdiv⟩
    choose k hk using hdiv
    have hlow : r ≤ distinctPairDistInf s := by
      rw [distinctPairDistInf_def]
      refine le_csInf (nonempty_distinctPairDistSet s) ?_
      rintro d ⟨n, m, hnm, rfl⟩
      have hsn : s n = (k n : ℝ) * r := (div_eq_iff hr.ne').mp (hk n)
      have hsm : s m = (k m : ℝ) * r := (div_eq_iff hr.ne').mp (hk m)
      have hknm : k n ≠ k m := by
        intro heq
        apply hnm
        apply hinj
        rw [hsn, hsm, heq]
      have h1 : (1 : ℝ) ≤ |(k n : ℝ) - (k m : ℝ)| := by
        have h1z : (1 : ℤ) ≤ |k n - k m| := Int.one_le_abs (sub_ne_zero.mpr hknm)
        have hcast : ((1 : ℤ) : ℝ) ≤ ((|k n - k m| : ℤ) : ℝ) := by exact_mod_cast h1z
        simpa only [Int.cast_one, Int.cast_abs, Int.cast_sub] using hcast
      rw [hsn, hsm, ← sub_mul, abs_mul, abs_of_pos hr]
      nlinarith
    linarith
  tfae_have 5 → 6 := by
    rintro ⟨s, hinj, hmem, hnor⟩
    have huniv : meagreStabilizer A = Set.univ := by
      apply (hreal.out 6 2).mp
      intro r₀ hr₀
      have hs_mem : ∀ n, s n ∈ Set.range (fun k : ℤ ↦ k • r₀) := fun n ↦ by
        rw [← hr₀, mem_meagreStabilizer_iff]
        exact hmem n
      rcases eq_or_ne r₀ 0 with rfl | hr₀_ne
      · have hs0 : s 0 = 0 := by
          rcases hs_mem 0 with ⟨k, hk⟩
          simpa using hk.symm
        have hs1 : s 1 = 0 := by
          rcases hs_mem 1 with ⟨k, hk⟩
          simpa using hk.symm
        exact zero_ne_one (hinj (hs0.trans hs1.symm))
      · apply hnor
        refine ⟨|r₀|, abs_pos.mpr hr₀_ne, fun n ↦ ?_⟩
        rcases hs_mem n with ⟨k, hk⟩
        have hsn : s n = (k : ℝ) * r₀ := by
          simpa only [zsmul_eq_mul] using hk.symm
        rcases lt_or_gt_of_ne hr₀_ne with hneg | hpos
        · refine ⟨-k, ?_⟩
          rw [abs_of_neg hneg, hsn, Int.cast_neg, div_eq_iff (neg_ne_zero.mpr hr₀_ne)]
          ring
        · refine ⟨k, ?_⟩
          rw [abs_of_pos hpos, hsn, div_eq_iff hr₀_ne]
    let e : ℚ ≃ ℕ := Denumerable.eqv ℚ
    let t : ℕ → ℝ := fun n ↦ ((e.symm n : ℚ) : ℝ)
    have htinj : Function.Injective t := Rat.cast_injective.comp e.symm.injective
    have htdense : DenseRange t := by
      have hrange : Set.range t = Set.range ((↑) : ℚ → ℝ) := by
        ext x
        simp only [Set.mem_range, t]
        exact ⟨fun ⟨n, hn⟩ ↦ ⟨e.symm n, hn⟩, fun ⟨q, hq⟩ ↦ ⟨e q, by simpa using hq⟩⟩
      rw [DenseRange, hrange]
      exact Rat.denseRange_cast
    exact ⟨t, htinj, fun n ↦ mem_meagreStabilizer_iff.mp (huniv ▸ Set.mem_univ (t n)), htdense⟩
  tfae_have 6 → 1 := by
    rintro ⟨s, -, hmem, hdense⟩
    have hsub : Set.range s ⊆ meagreStabilizer A := by
      rintro _ ⟨n, rfl⟩
      exact mem_meagreStabilizer_iff.mpr (hmem n)
    have huniv : meagreStabilizer A = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← hdense.closure_eq]
      exact (isClosed_meagreStabilizer hA).closure_subset_iff.mpr hsub
    exact (hreal.out 2 1).mp huniv
  tfae_finish

/-- For any Baire-measurable subset $A \subseteq \mathbb{R}$, either $\mathcal{D}(A) = \mathbb{R}$
or $0$ is an isolated point of $\mathcal{D}(A)$ (`0 ∈ meagreStabilizer A` and
`0 ∉ derivedSet (meagreStabilizer A)`). -/
theorem meagreStabilizer_eq_univ_or_isolated_zero {A : Set ℝ} (hA : BaireMeasurableSet A) :
    meagreStabilizer A = Set.univ ∨
      ((0 : ℝ) ∈ meagreStabilizer A ∧ (0 : ℝ) ∉ derivedSet (meagreStabilizer A)) := by
  by_cases h0 : (0 : ℝ) ∈ derivedSet (meagreStabilizer A)
  · exact Or.inl (((meagreStabilizer_real_six_tfae hA).out 4 2).mp h0)
  · exact Or.inr ⟨zero_mem_meagreStabilizer A, h0⟩

/-- Neighborhood formulation of the isolated-zero dichotomy on $\mathbb{R}$: for any
Baire-measurable subset $A \subseteq \mathbb{R}$, either $\mathcal{D}(A) = \mathbb{R}$ or there
exists a neighborhood $U \in \mathcal{N}(0)$ such that $\mathcal{D}(A) \cap U = \{0\}$. -/
theorem meagreStabilizer_eq_univ_or_exists_nhds_inter_eq_singleton_zero
    {A : Set ℝ} (hA : BaireMeasurableSet A) :
    meagreStabilizer A = Set.univ ∨
      ∃ U ∈ 𝓝 (0 : ℝ), meagreStabilizer A ∩ U = {0} := by
  rcases meagreStabilizer_eq_univ_or_isolated_zero hA with huniv | ⟨h0_mem, h0_not_der⟩
  · exact Or.inl huniv
  · refine Or.inr ?_
    rw [mem_derivedSet, accPt_iff_nhds] at h0_not_der
    push Not at h0_not_der
    rcases h0_not_der with ⟨U, hU, hnone⟩
    refine ⟨U, hU, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hyS, hyU⟩ ↦ hnone y ⟨hyU, hyS⟩, ?_⟩
    rintro rfl
    exact ⟨h0_mem, mem_of_mem_nhds hU⟩

end SequentialReal

/-! ### 6. Rational linear independence of periods modulo meager sets -/

section RationalLinearIndependence

/-- If $A \subseteq \mathbb{R}$ has the Baire property and $x, y \in \mathcal{D}(A)$ are linearly
independent over $\mathbb{Q}$, then $A =_b \emptyset$ or $A =_b \mathbb{R}$. -/
theorem residualEq_empty_or_univ_of_mem_meagreStabilizer_of_linearIndependent_rat
    {A : Set ℝ} (hA : BaireMeasurableSet A) {x y : ℝ}
    (hx : x ∈ meagreStabilizer A) (hy : y ∈ meagreStabilizer A)
    (hli : LinearIndependent ℚ ![x, y]) :
    A =ᵇ (∅ : Set ℝ) ∨ A =ᵇ Set.univ := by
  apply ((meagreStabilizer_real_six_tfae hA).out 6 1).mp
  intro r hr
  rw [hr] at hx hy
  rcases hx with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  have hx_eq : x = (a : ℝ) * r := by simpa only [zsmul_eq_mul] using ha.symm
  have hy_eq : y = (b : ℝ) * r := by simpa only [zsmul_eq_mul] using hb.symm
  have hy_ne : y ≠ 0 := by
    simpa using hli.ne_zero (1 : Fin 2)
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, Int.cast_zero, zero_mul] at hy_eq
    exact hy_ne hy_eq
  let g : Fin 2 → ℚ := ![(b : ℚ), (-a : ℚ)]
  have hcomb : ∑ i : Fin 2, g i • (![x, y] i) = 0 := by
    simp only [Fin.sum_univ_two, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Rat.smul_def, Rat.cast_intCast, Rat.cast_neg, hx_eq, hy_eq]
    ring
  have hg0 : g 0 = 0 := Fintype.linearIndependent_iff.mp hli g hcomb 0
  have hb0 : (b : ℚ) = 0 := by simpa [g] using hg0
  exact hb_ne (Int.cast_eq_zero.mp hb0)

/-- If $A \subseteq \mathbb{R}$ has the Baire property and $x, y \in \mathbb{R}$ satisfy
$A =_b A + \{x\} =_b A + \{y\}$ with $(x, y)$ linearly independent over $\mathbb{Q}$, then
$A =_b \emptyset$ or $A =_b \mathbb{R}$. -/
theorem residualEq_empty_or_univ_of_linearIndependent_rat
    {A : Set ℝ} (hA : BaireMeasurableSet A) {x y : ℝ}
    (hx : A =ᵇ A + {x}) (hxy : A + {x} =ᵇ A + {y})
    (hli : LinearIndependent ℚ ![x, y]) :
    A =ᵇ (∅ : Set ℝ) ∨ A =ᵇ Set.univ :=
  residualEq_empty_or_univ_of_mem_meagreStabilizer_of_linearIndependent_rat hA
    (mem_meagreStabilizer_iff.mpr hx.symm)
    (mem_meagreStabilizer_iff.mpr (hx.trans hxy).symm)
    hli

/-- Set-indexed version: if $A \subseteq \mathbb{R}$ has the Baire property and distinct reals
$x \neq y$ satisfy $A =_b A + \{x\} =_b A + \{y\}$ with $\{x, y\}$ linearly independent over
$\mathbb{Q}$, then $A =_b \emptyset$ or $A =_b \mathbb{R}$. -/
theorem residualEq_empty_or_univ_of_linearIndepOn_rat
    {A : Set ℝ} (hA : BaireMeasurableSet A) {x y : ℝ}
    (hx : A =ᵇ A + {x}) (hxy : A + {x} =ᵇ A + {y})
    (hne : x ≠ y) (hli : LinearIndepOn ℚ id ({x, y} : Set ℝ)) :
    A =ᵇ (∅ : Set ℝ) ∨ A =ᵇ Set.univ := by
  let ι : Fin 2 → ({x, y} : Set ℝ) :=
    fun i ↦ if i = 0 then ⟨x, Set.mem_insert x {y}⟩
      else ⟨y, Set.mem_insert_of_mem x (Set.mem_singleton y)⟩
  have hι_inj : Function.Injective ι := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne (Subtype.ext_iff.mp hij)).elim
    · exact (hne (Subtype.ext_iff.mp hij).symm).elim
    · rfl
  have hli_pair : LinearIndependent ℚ ![x, y] := by
    have hcomp := hli.comp ι hι_inj
    have heq : ((fun z : ({x, y} : Set ℝ) ↦ id (z : ℝ)) ∘ ι) = ![x, y] := by
      ext i
      fin_cases i <;> simp [ι]
    rwa [heq] at hcomp
  exact residualEq_empty_or_univ_of_linearIndependent_rat hA hx hxy hli_pair

/-- Concrete intended-domain witness: $1$ and $\sqrt{2}$ are linearly independent over
$\mathbb{Q}$ in $\mathbb{R}$. -/
theorem linearIndependent_rat_one_sqrt_two :
    LinearIndependent ℚ ![(1 : ℝ), Real.sqrt 2] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Rat.smul_def, mul_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hsqrt : Real.sqrt 2 = ((-g 0 / g 1 : ℚ) : ℝ) := by
      push_cast
      have hne_r : ((g 1 : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
      rw [eq_div_iff hne_r]
      linarith
    exact irrational_sqrt_two ⟨-g 0 / g 1, hsqrt.symm⟩
  have hg0 : g 0 = 0 := by
    rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hg
    exact Rat.cast_eq_zero.mp hg
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

end RationalLinearIndependence

end Papers.arxiv_2607_23113

end
