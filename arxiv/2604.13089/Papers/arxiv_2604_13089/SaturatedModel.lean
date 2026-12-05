module

public import Papers.arxiv_2604_13089.ExtendedModel

/-!
# Saturated Models and Isometric Identification `H_{0,M} ≃ᵢ F_M` (Theorem 5.1)

This module formalizes Section 5 of Alexander Shnirelman's paper *On the Structure of
Asymptotic Space of the Lobachevsky Plane* (`arXiv:2604.13089v1`, `main.tex:602–700`):
- **Theorem 5.1 (`theorem_5_1_realize_series`, `main.tex:625–698`)**: in any saturated nonstandard
  model $M$ (i.e. $|{}^*\mathbb{R}_M|$-saturated), every strictly decreasing sequence
  $(\lambda_i)_{i < \alpha}$ of nonzero Archimedean classes of length $\alpha < |{}^*\mathbb{R}_M|$
  and every sequence $(c_i)_{i < \alpha}$ of nonzero reals is realized as the spectrum and
  spectral coefficients of an element $x \in {}^*\mathbb{R}_M$.
- **Realization of $\mathcal{F}_M$ and canonical isometric equivalence
  (`functionDataToGalaxyOfSaturated`, `saturated_hyperbolicAsympEquivTreeSpace`,
  `main.tex:700`)**: for any saturated model $M$ and any positive infinitesimal
  $\varepsilon \in {}^*\mathbb{R}_M$, the correspondence between points
  $(\rho, \varphi) \in \mathcal{H}_{0, M}$ and functions $f \in \mathcal{F}_M$ is bijective and
  yields an isometric equivalence $\mathcal{H}_{0, M} \simeqᵢ \mathcal{F}_M$.

## Main declarations

- `Papers.«arxiv-2604.13089».theorem_5_1_realize_series`: **Theorem 5.1** (`main.tex:625`).
- `Papers.«arxiv-2604.13089».realizeFunctionCoeffOfSaturated`,
  `Papers.«arxiv-2604.13089».functionDataToGalaxyOfSaturated`: realization of spectral functions
  $f \in \mathcal{F}_M$ in saturated models.
- `Papers.«arxiv-2604.13089».saturated_hyperbolicAsympEquivTreeSpace`: canonical isometric
  equivalence $\mathcal{H}_{0, M} \simeqᵢ \mathcal{F}_M$ for saturated $M$ (`main.tex:700`).

## Source correspondence

- `main.tex`, Section 5 (`Saturated models`, lines 602–700):
  Theorem 5.1 (`main.tex:625`), equations `(5.1)–(5.9)` (`main.tex:628–694`), and the isometric
  equivalence $\mathcal{H}_{0,M} \simeqᵢ \mathcal{F}_M$ (`main.tex:700`).
-/

@[expose] public section

open ArchimedeanClass Ordinal Cardinal FirstOrder FirstOrder.Language

namespace Papers.arxiv_2604_13089

/-! ### Section 5: Saturated Models and Theorem 5.1 (`main.tex:625–700`) -/

section SaturatedModel

attribute [local instance] nonstandardRealStructure

universe u

variable (K : Type u) [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-- **Theorem 5.1** (`main.tex:625`): in a saturated nonstandard model $M$ (i.e.
$|{}^*\mathbb{R}_M|$-saturated), every strictly decreasing sequence $(\lambda_i)_{i < \alpha}$
of nonzero Archimedean classes of length $\alpha < |{}^*\mathbb{R}_M|$ and every sequence
$(c_i)_{i < \alpha}$ of nonzero reals is realized as the spectrum and spectral coefficients
of an element $x \in {}^*\mathbb{R}_M$. -/
theorem theorem_5_1_realize_series
    (hsat : nonstandardRealLanguage.IsSaturated K)
    {α : Ordinal.{u}} (hα : α.card < #K)
    (lseq : Set.Iio α → ArchClassGroup K)
    (hlseq_pos : ∀ i : Set.Iio α, ⊥ < lseq i)
    (hlseq_anti : StrictAnti lseq)
    (cseq : Set.Iio α → ℝ)
    (hcseq_ne : ∀ i : Set.Iio α, cseq i ≠ 0) :
    ∃ x : K,
      decompositionLength K x = α ∧
      (∀ (β : Ordinal.{u}) (hβ : β < α),
        classSeq K β x = lseq ⟨β, hβ⟩ ∧ coeffSeq K β x = cseq ⟨β, hβ⟩) ∧
      (∀ l : ArchClassGroup K,
        spectralCoeff K x l =
          @dite ℝ (∃ i : Set.Iio α, lseq i = l) (Classical.propDecidable _)
            (fun h ↦ cseq (Classical.choose h)) (fun _ ↦ 0)) := by
  have hcard_iio : #(Set.Iio α) < Cardinal.lift.{u + 1, u} #K := by
    rw [Ordinal.cardinalMk_Iio]
    exact Cardinal.lift_lt.mpr hα
  have hcard_succ : Order.succ #(Set.Iio α) ≤ Cardinal.lift.{u + 1, u} #K :=
    Order.succ_le_of_lt hcard_iio
  exact exists_realize_spectral_series K hsat hcard_succ
    lseq hlseq_pos hlseq_anti cseq hcseq_ne

/-- Realization of the spectral coefficients of $f \in \mathcal{F}_M$ inside a saturated model $K$.
-/
noncomputable def realizeFunctionCoeffOfSaturated
    (hsat : nonstandardRealLanguage.IsSaturated K)
    {ε : K} (f : AsymptoticFunctionData K ε) : K := by
  classical
  let Supp := {l : ArchClassGroup K // f.coeff l ≠ 0}
  let r : Supp → Supp → Prop := fun a b ↦ b.1 < a.1
  have : WellFounded r := f.support_wellFounded
  let hwo : IsWellOrder Supp r :=
    { trichotomous := fun a b hba hab ↦
        Subtype.ext (le_antisymm ((@not_lt _ _ b.1 a.1).mp hba)
          ((@not_lt _ _ a.1 b.1).mp hab)) }
  let α : Ordinal.{u} := @Ordinal.type Supp r hwo
  let enum : (· < · : Set.Iio α → Set.Iio α → Prop) ≃r r := @Ordinal.enum Supp r hwo
  have hα : α.card < #K := by
    rw [@Ordinal.card_type Supp r hwo]
    exact f.card_support_lt
  let lseq : Set.Iio α → ArchClassGroup K := fun i ↦ (enum i).1
  have hlseq_pos : ∀ i : Set.Iio α, ⊥ < lseq i := fun i ↦ by
    refine bot_lt_iff_ne_bot.mpr fun h0 ↦ (enum i).2 ?_
    dsimp [lseq] at h0
    rw [h0]
    exact f.coeff_eq_zero_of_lt ⊥ f.bot_lt_lowerClass
  have hlseq_anti : StrictAnti lseq := fun i j hij ↦ enum.map_rel_iff.mpr hij
  let cseq : Set.Iio α → ℝ := fun i ↦ f.coeff (enum i).1
  have hcseq_ne : ∀ i : Set.Iio α, cseq i ≠ 0 := fun i ↦ (enum i).2
  exact Classical.choose
    (theorem_5_1_realize_series K hsat hα lseq hlseq_pos hlseq_anti cseq hcseq_ne)

/-- Spectral characterization and infinitesimality of `realizeFunctionCoeffOfSaturated`. -/
theorem realizeFunctionCoeffOfSaturated_spec
    (hsat : nonstandardRealLanguage.IsSaturated K)
    {ε : K} (f : AsymptoticFunctionData K ε) :
    (∀ l : ArchClassGroup K,
      spectralCoeff K (realizeFunctionCoeffOfSaturated K hsat f) l = f.coeff l) ∧
    0 < ArchimedeanClass.mk (realizeFunctionCoeffOfSaturated K hsat f) := by
  classical
  let Supp := {l : ArchClassGroup K // f.coeff l ≠ 0}
  let r : Supp → Supp → Prop := fun a b ↦ b.1 < a.1
  have : WellFounded r := f.support_wellFounded
  let hwo : IsWellOrder Supp r :=
    { trichotomous := fun a b hba hab ↦
        Subtype.ext (le_antisymm ((@not_lt _ _ b.1 a.1).mp hba)
          ((@not_lt _ _ a.1 b.1).mp hab)) }
  let α : Ordinal.{u} := @Ordinal.type Supp r hwo
  let enum : (· < · : Set.Iio α → Set.Iio α → Prop) ≃r r := @Ordinal.enum Supp r hwo
  have hα : α.card < #K := by
    rw [@Ordinal.card_type Supp r hwo]
    exact f.card_support_lt
  let lseq : Set.Iio α → ArchClassGroup K := fun i ↦ (enum i).1
  have hlseq_pos : ∀ i : Set.Iio α, ⊥ < lseq i := fun i ↦ by
    refine bot_lt_iff_ne_bot.mpr fun h0 ↦ (enum i).2 ?_
    dsimp [lseq] at h0
    rw [h0]
    exact f.coeff_eq_zero_of_lt ⊥ f.bot_lt_lowerClass
  have hlseq_anti : StrictAnti lseq := fun i j hij ↦ enum.map_rel_iff.mpr hij
  let cseq : Set.Iio α → ℝ := fun i ↦ f.coeff (enum i).1
  have hcseq_ne : ∀ i : Set.Iio α, cseq i ≠ 0 := fun i ↦ (enum i).2
  have hspec := Classical.choose_spec
    (theorem_5_1_realize_series K hsat hα lseq hlseq_pos hlseq_anti cseq hcseq_ne)
  change decompositionLength K (realizeFunctionCoeffOfSaturated K hsat f) = α ∧
    (∀ (β : Ordinal.{u}) (hβ : β < α),
      classSeq K β (realizeFunctionCoeffOfSaturated K hsat f) = lseq ⟨β, hβ⟩ ∧
      coeffSeq K β (realizeFunctionCoeffOfSaturated K hsat f) = cseq ⟨β, hβ⟩) ∧
    (∀ l : ArchClassGroup K,
      spectralCoeff K (realizeFunctionCoeffOfSaturated K hsat f) l =
        @dite ℝ (∃ i : Set.Iio α, lseq i = l) (Classical.propDecidable _)
          (fun h ↦ cseq (Classical.choose h)) (fun _ ↦ 0)) at hspec
  refine ⟨fun l ↦ ?_, ?_⟩
  · rw [hspec.2.2 l]
    by_cases hcf : f.coeff l = 0
    · have hnex : ¬ ∃ i : Set.Iio α, lseq i = l := by
        rintro ⟨i, hi⟩
        dsimp [lseq] at hi
        rw [← hi] at hcf
        exact (enum i).2 hcf
      rw [dite_eq_right hnex, hcf]
    · let suppEl : Supp := ⟨l, hcf⟩
      let i₀ : Set.Iio α := enum.symm suppEl
      have hi₀ : lseq i₀ = l := by
        dsimp [lseq, i₀]
        exact congrArg Subtype.val (enum.apply_symm_apply suppEl)
      have hex : ∃ i : Set.Iio α, lseq i = l := ⟨i₀, hi₀⟩
      rw [dite_eq_left hex]
      have hidx_eq : Classical.choose hex = i₀ :=
        hlseq_anti.injective ((Classical.choose_spec hex).trans hi₀.symm)
      rw [hidx_eq]
      dsimp [cseq, i₀]
      rw [enum.apply_symm_apply]
  · rcases eq_or_ne (realizeFunctionCoeffOfSaturated K hsat f) 0 with h0 | hne
    · rw [h0, ArchimedeanClass.mk_zero]
      exact lt_top_iff_ne_top.mpr (by simp)
    · have hlen_pos : (0 : Ordinal.{u}) < decompositionLength K
          (realizeFunctionCoeffOfSaturated K hsat f) := by
        by_contra hle0
        have h0_eq : decompositionLength K (realizeFunctionCoeffOfSaturated K hsat f) = 0 :=
          nonpos_iff_eq_zero.mp (not_lt.mp hle0)
        have hrem0 := remSeq_decompositionLength K (realizeFunctionCoeffOfSaturated K hsat f)
        rw [h0_eq, remSeq_zero] at hrem0
        exact hne hrem0
      have hα_pos : (0 : Ordinal.{u}) < α := hspec.1 ▸ hlen_pos
      have hcl0 : archClassOf (realizeFunctionCoeffOfSaturated K hsat f) = lseq ⟨0, hα_pos⟩ := by
        have h0 := (hspec.2.1 0 hα_pos).1
        rw [classSeq_def, remSeq_zero] at h0
        exact h0
      have hlt_one : lseq ⟨0, hα_pos⟩ < archClassOne K := by
        by_contra hge
        push Not at hge
        exact (enum ⟨0, hα_pos⟩).2 (f.coeff_eq_zero_of_ge _ hge)
      change 0 < OrderDual.ofDual (archClassOf (realizeFunctionCoeffOfSaturated K hsat f))
      rw [hcl0]
      exact OrderDual.toDual_lt_toDual.mp hlt_one

/-- Realizes any $f \in \mathcal{F}_M$ as a point $x \in Y_M$ when $M$ is saturated
(`main.tex:700`). -/
noncomputable def functionDataToGalaxyOfSaturated
    (hsat : nonstandardRealLanguage.IsSaturated K) {ε : K}
    (f : AsymptoticFunctionData K ε) : HyperbolicFiniteGalaxy K ε := by
  let ρ : K := -NonstandardRealExt.starLog |archRep K f.lowerClass|
  have hρ_nonneg : 0 ≤ ρ := by
    have hrep0 : archRep K f.lowerClass ≠ 0 :=
      archRep_ne_zero_of_ne_bot f.bot_lt_lowerClass.ne'
    have hle1 : |archRep K f.lowerClass| ≤ 1 := by
      rcases eq_or_lt_of_le f.lowerClass_le_one with heq | hlt'
      · rw [heq, archRep_one, abs_one]
      · have hlt_abs := abs_lt_of_archClassOf_lt
          ((archClassOf_archRep_of_ne_bot f.bot_lt_lowerClass.ne').symm ▸ hlt')
        rw [abs_one] at hlt_abs
        exact hlt_abs.le
    have hlog_le : NonstandardRealExt.starLog |archRep K f.lowerClass| ≤ 0 := by
      rw [← NonstandardRealExt.starLog_one]
      exact NonstandardRealExt.starLog_le_starLog (abs_pos.mpr hrep0) hle1
    dsimp [ρ]; linarith
  have hρ_gal : 0 ≤ ArchimedeanClass.mk (ε * ρ) := by
    have hprod : ε * ρ = -ε * NonstandardRealExt.starLog |archRep K f.lowerClass| := by
      dsimp [ρ]; ring
    rw [hprod]
    exact f.finite_height
  let δ : K := realizeFunctionCoeffOfSaturated K hsat f
  have hδ_inf : 0 < ArchimedeanClass.mk δ :=
    (realizeFunctionCoeffOfSaturated_spec K hsat f).2
  let r₀ : ℝ := angleLiftIco f.leadingAngle
  have hr₀_mem : r₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := angleLiftIco_mem f.leadingAngle
  have hδ_abs_lt : |δ| < NonstandardRealExt.toReal (K := K) (2 * Real.pi) := by
    have hlt : archClassOf δ <
        archClassOf (NonstandardRealExt.toReal (K := K) (2 * Real.pi)) := by
      rw [archClassOf_lt_iff,
        NonstandardRealExt.archimedeanClassMk_toReal (K := K) Real.two_pi_pos.ne']
      exact hδ_inf
    have habs := abs_lt_of_archClassOf_lt hlt
    rw [abs_of_pos (two_pi_toReal_pos K)] at habs
    exact habs
  have hδ_bounds :
      -(NonstandardRealExt.toReal (K := K) (2 * Real.pi)) < δ ∧
      δ < NonstandardRealExt.toReal (K := K) (2 * Real.pi) :=
    abs_lt.mp hδ_abs_lt
  let x : K :=
    if NonstandardRealExt.toReal (K := K) r₀ + δ < 0 then
      NonstandardRealExt.toReal (K := K) (2 * Real.pi) + δ
    else
      NonstandardRealExt.toReal (K := K) r₀ + δ
  have hx_mem : x ∈ Set.Ico (0 : K) (NonstandardRealExt.toReal (K := K) (2 * Real.pi)) := by
    dsimp [x]
    split_ifs with hneg
    · refine ⟨by linarith [hδ_bounds.1], ?_⟩
      have hr₀_nonneg : (0 : K) ≤ NonstandardRealExt.toReal (K := K) r₀ := by
        rw [← map_zero NonstandardRealExt.toReal]
        exact NonstandardRealExt.toReal.monotone' hr₀_mem.1
      have hδ_neg : δ < 0 := by linarith
      linarith
    · push Not at hneg
      refine ⟨hneg, ?_⟩
      have hδ_lt_diff : δ < NonstandardRealExt.toReal (K := K) (2 * Real.pi) -
          NonstandardRealExt.toReal (K := K) r₀ := by
        have hlt : archClassOf δ <
            archClassOf (NonstandardRealExt.toReal (K := K) (2 * Real.pi - r₀)) := by
          rw [archClassOf_lt_iff,
            NonstandardRealExt.archimedeanClassMk_toReal (K := K) (by linarith [hr₀_mem.2])]
          exact hδ_inf
        have habs := abs_lt_of_archClassOf_lt hlt
        have hpos_diff : (0 : K) < NonstandardRealExt.toReal (K := K) (2 * Real.pi - r₀) := by
          rw [← map_zero NonstandardRealExt.toReal]
          exact NonstandardRealExt.toReal.monotone'.strictMono_of_injective
            NonstandardRealExt.toReal.injective (by linarith [hr₀_mem.2])
        rw [abs_of_pos hpos_diff, map_sub] at habs
        exact (abs_lt.mp habs).2
      linarith
  exact ⟨⟨⟨ρ, ⟨x, hx_mem⟩⟩, hρ_nonneg⟩, hρ_gal⟩

/-- `toAsymptoticFunctionData` recovers $f$ on `functionDataToGalaxyOfSaturated`. -/
theorem toAsymptoticFunctionData_functionDataToGalaxyOfSaturated
    (hsat : nonstandardRealLanguage.IsSaturated K)
    {ε : K} (hε_inf : 0 < ArchimedeanClass.mk ε)
    (f : AsymptoticFunctionData K ε) :
    let g := toAsymptoticFunctionData K hε_inf
      (functionDataToGalaxyOfSaturated K hsat f)
    g.lowerClass = f.lowerClass ∧
    g.leadingAngle = f.leadingAngle ∧
    ∀ l : ArchClassGroup K, g.coeff l = f.coeff l := by
  intro g
  have hlow_eq : g.lowerClass = f.lowerClass := by
    have hrep0 : archRep K f.lowerClass ≠ 0 :=
      archRep_ne_zero_of_ne_bot f.bot_lt_lowerClass.ne'
    have hexp_eq :
        NonstandardRealExt.starExp (-(-NonstandardRealExt.starLog |archRep K f.lowerClass|)) =
          |archRep K f.lowerClass| := by
      rw [neg_neg]
      exact NonstandardRealExt.starExp_starLog (abs_pos.mpr hrep0)
    have hcl_abs : archClassOf |archRep K f.lowerClass| = archClassOf (archRep K f.lowerClass) := by
      apply OrderDual.ofDual.injective
      exact mk_abs _
    change archClassOf
      (NonstandardRealExt.starExp (-(-NonstandardRealExt.starLog |archRep K f.lowerClass|))) =
      f.lowerClass
    rw [hexp_eq, hcl_abs, archClassOf_archRep_of_ne_bot f.bot_lt_lowerClass.ne']
  let r₀ : ℝ := angleLiftIco f.leadingAngle
  let δ : K := realizeFunctionCoeffOfSaturated K hsat f
  have hδ_inf : 0 < ArchimedeanClass.mk δ :=
    (realizeFunctionCoeffOfSaturated_spec K hsat f).2
  have hδ_std : stdPart δ = 0 := stdPart_eq_zero.mpr hδ_inf.ne'
  have hlift_eq :
      circleLift K (functionDataToGalaxyOfSaturated K hsat f).1.1.2 =
      if NonstandardRealExt.toReal (K := K) r₀ + δ < 0 then
        NonstandardRealExt.toReal (K := K) (2 * Real.pi) + δ
      else
        NonstandardRealExt.toReal (K := K) r₀ + δ := rfl
  have hang_eq : g.leadingAngle = f.leadingAngle := by
    change ((stdPart (circleLift K
      (functionDataToGalaxyOfSaturated K hsat f).1.1.2) : ℝ) : AddCircle (2 * Real.pi)) =
      f.leadingAngle
    rw [hlift_eq]
    split_ifs with hneg
    · rw [stdPart_add (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _) hδ_inf.le,
        NonstandardRealExt.stdPart_toReal, hδ_std, add_zero]
      have hst_r₀ : r₀ = 0 := by
        have hlt_0 : stdPart (NonstandardRealExt.toReal (K := K) r₀ + δ) ≤ 0 :=
          stdPart_nonpos hneg.le
        rw [stdPart_add (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _) hδ_inf.le,
          NonstandardRealExt.stdPart_toReal, hδ_std, add_zero] at hlt_0
        linarith [(angleLiftIco_mem f.leadingAngle).1]
      rw [← angleLiftIco_coe f.leadingAngle]
      change ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (r₀ : AddCircle (2 * Real.pi))
      rw [hst_r₀, QuotientAddGroup.mk_zero]
      exact AddCircle.coe_period (2 * Real.pi)
    · rw [stdPart_add (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _) hδ_inf.le,
        NonstandardRealExt.stdPart_toReal, hδ_std, add_zero]
      exact angleLiftIco_coe f.leadingAngle
  have hinf_eq :
      circleInfinitesimalPart K (functionDataToGalaxyOfSaturated K hsat f).1.1.2 = δ := by
    rw [circleInfinitesimalPart_def, hlift_eq]
    split_ifs with hneg
    · rw [stdPart_add (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _) hδ_inf.le,
        NonstandardRealExt.stdPart_toReal, hδ_std, add_zero]
      ring
    · rw [stdPart_add (NonstandardRealExt.archimedeanClassMk_toReal_nonneg _) hδ_inf.le,
        NonstandardRealExt.stdPart_toReal, hδ_std, add_zero]
      ring
  refine ⟨hlow_eq, hang_eq, fun l ↦ ?_⟩
  change (if g.lowerClass ≤ l then
    circleSpectralCoeff K (functionDataToGalaxyOfSaturated K hsat f).1.1.2 l else 0) = f.coeff l
  rw [hlow_eq, circleSpectralCoeff_def, hinf_eq]
  by_cases hle : f.lowerClass ≤ l
  · rw [ite_eq_left hle]
    by_cases hl1 : l < archClassOne K
    · rw [ite_eq_left hl1]
      exact (realizeFunctionCoeffOfSaturated_spec K hsat f).1 l
    · rw [ite_eq_right hl1]
      exact (f.coeff_eq_zero_of_ge l (not_lt.mp hl1)).symm
  · rw [ite_eq_right hle]
    exact (f.coeff_eq_zero_of_lt l (not_le.mp hle)).symm

/-- Canonical isometric equivalence $\mathcal{H}_{0, M} \simeqᵢ \mathcal{F}_M$ for any saturated
model $M$ and any positive infinitesimal $\varepsilon \in {}^*\mathbb{R}_M$ (`main.tex:700`). -/
noncomputable def saturated_hyperbolicAsympEquivTreeSpace
    (hsat : nonstandardRealLanguage.IsSaturated K)
    {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε) :
    HyperbolicAsympSpace K hε_pos hε_inf ≃ᵢ AsymptoticTreeSpace K hε_pos hε_inf where
  toEquiv := Equiv.ofBijective (hyperbolicToTreeSpace K hε_pos hε_inf)
    ⟨(theorem_4_1_isometry K hε_pos hε_inf).injective, fun y ↦ by
      obtain ⟨f, rfl⟩ := @SeparationQuotient.surjective_mk _
        (pseudoMetricSpaceAsymptoticFunctionData K
          hε_pos hε_inf).toUniformSpace.toTopologicalSpace y
      let x := functionDataToGalaxyOfSaturated K hsat f
      refine ⟨HyperbolicAsympSpace.mk K hε_pos hε_inf x, ?_⟩
      change AsymptoticTreeSpace.mk K hε_pos hε_inf
        (toAsymptoticFunctionData K hε_inf x) =
        AsymptoticTreeSpace.mk K hε_pos hε_inf f
      rw [← dist_eq_zero, AsymptoticTreeSpace.dist_mk, treePseudoDist_def]
      have hx :=
        toAsymptoticFunctionData_functionDataToGalaxyOfSaturated K hsat hε_inf f
      set g := toAsymptoticFunctionData K hε_inf x
      have hbr : treeBranchHeight K ε g f = heightOfClass K ε f.lowerClass := by
        refine le_antisymm ?_ ?_
        · exact (treeBranchHeight_le_min K hε_pos hε_inf g f).trans (min_le_right _ _)
        · rw [treeBranchHeight_def, ite_eq_right (not_not.mpr hx.2.1)]
          refine le_csSup ⟨min (heightOfClass K ε g.lowerClass) (heightOfClass K ε f.lowerClass),
            fun _ hh ↦ hh.2.1⟩ ?_
          refine ⟨heightOfClass_nonneg K hε_pos hε_inf f.bot_lt_lowerClass f.lowerClass_le_one,
            le_min (hx.1 ▸ le_rfl) le_rfl, fun l _ _ _ ↦ hx.2.2 l⟩
      rw [hx.1, hbr]; ring⟩
  isometry_toFun := theorem_4_1_isometry K hε_pos hε_inf

theorem saturated_hyperbolicAsympEquivTreeSpace_apply
    (hsat : nonstandardRealLanguage.IsSaturated K)
    {ε : K} (hε_pos : 0 < ε) (hε_inf : 0 < ArchimedeanClass.mk ε)
    (x : HyperbolicAsympSpace K hε_pos hε_inf) :
    saturated_hyperbolicAsympEquivTreeSpace K hsat hε_pos hε_inf x =
      hyperbolicToTreeSpace K hε_pos hε_inf x := rfl

end SaturatedModel

end Papers.arxiv_2604_13089
