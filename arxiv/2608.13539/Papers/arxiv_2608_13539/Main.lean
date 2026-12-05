module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "HRT
   counterexamples with exponential tails", arXiv:2608.13539, https://arxiv.org/abs/2608.13539.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13539.ZakTransform

import Papers.arxiv_2608_13539.Step1Sharp
import Papers.arxiv_2608_13539.Step2Density
import Papers.arxiv_2608_13539.Step2FixedPoint
import Papers.arxiv_2608_13539.Step3Scalar

/-!
# Main Theorems and HRT Refutation (`arXiv:2608.13539`)

Completion of the formalization of *HRT counterexamples with exponential tails*
(`arXiv:2608.13539`, Sections 1, 2.4, and 3):

* `thm_transform`: for every Diophantine pair `(α, β) ∈ ℝ²`, there exist a nowhere-zero
  strip-holomorphic vector-Zak section `F`, a finite set `I ⊆ ℤ × ℤ`, and coefficients
  `a : ℤ × ℤ → ℂ` solving
  `exp(2π i β x) • F(x - α, ω - 2β) = ∑ (m, n) ∈ I, a(m, n) • L_{m,n}(x, ω) F(x, ω)`.
* `thm_main`: inverse vector-Zak transfer yields a nonzero Schwartz function `f ∈ S_1^1(ℝ)`
  whose shift `π(α, β) f` lies in the finite linear span of `{π(m, n / 2) f : (m, n) ∈ I}`
  both pointwise on `ℝ` and in `L²(ℝ, ℂ)`.
* `exists_gelfandShilovS11_hrt_counterexample` and `not_hrtConjecture`: instantiating at the
  Diophantine pair `(2^(1/3), 2^(2/3))` produces an explicit injective finite family of shifts of
  a nonzero `f ∈ S_1^1(ℝ)` that is `ℂ`-linearly dependent in `L²(ℝ, ℂ)`, refuting
  `HRTConjecture`.
* `thm_transform_cbrtTwo_cbrtFour`: concrete intended-domain witness check verifying joint
  inhabitation and nonempty shift configuration at `(2^(1/3), 2^(2/3))`.

## Source correspondence

From `hrt_exp.tex` (`arXiv:2608.13539`):
* Section 2.4 & Section 3: `thm_transform`.
* Section 1 & Section 2.4: `thm_main`,
  `exists_gelfandShilovS11_hrt_counterexample`, `not_hrtConjecture`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Nat SchwartzMap

namespace Papers.arxiv_2608_13539

private lemma mulVec2_sum {ι : Type*} (s : Finset ι) (M : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    mulVec2 (∑ i ∈ s, M i) v = ∑ i ∈ s, mulVec2 (M i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, add_mulVec2, ih, Finset.sum_insert hi]

private lemma coeFn_sum_timeFreqShiftLp (I : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) (f : 𝓢(ℝ, ℂ)) :
    (⇑(∑ mn ∈ I, a mn • Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2)
      (f.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ ∑ mn ∈ I, a mn * Gabor.timeFreqShiftFun (mn.1 : ℝ) ((mn.2 : ℝ) / 2) f t := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MeasureTheory.Lp.coeFn_zero ℂ 2 volume
  | @insert mn J hmn ih =>
    rw [Finset.sum_insert hmn]
    have htoLp : f.toLp 2 volume = (f.memLp 2 volume).toLp ⇑f := rfl
    have hae1 : (⇑(a mn • Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2)
        (f.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
        fun t ↦ a mn * Gabor.timeFreqShiftFun (mn.1 : ℝ) ((mn.2 : ℝ) / 2) f t := by
      filter_upwards [Lp.coeFn_smul (a mn)
        (Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2) (f.toLp 2 volume)),
        Gabor.coeFn_timeFreqShiftLp_toLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2)
          (f.memLp 2 volume)] with t h1 h2
      rw [htoLp] at h1 ⊢
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [Lp.coeFn_add (a mn • Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2)
      (f.toLp 2 volume)) (∑ p ∈ J, a p • Gabor.timeFreqShiftLp (p.1 : ℝ) ((p.2 : ℝ) / 2)
      (f.toLp 2 volume)), hae1, ih] with t hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, Finset.sum_insert hmn]

/-- Transform-domain main theorem (`thm:transform`): for every Diophantine pair `(α, β)`, there
exist a nowhere-zero strip-holomorphic vector-Zak section `F`, a finite index set `I ⊆ ℤ × ℤ`,
and coefficients `a : ℤ × ℤ → ℂ` such that
`exp(2π i β x) • F(x - α, ω - 2β) = ∑ (m, n) ∈ I, a(m, n) • L_{m,n}(x, ω) F(x, ω)` for all
`x, ω : ℝ`. -/
theorem thm_transform {α β : ℝ} (h : IsDiophantinePair (α, β)) :
    ∃ (F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)) (I : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ),
      F ≠ 0 ∧ (∀ x ω : ℝ, F x ω ≠ 0) ∧ IsStripHoloSection F ∧
        ∀ x ω : ℝ,
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (x : ℂ)) •
              F (x - α) (ω - 2 * β) =
            ∑ mn ∈ I, a mn • mulVec2 (vectorZakMode mn.1 mn.2 x ω) (F x ω) := by
  let ρ' : ℝ := rhoSharp / 2
  have hρ' : 0 < ρ' := half_pos rhoSharp_pos
  have hρ'Sharp : ρ' < rhoSharp := half_lt_self rhoSharp_pos
  obtain ⟨η, hη, hlem⟩ := lem_invariant_line α β hρ' hρ'Sharp one_pos
  obtain ⟨I, a₀, happrox⟩ := prop_density (isStripHoloMultiplier_ASharp α β).isVectorZakMultiplier
    rhoSharp_pos (differentiableOn_ASharpHolo α β) (ASharpHolo_realPt α β)
    (fun z _ ↦ ASharpHolo_add_single_zero α β z)
    (fun z _ ↦ ASharpHolo_add_single_one α β z) hρ' hρ'Sharp hη
  let Atilde : (Fin 2 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun z ↦ ∑ mn ∈ I, a₀ mn • vectorZakModeC mn.1 mn.2 z
  have hAdiff_all : Differentiable ℂ Atilde :=
    Differentiable.fun_sum fun mn _ ↦
      (differentiable_const (a₀ mn)).smul (differentiable_vectorZakModeC mn.1 mn.2)
  have hAdiff : DifferentiableOn ℂ Atilde (omegaStrip ρ') := hAdiff_all.differentiableOn
  have hAqp1 : ∀ z ∈ omegaStrip ρ', Atilde (z + Pi.single 0 1) = pauliZ * Atilde z * pauliZ := by
    intro z _
    dsimp only [Atilde]
    simp_rw [vectorZakModeC_add_single_zero, Matrix.mul_sum, Matrix.sum_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc]
  have hAqp2 : ∀ z ∈ omegaStrip ρ', Atilde (z + Pi.single 1 1) = pauliX * Atilde z * pauliX := by
    intro z _
    dsimp only [Atilde]
    simp_rw [vectorZakModeC_add_single_one, Matrix.mul_sum, Matrix.sum_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc]
  have hAbdd : stripBounded ρ' Atilde :=
    stripBounded_of_continuousOn_closure (lt_add_one ρ') hAdiff_all.continuous.continuousOn
  have hAclose : stripNorm ρ' (fun z ↦ Atilde z - ASharpHolo α β z) < η := by
    have hneg : (fun z ↦ Atilde z - ASharpHolo α β z) =
        fun z ↦ -(ASharpHolo α β z - ∑ mn ∈ I, a₀ mn • vectorZakModeC mn.1 mn.2 z) := by
      funext z; dsimp only [Atilde]; rw [neg_sub]
    rw [hneg, stripNorm_neg]
    exact happrox
  obtain ⟨FFlatHolo, q, _, hFFlat_diff, hFFlat_ne, hFFlat_qp1, hFFlat_qp2,
      hq_diff, hq_qp1, hq_qp2, _, hq_ball, hq_eig⟩ :=
    hlem Atilde hAdiff hAqp1 hAqp2 hAbdd hAclose
  obtain ⟨ρ'', hρ''_pos, hρ''_le, hScal, c, hc_ne, hh_diff, hh_ne, hh_qp1, hh_qp2, hh_eq⟩ :=
    exists_scalar_holo_eq (isDiophantinePair_double_snd h) hρ' hq_diff hq_qp1 hq_qp2 hq_ball
  let Ftilde : (Fin 2 → ℂ) → EuclideanSpace ℂ (Fin 2) := fun z ↦ hScal z • FFlatHolo z
  let F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2) := fun x ω ↦ Ftilde (realPt x ω)
  have hF_holo : IsStripHoloSection F := by
    refine isStripHoloSection_of_holoExt hρ''_pos
      (hh_diff.smul (hFFlat_diff.mono (omegaStrip_mono hρ''_le))) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · have hz' : z ∈ omegaStrip ρ' := omegaStrip_mono hρ''_le hz
      dsimp only [Ftilde]
      rw [hh_qp1 z hz, hFFlat_qp1 z hz', mulVec2_smul, smul_comm]
    · have hz' : z ∈ omegaStrip ρ' := omegaStrip_mono hρ''_le hz
      dsimp only [Ftilde]
      rw [hh_qp2 z hz, hFFlat_qp2 z hz', mulVec2_smul]
  have hF_pt_ne : ∀ x ω : ℝ, F x ω ≠ 0 := fun x ω ↦ by
    have hz : realPt x ω ∈ omegaStrip ρ'' := realPt_mem_omegaStrip hρ''_pos x ω
    exact smul_ne_zero (hh_ne _ hz) (hFFlat_ne _ (omegaStrip_mono hρ''_le hz))
  have hF_ne : F ≠ 0 := fun h0 ↦ hF_pt_ne 0 0 (by simp [h0])
  refine ⟨F, I, fun mn ↦ c * a₀ mn, hF_ne, hF_pt_ne, hF_holo, fun x ω ↦ ?_⟩
  let z : Fin 2 → ℂ := realPt x ω
  have hz : z ∈ omegaStrip ρ'' := realPt_mem_omegaStrip hρ''_pos x ω
  have hz' : z ∈ omegaStrip ρ' := omegaStrip_mono hρ''_le hz
  have htau : (fun i : Fin 2 ↦ if i = 0 then (α : ℂ) else ((2 * β : ℝ) : ℂ)) =
      realPt α (2 * β) := by
    ext i; fin_cases i <;> simp
  have hh_eq_z := hh_eq z hz
  rw [htau] at hh_eq_z
  have hstep : Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (x : ℂ)) •
      F (x - α) (ω - 2 * β) = (c * hScal z) • mulVec2 (Atilde z) (FFlatHolo z) := by
    calc Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (x : ℂ)) • F (x - α) (ω - 2 * β)
        = hScal (z - realPt α (2 * β)) •
            (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z 0) •
              FFlatHolo (z - realPt α (2 * β))) := by
            dsimp only [F, Ftilde, z]
            rw [realPt_sub, realPt_zero, smul_comm]
      _ = hScal (z - realPt α (2 * β)) • (q z • mulVec2 (Atilde z) (FFlatHolo z)) := by
            rw [hq_eig z hz']
      _ = (q z * hScal (z - realPt α (2 * β))) • mulVec2 (Atilde z) (FFlatHolo z) := by
            rw [smul_smul, mul_comm]
      _ = (c * hScal z) • mulVec2 (Atilde z) (FFlatHolo z) := by rw [hh_eq_z]
  rw [hstep, show (c * hScal z) • mulVec2 (Atilde z) (FFlatHolo z) =
      c • mulVec2 (Atilde z) (F x ω) by
    dsimp only [F, Ftilde, z]; rw [mulVec2_smul, smul_smul]]
  dsimp only [Atilde]
  rw [mulVec2_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun mn _ ↦ ?_
  rw [smul_mulVec2, smul_smul, vectorZakMode_def, vectorZakModeC_def]
  dsimp only [z]
  rw [realPt_zero, realPt_one]

/-- Main theorem (`thm:main`): for every Diophantine pair `(α, β)`, there exist a nonzero
Schwartz function `f ∈ S_1^1(ℝ)`, a finite index set `I ⊆ ℤ × ℤ`, and coefficients
`a : ℤ × ℤ → ℂ` such that `π(α, β) f = ∑ (m, n) ∈ I, a(m, n) π(m, n / 2) f` both pointwise
on `ℝ` and in `L²(ℝ, ℂ)`. -/
theorem thm_main {α β : ℝ} (h : IsDiophantinePair (α, β)) :
    ∃ (f : 𝓢(ℝ, ℂ)) (I : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ),
      (f : ℝ → ℂ) ≠ 0 ∧ f.toLp 2 volume ≠ 0 ∧ IsGelfandShilovS11 f ∧
        (∀ t : ℝ, Gabor.timeFreqShiftFun α β f t =
          ∑ mn ∈ I, a mn * Gabor.timeFreqShiftFun (mn.1 : ℝ) ((mn.2 : ℝ) / 2) f t) ∧
        Gabor.timeFreqShiftLp α β (f.toLp 2 volume) =
          ∑ mn ∈ I, a mn • Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2) (f.toLp 2 volume) := by
  obtain ⟨F, I, a, _, hF_pt, hF_holo, hid⟩ := thm_transform h
  obtain ⟨f, hf_vz, _⟩ := existsUnique_schwartz_vectorZak_eq hF_holo.isVectorZakSection
  have hf_gs : IsGelfandShilovS11 f := isGelfandShilovS11_of_stripHolo hF_holo hf_vz
  have hf_ne : (f : ℝ → ℂ) ≠ 0 := by
    intro hf0
    have h0 := hf_vz 0 0
    rw [hf0, vectorZak_zero] at h0
    exact hF_pt 0 0 h0.symm
  have hflp_ne : f.toLp 2 volume ≠ 0 := by
    intro hlp0
    have hae : (f : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) := by
      filter_upwards [(f.memLp 2 volume).coeFn_toLp, MeasureTheory.Lp.coeFn_zero ℂ 2 volume]
        with t ht1 ht2
      change (⇑(f.toLp 2 volume) : ℝ → ℂ) t = ⇑f t at ht1
      rw [hlp0, ht2] at ht1
      exact ht1.symm
    exact hf_ne ((f.continuous.ae_eq_iff_eq volume continuous_zero).mp hae)
  have hlp_eq : Gabor.timeFreqShiftLp α β (f.toLp 2 volume) =
      ∑ mn ∈ I, a mn • Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2) (f.toLp 2 volume) :=
    timeFreqShiftLp_eq_sum_of_vectorZak_eq hf_vz α β I a hid
  have hpt_eq : ∀ t : ℝ, Gabor.timeFreqShiftFun α β f t =
      ∑ mn ∈ I, a mn * Gabor.timeFreqShiftFun (mn.1 : ℝ) ((mn.2 : ℝ) / 2) f t := by
    have hcont_tfs : ∀ x y : ℝ, Continuous (Gabor.timeFreqShiftFun x y f) := fun x y ↦ by
      have hfun : Gabor.timeFreqShiftFun x y f = fun t : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (y : ℂ) * (t : ℂ)) * f (t - x) :=
        funext (Gabor.timeFreqShiftFun_apply x y f)
      rw [hfun]
      exact ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal))).mul
        (f.continuous.comp (continuous_sub_right x)))
    have hrhs_cont : Continuous
        (fun t : ℝ ↦ ∑ mn ∈ I, a mn * Gabor.timeFreqShiftFun (mn.1 : ℝ) ((mn.2 : ℝ) / 2) f t) :=
      continuous_finsetSum I fun mn _ ↦ continuous_const.mul (hcont_tfs _ _)
    have hae : Gabor.timeFreqShiftFun α β f =ᵐ[volume]
        fun t ↦ ∑ mn ∈ I, a mn * Gabor.timeFreqShiftFun (mn.1 : ℝ) ((mn.2 : ℝ) / 2) f t := by
      have htoLp : f.toLp 2 volume = (f.memLp 2 volume).toLp ⇑f := rfl
      filter_upwards [Gabor.coeFn_timeFreqShiftLp_toLp α β (f.memLp 2 volume),
        coeFn_sum_timeFreqShiftLp I a f] with t ht1 ht2
      rw [← htoLp, hlp_eq] at ht1
      exact ht1.symm.trans ht2
    intro t
    exact congrFun (((hcont_tfs α β).ae_eq_iff_eq volume hrhs_cont).mp hae) t
  exact ⟨f, I, a, hf_ne, hflp_ne, hf_gs, hpt_eq, hlp_eq⟩

/-- Explicit Gelfand–Shilov HRT counterexample: instantiating `thm_main` at the Diophantine pair
`(2^(1/3), 2^(2/3))` produces a nonzero function `f ∈ S_1^1(ℝ)` and a finite injective family
`z : Fin N → ℝ × ℝ` whose time-frequency shifts in `L²(ℝ, ℂ)` are linearly dependent. -/
theorem exists_gelfandShilovS11_hrt_counterexample :
    ∃ (f : 𝓢(ℝ, ℂ)) (N : ℕ) (z : Fin N → ℝ × ℝ),
      (f : ℝ → ℂ) ≠ 0 ∧ f.toLp 2 volume ≠ 0 ∧ IsGelfandShilovS11 f ∧
        Function.Injective z ∧
        ¬ LinearIndependent ℂ
          (fun i : Fin N ↦ Gabor.timeFreqShiftLp (z i).1 (z i).2 (f.toLp 2 volume)) := by
  let α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  let β : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3)
  have hdioph : IsDiophantinePair (α, β) := isDiophantinePair_cbrtTwo_cbrtFour
  obtain ⟨f, I, a, hf_ne, hflp_ne, hf_gs, _, hlp⟩ := thm_main hdioph
  let e : ↥I ≃ Fin I.card := I.equivFin
  let z : Fin (I.card + 1) → ℝ × ℝ :=
    Fin.cases (α, β) (fun i ↦ (((e.symm i).1.1 : ℝ), ((e.symm i).1.2 : ℝ) / 2))
  have hz_inj : Function.Injective z := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso
        exact not_mem_int_prod_halfInt_of_isDiophantinePair hdioph
          ⟨(e.symm j').1.1, (e.symm j').1.2, by simpa [z] using hij⟩
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        exfalso
        exact not_mem_int_prod_halfInt_of_isDiophantinePair hdioph
          ⟨(e.symm i').1.1, (e.symm i').1.2, by simpa [z] using hij.symm⟩
      | succ j' =>
        have hpair : (((e.symm i').1.1 : ℝ), ((e.symm i').1.2 : ℝ) / 2) =
            (((e.symm j').1.1 : ℝ), ((e.symm j').1.2 : ℝ) / 2) := by
          simpa [z] using hij
        rcases Prod.mk.injEq _ _ _ _ |>.mp hpair with ⟨h1, h2⟩
        have h1' : (e.symm i').1.1 = (e.symm j').1.1 := Int.cast_injective h1
        have h2' : (e.symm i').1.2 = (e.symm j').1.2 :=
          Int.cast_injective (by linarith : ((e.symm i').1.2 : ℝ) = ((e.symm j').1.2 : ℝ))
        have hsub : e.symm i' = e.symm j' := Subtype.ext (Prod.ext h1' h2')
        exact congrArg Fin.succ (e.symm.injective hsub)
  refine ⟨f, I.card + 1, z, hf_ne, hflp_ne, hf_gs, hz_inj, fun hlin ↦ ?_⟩
  let c : Fin (I.card + 1) → ℂ := Fin.cases (-1 : ℂ) (fun i ↦ a (e.symm i).1)
  have hsum_tail :
      (∑ i : Fin I.card,
        a (e.symm i).1 •
          Gabor.timeFreqShiftLp ((e.symm i).1.1 : ℝ) (((e.symm i).1.2 : ℝ) / 2)
            (f.toLp 2 volume)) =
        ∑ mn ∈ I, a mn • Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2) (f.toLp 2 volume) := by
    rw [Fintype.sum_equiv e.symm _ (fun mn : ↥I ↦
      a mn.1 • Gabor.timeFreqShiftLp (mn.1.1 : ℝ) ((mn.1.2 : ℝ) / 2) (f.toLp 2 volume))
      (fun _ ↦ rfl)]
    exact Finset.sum_coe_sort I
      (fun mn ↦ a mn • Gabor.timeFreqShiftLp (mn.1 : ℝ) ((mn.2 : ℝ) / 2) (f.toLp 2 volume))
  have hsum :
      (∑ i : Fin (I.card + 1),
        c i • Gabor.timeFreqShiftLp (z i).1 (z i).2 (f.toLp 2 volume)) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [c, z, Fin.cases_zero, Fin.cases_succ, neg_one_smul]
    rw [hsum_tail, ← hlp, neg_add_cancel]
  have hc0 := Fintype.linearIndependent_iff.mp hlin c hsum 0
  simp only [c, Fin.cases_zero] at hc0
  norm_num at hc0

/-- Disproof of the Heil–Ramanathan–Topiwala conjecture (`HRTConjecture`): there exists a
nonzero function in `L²(ℝ, ℂ)` (in fact in `S_1^1(ℝ)`) with linearly dependent distinct
time-frequency shifts. -/
theorem not_hrtConjecture : ¬ HRTConjecture := by
  intro hhrt
  obtain ⟨f, N, z, _, hflp_ne, _, hz_inj, hnot⟩ := exists_gelfandShilovS11_hrt_counterexample
  exact hnot (hrtConjecture_iff.mp hhrt (f.toLp 2 volume) hflp_ne N z hz_inj)

/-- Intended-domain witness check at the concrete Diophantine pair `(2^(1/3), 2^(2/3))`:
all outputs of `thm_transform` are jointly realized with a nonempty shift index set `I`
avoiding the Diophantine point `(2^(1/3), 2^(2/3))`. -/
theorem thm_transform_cbrtTwo_cbrtFour :
    ∃ (F : ℝ → ℝ → EuclideanSpace ℂ (Fin 2)) (I : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ),
      I.Nonempty ∧ F ≠ 0 ∧ (∀ x ω : ℝ, F x ω ≠ 0) ∧ IsStripHoloSection F ∧
        (∀ mn ∈ I, ((mn.1 : ℝ), (mn.2 : ℝ) / 2) ≠
          ((2 : ℝ) ^ ((1 : ℝ) / 3), (2 : ℝ) ^ ((2 : ℝ) / 3))) ∧
        ∀ x ω : ℝ,
          Complex.exp (2 * Real.pi * Complex.I *
              (((2 : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (x : ℂ)) •
              F (x - (2 : ℝ) ^ ((1 : ℝ) / 3)) (ω - 2 * (2 : ℝ) ^ ((2 : ℝ) / 3)) =
            ∑ mn ∈ I, a mn • mulVec2 (vectorZakMode mn.1 mn.2 x ω) (F x ω) := by
  have hdioph := isDiophantinePair_cbrtTwo_cbrtFour
  obtain ⟨F, I, a, hF_ne, hF_pt, hF_holo, hid⟩ := thm_transform hdioph
  have hI_ne : I.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have h0 := hid 0 0
    simp only [hEmp, Finset.sum_empty] at h0
    exact smul_ne_zero (Complex.exp_ne_zero _) (hF_pt _ _) h0
  have havoid : ∀ mn ∈ I, ((mn.1 : ℝ), (mn.2 : ℝ) / 2) ≠
      ((2 : ℝ) ^ ((1 : ℝ) / 3), (2 : ℝ) ^ ((2 : ℝ) / 3)) := fun mn _ heq ↦
    not_mem_int_prod_halfInt_of_isDiophantinePair hdioph ⟨mn.1, mn.2, heq.symm⟩
  exact ⟨F, I, a, hI_ne, hF_ne, hF_pt, hF_holo, havoid, hid⟩

end Papers.arxiv_2608_13539
