module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Papers.arxiv_2606_26065.BorelCantelliAssembly
public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.DyadicSpaces

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Random Finite-Shell Volterra Operators and `L^p` Tail Bounds (`lem:measurable-assembly`)

Constructs the random finite-shell Volterra operator `finiteShellVolterraRandom`
(`\eqref{eq:assembled}`), establishes its strong measurability,
and proves generic weight and subset Sobolev--Besov `L^p` (`2 ≤ p`) bounds on arbitrary finite
shells `E : Finset (Triads adm)`.

## Main declarations

* `Papers.arxiv_2606_26065.finiteShellVolterraRandom`: random finite-shell Volterra operator
  `ℬ^∘_{Λ, ℱ} : 𝕏_T^σ → 𝕐_T^{β,ζ}` (`\eqref{eq:assembled}`).
* `Papers.arxiv_2606_26065.finiteShellVolterraRandom_sdiff`,
  `Papers.arxiv_2606_26065.finiteShellVolterraRandom_sub_blocks`: shell-difference and
  block-difference identities.
* `Papers.arxiv_2606_26065.aestronglyMeasurable_finiteShellVolterraRandom`: strong measurability
  of finite-shell random operators.
* `Papers.arxiv_2606_26065.eLpNorm_finiteShellVolterraRandom_le_weights`,
  `Papers.arxiv_2606_26065.eLpNorm_finiteShellVolterraRandom_subset_le`: finite-shell `L^p`
  (`2 ≤ p`) bounds in terms of arbitrary weights and subset Sobolev--Besov majorants.

## Source correspondence

Supports Section 3.2 (`\eqref{eq:assembled}`) of
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2606_26065

/-! ### 1. Finite-Shell Algebra and Random Operator -/

private lemma dyadicTargetSpace_ext_toSeq' {d : ℕ} {T β ζ : ℝ}
    {u₁ u₂ : DyadicTargetSpace d T β ζ}
    (h : ∀ jM : ℕ, ∀ t ∈ Icc (0 : ℝ) T, u₁.toSeq jM t = u₂.toSeq jM t) :
    u₁ = u₂ := by
  refine DyadicTargetSpace.ext (ContinuousMap.ext fun t ↦ lp.ext (funext fun jM ↦ ?_))
  have h1 := h jM t.1 t.2
  rw [u₁.toSeq_of_mem t.2, u₂.toSeq_of_mem t.2] at h1
  have hsm := congrArg ((dyadicScale jM) ^ β • ·) h1
  rwa [smul_smul, smul_smul, ← Real.rpow_add (dyadicScale_pos jM), add_neg_cancel,
    Real.rpow_zero, one_smul, one_smul] at hsm

private noncomputable def shellRawBlock {d : ℕ} {T : ℝ} (shell : Finset (ℕ × ℕ × ℕ))
    (B : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (jN jQ jM : ℕ) (t s : ℝ) : L2Freq d →L[ℝ] L2Freq d := by
  classical
  exact if h : (jN, jQ, jM) ∈ shell then
    if ht : (t, s) ∈ TimeSimplex T then B ⟨(jN, jQ, jM), h⟩ ⟨(t, s), ht⟩ else 0
  else 0

private lemma finiteShellVolterraCLM_toSeq_shell {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (shell : Finset (ℕ × ℕ × ℕ))
    (B : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (w : DyadicSourceSpace d T σ) (jM : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell B w).toSeq jM t =
      ∑ tr ∈ shell with tr.2.2 = jM,
        ∫ s in Ioc (0 : ℝ) t, shellRawBlock shell B tr.1 tr.2.1 jM t s (w.toSeq tr.2.1 s) := by
  classical
  rw [finiteShellVolterraCLM_toSeq_eq hT shell B (shellRawBlock shell B)
    (fun tr u ↦ by dsimp [shellRawBlock]; simp [tr.2, u.2]) w jM ht,
    finiteShellVolterraOp_apply]

private lemma integrableOn_shellRawBlock {d : ℕ} {T σ : ℝ} (shell : Finset (ℕ × ℕ × ℕ))
    (B : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (w : DyadicSourceSpace d T σ) (jN jQ jM : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntegrableOn (fun s ↦ shellRawBlock shell B jN jQ jM t s (w.toSeq jQ s))
      (Ioc (0 : ℝ) t) volume := by
  classical
  rcases Set.mem_Icc.mp ht with ⟨ht0, htT⟩
  by_cases hmem : (jN, jQ, jM) ∈ shell
  · let p : ℝ → ↥(Icc (0 : ℝ) t) := Set.projIcc 0 t ht0
    let g : ℝ → L2Freq d := fun s ↦
      B ⟨(jN, jQ, jM), hmem⟩ ⟨(t, (p s).1),
        mem_timeSimplex_iff.mpr ⟨(Set.mem_Icc.mp (p s).2).1, (Set.mem_Icc.mp (p s).2).2, htT⟩⟩
        (w.toSeq jQ (p s).1)
    have hp_cont : Continuous fun s ↦ (p s).1 := continuous_subtype_val.comp continuous_projIcc
    have hg_cont : Continuous g :=
      ((B ⟨(jN, jQ, jM), hmem⟩).continuous.comp ((continuous_const.prodMk hp_cont).subtype_mk
        fun s ↦ mem_timeSimplex_iff.mpr
          ⟨(Set.mem_Icc.mp (p s).2).1, (Set.mem_Icc.mp (p s).2).2, htT⟩)).clm_apply
        ((w.continuous_toSeq_on jQ).comp (hp_cont.subtype_mk fun s ↦
          ⟨(Set.mem_Icc.mp (p s).2).1, (Set.mem_Icc.mp (p s).2).2.trans htT⟩))
    refine (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioc
    have hs' := Set.mem_Ioc.mp hs
    have ht_mem : (t, s) ∈ TimeSimplex T := mem_timeSimplex_iff.mpr ⟨hs'.1.le, hs'.2, htT⟩
    dsimp [g, p, shellRawBlock]
    simp only [hmem, ↓reduceDIte, ht_mem]
    have hps : (p s).1 = s := congrArg Subtype.val (Set.projIcc_of_mem ht0 ⟨hs'.1.le, hs'.2⟩)
    congr 1
    · exact congrArg (B ⟨(jN, jQ, jM), hmem⟩) (Subtype.ext (Prod.ext rfl hps))
    · rw [hps]
  · refine (integrableOn_zero (μ := volume) (s := Ioc (0 : ℝ) t)).congr_fun (fun s _ ↦ ?_)
      measurableSet_Ioc
    dsimp [shellRawBlock]; simp [hmem]

private lemma finiteShellVolterraCLM_sum_shell {d : ℕ} {T σ β ζ : ℝ} (hT : 0 ≤ T)
    (shell : Finset (ℕ × ℕ × ℕ))
    (B : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) :
    finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell B =
      ∑ tr₀ : ↥shell, finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell
        (Pi.single tr₀ (B tr₀)) := by
  classical
  have hB : B = ∑ tr₀ ∈ (Finset.univ : Finset ↥shell), Pi.single tr₀ (B tr₀) := by
    ext tr u x; simp [Finset.sum_apply]
  have hL : ∀ B₁ B₂ : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d),
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell (B₁ + B₂) =
        finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell B₁ +
          finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell B₂ := by
    intro B₁ B₂
    ext1 w'
    refine dyadicTargetSpace_ext_toSeq' fun jM' t' ht' ↦ ?_
    rw [add_apply, DyadicTargetSpace.toSeq_add,
      finiteShellVolterraCLM_toSeq_shell hT shell (B₁ + B₂) w' jM' ht',
      finiteShellVolterraCLM_toSeq_shell hT shell B₁ w' jM' ht',
      finiteShellVolterraCLM_toSeq_shell hT shell B₂ w' jM' ht', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun tr _ ↦ ?_
    rw [← integral_add (integrableOn_shellRawBlock shell B₁ w' tr.1 tr.2.1 jM' ht')
      (integrableOn_shellRawBlock shell B₂ w' tr.1 tr.2.1 jM' ht')]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp [shellRawBlock]; split_ifs <;> simp
  have h0 : finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell
      (0 : (tr : ↥shell) → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) = 0 := by
    ext1 w'
    refine dyadicTargetSpace_ext_toSeq' fun jM' t' ht' ↦ ?_
    rw [zero_apply, DyadicTargetSpace.toSeq_zero,
      finiteShellVolterraCLM_toSeq_shell hT shell 0 w' jM' ht']
    refine Finset.sum_eq_zero fun tr _ ↦ ?_
    simp [shellRawBlock]
  have hsum : ∀ s : Finset ↥shell,
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell
          (∑ tr₀ ∈ s, Pi.single tr₀ (B tr₀)) =
        ∑ tr₀ ∈ s, finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell
          (Pi.single tr₀ (B tr₀)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert x s hx ih => rw [Finset.sum_insert hx, hL, ih, Finset.sum_insert hx]
  calc finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell B
      = finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell
          (∑ tr₀ ∈ (Finset.univ : Finset ↥shell), Pi.single tr₀ (B tr₀)) := by rw [← hB]
    _ = ∑ tr₀ ∈ (Finset.univ : Finset ↥shell),
          finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell
            (Pi.single tr₀ (B tr₀)) := hsum Finset.univ

/-- Random finite-shell Volterra operator
`ℬ^∘_{Λ, ℱ}(ω) : 𝕏_T^σ → 𝕐_T^{β,ζ}` (`\eqref{eq:assembled}`). -/
def finiteShellVolterraRandom {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*} (hT : 0 ≤ T)
    {adm : DyadicAdmissibility} (F : Finset (Triads adm))
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (ω : Ω) : DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ :=
  finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
    (restrictBlock (fun tr ↦ B tr ω) F)

lemma finiteShellVolterraRandom_def {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*} (hT : 0 ≤ T)
    {adm : DyadicAdmissibility} (F : Finset (Triads adm))
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) (ω : Ω) :
    finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT F B ω =
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT (F.image Subtype.val)
        (restrictBlock (fun tr ↦ B tr ω) F) := by
  unfold finiteShellVolterraRandom; rfl

/-- Exact coordinate expression `(ℬ^∘_{Λ, F}(ω) w)_M(t)` as a finite sum over `x ∈ F` with
`x.M = jM`. -/
lemma finiteShellVolterraRandom_toSeq_eq {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*} (hT : 0 ≤ T)
    {adm : DyadicAdmissibility} (F : Finset (Triads adm))
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (ω : Ω) (w : DyadicSourceSpace d T σ) (jM : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT F B ω w).toSeq jM t =
      ∑ x ∈ F with x.1.2.2 = jM,
        volterraKernelIntegral hT (B x ω) (DyadicSourceSpace.coordCLM x.1.2.1 w) ⟨t, ht⟩ := by
  classical
  rw [finiteShellVolterraRandom_def, finiteShellVolterraCLM_toSeq_shell hT (F.image Subtype.val)
    (restrictBlock (fun tr ↦ B tr ω) F) w jM ht]
  have hfilt : (F.image Subtype.val).filter (·.2.2 = jM) =
      (F.filter (·.1.2.2 = jM)).image Subtype.val := by
    ext tr
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hxF, rfl⟩, hm⟩; exact ⟨x, ⟨hxF, hm⟩, rfl⟩
    · rintro ⟨x, ⟨hxF, hm⟩, rfl⟩; exact ⟨⟨x, hxF, rfl⟩, hm⟩
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
  have hxM : x.1.2.2 = jM := (Finset.mem_filter.mp hx).2
  refine (volterraKernelIntegral_eq_interval hT (B x ω) (DyadicSourceSpace.coordCLM x.1.2.1 w)
    (shellRawBlock (F.image Subtype.val) (restrictBlock (fun tr ↦ B tr ω) F) x.1.1 x.1.2.1 jM)
    (w.toSeq x.1.2.1) (fun u ↦ ?_) (fun s ↦ by simp) ht).symm
  have hmem : (x.1.1, x.1.2.1, jM) ∈ F.image Subtype.val :=
    Finset.mem_image.mpr ⟨x, hxF, by rw [← hxM]⟩
  dsimp [shellRawBlock]
  simp only [hmem, ↓reduceDIte, u.2]
  exact congrArg₂ (fun (f : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) v ↦ f v)
    (restrictBlock_eq (fun tr ↦ B tr ω) F ⟨(x.1.1, x.1.2.1, jM), hmem⟩
      (Prod.ext rfl (Prod.ext rfl hxM)))
    (Subtype.ext (Prod.ext rfl rfl))

/-- Difference of nested finite-shell random operators equals the operator on `E₂ \ E₁`. -/
lemma finiteShellVolterraRandom_sdiff {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*} (hT : 0 ≤ T)
    {adm : DyadicAdmissibility} {E₁ E₂ : Finset (Triads adm)} (hsub : E₁ ⊆ E₂)
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) (ω : Ω) :
    finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E₂ B ω -
      finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E₁ B ω =
      finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT (E₂ \ E₁) B ω := by
  classical
  ext1 w; refine dyadicTargetSpace_ext_toSeq' fun jM t ht ↦ ?_
  rw [sub_apply, DyadicTargetSpace.toSeq_sub,
    finiteShellVolterraRandom_toSeq_eq hT E₂ B ω w jM ht,
    finiteShellVolterraRandom_toSeq_eq hT E₁ B ω w jM ht,
    finiteShellVolterraRandom_toSeq_eq hT (E₂ \ E₁) B ω w jM ht]
  have hfilt : E₂.filter (·.1.2.2 = jM) =
      E₁.filter (·.1.2.2 = jM) ∪ (E₂ \ E₁).filter (·.1.2.2 = jM) := by
    rw [← Finset.filter_union, Finset.union_sdiff_of_subset hsub]
  rw [hfilt, Finset.sum_union (Finset.disjoint_filter_filter disjoint_sdiff_self_right),
    add_sub_cancel_left]

private lemma volterraKernelIntegral_sub_left {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (K₁ K₂ : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (f : C(↥(Icc (0 : ℝ) T), L2Freq d)) (t : ↥(Icc (0 : ℝ) T)) :
    volterraKernelIntegral hT K₁ f t - volterraKernelIntegral hT K₂ f t =
      volterraKernelIntegral hT (K₁ - K₂) f t := by
  have hint (K : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) :
      IntegrableOn (fun s ↦ if hs : 0 ≤ s ∧ s ≤ t.1 then
        K ⟨(t.1, s), mem_timeSimplex_iff.mpr ⟨hs.1, hs.2, t.2.2⟩⟩
          (f ⟨s, ⟨hs.1, hs.2.trans t.2.2⟩⟩) else 0) (Ioc (0 : ℝ) t.1) volume := by
    let p : ℝ → ↥(Icc 0 t.1) := Set.projIcc 0 t.1 t.2.1
    have hp_cont : Continuous fun s ↦ (p s).1 := continuous_subtype_val.comp continuous_projIcc
    have hg_cont : Continuous fun s ↦
        K ⟨(t.1, (p s).1), mem_timeSimplex_iff.mpr ⟨(p s).2.1, (p s).2.2, t.2.2⟩⟩
          (f ⟨(p s).1, ⟨(p s).2.1, (p s).2.2.trans t.2.2⟩⟩) :=
      (K.continuous.comp ((continuous_const.prodMk hp_cont).subtype_mk fun s ↦
        mem_timeSimplex_iff.mpr ⟨(p s).2.1, (p s).2.2, t.2.2⟩)).clm_apply
        (f.continuous.comp (hp_cont.subtype_mk _))
    refine (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioc
    have hs' := Set.mem_Ioc.mp hs
    simp only [p, Set.projIcc_of_mem t.2.1 ⟨hs'.1.le, hs'.2⟩, hs'.1.le, hs'.2, and_self,
      ↓reduceDIte]
  rw [volterraKernelIntegral_apply, volterraKernelIntegral_apply, volterraKernelIntegral_apply,
    ← integral_sub (hint K₁) (hint K₂)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hs' := Set.mem_Ioc.mp hs
  simp [hs'.1.le, hs'.2]

/-- Difference of two finite-shell random operators with block families `B₁`, `B₂` equals the
finite-shell random operator for `B₁ - B₂`. -/
lemma finiteShellVolterraRandom_sub_blocks {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*} (hT : 0 ≤ T)
    {adm : DyadicAdmissibility} (E : Finset (Triads adm))
    (B₁ B₂ : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)) (ω : Ω) :
    finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B₁ ω -
      finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B₂ ω =
      finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E
        (fun tr ω' ↦ B₁ tr ω' - B₂ tr ω') ω := by
  ext1 w; refine dyadicTargetSpace_ext_toSeq' fun jM t ht ↦ ?_
  rw [sub_apply, DyadicTargetSpace.toSeq_sub,
    finiteShellVolterraRandom_toSeq_eq hT E B₁ ω w jM ht,
    finiteShellVolterraRandom_toSeq_eq hT E B₂ ω w jM ht,
    finiteShellVolterraRandom_toSeq_eq hT E (fun tr ω' ↦ B₁ tr ω' - B₂ tr ω') ω w jM ht,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact volterraKernelIntegral_sub_left hT (B₁ x ω) (B₂ x ω) _ ⟨t, ht⟩

/-- Strong measurability of the finite-shell random operator `finiteShellVolterraRandom`
(`lem:measurable-assembly`). -/
theorem aestronglyMeasurable_finiteShellVolterraRandom {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (hT : 0 ≤ T) {adm : DyadicAdmissibility}
    (F : Finset (Triads adm))
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P) :
    AEStronglyMeasurable
      (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT F B) P := by
  classical
  let shell := F.image Subtype.val
  have heq : finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT F B =
      fun ω ↦ ∑ tr₀ : ↥shell,
        finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell
          (Pi.single tr₀ (restrictBlock (fun tr ↦ B tr ω) F tr₀)) := by
    ext1 ω; exact finiteShellVolterraCLM_sum_shell hT shell (restrictBlock (fun tr ↦ B tr ω) F)
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun tr₀ _ ↦ ?_
  rcases Finset.mem_image.mp tr₀.2 with ⟨x₀, _, hx₀⟩
  have hsingle_cont : Continuous (fun b : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) ↦
      (Pi.single tr₀ b : ↥shell → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))) := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = tr₀
    · subst hi; simp only [Pi.single_eq_same]; exact continuous_id
    · simp only [Pi.single_eq_of_ne hi]; exact continuous_const
  have hcomp_cont : Continuous (fun b : C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) ↦
      finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell (Pi.single tr₀ b)) :=
    (continuous_finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell).comp hsingle_cont
  have hfun : (fun ω ↦ finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell
      (Pi.single tr₀ (restrictBlock (fun tr ↦ B tr ω) F tr₀))) =
      fun ω ↦ finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) hT shell
        (Pi.single tr₀ (B x₀ ω)) := by
    ext1 ω; rw [restrictBlock_eq (fun tr ↦ B tr ω) F tr₀ hx₀]
  rw [hfun]
  exact hcomp_cont.comp_aestronglyMeasurable (hB_meas x₀)

/-! ### 2. Finite-Shell `L^p` (`2 ≤ p`) Tail Bounds (`lem:measurable-assembly`) -/

private noncomputable def subsetFiber (d : ℕ) (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps α σ : ℝ) (S : Set (Triads adm)) (jM : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((dyadicScale jM) ^ α) *
    ∑' p : {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM},
      S.indicator (fun tr : Triads adm ↦
        ENNReal.ofReal (blockProfile d gEnv eps tr.1.1 tr.1.2.1 jM *
          (dyadicScale tr.1.2.1) ^ (-σ))) ⟨(p.1.1, p.1.2, jM), p.2⟩

private lemma weighted_fiber_toReal' {d : ℕ} (adm : DyadicAdmissibility) (gEnv : ℕ → ℝ)
    (eps α σ : ℝ) (E : Finset (Triads adm)) (jM : ℕ) (M₀ : ℝ) :
    (dyadicScale jM) ^ α * ∑ tr ∈ E.image Subtype.val with tr.2.2 = jM,
        (M₀ * max 0 (blockProfile d gEnv eps tr.1 tr.2.1 jM)) * (dyadicScale tr.2.1) ^ (-σ) =
      M₀ * (subsetFiber d adm gEnv eps α σ (E : Set (Triads adm)) jM).toReal := by
  classical
  let Fib := {p : ℕ × ℕ // IsAdmissibleTriad adm p.1 p.2 jM}
  let ι_fib : Fib → Triads adm := fun p ↦ ⟨(p.1.1, p.1.2, jM), p.2⟩
  have hfin : (ι_fib ⁻¹' (E : Set (Triads adm))).Finite :=
    E.finite_toSet.preimage fun _ _ _ _ hpq ↦ Subtype.ext (Prod.ext
      (congrArg (fun x : Triads adm ↦ x.1.1) hpq) (congrArg (fun x : Triads adm ↦ x.1.2.1) hpq))
  have hfib : (∑ tr ∈ E.image Subtype.val with tr.2.2 = jM,
      max 0 (blockProfile d gEnv eps tr.1 tr.2.1 jM) * (dyadicScale tr.2.1) ^ (-σ)) =
      (∑' p : Fib, (E : Set (Triads adm)).indicator (fun tr : Triads adm ↦
        ENNReal.ofReal (blockProfile d gEnv eps tr.1.1 tr.1.2.1 jM *
          (dyadicScale tr.1.2.1) ^ (-σ))) (ι_fib p)).toReal := by
    have htsum : (∑' p : Fib, (E : Set (Triads adm)).indicator (fun tr : Triads adm ↦
        ENNReal.ofReal (blockProfile d gEnv eps tr.1.1 tr.1.2.1 jM *
          (dyadicScale tr.1.2.1) ^ (-σ))) (ι_fib p)) =
        ∑ p ∈ hfin.toFinset, (E : Set (Triads adm)).indicator (fun tr : Triads adm ↦
          ENNReal.ofReal (blockProfile d gEnv eps tr.1.1 tr.1.2.1 jM *
            (dyadicScale tr.1.2.1) ^ (-σ))) (ι_fib p) :=
      tsum_eq_sum fun p hp ↦ Set.indicator_of_notMem (by simpa [hfin.mem_toFinset] using hp) _
    rw [htsum, ENNReal.toReal_sum fun p _ ↦ by rw [Set.indicator_apply]; split_ifs <;> simp]
    have h_triad : ∀ tr (htr : tr ∈ (E.image Subtype.val).filter (·.2.2 = jM)),
        ∃ x ∈ E, x.1 = tr ∧ x.1.2.2 = jM := fun tr htr ↦ by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp htr).1 with ⟨x, hxE, hx⟩
      exact ⟨x, hxE, hx, hx.symm ▸ (Finset.mem_filter.mp htr).2⟩
    refine Finset.sum_bij (fun tr htr ↦ ⟨(tr.1, tr.2.1), by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp htr).1 with ⟨x, _, hx⟩
        rw [← (Finset.mem_filter.mp htr).2, ← hx]; exact x.2⟩) ?_ ?_ ?_ ?_
    · intro tr htr
      rcases Finset.mem_image.mp (Finset.mem_filter.mp htr).1 with ⟨x, hxE, hx⟩
      have hjM : tr.2.2 = jM := (Finset.mem_filter.mp htr).2
      have hx_eq : ι_fib ⟨(tr.1, tr.2.1), by rw [← hjM, ← hx]; exact x.2⟩ = x :=
        Subtype.ext (by
          apply Prod.ext
          · exact (congrArg Prod.fst hx).symm
          · apply Prod.ext
            · exact (congrArg (·.2.1) hx).symm
            · exact hjM.symm.trans (congrArg (·.2.2) hx).symm)
      simpa [hfin.mem_toFinset, Set.mem_preimage, Finset.mem_coe, hx_eq] using hxE
    · intro tr₁ htr₁ tr₂ htr₂ heq
      exact Prod.ext (congrArg (·.1.1) heq) (Prod.ext (congrArg (·.1.2) heq)
        ((Finset.mem_filter.mp htr₁).2.trans (Finset.mem_filter.mp htr₂).2.symm))
    · intro p hp
      exact ⟨(p.1.1, p.1.2, jM), Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨ι_fib p, hfin.mem_toFinset.mp hp, rfl⟩, rfl⟩, Subtype.ext rfl⟩
    · intro tr htr
      rcases Finset.mem_image.mp (Finset.mem_filter.mp htr).1 with ⟨x, hxE, hx⟩
      have hjM : tr.2.2 = jM := (Finset.mem_filter.mp htr).2
      have hx_eq : ι_fib ⟨(tr.1, tr.2.1), by rw [← hjM, ← hx]; exact x.2⟩ = x :=
        Subtype.ext (by
          apply Prod.ext
          · exact (congrArg Prod.fst hx).symm
          · apply Prod.ext
            · exact (congrArg (·.2.1) hx).symm
            · exact hjM.symm.trans (congrArg (·.2.2) hx).symm)
      have hmem : ι_fib ⟨(tr.1, tr.2.1), by rw [← hjM, ← hx]; exact x.2⟩ ∈
          (E : Set (Triads adm)) := by simpa [hx_eq] using hxE
      rw [Set.indicator_of_mem hmem]
      have hsc : 0 ≤ (dyadicScale tr.2.1) ^ (-σ) := Real.rpow_nonneg (dyadicScale_pos _).le _
      by_cases hprof : 0 ≤ blockProfile d gEnv eps tr.1 tr.2.1 jM
      · rw [max_eq_right hprof, ENNReal.toReal_ofReal (mul_nonneg hprof hsc)]
      · have hle := le_of_not_ge hprof
        rw [max_eq_left hle, zero_mul,
          ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hle hsc), ENNReal.toReal_zero]
  have hsum_eq : ∑ tr ∈ E.image Subtype.val with tr.2.2 = jM,
      (M₀ * max 0 (blockProfile d gEnv eps tr.1 tr.2.1 jM)) * (dyadicScale tr.2.1) ^ (-σ) =
      M₀ * ∑ tr ∈ E.image Subtype.val with tr.2.2 = jM,
        max 0 (blockProfile d gEnv eps tr.1 tr.2.1 jM) * (dyadicScale tr.2.1) ^ (-σ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq, hfib, subsetFiber, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (dyadicScale_pos jM).le _)]
  ring

private lemma memLp_finset_sum' {ι Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → F}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (∑ i ∈ s, f i) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MemLp.zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Generic `L^p` (`2 ≤ p`) operator-norm estimate for `finiteShellVolterraRandom` on any finite
shell `E : Finset (Triads adm)` in terms of arbitrary coordinate weights `wBd`. -/
theorem eLpNorm_finiteShellVolterraRandom_le_weights {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (hT : 0 ≤ T) {adm : DyadicAdmissibility}
    (E : Finset (Triads adm))
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    {p : ℝ} (hp : 2 ≤ p)
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P)
    (hB_mem : ∀ tr ∈ E, MemLp (B tr) (ENNReal.ofReal p) P)
    (wBd : ℕ → ℕ → ℕ → ℝ)
    (hwBd : ∀ tr ∈ E, 0 ≤ wBd tr.1.1 tr.1.2.1 tr.1.2.2 ∧
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal p) P).toReal ≤
        wBd tr.1.1 tr.1.2.1 tr.1.2.2) :
    MemLp (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B)
        (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦
          ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B ω‖)
        (ENNReal.ofReal p) P).toReal ≤
        T * (∑ jM ∈ (E.image Subtype.val).image (·.2.2),
            ((dyadicScale jM) ^ β * ∑ tr ∈ E.image Subtype.val with tr.2.2 = jM,
              wBd tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) +
          T ^ 2 * ∑ tr ∈ E.image Subtype.val, (dyadicScale tr.2.2) ^ ζ *
            wBd tr.1 tr.2.1 tr.2.2 * (dyadicScale tr.2.1) ^ (-σ) := by
  classical
  let pE := ENNReal.ofReal p
  have hpE_ge1 : (1 : ℝ≥0∞) ≤ pE := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hS_meas := aestronglyMeasurable_finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
    hT E B hB_meas
  let shell := E.image Subtype.val
  let sM := shell.image (·.2.2)
  let bNorm : Ω → ℕ → ℕ → ℕ → ℝ := fun ω jN jQ jM ↦
    if h : IsAdmissibleTriad adm jN jQ jM then ‖B ⟨(jN, jQ, jM), h⟩ ω‖ else 0
  have hbNorm_mem : ∀ x ∈ E,
      MemLp (fun ω ↦ bNorm ω x.1.1 x.1.2.1 x.1.2.2) pE P ∧
      (eLpNorm (fun ω ↦ bNorm ω x.1.1 x.1.2.1 x.1.2.2) pE P).toReal ≤
        wBd x.1.1 x.1.2.1 x.1.2.2 := fun x hx ↦ by
    have heq : (fun ω ↦ bNorm ω x.1.1 x.1.2.1 x.1.2.2) = fun ω ↦ ‖B x ω‖ := by
      ext1 ω; dsimp [bNorm]; split_ifs with h
      · rfl
      · exact False.elim (h x.2)
    rw [heq]; exact ⟨(hB_mem x hx).norm, (hwBd x hx).2⟩
  have hmem_shell : ∀ tr ∈ shell,
      ∃ h_adm : IsAdmissibleTriad adm tr.1 tr.2.1 tr.2.2,
        ⟨tr, h_adm⟩ ∈ E := fun tr htr ↦ by
    rcases Finset.mem_image.mp htr with ⟨x, hxE, hx⟩
    have h_adm : IsAdmissibleTriad adm tr.1 tr.2.1 tr.2.2 := hx ▸ x.2
    have hx_eq : (⟨tr, h_adm⟩ : Triads adm) = x := Subtype.ext hx.symm
    refine ⟨h_adm, ?_⟩; rw [hx_eq]; exact hxE
  have hpt : ∀ ω : Ω, ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B ω‖ ≤
      T * (∑ jM ∈ sM, ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
        bNorm ω tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) +
      T ^ 2 * ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * bNorm ω tr.1 tr.2.1 tr.2.2 *
        (dyadicScale tr.2.1) ^ (-σ) := fun ω ↦ by
    refine opNorm_finiteShellVolterraCLM_le hT shell (restrictBlock (fun tr ↦ B tr ω) E)
      (bNorm ω) fun tr ↦ ?_
    rcases Finset.mem_image.mp tr.2 with ⟨x, _, hx⟩
    have hb_eq : bNorm ω tr.1.1 tr.1.2.1 tr.1.2.2 = ‖B x ω‖ := by
      dsimp [bNorm]; split_ifs with h
      · exact congrArg (fun z ↦ ‖B z ω‖) (Subtype.ext hx.symm)
      · exact False.elim (h (hx ▸ x.2))
    rw [hb_eq, restrictBlock_eq (fun t ↦ B t ω) E tr hx]
    exact ⟨norm_nonneg _, le_rfl⟩
  let f : ℕ → Ω → ℝ := fun jM ω ↦
    (dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
      bNorm ω tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)
  let g1 : Ω → ℝ := fun ω ↦ T * (∑ jM ∈ sM, f jM ω ^ 2) ^ (1 / 2 : ℝ)
  let g2 : Ω → ℝ := fun ω ↦ T ^ 2 * ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ *
    bNorm ω tr.1 tr.2.1 tr.2.2 * (dyadicScale tr.2.1) ^ (-σ)
  have hf_mem : ∀ jM ∈ sM, MemLp (f jM) pE P := fun jM _ ↦ by
    change MemLp (fun ω ↦ (dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
      bNorm ω tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) pE P
    refine MemLp.const_mul ?_ ((dyadicScale jM) ^ β)
    rw [show (fun ω ↦ ∑ tr ∈ shell with tr.2.2 = jM,
        bNorm ω tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) =
      ∑ tr ∈ shell with tr.2.2 = jM, fun ω ↦
        bNorm ω tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ) by ext1 ω; simp [Finset.sum_apply]]
    refine memLp_finset_sum' _ fun tr htr ↦ ?_
    obtain ⟨h_adm, hxE⟩ := hmem_shell tr (Finset.mem_filter.mp htr).1
    simpa [(Finset.mem_filter.mp htr).2] using
      (hbNorm_mem ⟨tr, h_adm⟩ hxE).1.mul_const ((dyadicScale tr.2.1) ^ (-σ))
  have hf_bd : ∀ jM ∈ sM, (eLpNorm (f jM) pE P).toReal ≤
      (dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
        wBd tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ) := fun jM _ ↦ by
    have hsum : f jM = ∑ tr ∈ shell with tr.2.2 = jM,
        fun ω ↦ ((dyadicScale jM) ^ β * (dyadicScale tr.2.1) ^ (-σ)) *
          bNorm ω tr.1 tr.2.1 jM := by
      ext1 ω; dsimp [f]; rw [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm : ∀ tr ∈ shell.filter (·.2.2 = jM),
        MemLp (fun ω ↦ ((dyadicScale jM) ^ β * (dyadicScale tr.2.1) ^ (-σ)) *
          bNorm ω tr.1 tr.2.1 jM) pE P := fun tr htr ↦ by
      obtain ⟨h_adm, hxE⟩ := hmem_shell tr (Finset.mem_filter.mp htr).1
      simpa [(Finset.mem_filter.mp htr).2] using
        (hbNorm_mem ⟨tr, h_adm⟩ hxE).1.const_mul
          ((dyadicScale jM) ^ β * (dyadicScale tr.2.1) ^ (-σ))
    have htop : ∀ tr ∈ shell.filter (·.2.2 = jM),
        eLpNorm (fun ω ↦ ((dyadicScale jM) ^ β * (dyadicScale tr.2.1) ^ (-σ)) *
          bNorm ω tr.1 tr.2.1 jM) pE P ≠ ⊤ := fun tr htr ↦ (hterm tr htr).eLpNorm_ne_top
    rw [hsum]
    refine (ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun tr htr ↦ (htop tr htr).lt_top).ne
      (eLpNorm_sum_le hpE_ge1)).trans ?_
    rw [ENNReal.toReal_sum htop, Finset.mul_sum]
    refine Finset.sum_le_sum fun tr htr ↦ ?_
    obtain ⟨h_adm, hxE⟩ := hmem_shell tr (Finset.mem_filter.mp htr).1
    have hsc : 0 ≤ (dyadicScale jM) ^ β * (dyadicScale tr.2.1) ^ (-σ) :=
      mul_nonneg (Real.rpow_nonneg (dyadicScale_pos _).le _)
        (Real.rpow_nonneg (dyadicScale_pos _).le _)
    have htr2 := (Finset.mem_filter.mp htr).2
    have hrew : (fun ω ↦ ((dyadicScale jM) ^ β * (dyadicScale tr.2.1) ^ (-σ)) *
          bNorm ω tr.1 tr.2.1 jM) =
        ((dyadicScale jM) ^ β * (dyadicScale tr.2.1) ^ (-σ)) •
          fun ω ↦ bNorm ω tr.1 tr.2.1 jM := rfl
    rw [hrew, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg hsc, ENNReal.toReal_ofReal hsc]
    have hbd_tr : (eLpNorm (fun ω ↦ bNorm ω tr.1 tr.2.1 jM) pE P).toReal ≤
        wBd tr.1 tr.2.1 jM := by simpa [htr2] using (hbNorm_mem ⟨tr, h_adm⟩ hxE).2
    exact (mul_le_mul_of_nonneg_left hbd_tr hsc).trans_eq (by ring)
  have hsqrt_mem : MemLp (fun ω ↦ (∑ jM ∈ sM, f jM ω ^ 2) ^ (1 / 2 : ℝ)) pE P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ (∑ jM ∈ sM, f jM ω ^ 2) ^ (1 / 2 : ℝ)) P :=
      (Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
        (Finset.aestronglyMeasurable_fun_sum sM fun jM hjM ↦
          (continuous_pow 2).comp_aestronglyMeasurable (hf_mem jM hjM).aestronglyMeasurable)
    have hdom : MemLp (fun ω ↦ ∑ jM ∈ sM, |f jM ω|) pE P := by
      rw [show (fun ω ↦ ∑ jM ∈ sM, |f jM ω|) = ∑ jM ∈ sM, fun ω ↦ |f jM ω| by ext1 ω; simp]
      exact memLp_finset_sum' sM fun jM hjM ↦ (hf_mem jM hjM).abs
    refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    have hsq : ∑ jM ∈ sM, f jM ω ^ 2 ≤ (∑ jM ∈ sM, |f jM ω|) ^ 2 := by
      calc ∑ jM ∈ sM, f jM ω ^ 2 = ∑ jM ∈ sM, |f jM ω| ^ 2 := by simp [sq_abs]
        _ ≤ (∑ jM ∈ sM, |f jM ω|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
    calc (∑ jM ∈ sM, f jM ω ^ 2) ^ (1 / 2 : ℝ)
        ≤ ((∑ jM ∈ sM, |f jM ω|) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq (by norm_num)
      _ = ∑ jM ∈ sM, |f jM ω| := by
          rw [← Real.rpow_natCast _ 2, Nat.cast_ofNat,
            ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
          norm_num
  have hg1_mem : MemLp g1 pE P := hsqrt_mem.const_mul T
  have hg1_bd : (eLpNorm g1 pE P).toReal ≤
      T * (∑ jM ∈ sM, ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
        wBd tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) := by
    have hmink := eLpNorm_sqrt_finset_sum_sq_le sM f hp hf_mem
    have hsum_sq : ∑ jM ∈ sM, (eLpNorm (f jM) pE P).toReal ^ 2 ≤
        ∑ jM ∈ sM, ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
          wBd tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) ^ 2 :=
      Finset.sum_le_sum fun jM hjM ↦
        pow_le_pow_left₀ ENNReal.toReal_nonneg (hf_bd jM hjM) 2
    rw [show g1 = T • fun ω ↦ (∑ jM ∈ sM, f jM ω ^ 2) ^ (1 / 2 : ℝ) from rfl,
      eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hT,
      ENNReal.toReal_ofReal hT]
    exact mul_le_mul_of_nonneg_left
      (hmink.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_sq
        (by norm_num))) hT
  have hg2_term_mem : ∀ tr ∈ shell,
      MemLp (fun ω ↦ (dyadicScale tr.2.2) ^ ζ * bNorm ω tr.1 tr.2.1 tr.2.2 *
        (dyadicScale tr.2.1) ^ (-σ)) pE P := fun tr htr ↦ by
    obtain ⟨h_adm, hxE⟩ := hmem_shell tr htr
    rw [show (fun ω ↦ (dyadicScale tr.2.2) ^ ζ * bNorm ω tr.1 tr.2.1 tr.2.2 *
          (dyadicScale tr.2.1) ^ (-σ)) =
        fun ω ↦ ((dyadicScale tr.2.2) ^ ζ * (dyadicScale tr.2.1) ^ (-σ)) *
          bNorm ω tr.1 tr.2.1 tr.2.2 by ext1 ω; ring]
    exact (hbNorm_mem ⟨tr, h_adm⟩ hxE).1.const_mul _
  have hg2_mem : MemLp g2 pE P := by
    refine MemLp.const_mul ?_ (T ^ 2)
    rw [show (fun ω ↦ ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * bNorm ω tr.1 tr.2.1 tr.2.2 *
          (dyadicScale tr.2.1) ^ (-σ)) =
        ∑ tr ∈ shell, fun ω ↦ (dyadicScale tr.2.2) ^ ζ * bNorm ω tr.1 tr.2.1 tr.2.2 *
          (dyadicScale tr.2.1) ^ (-σ) by ext1 ω; simp [Finset.sum_apply]]
    exact memLp_finset_sum' shell hg2_term_mem
  have hg2_bd : (eLpNorm g2 pE P).toReal ≤
      T ^ 2 * ∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * wBd tr.1 tr.2.1 tr.2.2 *
        (dyadicScale tr.2.1) ^ (-σ) := by
    have hsum : g2 = (T ^ 2) • ∑ tr ∈ shell, fun ω ↦ (dyadicScale tr.2.2) ^ ζ *
        bNorm ω tr.1 tr.2.1 tr.2.2 * (dyadicScale tr.2.1) ^ (-σ) := by
      ext1 ω; dsimp [g2]; simp [Finset.sum_apply]
    have htop : ∀ tr ∈ shell, eLpNorm (fun ω ↦ (dyadicScale tr.2.2) ^ ζ *
        bNorm ω tr.1 tr.2.1 tr.2.2 * (dyadicScale tr.2.1) ^ (-σ)) pE P ≠ ⊤ := fun tr htr ↦
      (hg2_term_mem tr htr).eLpNorm_ne_top
    rw [hsum, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (sq_nonneg T), ENNReal.toReal_ofReal (sq_nonneg T)]
    refine mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono
      (ENNReal.sum_lt_top.mpr fun tr htr ↦ (htop tr htr).lt_top).ne
      (eLpNorm_sum_le hpE_ge1)).trans ?_) (sq_nonneg T)
    rw [ENNReal.toReal_sum htop]
    refine Finset.sum_le_sum fun tr htr ↦ ?_
    obtain ⟨h_adm, hxE⟩ := hmem_shell tr htr
    have hsc : 0 ≤ (dyadicScale tr.2.2) ^ ζ * (dyadicScale tr.2.1) ^ (-σ) :=
      mul_nonneg (Real.rpow_nonneg (dyadicScale_pos _).le _)
        (Real.rpow_nonneg (dyadicScale_pos _).le _)
    have hrew : (fun ω ↦ (dyadicScale tr.2.2) ^ ζ * bNorm ω tr.1 tr.2.1 tr.2.2 *
          (dyadicScale tr.2.1) ^ (-σ)) =
        ((dyadicScale tr.2.2) ^ ζ * (dyadicScale tr.2.1) ^ (-σ)) •
          fun ω ↦ bNorm ω tr.1 tr.2.1 tr.2.2 := by
      ext1 ω; simp [smul_eq_mul]; ring
    rw [hrew, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg hsc, ENNReal.toReal_ofReal hsc]
    exact (mul_le_mul_of_nonneg_left (hbNorm_mem ⟨tr, h_adm⟩ hxE).2 hsc).trans_eq (by ring)
  have hS_mem : MemLp (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B) pE P := by
    refine (hg1_mem.add hg2_mem).mono' hS_meas (Eventually.of_forall fun ω ↦ ?_)
    exact (hpt ω).trans_eq (Pi.add_apply g1 g2 ω).symm
  refine ⟨hS_mem, ?_⟩
  have hnorm_le : eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B ω‖)
      pE P ≤ eLpNorm g1 pE P + eLpNorm g2 pE P :=
    (eLpNorm_mono_real hS_meas.norm fun ω ↦ by
      rw [norm_norm]
      exact (hpt ω).trans_eq (Pi.add_apply g1 g2 ω).symm).trans
      (eLpNorm_add_le hpE_ge1)
  exact (ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hg1_mem.eLpNorm_lt_top,
    hg2_mem.eLpNorm_lt_top⟩).ne hnorm_le).trans
    ((ENNReal.toReal_add hg1_mem.eLpNorm_ne_top hg2_mem.eLpNorm_ne_top).symm ▸
      add_le_add hg1_bd hg2_bd)

/-- Subset Sobolev--Besov `L^p` (`2 ≤ p`) bound for `finiteShellVolterraRandom` on any finite shell
`E : Finset (Triads adm)` (`lem:measurable-assembly`). -/
theorem eLpNorm_finiteShellVolterraRandom_subset_le {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (hT : 0 ≤ T) (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (eps : ℝ)
    (hMaj : sobolevMajorant d adm gEnv eps β σ + besovMajorant d adm gEnv eps ζ σ < ⊤)
    (E : Finset (Triads adm))
    (B : Triads adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    {p M₀ : ℝ} (hp : 2 ≤ p) (hM₀ : 0 ≤ M₀)
    (hB_meas : ∀ tr : Triads adm, AEStronglyMeasurable (B tr) P)
    (hB_mem : ∀ tr ∈ E, MemLp (B tr) (ENNReal.ofReal p) P)
    (hB_bd : ∀ tr ∈ E,
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal p) P).toReal ≤
        M₀ * blockProfile d gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :
    MemLp (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B)
        (ENNReal.ofReal p) P ∧
      (eLpNorm (fun ω ↦
          ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) hT E B ω‖)
        (ENNReal.ofReal p) P).toReal ≤
        M₀ * (T * (subsetSobolevMajorant d adm gEnv eps β σ (E : Set (Triads adm))).toReal +
          T ^ 2 * (subsetBesovMajorant d adm gEnv eps ζ σ (E : Set (Triads adm))).toReal) := by
  classical
  let shell := E.image Subtype.val
  let wBd : ℕ → ℕ → ℕ → ℝ := fun jN jQ jM ↦ M₀ * max 0 (blockProfile d gEnv eps jN jQ jM)
  have hwBd : ∀ tr ∈ E, 0 ≤ wBd tr.1.1 tr.1.2.1 tr.1.2.2 ∧
      (eLpNorm (fun ω ↦ ‖B tr ω‖) (ENNReal.ofReal p) P).toReal ≤
        wBd tr.1.1 tr.1.2.1 tr.1.2.2 := fun tr htr ↦
    ⟨mul_nonneg hM₀ (le_max_left _ _),
     (hB_bd tr htr).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hM₀)⟩
  obtain ⟨hmem, hle⟩ := eLpNorm_finiteShellVolterraRandom_le_weights (σ := σ) (β := β) (ζ := ζ)
    hT E B hp hB_meas hB_mem wBd hwBd
  refine ⟨hmem, hle.trans ?_⟩
  let f : ℕ → ℝ≥0∞ := subsetFiber d adm gEnv eps β σ (E : Set (Triads adm))
  have hSob_ne : (∑' jM : ℕ, f jM ^ (2 : ℝ)) ≠ ⊤ := by
    have hlt := (subsetSobolevMajorant_mono (d := d) (adm := adm) (gEnv := gEnv) (eps := eps)
      (β := β) (σ := σ) (subset_univ (E : Set (Triads adm)))).trans_eq
      (subsetSobolevMajorant_univ d adm gEnv eps β σ) |>.trans_lt
      (lt_of_le_of_lt le_self_add hMaj)
    rw [subsetSobolevMajorant_def] at hlt
    intro heq; change (∑' jM : ℕ, f jM ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) < ⊤ at hlt
    rw [heq, ENNReal.top_rpow_of_pos (by norm_num)] at hlt; exact lt_irrefl ⊤ hlt
  have hf_ne : ∀ jM, f jM ≠ ⊤ := fun jM htop ↦
    hSob_ne (top_le_iff.mp ((htop ▸ ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2) :
      f jM ^ (2 : ℝ) = ⊤) ▸ le_tsum (fun j ↦ f j ^ (2 : ℝ)) jM))
  have hsum_sq : Summable fun jM : ℕ ↦ (f jM).toReal ^ 2 :=
    (ENNReal.summable_toReal hSob_ne).congr fun jM ↦ by
      rw [← ENNReal.toReal_rpow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hSob_eq : (subsetSobolevMajorant d adm gEnv eps β σ (E : Set (Triads adm))).toReal =
      (∑' jM : ℕ, (f jM).toReal ^ 2) ^ (1 / 2 : ℝ) := by
    rw [subsetSobolevMajorant_def]
    change ((∑' jM : ℕ, f jM ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)).toReal = _
    rw [← ENNReal.toReal_rpow, show ∑' jM : ℕ, f jM ^ (2 : ℝ) =
      ENNReal.ofReal (∑' jM : ℕ, (f jM).toReal ^ 2) from by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_sq]
        exact tsum_congr fun jM ↦ by
          calc f jM ^ (2 : ℝ)
              = ENNReal.ofReal (f jM).toReal ^ ((2 : ℕ) : ℝ) := by
                  rw [ENNReal.ofReal_toReal (hf_ne jM)]; norm_num
            _ = ENNReal.ofReal (f jM).toReal ^ 2 := ENNReal.rpow_natCast _ 2
            _ = ENNReal.ofReal ((f jM).toReal ^ 2) :=
                  (ENNReal.ofReal_pow ENNReal.toReal_nonneg 2).symm,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
  have hSob_bound :
      (∑ jM ∈ shell.image (·.2.2), ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
        wBd tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) ^ 2) ^ (1 / 2 : ℝ) ≤
      M₀ * (subsetSobolevMajorant d adm gEnv eps β σ (E : Set (Triads adm))).toReal := by
    have hcongr : ∑ jM ∈ shell.image (·.2.2),
        ((dyadicScale jM) ^ β * ∑ tr ∈ shell with tr.2.2 = jM,
          wBd tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ)) ^ 2 =
        M₀ ^ 2 * ∑ jM ∈ shell.image (·.2.2), (f jM).toReal ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun jM _ ↦ ?_
      dsimp only [wBd, shell, f]
      rw [weighted_fiber_toReal' adm gEnv eps β σ E jM M₀, mul_pow]
    have hsq : _ ≤ M₀ ^ 2 * ∑' jM : ℕ, (f jM).toReal ^ 2 := hcongr.symm ▸
      mul_le_mul_of_nonneg_left (hsum_sq.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (sq_nonneg M₀)
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq
      (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (sq_nonneg M₀) (tsum_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_natCast M₀ 2, Nat.cast_ofNat, ← Real.rpow_mul hM₀, hSob_eq]
    norm_num
  let g : ℕ → ℝ≥0∞ := subsetFiber d adm gEnv eps ζ σ (E : Set (Triads adm))
  have hBes_ne : (∑' jM : ℕ, g jM) ≠ ⊤ := by
    have hlt := (subsetBesovMajorant_mono (d := d) (adm := adm) (gEnv := gEnv) (eps := eps)
      (ζ := ζ) (σ := σ) (subset_univ (E : Set (Triads adm)))).trans_eq
      (subsetBesovMajorant_univ d adm gEnv eps ζ σ) |>.trans_lt
      (lt_of_le_of_lt le_add_self hMaj)
    rw [subsetBesovMajorant_def] at hlt; exact hlt.ne
  have hsum_g : Summable fun jM : ℕ ↦ (g jM).toReal := ENNReal.summable_toReal hBes_ne
  have hg_ne : ∀ jM, g jM ≠ ⊤ := fun jM htop ↦ hBes_ne (top_le_iff.mp (htop ▸ le_tsum g jM))
  have hBes_eq : (subsetBesovMajorant d adm gEnv eps ζ σ (E : Set (Triads adm))).toReal =
      ∑' jM : ℕ, (g jM).toReal := by
    rw [subsetBesovMajorant_def]; change (∑' jM : ℕ, g jM).toReal = _
    rw [show ∑' jM : ℕ, g jM = ENNReal.ofReal (∑' jM : ℕ, (g jM).toReal) from by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum_g]
        exact tsum_congr fun jM ↦ (ENNReal.ofReal_toReal (hg_ne jM)).symm,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
  have hBes_bound :
      (∑ tr ∈ shell, (dyadicScale tr.2.2) ^ ζ * wBd tr.1 tr.2.1 tr.2.2 *
        (dyadicScale tr.2.1) ^ (-σ)) ≤
      M₀ * (subsetBesovMajorant d adm gEnv eps ζ σ (E : Set (Triads adm))).toReal := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := shell) (t := shell.image (·.2.2))
      (g := (·.2.2)) (f := fun tr ↦ (dyadicScale tr.2.2) ^ ζ * wBd tr.1 tr.2.1 tr.2.2 *
        (dyadicScale tr.2.1) ^ (-σ)) (fun tr htr ↦ Finset.mem_image_of_mem (·.2.2) htr)]
    have hfib : ∀ jM ∈ shell.image (·.2.2),
        (∑ tr ∈ shell with tr.2.2 = jM, (dyadicScale tr.2.2) ^ ζ * wBd tr.1 tr.2.1 tr.2.2 *
          (dyadicScale tr.2.1) ^ (-σ)) = M₀ * (g jM).toReal := fun jM _ ↦ by
      have h1 : (∑ tr ∈ shell with tr.2.2 = jM,
            (dyadicScale tr.2.2) ^ ζ * wBd tr.1 tr.2.1 tr.2.2 *
              (dyadicScale tr.2.1) ^ (-σ)) =
          (dyadicScale jM) ^ ζ * ∑ tr ∈ shell with tr.2.2 = jM,
            wBd tr.1 tr.2.1 jM * (dyadicScale tr.2.1) ^ (-σ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun tr htr ↦ ?_
        rw [(Finset.mem_filter.mp htr).2]; ring
      rw [h1]; dsimp only [wBd, shell, g]; exact weighted_fiber_toReal' adm gEnv eps ζ σ E jM M₀
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum, hBes_eq]
    exact mul_le_mul_of_nonneg_left
      (hsum_g.sum_le_tsum _ fun _ _ ↦ ENNReal.toReal_nonneg) hM₀
  exact (add_le_add (mul_le_mul_of_nonneg_left hSob_bound hT)
    (mul_le_mul_of_nonneg_left hBes_bound (sq_nonneg T))).trans_eq (by ring)

end Papers.arxiv_2606_26065
