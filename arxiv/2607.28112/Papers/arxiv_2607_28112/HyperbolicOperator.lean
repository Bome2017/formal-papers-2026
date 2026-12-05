module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.UltradiffSpaces
public import Papers.arxiv_2607_28112.UltraTestSpaces

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ultradifferentiable PDOs, Local Solvability, and Oliaro–Popivanov Phase Estimate

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Section 4.3: General finite-order PDOs `UltradiffPDO` on open subsets of
  `Fin d → ℝ`, continuous formal adjoint `UltradiffPDO.formalAdjoint` on `TestFunction U ℂ ⊤` with
  integration by parts (`integral_eval_mul_eq_integral_mul_formalAdjoint`,
  `integral_restrict_eval_mul_eq`), `[M, N]`-local solvability `IsLocallySolvableRoumieu` and
  `IsLocallySolvableBeurling`, and the hyperbolic operator `hyperbolicPDO`.
- Oliaro–Popivanov Lemma 2.1 (`\eqref{Oliaroequ25}`): the phase integral `phaseB` and its global
  upper bound `phaseB a b p q k ξ t t' ≤ C₁ * |ξ| ^ (1 / s)` for `t' ≤ t`.

## Main declarations

- `UltradiffPDO`, `UltradiffPDO.formalAdjoint`, `integral_eval_mul_eq_integral_mul_formalAdjoint`,
  `integral_restrict_eval_mul_eq`.
- `IsLocallySolvableRoumieu`, `IsLocallySolvableBeurling`,
  `not_isLocallySolvableRoumieu_gevrey_one`, `not_isLocallySolvableBeurling_gevrey_one`.
- `hyperbolicPDO`, `coeffsInRoumieu_hyperbolicPDO`, `coeffsInBeurling_hyperbolicPDO`,
  `eval_hyperbolicPDO_eq`.
- `phasePoly`, `phaseB`, `oliaroPopivanov_lemma2_1`.

## Source correspondence & errata

- `Convolvedweights.tex`: Section 4.3
  (`Definition \ref{locsovdef}`, `\eqref{Oliaroequ25}`).
- Errata: None.
-/

public section

namespace Papers.arxiv_2607_28112

open Complex Filter Finset MeasureTheory MultiIndex Real Set TopologicalSpace
open scoped ContDiff Distributions Topology

/-! ### Section 4.3: Ultradifferentiable PDOs, Formal Adjoint, and Local Solvability -/

section LinearPDOs

/-- Finite-order linear partial differential operator with smooth coefficients on `U ⊆ ℝ^d`. -/
@[ext]
structure UltradiffPDO {d : ℕ} (U : Opens (Fin d → ℝ)) where
  /-- Finite multi-index support of terms appearing in the operator. -/
  support : Finset (MultiIndex d)
  /-- Smooth coefficient function for each multi-index `α`. -/
  coeff : MultiIndex d → SmoothMap U ℂ

/-- Pointwise evaluation `(P u)(x) := ∑ α ∈ P.support, a_α(x) ∂^α u(x)`. -/
noncomputable def UltradiffPDO.eval {d : ℕ} {U : Opens (Fin d → ℝ)} (P : UltradiffPDO U)
    (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ α ∈ P.support, (P.coeff α).extend x * partialDerivVec ℝ α u x
theorem UltradiffPDO.eval_def {d : ℕ} {U : Opens (Fin d → ℝ)} (P : UltradiffPDO U)
    (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    P.eval u x = ∑ α ∈ P.support, (P.coeff α).extend x * partialDerivVec ℝ α u x := by rfl
@[simp, grind =] theorem UltradiffPDO.eval_apply {d : ℕ} {U : Opens (Fin d → ℝ)}
    (P : UltradiffPDO U) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    P.eval u x = ∑ α ∈ P.support, (P.coeff α).extend x * partialDerivVec ℝ α u x := by rfl

/-- Roumieu coefficient regularity: all coefficients of `P` lie in `ℰ_{\{M\}}(U)`. -/
def UltradiffPDO.CoeffsInRoumieu {d : ℕ} {U : Opens (Fin d → ℝ)} (P : UltradiffPDO U)
    (M : ℕ → ℝ) : Prop :=
  ∀ α ∈ P.support, ∃ f : UltradiffSeqRoumieu U M, f.val = P.coeff α
theorem UltradiffPDO.coeffsInRoumieu_def {d : ℕ} {U : Opens (Fin d → ℝ)} (P : UltradiffPDO U)
    (M : ℕ → ℝ) : P.CoeffsInRoumieu M =
      (∀ α ∈ P.support, ∃ f : UltradiffSeqRoumieu U M, f.val = P.coeff α) := by rfl
@[simp, grind =] theorem UltradiffPDO.coeffsInRoumieu_iff {d : ℕ} {U : Opens (Fin d → ℝ)}
    (P : UltradiffPDO U) (M : ℕ → ℝ) : P.CoeffsInRoumieu M ↔
      ∀ α ∈ P.support, ∃ f : UltradiffSeqRoumieu U M, f.val = P.coeff α := Iff.rfl

/-- Beurling coefficient regularity: all coefficients of `P` lie in `ℰ_{(M)}(U)`. -/
def UltradiffPDO.CoeffsInBeurling {d : ℕ} {U : Opens (Fin d → ℝ)} (P : UltradiffPDO U)
    (M : ℕ → ℝ) : Prop :=
  ∀ α ∈ P.support, ∃ f : UltradiffSeqBeurling U M, f.val = P.coeff α
theorem UltradiffPDO.coeffsInBeurling_def {d : ℕ} {U : Opens (Fin d → ℝ)} (P : UltradiffPDO U)
    (M : ℕ → ℝ) : P.CoeffsInBeurling M =
      (∀ α ∈ P.support, ∃ f : UltradiffSeqBeurling U M, f.val = P.coeff α) := by rfl
@[simp, grind =] theorem UltradiffPDO.coeffsInBeurling_iff {d : ℕ} {U : Opens (Fin d → ℝ)}
    (P : UltradiffPDO U) (M : ℕ → ℝ) : P.CoeffsInBeurling M ↔
      ∀ α ∈ P.support, ∃ f : UltradiffSeqBeurling U M, f.val = P.coeff α := Iff.rfl

/-- Restriction of a linear PDO `P` on `U` to an open subset `V ≤ U`. -/
noncomputable def UltradiffPDO.restrict {d : ℕ} {V U : Opens (Fin d → ℝ)} (hVU : V ≤ U)
    (P : UltradiffPDO U) : UltradiffPDO V where
  support := P.support
  coeff α := SmoothMap.restrictCLM ℂ hVU (P.coeff α)
@[simp, grind =] theorem UltradiffPDO.restrict_support {d : ℕ} {V U : Opens (Fin d → ℝ)}
    (hVU : V ≤ U) (P : UltradiffPDO U) : (P.restrict hVU).support = P.support := by rfl
@[simp, grind =] theorem UltradiffPDO.restrict_coeff {d : ℕ} {V U : Opens (Fin d → ℝ)}
    (hVU : V ≤ U) (P : UltradiffPDO U) (α : MultiIndex d) :
    (P.restrict hVU).coeff α = SmoothMap.restrictCLM ℂ hVU (P.coeff α) := by rfl

/-- Evaluating the restricted operator `P.restrict hVU` at `x ∈ V` agrees with `P.eval`. -/
theorem UltradiffPDO.restrict_eval {d : ℕ} {V U : Opens (Fin d → ℝ)} (hVU : V ≤ U)
    (P : UltradiffPDO U) (u : (Fin d → ℝ) → ℂ) {x : Fin d → ℝ} (hx : x ∈ V) :
    (P.restrict hVU).eval u x = P.eval u x := by
  simp only [eval_apply, restrict_support, restrict_coeff]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [(SmoothMap.restrictCLM ℂ hVU (P.coeff α)).extend_apply_of_mem hx,
    SmoothMap.restrictCLM_apply, (P.coeff α).extend_apply_of_mem (hVU hx)]

private lemma continuous_partialDerivVec {d : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (α : MultiIndex d) : Continuous (partialDerivVec ℝ α f) :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin d → ℝ) ℂ
    (fun k ↦ Pi.single (α.coordFun k) 1)).continuous).comp
      (hf.continuous_iteratedFDeriv (by simp))

private lemma contDiff_mulSmoothMap {d : ℕ} {U : Opens (Fin d → ℝ)} (g : SmoothMap U ℂ)
    {φ : (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ U) :
    ContDiff ℝ ∞ (fun x ↦ g.extend x * φ x) := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ (U : Set (Fin d → ℝ))
  · exact (g.contDiffAt_extend hx).mul hφ.contDiffAt
  · have hev : (fun y ↦ g.extend y * φ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsupp h)] with y hy
      simp [hy]
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev

/-- Pointwise multiplication by a smooth function `g : SmoothMap U ℂ` as a continuous
`ℂ`-linear operator on `TestFunction U ℂ ⊤`. -/
noncomputable def mulSmoothMapCLM {d : ℕ} {U : Opens (Fin d → ℝ)} (g : SmoothMap U ℂ) :
    TestFunction U ℂ ⊤ →L[ℂ] TestFunction U ℂ ⊤ :=
  TestFunction.limitCLM ℂ (fun φ ↦
    ⟨fun x ↦ g.extend x * φ x, contDiff_mulSmoothMap g φ.contDiff φ.tsupport_subset,
      φ.hasCompactSupport.mul_left,
      (tsupport_smul_subset_right g.extend φ).trans φ.tsupport_subset⟩)
    (fun K hKU ↦ (TestFunction.ofSupportedInCLM ℂ hKU).comp (ContDiffMapSupportedIn.mkCLM ℂ
      (fun f x ↦ g.extend x * f x) (fun _ _ _ ↦ by simp [mul_add])
      (fun c f x ↦ by simp [smul_eq_mul, mul_left_comm])
      (fun f ↦ contDiff_mulSmoothMap g f.contDiff (f.tsupport_subset.trans hKU))
      (fun f x hx ↦ by simp [f.zero_on_compl hx])
      fun i _ ↦ by
        have hbdj (j : ℕ) : ∃ M ≥ (0 : ℝ), ∀ x ∈ (K : Set (Fin d → ℝ)),
            ‖iteratedFDerivWithin ℝ j g.extend U x‖ ≤ M := by
          obtain ⟨M₀, hM₀⟩ := K.isCompact.exists_bound_of_continuousOn
            ((g.contDiffOn_extend.continuousOn_iteratedFDerivWithin
              (mod_cast le_top) U.isOpen.uniqueDiffOn).norm.mono hKU)
          exact ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ by
            have := hM₀ x hx; simp only [Real.norm_eq_abs, abs_norm] at this
            exact this.trans (le_max_left _ _)⟩
        choose M hM0 hMbd using hbdj
        let s : Finset ℕ := Finset.range (i + 1)
        let p := fun m ↦ ContDiffMapSupportedIn.seminorm ℂ (Fin d → ℝ) ℂ ⊤ K m
        refine ⟨s, ∑ j ∈ s, (i.choose j : ℝ) * M j,
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM0 j), fun f x hx ↦ ?_⟩
        have hxU : x ∈ (U : Set (Fin d → ℝ)) := hKU hx
        rw [← iteratedFDerivWithin_of_isOpen i U.isOpen hxU]
        refine (norm_iteratedFDerivWithin_mul_le g.contDiffOn_extend f.contDiff.contDiffOn
          U.isOpen.uniqueDiffOn hxU (mod_cast le_top)).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hf_le :
            ‖iteratedFDerivWithin ℝ (i - j) (f : (Fin d → ℝ) → ℂ) U x‖ ≤ (s.sup p) f := by
          rw [iteratedFDerivWithin_of_isOpen (i - j) U.isOpen hxU]
          exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
            (Seminorm.le_def.mp (Finset.le_sup (f := p)
              (Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))) f)
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (hMbd j x hx) hf_le (norm_nonneg _) (hM0 j))
          (Nat.cast_nonneg _)).trans_eq (by ring)))
    (fun _ _ _ ↦ by ext; rfl)
@[simp, grind =] theorem mulSmoothMapCLM_apply {d : ℕ} {U : Opens (Fin d → ℝ)} (g : SmoothMap U ℂ)
    (φ : TestFunction U ℂ ⊤) (x : Fin d → ℝ) :
    mulSmoothMapCLM g φ x = g.extend x * φ x := by rfl

/-- Multi-index partial derivative `∂^α` as a continuous `ℂ`-linear operator on
`TestFunction U ℂ ⊤`. -/
noncomputable def tfPartialDerivCLM {d : ℕ} {U : Opens (Fin d → ℝ)} (α : MultiIndex d) :
    TestFunction U ℂ ⊤ →L[ℂ] TestFunction U ℂ ⊤ :=
  (List.ofFn α.coordFun).foldr
    (fun i T ↦ (TestFunction.lineDerivCLM ℂ (Pi.single i 1)).comp T)
    (ContinuousLinearMap.id ℂ (TestFunction U ℂ ⊤))
theorem tfPartialDerivCLM_def {d : ℕ} {U : Opens (Fin d → ℝ)} (α : MultiIndex d) :
    tfPartialDerivCLM (U := U) α = (List.ofFn α.coordFun).foldr
      (fun i T ↦ (TestFunction.lineDerivCLM ℂ (Pi.single i 1)).comp T)
      (ContinuousLinearMap.id ℂ (TestFunction U ℂ ⊤)) := by rfl

private lemma sub_single_props {d : ℕ} {α : MultiIndex d} {i : Fin d} (hi : 1 ≤ α i) :
    Pi.single i 1 ≤ α ∧ Pi.single i 1 + (α - Pi.single i 1) = α ∧
      (α - Pi.single i 1).degree + 1 = α.degree := by
  have hle : Pi.single i 1 ≤ α := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hi
    · simp [hj]
  have hdeg1 : 1 ≤ α.degree := hi.trans (MultiIndex.apply_le_degree α i)
  refine ⟨hle, ?_, by rw [MultiIndex.degree_sub hle, MultiIndex.degree_single]; omega⟩
  ext j; by_cases hj : j = i
  · subst hj; simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
  · simp [hj]

private lemma foldr_comp_eq {d : ℕ} {U : Opens (Fin d → ℝ)}
    (l : List (Fin d)) (A B : TestFunction U ℂ ⊤ →L[ℂ] TestFunction U ℂ ⊤) :
    l.foldr (fun j T ↦ (TestFunction.lineDerivCLM ℂ (Pi.single j 1)).comp T) (A.comp B) =
      (l.foldr (fun j T ↦ (TestFunction.lineDerivCLM ℂ (Pi.single j 1)).comp T) A).comp B := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [List.foldr_cons, ih, ContinuousLinearMap.comp_assoc]

private lemma foldr_lineDerivCLM_apply {d : ℕ} {U : Opens (Fin d → ℝ)} :
    ∀ (n : ℕ) (α : MultiIndex d), α.degree = n → ∀ (l : List (Fin d)),
      (∀ j : Fin d, l.count j = α j) → ∀ (φ : TestFunction U ℂ ⊤) (x : Fin d → ℝ),
      (l.foldr (fun i T ↦ (TestFunction.lineDerivCLM ℂ (Pi.single i 1)).comp T)
        (ContinuousLinearMap.id ℂ (TestFunction U ℂ ⊤)) φ) x = partialDerivVec ℝ α φ x
  | 0, α, hdeg, l, hcount, φ, x => by
    have hα0 : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    have hl0 : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun j hj ↦ by
      have hc := hcount j; rw [hα0, Pi.zero_apply] at hc
      exact (List.count_pos_iff.mpr hj).ne' hc
    subst hα0; subst hl0; simp [partialDerivVec_zero]
  | n + 1, α, hdeg, [], hcount, φ, x => by
    exfalso; have : α.degree = 0 := by
      rw [MultiIndex.degree_def]
      exact Finset.sum_eq_zero fun j _ ↦ by simpa using (hcount j).symm
    omega
  | n + 1, α, hdeg, i :: l', hcount, φ, x => by
    let β : MultiIndex d := α - Pi.single i 1
    have hαi : 1 ≤ α i := by have hc := hcount i; rw [List.count_cons_self] at hc; omega
    obtain ⟨_, hsum, hβdeg'⟩ := sub_single_props hαi
    have hβdeg : β.degree = n := by have h' : β.degree + 1 = α.degree := hβdeg'; omega
    have hβcount : ∀ j : Fin d, l'.count j = β j := fun j ↦ by
      have hc := hcount j; by_cases hj : j = i
      · subst hj; rw [List.count_cons_self] at hc; simp [β]; omega
      · rw [List.count_cons_of_ne (Ne.symm hj)] at hc; simp [β, hj, hc]
    have hinner : ((l'.foldr (fun j T ↦ (TestFunction.lineDerivCLM ℂ (Pi.single j 1)).comp T)
        (ContinuousLinearMap.id ℂ (TestFunction U ℂ ⊤)) φ : TestFunction U ℂ ⊤) :
        (Fin d → ℝ) → ℂ) = partialDerivVec ℝ β φ :=
      funext (foldr_lineDerivCLM_apply n β hβdeg l' hβcount φ)
    simp only [List.foldr_cons, ContinuousLinearMap.comp_apply]
    rw [TestFunction.lineDerivCLM_apply_of_le le_top,
      ((TestFunction.contDiff _).differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
      hinner, ← hsum, partialDerivVec_single_add i β (φ.contDiff.contDiffAt.of_le (by simp))]

@[simp, grind =] theorem tfPartialDerivCLM_apply {d : ℕ} {U : Opens (Fin d → ℝ)}
    (α : MultiIndex d) (φ : TestFunction U ℂ ⊤) (x : Fin d → ℝ) :
    tfPartialDerivCLM α φ x = partialDerivVec ℝ α φ x := by
  rw [tfPartialDerivCLM_def]
  refine foldr_lineDerivCLM_apply α.degree α rfl (List.ofFn α.coordFun) (fun j ↦ ?_) φ x
  rw [List.count_ofFn]; simpa [Fintype.card_subtype] using MultiIndex.card_coordFun_eq α j

private lemma integral_fderiv_single_mul_testFun {d : ℕ} {U : Opens (Fin d → ℝ)}
    (i : Fin d) {w : (Fin d → ℝ) → ℂ} (hw : ContDiff ℝ ∞ w) (φ : TestFunction U ℂ ⊤) :
    ∫ v : Fin d → ℝ, fderiv ℝ w v (Pi.single i 1) * φ v =
      -(∫ v : Fin d → ℝ, w v * fderiv ℝ φ v (Pi.single i 1)) := by
  rcases d with _ | n
  · exact Fin.elim0 i
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have he_mp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    let K : Compacts (Fin (n + 1) → ℝ) := ⟨tsupport φ, φ.hasCompactSupport⟩
    have hφ_supp : EqOn (φ : (Fin (n + 1) → ℝ) → ℂ) 0 (K : Set _)ᶜ :=
      fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
    let w' : (Fin (n + 1) → ℝ) → ℂ := fun x ↦ fderiv ℝ w x (Pi.single i 1)
    let φ' : (Fin (n + 1) → ℝ) → ℂ := fun x ↦ fderiv ℝ φ x (Pi.single i 1)
    have hw'_cont : Continuous w' := (hw.continuous_fderiv (by simp)).clm_apply continuous_const
    have hφ'_cont : Continuous φ' :=
      (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hφ'_supp : EqOn φ' 0 (K : Set _)ᶜ := fun x hx ↦ by
      have hev : (φ : (Fin (n + 1) → ℝ) → ℂ) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (K.isCompact.isClosed.isOpen_compl.mem_nhds hx) hφ_supp
      simp [φ', hev.fderiv_eq]
    have hInt_comp : ∀ {g : (Fin (n + 1) → ℝ) → ℂ}, Continuous g → EqOn g 0 (K : Set _)ᶜ →
        Integrable (fun p : ℝ × (Fin n → ℝ) ↦ g (e.symm p)) (volume.prod volume) :=
      fun hg hgs ↦ (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
          K.isCompact fun x hx ↦ not_not.mp fun hxK ↦ hx (hgs hxK)))
    have hH1_comp := hInt_comp (hw'_cont.mul φ.continuous) fun _ hx ↦ by simp [hφ_supp hx]
    have hH2_comp := hInt_comp (hw.continuous.mul hφ'_cont) fun _ hx ↦ by simp [hφ'_supp hx]
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : Fin (n + 1) → ℝ)
    have hslice (y : Fin n → ℝ) :
        ∫ t : ℝ, w' (i.insertNth t y) * φ (i.insertNth t y) =
          -(∫ t : ℝ, w (i.insertNth t y) * φ' (i.insertNth t y)) := by
      have hcont_ins : Continuous (fun t : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) t y) :=
        continuous_pi fun k ↦ by
          induction k using i.succAboveCases
          · simp only [Fin.insertNth_apply_same]; exact continuous_id
          · simpa using continuous_const
      have hins (t : ℝ) :
          HasDerivAt (fun s : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) s y) (Pi.single i 1) t := by
        convert ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add
          (i.insertNth (α := fun _ ↦ ℝ) 0 y) using 1
        · ext s k; induction k using i.succAboveCases <;> simp [i.succAbove_ne]
        · simp
      have hInt_slice {a' b' : (Fin (n + 1) → ℝ) → ℂ} (ha : Continuous a') (hb : Continuous b')
          (hbs : EqOn b' 0 (K : Set _)ᶜ) :
          Integrable (fun t : ℝ ↦ a' (i.insertNth t y) * b' (i.insertNth t y)) :=
        ((ha.comp hcont_ins).mul (hb.comp hcont_ins)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
            fun t ht ↦ by
              by_contra htR; refine ht (mul_eq_zero_of_right _ (hbs fun hK ↦ htR ?_))
              have hjt : |t| ≤ ‖i.insertNth (α := fun _ ↦ ℝ) t y‖ := by
                simpa [Fin.insertNth_apply_same, Real.norm_eq_abs] using
                  norm_le_pi_norm (i.insertNth (α := fun _ ↦ ℝ) t y) i
              exact abs_le.mp (hjt.trans (by simpa using hR hK)))
      have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun t _ ↦ (hw.differentiable (by simp) (i.insertNth t y)).hasFDerivAt.comp_hasDerivAt t
          (hins t))
        (fun t _ ↦ (φ.contDiff.differentiable (by simp)
          (i.insertNth t y)).hasFDerivAt.comp_hasDerivAt t (hins t))
        (hInt_slice hw.continuous hφ'_cont hφ'_supp)
        (hInt_slice hw'_cont φ.continuous hφ_supp)
        (hInt_slice hw.continuous φ.continuous hφ_supp)
      have h1 : ∫ t : ℝ, w (i.insertNth t y) * φ' (i.insertNth t y) =
          -(∫ t : ℝ, w' (i.insertNth t y) * φ (i.insertNth t y)) := by
        simpa only [Function.comp_def] using hibp
      rw [h1, neg_neg]
    have hrewrite (g : (Fin (n + 1) → ℝ) → ℂ)
        (hg : Integrable (fun p ↦ g (e.symm p)) (volume.prod volume)) :
        ∫ v, g v = ∫ y : Fin n → ℝ, ∫ t : ℝ, g (i.insertNth t y) := by
      rw [← he_mp.symm.integral_comp']
      change ∫ p : ℝ × (Fin n → ℝ), g (e.symm p) ∂(volume.prod volume) = _
      rw [integral_prod_symm _ hg]; rfl
    change ∫ v, (w' * ⇑φ) v = -(∫ v, (w * φ') v)
    rw [hrewrite (w' * ⇑φ) hH1_comp, hrewrite (w * φ') hH2_comp, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall hslice)

/-- Integration by parts on `TestFunction U ℂ ⊤` for arbitrary multi-indices
`α : MultiIndex d`. -/
theorem integral_mul_partialDerivVec_eq_testFun {d : ℕ} {U : Opens (Fin d → ℝ)}
    (α : MultiIndex d) {u : (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (φ : TestFunction U ℂ ⊤) :
    ∫ v : Fin d → ℝ, partialDerivVec ℝ α u v * φ v =
      (-1 : ℂ) ^ α.degree * ∫ v : Fin d → ℝ, u v * partialDerivVec ℝ α φ v := by
  suffices hgen : ∀ (m : ℕ) (α : MultiIndex d), α.degree = m → ∀ (φ : TestFunction U ℂ ⊤),
      ∫ v : Fin d → ℝ, partialDerivVec ℝ α u v * φ v =
        (-1 : ℂ) ^ α.degree * ∫ v : Fin d → ℝ, u v * partialDerivVec ℝ α φ v from
    hgen α.degree α rfl φ
  intro m; induction m with
  | zero =>
    intro α hdeg φ
    have hα0 : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg
    subst hα0; simp [partialDerivVec_zero]
  | succ m ih =>
    intro α hdeg φ
    have hex : ∃ i : Fin d, α i ≠ 0 := by
      by_contra! h0
      have : α.degree = 0 := by
        rw [MultiIndex.degree_def]; exact Finset.sum_eq_zero fun i _ ↦ h0 i
      omega
    obtain ⟨i, hi⟩ := hex
    let β : MultiIndex d := α - Pi.single i 1
    obtain ⟨_, hsum, hβdeg'⟩ := sub_single_props (Nat.pos_of_ne_zero hi)
    have hβdeg : β.degree = m := by have h' : β.degree + 1 = α.degree := hβdeg'; omega
    let w : (Fin d → ℝ) → ℂ := partialDerivVec ℝ β u
    have hw : ContDiff ℝ ∞ w :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin β.degree ↦ Fin d → ℝ) ℂ
        (fun k ↦ Pi.single (β.coordFun k) 1)).contDiff.comp
        (hu.iteratedFDeriv_right (m := ∞) (by simp))
    have hstep1 : (fun v ↦ partialDerivVec ℝ α u v * φ v) =
        fun v ↦ fderiv ℝ w v (Pi.single i 1) * φ v := by
      ext v; rw [← hsum, partialDerivVec_single_add i β (hu.contDiffAt.of_le (by simp))]
    let ψ : TestFunction U ℂ ⊤ := TestFunction.lineDerivCLM ℂ (Pi.single i 1) φ
    have hstep2 : (fun v ↦ w v * fderiv ℝ φ v (Pi.single i 1)) = fun v ↦ w v * ψ v := by
      ext v; rw [show ψ v = (TestFunction.lineDerivCLM ℂ (Pi.single i 1) φ) v from rfl,
        TestFunction.lineDerivCLM_apply_of_le le_top,
        (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
    have hψ_eq : ∀ v, partialDerivVec ℝ β ψ v = partialDerivVec ℝ α φ v := fun v ↦ by
      let l : List (Fin d) := List.ofFn β.coordFun ++ [i]
      have hlcount : ∀ j : Fin d, l.count j = α j := fun j ↦ by
        dsimp only [l, β]; rw [List.count_append, List.count_ofFn]
        have hc := MultiIndex.card_coordFun_eq (α - Pi.single i 1) j
        simp only [Fintype.card_subtype] at hc
        rw [hc, Pi.sub_apply]
        by_cases hj : j = i
        · subst hj; have : 1 ≤ α j := Nat.pos_of_ne_zero hi; simp [Pi.single_eq_same]; omega
        · simp [Ne.symm hj]
      have hB := DFunLike.congr_fun (foldr_comp_eq (U := U) (List.ofFn β.coordFun)
        (ContinuousLinearMap.id ℂ _) (TestFunction.lineDerivCLM ℂ (Pi.single i 1))) φ
      have hfold := foldr_lineDerivCLM_apply α.degree α rfl l hlcount φ v
      have hfold2 : l.foldr (fun j T ↦ (TestFunction.lineDerivCLM ℂ (Pi.single j 1)).comp T)
          (ContinuousLinearMap.id ℂ _) φ =
          (List.ofFn β.coordFun).foldr
            (fun j T ↦ (TestFunction.lineDerivCLM ℂ (Pi.single j 1)).comp T)
            (ContinuousLinearMap.id ℂ _) ψ := by
        dsimp only [l, ψ]
        rw [List.foldr_append, List.foldr_cons, List.foldr_nil, ContinuousLinearMap.comp_id]
        simpa only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply] using hB
      rwa [hfold2, foldr_lineDerivCLM_apply β.degree β rfl (List.ofFn β.coordFun)
        (fun j ↦ by rw [List.count_ofFn]; simpa [Fintype.card_subtype] using
          MultiIndex.card_coordFun_eq β j) ψ v] at hfold
    rw [hstep1, integral_fderiv_single_mul_testFun i hw φ, hstep2, ih β hβdeg ψ,
      show (fun v ↦ u v * partialDerivVec ℝ β ψ v) =
        fun v ↦ u v * partialDerivVec ℝ α φ v from funext fun v ↦ by rw [hψ_eq v],
      hdeg, hβdeg, pow_succ']; ring

/-- Formal adjoint `P^* φ = ∑ α ∈ P.support, (-1)^{|α|} ∂^α (a_α φ)` as a continuous `ℂ`-linear
operator on `TestFunction U ℂ ⊤`. -/
noncomputable def UltradiffPDO.formalAdjoint {d : ℕ} {U : Opens (Fin d → ℝ)}
    (P : UltradiffPDO U) : TestFunction U ℂ ⊤ →L[ℂ] TestFunction U ℂ ⊤ :=
  ∑ α ∈ P.support,
    ((-1 : ℝ) ^ α.degree) • ((tfPartialDerivCLM α).comp (mulSmoothMapCLM (P.coeff α)))
theorem UltradiffPDO.formalAdjoint_def {d : ℕ} {U : Opens (Fin d → ℝ)} (P : UltradiffPDO U) :
    P.formalAdjoint = ∑ α ∈ P.support,
      ((-1 : ℝ) ^ α.degree) • ((tfPartialDerivCLM α).comp (mulSmoothMapCLM (P.coeff α))) := by
  rfl
@[simp, grind =] theorem UltradiffPDO.formalAdjoint_apply {d : ℕ} {U : Opens (Fin d → ℝ)}
    (P : UltradiffPDO U) (φ : TestFunction U ℂ ⊤) (x : Fin d → ℝ) :
    P.formalAdjoint φ x = ∑ α ∈ P.support,
      (-1 : ℂ) ^ α.degree * partialDerivVec ℝ α (mulSmoothMapCLM (P.coeff α) φ) x := by
  rw [formalAdjoint_def, sum_apply]
  have hsum : ∀ (S : Finset (MultiIndex d)) (T : MultiIndex d → TestFunction U ℂ ⊤),
      (∑ α ∈ S, T α) x = ∑ α ∈ S, T α x := fun S T ↦
    Finset.induction_on S (by simp) fun a S ha ih ↦ by simp [Finset.sum_insert ha, ih]
  rw [hsum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, real_smul, tfPartialDerivCLM_apply]
  push_cast; rfl

/-- Integration by parts identity for arbitrary linear PDOs `P : UltradiffPDO U`:
`∫ (Pu)(v) φ(v) dv = ∫ u(v) (P^* φ)(v) dv`. -/
theorem integral_eval_mul_eq_integral_mul_formalAdjoint {d : ℕ} {U : Opens (Fin d → ℝ)}
    (P : UltradiffPDO U) {u : (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (φ : TestFunction U ℂ ⊤) :
    ∫ v : Fin d → ℝ, P.eval u v * φ v = ∫ v : Fin d → ℝ, u v * P.formalAdjoint φ v := by
  have hL : (fun v ↦ P.eval u v * φ v) =
      fun v ↦ ∑ α ∈ P.support, partialDerivVec ℝ α u v * mulSmoothMapCLM (P.coeff α) φ v := by
    ext v; simp only [UltradiffPDO.eval_apply, Finset.sum_mul, mulSmoothMapCLM_apply]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hR : (fun v ↦ u v * P.formalAdjoint φ v) = fun v ↦ ∑ α ∈ P.support,
      (-1 : ℂ) ^ α.degree * (u v * partialDerivVec ℝ α (mulSmoothMapCLM (P.coeff α) φ) v) := by
    ext v; simp only [UltradiffPDO.formalAdjoint_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hIntL (α : MultiIndex d) :
      Integrable (fun v ↦ partialDerivVec ℝ α u v * mulSmoothMapCLM (P.coeff α) φ v) volume :=
    ((continuous_partialDerivVec hu α).mul
      (mulSmoothMapCLM (P.coeff α) φ).continuous).integrable_of_hasCompactSupport
      (mulSmoothMapCLM (P.coeff α) φ).hasCompactSupport.mul_left
  have hIntR (α : MultiIndex d) :
      Integrable (fun v ↦ (-1 : ℂ) ^ α.degree *
        (u v * partialDerivVec ℝ α (mulSmoothMapCLM (P.coeff α) φ) v)) volume := by
    let ψ := mulSmoothMapCLM (P.coeff α) φ
    have hsupp : HasCompactSupport (partialDerivVec ℝ α ψ) :=
      HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun x hx ↦ by
        by_contra hxK
        have hev : (ψ : (Fin d → ℝ) → ℂ) =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
          (ψ.hasCompactSupport.isClosed.isOpen_compl.mem_nhds hxK)
          fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
        exact hx (by rw [partialDerivVec_congr_of_eventuallyEq hev α, partialDerivVec_zero_fun])
    exact (continuous_const.mul (hu.continuous.mul
      (continuous_partialDerivVec ψ.contDiff α))).integrable_of_hasCompactSupport
      hsupp.mul_left.mul_left
  rw [hL, hR, integral_finsetSum _ (fun α _ ↦ hIntL α), integral_finsetSum _ (fun α _ ↦ hIntR α)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_const_mul]
  exact integral_mul_partialDerivVec_eq_testFun α hu (mulSmoothMapCLM (P.coeff α) φ)

/-- Integration by parts for a restricted PDO `P.restrict hVU` against a test function on `V`. -/
theorem integral_restrict_eval_mul_eq {d : ℕ} {V U : Opens (Fin d → ℝ)} (hVU : V ≤ U)
    (P : UltradiffPDO U) {u f : (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (hsol : ∀ v ∈ V, P.eval u v = f v) (ψ : TestFunction V ℂ ⊤) :
    ∫ v : Fin d → ℝ, u v * (P.restrict hVU).formalAdjoint ψ v =
      ∫ v : Fin d → ℝ, f v * ψ v := by
  rw [← integral_eval_mul_eq_integral_mul_formalAdjoint (P.restrict hVU) hu ψ]
  congr 1 with v
  by_cases hv : v ∈ (V : Set (Fin d → ℝ))
  · rw [UltradiffPDO.restrict_eval hVU P u hv, hsol v hv]
  · have hψ0 : ψ v = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hv (ψ.tsupport_subset h)
    simp [hψ0]

/-- Roumieu `{M, N}`-local solvability at `x₀ ∈ U` (`Definition \ref{locsovdef}`). -/
def IsLocallySolvableRoumieu {d : ℕ} (U : Opens (Fin d → ℝ)) (x₀ : Fin d → ℝ)
    (M N : ℕ → ℝ) (P : UltradiffPDO U) : Prop :=
  IsLogConvex1D M ∧ IsWeightSeq1D M ∧ IsNonQuasianalytic1D M ∧
    IsLogConvex1D N ∧ IsWeightSeq1D N ∧ IsNonQuasianalytic1D N ∧
    P.CoeffsInRoumieu M ∧
  ∃ (V : Opens (Fin d → ℝ)) (hVU : V ≤ U), x₀ ∈ V ∧
    (∃ K : ℕ → ℝ, IsLCSeq K ∧ IsNonQuasianalytic1D K ∧
      ∀ ψ : UltraTestSeqRoumieu V K,
        (∃ ψ' : UltraTestSeqRoumieu V N, ψ'.val = ψ.val) ∧
        (∃ φ : UltraTestSeqRoumieu V N, φ.val = (P.restrict hVU).formalAdjoint ψ.val)) ∧
    ∀ f : UltraTestSeqRoumieu V M, ∃ u : UltraDistributionSeqRoumieu V N,
      ∀ (ψ φ : UltraTestSeqRoumieu V N),
        φ.val = (P.restrict hVU).formalAdjoint ψ.val →
          u φ = ∫ y, f.val y * ψ.val y
theorem isLocallySolvableRoumieu_def {d : ℕ} (U : Opens (Fin d → ℝ)) (x₀ : Fin d → ℝ)
    (M N : ℕ → ℝ) (P : UltradiffPDO U) : IsLocallySolvableRoumieu U x₀ M N P =
      (IsLogConvex1D M ∧ IsWeightSeq1D M ∧ IsNonQuasianalytic1D M ∧
        IsLogConvex1D N ∧ IsWeightSeq1D N ∧ IsNonQuasianalytic1D N ∧
        P.CoeffsInRoumieu M ∧
      ∃ (V : Opens (Fin d → ℝ)) (hVU : V ≤ U), x₀ ∈ V ∧
        (∃ K : ℕ → ℝ, IsLCSeq K ∧ IsNonQuasianalytic1D K ∧
          ∀ ψ : UltraTestSeqRoumieu V K,
            (∃ ψ' : UltraTestSeqRoumieu V N, ψ'.val = ψ.val) ∧
            (∃ φ : UltraTestSeqRoumieu V N, φ.val = (P.restrict hVU).formalAdjoint ψ.val)) ∧
        ∀ f : UltraTestSeqRoumieu V M, ∃ u : UltraDistributionSeqRoumieu V N,
          ∀ (ψ φ : UltraTestSeqRoumieu V N),
            φ.val = (P.restrict hVU).formalAdjoint ψ.val →
              u φ = ∫ y, f.val y * ψ.val y) := by rfl
@[simp, grind =] theorem isLocallySolvableRoumieu_iff {d : ℕ} {U : Opens (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} {M N : ℕ → ℝ} {P : UltradiffPDO U} :
    IsLocallySolvableRoumieu U x₀ M N P ↔
      IsLogConvex1D M ∧ IsWeightSeq1D M ∧ IsNonQuasianalytic1D M ∧
        IsLogConvex1D N ∧ IsWeightSeq1D N ∧ IsNonQuasianalytic1D N ∧
        P.CoeffsInRoumieu M ∧
      ∃ (V : Opens (Fin d → ℝ)) (hVU : V ≤ U), x₀ ∈ V ∧
        (∃ K : ℕ → ℝ, IsLCSeq K ∧ IsNonQuasianalytic1D K ∧
          ∀ ψ : UltraTestSeqRoumieu V K,
            (∃ ψ' : UltraTestSeqRoumieu V N, ψ'.val = ψ.val) ∧
            (∃ φ : UltraTestSeqRoumieu V N, φ.val = (P.restrict hVU).formalAdjoint ψ.val)) ∧
        ∀ f : UltraTestSeqRoumieu V M, ∃ u : UltraDistributionSeqRoumieu V N,
          ∀ (ψ φ : UltraTestSeqRoumieu V N),
            φ.val = (P.restrict hVU).formalAdjoint ψ.val →
              u φ = ∫ y, f.val y * ψ.val y := Iff.rfl

/-- Beurling `(M, N)`-local solvability at `x₀ ∈ U` (`Definition \ref{locsovdef}`). -/
def IsLocallySolvableBeurling {d : ℕ} (U : Opens (Fin d → ℝ)) (x₀ : Fin d → ℝ)
    (M N : ℕ → ℝ) (P : UltradiffPDO U) : Prop :=
  IsLogConvex1D M ∧ IsWeightSeq1D M ∧ IsNonQuasianalytic1D M ∧
    IsLogConvex1D N ∧ IsWeightSeq1D N ∧ IsNonQuasianalytic1D N ∧
    P.CoeffsInBeurling M ∧
  ∃ (V : Opens (Fin d → ℝ)) (hVU : V ≤ U), x₀ ∈ V ∧
    (∃ K : ℕ → ℝ, IsLCSeq K ∧ IsNonQuasianalytic1D K ∧
      ∀ ψ : UltraTestSeqBeurling V K,
        (∃ ψ' : UltraTestSeqBeurling V N, ψ'.val = ψ.val) ∧
        (∃ φ : UltraTestSeqBeurling V N, φ.val = (P.restrict hVU).formalAdjoint ψ.val)) ∧
    ∀ f : UltraTestSeqBeurling V M, ∃ u : UltraDistributionSeqBeurling V N,
      ∀ (ψ φ : UltraTestSeqBeurling V N),
        φ.val = (P.restrict hVU).formalAdjoint ψ.val →
          u φ = ∫ y, f.val y * ψ.val y
theorem isLocallySolvableBeurling_def {d : ℕ} (U : Opens (Fin d → ℝ)) (x₀ : Fin d → ℝ)
    (M N : ℕ → ℝ) (P : UltradiffPDO U) : IsLocallySolvableBeurling U x₀ M N P =
      (IsLogConvex1D M ∧ IsWeightSeq1D M ∧ IsNonQuasianalytic1D M ∧
        IsLogConvex1D N ∧ IsWeightSeq1D N ∧ IsNonQuasianalytic1D N ∧
        P.CoeffsInBeurling M ∧
      ∃ (V : Opens (Fin d → ℝ)) (hVU : V ≤ U), x₀ ∈ V ∧
        (∃ K : ℕ → ℝ, IsLCSeq K ∧ IsNonQuasianalytic1D K ∧
          ∀ ψ : UltraTestSeqBeurling V K,
            (∃ ψ' : UltraTestSeqBeurling V N, ψ'.val = ψ.val) ∧
            (∃ φ : UltraTestSeqBeurling V N, φ.val = (P.restrict hVU).formalAdjoint ψ.val)) ∧
        ∀ f : UltraTestSeqBeurling V M, ∃ u : UltraDistributionSeqBeurling V N,
          ∀ (ψ φ : UltraTestSeqBeurling V N),
            φ.val = (P.restrict hVU).formalAdjoint ψ.val →
              u φ = ∫ y, f.val y * ψ.val y) := by rfl
@[simp, grind =] theorem isLocallySolvableBeurling_iff {d : ℕ} {U : Opens (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} {M N : ℕ → ℝ} {P : UltradiffPDO U} :
    IsLocallySolvableBeurling U x₀ M N P ↔
      IsLogConvex1D M ∧ IsWeightSeq1D M ∧ IsNonQuasianalytic1D M ∧
        IsLogConvex1D N ∧ IsWeightSeq1D N ∧ IsNonQuasianalytic1D N ∧
        P.CoeffsInBeurling M ∧
      ∃ (V : Opens (Fin d → ℝ)) (hVU : V ≤ U), x₀ ∈ V ∧
        (∃ K : ℕ → ℝ, IsLCSeq K ∧ IsNonQuasianalytic1D K ∧
          ∀ ψ : UltraTestSeqBeurling V K,
            (∃ ψ' : UltraTestSeqBeurling V N, ψ'.val = ψ.val) ∧
            (∃ φ : UltraTestSeqBeurling V N, φ.val = (P.restrict hVU).formalAdjoint ψ.val)) ∧
        ∀ f : UltraTestSeqBeurling V M, ∃ u : UltraDistributionSeqBeurling V N,
          ∀ (ψ φ : UltraTestSeqBeurling V N),
            φ.val = (P.restrict hVU).formalAdjoint ψ.val →
              u φ = ∫ y, f.val y * ψ.val y := Iff.rfl

/-- Non-quasianalyticity of `N` is enforced by `IsLocallySolvableRoumieu`: the analytic
Gevrey sequence `gevreySeq 1` cannot serve as target regularity `N`. -/
theorem not_isLocallySolvableRoumieu_gevrey_one {d : ℕ} (U : Opens (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (M : ℕ → ℝ) (P : UltradiffPDO U) :
    ¬ IsLocallySolvableRoumieu U x₀ M (gevreySeq 1) P :=
  fun h ↦ lt_irrefl (1 : ℝ) (isNonQuasianalytic1D_gevreySeq_iff.mp h.2.2.2.2.2.1)

/-- Non-quasianalyticity of `N` is enforced by `IsLocallySolvableBeurling`: the analytic
Gevrey sequence `gevreySeq 1` cannot serve as target regularity `N`. -/
theorem not_isLocallySolvableBeurling_gevrey_one {d : ℕ} (U : Opens (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (M : ℕ → ℝ) (P : UltradiffPDO U) :
    ¬ IsLocallySolvableBeurling U x₀ M (gevreySeq 1) P :=
  fun h ↦ lt_irrefl (1 : ℝ) (isNonQuasianalytic1D_gevreySeq_iff.mp h.2.2.2.2.2.1)

/-- Smoothness of `v ↦ c * (v 0)^n` on `ℝ^2`. -/
theorem contDiff_const_mul_coord_pow (n : ℕ) (c : ℂ) :
    ContDiff ℝ ∞ (fun v : Fin 2 → ℝ ↦ c * (v 0 : ℂ) ^ n) :=
  contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff).pow n)

/-- Higher-order iterated Fréchet derivatives of `v ↦ c * (v 0)^n` vanish for `n < m`. -/
theorem iteratedFDeriv_const_mul_coord_pow_eq_zero :
    ∀ (n : ℕ) (c : ℂ) (m : ℕ), n < m → ∀ x : Fin 2 → ℝ,
      iteratedFDeriv ℝ m (fun v : Fin 2 → ℝ ↦ c * (v 0 : ℂ) ^ n) x = 0
  | 0, c, m, hm, x => by
    simp only [pow_zero, mul_one]
    exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Fin 2 → ℝ) (Nat.ne_of_gt hm) c) x
  | n + 1, c, m, hm, x => by
    rcases m with _ | m'
    · omega
    · let L0 : (Fin 2 → ℝ) →L[ℝ] ℂ :=
        Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
      let toLin0 : ℂ →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℂ) := LinearMap.toContinuousLinearMap
        { toFun := fun z ↦ z • L0
          map_add' := fun z w ↦ by ext v; simp [add_mul]
          map_smul' := fun r z ↦ by ext v; simp [mul_assoc] }
      let g : (Fin 2 → ℝ) → ℂ := fun y ↦ (c * ((n + 1 : ℕ) : ℂ)) * (y 0 : ℂ) ^ n
      have hfd : fderiv ℝ (fun v : Fin 2 → ℝ ↦ c * (v 0 : ℂ) ^ (n + 1)) = toLin0 ∘ g := by
        ext y v
        have h1 := ((hasDerivAt_pow (n + 1) (y 0 : ℂ)).comp_hasFDerivAt y
          L0.hasFDerivAt).const_mul c
        have hfn : (fun y : Fin 2 → ℝ ↦ c * ((fun x : ℂ ↦ x ^ (n + 1)) ∘ ⇑L0) y) =
            fun v ↦ c * (v 0 : ℂ) ^ (n + 1) := rfl
        have h1' := h1.fderiv
        rw [hfn] at h1'
        simpa [L0, toLin0, g, smul_eq_mul, mul_assoc] using DFunLike.congr_fun h1' v
      ext w
      rw [iteratedFDeriv_succ_apply_right, hfd,
        toLin0.iteratedFDeriv_comp_left (contDiff_const_mul_coord_pow n _).contDiffAt
          (by simp : (m' : ℕ∞ω) ≤ ∞),
        iteratedFDeriv_const_mul_coord_pow_eq_zero n (c * ((n + 1 : ℕ) : ℂ)) m' (by omega) x]
      simp

private lemma hasUltraWeightBound_const_mul_coord_pow {U : Opens (Fin 2 → ℝ)} {M : ℕ → ℝ}
    (hM : IsPosSeq1D M) (n : ℕ) (c : ℂ) (K : Compacts U) {h : ℝ} (hh : 0 < h) :
    HasUltraWeightBound (seqWeight M h) (Subtype.val '' (K : Set U))
      (SmoothMap.ofContDiff (Ω := U) (fun v : Fin 2 → ℝ ↦ c * (v 0 : ℂ) ^ n)
        (contDiff_const_mul_coord_pow n c)).extend := by
  let g : (Fin 2 → ℝ) → ℂ := fun v ↦ c * (v 0 : ℂ) ^ n
  let sm : SmoothMap U ℂ := SmoothMap.ofContDiff g (contDiff_const_mul_coord_pow n c)
  have hMp := isPosSeq1D_iff.mp hM
  have hK : IsCompact (Subtype.val '' (K : Set U)) := K.isCompact.image continuous_subtype_val
  let S : Finset (MultiIndex 2) := MultiIndex.iicFinset (fun _ ↦ n)
  have hbd_β (β : MultiIndex 2) : ∃ B ≥ (0 : ℝ), ∀ x ∈ (Subtype.val '' (K : Set U)),
      ‖partialDerivVec ℝ β g x‖ ≤ B := by
    obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn
      (continuous_partialDerivVec (contDiff_const_mul_coord_pow n c) β).norm.continuousOn
    exact ⟨max B₀ 0, le_max_right _ _, fun x hx ↦ by
      have := hB₀ x hx; simp only [Real.norm_eq_abs, abs_norm] at this
      exact this.trans (le_max_left _ _)⟩
  choose B hB0 hBbd using hbd_β
  have hsw : ∀ p : ℕ, 0 ≤ seqWeight M h p := fun p ↦ by
    rw [seqWeight_apply]; exact mul_nonneg (pow_nonneg hh.le _) (hMp p).le
  let C : ℝ := S.sup' ⟨0, MultiIndex.zero_mem_iicFinset _⟩ fun β ↦ B β / seqWeight M h β.degree
  have hC : 0 ≤ C := (div_nonneg (hB0 0) (hsw _)).trans (Finset.le_sup'
      (fun β ↦ B β / seqWeight M h β.degree) (MultiIndex.zero_mem_iicFinset _))
  refine hasUltraWeightBound_iff.mpr ⟨C, hC, fun β x hx ↦ ?_⟩
  obtain ⟨y, hyK, rfl⟩ := hx
  have hev : sm.extend =ᶠ[𝓝 y.1] g := by
    filter_upwards [U.isOpen.mem_nhds y.2] with z hz
    rw [sm.extend_apply_of_mem hz, SmoothMap.ofContDiff_apply]
  rw [partialDerivVec_congr_of_eventuallyEq hev β]
  by_cases hdeg : β.degree ≤ n
  · have hmem : β ∈ S := MultiIndex.mem_iicFinset_iff.mpr fun i ↦
      (MultiIndex.apply_le_degree β i).trans hdeg
    have hpos : 0 < seqWeight M h β.degree := by
      rw [seqWeight_apply]; exact mul_pos (pow_pos hh _) (hMp _)
    exact (hBbd β y.1 ⟨y, hyK, rfl⟩).trans ((div_le_iff₀ hpos).mp
      (Finset.le_sup' (fun γ ↦ B γ / seqWeight M h γ.degree) hmem))
  · push Not at hdeg
    rw [partialDerivVec_def, iteratedFDeriv_const_mul_coord_pow_eq_zero n c β.degree hdeg y.1,
      zero_apply, norm_zero]
    exact mul_nonneg hC (hsw _)

private lemma mem_smBeurlSub_const_mul_coord_pow {U : Opens (Fin 2 → ℝ)} {M : ℕ → ℝ}
    (hM : IsPosSeq1D M) (n : ℕ) (c : ℂ) :
    SmoothMap.ofContDiff (Ω := U) (fun v : Fin 2 → ℝ ↦ c * (v 0 : ℂ) ^ n)
      (contDiff_const_mul_coord_pow n c) ∈
      smBeurlSub U (fun ι h ↦ seqWeight (constMatrix1D M ι) h) := fun K ι _ _ hh ↦ by
  dsimp only; rw [show constMatrix1D M ι = M from funext fun p ↦ constMatrix1D_apply M ι p]
  exact hasUltraWeightBound_const_mul_coord_pow hM n c K hh

private lemma mem_smRoumSub_const_mul_coord_pow {U : Opens (Fin 2 → ℝ)} {M : ℕ → ℝ}
    (hM : IsPosSeq1D M) (n : ℕ) (c : ℂ) :
    SmoothMap.ofContDiff (Ω := U) (fun v : Fin 2 → ℝ ↦ c * (v 0 : ℂ) ^ n)
      (contDiff_const_mul_coord_pow n c) ∈
      smRoumSub U (fun ι h ↦ seqWeight (constMatrix1D M ι) h) := fun K ↦
  Submodule.mem_iSup_of_mem (⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩)
    (mem_smBeurlSub_const_mul_coord_pow hM n c K zero_lt_one zero_lt_one)

/-- Hyperbolic operator `P(t, ∂_t, D_x) = ∂_t + a t^p D_x^{2k} - b t^q D_x^k` on `U ⊆ ℝ^2`
with coordinates `v 0 = t`, `v 1 = x`, and `D_x = -i ∂_x`. -/
noncomputable def hyperbolicPDO (U : Opens (Fin 2 → ℝ)) (a b : ℝ) (p q k : ℕ) :
    UltradiffPDO U where
  support := {Pi.single 0 1, Pi.single 1 (2 * k), Pi.single 1 k}
  coeff α :=
    (if α = Pi.single 0 1 then SmoothMap.ofContDiff
      (fun v : Fin 2 → ℝ ↦ (1 : ℂ) * (v 0 : ℂ) ^ 0) (contDiff_const_mul_coord_pow 0 1) else 0) +
    (if α = Pi.single 1 (2 * k) then SmoothMap.ofContDiff
      (fun v : Fin 2 → ℝ ↦ ((a : ℂ) * (-Complex.I) ^ (2 * k)) * (v 0 : ℂ) ^ p)
      (contDiff_const_mul_coord_pow p _) else 0) +
    (if α = Pi.single 1 k then SmoothMap.ofContDiff
      (fun v : Fin 2 → ℝ ↦ (-(b : ℂ) * (-Complex.I) ^ k) * (v 0 : ℂ) ^ q)
      (contDiff_const_mul_coord_pow q _) else 0)

/-- Coefficients of `hyperbolicPDO` lie in `ℰ_{\{M\}}(U)` for every positive sequence `M`. -/
theorem coeffsInRoumieu_hyperbolicPDO (U : Opens (Fin 2 → ℝ)) (a b : ℝ) (p q k : ℕ)
    {M : ℕ → ℝ} (hM : IsPosSeq1D M) : (hyperbolicPDO U a b p q k).CoeffsInRoumieu M := by
  intro α _; refine ⟨⟨(hyperbolicPDO U a b p q k).coeff α, ?_⟩, rfl⟩
  dsimp only [hyperbolicPDO]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · split_ifs <;> [exact mem_smRoumSub_const_mul_coord_pow hM 0 1; exact Submodule.zero_mem _]
  · split_ifs <;> [exact mem_smRoumSub_const_mul_coord_pow hM p _; exact Submodule.zero_mem _]
  · split_ifs <;> [exact mem_smRoumSub_const_mul_coord_pow hM q _; exact Submodule.zero_mem _]

/-- Coefficients of `hyperbolicPDO` lie in `ℰ_{(M)}(U)` for every positive sequence `M`. -/
theorem coeffsInBeurling_hyperbolicPDO (U : Opens (Fin 2 → ℝ)) (a b : ℝ) (p q k : ℕ)
    {M : ℕ → ℝ} (hM : IsPosSeq1D M) : (hyperbolicPDO U a b p q k).CoeffsInBeurling M := by
  intro α _; refine ⟨⟨(hyperbolicPDO U a b p q k).coeff α, ?_⟩, rfl⟩
  dsimp only [hyperbolicPDO]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · split_ifs <;> [exact mem_smBeurlSub_const_mul_coord_pow hM 0 1; exact Submodule.zero_mem _]
  · split_ifs <;> [exact mem_smBeurlSub_const_mul_coord_pow hM p _; exact Submodule.zero_mem _]
  · split_ifs <;> [exact mem_smBeurlSub_const_mul_coord_pow hM q _; exact Submodule.zero_mem _]

/-- Pointwise action `(P(t, ∂_t, D_x) u)(v) = ∂_t u(v) + a t^p D_x^{2k} u(v) - b t^q D_x^k u(v)`
for `v ∈ U`. -/
theorem eval_hyperbolicPDO_eq {U : Opens (Fin 2 → ℝ)} (a b : ℝ) (p q k : ℕ)
    (u : (Fin 2 → ℝ) → ℂ) {v : Fin 2 → ℝ} (hv : v ∈ U) :
    (hyperbolicPDO U a b p q k).eval u v =
      partialDerivVec ℝ (Pi.single 0 1) u v +
        ((a * (v 0) ^ p : ℝ) : ℂ) * (-Complex.I) ^ (2 * k) *
          partialDerivVec ℝ (Pi.single 1 (2 * k)) u v -
        ((b * (v 0) ^ q : ℝ) : ℂ) * (-Complex.I) ^ k *
          partialDerivVec ℝ (Pi.single 1 k) u v := by
  rw [UltradiffPDO.eval_apply]
  have hext : ∀ α, ((hyperbolicPDO U a b p q k).coeff α).extend v =
      (if α = Pi.single 0 1 then (1 : ℂ) else 0) +
      (if α = Pi.single 1 (2 * k) then
        ((a * (v 0) ^ p : ℝ) : ℂ) * (-Complex.I) ^ (2 * k) else 0) +
      (if α = Pi.single 1 k then
        -((b * (v 0) ^ q : ℝ) : ℂ) * (-Complex.I) ^ k else 0) := fun α ↦ by
    rw [SmoothMap.extend_apply_of_mem _ hv]; dsimp only [hyperbolicPDO]
    simp only [FunLike.coe_add, Pi.add_apply]; congr 1
    · congr 1
      · split_ifs <;> simp [SmoothMap.ofContDiff_apply]
      · split_ifs
        · simp only [SmoothMap.ofContDiff_apply]; push_cast; ring
        · simp
    · split_ifs
      · simp only [SmoothMap.ofContDiff_apply]; push_cast; ring
      · simp
  simp_rw [hext, add_mul, Finset.sum_add_distrib]
  have hite {α₀ : MultiIndex 2} (hmem : α₀ ∈ (hyperbolicPDO U a b p q k).support) (c : ℂ) :
      (∑ α ∈ (hyperbolicPDO U a b p q k).support,
        (if α = α₀ then c else 0) * partialDerivVec ℝ α u v) =
        c * partialDerivVec ℝ α₀ u v := by
    rw [Finset.sum_eq_single α₀ (fun α _ hne ↦ by simp [hne]) (fun h ↦ absurd hmem h)]; simp
  rw [hite (by simp [hyperbolicPDO]), hite (by simp [hyperbolicPDO]),
    hite (by simp [hyperbolicPDO])]; ring

end LinearPDOs

/-! ### Section 4.3: Oliaro–Popivanov Phase Estimate (`\eqref{Oliaroequ25}`) -/

section OliaroPopivanov

/-- Symbol polynomial `a y^p ξ^{2k} - b y^q ξ^k` in `Main` ODE `(2.2)`. -/
def phasePoly (a b : ℝ) (p q k : ℕ) (ξ y : ℝ) : ℝ :=
  a * y ^ p * ξ ^ (2 * k) - b * y ^ q * ξ ^ k
theorem phasePoly_def (a b : ℝ) (p q k : ℕ) (ξ y : ℝ) :
    phasePoly a b p q k ξ y = a * y ^ p * ξ ^ (2 * k) - b * y ^ q * ξ ^ k := by rfl
@[simp, grind =] theorem phasePoly_apply (a b : ℝ) (p q k : ℕ) (ξ y : ℝ) :
    phasePoly a b p q k ξ y = a * y ^ p * ξ ^ (2 * k) - b * y ^ q * ξ ^ k := by rfl

/-- Integrated phase `B(ξ, t, t') = -∫_{t'}^t (a y^p ξ^{2k} - b y^q ξ^k) dy`. -/
noncomputable def phaseB (a b : ℝ) (p q k : ℕ) (ξ t t' : ℝ) : ℝ :=
  -(a * ((t ^ (p + 1) - t' ^ (p + 1)) / ((p : ℝ) + 1)) * ξ ^ (2 * k) -
    b * ((t ^ (q + 1) - t' ^ (q + 1)) / ((q : ℝ) + 1)) * ξ ^ k)
theorem phaseB_def (a b : ℝ) (p q k : ℕ) (ξ t t' : ℝ) :
    phaseB a b p q k ξ t t' =
      -(a * ((t ^ (p + 1) - t' ^ (p + 1)) / ((p : ℝ) + 1)) * ξ ^ (2 * k) -
        b * ((t ^ (q + 1) - t' ^ (q + 1)) / ((q : ℝ) + 1)) * ξ ^ k) := by rfl
@[simp, grind =] theorem phaseB_apply (a b : ℝ) (p q k : ℕ) (ξ t t' : ℝ) :
    phaseB a b p q k ξ t t' =
      -(a * ((t ^ (p + 1) - t' ^ (p + 1)) / ((p : ℝ) + 1)) * ξ ^ (2 * k) -
        b * ((t ^ (q + 1) - t' ^ (q + 1)) / ((q : ℝ) + 1)) * ξ ^ k) := by rfl

/-- Integral representation `B(ξ, t, t') = -∫ y in t'..t, phasePoly a b p q k ξ y`. -/
theorem phaseB_eq_neg_integral (a b : ℝ) (p q k : ℕ) (ξ t t' : ℝ) :
    phaseB a b p q k ξ t t' = -∫ y in t'..t, phasePoly a b p q k ξ y := by
  have hF (y : ℝ) : HasDerivAt (fun y ↦ a * (y ^ (p + 1) / ((p : ℝ) + 1)) * ξ ^ (2 * k) -
      b * (y ^ (q + 1) / ((q : ℝ) + 1)) * ξ ^ k) (phasePoly a b p q k ξ y) y := by
    have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
    have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    convert ((((hasDerivAt_pow (p + 1) y).div_const ((p : ℝ) + 1)).const_mul a).mul_const
      (ξ ^ (2 * k))).sub
      ((((hasDerivAt_pow (q + 1) y).div_const ((q : ℝ) + 1)).const_mul b).mul_const
        (ξ ^ k)) using 1
    rw [phasePoly_apply]; push_cast; field_simp [hp1, hq1]
  have hcont : Continuous (phasePoly a b p q k ξ) := by
    change Continuous fun y ↦ phasePoly a b p q k ξ y; simp only [phasePoly_apply]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF y)
    (hcont.intervalIntegrable t' t), phaseB_apply]; ring

/-- Additivity `B(ξ, t, t') = B(ξ, t, t'') + B(ξ, t'', t')`. -/
theorem phaseB_add (a b : ℝ) (p q k : ℕ) (ξ t t'' t' : ℝ) :
    phaseB a b p q k ξ t t' = phaseB a b p q k ξ t t'' + phaseB a b p q k ξ t'' t' := by
  simp only [phaseB_apply]; ring

/-- Time derivative `∂_t B(ξ, t, t') = -phasePoly a b p q k ξ t`. -/
theorem hasDerivAt_phaseB (a b : ℝ) (p q k : ℕ) (ξ t t' : ℝ) :
    HasDerivAt (fun s ↦ phaseB a b p q k ξ s t') (-phasePoly a b p q k ξ t) t := by
  have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  convert ((((((hasDerivAt_pow (p + 1) t).sub_const (t' ^ (p + 1))).div_const
    ((p : ℝ) + 1)).const_mul a).mul_const (ξ ^ (2 * k))).sub
    (((((hasDerivAt_pow (q + 1) t).sub_const (t' ^ (q + 1))).div_const
      ((q : ℝ) + 1)).const_mul b).mul_const (ξ ^ k))).neg using 1
  · ext s; simp [phaseB_apply]
  · rw [phasePoly_apply]; push_cast; field_simp [hp1, hq1]

private lemma hasDerivAt_evenPhaseG (a b : ℝ) (p q k : ℕ) (r : ℝ) (y : ℝ) :
    HasDerivAt (fun z ↦ -a * (z ^ (p + 1) / ((p : ℝ) + 1)) * r ^ (2 * k) +
        b * (z ^ (q + 1) / ((q : ℝ) + 1)) * r ^ k)
      (-a * y ^ p * r ^ (2 * k) + b * y ^ q * r ^ k) y := by
  have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  convert ((((hasDerivAt_pow (p + 1) y).div_const ((p : ℝ) + 1)).const_mul (-a)).mul_const
    (r ^ (2 * k))).add
    ((((hasDerivAt_pow (q + 1) y).div_const ((q : ℝ) + 1)).const_mul b).mul_const (r ^ k)) using 1
  push_cast; field_simp [hp1, hq1]

private lemma phaseB_even_antideriv_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p q k : ℕ} (hpq : q < p) {ξ : ℝ} (hξ : ξ ≠ 0) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    let G : ℝ → ℝ := fun y ↦ -a * (y ^ (p + 1) / ((p : ℝ) + 1)) * |ξ| ^ (2 * k) +
      b * (y ^ (q + 1) / ((q : ℝ) + 1)) * |ξ| ^ k
    let y₀ : ℝ := (b / (a * |ξ| ^ k)) ^ ((1 : ℝ) / ((p : ℝ) - q))
    G y₂ - G y₁ ≤ G y₀ := by
  intro G y₀
  have hξp : 0 < |ξ| := abs_pos.mpr hξ
  have hdp : 0 < (p : ℝ) - q := sub_pos.mpr (Nat.cast_lt.mpr hpq)
  have hy₀ : 0 < y₀ := Real.rpow_pos_of_pos (div_pos hb (mul_pos ha (pow_pos hξp k))) _
  let h : ℝ → ℝ := fun y ↦ -a * y ^ p * |ξ| ^ (2 * k) + b * y ^ q * |ξ| ^ k
  have hint (u v : ℝ) : G v - G u = ∫ y in u..v, h y :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hasDerivAt_evenPhaseG a b p q k |ξ| y)
      ((by fun_prop : Continuous h).intervalIntegrable u v)).symm
  have hy₀_eq : y₀ ^ (p - q) = b / (a * |ξ| ^ k) := by
    dsimp only [y₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hb (mul_pos ha (pow_pos hξp k))).le,
      Nat.cast_sub hpq.le, one_div_mul_cancel hdp.ne', Real.rpow_one]
  have hfac (y : ℝ) :
      a * y ^ p * |ξ| ^ (2 * k) = y ^ (p - q) * (a * |ξ| ^ k) * (y ^ q * |ξ| ^ k) := by
    rw [show (2 * k : ℕ) = k + k by omega, pow_add,
      show y ^ p = y ^ (p - q) * y ^ q by rw [← pow_add, Nat.sub_add_cancel hpq.le]]; ring
  have hnonneg : ∀ y, 0 ≤ y → y ≤ y₀ → 0 ≤ h y := fun y hy0 hyy₀ ↦ by
    have hpow := (le_div_iff₀ (mul_pos ha (pow_pos hξp k))).mp
      (hy₀_eq ▸ pow_le_pow_left₀ hy0 hyy₀ _)
    have hmul := mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (pow_nonneg hy0 q) (pow_nonneg hξp.le k))
    have := hfac y; dsimp only [h]; linarith
  have hnonpos : ∀ y, y₀ ≤ y → h y ≤ 0 := fun y hyy₀ ↦ by
    have hpow := (div_le_iff₀ (mul_pos ha (pow_pos hξp k))).mp
      (hy₀_eq ▸ pow_le_pow_left₀ hy₀.le hyy₀ _)
    have hmul := mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (pow_nonneg (hy₀.le.trans hyy₀) q) (pow_nonneg hξp.le k))
    have := hfac y; dsimp only [h]; linarith
  have hint_le {u v : ℝ} (huv : u ≤ v) (hle : ∀ z ∈ Set.Icc u v, h z ≤ 0) : G v - G u ≤ 0 := by
    have h_int := intervalIntegral.integral_mono_on huv
      ((by fun_prop : Continuous h).intervalIntegrable u v (μ := volume))
      ((continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).intervalIntegrable u v (μ := volume))
      hle
    rw [intervalIntegral.integral_zero, ← hint u v] at h_int; exact h_int
  have hG_le_y₀ : ∀ y, 0 ≤ y → G y ≤ G y₀ := fun y hy0 ↦ by
    rcases le_total y y₀ with hyy₀ | hyy₀
    · have h_int : 0 ≤ ∫ z in y..y₀, h z :=
        intervalIntegral.integral_nonneg hyy₀ fun z hz ↦ hnonneg z (hy0.trans hz.1) hz.2
      rw [← hint y y₀] at h_int; linarith
    · linarith [hint_le hyy₀ fun z hz ↦ hnonpos z hz.1]
  have hG_ge_0 : ∀ y, 0 ≤ y → y ≤ y₀ → 0 ≤ G y := fun y hy0 hyy₀ ↦ by
    have h_int : 0 ≤ ∫ z in (0 : ℝ)..y, h z :=
      intervalIntegral.integral_nonneg hy0 fun z hz ↦ hnonneg z hz.1 (hz.2.trans hyy₀)
    rw [← hint 0 y, show G 0 = 0 by simp [G]] at h_int; linarith
  rcases le_total y₂ y₀ with hy₂y₀ | hy₂y₀
  · linarith [hG_ge_0 y₁ hy₁ (hy.trans hy₂y₀), hG_le_y₀ y₂ (hy₁.trans hy)]
  · rcases le_total y₁ y₀ with hy₁y₀ | hy₁y₀
    · linarith [hG_ge_0 y₁ hy₁ hy₁y₀, hG_le_y₀ y₂ (hy₁.trans hy)]
    · linarith [hint_le hy fun z hz ↦ hnonpos z (hy₁y₀.trans hz.1), hG_ge_0 y₀ hy₀.le le_rfl]

/-- Oliaro–Popivanov Lemma 2.1 (`\eqref{Oliaroequ25}`): under `0 < a, b`, `Even p`,
`2 * q + 1 < p`, `1 ≤ k`, and `(p - 2q - 1) / (p - q) < 1 / k`, the Gevrey index
`s = (p - q) / (k * (p - 2q - 1))` satisfies `1 < s` and there exists `C₁ > 0` such that
`B(ξ, t, t') ≤ C₁ |ξ|^{1/s}` for all `ξ` and `t' ≤ t`. -/
theorem oliaroPopivanov_lemma2_1 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p q k : ℕ} (hp : Even p) (hpq : 2 * q + 1 < p) (hk : 1 ≤ k)
    (hfrac : ((p : ℝ) - 2 * q - 1) / ((p : ℝ) - q) < (1 : ℝ) / (k : ℝ)) :
    1 < ((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1)) ∧
      ∃ C₁ > (0 : ℝ), ∀ (ξ t t' : ℝ), t' ≤ t →
        phaseB a b p q k ξ t t' ≤
          C₁ * |ξ| ^ ((1 : ℝ) / (((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1)))) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpqR : (2 * q + 1 : ℝ) < p := by exact_mod_cast hpq
  have hqpR : (q : ℝ) < p := Nat.cast_lt.mpr (by omega)
  have hnum : (0 : ℝ) < (p : ℝ) - 2 * q - 1 := by linarith
  have hden : (0 : ℝ) < (p : ℝ) - q := by linarith
  have hinv_lt : (k : ℝ) * ((p : ℝ) - 2 * q - 1) / ((p : ℝ) - q) < 1 := by
    rw [mul_div_assoc]
    exact (mul_lt_mul_of_pos_left hfrac hk0).trans_eq (mul_one_div_cancel hk0.ne')
  refine ⟨(one_lt_div (mul_pos hk0 hnum)).mpr ((div_lt_one hden).mp hinv_lt), ?_⟩
  let c₀ : ℝ := ((1 : ℝ) / ((q : ℝ) + 1) - (1 : ℝ) / ((p : ℝ) + 1)) * b *
    (b / a) ^ (((q : ℝ) + 1) / ((p : ℝ) - q))
  have hc₀ : 0 < c₀ := by
    have hdiff : 0 < (1 : ℝ) / ((q : ℝ) + 1) - (1 : ℝ) / ((p : ℝ) + 1) := by
      rw [sub_pos, one_div_lt_one_div (by positivity) (by positivity)]
      exact_mod_cast (by omega : q + 1 < p + 1)
    exact mul_pos (mul_pos hdiff hb) (Real.rpow_pos_of_pos (div_pos hb ha) _)
  refine ⟨2 * c₀, by positivity, fun ξ t t' ht't ↦ ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [phaseB_apply, abs_zero, zero_pow (by omega : 2 * k ≠ 0),
      zero_pow (by omega : k ≠ 0)]
    norm_num; rw [Real.zero_rpow (by positivity), mul_zero]
  · let s : ℝ := ((p : ℝ) - q) / ((k : ℝ) * ((p : ℝ) - 2 * q - 1))
    let g : ℝ → ℝ := fun y ↦ -a * |y| ^ p * |ξ| ^ (2 * k) + b * |y| ^ q * |ξ| ^ k
    have hg_even (y : ℝ) : g (-y) = g y := by simp [g, abs_neg]
    have hpt (y : ℝ) : -phasePoly a b p q k ξ y ≤ g y := by
      rw [phasePoly_apply]
      have hyp : y ^ p = |y| ^ p := by
        rcases hp with ⟨m, rfl⟩; rw [← two_mul, pow_mul, pow_mul, sq_abs]
      have hξ2k : ξ ^ (2 * k) = |ξ| ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
      have hyq : b * y ^ q * ξ ^ k ≤ b * |y| ^ q * |ξ| ^ k :=
        (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hb, abs_pow, abs_pow])
      dsimp only [g]; rw [hyp, hξ2k]; linarith
    have hmono : phaseB a b p q k ξ t t' ≤ ∫ y in t'..t, g y := by
      rw [phaseB_eq_neg_integral, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on ht't
        (by simp only [phasePoly_apply]; exact (by fun_prop : Continuous fun y ↦
          -(a * y ^ p * ξ ^ (2 * k) - b * y ^ q * ξ ^ k)).intervalIntegrable t' t)
        ((by fun_prop : Continuous g).intervalIntegrable t' t) fun y _ ↦ hpt y
    let G : ℝ → ℝ := fun y ↦ -a * (y ^ (p + 1) / ((p : ℝ) + 1)) * |ξ| ^ (2 * k) +
      b * (y ^ (q + 1) / ((q : ℝ) + 1)) * |ξ| ^ k
    let y₀ : ℝ := (b / (a * |ξ| ^ k)) ^ ((1 : ℝ) / ((p : ℝ) - q))
    have hnonneg_int {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
        ∫ y in y₁..y₂, g y = G y₂ - G y₁ := by
      calc ∫ y in y₁..y₂, g y
          = ∫ y in y₁..y₂, (-a * y ^ p * |ξ| ^ (2 * k) + b * y ^ q * |ξ| ^ k) :=
            intervalIntegral.integral_congr fun y hyIcc ↦ by
              rw [Set.uIcc_of_le hy] at hyIcc; dsimp only [g]
              rw [abs_of_nonneg (hy₁.trans hyIcc.1)]
        _ = G y₂ - G y₁ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun y _ ↦ hasDerivAt_evenPhaseG a b p q k |ξ| y)
            ((by fun_prop : Continuous fun y ↦
              -a * y ^ p * |ξ| ^ (2 * k) + b * y ^ q * |ξ| ^ k).intervalIntegrable y₁ y₂)
    have hξp : 0 < |ξ| := abs_pos.mpr hξ
    have hGy₀_eq : G y₀ = c₀ * |ξ| ^ ((1 : ℝ) / s) := by
      have hy₀_diff : y₀ ^ (p - q) = b / (a * |ξ| ^ k) := by
        dsimp only [y₀]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hb (mul_pos ha (pow_pos hξp k))).le,
          Nat.cast_sub (by omega : q ≤ p), one_div_mul_cancel hden.ne', Real.rpow_one]
      have hterm1 : -a * (y₀ ^ (p + 1) / ((p : ℝ) + 1)) * |ξ| ^ (2 * k) =
          -((1 : ℝ) / ((p : ℝ) + 1)) * b * |ξ| ^ k * y₀ ^ (q + 1) := by
        rw [show y₀ ^ (p + 1) = y₀ ^ (q + 1) * (b / (a * |ξ| ^ k)) by
          rw [← hy₀_diff, ← pow_add, show q + 1 + (p - q) = p + 1 by omega],
          show (2 * k : ℕ) = k + k by omega, pow_add]
        field_simp [ha.ne', hξp.ne']; ring
      have hy₀_rpow : y₀ ^ (q + 1) = (b / a) ^ (((q : ℝ) + 1) / ((p : ℝ) - q)) *
          |ξ| ^ (-((k : ℝ) * ((q : ℝ) + 1) / ((p : ℝ) - q))) := by
        have hp1 : ((b / a) ^ ((1 : ℝ) / ((p : ℝ) - q))) ^ (q + 1) =
            (b / a) ^ (((q : ℝ) + 1) / ((p : ℝ) - q)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hb ha).le]; congr 1; push_cast; ring
        have hp2 : ((|ξ| ^ k)⁻¹ ^ ((1 : ℝ) / ((p : ℝ) - q))) ^ (q + 1) =
            |ξ| ^ (-((k : ℝ) * ((q : ℝ) + 1) / ((p : ℝ) - q))) := by
          rw [← Real.rpow_natCast |ξ|, ← Real.rpow_neg hξp.le, ← Real.rpow_mul hξp.le,
            ← Real.rpow_natCast, ← Real.rpow_mul hξp.le]; congr 1; push_cast; ring
        dsimp only [y₀]
        rw [show b / (a * |ξ| ^ k) = (b / a) * (|ξ| ^ k)⁻¹ by ring,
          Real.mul_rpow (div_pos hb ha).le (by positivity), mul_pow, hp1, hp2]
      have hpow_ξ : |ξ| ^ k * |ξ| ^ (-((k : ℝ) * ((q : ℝ) + 1) / ((p : ℝ) - q))) =
          |ξ| ^ ((1 : ℝ) / s) := by
        rw [← Real.rpow_natCast |ξ|, ← Real.rpow_add hξp]
        congr 1; dsimp only [s]; field_simp [hden.ne', hk0.ne', hnum.ne']; ring
      dsimp only [G, c₀]
      rw [hterm1, show b * (y₀ ^ (q + 1) / ((q : ℝ) + 1)) * |ξ| ^ k =
          ((1 : ℝ) / ((q : ℝ) + 1)) * b * |ξ| ^ k * y₀ ^ (q + 1) by ring, hy₀_rpow, ← hpow_ξ]
      ring
    have hG_pos : 0 < G y₀ := hGy₀_eq ▸ mul_pos hc₀ (Real.rpow_pos_of_pos hξp _)
    have hint_bd : ∫ y in t'..t, g y ≤ 2 * G y₀ := by
      have hpq' : q < p := by omega
      rcases le_or_gt 0 t' with ht'0 | ht'0
      · rw [hnonneg_int ht'0 ht't]
        exact (phaseB_even_antideriv_bound ha hb hpq' hξ ht'0 ht't).trans (by linarith)
      · rcases le_or_gt t 0 with ht0 | ht0
        · have hneg : ∫ y in t'..t, g y = ∫ u in (-t)..(-t'), g u := by
            simpa only [hg_even] using
              intervalIntegral.integral_comp_neg (a := t') (b := t) (f := g)
          rw [hneg, hnonneg_int (neg_nonneg.mpr ht0) (neg_le_neg ht't)]
          exact (phaseB_even_antideriv_bound ha hb hpq' hξ (neg_nonneg.mpr ht0)
            (neg_le_neg ht't)).trans (by linarith)
        · have hadj := intervalIntegral.integral_add_adjacent_intervals
            ((by fun_prop : Continuous g).intervalIntegrable t' 0 (μ := volume))
            ((by fun_prop : Continuous g).intervalIntegrable 0 t (μ := volume))
          have h1 : ∫ y in t'..0, g y = G (-t') - G 0 := by
            have hneg : ∫ y in t'..0, g y = ∫ u in (0 : ℝ)..(-t'), g u := by
              simpa only [hg_even, neg_zero] using
                intervalIntegral.integral_comp_neg (a := t') (b := 0) (f := g)
            rw [hneg, hnonneg_int le_rfl (neg_nonneg.mpr ht'0.le)]
          have h2 : ∫ y in 0..t, g y = G t - G 0 := hnonneg_int le_rfl ht0.le
          have hb1 := phaseB_even_antideriv_bound (k := k) ha hb hpq' hξ le_rfl
            (neg_nonneg.mpr ht'0.le)
          have hb2 := phaseB_even_antideriv_bound (k := k) ha hb hpq' hξ le_rfl ht0.le
          linarith
    exact hmono.trans (hint_bd.trans_eq (by rw [hGy₀_eq]; ring))

end OliaroPopivanov

end Papers.arxiv_2607_28112
