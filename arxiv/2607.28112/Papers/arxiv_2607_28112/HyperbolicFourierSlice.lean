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

public import Papers.arxiv_2607_28112.KomatsuPaleyWiener
public import Papers.arxiv_2607_28112.UltraTestSpaces

/-!
# Partial Fourier Transform and Compact-Support Bounds on `ℝ^2`

Provides compact-support ultradifferentiable bound extraction from `UltraTestSeqRoumieu` and
`UltraTestSeqBeurling` on open sets `U ⊆ ℝ^2`, 2D slice derivative formulas, and smoothness,
joint continuity, and rapid polynomial decay of the spatial partial Fourier transform `fHat`.

## Main declarations

- `Papers.arxiv_2607_28112.exists_bound_of_mem_ultraTestSeqRoumieu`,
  `exists_bound_of_mem_ultraTestSeqBeurling`: compact-support ultradifferentiable bounds.
- `Papers.arxiv_2607_28112.fHat`, `fHat_def`: spatial partial Fourier transform `f̂(ξ, t)`.
- `Papers.arxiv_2607_28112.continuous_fHat`, `continuous_fHat_prod`, `hasDerivAt_fHat`,
  `contDiff_and_iteratedDeriv_fHat`, `fHat_poly_decay`.

## Source correspondence & errata

- `Convolvedweights.tex`: Section 4.3
  (`Theorem \ref{Thm12igeneral}`, partial Fourier transform `\eqref{mainPDEequ1}`).
- Errata: None.
-/

public section

namespace Papers.arxiv_2607_28112

open Complex Filter Finset MeasureTheory MultiIndex Real Set TopologicalSpace
open scoped ContDiff Distributions Topology

noncomputable section HyperbolicFourierSliceImpl

/-! ### Part 1: Compact-Support Extraction from Roumieu and Beurling Test Spaces -/

private lemma hasUltraWeightBound_univ_of_compact {d : ℕ} {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p)
    {K : Compacts (Fin d → ℝ)} {f : (Fin d → ℝ) → ℂ}
    (hsupp : EqOn f 0 (K : Set (Fin d → ℝ))ᶜ)
    (hb : HasUltraWeightBound w (K : Set (Fin d → ℝ)) f) :
    HasUltraWeightBound w Set.univ f := by
  rcases hasUltraWeightBound_iff.mp hb with ⟨C, hC, hbd⟩
  refine hasUltraWeightBound_iff.mpr ⟨C, hC, fun α x _ ↦ ?_⟩
  by_cases hx : x ∈ (K : Set (Fin d → ℝ))
  · exact hbd α x hx
  · have hev : f =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (K.isCompact.isClosed.isOpen_compl.mem_nhds hx) hsupp
    rw [partialDerivVec_congr_of_eventuallyEq hev α, partialDerivVec_zero_fun, norm_zero]
    exact mul_nonneg hC (hw α.degree)

private lemma seqWeight_nonneg {M : ℕ → ℝ} (hM : IsPosSeq1D M) {h : ℝ} (hh : 0 ≤ h) (p : ℕ) :
    0 ≤ seqWeight M h p := by
  rw [seqWeight_apply]; exact mul_nonneg (pow_nonneg hh p) (isPosSeq1D_iff.mp hM p).le

/-- Every Roumieu test function `f ∈ 𝒟_{\{M\}}(U)` admits a compact support `K ⊆ U`, scale
`h > 0`, and global derivative constant `C ≥ 0` on `ℝ^2`. -/
theorem exists_bound_of_mem_ultraTestSeqRoumieu {U : Opens (Fin 2 → ℝ)} {M : ℕ → ℝ}
    (hM : IsPosSeq1D M) (f : UltraTestSeqRoumieu U M) :
    ∃ (K : Compacts (Fin 2 → ℝ)) (h : ℝ), 0 < h ∧
      ∃ C ≥ (0 : ℝ), EqOn f.val 0 (K : Set (Fin 2 → ℝ))ᶜ ∧
        ∀ (α : MultiIndex 2) (v : Fin 2 → ℝ),
          ‖partialDerivVec ℝ α f.val v‖ ≤ C * seqWeight M h α.degree := by
  let S : Submodule ℂ (TestFunction U ℂ ⊤) :=
    { carrier := {g | ∃ (K : Compacts (Fin 2 → ℝ)) (h : ℝ), 0 < h ∧
        EqOn (g : (Fin 2 → ℝ) → ℂ) 0 (K : Set (Fin 2 → ℝ))ᶜ ∧
        HasUltraWeightBound (seqWeight M h) Set.univ g}
      zero_mem' := ⟨⊥, 1, zero_lt_one, fun _ _ ↦ rfl, .zero _ _⟩
      add_mem' := fun {g₁ g₂} ⟨K₁, h₁, hh₁, hs₁, hb₁⟩ ⟨K₂, h₂, hh₂, hs₂, hb₂⟩ ↦ by
        refine ⟨⟨K₁ ∪ K₂, K₁.isCompact.union K₂.isCompact⟩, max h₁ h₂, lt_max_of_lt_left hh₁,
          fun x hx ↦ ?_, ?_⟩
        · have hx' : x ∉ (K₁ : Set (Fin 2 → ℝ)) ∧ x ∉ (K₂ : Set (Fin 2 → ℝ)) := by simpa using hx
          simp only [FunLike.coe_add, Pi.add_apply, hs₁ hx'.1, hs₂ hx'.2, Pi.zero_apply, add_zero]
        · have hm₁ : ∀ p, seqWeight M h₁ p ≤ 1 * seqWeight M (max h₁ h₂) p := fun p ↦ by
            rw [one_mul, seqWeight_apply, seqWeight_apply]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hh₁.le (le_max_left _ _) p) (isPosSeq1D_iff.mp hM p).le
          have hm₂ : ∀ p, seqWeight M h₂ p ≤ 1 * seqWeight M (max h₁ h₂) p := fun p ↦ by
            rw [one_mul, seqWeight_apply, seqWeight_apply]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hh₂.le (le_max_right _ _) p) (isPosSeq1D_iff.mp hM p).le
          exact (hb₁.mono_weight zero_le_one hm₁).add (fun _ _ ↦ g₁.contDiff.contDiffAt)
            (fun _ _ ↦ g₂.contDiff.contDiffAt) (hb₂.mono_weight zero_le_one hm₂)
      smul_mem' := fun c {g} ⟨K, h, hh, hs, hb⟩ ↦
        ⟨K, h, hh, fun x hx ↦ by simp [hs hx], hb.smul (fun _ _ ↦ g.contDiff.contDiffAt) c⟩ }
  have hmem : f.val ∈ S := (Submodule.mem_iSup _).mp f.mem S fun s g hg ↦ by
    refine ⟨s.1.1, s.2.2.1, s.2.2.2, hg.1, ?_⟩
    have hweq : seqWeight (constMatrix1D M s.2.1.1) s.2.2.1 = seqWeight M s.2.2.1 := by
      ext p; simp [seqWeight_apply, constMatrix1D_apply]
    exact hasUltraWeightBound_univ_of_compact (seqWeight_nonneg hM s.2.2.2.le) hg.1
      (hweq ▸ hg.2)
  rcases hmem with ⟨K, h, hh, hs, hb⟩
  rcases hasUltraWeightBound_iff.mp hb with ⟨C, hC, hbd⟩
  exact ⟨K, h, hh, C, hC, hs, fun α v ↦ hbd α v (Set.mem_univ v)⟩

/-- Every Beurling test function `f ∈ 𝒟_{(M)}(U)` admits a compact support `K ⊆ U` and
global derivative constants `C ≥ 0` for every scale `h > 0` on `ℝ^2`. -/
theorem exists_bound_of_mem_ultraTestSeqBeurling {U : Opens (Fin 2 → ℝ)} {M : ℕ → ℝ}
    (hM : IsPosSeq1D M) (f : UltraTestSeqBeurling U M) :
    ∃ K : Compacts (Fin 2 → ℝ), EqOn f.val 0 (K : Set (Fin 2 → ℝ))ᶜ ∧
      ∀ h > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (α : MultiIndex 2) (v : Fin 2 → ℝ),
        ‖partialDerivVec ℝ α f.val v‖ ≤ C * seqWeight M h α.degree := by
  let S : Submodule ℂ (TestFunction U ℂ ⊤) :=
    { carrier := {g | ∃ K : Compacts (Fin 2 → ℝ),
        EqOn (g : (Fin 2 → ℝ) → ℂ) 0 (K : Set (Fin 2 → ℝ))ᶜ ∧
        ∀ h > (0 : ℝ), HasUltraWeightBound (seqWeight M h) Set.univ g}
      zero_mem' := ⟨⊥, fun _ _ ↦ rfl, fun _ _ ↦ .zero _ _⟩
      add_mem' := fun {g₁ g₂} ⟨K₁, hs₁, hb₁⟩ ⟨K₂, hs₂, hb₂⟩ ↦
        ⟨⟨K₁ ∪ K₂, K₁.isCompact.union K₂.isCompact⟩, fun x hx ↦ by
            have hx' : x ∉ (K₁ : Set (Fin 2 → ℝ)) ∧ x ∉ (K₂ : Set (Fin 2 → ℝ)) := by simpa using hx
            simp only [FunLike.coe_add, Pi.add_apply, hs₁ hx'.1, hs₂ hx'.2, Pi.zero_apply,
              add_zero],
          fun h hh ↦ (hb₁ h hh).add (fun _ _ ↦ g₁.contDiff.contDiffAt)
            (fun _ _ ↦ g₂.contDiff.contDiffAt) (hb₂ h hh)⟩
      smul_mem' := fun c {g} ⟨K, hs, hb⟩ ↦
        ⟨K, fun x hx ↦ by simp [hs hx],
          fun h hh ↦ (hb h hh).smul (fun _ _ ↦ g.contDiff.contDiffAt) c⟩ }
  have hmem : f.val ∈ S := (Submodule.mem_iSup _).mp f.mem S fun s g hg ↦ by
    refine ⟨s.1, hg.1, fun h hh ↦ ?_⟩
    have hweq : seqWeight (constMatrix1D M 1) h = seqWeight M h := by
      ext p; simp [seqWeight_apply, constMatrix1D_apply]
    exact hasUltraWeightBound_univ_of_compact (seqWeight_nonneg hM hh.le) hg.1
      (hweq ▸ hg.2 zero_lt_one hh)
  rcases hmem with ⟨K, hs, hb⟩
  refine ⟨K, hs, fun h hh ↦ ?_⟩
  rcases hasUltraWeightBound_iff.mp (hb h hh) with ⟨C, hC, hbd⟩
  exact ⟨C, hC, fun α v ↦ hbd α v (Set.mem_univ v)⟩

/-! ### Part 2: 2D Slice Derivatives and Partial Fourier Transform `fHat` -/

/-- Smoothness of `partialDerivVec ℝ α f` when `f` is `C^∞`. -/
theorem partialDerivVec_contDiff {d : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (α : MultiIndex d) : ContDiff ℝ ∞ (partialDerivVec ℝ α f) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin d → ℝ) ℂ
    (fun k ↦ Pi.single (α.coordFun k) 1)).contDiff.comp (hf.iteratedFDeriv_right (m := ∞)
      (by simp))

/-- Vanishing of `partialDerivVec ℝ α f` outside any compact set `K` where `f = 0`. -/
theorem eqOn_partialDerivVec_compl {d : ℕ} {K : Compacts (Fin d → ℝ)} {f : (Fin d → ℝ) → ℂ}
    (hsupp : EqOn f 0 (K : Set (Fin d → ℝ))ᶜ) (α : MultiIndex d) :
    EqOn (partialDerivVec ℝ α f) 0 (K : Set (Fin d → ℝ))ᶜ := fun x hx ↦ by
  have hev : f =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem (K.isCompact.isClosed.isOpen_compl.mem_nhds hx) hsupp
  rw [partialDerivVec_congr_of_eventuallyEq hev α, partialDerivVec_zero_fun, Pi.zero_apply]

/-- Iterated time-slice derivatives match `partialDerivVec ℝ (Pi.single 0 j)`. -/
theorem iteratedDeriv_slice_zero {F : (Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (j : ℕ) (t x : ℝ) :
    iteratedDeriv j (fun s ↦ F ![s, x]) t = partialDerivVec ℝ (Pi.single 0 j) F ![t, x] := by
  induction j generalizing t with
  | zero => simp [partialDerivVec_zero]
  | succ j ih =>
    have hG : ContDiff ℝ ∞ (partialDerivVec ℝ (Pi.single 0 j) F) :=
      partialDerivVec_contDiff hF (Pi.single 0 j)
    have hfun : iteratedDeriv j (fun s ↦ F ![s, x]) =
        fun s ↦ partialDerivVec ℝ (Pi.single 0 j) F ![s, x] := funext fun s ↦ ih s
    have hline : HasDerivAt (fun s : ℝ ↦ (![s, x] : Fin 2 → ℝ)) (Pi.single 0 1) t := by
      convert ((hasDerivAt_id t).smul_const (Pi.single (0 : Fin 2) (1 : ℝ))).add_const
        (![0, x] : Fin 2 → ℝ) using 1
      · ext s i; fin_cases i <;> simp
      · simp
    have hd : HasDerivAt (fun s ↦ partialDerivVec ℝ (Pi.single 0 j) F ![s, x])
        (fderiv ℝ (partialDerivVec ℝ (Pi.single 0 j) F) ![t, x] (Pi.single 0 1)) t := by
      simpa only [Function.comp_def] using
        (hG.differentiable (by simp) ![t, x]).hasFDerivAt.comp_hasDerivAt t hline
    rw [iteratedDeriv_succ, hfun, hd.deriv,
      ← partialDerivVec_single_add 0 (Pi.single 0 j) (hF.contDiffAt.of_le (by simp)),
      ← Pi.single_add, add_comm 1 j]

/-- Iterated spatial-slice derivatives match `partialDerivVec ℝ (Pi.single 1 m)`. -/
theorem iteratedDeriv_slice_one {F : (Fin 2 → ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (m : ℕ) (t x : ℝ) :
    iteratedDeriv m (fun y ↦ F ![t, y]) x = partialDerivVec ℝ (Pi.single 1 m) F ![t, x] := by
  induction m generalizing x with
  | zero => simp [partialDerivVec_zero]
  | succ m ih =>
    have hG : ContDiff ℝ ∞ (partialDerivVec ℝ (Pi.single 1 m) F) :=
      partialDerivVec_contDiff hF (Pi.single 1 m)
    have hfun : iteratedDeriv m (fun y ↦ F ![t, y]) =
        fun y ↦ partialDerivVec ℝ (Pi.single 1 m) F ![t, y] := funext fun y ↦ ih y
    have hline : HasDerivAt (fun y : ℝ ↦ (![t, y] : Fin 2 → ℝ)) (Pi.single 1 1) x := by
      convert ((hasDerivAt_id x).smul_const (Pi.single (1 : Fin 2) (1 : ℝ))).const_add
        (![t, 0] : Fin 2 → ℝ) using 1
      · ext y i; fin_cases i <;> simp
      · simp
    have hd : HasDerivAt (fun y ↦ partialDerivVec ℝ (Pi.single 1 m) F ![t, y])
        (fderiv ℝ (partialDerivVec ℝ (Pi.single 1 m) F) ![t, x] (Pi.single 1 1)) x := by
      simpa only [Function.comp_def] using
        (hG.differentiable (by simp) ![t, x]).hasFDerivAt.comp_hasDerivAt x hline
    rw [iteratedDeriv_succ, hfun, hd.deriv,
      ← partialDerivVec_single_add 1 (Pi.single 1 m) (hF.contDiffAt.of_le (by simp)),
      ← Pi.single_add, add_comm 1 m]

/-- Smoothness of each spatial slice `y ↦ g ![t, y]` for `C^∞` functions `g` on `ℝ^2`. -/
theorem contDiff_slice_one {g : (Fin 2 → ℝ) → ℂ} (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ g ![t, y]) := by
  have hfn : (fun y : ℝ ↦ (![t, y] : Fin 2 → ℝ)) =
      fun y ↦ y • (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) + (![t, 0] : Fin 2 → ℝ) := by
    ext y i; fin_cases i <;> simp
  have hlin : ContDiff ℝ ∞ (fun y : ℝ ↦ (![t, y] : Fin 2 → ℝ)) := by
    rw [hfn]
    exact (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)).contDiff).add contDiff_const
  exact hg.comp hlin

/-- Every compact subset `K ⊆ ℝ^2` is strictly contained in an open box `(-T, T)^2`. -/
theorem exists_box_bound_of_compact (K : Compacts (Fin 2 → ℝ)) :
    ∃ T : ℝ, 0 < T ∧ ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T := by
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : Fin 2 → ℝ)
  refine ⟨max R 0 + 1, by positivity, fun v hv ↦ ?_⟩
  have hvR0 : ‖v‖ ≤ R := by simpa using hR hv
  have hvR : ‖v‖ ≤ max R 0 := hvR0.trans (le_max_left R 0)
  have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
  have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
  exact ⟨lt_of_le_of_lt (h0.trans hvR) (lt_add_one _),
    lt_of_le_of_lt (h1.trans hvR) (lt_add_one _)⟩

/-- Partial Fourier transform in `x`: `fHat f ξ t = ∫ x, exp(-i x ξ) f(t, x) dx`. -/
noncomputable def fHat (f : (Fin 2 → ℝ) → ℂ) (ξ t : ℝ) : ℂ :=
  fourierLaplace1D (fun x ↦ f ![t, x]) (ξ : ℂ)

theorem fHat_def (f : (Fin 2 → ℝ) → ℂ) (ξ t : ℝ) :
    fHat f ξ t = fourierLaplace1D (fun x ↦ f ![t, x]) (ξ : ℂ) := by rfl

/-- Points `![t, x]` with `T ≤ |t|` or `T ≤ |x|` lie outside `K ⊆ (-T, T)^2`. -/
theorem vec2_notMem_of_abs_ge {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T) {t x : ℝ}
    (htx : T ≤ |t| ∨ T ≤ |x|) : (![t, x] : Fin 2 → ℝ) ∉ (K : Set (Fin 2 → ℝ)) := fun hk ↦ by
  have hb := hbox ![t, x] hk
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb
  rcases htx with ht | hx <;> linarith

/-- Vanishing of `fHat f ξ t` when `T ≤ |t|` for `f` supported inside `(-T, T)^2`. -/
theorem fHat_eq_zero_of_abs_ge {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T) {f : (Fin 2 → ℝ) → ℂ}
    (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ) (ξ : ℝ) {t : ℝ} (ht : T ≤ |t|) :
    fHat f ξ t = 0 := by
  have h0 : (fun x ↦ f ![t, x]) = 0 := funext fun x ↦ hsupp (vec2_notMem_of_abs_ge hbox (Or.inl ht))
  simp [fHat, fourierLaplace1D_def, h0]

/-- Continuity of `ξ ↦ fHat f ξ t` at fixed `t`. -/
theorem continuous_fHat {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T) {f : (Fin 2 → ℝ) → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ) (t : ℝ) :
    Continuous (fun ξ : ℝ ↦ fHat f ξ t) := by
  rw [show (fun ξ : ℝ ↦ fHat f ξ t) = fun ξ : ℝ ↦
      ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * f ![t, x] from
    funext fun ξ ↦ by rw [fHat_def, fourierLaplace1D_def]]
  have hcont_slice : Continuous fun x : ℝ ↦ f ![t, x] :=
    hf_cd.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_const : Continuous fun _ : ℝ ↦ t)
      · exact continuous_id)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hcont_slice.norm.continuousOn
  let bound : ℝ → ℝ := (Icc (-T) T).indicator (fun _ ↦ max B 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  refine continuous_of_dominated (F := fun (ξ x : ℝ) ↦
      Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * f ![t, x])
    (fun ξ ↦ ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))).mul hcont_slice).aestronglyMeasurable)
    (fun ξ ↦ Filter.Eventually.of_forall fun x ↦ ?_) hbound_int
    (Filter.Eventually.of_forall fun x ↦ by fun_prop)
  have hre : (-Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
  rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
  dsimp only [bound]
  by_cases hx : x ∈ Icc (-T) T
  · rw [Set.indicator_of_mem hx]
    have hBx : ‖f ![t, x]‖ ≤ B := by simpa using hB x hx
    exact hBx.trans (le_max_left _ _)
  · have hnx : T ≤ |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h <;> linarith [neg_abs_le x, le_abs_self x]
    rw [Set.indicator_of_notMem hx, hsupp (vec2_notMem_of_abs_ge hbox (Or.inr hnx)),
      Pi.zero_apply, norm_zero]

/-- Differentiation under the integral sign with respect to `t` for `fHat g ξ`. -/
theorem hasDerivAt_fHat {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T) {g : (Fin 2 → ℝ) → ℂ}
    (hg_cd : ContDiff ℝ ∞ g) (hsupp : EqOn g 0 (K : Set (Fin 2 → ℝ))ᶜ) (ξ t₀ : ℝ) :
    HasDerivAt (fHat g ξ) (fHat (partialDerivVec ℝ (Pi.single 0 1) g) ξ t₀) t₀ := by
  let g₁ := partialDerivVec ℝ (Pi.single 0 1) g
  rw [show fHat g ξ = fun t : ℝ ↦
      ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * g ![t, x] from
    funext fun t ↦ by rw [fHat_def, fourierLaplace1D_def],
    fHat_def, fourierLaplace1D_def]
  let F : ℝ → ℝ → ℂ := fun t x ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * g ![t, x]
  let F' : ℝ → ℝ → ℂ := fun t x ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * g₁ ![t, x]
  have hg₁_cd : ContDiff ℝ ∞ g₁ := partialDerivVec_contDiff hg_cd (Pi.single 0 1)
  have hg₁_supp : EqOn g₁ 0 (K : Set (Fin 2 → ℝ))ᶜ :=
    eqOn_partialDerivVec_compl hsupp (Pi.single 0 1)
  have hK_bd : ∃ B ≥ (0 : ℝ), ∀ v : Fin 2 → ℝ, ‖g₁ v‖ ≤ B := by
    obtain ⟨B, hB⟩ := K.isCompact.exists_bound_of_continuousOn hg₁_cd.continuous.norm.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun v ↦ ?_⟩
    by_cases hv : v ∈ (K : Set (Fin 2 → ℝ))
    · have hBv : ‖g₁ v‖ ≤ B := by simpa using hB v hv
      exact hBv.trans (le_max_left _ _)
    · rw [hg₁_supp hv, Pi.zero_apply, norm_zero]; exact le_max_right _ _
  obtain ⟨B, hB0, hB⟩ := hK_bd
  let bound : ℝ → ℝ := (Icc (-T) T).indicator (fun _ ↦ B)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hF_int (t : ℝ) : Integrable (F t) volume := by
    have hcont : Continuous (F t) := (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))).mul
      (hg_cd.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact (continuous_const : Continuous fun _ : ℝ ↦ t)
        · exact continuous_id))
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
        fun x hx ↦ ?_)
    by_contra hnx
    have hge : T ≤ |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnx
      rcases hnx with h | h <;> linarith [neg_abs_le x, le_abs_self x]
    exact hx (by simp [F, hsupp (vec2_notMem_of_abs_ge hbox (Or.inr hge))])
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume :=
    Filter.Eventually.of_forall fun t ↦ (hF_int t).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume :=
    ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))).mul
      (hg₁_cd.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact (continuous_const : Continuous fun _ : ℝ ↦ t₀)
        · exact continuous_id))).aestronglyMeasurable
  have hbd : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball t₀ 1, ‖F' t x‖ ≤ bound x :=
    Filter.Eventually.of_forall fun x t _ ↦ by
      have hre : (-Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
      rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
      dsimp only [bound]
      by_cases hx : x ∈ Icc (-T) T
      · rw [Set.indicator_of_mem hx]; exact hB _
      · have hge : T ≤ |x| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with h | h <;> linarith [neg_abs_le x, le_abs_self x]
        rw [Set.indicator_of_notMem hx, hg₁_supp (vec2_notMem_of_abs_ge hbox (Or.inr hge)),
          Pi.zero_apply, norm_zero]
  have hdiff : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (fun s ↦ F s x) (F' t x) t :=
    Filter.Eventually.of_forall fun x t _ ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ (![s, x] : Fin 2 → ℝ)) (Pi.single 0 1) t := by
        convert ((hasDerivAt_id t).smul_const (Pi.single (0 : Fin 2) (1 : ℝ))).add_const
          (![0, x] : Fin 2 → ℝ) using 1
        · ext s i; fin_cases i <;> simp
        · simp
      have hd : HasDerivAt (fun s ↦ g ![s, x]) (g₁ ![t, x]) t := by
        have hdc : HasDerivAt (fun s ↦ g ![s, x]) (fderiv ℝ g ![t, x] (Pi.single 0 1)) t := by
          simpa only [Function.comp_def] using
            (hg_cd.differentiable (by simp) ![t, x]).hasFDerivAt.comp_hasDerivAt t hline
        have hpd := partialDerivVec_single_add 0 (0 : MultiIndex 2)
          (hg_cd.contDiffAt.of_le (by simp)) (x := ![t, x])
        have hpd0 : partialDerivVec ℝ (0 : MultiIndex 2) g = g :=
          funext fun v ↦ partialDerivVec_zero g v
        rw [hpd0, add_zero] at hpd
        rw [← hpd] at hdc
        exact hdc
      exact hd.const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas (hF_int t₀) hF'_meas hbd hbound_int hdiff).2

/-- Smoothness of `t ↦ fHat f ξ t` and commuting `iteratedDeriv` with `fHat`. -/
theorem contDiff_and_iteratedDeriv_fHat {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T) {f : (Fin 2 → ℝ) → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ) (ξ : ℝ) :
    ContDiff ℝ ∞ (fHat f ξ) ∧ ∀ (j : ℕ) (t : ℝ),
      iteratedDeriv j (fHat f ξ) t = fHat (partialDerivVec ℝ (Pi.single 0 j) f) ξ t := by
  have hid : ∀ (j : ℕ) (g : (Fin 2 → ℝ) → ℂ), ContDiff ℝ ∞ g → EqOn g 0 (K : Set _)ᶜ →
      ∀ t : ℝ, iteratedDeriv j (fHat g ξ) t =
        fHat (partialDerivVec ℝ (Pi.single 0 j) g) ξ t := fun j ↦ by
    induction j with
    | zero =>
      intro g _ _ t
      rw [iteratedDeriv_zero, Pi.single_zero,
        show partialDerivVec ℝ (0 : MultiIndex 2) g = g from
          funext fun v ↦ partialDerivVec_zero g v]
    | succ j ih =>
      intro g hg hgs t
      have hfderiv : deriv (fHat g ξ) = fHat (partialDerivVec ℝ (Pi.single 0 1) g) ξ :=
        funext fun s ↦ (hasDerivAt_fHat hbox hg hgs ξ s).deriv
      rw [iteratedDeriv_succ', hfderiv,
        ih (partialDerivVec ℝ (Pi.single 0 1) g) (partialDerivVec_contDiff hg _)
          (eqOn_partialDerivVec_compl hgs _)]
      congr 1; ext v
      have : ∀ k (G : (Fin 2 → ℝ) → ℂ), ContDiff ℝ ∞ G →
          partialDerivVec ℝ (Pi.single 0 k) (partialDerivVec ℝ (Pi.single 0 1) G) v =
          partialDerivVec ℝ (Pi.single 0 (k + 1)) G v := fun k G hG ↦ by
        induction k generalizing v with
        | zero => simp [partialDerivVec_zero]
        | succ k ihk =>
          have h1 := partialDerivVec_single_add 0 (Pi.single 0 k)
            ((partialDerivVec_contDiff hG (Pi.single 0 1)).contDiffAt.of_le (by simp)) (x := v)
          have h2 := partialDerivVec_single_add 0 (Pi.single 0 (k + 1))
            (hG.contDiffAt.of_le (by simp)) (x := v)
          rw [← Pi.single_add, add_comm 1 k] at h1
          rw [← Pi.single_add, add_comm 1 (k + 1)] at h2
          rw [h1, h2, show partialDerivVec ℝ (Pi.single 0 k) (partialDerivVec ℝ (Pi.single 0 1) G) =
            partialDerivVec ℝ (Pi.single 0 (k + 1)) G from funext fun w ↦ ihk w]
      exact this j g hg
  refine ⟨contDiff_infty.mpr fun n ↦ ?_, fun j t ↦ hid j f hf_cd hsupp t⟩
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_fHat hbox hf_cd hsupp ξ t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_fHat hbox hf_cd hsupp ξ t).differentiableAt,
      fun h ↦ absurd h (by simp), by
        rw [show deriv (fHat f ξ) = fHat (partialDerivVec ℝ (Pi.single 0 1) f) ξ from
          funext fun t ↦ (hasDerivAt_fHat hbox hf_cd hsupp ξ t).deriv]
        exact ih (partialDerivVec_contDiff hf_cd _) (eqOn_partialDerivVec_compl hsupp _)⟩

/-- Joint continuity of `(ξ, t) ↦ fHat f ξ t` on `ℝ × ℝ`. -/
theorem continuous_fHat_prod {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T) {f : (Fin 2 → ℝ) → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ) :
    Continuous (fun q : ℝ × ℝ ↦ fHat f q.1 q.2) := by
  rw [show (fun q : ℝ × ℝ ↦ fHat f q.1 q.2) = fun q : ℝ × ℝ ↦
      ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (q.1 : ℂ)) * f ![q.2, x] from
    funext fun q ↦ by rw [fHat_def, fourierLaplace1D_def]]
  obtain ⟨B, hB⟩ := K.isCompact.exists_bound_of_continuousOn hf_cd.continuous.norm.continuousOn
  let bound : ℝ → ℝ := (Icc (-T) T).indicator (fun _ ↦ max B 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  refine continuous_of_dominated (F := fun (q : ℝ × ℝ) (x : ℝ) ↦
      Complex.exp (-Complex.I * (x : ℂ) * (q.1 : ℂ)) * f ![q.2, x])
    (fun q ↦ (by
      have hc : Continuous fun x : ℝ ↦ (![q.2, x] : Fin 2 → ℝ) :=
        continuous_pi fun i ↦ by
          fin_cases i
          · exact (continuous_const : Continuous fun _ : ℝ ↦ q.2)
          · exact continuous_id
      exact ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * (x : ℂ) * (q.1 : ℂ))).mul
        (hf_cd.continuous.comp hc)).aestronglyMeasurable))
    (fun q ↦ Filter.Eventually.of_forall fun x ↦ ?_) hbound_int
    (Filter.Eventually.of_forall fun x ↦ by
      have hc : Continuous fun q : ℝ × ℝ ↦ (![q.2, x] : Fin 2 → ℝ) :=
        continuous_pi fun i ↦ by
          fin_cases i
          · exact continuous_snd
          · exact (continuous_const : Continuous fun _ : ℝ × ℝ ↦ x)
      exact (by fun_prop : Continuous fun q : ℝ × ℝ ↦
        Complex.exp (-Complex.I * (x : ℂ) * (q.1 : ℂ))).mul (hf_cd.continuous.comp hc))
  have hre : (-Complex.I * (x : ℂ) * (q.1 : ℂ)).re = 0 := by simp
  rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
  dsimp only [bound]
  by_cases hx : x ∈ Icc (-T) T
  · rw [Set.indicator_of_mem hx]
    by_cases hv : (![q.2, x] : Fin 2 → ℝ) ∈ (K : Set (Fin 2 → ℝ))
    · have hBv : ‖f ![q.2, x]‖ ≤ B := by simpa using hB ![q.2, x] hv
      exact hBv.trans (le_max_left _ _)
    · rw [hsupp hv, Pi.zero_apply, norm_zero]; exact le_max_right _ _
  · have hnx : T ≤ |x| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h | h <;> linarith [neg_abs_le x, le_abs_self x]
    rw [Set.indicator_of_notMem hx, hsupp (vec2_notMem_of_abs_ge hbox (Or.inr hnx)),
      Pi.zero_apply, norm_zero]

private lemma contDiff_iteratedDeriv_infty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n f) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ ↦ by
    have hm : iteratedDeriv m (iteratedDeriv n f) = iteratedDeriv (m + n) f := by
      ext x
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        ← Function.iterate_add_apply]
    rw [hm]
    exact hf.differentiable_iteratedDeriv (m + n)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (m + n)))

/-- Rapid polynomial decay in `ξ` of every time derivative `∂_t^j fHat f ξ t`, uniform in `t`. -/
theorem fHat_poly_decay {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T) {f : (Fin 2 → ℝ) → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ) (j m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ t ξ : ℝ, (1 + |ξ|) ^ m * ‖iteratedDeriv j (fHat f ξ) t‖ ≤ B := by
  let g := partialDerivVec ℝ (Pi.single 0 j) f
  have hg_cd : ContDiff ℝ ∞ g := partialDerivVec_contDiff hf_cd _
  have hg_supp : EqOn g 0 (K : Set (Fin 2 → ℝ))ᶜ := eqOn_partialDerivVec_compl hsupp _
  have hbd_n (n : ℕ) : ∃ B ≥ (0 : ℝ), ∀ t x : ℝ,
      ‖iteratedDeriv n (fun y ↦ g ![t, y]) x‖ ≤ B := by
    let gn := partialDerivVec ℝ (Pi.single 1 n) g
    have hgn_cd : ContDiff ℝ ∞ gn := partialDerivVec_contDiff hg_cd _
    have hgn_supp : EqOn gn 0 (K : Set (Fin 2 → ℝ))ᶜ := eqOn_partialDerivVec_compl hg_supp _
    obtain ⟨B, hB⟩ := K.isCompact.exists_bound_of_continuousOn hgn_cd.continuous.norm.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun t x ↦ ?_⟩
    rw [iteratedDeriv_slice_one hg_cd n t x]
    change ‖gn ![t, x]‖ ≤ max B 0
    by_cases hv : (![t, x] : Fin 2 → ℝ) ∈ (K : Set (Fin 2 → ℝ))
    · have hBv : ‖gn ![t, x]‖ ≤ B := by simpa using hB ![t, x] hv
      exact hBv.trans (le_max_left _ _)
    · rw [hgn_supp hv, Pi.zero_apply, norm_zero]; exact le_max_right _ _
  have hslice_cd (t : ℝ) : ContDiff ℝ ∞ (fun y : ℝ ↦ g ![t, y]) := contDiff_slice_one hg_cd t
  have hibp (n : ℕ) (t ξ : ℝ) :
      (Complex.I * (ξ : ℂ)) ^ n * fHat g ξ t =
        fourierLaplace1D (fun x ↦ iteratedDeriv n (fun y ↦ g ![t, y]) x) (ξ : ℂ) := by
    induction n with
    | zero => simp [fHat]
    | succ n ih =>
      let ψ : ℝ → ℂ := fun y ↦ iteratedDeriv n (fun z ↦ g ![t, z]) y
      have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_iteratedDeriv_infty (hslice_cd t) n
      have hsupp_iter (k : ℕ) : ∀ y, T ≤ |y| → iteratedDeriv k (fun z ↦ g ![t, z]) y = 0 :=
        fun y hy ↦ by
          rw [iteratedDeriv_slice_one hg_cd k t y,
            eqOn_partialDerivVec_compl hg_supp (Pi.single 1 k)
              (vec2_notMem_of_abs_ge hbox (Or.inr hy)), Pi.zero_apply]
      have hcs (k : ℕ) : HasCompactSupport (fun y ↦ iteratedDeriv k (fun z ↦ g ![t, z]) y) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
          fun y hy ↦ by
            by_contra hny
            have hge : T ≤ |y| := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hny
              rcases hny with h | h <;> linarith [neg_abs_le y, le_abs_self y]
            exact hy (hsupp_iter k y hge)
      let u : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * (y : ℂ) * (ξ : ℂ))
      let u' : ℝ → ℂ := fun y ↦ (-Complex.I * (ξ : ℂ)) * u y
      have hu (x : ℝ) : HasDerivAt u (u' x) x := by
        have hl : HasDerivAt (fun y : ℝ ↦ -Complex.I * (y : ℂ) * (ξ : ℂ))
            (-Complex.I * (ξ : ℂ)) x := by
          simpa using
            (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I)).mul_const (ξ : ℂ))
        convert (Complex.hasDerivAt_exp _).scomp x hl using 1
        rfl
      have hv (x : ℝ) : HasDerivAt ψ (deriv ψ x) x :=
        (hψ_cd.differentiable (by simp) x).hasDerivAt
      have huv' : Integrable (u * deriv ψ) :=
        ((by dsimp only [u]; fun_prop : Continuous u).mul
          ((hψ_cd.continuous_deriv (by simp)))).integrable_of_hasCompactSupport
          (by simpa only [iteratedDeriv_succ] using (hcs (n + 1)).mul_left)
      have hu'v : Integrable (u' * ψ) :=
        ((by dsimp only [u', u]; fun_prop : Continuous u').mul
          hψ_cd.continuous).integrable_of_hasCompactSupport (hcs n).mul_left
      have huv : Integrable (u * ψ) :=
        ((by dsimp only [u]; fun_prop : Continuous u).mul
          hψ_cd.continuous).integrable_of_hasCompactSupport (hcs n).mul_left
      have hibp_int := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
        (fun x _ ↦ hu x) (fun x _ ↦ hv x) huv' hu'v huv
      rw [pow_succ', mul_assoc, ih, fourierLaplace1D_def, fourierLaplace1D_def]
      change (Complex.I * (ξ : ℂ)) * ∫ x : ℝ, u x * ψ x =
        ∫ x : ℝ, u x * iteratedDeriv (n + 1) (fun y ↦ g ![t, y]) x
      rw [show (fun x : ℝ ↦ u x * iteratedDeriv (n + 1) (fun y ↦ g ![t, y]) x) =
          fun x ↦ u x * deriv ψ x from funext fun x ↦ by rw [iteratedDeriv_succ],
        hibp_int, show (∫ x : ℝ, u' x * ψ x) = (-Complex.I * (ξ : ℂ)) * ∫ x : ℝ, u x * ψ x from by
          rw [← integral_const_mul]; congr 1 with x; dsimp only [u']; ring]
      ring
  have hpow_bd (n : ℕ) : ∃ B ≥ (0 : ℝ), ∀ t ξ : ℝ, |ξ| ^ n * ‖fHat g ξ t‖ ≤ B := by
    obtain ⟨Bn, hBn0, hBn⟩ := hbd_n n
    refine ⟨(MeasureTheory.volume (Icc (-T) T)).toReal * Bn, by positivity, fun t ξ ↦ ?_⟩
    have heq := congrArg norm (hibp n t ξ)
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs] at heq
    rw [heq, fourierLaplace1D_def]
    have hsupp_eq : ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
          iteratedDeriv n (fun y ↦ g ![t, y]) x =
        ∫ x in Icc (-T) T, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
          iteratedDeriv n (fun y ↦ g ![t, y]) x :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hge : T ≤ |x| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with h | h <;> linarith [neg_abs_le x, le_abs_self x]
        rw [iteratedDeriv_slice_one hg_cd n t x,
          eqOn_partialDerivVec_compl hg_supp (Pi.single 1 n)
            (vec2_notMem_of_abs_ge hbox (Or.inr hge)), Pi.zero_apply, mul_zero]).symm
    rw [hsupp_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ x ∈ Icc (-T) T, ‖Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        iteratedDeriv n (fun y ↦ g ![t, y]) x‖ ≤ Bn := fun x _ ↦ by
      have hre : (-Complex.I * (x : ℂ) * (ξ : ℂ)).re = 0 := by simp
      rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul]
      exact hBn t x
    have hint : IntegrableOn (fun x : ℝ ↦ ‖Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        iteratedDeriv n (fun y ↦ g ![t, y]) x‖) (Icc (-T) T) :=
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))).mul
        ((hslice_cd t).continuous_iteratedDeriv n (by simp))).norm.continuousOn.integrableOn_compact
          isCompact_Icc
    calc ∫ x in Icc (-T) T, ‖Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
            iteratedDeriv n (fun y ↦ g ![t, y]) x‖
        ≤ ∫ _x in Icc (-T) T, Bn :=
          setIntegral_mono_on hint (integrableOn_const isCompact_Icc.measure_lt_top.ne)
            measurableSet_Icc hpt
      _ = (MeasureTheory.volume (Icc (-T) T)).toReal * Bn := by
          simp [MeasureTheory.measureReal_def, smul_eq_mul]
  choose B_pow hB_pow0 hB_pow using hpow_bd
  refine ⟨∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * B_pow r,
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_pow0 r), fun t ξ ↦ ?_⟩
  rw [(contDiff_and_iteratedDeriv_fHat hbox hf_cd hsupp ξ).2 j t]
  change (1 + |ξ|) ^ m * ‖fHat g ξ t‖ ≤ _
  rw [add_comm 1 |ξ|, add_pow |ξ| 1 m]
  simp only [one_pow, mul_one, Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [mul_comm (|ξ| ^ r) (m.choose r : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB_pow r t ξ) (Nat.cast_nonneg _)

end HyperbolicFourierSliceImpl

end Papers.arxiv_2607_28112
