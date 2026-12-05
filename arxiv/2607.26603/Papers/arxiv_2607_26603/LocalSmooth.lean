module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_26603.BaseHolder
public import Papers.arxiv_2607_26603.SmoothCutoff

/-!
# Local Smooth Hartman–Grobman Theorem on Vector Bundles (`arXiv:2607.26603`, Thm. 3)

This module proves Theorem 3 (`thm3`) of `arXiv:2607.26603` under standard Lean axioms (inside
`namespace Papers.arxiv_2607_26603`):

- `theorem_3_local_smooth_conjugacy`: given a `C^2` vector bundle `E → X` over a compact
  boundaryless `C^1` Riemannian manifold `X`, a `C^1` diffeomorphism `f : X ≃ₘ^1 X`, and a `C^2`
  bundle diffeomorphism `Φ : TotalSpace F E ≃ₘ^2 TotalSpace F E` covering `f`, preserving the zero
  section (`∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)`), and having hyperbolic vertical
  derivative `A = bundleZeroSectionDeriv Φ f hf_cov hf_zero` along the zero section, there exist
  open neighborhoods `U, V ⊆ TotalSpace F E` containing the zero section and a local homeomorphism
  `H : U ≃ₜ V` preserving the zero section (`H (0_x) = 0_x`) that conjugates `Φ` on `U` to its
  vertical linearization `A` on `V`, with both `H = Id + h` and `H⁻¹ = Id + htilde` fiberwise
  `α`-Hölder and locally basewise `(alphatilde, α)`-Hölder for exponents `0 < α, alphatilde < 1`.

## Main declarations

- `theorem_3_local_smooth_conjugacy`

## Source correspondence

- Section 1, Theorem 3 (`arXiv:2607.26603`, lines 284–291) and Section 4 (lines 890–961).

## Formalization Notes

- As documented in `README.md#formalization-notes` and `ErrataFiber.lean`
  (`erratum4_nonzero_zeroSection_smooth_counterexample`), Theorem 3 requires the zero-section
  invariance condition `∀ x, Φ (zeroSection F E x) = zeroSection F E (f x)` implicitly assumed in
  line 915 (`φ(O_x) = O_{f(x)}`) and line 952 of the proof.
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Papers.arxiv_2607_26603

section LocalHolderHelpers

private lemma isFiberHolder_add_disp_on_set {X : Type*} {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] {g : ∀ x : X, E x → E x} {M_f α B : ℝ}
    (hg : IsFiberHolder E (riemannianBundleNorm E) M_f α g) (hα0 : 0 < α) (hα1 : α < 1)
    (_hB : 0 ≤ B) (s : ∀ x : X, Set (E x))
    (hs : ∀ (x : X) (v₁ v₂ : E x), v₁ ∈ s x → v₂ ∈ s x → ‖v₁ - v₂‖ ≤ B)
    {x : X} {v₁ v₂ : E x} (hv₁ : v₁ ∈ s x) (hv₂ : v₂ ∈ s x) :
    ‖(v₁ + g x v₁) - (v₂ + g x v₂)‖ ≤ (B ^ (1 - α) + M_f) * ‖v₁ - v₂‖ ^ α := by
  have hg_diff : ‖g x v₁ - g x v₂‖ ≤ M_f * ‖v₁ - v₂‖ ^ α := by
    simpa only [riemannianBundleNorm_apply] using (isFiberHolder_iff.mp hg).2.2 x v₁ v₂
  have hlin : ‖v₁ - v₂‖ ≤ B ^ (1 - α) * ‖v₁ - v₂‖ ^ α := by
    rcases eq_or_lt_of_le (norm_nonneg (v₁ - v₂)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hα0.ne', mul_zero]
    · have h1m : 0 < 1 - α := sub_pos.mpr hα1
      calc ‖v₁ - v₂‖ = ‖v₁ - v₂‖ ^ ((1 - α) + α) := by rw [sub_add_cancel, Real.rpow_one]
        _ = ‖v₁ - v₂‖ ^ (1 - α) * ‖v₁ - v₂‖ ^ α := Real.rpow_add hpos (1 - α) α
        _ ≤ B ^ (1 - α) * ‖v₁ - v₂‖ ^ α :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hs x v₁ v₂ hv₁ hv₂)
              h1m.le) (Real.rpow_nonneg (norm_nonneg _) α)
  calc ‖(v₁ + g x v₁) - (v₂ + g x v₂)‖
      = ‖(v₁ - v₂) + (g x v₁ - g x v₂)‖ := by congr 1; abel
    _ ≤ ‖v₁ - v₂‖ + ‖g x v₁ - g x v₂‖ := norm_add_le _ _
    _ ≤ B ^ (1 - α) * ‖v₁ - v₂‖ ^ α + M_f * ‖v₁ - v₂‖ ^ α := add_le_add hlin hg_diff
    _ = (B ^ (1 - α) + M_f) * ‖v₁ - v₂‖ ^ α := by ring

private lemma isLocalBaseHolderFiberMap_add_disp {X F : Type*} {E : X → Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    {ι : Type*} {e : ι → Trivialization F (π F E)} [∀ i, (e i).IsLinear ℝ]
    {M_b alphatilde α : ℝ} {g : ∀ x : X, E x → E x}
    (hg : IsLocalBaseHolderFiberMap e M_b alphatilde α g) :
    IsLocalBaseHolderFiberMap e M_b alphatilde α (fun x v ↦ v + g x v) := by
  rw [isLocalBaseHolderFiberMap_iff] at hg ⊢
  refine ⟨hg.1, hg.2.1, fun k x x' v hx hx' ↦ ?_⟩
  rw [map_add, map_add,
    (e k).continuousLinearMapAt_symmL (R := ℝ) hx,
    (e k).continuousLinearMapAt_symmL (R := ℝ) hx',
    show (v + (e k).continuousLinearMapAt ℝ x (g x ((e k).symmL ℝ x v))) -
        (v + (e k).continuousLinearMapAt ℝ x' (g x' ((e k).symmL ℝ x' v))) =
      (e k).continuousLinearMapAt ℝ x (g x ((e k).symmL ℝ x v)) -
        (e k).continuousLinearMapAt ℝ x' (g x' ((e k).symmL ℝ x' v)) by abel]
  exact hg.2.2 k x x' v hx hx'

end LocalHolderHelpers

/-- **Theorem 3 (`thm3`)**: Local topological and fiberwise/basewise Hölder Hartman–Grobman
linearization near the zero section for a `C^2` vector-bundle diffeomorphism `Φ` covering a `C^1`
base diffeomorphism `f`, preserving the zero section, and having hyperbolic vertical derivative `A`
along the zero section. -/
theorem theorem_3_local_smooth_conjugacy
    {EB H X F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [TopologicalSpace H] {I : ModelWithCorners ℝ EB H} [I.Boundaryless]
    [MetricSpace X] [CompactSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle EB (fun x : X ↦ TangentSpace I x)]
    [IsRiemannianManifold I X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle 2 F E I] [IsContinuousRiemannianBundle F E]
    (f : X ≃ₘ^1⟮I, I⟯ X)
    (Φ : TotalSpace F E ≃ₘ^2⟮I.prod 𝓘(ℝ, F), I.prod 𝓘(ℝ, F)⟯ TotalSpace F E)
    (hf_cov : ∀ p : TotalSpace F E, (Φ p).proj = f p.proj)
    (hf_zero : ∀ x : X, Φ (zeroSection F E x) = zeroSection F E (f x))
    (hA_hyp : IsHyperbolicBundleAuto F E f.toHomeomorph
      (bundleZeroSectionDeriv Φ f hf_cov hf_zero)) :
    let A := bundleZeroSectionDeriv Φ f hf_cov hf_zero
    ∃ (U V : Set (TotalSpace F E)) (H : U ≃ₜ V)
      (h htilde : ∀ x : X, E x → E x)
      (κ : Type) (_ : Fintype κ) (eW : κ → Trivialization F (π F E))
      (_ : ∀ k, (eW k).IsLinear ℝ)
      (r₀ α alphatilde M_f M_f_loc M_b : ℝ),
      IsOpen U ∧ IsOpen V ∧
      (∀ x : X, zeroSection F E x ∈ U) ∧
      (∀ x : X, ∃ (hxU : zeroSection F E x ∈ U),
        zeroSection F E x ∈ V ∧
        (H ⟨zeroSection F E x, hxU⟩ : TotalSpace F E) = zeroSection F E x) ∧
      (∀ x : X, h x 0 = 0) ∧ (∀ x : X, htilde x 0 = 0) ∧
      (∀ p : U, (H p : TotalSpace F E) = ⟨p.1.proj, p.1.2 + h p.1.proj p.1.2⟩) ∧
      (∀ q : V, (H.symm q : TotalSpace F E) = ⟨q.1.proj, q.1.2 + htilde q.1.proj q.1.2⟩) ∧
      (∀ (p : U) (hp : Φ p.1 ∈ U),
        (H ⟨Φ p.1, hp⟩ : TotalSpace F E) =
          ⟨f p.1.proj, A p.1.proj (p.1.2 + h p.1.proj p.1.2)⟩) ∧
      (∀ (p : U) (hp : Φ p.1 ∈ U),
        (H ⟨Φ p.1, hp⟩ : TotalSpace F E) = ⟨f (H p).1.proj, A (H p).1.proj (H p).1.2⟩) ∧
      (∀ (q : V) (hq : (⟨f q.1.proj, A q.1.proj q.1.2⟩ : TotalSpace F E) ∈ V),
        (H.symm ⟨⟨f q.1.proj, A q.1.proj q.1.2⟩, hq⟩ : TotalSpace F E) =
          Φ (H.symm q).1) ∧
      0 < r₀ ∧ 0 < α ∧ α < 1 ∧ 0 < alphatilde ∧ alphatilde < 1 ∧
      0 < M_f ∧ 0 < M_f_loc ∧ 0 < M_b ∧
      IsLinearTrivCover F E eW ∧
      (∀ x : X, ∃ k : κ, Metric.closedBall x r₀ ⊆ (eW k).baseSet) ∧
      IsFiberHolder E (riemannianBundleNorm E) M_f α h ∧
      IsFiberHolder E (riemannianBundleNorm E) M_f α htilde ∧
      (∀ (x : X) (v₁ v₂ : E x),
        (⟨x, v₁⟩ : TotalSpace F E) ∈ U → (⟨x, v₂⟩ : TotalSpace F E) ∈ U →
        ‖(v₁ + h x v₁) - (v₂ + h x v₂)‖ ≤ M_f_loc * ‖v₁ - v₂‖ ^ α) ∧
      (∀ (x : X) (w₁ w₂ : E x),
        (⟨x, w₁⟩ : TotalSpace F E) ∈ V → (⟨x, w₂⟩ : TotalSpace F E) ∈ V →
        ‖(w₁ + htilde x w₁) - (w₂ + htilde x w₂)‖ ≤ M_f_loc * ‖w₁ - w₂‖ ^ α) ∧
      IsLocalBaseHolderFiberMap eW M_b alphatilde α h ∧
      IsLocalBaseHolderFiberMap eW M_b alphatilde α htilde ∧
      IsLocalBaseHolderFiberMap eW M_b alphatilde α (fun x v ↦ v + h x v) ∧
      IsLocalBaseHolderFiberMap eW M_b alphatilde α (fun x v ↦ v + htilde x v) := by
  intro A
  have hA_cont : IsContinuousBundleMap F E f.toHomeomorph (fun x v ↦ A x v) :=
    isContinuousBundleMap_bundleZeroSectionDeriv Φ f hf_cov hf_zero
  obtain ⟨P, nrm, τ, hnrm, hequiv, hP_idem, hcomm, hP_cont, hadapt, hmax⟩ :=
    hA_hyp.exists_adaptedBundleNorm
  obtain ⟨ℓ, L, hbounds⟩ := exists_hasTwoSidedBundleBounds f.toHomeomorph A hA_cont hnrm
  rcases isAdaptedBundleNorm_iff.mp hadapt with ⟨hτ0, hτ1, _, _⟩
  rcases hasTwoSidedBundleBounds_iff.mp hbounds with ⟨hℓ0, hℓL, _⟩
  obtain ⟨κ_c, _, e_c, he_c, η, ℓf, Lf, M_A, M_φtilde, hcover_c, _, _, _, _, _,
    hbiLip, hHolderA, _, hscale⟩ :=
    exists_smooth_cutoff_global_extension f Φ hf_cov hf_zero hnrm hbounds
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let δ : ℝ := min (1 - τ) ℓ / 2
  have hmin_pos : 0 < min (1 - τ) ℓ := lt_min (sub_pos.mpr hτ1) hℓ0
  have hδ0 : 0 < δ := half_pos hmin_pos
  have hδ_lt : δ < min (1 - τ) ℓ := half_lt_self hmin_pos
  obtain ⟨r, r_eq, _, hr_eq_pos, hφ0, heq_near, hφ_adm, _, hHolderφ⟩ :=
    hscale hδ0 hδ_lt one_pos
  obtain ⟨α, hα⟩ := exists_admissibleFiberExponent hℓ0 hℓL hδ0.le hδ_lt
  rcases isAdmissibleFiberExponent_iff.mp hα with ⟨hα0, hα1, _, _⟩
  let φtilde := cutoffPerturbation e_c η Φ f hf_cov hf_zero r
  obtain ⟨H_glob, h, htilde, hH_apply, hH_symm_apply, hconj1, _, _, hh_bd_r, _, _, hh0, hht0,
    hadm⟩ :=
    theorem_2_base_holder_linearization_admissibleExp hA_cont hP_idem hcomm hP_cont hnrm hequiv
      hadapt hmax hbounds hφ_adm hφ0 hbiLip hcover_c hHolderA hHolderφ
  obtain ⟨κ, hfin, eW, heW_lin, r₀, alphatilde, _, M_f, M_b, hr₀, halphatilde0, _,
    halphatilde1, _, hMf_pos, hMb_pos, hcoverW, _, hlebW, _, _, hh_r, hht_r, hh_base, hht_base⟩ :=
    hadm α hα
  let U : Set (TotalSpace F E) := {p : TotalSpace F E | ‖p.2‖ < r_eq}
  have hU_open : IsOpen U := isOpen_Iio.preimage
    (isContinuousBundleNorm_iff.mp (isContinuousBundleNorm_riemannian (F := F) (E := E))).2
  let V : Set (TotalSpace F E) := H_glob '' U
  have hV_open : IsOpen V := H_glob.isOpenMap U hU_open
  let H : U ≃ₜ V :=
    { toFun := fun p ↦ ⟨H_glob p.1, p.1, p.2, rfl⟩
      invFun := fun q ↦ ⟨H_glob.symm q.1, by
        rcases q.2 with ⟨p, hpU, hpq⟩
        simpa only [← hpq, H_glob.symm_apply_apply] using hpU⟩
      left_inv := fun p ↦ Subtype.ext (H_glob.symm_apply_apply p.1)
      right_inv := fun q ↦ Subtype.ext (H_glob.apply_symm_apply q.1)
      continuous_toFun :=
        (H_glob.continuous.comp continuous_subtype_val).subtype_mk fun p ↦ ⟨p.1, p.2, rfl⟩
      continuous_invFun :=
        (H_glob.symm.continuous.comp continuous_subtype_val).subtype_mk fun q ↦ by
          rcases q.2 with ⟨p, hpU, hpq⟩
          simpa only [Function.comp_apply, ← hpq, H_glob.symm_apply_apply] using hpU }
  have hzero_U : ∀ x : X, zeroSection F E x ∈ U := fun x ↦ by
    change ‖(0 : E x)‖ < r_eq; rwa [norm_zero]
  have hH_zero : ∀ x : X, H_glob (zeroSection F E x) = zeroSection F E x := fun x ↦ by
    rw [hH_apply (zeroSection F E x)]
    change (⟨x, (0 : E x) + h x 0⟩ : TotalSpace F E) = ⟨x, 0⟩
    rw [hh0 x, add_zero]
  have hzero_V : ∀ x : X, zeroSection F E x ∈ V := fun x ↦
    ⟨zeroSection F E x, hzero_U x, hH_zero x⟩
  have hΦ_eq_near : ∀ p ∈ U,
      (⟨f p.proj, A p.proj p.2 + φtilde p.proj p.2⟩ : TotalSpace F E) = Φ p := fun p hpU ↦ by
    rcases p with ⟨x, v⟩
    have hv_eq := (heq_near x v hpU).2
    rw [cutoffGlobalExtension_apply] at hv_eq
    change (⟨f x, A x v + φtilde x v⟩ : TotalSpace F E) = Φ ⟨x, v⟩
    rw [hv_eq]
    exact totalSpace_mk_bundleFiberMap Φ f hf_cov x v
  have hconj_glob : ∀ p ∈ U,
      H_glob (Φ p) = ⟨f (H_glob p).proj, A (H_glob p).proj (H_glob p).2⟩ := fun p hpU ↦ by
    rw [← hΦ_eq_near p hpU, hH_apply ⟨f p.proj, A p.proj p.2 + φtilde p.proj p.2⟩]
    dsimp only
    have hc : (A p.proj p.2 + φtilde p.proj p.2) +
        h (f p.proj) (A p.proj p.2 + φtilde p.proj p.2) =
        A p.proj (p.2 + h p.proj p.2) :=
      (isConjugacyOverId_iff.mp hconj1) p.proj p.2
    have hRHS : (⟨f p.proj, A p.proj (p.2 + h p.proj p.2)⟩ : TotalSpace F E) =
        ⟨f (H_glob p).proj, A (H_glob p).proj (H_glob p).2⟩ :=
      (congrArg (fun s : TotalSpace F E ↦
        (⟨f s.proj, A s.proj s.2⟩ : TotalSpace F E)) (hH_apply p)).symm
    exact (congrArg (fun v : E (f p.proj) ↦ (⟨f p.proj, v⟩ : TotalSpace F E)) hc).trans hRHS
  rcases isFiberBounded_iff.mp hh_bd_r with ⟨B_h₀, hBh₀⟩
  let B_h : ℝ := max B_h₀ 0
  have hBh : ∀ (x : X) (v : E x), ‖h x v‖ ≤ B_h := fun x v ↦
    (hBh₀ x v).trans (le_max_left _ _)
  let B_loc : ℝ := max (2 * r_eq) (2 * (r_eq + B_h))
  have hBloc_nn : 0 ≤ B_loc := le_trans (by positivity) (le_max_left _ _)
  let M_f_loc : ℝ := B_loc ^ (1 - α) + M_f
  have hMfloc_pos : 0 < M_f_loc := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hBloc_nn _) hMf_pos
  have hU_diam : ∀ (x : X) (v₁ v₂ : E x),
      (⟨x, v₁⟩ : TotalSpace F E) ∈ U → (⟨x, v₂⟩ : TotalSpace F E) ∈ U →
      ‖v₁ - v₂‖ ≤ B_loc := fun x v₁ v₂ hv₁ hv₂ ↦ by
    have h1 : ‖v₁‖ < r_eq := hv₁
    have h2 : ‖v₂‖ < r_eq := hv₂
    exact ((norm_sub_le v₁ v₂).trans (by linarith)).trans (le_max_left _ _)
  have hV_diam : ∀ (x : X) (w₁ w₂ : E x),
      (⟨x, w₁⟩ : TotalSpace F E) ∈ V → (⟨x, w₂⟩ : TotalSpace F E) ∈ V →
      ‖w₁ - w₂‖ ≤ B_loc := fun x w₁ w₂ hw₁ hw₂ ↦ by
    have hbound_mem : ∀ w : E x, (⟨x, w⟩ : TotalSpace F E) ∈ V → ‖w‖ ≤ r_eq + B_h := by
      rintro w ⟨p, hpU, hpq⟩
      have hmk := (hH_apply p).symm.trans hpq
      rcases p with ⟨y, v⟩
      have hy : y = x := congrArg TotalSpace.proj hmk
      subst hy
      have hw : v + h y v = w := TotalSpace.mk_inj.mp hmk
      rw [← hw]
      have hv_lt : ‖v‖ < r_eq := hpU
      exact (norm_add_le v (h y v)).trans (add_le_add hv_lt.le (hBh y v))
    exact (((norm_sub_le w₁ w₂).trans
      (add_le_add (hbound_mem w₁ hw₁) (hbound_mem w₂ hw₂))).trans
      (le_of_eq (by ring : r_eq + B_h + (r_eq + B_h) = 2 * (r_eq + B_h)))).trans
        (le_max_right _ _)
  refine ⟨U, V, H, h, htilde, κ, hfin, eW, heW_lin, r₀, α, alphatilde, M_f, M_f_loc, M_b,
    hU_open, hV_open, hzero_U, fun x ↦ ⟨hzero_U x, hzero_V x, hH_zero x⟩, hh0, hht0,
    fun p ↦ hH_apply p.1, fun q ↦ hH_symm_apply q.1, fun p hp ↦ ?_, fun p hp ↦ ?_,
    fun q hq ↦ ?_, hr₀, hα0, hα1, halphatilde0, halphatilde1, hMf_pos, hMfloc_pos, hMb_pos,
    hcoverW, hlebW, hh_r, hht_r,
    fun x v₁ v₂ hv₁ hv₂ ↦ isFiberHolder_add_disp_on_set hh_r hα0 hα1 hBloc_nn
      (fun y ↦ {v : E y | (⟨y, v⟩ : TotalSpace F E) ∈ U}) hU_diam hv₁ hv₂,
    fun x w₁ w₂ hw₁ hw₂ ↦ isFiberHolder_add_disp_on_set hht_r hα0 hα1 hBloc_nn
      (fun y ↦ {w : E y | (⟨y, w⟩ : TotalSpace F E) ∈ V}) hV_diam hw₁ hw₂,
    hh_base, hht_base, isLocalBaseHolderFiberMap_add_disp hh_base,
    isLocalBaseHolderFiberMap_add_disp hht_base⟩
  · change H_glob (Φ p.1) = ⟨f p.1.proj, A p.1.proj (p.1.2 + h p.1.proj p.1.2)⟩
    rw [← hΦ_eq_near p.1 p.2, hH_apply ⟨f p.1.proj, A p.1.proj p.1.2 + φtilde p.1.proj p.1.2⟩]
    dsimp only
    exact congrArg (fun v : E (f p.1.proj) ↦ (⟨f p.1.proj, v⟩ : TotalSpace F E))
      ((isConjugacyOverId_iff.mp hconj1) p.1.proj p.1.2)
  · exact hconj_glob p.1 p.2
  · change H_glob.symm ⟨f q.1.proj, A q.1.proj q.1.2⟩ = Φ (H_glob.symm q.1)
    have hq_mem : H_glob.symm q.1 ∈ U := by
      rcases q.2 with ⟨p, hpU, hpq⟩
      simpa only [← hpq, H_glob.symm_apply_apply] using hpU
    have hcg := hconj_glob (H_glob.symm q.1) hq_mem
    rw [H_glob.apply_symm_apply] at hcg
    exact (congrArg H_glob.symm hcg).symm.trans (H_glob.symm_apply_apply _)

end Papers.arxiv_2607_26603
