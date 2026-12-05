module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muñoz-Cabello, T. Nishimura, R. Oset
   Sinha, "Recovery problem of parametrizations from Legendre data", arXiv:2602.19924v1,
   https://arxiv.org/abs/2602.19924v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19924.Defs
public import Papers.arxiv_2602_19924.DensityRM
public import Papers.arxiv_2602_19924.DensityPRFHelpers
public import Papers.arxiv_2602_19924.DensityPRFLocal
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Density of Pseudo Regular Frontals in Analytic Maps (Lemma 4.2 and Theorem 2(2))

This module completes Section 4.2 (Part 2) of C. Muñoz-Cabello, T. Nishimura, and R. Oset Sinha,
*Recovery problem of parametrizations from Legendre data* (`arXiv:2602.19924`), building on
`Papers.arxiv-2602.19924.DensityPRFHelpers` and `Papers.arxiv-2602.19924.DensityPRFLocal`:

* **Global determinant equivalence**: `gaussRegDet_quadPerturb_ne_zero_iff` proves that
  `gaussRegDet (quadPerturb f x₀ c) x₀ ≠ 0 ↔ psiPRF f x₀ c ≠ 0`, linking the global
  Gauss-regularity determinant `D_{f_c}(x₀)` to the Hessian polynomial `Ψ_{f̃, 0}(c)` via the
  gnomonic/normal-coordinate diffeomorphism `normalGnomonic` on its sharp domain
  `Metric.ball 0 (π / 2)`;
* **Lemma 4.2 and Theorem 2(2)**: `PRF(U_n, ℝ^{n+1})` is dense in `RM(U_n, ℝ^{n+1})` and in
  `A(U_n, ℝ^{n+1})` with respect to the weak Whitney (compact-open `C^∞`) topology on
  `C^∞(U_n, ℝ^{n+1})` (both sequentially and topologically), for arbitrary (possibly
  disconnected) open subsets `U_n ⊆ ℝ^n`.
-/

public section

noncomputable section

open Set Topology TopologicalSpace Filter MeasureTheory
open scoped Matrix Manifold ContDiff TauCeti.ManifoldWeakWhitney Real

namespace Papers.arxiv_2602_19924

section GlobalHelpers

private theorem inner_eq_sum {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ u v = ∑ i : Fin m, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ => mul_comm (v i) (u i)

private theorem norm_sq_eq_sum_sq {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq v

private theorem analyticOnNhd_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (F : ι → E → ℝ) {U : Set E}
    (hF : ∀ i ∈ s, AnalyticOnNhd ℝ (F i) U) :
    AnalyticOnNhd ℝ (fun x => ∑ i ∈ s, F i x) U :=
  Finset.analyticOnNhd_fun_sum s hF

private theorem analyticOnNhd_coord {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hg : AnalyticOnNhd ℝ g U) (k : Fin m) :
    AnalyticOnNhd ℝ (fun x => g x k) U :=
  fun x hx => (EuclideanSpace.proj (𝕜 := ℝ) k).analyticAt (g x) |>.comp (hg x hx)

private theorem analyticAt_coord {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hg : AnalyticAt ℝ g x) (k : Fin m) :
    AnalyticAt ℝ (fun y => g y k) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).analyticAt (g x) |>.comp hg

private theorem analyticAt_pi_euclidean {n m : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ j, AnalyticAt ℝ (g j) x) :
    AnalyticAt ℝ (fun y => (EuclideanSpace.equiv (Fin m) ℝ).symm fun j => g j y) x :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.analyticAt _ |>.comp
    (AnalyticAt.pi hg)

private theorem injective_fderiv_iff_det_ne_zero {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    Function.Injective (fderiv ℝ F x) ↔ (jacobianMatrix F x).det ≠ 0 := by
  rw [injective_fderiv_iff_gram_det_ne_zero, Matrix.det_mul, Matrix.det_transpose, mul_ne_zero_iff,
    and_self]

private theorem isPseudoRegularFrontal_of_forall_connectedComponent
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg_an : AnalyticOnNhd ℝ g U)
    (hcomp : ∀ x ∈ U, IsPseudoRegularFrontal (connectedComponentIn U x) g) :
    IsPseudoRegularFrontal U g := by
  classical
  have hW_ex : ∀ W : Set (EuclideanSpace ℝ (Fin n)),
      (∃ x ∈ U, W = connectedComponentIn U x) → ∃ ν, IsPseudoRegularFrontalWith W g ν := by
    rintro W ⟨x, hxU, rfl⟩
    exact isPseudoRegularFrontal_iff.mp (hcomp x hxU)
  let pickNu (W : Set (EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    if h : ∃ x ∈ U, W = connectedComponentIn U x then (hW_ex W h).choose else fun _ => 0
  have hpickNu : ∀ {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U),
      IsPseudoRegularFrontalWith (connectedComponentIn U x) g
        (pickNu (connectedComponentIn U x)) := by
    intro x hx
    have h : ∃ y ∈ U, connectedComponentIn U x = connectedComponentIn U y := ⟨x, hx, rfl⟩
    dsimp only [pickNu]
    split_ifs
    exact (hW_ex (connectedComponentIn U x) h).choose_spec
  let ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x => pickNu (connectedComponentIn U x) x
  have hν_eq : ∀ {x : EuclideanSpace ℝ (Fin n)},
      EqOn ν (pickNu (connectedComponentIn U x)) (connectedComponentIn U x) := by
    intro x y hy
    dsimp [ν]
    rw [connectedComponentIn_eq hy]
  have hreg_mono : ∀ {x : EuclideanSpace ℝ (Fin n)},
      regularSet (connectedComponentIn U x) g ⊆ regularSet U g := by
    intro x y hy
    rw [mem_regularSet_iff] at hy ⊢
    exact ⟨connectedComponentIn_subset _ _ hy.1, hy.2⟩
  have hreg_self : ∀ {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ regularSet U g),
      y ∈ regularSet (connectedComponentIn U y) g := by
    intro y hy
    rw [mem_regularSet_iff] at hy ⊢
    exact ⟨mem_connectedComponentIn hy.1, hy.2⟩
  rw [isPseudoRegularFrontal_iff]
  refine ⟨ν, ?_⟩
  rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff]
  refine ⟨hg_an, ?_, ?_, ?_⟩
  · intro x hx
    have hW := hpickNu hx
    rw [isPseudoRegularFrontalWith_iff] at hW
    exact closure_mono hreg_mono (hW.2.1 (mem_connectedComponentIn hx))
  · refine ⟨?_, ?_, ?_⟩
    · intro y hy_reg
      have hyU : y ∈ U := regularSet_subset hy_reg
      let W := connectedComponentIn U y
      have hW_open : IsOpen W := hU.connectedComponentIn
      have hW_prf := hpickNu hyU
      rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff] at hW_prf
      have hy_regW : y ∈ regularSet W g := hreg_self hy_reg
      have hν_an_W : AnalyticAt ℝ (pickNu W) y := hW_prf.2.2.1.1 y hy_regW
      have hev : ν =ᶠ[𝓝 y] pickNu W :=
        eventually_of_mem (hW_open.mem_nhds (mem_connectedComponentIn hyU)) hν_eq
      exact hν_an_W.congr hev.symm
    · intro y hy_reg
      have hyU : y ∈ U := regularSet_subset hy_reg
      have hW_prf := hpickNu hyU
      rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff] at hW_prf
      have hνy : ν y = pickNu (connectedComponentIn U y) y := rfl
      rw [hνy]
      exact hW_prf.2.2.1.2.1 y (hreg_self hy_reg)
    · intro y hy_reg v
      have hyU : y ∈ U := regularSet_subset hy_reg
      have hW_prf := hpickNu hyU
      rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff] at hW_prf
      have hνy : ν y = pickNu (connectedComponentIn U y) y := rfl
      rw [hνy]
      exact hW_prf.2.2.1.2.2 y (hreg_self hy_reg) v
  · intro y hy_reg
    have hyU : y ∈ U := regularSet_subset hy_reg
    let W := connectedComponentIn U y
    have hW_open : IsOpen W := hU.connectedComponentIn
    have hW_prf := hpickNu hyU
    rw [isPseudoRegularFrontalWith_iff] at hW_prf
    have hsub_regν :
        regularSet (regularSet W g) (pickNu W) ⊆ regularSet (regularSet U g) ν := by
      intro z hz
      rw [mem_regularSet_iff] at hz ⊢
      refine ⟨hreg_mono hz.1, ?_⟩
      have hev : ν =ᶠ[𝓝 z] pickNu W :=
        eventually_of_mem (hW_open.mem_nhds ((mem_regularSet_iff.mp hz.1).1)) hν_eq
      rw [hev.fderiv_eq]
      exact hz.2
    exact closure_mono hsub_regν (hW_prf.2.2.2 (hreg_self hy_reg))

end GlobalHelpers

section GlobalDetEquivalence

variable {n : ℕ}

/-- Equivalence between non-vanishing of the global Gauss-regularity determinant of the quadratic
perturbation `quadPerturb f x₀ c` at `x₀` and non-vanishing of the polynomial `psiPRF f x₀ c`. -/
theorem gaussRegDet_quadPerturb_ne_zero_iff
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : AnalyticOnNhd ℝ f U) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U)
    (hinj : Function.Injective (fderiv ℝ (fun x => projInit (f x)) x₀)) (c : Fin n → ℝ) :
    x₀ ∈ regularSet U (quadPerturb f x₀ c) ∧
      (gaussRegDet (quadPerturb f x₀ c) x₀ ≠ 0 ↔ psiPRF f x₀ c ≠ 0) := by
  let f_c := quadPerturb f x₀ c
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => projInit (f x)
  have hF_eq : (fun x => projInit (f_c x)) = F := by
    ext x i
    simp [f_c, F]
  have hx₀_reg : x₀ ∈ regularSet U f_c := by
    rw [mem_regularSet_iff]
    refine ⟨hx₀, ?_⟩
    have hf_c_an : AnalyticOnNhd ℝ f_c U := analyticOnNhd_quadPerturb hf x₀ c
    have hdiff : DifferentiableAt ℝ f_c x₀ := (hf_c_an x₀ hx₀).differentiableAt
    have hcomp : fderiv ℝ F x₀ = projInit.comp (fderiv ℝ f_c x₀) := by
      rw [← hF_eq]
      exact (projInit.hasFDerivAt.comp x₀ hdiff.hasFDerivAt).fderiv
    intro v₁ v₂ heq
    apply hinj
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, heq]
  refine ⟨hx₀_reg, ?_⟩
  have hf_c_an : AnalyticOnNhd ℝ f_c U := analyticOnNhd_quadPerturb hf x₀ c
  rw [← mem_regularSet_canonicalGaussMap_iff hU hf_c_an hx₀_reg, mem_regularSet_iff,
    and_iff_right hx₀_reg]
  let G := localProjInverse f x₀
  let y₀ := F x₀
  obtain ⟨hG0, hG_an, hFG_ev, hGF_ev⟩ := localProjInverse_spec (hf x₀ hx₀) hinj
  let h_c : EuclideanSpace ℝ (Fin n) → ℝ := fun y => f_c (G y) (Fin.last n)
  let g_c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun y =>
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.lastCases (h_c y) fun i => y i)
  have h_c_an : AnalyticAt ℝ h_c y₀ := by
    have hf_c0 : AnalyticAt ℝ f_c (G y₀) := by
      dsimp only [G, y₀, F]
      rw [hG0]
      exact hf_c_an x₀ hx₀
    exact analyticAt_coord (hf_c0.comp hG_an) (Fin.last n)
  have h_c_ev_an : ∀ᶠ y in 𝓝 y₀, AnalyticAt ℝ h_c y := h_c_an.eventually_analyticAt
  have hg_c_an : AnalyticAt ℝ g_c y₀ := by
    refine analyticAt_pi_euclidean fun j => Fin.lastCases ?_ ?_ j
    · simpa [Fin.lastCases_last] using h_c_an
    · intro i
      simpa [Fin.lastCases_castSucc, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt y₀
  have hfc_eq_gcF : f_c =ᶠ[𝓝 x₀] fun x => g_c (F x) := by
    have hF_cont : ContinuousAt F x₀ :=
      ((projInit.analyticAt (f x₀)).comp (hf x₀ hx₀)).continuousAt
    have hpre : ∀ᶠ x in 𝓝 x₀, F (G (F x)) = F x := hF_cont.eventually hFG_ev
    filter_upwards [hGF_ev, hpre] with x hxGF _
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [g_c, h_c, F, G]
      simp [hxGF]
    · intro i
      simp [g_c, F, f_c]
  let N_hc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y =>
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => -fderiv ℝ h_c y (EuclideanSpace.single i 1)
  let w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun y =>
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Fin.lastCases 1 (N_hc y))
  have hw_inv : ∀ y : EuclideanSpace ℝ (Fin n), (‖w y‖)⁻¹ • w y = invGnomonic (N_hc y) := by
    intro y
    have hnorm_sq : ‖w y‖ ^ 2 = ‖N_hc y‖ ^ 2 + 1 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_castSucc, norm_sq_eq_sum_sq]
      simp [w, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hnorm : ‖w y‖ = Real.sqrt (‖N_hc y‖ ^ 2 + 1) := by
      rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [invGnomonic_def, hnorm]
  have hN_cof_gc : ∀ᶠ y in 𝓝 y₀, cofactorNormal g_c y = (-1 : ℝ) ^ n • w y := by
    filter_upwards [h_c_ev_an] with y hy_an
    have hg_y_an : AnalyticAt ℝ g_c y := by
      refine analyticAt_pi_euclidean fun j => Fin.lastCases ?_ ?_ j
      · simpa [Fin.lastCases_last] using hy_an
      · intro i
        simpa [Fin.lastCases_castSucc, EuclideanSpace.coe_proj] using
          (EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt y
    have hg_J_cast : ∀ (k i : Fin n),
        jacobianMatrix g_c y k.castSucc i = if k = i then 1 else 0 := by
      intro k i
      have hcoord : (fun z => g_c z k.castSucc) = fun z => z k := by
        ext z
        simp [g_c, Fin.lastCases_castSucc]
      have hfd_k : HasFDerivAt (fun z => g_c z k.castSucc) (EuclideanSpace.proj (𝕜 := ℝ) k) y := by
        rw [hcoord]
        exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
      have hfd_proj : HasFDerivAt (fun z => g_c z k.castSucc)
          ((EuclideanSpace.proj (𝕜 := ℝ) k.castSucc).comp (fderiv ℝ g_c y)) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) k.castSucc).hasFDerivAt.comp y
          hg_y_an.differentiableAt.hasFDerivAt
      have huniq := hfd_proj.unique hfd_k
      have happ := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
        L (EuclideanSpace.single i 1)) huniq
      simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
        PiLp.single_apply] at happ
      rw [jacobianMatrix_apply]
      exact happ
    have hg_J_last : ∀ i : Fin n,
        jacobianMatrix g_c y (Fin.last n) i = fderiv ℝ h_c y (EuclideanSpace.single i 1) := by
      intro i
      have hcoord : (fun z => g_c z (Fin.last n)) = h_c := by
        ext z
        simp [g_c, Fin.lastCases_last]
      have hfd_l : HasFDerivAt (fun z => g_c z (Fin.last n)) (fderiv ℝ h_c y) y := by
        rw [hcoord]
        exact hy_an.differentiableAt.hasFDerivAt
      have hfd_proj : HasFDerivAt (fun z => g_c z (Fin.last n))
          ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).comp (fderiv ℝ g_c y)) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).hasFDerivAt.comp y
          hg_y_an.differentiableAt.hasFDerivAt
      have huniq := hfd_proj.unique hfd_l
      have happ := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
        L (EuclideanSpace.single i 1)) huniq
      rw [jacobianMatrix_apply]
      simpa [EuclideanSpace.coe_proj] using happ
    have hcof_last : cofactorNormal g_c y (Fin.last n) = (-1 : ℝ) ^ n := by
      rw [cofactorNormal_apply, Fin.val_last, jacobianMinor_apply]
      have hsub : (jacobianMatrix g_c y).submatrix (Fin.last n).succAbove id =
          (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext k i
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, id_eq, Matrix.one_apply]
        exact hg_J_cast k i
      rw [hsub, Matrix.det_one, mul_one]
    have hcof_cast : ∀ i : Fin n,
        cofactorNormal g_c y i.castSucc = (-1 : ℝ) ^ n * N_hc y i := by
      intro i
      have horth := inner_cofactorNormal_col_eq_zero g_c y i
      rw [inner_eq_sum, Fin.sum_univ_castSucc] at horth
      have heq_term : ∀ k : Fin n,
          fderiv ℝ g_c y (EuclideanSpace.single i 1) k.castSucc = if k = i then 1 else 0 :=
        fun k => by simpa [jacobianMatrix_apply] using hg_J_cast k i
      have hsum_cast :
          ∑ k : Fin n, cofactorNormal g_c y k.castSucc *
              fderiv ℝ g_c y (EuclideanSpace.single i 1) k.castSucc =
            cofactorNormal g_c y i.castSucc := by
        simp_rw [heq_term, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp
      have hlast_term :
          cofactorNormal g_c y (Fin.last n) *
              fderiv ℝ g_c y (EuclideanSpace.single i 1) (Fin.last n) =
            (-1 : ℝ) ^ n * fderiv ℝ h_c y (EuclideanSpace.single i 1) := by
        rw [hcof_last]
        simpa [jacobianMatrix_apply] using congr_arg ((-1 : ℝ) ^ n * ·) (hg_J_last i)
      rw [hsum_cast, hlast_term] at horth
      have hNi : N_hc y i = -fderiv ℝ h_c y (EuclideanSpace.single i 1) := rfl
      rw [hNi]
      linarith
    ext j
    refine Fin.lastCases ?_ ?_ j
    · rw [PiLp.smul_apply, smul_eq_mul, hcof_last]
      simp [w]
    · intro i
      rw [PiLp.smul_apply, smul_eq_mul, hcof_cast i]
      simp [w]
  have hF_an : AnalyticAt ℝ F x₀ := (projInit.analyticAt (f x₀)).comp (hf x₀ hx₀)
  have hF_ev_an : ∀ᶠ x in 𝓝 x₀, AnalyticAt ℝ F x := hF_an.eventually_analyticAt
  have hdetF_cont : ContinuousAt (fun x => (jacobianMatrix F x).det) x₀ := by
    obtain ⟨V₀, hV₀_nhds, hV₀_an⟩ := hF_an.exists_mem_nhds_analyticOnNhd
    obtain ⟨U₀, hU₀_sub, hU₀_open, hx₀_U₀⟩ := mem_nhds_iff.mp hV₀_nhds
    have hF' : AnalyticAt ℝ (fderiv ℝ F) x₀ :=
      ((hV₀_an.mono hU₀_sub).fderiv_of_isOpen hU₀_open) x₀ hx₀_U₀
    have hcont_entry : ∀ r i : Fin n, ContinuousAt (fun x => jacobianMatrix F x r i) x₀ := by
      intro r i
      have hev : Continuous (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
          L (EuclideanSpace.single i 1) r) :=
        (EuclideanSpace.proj r).continuous.comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace.single i 1)).continuous
      have heq : (fun x => jacobianMatrix F x r i) =
          (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
            L (EuclideanSpace.single i 1) r) ∘ fderiv ℝ F := by
        ext x
        rw [Function.comp_apply, jacobianMatrix_apply]
      rw [heq]
      exact hev.continuousAt.comp hF'.continuousAt
    have hcont_prod : ∀ σ : Equiv.Perm (Fin n),
        ContinuousAt (fun x => ∏ i : Fin n, jacobianMatrix F x (σ i) i) x₀ := by
      intro σ
      suffices ∀ s : Finset (Fin n),
          ContinuousAt (fun x => ∏ i ∈ s, jacobianMatrix F x (σ i) i) x₀ from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert a s ha ih =>
        have heq : (fun x => ∏ i ∈ insert a s, jacobianMatrix F x (σ i) i) =
            fun x => jacobianMatrix F x (σ a) a * ∏ i ∈ s, jacobianMatrix F x (σ i) i :=
          funext fun x => Finset.prod_insert ha
        rw [heq]
        exact (hcont_entry (σ a) a).mul ih
    have heq_det : (fun x => (jacobianMatrix F x).det) = fun x =>
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n, jacobianMatrix F x (σ i) i := by
      ext x
      simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq_det]
    suffices ∀ s : Finset (Equiv.Perm (Fin n)),
        ContinuousAt (fun x => ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i : Fin n, jacobianMatrix F x (σ i) i) x₀ from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert σ s hσ ih =>
      have heq : (fun x => ∑ τ ∈ insert σ s, ((Equiv.Perm.sign τ : ℤ) : ℝ) *
            ∏ i : Fin n, jacobianMatrix F x (τ i) i) =
          fun x => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, jacobianMatrix F x (σ i) i +
            ∑ τ ∈ s, ((Equiv.Perm.sign τ : ℤ) : ℝ) *
              ∏ i : Fin n, jacobianMatrix F x (τ i) i :=
        funext fun x => Finset.sum_insert hσ
      rw [heq]
      exact (continuousAt_const.mul (hcont_prod σ)).add ih
  have hdetF_ne0 : (jacobianMatrix F x₀).det ≠ 0 := injective_fderiv_iff_det_ne_zero.mp hinj
  let s : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (-1 : ℝ) ^ n * (jacobianMatrix F x).det
  have hs₀_ne : s x₀ ≠ 0 := mul_ne_zero (pow_ne_zero n (by norm_num)) hdetF_ne0
  let ε : ℝ := if 0 < s x₀ then 1 else -1
  have hε_ne : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
  have hs_cont : ContinuousAt s x₀ := continuousAt_const.mul hdetF_cont
  have hs_sign : ∀ᶠ x in 𝓝 x₀, s x ≠ 0 ∧ s x / |s x| = ε := by
    by_cases hpos : 0 < s x₀
    · filter_upwards [hs_cont.eventually (Ioi_mem_nhds hpos)] with x hx
      have hε : ε = 1 := ite_eq_left_iff.mpr fun h => absurd hpos h
      rw [hε, abs_of_pos hx, div_self hx.ne']
      exact ⟨hx.ne', rfl⟩
    · have hneg : s x₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hs₀_ne
      filter_upwards [hs_cont.eventually (Iio_mem_nhds hneg)] with x hx
      have hε : ε = -1 := ite_eq_right_iff.mpr fun h => absurd h hpos
      rw [hε, abs_of_neg hx, div_neg, div_self hx.ne]
      exact ⟨hx.ne, rfl⟩
  have hfc_nhds : ∀ᶠ x in 𝓝 x₀, f_c =ᶠ[𝓝 x] fun z => g_c (F z) := hfc_eq_gcF.eventually_nhds
  have hcof_fc : ∀ᶠ x in 𝓝 x₀, cofactorNormal f_c x = s x • w (F x) := by
    have hcof_gc_ev : ∀ᶠ x in 𝓝 x₀, cofactorNormal g_c (F x) = (-1 : ℝ) ^ n • w (F x) :=
      hF_an.continuousAt.eventually hN_cof_gc
    filter_upwards [hfc_nhds, hF_ev_an, hF_an.continuousAt.eventually hg_c_an.eventually_analyticAt,
      hcof_gc_ev] with x hx_eq hxF_an hxgc_an hxcof_gc
    have hfd_eq : fderiv ℝ f_c x = fderiv ℝ (fun z => g_c (F z)) x := hx_eq.fderiv_eq
    have hfd_comp : fderiv ℝ (fun z => g_c (F z)) x =
        (fderiv ℝ g_c (F x)).comp (fderiv ℝ F x) :=
      (hxgc_an.differentiableAt.hasFDerivAt.comp x hxF_an.differentiableAt.hasFDerivAt).fderiv
    have hJ_comp : jacobianMatrix f_c x = jacobianMatrix g_c (F x) * jacobianMatrix F x := by
      ext j i
      have h1 : fderiv ℝ f_c x (EuclideanSpace.single i 1) j =
          (fderiv ℝ g_c (F x)) (fderiv ℝ F x (EuclideanSpace.single i 1)) j := by
        rw [hfd_eq, hfd_comp, ContinuousLinearMap.comp_apply]
      have h2 : (fderiv ℝ g_c (F x)) (fderiv ℝ F x (EuclideanSpace.single i 1)) j =
          ∑ r : Fin n,
            fderiv ℝ g_c (F x) (EuclideanSpace.single r 1) j *
              fderiv ℝ F x (EuclideanSpace.single i 1) r := by
        have hv : fderiv ℝ F x (EuclideanSpace.single i 1) =
            ∑ r : Fin n, fderiv ℝ F x (EuclideanSpace.single i 1) r •
              EuclideanSpace.single r (1 : ℝ) := by
          ext r0; simp [Pi.single_apply]
        conv_lhs => rw [hv, map_sum]
        simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      simpa [jacobianMatrix_apply, Matrix.mul_apply] using h1.trans h2
    have hcof_comp :
        cofactorNormal f_c x = (jacobianMatrix F x).det • cofactorNormal g_c (F x) := by
      ext k
      rw [PiLp.smul_apply, smul_eq_mul, cofactorNormal_apply, cofactorNormal_apply,
        jacobianMinor_apply, jacobianMinor_apply, hJ_comp]
      have hsub :
          (jacobianMatrix g_c (F x) * jacobianMatrix F x).submatrix k.succAbove id =
            (jacobianMatrix g_c (F x)).submatrix k.succAbove id * jacobianMatrix F x := by
        ext r i; simp [Matrix.mul_apply]
      rw [hsub, Matrix.det_mul]
      ring
    rw [hcof_comp, hxcof_gc, smul_smul, mul_comm (jacobianMatrix F x).det ((-1 : ℝ) ^ n)]
  have hν_eq : canonicalGaussMap f_c =ᶠ[𝓝 x₀] fun x => ε • invGnomonic (N_hc (F x)) := by
    filter_upwards [hcof_fc, hs_sign] with x hxcof ⟨_, hxs⟩
    rw [canonicalGaussMap_def, hxcof, norm_smul, Real.norm_eq_abs, mul_inv, smul_smul,
      mul_assoc, mul_left_comm (|s x|)⁻¹ (‖w (F x)‖)⁻¹ (s x), mul_comm (|s x|)⁻¹ (s x),
      ← div_eq_mul_inv (s x) (|s x|), hxs, ← smul_smul, smul_comm, hw_inv]
  have hNhc_an : AnalyticAt ℝ N_hc y₀ := by
    obtain ⟨V₁, hV₁_nhds, hV₁_an⟩ := h_c_an.exists_mem_nhds_analyticOnNhd
    obtain ⟨U₁, hU₁_sub, hU₁_open, hy₀_U₁⟩ := mem_nhds_iff.mp hV₁_nhds
    have hfd_an : AnalyticAt ℝ (fderiv ℝ h_c) y₀ :=
      ((hV₁_an.mono hU₁_sub).fderiv_of_isOpen hU₁_open) y₀ hy₀_U₁
    refine analyticAt_pi_euclidean fun i => ?_
    have hi_an : AnalyticAt ℝ
        (fun y => fderiv ℝ h_c y (EuclideanSpace.single i 1)) y₀ := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).analyticAt
          (fderiv ℝ h_c y₀)).comp hfd_an
    exact hi_an.neg
  have hinv_an : AnalyticAt ℝ (invGnomonic (n := n)) (N_hc y₀) :=
    analyticOnNhd_invGnomonic (N_hc y₀) trivial
  have hcomp_fd :
      fderiv ℝ (canonicalGaussMap f_c) x₀ =
        ε • ((fderiv ℝ (invGnomonic (n := n)) (N_hc y₀)).comp
          ((fderiv ℝ N_hc y₀).comp (fderiv ℝ F x₀))) := by
    rw [hν_eq.fderiv_eq]
    have hNhc_fd0 : HasFDerivAt N_hc (fderiv ℝ N_hc y₀) (F x₀) :=
      hNhc_an.differentiableAt.hasFDerivAt
    have h1 : HasFDerivAt (fun x => N_hc (F x))
        ((fderiv ℝ N_hc y₀).comp (fderiv ℝ F x₀)) x₀ :=
      hNhc_fd0.comp x₀ hF_an.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun x => invGnomonic (N_hc (F x)))
        ((fderiv ℝ (invGnomonic (n := n)) (N_hc y₀)).comp
          ((fderiv ℝ N_hc y₀).comp (fderiv ℝ F x₀))) x₀ :=
      hinv_an.differentiableAt.hasFDerivAt.comp x₀ h1
    exact (h2.const_smul ε).fderiv
  have hinv_inj : Function.Injective (fderiv ℝ (invGnomonic (n := n)) (N_hc y₀)) := by
    have hmem :
        invGnomonic (N_hc y₀) ∈ {p : EuclideanSpace ℝ (Fin (n + 1)) | p (Fin.last n) ≠ 0} :=
      ((mem_upperHemisphere_iff _).mp (invGnomonic_mem_upperHemisphere (N_hc y₀))).2.ne'
    have hgn_an : AnalyticAt ℝ (gnomonicProj (n := n)) (invGnomonic (N_hc y₀)) :=
      analyticOnNhd_gnomonicProj _ hmem
    have hleft :
        (fderiv ℝ (gnomonicProj (n := n)) (invGnomonic (N_hc y₀))).comp
          (fderiv ℝ (invGnomonic (n := n)) (N_hc y₀)) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      have hid : (gnomonicProj (n := n) ∘ invGnomonic (n := n)) = fun y => y :=
        funext gnomonicProj_invGnomonic
      have hfd := (hgn_an.differentiableAt.hasFDerivAt.comp (N_hc y₀)
        hinv_an.differentiableAt.hasFDerivAt).fderiv
      rw [hid, fderiv_fun_id] at hfd
      exact hfd.symm
    intro v₁ v₂ heq
    have := congr_arg (fderiv ℝ (gnomonicProj (n := n)) (invGnomonic (N_hc y₀))) heq
    simpa [← ContinuousLinearMap.comp_apply, hleft] using this
  have hF_surj : Function.Surjective (fderiv ℝ F x₀) :=
    (fderiv ℝ F x₀).toLinearMap.injective_iff_surjective.mp hinj
  have hinj_ν_iff :
      Function.Injective (fderiv ℝ (canonicalGaussMap f_c) x₀) ↔
        Function.Injective (fderiv ℝ N_hc y₀) := by
    rw [hcomp_fd]
    constructor
    · intro h v₁ v₂ heq
      obtain ⟨u₁, rfl⟩ := hF_surj v₁
      obtain ⟨u₂, rfl⟩ := hF_surj v₂
      have hu : u₁ = u₂ := h (by simp [ContinuousLinearMap.comp_apply, smul_apply, heq])
      exact congr_arg (fderiv ℝ F x₀) hu
    · intro h v₁ v₂ heq
      have h1 : ((fderiv ℝ (invGnomonic (n := n)) (N_hc y₀)).comp
          ((fderiv ℝ N_hc y₀).comp (fderiv ℝ F x₀))) v₁ =
          ((fderiv ℝ (invGnomonic (n := n)) (N_hc y₀)).comp
          ((fderiv ℝ N_hc y₀).comp (fderiv ℝ F x₀))) v₂ :=
        smul_right_injective _ hε_ne heq
      exact hinj (h (hinv_inj h1))
  have hh_c_eq :
      h_c =ᶠ[𝓝 y₀]
        fun y =>
          tildeHeight f x₀ c (y - y₀) + baseHeight f x₀ 0 +
            fderiv ℝ (baseHeight f x₀) 0 (y - y₀) := by
    filter_upwards [hFG_ev] with y hyFG
    have hf_cast : ∀ i : Fin n, f (G y) i.castSucc = y i := fun i => by
      rw [← projInit_apply (f (G y)) i]
      change F (G y) i = y i
      dsimp only [F, G]
      rw [hyFG]
    have hf_x₀ : ∀ i : Fin n, f x₀ i.castSucc = y₀ i := fun i =>
      (projInit_apply (f x₀) i).symm
    have hbase : baseHeight f x₀ (y - y₀) = f (G y) (Fin.last n) := by
      rw [baseHeight_def, sub_add_cancel]
    have hsum :
        ∑ i : Fin n, c i * (f (G y) i.castSucc - f x₀ i.castSucc) ^ 2 =
          ∑ i : Fin n, c i * ((y - y₀) i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hf_cast i, hf_x₀ i, PiLp.sub_apply]
    simp only [h_c, f_c, quadPerturb_apply_last, hsum, tildeHeight_def, hbase]
    ring
  have hb_an0 : AnalyticAt ℝ (baseHeight f x₀) 0 := analyticAt_baseHeight_zero (hf x₀ hx₀) hinj
  have hth_ev_an :
      ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), AnalyticAt ℝ (tildeHeight f x₀ c) z := by
    have hquad_an : AnalyticOnNhd ℝ
        (fun z : EuclideanSpace ℝ (Fin n) => (1 / 2 : ℝ) * ∑ i : Fin n, c i * (z i) ^ 2)
        Set.univ := by
      refine analyticOnNhd_const.mul (analyticOnNhd_finset_sum Finset.univ _ fun i _ => ?_)
      refine analyticOnNhd_const.mul ?_
      intro z _
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt z).pow 2
    have hlin_an : AnalyticOnNhd ℝ (fun z => fderiv ℝ (baseHeight f x₀) 0 z) Set.univ :=
      (fderiv ℝ (baseHeight f x₀) 0).analyticOnNhd Set.univ
    filter_upwards [hb_an0.eventually_analyticAt] with z hz
    have heq : tildeHeight f x₀ c = fun u =>
        baseHeight f x₀ u - baseHeight f x₀ 0 - fderiv ℝ (baseHeight f x₀) 0 u +
          (1 / 2 : ℝ) * ∑ i : Fin n, c i * (u i) ^ 2 :=
      funext (tildeHeight_def f x₀ c)
    rw [heq]
    exact ((hz.sub analyticAt_const).sub (hlin_an z trivial)).add (hquad_an z trivial)
  let v₀ : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm fun i =>
      -(fderiv ℝ (baseHeight f x₀) 0 (EuclideanSpace.single i 1))
  have hNhc_eq :
      N_hc =ᶠ[𝓝 y₀] fun y => tildeNormalProj f x₀ c (y - y₀) + v₀ := by
    have hshift_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) => y - y₀) y₀ :=
      continuousAt_id.sub continuousAt_const
    have hth_at : ∀ᶠ z in 𝓝 (y₀ - y₀), AnalyticAt ℝ (tildeHeight f x₀ c) z := by
      rw [sub_self]
      exact hth_ev_an
    have hth_y : ∀ᶠ y in 𝓝 y₀, AnalyticAt ℝ (tildeHeight f x₀ c) (y - y₀) :=
      hshift_cont.eventually hth_at
    filter_upwards [hh_c_eq.eventually_nhds, hth_y] with y hy_eq hy_an
    have hfd_shift : HasFDerivAt (fun z => tildeHeight f x₀ c (z - y₀))
        ((fderiv ℝ (tildeHeight f x₀ c) (y - y₀)).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
      hy_an.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_sub_const y₀)
    have hfd_c0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) => baseHeight f x₀ 0)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y :=
      hasFDerivAt_const _ y
    have hfd_lin : HasFDerivAt (fun z => fderiv ℝ (baseHeight f x₀) 0 (z - y₀))
        ((fderiv ℝ (baseHeight f x₀) 0).comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
      (fderiv ℝ (baseHeight f x₀) 0).hasFDerivAt.comp y (hasFDerivAt_sub_const y₀)
    have hy_eq' : ((fun z => tildeHeight f x₀ c (z - y₀)) +
        (fun _ => baseHeight f x₀ 0) +
        fun z => fderiv ℝ (baseHeight f x₀) 0 (z - y₀)) =ᶠ[𝓝 y] h_c :=
      hy_eq.mono fun z hz => hz.symm
    have hfd_all := ((hfd_shift.add hfd_c0).add hfd_lin).congr_of_eventuallyEq hy_eq'.symm
    ext i
    simp only [N_hc, hfd_all.fderiv, add_apply, ContinuousLinearMap.comp_id, add_zero,
      tildeNormalProj_apply, v₀, PiLp.add_apply]
    change -(fderiv ℝ (tildeHeight f x₀ c) (y - y₀) (EuclideanSpace.single i 1) +
        fderiv ℝ (baseHeight f x₀) 0 (EuclideanSpace.single i 1)) =
      -(fderiv ℝ (tildeHeight f x₀ c) (y - y₀) (EuclideanSpace.single i 1)) +
        -(fderiv ℝ (baseHeight f x₀) 0 (EuclideanSpace.single i 1))
    ring
  have hNhc_fd : fderiv ℝ N_hc y₀ = fderiv ℝ (tildeNormalProj f x₀ c) 0 := by
    rw [hNhc_eq.fderiv_eq]
    have htn_an0 := (tildeNormalProj_eventuallyEq_and_analyticAt (hf x₀ hx₀) hinj c).2
    have htn_fd : HasFDerivAt (tildeNormalProj f x₀ c)
        (fderiv ℝ (tildeNormalProj f x₀ c) 0) (y₀ - y₀) := by
      rw [sub_self]
      exact htn_an0.differentiableAt.hasFDerivAt
    have hcomp := htn_fd.comp (f := fun y => y - y₀) y₀ (hasFDerivAt_sub_const y₀)
    have hadd := hcomp.add (hasFDerivAt_const v₀ y₀)
    have heq_fn : (fun y => tildeNormalProj f x₀ c (y - y₀) + v₀) =
        (tildeNormalProj f x₀ c ∘ fun y => y - y₀) + fun _ => v₀ := rfl
    rw [heq_fn, hadd.fderiv]
    simp
  rw [hinj_ν_iff, hNhc_fd, injective_fderiv_iff_det_ne_zero, psiPRF_def]

end GlobalDetEquivalence

section Lemma42AndTheorems2And3

variable {n : ℕ}

/-- Sequential form of **Lemma 4.2** (`_23022026_recovery.tex:1083-1086, 1385-1918`): every
mapping `f ∈ RM(U_n, ℝ^{n+1})` on an arbitrary (possibly disconnected) open subset `U_n ⊆ ℝ^n` is
the weak Whitney `C^∞` limit of a sequence of pseudo regular frontals in `PRF(U_n, ℝ^{n+1})`. -/
theorem exists_seq_prf_tendsto_of_mem_regularMapSet
    (U : Opens (EuclideanSpace ℝ (Fin n))) {f : SmoothMapSpace U}
    (hf : f ∈ regularMapSet U) :
    ∃ g : ℕ → SmoothMapSpace U,
      (∀ l, g l ∈ pseudoRegularFrontalSet U) ∧ Tendsto g atTop (𝓝 f) := by
  classical
  rw [mem_regularMapSet_iff] at hf
  rcases hf with ⟨hf_an, hreg_dense⟩
  have hf_ex_comp : ∀ W : Set (EuclideanSpace ℝ (Fin n)),
      (∃ x ∈ (U : Set _), W = connectedComponentIn (U : Set _) x) →
        ∃ (x₀ : EuclideanSpace ℝ (Fin n)) (k : Fin (n + 1)),
          x₀ ∈ W ∧ jacobianMinor (extZero U f) k x₀ ≠ 0 := by
    rintro W ⟨x, hxU, rfl⟩
    have hW_open : IsOpen (connectedComponentIn (U : Set _) x) := U.isOpen.connectedComponentIn
    have hxW : x ∈ connectedComponentIn (U : Set _) x := mem_connectedComponentIn hxU
    obtain ⟨x₀, hx₀W, hx₀_reg⟩ :=
      mem_closure_iff.mp (hreg_dense hxU) (connectedComponentIn (U : Set _) x) hW_open hxW
    have hx₀U : x₀ ∈ (U : Set _) := connectedComponentIn_subset _ _ hx₀W
    have hphi_ne : phiMap (extZero U f) x₀ ≠ 0 :=
      (mem_regularSet_iff_phiMap_ne_zero hx₀U).mp hx₀_reg
    have hk_ex : ∃ k : Fin (n + 1), jacobianMinor (extZero U f) k x₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hphi_ne
      rw [phiMap_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [hnone k, zero_pow two_ne_zero]
    obtain ⟨k, hk⟩ := hk_ex
    exact ⟨x₀, k, hx₀W, hk⟩
  let xW (W : Set (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
    if h : ∃ x ∈ (U : Set _), W = connectedComponentIn (U : Set _) x then
      (hf_ex_comp W h).choose
    else 0
  let kW (W : Set (EuclideanSpace ℝ (Fin n))) : Fin (n + 1) :=
    if h : ∃ x ∈ (U : Set _), W = connectedComponentIn (U : Set _) x then
      (hf_ex_comp W h).choose_spec.choose
    else 0
  have hxW_spec : ∀ {W : Set (EuclideanSpace ℝ (Fin n))}
      (h : ∃ x ∈ (U : Set _), W = connectedComponentIn (U : Set _) x),
      xW W ∈ W ∧ jacobianMinor (extZero U f) (kW W) (xW W) ≠ 0 := by
    intro W h
    dsimp only [xW, kW]
    split_ifs
    exact (hf_ex_comp W h).choose_spec.choose_spec
  let fW (W : Set (EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun z => coordSwap (kW W) (extZero U f z)
  have hfW_an : ∀ W, AnalyticOnNhd ℝ (fW W) (U : Set _) := by
    intro W z hz
    have hL : AnalyticOnNhd ℝ (fun v => coordSwap (kW W) v) Set.univ :=
      (coordSwap (kW W)).toContinuousLinearEquiv.toContinuousLinearMap.analyticOnNhd Set.univ
    exact (hL _ trivial).comp (hf_an z hz)
  have hfW_inj : ∀ {W : Set (EuclideanSpace ℝ (Fin n))}
      (h : ∃ x ∈ (U : Set _), W = connectedComponentIn (U : Set _) x),
      Function.Injective (fderiv ℝ (fun z => projInit (fW W z)) (xW W)) :=
    fun h => injective_fderiv_projInit_coordSwap (hxW_spec h).2
  have hcW_ex : ∀ (W : Set (EuclideanSpace ℝ (Fin n))) (l : ℕ),
      ∃ c : Fin n → ℝ,
        (∀ i : Fin n, |c i| < 1 / ((l : ℝ) + 1)) ∧
          ((∃ x ∈ (U : Set _), W = connectedComponentIn (U : Set _) x) →
            psiPRF (fW W) (xW W) c ≠ 0) := by
    intro W l
    by_cases h : ∃ x ∈ (U : Set _), W = connectedComponentIn (U : Set _) x
    · have hx₀W := (hxW_spec h).1
      have hx₀U : xW W ∈ (U : Set _) := by
        rcases h with ⟨x, _, rfl⟩
        exact connectedComponentIn_subset _ _ hx₀W
      have hsub := sublemma4_3_closed_and_measure_zero (hfW_an W (xW W) hx₀U) (hfW_inj h)
      let r : ℝ := 1 / ((l : ℝ) + 1)
      have hr : 0 < r := by positivity
      let Box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Metric.ball (0 : ℝ) r
      have hBox_open : IsOpen Box :=
        isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
      have hBox_ne : Box.Nonempty := ⟨0, fun _ _ => Metric.mem_ball_self hr⟩
      have hBox_pos : 0 < MeasureTheory.volume Box := hBox_open.measure_pos _ hBox_ne
      have hnot_sub : ¬ (Box ⊆ {c : Fin n → ℝ | psiPRF (fW W) (xW W) c = 0}) := by
        intro hsub_box
        have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub_box
        rw [hsub.2, nonpos_iff_eq_zero] at hle
        exact hBox_pos.ne' hle
      obtain ⟨c, hc_box, hc_good⟩ := Set.not_subset.mp hnot_sub
      refine ⟨c, fun i => ?_, fun _ => hc_good⟩
      simpa [Box, r, Real.dist_eq] using hc_box i (Set.mem_univ i)
    · exact ⟨0, fun i => by simp only [Pi.zero_apply, abs_zero, one_div, inv_pos]; positivity,
        fun h' => absurd h' h⟩
  let cW (W : Set (EuclideanSpace ℝ (Fin n))) (l : ℕ) : Fin n → ℝ :=
    (hcW_ex W l).choose
  have hcW_bound : ∀ W l i, |cW W l i| < 1 / ((l : ℝ) + 1) :=
    fun W l i => (hcW_ex W l).choose_spec.1 i
  have hcW_good : ∀ {W : Set (EuclideanSpace ℝ (Fin n))}
      (h : ∃ x ∈ (U : Set _), W = connectedComponentIn (U : Set _) x) (l : ℕ),
      psiPRF (fW W) (xW W) (cW W l) ≠ 0 :=
    fun h l => (hcW_ex _ l).choose_spec.2 h
  let basisW (W : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n)
      (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
    ((1 / 2 : ℝ) * (fW W z i.castSucc - fW W (xW W) i.castSucc) ^ 2) •
      EuclideanSpace.single (kW W) (1 : ℝ)
  have hbasisW_an : ∀ W i, AnalyticOnNhd ℝ (basisW W i) (U : Set _) := by
    intro W i
    exact (analyticOnNhd_const.mul
      (((analyticOnNhd_coord (hfW_an W) i.castSucc).sub analyticOnNhd_const).pow 2)).smul
      analyticOnNhd_const
  let pertW (W : Set (EuclideanSpace ℝ (Fin n))) (l : ℕ)
      (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
    coordSwap (kW W) (quadPerturb (fW W) (xW W) (cW W l) z)
  have hpertW_eq : ∀ W l z,
      pertW W l z = extZero U f z + ∑ i : Fin n, cW W l i • basisW W i z := by
    intro W l z
    have hsingle : coordSwap (kW W) (EuclideanSpace.single (Fin.last n) (1 : ℝ)) =
        EuclideanSpace.single (kW W) (1 : ℝ) := by
      ext j
      simp [PiLp.single_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2 h2 <;> simp_all
    have hsum :
        ((1 / 2 : ℝ) * ∑ i : Fin n,
            cW W l i * (fW W z i.castSucc - fW W (xW W) i.castSucc) ^ 2) •
          EuclideanSpace.single (kW W) (1 : ℝ) =
        ∑ i : Fin n, cW W l i • basisW W i z := by
      ext j
      rw [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, WithLp.ofLp_sum]
      simp only [Finset.sum_apply, PiLp.smul_apply, basisW, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    dsimp only [pertW]
    rw [quadPerturb_def, map_add, map_smul, hsingle]
    dsimp only [fW]
    rw [coordSwap_coordSwap, hsum]
  let g_fn (l : ℕ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
    pertW (connectedComponentIn (U : Set _) z) l z
  have hg_fn_eqOn : ∀ {x : EuclideanSpace ℝ (Fin n)} (l : ℕ),
      EqOn (g_fn l) (pertW (connectedComponentIn (U : Set _) x) l)
        (connectedComponentIn (U : Set _) x) := by
    intro x l z hz
    dsimp [g_fn]
    rw [← connectedComponentIn_eq hz]
  have hg_fn_an : ∀ l : ℕ, AnalyticOnNhd ℝ (g_fn l) (U : Set _) := by
    intro l z hzU
    let W := connectedComponentIn (U : Set _) z
    have hW_open : IsOpen W := U.isOpen.connectedComponentIn
    have hpert_an : AnalyticOnNhd ℝ (pertW W l) (U : Set _) := by
      intro y hyU
      have hL : AnalyticOnNhd ℝ (fun v => coordSwap (kW W) v) Set.univ :=
        (coordSwap (kW W)).toContinuousLinearEquiv.toContinuousLinearMap.analyticOnNhd Set.univ
      exact (hL _ trivial).comp (analyticOnNhd_quadPerturb (hfW_an W) (xW W) (cW W l) y hyU)
    have hev : pertW W l =ᶠ[𝓝 z] g_fn l :=
      eventually_of_mem (hW_open.mem_nhds (mem_connectedComponentIn hzU))
        (hg_fn_eqOn l).symm
    exact (hpert_an z hzU).congr hev
  let g : ℕ → SmoothMapSpace U := fun l => smoothMapOfAnalyticOnNhd U (g_fn l) (hg_fn_an l)
  refine ⟨g, ?_, ?_⟩
  · intro l
    rw [mem_pseudoRegularFrontalSet_iff]
    have hg_an_ext : AnalyticOnNhd ℝ (extZero U (g l)) (U : Set _) :=
      mem_analyticMapSet_iff.mp
        (smoothMapOfAnalyticOnNhd_mem_analyticMapSet U (g_fn l) (hg_fn_an l))
    refine isPseudoRegularFrontal_of_forall_connectedComponent U.isOpen hg_an_ext fun x hxU => ?_
    let W := connectedComponentIn (U : Set _) x
    have hW_open : IsOpen W := U.isOpen.connectedComponentIn
    have hW_conn : IsPreconnected W := isPreconnected_connectedComponentIn
    have hW_sub : W ⊆ (U : Set _) := connectedComponentIn_subset _ _
    have hW_ex : ∃ y ∈ (U : Set _), W = connectedComponentIn (U : Set _) y := ⟨x, hxU, rfl⟩
    have hx₀W : xW W ∈ W := (hxW_spec hW_ex).1
    have hdet := gaussRegDet_quadPerturb_ne_zero_iff hW_open ((hfW_an W).mono hW_sub)
      hx₀W (hfW_inj hW_ex) (cW W l)
    have hprf_q : IsPseudoRegularFrontal W (quadPerturb (fW W) (xW W) (cW W l)) :=
      isPseudoRegularFrontal_iff.mpr
        ⟨canonicalGaussMap _, isPseudoRegularFrontalWith_of_gaussRegDet_ne_zero hW_open hW_conn
          ((analyticOnNhd_quadPerturb (hfW_an W) (xW W) (cW W l)).mono hW_sub)
          hdet.1 (hdet.2.mpr (hcW_good hW_ex l))⟩
    have hprf_pert : IsPseudoRegularFrontal W (pertW W l) :=
      isPseudoRegularFrontal_comp_linearIsometryEquiv (coordSwap (kW W)) hprf_q
    have heq_ext : EqOn (pertW W l) (extZero U (g l)) W := fun z hz => by
      rw [extZero_smoothMapOfAnalyticOnNhd_eqOn U (g_fn l) (hg_fn_an l) (hW_sub hz)]
      exact (hg_fn_eqOn l hz).symm
    rcases isPseudoRegularFrontal_iff.mp hprf_pert with ⟨ν, hprfW⟩
    rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff] at hprfW
    rcases hprfW with ⟨_, hreg_denseW, ⟨hν_anW, hν_normW, hν_orthW⟩, hν_denseW⟩
    have hreg_eq : regularSet W (extZero U (g l)) = regularSet W (pertW W l) := by
      ext z
      simp only [mem_regularSet_iff]
      refine and_congr_right fun hz => ?_
      have hev : extZero U (g l) =ᶠ[𝓝 z] pertW W l :=
        eventually_of_mem (hW_open.mem_nhds hz) heq_ext.symm
      rw [hev.fderiv_eq]
    rw [isPseudoRegularFrontal_iff]
    refine ⟨ν, ?_⟩
    rw [isPseudoRegularFrontalWith_iff, isGaussMap_iff, hreg_eq]
    refine ⟨hg_an_ext.mono hW_sub, hreg_denseW, ⟨hν_anW, hν_normW, fun z hz v => ?_⟩, hν_denseW⟩
    have hzW : z ∈ W := regularSet_subset hz
    have hev : extZero U (g l) =ᶠ[𝓝 z] pertW W l :=
      eventually_of_mem (hW_open.mem_nhds hzW) heq_ext.symm
    rw [hev.fderiv_eq]
    exact hν_orthW z hz v
  · refine tendsto_smoothMapSpace_of_iteratedFDeriv fun m K hK_cpt hK_sub => ?_
    have hm_le : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
    have hcover : K ⊆ ⋃ x ∈ K, connectedComponentIn (U : Set _) x := fun x hxK =>
      Set.mem_biUnion hxK (mem_connectedComponentIn (hK_sub hxK))
    obtain ⟨s, hs_sub, hs_fin, hs_cover⟩ := hK_cpt.elim_finite_subcover_image
      (fun x _ => U.isOpen.connectedComponentIn) hcover
    let sFin : Finset (EuclideanSpace ℝ (Fin n)) := hs_fin.toFinset
    have hM : ∀ x : EuclideanSpace ℝ (Fin n), ∀ i : Fin n, ∃ M : ℝ, 0 ≤ M ∧
        ∀ z ∈ K,
          ‖iteratedFDeriv ℝ m (basisW (connectedComponentIn (U : Set _) x) i) z‖ ≤ M := by
      intro x i
      let W := connectedComponentIn (U : Set _) x
      have hcd : ContDiffOn ℝ (∞ : ℕ∞ω) (basisW W i) (U : Set _) :=
        (hbasisW_an W i).contDiffOn U.isOpen.uniqueDiffOn
      have hcont : ContinuousOn (fun z => iteratedFDeriv ℝ m (basisW W i) z) (U : Set _) :=
        (hcd.continuousOn_iteratedFDerivWithin hm_le U.isOpen.uniqueDiffOn).congr
          fun z hz => (iteratedFDerivWithin_of_isOpen m U.isOpen hz).symm
      obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn (hcont.mono hK_sub)
      exact ⟨max M₀ 0, le_max_right _ _, fun z hz => (hM₀ z hz).trans (le_max_left _ _)⟩
    choose M hM_nonneg hM_bound using hM
    let C_K : ℝ := ∑ x ∈ sFin, ∑ i : Fin n, M x i
    have hC_K_nn : 0 ≤ C_K :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => hM_nonneg x i
    have hrate : Tendsto (fun l : ℕ => (1 / ((l : ℝ) + 1)) * C_K) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C_K
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hrate.eventually (Metric.ball_mem_nhds 0 hε)] with l hl z hzK
    have hzU : z ∈ (U : Set _) := hK_sub hzK
    obtain ⟨x, hxs, hzW⟩ := Set.mem_iUnion₂.mp (hs_cover hzK)
    have hxsFin : x ∈ sFin := hs_fin.mem_toFinset.mpr hxs
    let W := connectedComponentIn (U : Set _) x
    have hW_open : IsOpen W := U.isOpen.connectedComponentIn
    have hev_g : extZero U (g l) =ᶠ[𝓝 z] pertW W l := by
      refine eventually_of_mem (hW_open.mem_nhds hzW) fun y hyW => ?_
      rw [extZero_smoothMapOfAnalyticOnNhd_eqOn U (g_fn l) (hg_fn_an l)
        (connectedComponentIn_subset _ _ hyW)]
      exact hg_fn_eqOn l hyW
    have hderiv_eq :
        iteratedFDeriv ℝ m (extZero U (g l)) z = iteratedFDeriv ℝ m (pertW W l) z :=
      (hev_g.iteratedFDeriv ℝ m).eq_of_nhds
    have hf_cd : ContDiffAt ℝ m (extZero U f) z :=
      ((hf_an.contDiffOn U.isOpen.uniqueDiffOn).contDiffAt (U.isOpen.mem_nhds hzU)).of_le hm_le
    have hb_cd : ∀ i : Fin n, ContDiffAt ℝ m (basisW W i) z := fun i =>
      (((hbasisW_an W i).contDiffOn U.isOpen.uniqueDiffOn).contDiffAt
        (U.isOpen.mem_nhds hzU)).of_le hm_le
    have hsum_cd : ∀ t : Finset (Fin n),
        ContDiffAt ℝ m (fun y => ∑ i ∈ t, cW W l i • basisW W i y) z := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using contDiffAt_const
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hb_cd a).const_smul (cW W l a)).add ih
    have hsum_deriv : ∀ t : Finset (Fin n),
        iteratedFDeriv ℝ m (fun y => ∑ i ∈ t, cW W l i • basisW W i y) z =
          ∑ i ∈ t, cW W l i • iteratedFDeriv ℝ m (basisW W i) z := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        have heq_t : (fun y => ∑ i ∈ insert a t, cW W l i • basisW W i y) =
            (fun y => cW W l a • basisW W a y) + (fun y => ∑ i ∈ t, cW W l i • basisW W i y) :=
          funext fun y => Finset.sum_insert ha
        rw [heq_t, iteratedFDeriv_add_apply ((hb_cd a).const_smul (cW W l a)) (hsum_cd t),
          iteratedFDeriv_const_smul_apply' (hb_cd a), ih, Finset.sum_insert ha]
    have hpert_eq_fn : pertW W l =
        extZero U f + fun y => ∑ i : Fin n, cW W l i • basisW W i y :=
      funext (hpertW_eq W l)
    have hpert_deriv :
        iteratedFDeriv ℝ m (pertW W l) z =
          iteratedFDeriv ℝ m (extZero U f) z +
            ∑ i : Fin n, cW W l i • iteratedFDeriv ℝ m (basisW W i) z := by
      rw [hpert_eq_fn, iteratedFDeriv_add_apply hf_cd (hsum_cd Finset.univ),
        hsum_deriv Finset.univ]
    have hdist :
        dist (iteratedFDeriv ℝ m (extZero U f) z) (iteratedFDeriv ℝ m (extZero U (g l)) z) ≤
          (1 / ((l : ℝ) + 1)) * C_K := by
      rw [hderiv_eq, hpert_deriv, dist_eq_norm, sub_add_cancel_left, norm_neg]
      calc
        ‖∑ i : Fin n, cW W l i • iteratedFDeriv ℝ m (basisW W i) z‖
            ≤ ∑ i : Fin n, ‖cW W l i • iteratedFDeriv ℝ m (basisW W i) z‖ := norm_sum_le _ _
        _ = ∑ i : Fin n, |cW W l i| * ‖iteratedFDeriv ℝ m (basisW W i) z‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin n, (1 / ((l : ℝ) + 1)) * M x i :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul (hcW_bound W l i).le (hM_bound x i z hzK) (norm_nonneg _)
                (by positivity)
        _ = (1 / ((l : ℝ) + 1)) * ∑ i : Fin n, M x i := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / ((l : ℝ) + 1)) * C_K := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.single_le_sum (fun x' _ => Finset.sum_nonneg fun i _ => hM_nonneg x' i)
              hxsFin
    have hlt : (1 / ((l : ℝ) + 1)) * C_K < ε := by
      simpa [Real.dist_eq, abs_of_nonneg hC_K_nn,
        abs_of_pos (by positivity : (0 : ℝ) < (l : ℝ) + 1)] using hl
    exact hdist.trans_lt hlt

/-- **Lemma 4.2** (`_23022026_recovery.tex:1083-1086`): `PRF(U_n, ℝ^{n+1})` is dense in
`RM(U_n, ℝ^{n+1})` with respect to the weak Whitney `C^∞` topology. -/
theorem lemma4_2_prf_dense_in_rm (U : Opens (EuclideanSpace ℝ (Fin n))) :
    regularMapSet U ⊆ closure (pseudoRegularFrontalSet U) := by
  intro f hf
  obtain ⟨g, hg_mem, hg_tend⟩ := exists_seq_prf_tendsto_of_mem_regularMapSet U hf
  exact mem_closure_of_tendsto hg_tend (Filter.Eventually.of_forall hg_mem)

/-- **Theorem 2(2)** (`_23022026_recovery.tex:789-790`): `PRF(U_n, ℝ^{n+1})` is dense in
`A(U_n, ℝ^{n+1})` with respect to the weak Whitney `C^∞` topology. -/
theorem theorem2_part2_prf_dense_in_analytic (U : Opens (EuclideanSpace ℝ (Fin n))) :
    analyticMapSet U ⊆ closure (pseudoRegularFrontalSet U) := by
  have h1 := lemma4_1_regularMapSet_dense U
  have h2 := closure_mono (lemma4_2_prf_dense_in_rm U)
  rw [closure_closure] at h2
  exact h1.trans h2

/-- Sequential form of **Theorem 2(2)**: every real-analytic mapping `f ∈ A(U_n, ℝ^{n+1})` is
the weak Whitney `C^∞` limit of a sequence of pseudo regular frontals in `PRF(U_n, ℝ^{n+1})`. -/
theorem exists_seq_prf_tendsto_of_mem_analyticMapSet
    (U : Opens (EuclideanSpace ℝ (Fin n))) {f : SmoothMapSpace U}
    (hf : f ∈ analyticMapSet U) :
    ∃ g : ℕ → SmoothMapSpace U,
      (∀ l, g l ∈ pseudoRegularFrontalSet U) ∧ Tendsto g atTop (𝓝 f) := by
  have : LocallyCompactSpace U := by
    simpa only [← SetLike.coe_sort_coe] using U.isOpen.locallyCompactSpace
  have : SigmaCompactSpace U := inferInstance
  have : MetrizableSpace (SmoothMapSpace U) :=
    ContMDiffMap.metrizableSpace_openWeakWhitney
      (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin (n + 1))) (n := (∞ : ℕ∞ω)) U
  exact mem_closure_iff_seq_limit.mp (theorem2_part2_prf_dense_in_analytic U hf)

end Lemma42AndTheorems2And3

end Papers.arxiv_2602_19924

end
end
