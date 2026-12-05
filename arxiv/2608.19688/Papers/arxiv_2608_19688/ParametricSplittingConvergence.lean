module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.LagrangeDAlembertFlow
public import Papers.arxiv_2608_19688.LieTrotterSplitting
public import Papers.arxiv_2608_19688.OneStepErrorBounds
public import Papers.arxiv_2608_19688.ParametricLieTrotterSplitting

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Parametric Splitting Symplecticity, Consistency, Stability, and $C^r(K)$ Convergence

Fiberwise symplecticity of the parametric symplectic Euler step `paramSymplecticEulerStep`, local
$O(\Delta t^2)$ $C^r(S)$ consistency against `paramLagrangeDAlembertFlow` and $1 + L_S \Delta t$
Jacobian stability for both `paramGeneralLdeStep` and `paramLieTrotterStep`, and global
$O(\Delta t)$ $C^r(K)$ convergence on compact subsets `K ⊆ PhaseSpace n × I`.

## Main declarations

- **Fiberwise symplecticity**: `exists_isOpen_symplectic_paramSymplecticEulerStep`.
- **Parametric general LDE consistency, stability, and convergence**:
  `exists_crNormOn_paramGeneralLdeStep_consistency_stability`,
  `exists_crNormOn_paramGeneralLdeStep_convergence`.
- **Parametric Lie-Trotter consistency, stability, and convergence**:
  `exists_crNormOn_paramLieTrotterStep_consistency_stability`,
  `exists_crNormOn_paramLieTrotterStep_convergence`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- Section 4.3 (`\label{sec: Universal approximation theorem for PGFHNNs}`, parametric splitting
  convergence and symplecticity analogous to Section 2.4 Remark and Eq. 3.10):
  `exists_isOpen_symplectic_paramSymplecticEulerStep`,
  `exists_crNormOn_paramGeneralLdeStep_consistency_stability`,
  `exists_crNormOn_paramGeneralLdeStep_convergence`,
  `exists_crNormOn_paramLieTrotterStep_consistency_stability`,
  `exists_crNormOn_paramLieTrotterStep_convergence`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff Topology Pointwise

namespace Papers.arxiv_2608_19688

/-! ### 1. Private Seminorm and Derivative Helper Lemmas -/

section Helpers

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {x : E}
    (hev : f₁ =ᶠ[𝓝 x] f₂) (l : ℕ) : iteratedFDeriv ℝ l f₁ x = iteratedFDeriv ℝ l f₂ x := by
  rw [← iteratedFDerivWithin_univ,
    (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.self_of_nhds l,
    iteratedFDerivWithin_univ]

private lemma crNormOn_clm_comp_left_le_of_eqOn {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {r : ℕ} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {L : F →L[ℝ] G} (hL : ‖L‖ ≤ 1) {q : E → F} (hq : ContDiffOn ℝ (r : ℕ∞) q U)
    {p : E → G} (hp : Set.EqOn p (⇑L ∘ q) U) :
    crNormOn r K p ≤ crNormOn r K q := by
  have hp_sm : ContDiffOn ℝ (r : ℕ∞) p U := (L.contDiff.comp_contDiffOn hq).congr hp
  rw [crNormOn_le_iff hK (fun m hm ↦ contOn_norm_iteratedFDeriv_open hU hKU hp_sm hm)
    (crNormOn_nonneg r K q)]
  intro m hm x hx
  have hev : p =ᶠ[𝓝 x] ⇑L ∘ q := Filter.eventuallyEq_of_mem (hU.mem_nhds (hKU hx)) hp
  rw [iteratedFDeriv_eq_of_eventuallyEq hev m,
    L.iteratedFDeriv_comp_left (hq.contDiffAt (hU.mem_nhds (hKU hx))) (by exact_mod_cast hm)]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul hL (norm_iteratedFDeriv_le_crNormOn hK hU hKU hq hm hx)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private lemma crNormOn_const_smul_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (c : ℝ) {h : E → F} (hh : ContDiffOn ℝ (r : ℕ∞) h U) :
    crNormOn r K (fun x ↦ c • h x) ≤ |c| * crNormOn r K h := by
  rw [crNormOn_le_iff hK (fun _ hm ↦ contOn_norm_iteratedFDeriv_open hU hKU (hh.const_smul c) hm)
    (mul_nonneg (abs_nonneg c) (crNormOn_nonneg r K h))]
  intro m hm x hx
  have hat : ContDiffAt ℝ (m : ℕ∞) h x :=
    (hh.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast hm)
  change ‖iteratedFDeriv ℝ m (c • h) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hat, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_crNormOn hK hU hKU hh hm hx)
    (abs_nonneg c)

private lemma slice_iteratedFDeriv_eq_pull_left {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {T : ℝ} (hT : 0 < T)
    {V : Set X} (hV : IsOpen V) {Ψ : X × ℝ → F}
    (hΨ : ContDiffOn ℝ (k : ℕ∞) Ψ (V ×ˢ Set.Icc 0 T)) {j : ℕ} (hj : j ≤ k)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {x : X} (hx : x ∈ V) :
    let ι₁ : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ X ℝ
    let pull : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X × ℝ) F →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) F :=
      ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ ι₁
    iteratedFDeriv ℝ j (fun y : X ↦ Ψ (y, t)) x =
      pull (iteratedFDerivWithin ℝ j Ψ (V ×ˢ Set.Icc 0 T) (x, t)) := by
  intro ι₁ pull
  let S_box : Set (X × ℝ) := V ×ˢ Set.Icc 0 T
  let a : X × ℝ := (0, t)
  have hpre_V : (⇑ι₁) ⁻¹' ((-a) +ᵥ S_box) = V := by
    ext y; simp [ι₁, a, S_box, Set.mem_vadd_set_iff_neg_vadd_mem, ht]
  have hvadd_eq : (-a) +ᵥ S_box = V ×ˢ Set.Icc (-t) (T - t) := by
    ext q; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, S_box, a,
      Prod.fst_add, Prod.snd_add, zero_add, Set.mem_prod, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  have hap : a + ι₁ x = (x, t) := by ext <;> simp [a, ι₁]
  have hshift_cont : ContDiffOn ℝ (k : ℕ∞) (fun q : X × ℝ ↦ Ψ (a + q)) ((-a) +ᵥ S_box) :=
    hΨ.comp (contDiff_const.add contDiff_id).contDiffOn fun q hq ↦ by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hq; exact hq
  have hclm := ContinuousLinearMap.iteratedFDerivWithin_comp_right ι₁ hshift_cont
    (hvadd_eq ▸ _root_.UniqueDiffOn.prod hV.uniqueDiffOn
      (uniqueDiffOn_Icc (by linarith : -t < T - t)))
    (by rw [hpre_V]; exact hV.uniqueDiffOn)
    (x := x)
    (by rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, hap]; exact ⟨hx, ht⟩)
    (i := j) (by exact_mod_cast hj)
  have hcomp_eq : ((fun q : X × ℝ ↦ Ψ (a + q)) ∘ ⇑ι₁) = fun y : X ↦ Ψ (y, t) := by
    ext y; simp [ι₁, a]
  have hshift_eq : iteratedFDerivWithin ℝ j (fun q : X × ℝ ↦ Ψ (a + q)) ((-a) +ᵥ S_box) (ι₁ x) =
      iteratedFDerivWithin ℝ j Ψ S_box (x, t) := by
    rw [iteratedFDerivWithin_comp_add_left j a (ι₁ x), vadd_neg_vadd, hap]
  ext v
  conv_lhs => rw [← iteratedFDerivWithin_of_isOpen j hV hx, ← hpre_V, ← hcomp_eq, hclm, hshift_eq]
  simp [S_box, pull, ContinuousMultilinearMap.compContinuousLinearMapL_apply]

private lemma exists_uniform_iteratedFDeriv_slice_bound {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {T : ℝ} (hT : 0 < T)
    {K V : Set X} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) {Ψ : X × ℝ → F}
    (hΨ : ContDiffOn ℝ (k : ℕ∞) Ψ (V ×ˢ Set.Icc 0 T)) :
    ∃ B : ℝ, 0 < B ∧ ∀ j ≤ k, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y : X ↦ Ψ (y, t)) x‖ ≤ B := by
  let S_box : Set (X × ℝ) := V ×ˢ Set.Icc 0 T
  have hS_ud : UniqueDiffOn ℝ S_box := hV.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hKS : K ×ˢ Set.Icc 0 T ⊆ S_box := Set.prod_mono_left hKV
  have hKS_comp : IsCompact (K ×ˢ Set.Icc 0 T) := hK.prod isCompact_Icc
  have hj_bdd : ∀ j ≤ k, ∃ B_j : ℝ, 0 ≤ B_j ∧
      ∀ p ∈ K ×ˢ Set.Icc 0 T, ‖iteratedFDerivWithin ℝ j Ψ S_box p‖ ≤ B_j := by
    intro j hj
    have hcont : ContinuousOn (fun p ↦ ‖iteratedFDerivWithin ℝ j Ψ S_box p‖) (K ×ˢ Set.Icc 0 T) :=
      (continuous_norm.comp_continuousOn
        (hΨ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hS_ud)).mono hKS
    obtain ⟨B_j, hBj⟩ := hKS_comp.exists_bound_of_continuousOn hcont
    refine ⟨max B_j 0, le_max_right _ _, fun p hp ↦ ?_⟩
    have h := hBj p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  choose B_seq hB_seq using hj_bdd
  let B_fun : ℕ → ℝ := fun j ↦ if hj : j ≤ k then B_seq j hj else 0
  let B : ℝ := (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ B_fun + 1
  have hB_pos : 0 < B := by
    have h0 : 0 ≤ B_fun 0 := by simpa [B_fun] using (hB_seq 0 (Nat.zero_le k)).1
    have hle := Finset.le_sup' B_fun (Finset.mem_range.mpr (Nat.succ_pos k))
    dsimp only [B]; linarith
  refine ⟨B, hB_pos, fun j hj t ht x hx ↦ ?_⟩
  let ι₁ : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ X ℝ
  let pull : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X × ℝ) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) F :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ ι₁
  have hpull_norm : ‖pull‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    simp only [pull, ContinuousMultilinearMap.compContinuousLinearMapL_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, one_mul]
    have hnorm_eq : (∏ i, ‖ι₁ (v i)‖) = ∏ i, ‖v i‖ :=
      Finset.prod_congr rfl fun i _ ↦ by simp [ι₁, Prod.norm_def]
    simpa only [hnorm_eq] using M.le_opNorm fun i ↦ ι₁ (v i)
  rw [slice_iteratedFDeriv_eq_pull_left hT hV hΨ hj ht (hKV hx)]
  have hBj_le : ‖iteratedFDerivWithin ℝ j Ψ S_box (x, t)‖ ≤ B := by
    refine ((hB_seq j hj).2 (x, t) ⟨hx, ht⟩).trans ?_
    have h1 : B_seq j hj ≤ B_fun j := by simp [B_fun, hj]
    have h2 := Finset.le_sup' B_fun (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    dsimp only [B]; linarith
  exact (pull.le_opNorm _).trans
    ((mul_le_mul hpull_norm hBj_le (norm_nonneg _) zero_le_one).trans_eq (one_mul B))

private lemma norm_fderiv_augOneStep_le {α β : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {F_hat : ℝ → ℝ → α × β → α} {t₁ t₀ : ℝ}
    {x : α × β} (hdiff : DifferentiableAt ℝ (F_hat t₁ t₀) x) {B : ℝ} (hB1 : 1 ≤ B)
    (hbound : ‖fderiv ℝ (F_hat t₁ t₀) x‖ ≤ B) :
    ‖fderiv ℝ (augOneStep F_hat t₁ t₀) x‖ ≤ B := by
  have hev : augOneStep F_hat t₁ t₀ =ᶠ[𝓝 x] fun y : α × β ↦ (F_hat t₁ t₀ y, y.2) :=
    Filter.Eventually.of_forall fun y ↦ augOneStep_def F_hat t₁ t₀ y
  rw [hev.fderiv_eq]
  have hf : HasFDerivAt (fun y : α × β ↦ (F_hat t₁ t₀ y, y.2))
      ((fderiv ℝ (F_hat t₁ t₀) x).prod (ContinuousLinearMap.snd ℝ α β)) x :=
    hdiff.hasFDerivAt.prodMk (ContinuousLinearMap.snd ℝ α β).hasFDerivAt
  rw [hf.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hB1) fun v ↦ ?_
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
  exact max_le
    (((fderiv ℝ (F_hat t₁ t₀) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg v)))
    ((norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg v) hB1))

end Helpers

/-! ### 2. Fiberwise Symplecticity of `paramSymplecticEulerStep` -/

section FiberwiseSymplecticity

/-- On any compact `S ⊆ PhaseSpace n × I`, under `H ∈ C^{r+2}` on `Set.univ ×ˢ (Icc 0 T ×ˢ I)`,
there exist an open neighborhood `U_S ⊇ S` (`U_S ⊆ Set.univ ×ˢ I`) and `δ_S > 0` such that
`paramSymplecticEulerStep H (t₀ + Δt) t₀` is $C^{r+1}$ on `U_S` and fiberwise symplectic wrt
`TauCeti.stdSymplecticForm` for all `|Δt| < δ_S` and `t₀ ∈ [0, T]`. -/
theorem exists_isOpen_symplectic_paramSymplecticEulerStep {n l r : ℕ} {T : ℝ} (hT : 0 < T)
    {I : Set (ConfigSpace l)} (hI : IsOpen I)
    {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ (Set.Icc 0 T ×ˢ I)))
    {S : Set (PhaseSpace n × ConfigSpace l)} (hS : IsCompact S) (hSI : S ⊆ Set.univ ×ˢ I) :
    ∃ (U_S : Set (PhaseSpace n × ConfigSpace l)) (δ_S : ℝ),
      IsOpen U_S ∧ S ⊆ U_S ∧ U_S ⊆ Set.univ ×ˢ I ∧ 0 < δ_S ∧
      ∀ Δt ∈ Set.Ioo (-δ_S) δ_S, ∀ t₀ ∈ Set.Icc 0 T,
        ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (paramSymplecticEulerStep H (t₀ + Δt) t₀) U_S ∧
        ∀ x ∈ U_S, ∀ u w : PhaseSpace n,
          TauCeti.stdSymplecticForm
            (fderiv ℝ (fun z ↦ paramSymplecticEulerStep H (t₀ + Δt) t₀ (z, x.2)) x.1 u)
            (fderiv ℝ (fun z ↦ paramSymplecticEulerStep H (t₀ + Δt) t₀ (z, x.2)) x.1 w) =
            TauCeti.stdSymplecticForm u w := by
  obtain ⟨U_S, δ_S, _, _, _, hU_open, hSU, hUI, hδS, _, _, _, hmain⟩ :=
    exists_paramGeneralLdeStep_local_bounds hT hI hH (contDiffOn_const :
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (0 : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n) _)
      hS hSI
  refine ⟨U_S, δ_S, hU_open, hSU, hUI, hδS, fun Δt hΔt t₀ ht₀ ↦ ?_⟩
  obtain ⟨hstep, hcd, _⟩ := hmain Δt hΔt t₀ ht₀
  refine ⟨hcd, fun x hx u w ↦ ?_⟩
  let U_μ : Set (PhaseSpace n) := { z : PhaseSpace n | (z, x.2) ∈ U_S }
  have hUμ_open : IsOpen U_μ := hU_open.preimage (continuous_id.prodMk continuous_const)
  have hx1_mem : x.1 ∈ U_μ := hx
  have hΦ_diff : DifferentiableAt ℝ
      (symplecticEulerStep (fun p ↦ H (p.1, p.2, x.2)) (t₀ + Δt) t₀) x.1 :=
    (((hcd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hz ↦ hz).of_le
      (by exact_mod_cast (by omega : 1 ≤ r + 1))).contDiffAt
      (hUμ_open.mem_nhds hx1_mem)).differentiableAt one_ne_zero
  have hH_at : ContDiffAt ℝ 2 (fun w : PhaseSpace n ↦ H (w, t₀, x.2))
      ((symplecticEulerStep (fun p ↦ H (p.1, p.2, x.2)) (t₀ + Δt) t₀ x.1).1, x.1.2) := by
    have hin : ContDiff ℝ 2 (fun w : PhaseSpace n ↦ (w, t₀, x.2)) :=
      contDiff_id.prodMk (contDiff_const.prodMk contDiff_const)
    have hcon : ContDiffOn ℝ 2 (fun w : PhaseSpace n ↦ H (w, t₀, x.2)) Set.univ :=
      (hH.of_le (WithTop.coe_le_coe.mpr (by norm_cast; omega))).comp hin.contDiffOn
        fun _ _ ↦ ⟨trivial, ht₀, (hUI hx).2⟩
    exact hcon.contDiffAt (isOpen_univ.mem_nhds trivial)
  exact stdSymplecticForm_fderiv_symplecticEulerStep hUμ_open hx1_mem
    (fun y hy ↦ hstep (y, x.2) hy) hΦ_diff hH_at u w

end FiberwiseSymplecticity

/-! ### 3. Consistency, Stability, and $C^r(K)$ Convergence of `paramGeneralLdeStep` -/

section ParametricGeneralLdeConvergence

private lemma exists_crNormOn_paramFlow_sub_euler_le {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {S : Set (PhaseSpace n × ConfigSpace l)} (hS : IsCompact S) (hSI : S ⊆ Set.univ ×ˢ I) :
    ∃ C : ℝ, 0 < C ∧ ∀ Δt, 0 ≤ Δt → Δt ≤ T → ∀ t₀ ∈ Set.Icc 0 (T - Δt),
      crNormOn r S (fun x ↦ paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x -
        (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2)) ≤ C * Δt ^ 2 := by
  let Ω : Set (PhaseSpace n × ConfigSpace l) := Set.univ ×ˢ I
  let g_aug : (PhaseSpace n × ConfigSpace l) × ℝ → PhaseSpace n × ConfigSpace l :=
    fun p ↦ (paramForcedHamiltonianVecField H f p.1.1 p.2 p.1.2, 0)
  have hg_aug : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) g_aug (Ω ×ˢ Set.Icc 0 T) :=
    ((contDiffOn_paramForcedHamiltonianVecField hsys.1 hsys.2.1 hsys.2.2.1 hsys.2.2.2.1).comp
      ((by fun_prop : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦ (p.1.1, p.2, p.1.2)).contDiffOn
          (s := Ω ×ˢ Set.Icc 0 T))
      fun p hp ↦ ⟨trivial, hp.2, hp.1.2⟩).prodMk contDiffOn_const
  obtain ⟨W, F_bump, _, _, hW, hSW, _, hF_univ, _, _, _, hLip, _, hagree_vec, hagree_flow⟩ :=
    exists_bumped_flow_on_open hsys.1 (isOpen_univ.prod hsys.2.1) hg_aug
      (fun t s x ↦ (paramLagrangeDAlembertFlow T H f t s x, x.2))
      (fun x hx _ hs ↦ (continuousOn_odeTimeFlow (hsys.isRegularGlobalOde_at hx.2) hs x.1).prodMk
        continuousOn_const)
      (fun x _ _ hs ↦ Prod.ext (paramLagrangeDAlembertFlow_self T H f hs x) rfl)
      (fun _ hx _ _ _ _ ↦ ⟨trivial, hx.2⟩)
      (fun x hx _ hs τ hτ ↦ (hasDerivWithinAt_paramLagrangeDAlembertFlow hsys hs hx.2 hτ).prodMk
        (hasDerivWithinAt_const τ _ x.2))
      (fun y hy s hs γ hc hi _ hd t ht ↦ by
        have hsnd : ∀ τ ∈ Set.Icc 0 T, (γ τ).2 = y.2 := fun τ hτ ↦
          eqOn_Icc_of_hasDerivWithinAt_ode (r := 0) (g := fun _ : ConfigSpace l × ℝ ↦ 0)
            ⟨hsys.1, contDiffOn_const, fun w₀ _ _ ↦ ⟨fun _ ↦ w₀, continuousOn_const, rfl,
              fun _ _ ↦ hasDerivWithinAt_const _ _ w₀⟩⟩
            hs hc.snd continuousOn_const (fun u hu ↦ (hd u hu).snd)
            (fun _ _ ↦ hasDerivWithinAt_const _ _ y.2) (congrArg Prod.snd hi) hτ
        exact Prod.ext (paramLagrangeDAlembertFlow_eq_of_traj hsys hs hy.2 hc.fst
          (congrArg Prod.fst hi) (fun u hu ↦ by
            have hdf := (hd u hu).fst; dsimp only [g_aug] at hdf; rwa [hsnd u hu] at hdf) t ht)
          (hsnd t ht).symm)
      hS hSI
  let g_bump : (PhaseSpace n × ConfigSpace l) × ℝ → PhaseSpace n × ConfigSpace l :=
    fun p ↦ F_bump p.2 p.1
  have hg_bump_reg : IsRegularGlobalOde r T g_bump :=
    ⟨hsys.1, hF_univ.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩,
      fun x₀ t₀ ht₀ ↦ ⟨fun τ ↦ ODE.nonautFlow F_bump 0 T t₀ x₀ τ,
        ODE.continuousOn_nonautFlow ht₀ hF_univ.continuousOn hLip x₀,
        ODE.nonautFlow_init F_bump ht₀ x₀,
        fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hF_univ.continuousOn hLip x₀ ht⟩⟩
  have hflow_bump : ∀ x ∈ W, ∀ t₀ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      odeTimeFlow T g_bump t t₀ x = (paramLagrangeDAlembertFlow T H f t t₀ x, x.2) :=
    fun x hx t₀ ht₀ t ht ↦
      (odeTimeFlow_eq_of_traj hg_bump_reg ht₀
        (ODE.continuousOn_nonautFlow ht₀ hF_univ.continuousOn hLip x)
        (ODE.nonautFlow_init F_bump ht₀ x)
        (fun τ hτ ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hF_univ.continuousOn hLip x hτ) t ht).trans
        (hagree_flow x hx t₀ ht₀ t ht).symm
  obtain ⟨C_eu, hCeu_pos, hCeu⟩ := exists_crNormOn_odeTimeFlow_sub_euler_le hg_bump_reg hS
  let π₁ : (PhaseSpace n × ConfigSpace l) →L[ℝ] PhaseSpace n :=
    ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l)
  have hπ₁ : ‖π₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
    (norm_fst_le y).trans (by rw [one_mul])
  refine ⟨C_eu, hCeu_pos, fun Δt hΔt0 hΔtT t₀ ht₀ ↦ ?_⟩
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1, by linarith [ht₀.2, hΔt0]⟩
  have ht₁_Icc : t₀ + Δt ∈ Set.Icc 0 T := ⟨by linarith [ht₀.1, hΔt0], by linarith [ht₀.2]⟩
  have hgb_slice : ContDiffOn ℝ (r : ℕ∞) (fun x ↦ g_bump (x, t₀)) W :=
    ((hg_bump_reg.2.1.of_le (Nat.cast_le.mpr (Nat.le_succ r))).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨trivial, ht₀_Icc⟩).mono
      (Set.subset_univ _)
  have hq_sm : ContDiffOn ℝ (r : ℕ∞)
      (fun x ↦ odeTimeFlow T g_bump (t₀ + Δt) t₀ x - (x + Δt • g_bump (x, t₀))) W :=
    ((contDiff_odeTimeFlow hg_bump_reg ht₀_Icc ht₁_Icc).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn.sub
      (contDiffOn_id.add (hgb_slice.const_smul Δt))
  have heq_W : Set.EqOn
      (fun x ↦ paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x -
        (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2))
      (⇑π₁ ∘ fun x ↦ odeTimeFlow T g_bump (t₀ + Δt) t₀ x - (x + Δt • g_bump (x, t₀))) W := by
    intro x hx
    dsimp only [Function.comp_apply, π₁]
    rw [hflow_bump x hx t₀ ht₀_Icc (t₀ + Δt) ht₁_Icc]
    have hgb_eq : g_bump (x, t₀) = (paramForcedHamiltonianVecField H f x.1 t₀ x.2, 0) :=
      hagree_vec t₀ ht₀_Icc x hx
    rw [hgb_eq]
    simp
  exact (crNormOn_clm_comp_left_le_of_eqOn hS hW hSW hπ₁ hq_sm heq_W).trans
    (hCeu Δt hΔt0 hΔtT t₀ ht₀)

/-- Local $O(\Delta t^2)$ $C^r(S)$ consistency against `paramLagrangeDAlembertFlow` and
$1 + L_S \Delta t$ Jacobian stability for `paramGeneralLdeStep` on compact
`S ⊆ PhaseSpace n × I`. -/
theorem exists_crNormOn_paramGeneralLdeStep_consistency_stability {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {S : Set (PhaseSpace n × ConfigSpace l)} (hS : IsCompact S) (hSI : S ⊆ Set.univ ×ˢ I) :
    ∃ (U_S : Set (PhaseSpace n × ConfigSpace l)) (δ_S M_S L_S : ℝ),
      IsOpen U_S ∧ S ⊆ U_S ∧ U_S ⊆ Set.univ ×ˢ I ∧ 0 < δ_S ∧ 0 < M_S ∧ 0 < L_S ∧
      ∀ Δt ∈ Set.Ioo 0 (min δ_S T), ∀ t₀ ∈ Set.Icc 0 (T - Δt),
        ContDiffOn ℝ (r : ℕ∞) (paramGeneralLdeStep H f (t₀ + Δt) t₀) U_S ∧
        crNormOn r S (fun x ↦ paramGeneralLdeStep H f (t₀ + Δt) t₀ x -
          paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x) ≤ M_S * Δt ^ 2 ∧
        (∀ x ∈ S, ‖fderiv ℝ (paramGeneralLdeStep H f (t₀ + Δt) t₀) x‖ ≤ 1 + L_S * Δt) := by
  obtain ⟨U_S, δ_S, M_1, L_S, _, hU_open, hSU, hUI, hδS_pos, hM1_pos, hLS_pos, _, hgen⟩ :=
    exists_paramGeneralLdeStep_local_bounds hsys.1 hsys.2.1 hsys.2.2.1 hsys.2.2.2.1 hS hSI
  obtain ⟨C_eu, hCeu_pos, hCeu⟩ := exists_crNormOn_paramFlow_sub_euler_le hsys hS hSI
  refine ⟨U_S, δ_S, M_1 + C_eu, L_S, hU_open, hSU, hUI, hδS_pos, add_pos hM1_pos hCeu_pos,
    hLS_pos, fun Δt hΔt t₀ ht₀ ↦ ?_⟩
  have hΔt_neg : Δt ∈ Set.Ioo (-δ_S) δ_S :=
    ⟨by linarith [hδS_pos, hΔt.1], hΔt.2.trans_le (min_le_left _ _)⟩
  have hΔt_T : Δt ≤ T := hΔt.2.le.trans (min_le_right _ _)
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1, by linarith [ht₀.2, hΔt.1]⟩
  have ht₁_Icc : t₀ + Δt ∈ Set.Icc 0 T := ⟨by linarith [ht₀.1, hΔt.1], by linarith [ht₀.2]⟩
  obtain ⟨_, hΦ_cd, _, hcons, hstab⟩ := hgen Δt hΔt_neg t₀ ht₀_Icc
  have hΦ_r : ContDiffOn ℝ (r : ℕ∞) (paramGeneralLdeStep H f (t₀ + Δt) t₀) U_S :=
    hΦ_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hflow_cd : ContDiffOn ℝ (r : ℕ∞) (paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀) U_S :=
    ((contDiffOn_paramLagrangeDAlembertFlow hsys ht₀_Icc ht₁_Icc).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))).mono hUI
  have heu_cd : ContDiffOn ℝ (r : ℕ∞)
      (fun x ↦ x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2) U_S := by
    have hvf : ContDiffOn ℝ (r : ℕ∞)
        (fun x : PhaseSpace n × ConfigSpace l ↦ paramForcedHamiltonianVecField H f x.1 t₀ x.2)
        U_S :=
      ((contDiffOn_paramForcedHamiltonianVecField hsys.1 hsys.2.1 hsys.2.2.1 hsys.2.2.2.1).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).comp
        ((by fun_prop : ContDiff ℝ (r : ℕ∞)
          fun x : PhaseSpace n × ConfigSpace l ↦ (x.1, t₀, x.2)).contDiffOn)
        fun x hx ↦ ⟨trivial, ht₀_Icc, (hUI hx).2⟩
    exact contDiff_fst.contDiffOn.add (hvf.const_smul Δt)
  have htri := crNormOn_sub_triangle hS hU_open hSU hΦ_r heu_cd hflow_cd
  have heu_neg : crNormOn r S (fun x ↦
      (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2) -
        paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x) ≤ C_eu * Δt ^ 2 := by
    have hneg : (fun x ↦ (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2) -
        paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x) =
        fun x ↦ -(paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x -
          (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2)) := funext fun _ ↦ by abel
    rw [hneg, crNormOn_neg]
    exact hCeu Δt hΔt.1.le hΔt_T t₀ ht₀
  refine ⟨hΦ_r, ?_, fun x hx ↦ ?_⟩
  · calc crNormOn r S (fun x ↦ paramGeneralLdeStep H f (t₀ + Δt) t₀ x -
          paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x)
      _ ≤ _ := htri
      _ ≤ M_1 * Δt ^ 2 + C_eu * Δt ^ 2 := add_le_add hcons heu_neg
      _ = (M_1 + C_eu) * Δt ^ 2 := by ring
  · simpa [abs_of_pos hΔt.1] using hstab x hx

/-- Global $O(\Delta t)$ $C^r(K)$ convergence of the parametric implicit general LDE integrator
`paramGeneralLdeStep` on compact `K ⊆ PhaseSpace n × I`. -/
theorem exists_crNormOn_paramGeneralLdeStep_convergence {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I) :
    ∃ (C_K Δt_K : ℝ), 0 < C_K ∧ 0 < Δt_K ∧
      ∀ Δt ∈ Set.Ioo 0 (min Δt_K T), ∀ k ≤ ⌊T / Δt⌋₊,
        crNormOn r K (fun x ↦ (oneStepIter (augOneStep (paramGeneralLdeStep H f)) Δt k x).1 -
          paramLagrangeDAlembertFlow T H f ((k : ℝ) * Δt) 0 x) ≤ C_K * Δt :=
  crNormOn_paramHam_oneStep_convergence_local hsys
    (fun _ hS hSI ↦ by
      obtain ⟨U_S, δ_S, M_S, L_S, hU, hSU, _, hδ, hM, hL, hmain⟩ :=
        exists_crNormOn_paramGeneralLdeStep_consistency_stability hsys hS hSI
      exact ⟨U_S, δ_S, M_S, L_S, hU, hSU, hδ, hM, hL, hmain⟩)
    hK hKI

end ParametricGeneralLdeConvergence

/-! ### 4. Consistency, Stability, and $C^r(K)$ Convergence of `paramLieTrotterStep` -/

section ParametricLieTrotterConvergence

/-- Local $O(\Delta t^2)$ $C^r(S)$ consistency against `paramLagrangeDAlembertFlow` and
$1 + L_S \Delta t$ Jacobian stability for `paramLieTrotterStep` on compact
`S ⊆ PhaseSpace n × I`. -/
theorem exists_crNormOn_paramLieTrotterStep_consistency_stability {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {S : Set (PhaseSpace n × ConfigSpace l)} (hS : IsCompact S) (hSI : S ⊆ Set.univ ×ˢ I) :
    ∃ (U_S : Set (PhaseSpace n × ConfigSpace l)) (δ_S M_S L_S : ℝ),
      IsOpen U_S ∧ S ⊆ U_S ∧ U_S ⊆ Set.univ ×ˢ I ∧ 0 < δ_S ∧ 0 < M_S ∧ 0 < L_S ∧
      ∀ Δt ∈ Set.Ioo 0 (min δ_S T), ∀ t₀ ∈ Set.Icc 0 (T - Δt),
        ContDiffOn ℝ (r : ℕ∞) (paramLieTrotterStep H f (t₀ + Δt) t₀) U_S ∧
        crNormOn r S (fun x ↦ paramLieTrotterStep H f (t₀ + Δt) t₀ x -
          paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x) ≤ M_S * Δt ^ 2 ∧
        (∀ x ∈ S, ‖fderiv ℝ (paramLieTrotterStep H f (t₀ + Δt) t₀) x‖ ≤ 1 + L_S * Δt) := by
  obtain ⟨U_S, δ_H, M_H, L_H, C_H, hU_open, hSU, hUI, hδH_pos, hMH_pos, hLH_pos, hCH_pos, hsymp⟩ :=
    exists_paramGeneralLdeStep_local_bounds hsys.1 hsys.2.1 hsys.2.2.1 (contDiffOn_const :
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (0 : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n) _)
      hS hSI
  obtain ⟨C_eu, hCeu_pos, hCeu⟩ := exists_crNormOn_paramFlow_sub_euler_le hsys hS hSI
  obtain ⟨η, hη_pos, hthick_I⟩ :=
    hS.exists_thickening_subset_open (isOpen_univ.prod hsys.2.1) hSI
  let K_dom : Set (PhaseSpace n × ConfigSpace l) := Metric.cthickening (η / 2) S
  let V_dom : Set (PhaseSpace n × ConfigSpace l) := Metric.thickening (2 * η / 3) S
  have hK_comp : IsCompact K_dom := hS.cthickening
  have hV_open : IsOpen V_dom := Metric.isOpen_thickening
  have hKV : K_dom ⊆ V_dom := Metric.cthickening_subset_thickening
    (δ₁ := (⟨η / 2, (half_pos hη_pos).le⟩ : NNReal)) (by change η / 2 < 2 * η / 3; linarith) S
  have hV_I : V_dom ⊆ Set.univ ×ˢ I := (Metric.thickening_mono (by linarith) S).trans hthick_I
  let F_aug : (PhaseSpace n × ConfigSpace l) × ℝ → PhaseSpace n :=
    fun p ↦ ((0 : ConfigSpace n), f (p.1.1, p.2, p.1.2))
  have hF_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) F_aug (V_dom ×ˢ Set.Icc 0 T) :=
    contDiffOn_const.prodMk (hsys.2.2.2.1.comp
      ((by fun_prop : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        fun p : (PhaseSpace n × ConfigSpace l) × ℝ ↦ (p.1.1, p.2, p.1.2)).contDiffOn)
      fun p hp ↦ ⟨trivial, hp.2, (hV_I hp.1).2⟩)
  obtain ⟨B_F, hBF_pos, hBF⟩ :=
    exists_uniform_iteratedFDeriv_slice_bound hsys.1 hK_comp hV_open hKV hF_cd
  let δ_S : ℝ := min δ_H ((η / 2) / C_H)
  have hδS_pos : 0 < δ_S := lt_min hδH_pos (div_pos (half_pos hη_pos) hCH_pos)
  let B_id : ℝ := crNormOn r S (id : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l)
  let B_Phi : ℝ := B_id + C_H * δ_S
  have hBid_nn : 0 ≤ B_id := crNormOn_nonneg r S id
  have hBPhi_nn : 0 ≤ B_Phi := by dsimp only [B_Phi]; positivity
  let C_comp : ℝ := crCompDiffConst r B_F B_Phi B_id
  let M_S : ℝ := M_H + C_comp * C_H + C_eu
  let L_S : ℝ := B_F + L_H + B_F * L_H * δ_S
  have hCcomp_nn : 0 ≤ C_comp := crCompDiffConst_nonneg r hBF_pos.le hBPhi_nn hBid_nn
  have hMS_pos : 0 < M_S := by dsimp only [M_S]; positivity
  have hLS_pos : 0 < L_S := by dsimp only [L_S]; positivity
  let ι₁ : PhaseSpace n →L[ℝ] PhaseSpace n × ConfigSpace l :=
    ContinuousLinearMap.inl ℝ (PhaseSpace n) (ConfigSpace l)
  have hι₁ : ‖ι₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simp [ι₁, Prod.norm_def]
  let fstCLM : (PhaseSpace n × ConfigSpace l) →L[ℝ] PhaseSpace n :=
    ContinuousLinearMap.fst ℝ (PhaseSpace n) (ConfigSpace l)
  have hfst_norm : ‖fstCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
    (norm_fst_le y).trans (by rw [one_mul])
  refine ⟨U_S, δ_S, M_S, L_S, hU_open, hSU, hUI, hδS_pos, hMS_pos, hLS_pos,
    fun Δt hΔt t₀ ht₀ ↦ ?_⟩
  have hΔt_neg : Δt ∈ Set.Ioo (-δ_H) δ_H :=
    ⟨by linarith [hδH_pos, hΔt.1], hΔt.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hΔt_δS : Δt ≤ δ_S := (hΔt.2.trans_le (min_le_left _ _)).le
  have hΔt_half : C_H * Δt ≤ η / 2 := by
    have hlt : Δt < (η / 2) / C_H :=
      (hΔt.2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    rw [mul_comm]; exact ((lt_div_iff₀ hCH_pos).mp hlt).le
  have hΔt_T : Δt ≤ T := hΔt.2.le.trans (min_le_right _ _)
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1, by linarith [ht₀.2, hΔt.1]⟩
  have ht₁_Icc : t₀ + Δt ∈ Set.Icc 0 T := ⟨by linarith [ht₀.1, hΔt.1], by linarith [ht₀.2]⟩
  obtain ⟨_, hΦH_cd, hΦH_step_cr, hΦH_cons, hΦH_stab⟩ := hsymp Δt hΔt_neg t₀ ht₀_Icc
  let Φ_H_step : PhaseSpace n × ConfigSpace l → PhaseSpace n :=
    paramSymplecticEulerStep H (t₀ + Δt) t₀
  let Φ_H : PhaseSpace n × ConfigSpace l → PhaseSpace n × ConfigSpace l :=
    augOneStep (paramSymplecticEulerStep H) (t₀ + Δt) t₀
  let F_t : PhaseSpace n × ConfigSpace l → PhaseSpace n := fun w ↦ F_aug (w, t₀)
  let kick : PhaseSpace n × ConfigSpace l → PhaseSpace n := fun w ↦ w.1 + Δt • F_t w
  have hFt_cd_Ω : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) F_t (Set.univ ×ˢ I) :=
    contDiffOn_const.prodMk (hsys.2.2.2.1.comp
      ((by fun_prop : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
        fun w : PhaseSpace n × ConfigSpace l ↦ (w.1, t₀, w.2)).contDiffOn)
      fun _ hw ↦ ⟨trivial, ht₀_Icc, hw.2⟩)
  have hFt_cd_V : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) F_t V_dom := hFt_cd_Ω.mono hV_I
  have hFt_cd_US : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) F_t U_S := hFt_cd_Ω.mono hUI
  have hkick_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) kick (Set.univ ×ˢ I) :=
    contDiff_fst.contDiffOn.add (hFt_cd_Ω.const_smul Δt)
  have hΦH_aug_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) Φ_H U_S := by
    rw [show Φ_H = fun x ↦ (Φ_H_step x, x.2) from
      funext fun x ↦ augOneStep_def (paramSymplecticEulerStep H) (t₀ + Δt) t₀ x]
    exact hΦH_cd.prodMk contDiffOn_snd
  have hΦH_r : ContDiffOn ℝ (r : ℕ∞) Φ_H U_S :=
    hΦH_aug_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hΦH_maps_Ω : Set.MapsTo Φ_H U_S (Set.univ ×ˢ I) := fun x hx ↦ by
    rw [Set.mem_prod, augOneStep_snd]; exact ⟨trivial, (hUI hx).2⟩
  have hLT_eq : paramLieTrotterStep H f (t₀ + Δt) t₀ = kick ∘ Φ_H := funext fun x ↦ by
    rw [paramLieTrotterStep_def, paramForcingEulerStep_def, forcingEulerStep_def]
    ext <;> simp [Φ_H, kick, F_t, F_aug]
  have hLT_cd : ContDiffOn ℝ (r : ℕ∞) (paramLieTrotterStep H f (t₀ + Δt) t₀) U_S := by
    rw [hLT_eq]
    exact (hkick_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r))).comp hΦH_r hΦH_maps_Ω
  have hΦH_sub_r : crNormOn r S (fun x ↦ Φ_H x - id x) ≤ C_H * Δt := by
    have hstep_r : crNormOn r S (fun x ↦ Φ_H_step x - x.1) ≤ C_H * Δt := by
      rw [abs_of_pos hΔt.1] at hΦH_step_cr
      exact (crNormOn_mono_order (Nat.le_succ r) S _).trans hΦH_step_cr
    have hclm := crNormOn_clm_comp_left_le_of_eqOn hS hU_open hSU hι₁
      ((hΦH_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r))).sub contDiff_fst.contDiffOn)
      (p := fun x ↦ Φ_H x - id x) (fun x _ ↦ by
        dsimp only [Function.comp_apply, Φ_H, Φ_H_step, id_eq]
        rw [augOneStep_def]
        exact Prod.ext rfl (by simp [ι₁]))
    exact hclm.trans hstep_r
  have hseg_K : ∀ x ∈ S, ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • x + θ • Φ_H x ∈ K_dom := by
    intro x hx θ hθ
    have hpt : ‖Φ_H_step x - x.1‖ ≤ C_H * Δt := by
      have h0 := norm_iteratedFDeriv_le_crNormOn hS hU_open hSU
        (hΦH_cd.sub contDiff_fst.contDiffOn) (Nat.zero_le (r + 1)) hx
      rw [norm_iteratedFDeriv_zero] at h0
      rw [abs_of_pos hΔt.1] at hΦH_step_cr
      exact h0.trans hΦH_step_cr
    have hnorm_sub : ‖Φ_H x - x‖ ≤ η / 2 := by
      have heq : Φ_H x - x = (Φ_H_step x - x.1, 0) :=
        Prod.ext (by simp [Φ_H, Φ_H_step]) (by simp [Φ_H])
      rw [heq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact hpt.trans hΔt_half
    have hdist : dist ((1 - θ) • x + θ • Φ_H x) x ≤ η / 2 := by
      rw [dist_eq_norm, show (1 - θ) • x + θ • Φ_H x - x = θ • (Φ_H x - x) by module,
        norm_smul, Real.norm_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans hnorm_sub
    exact Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hx).trans
      (by simpa [edist_dist] using ENNReal.ofReal_le_ofReal hdist))
  have hΦH_K : ∀ x ∈ S, Φ_H x ∈ K_dom := fun x hx ↦ by
    simpa using hseg_K x hx 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hΦH_BPhi : crNormOn r S Φ_H ≤ B_Phi := by
    have heq : Φ_H = fun x ↦ id x + (Φ_H x - id x) := funext fun _ ↦ by abel
    rw [heq]
    have hadd := crNormOn_add_le hS hU_open hSU contDiffOn_id (hΦH_r.sub contDiffOn_id)
    have hle := hΦH_sub_r.trans (mul_le_mul_of_nonneg_left hΔt_δS hCH_pos.le)
    dsimp only [B_Phi, B_id]; linarith
  have hFt_dom : crNormOn (r + 1) K_dom F_t ≤ B_F := by
    rw [crNormOn_le_iff hK_comp (fun _ hm ↦ contOn_norm_iteratedFDeriv_open hV_open hKV
      hFt_cd_V hm) hBF_pos.le]
    intro m hm y hy; exact hBF m hm t₀ ht₀_Icc y hy
  have hcomp_F : crNormOn r S (fun x ↦ F_t (Φ_H x) - F_t (id x)) ≤ C_comp * (C_H * Δt) := by
    have hc := crNormOn_comp_sub_le hS hU_open hSU hK_comp hV_open hKV hseg_K hΦH_r
      contDiffOn_id hFt_cd_V hBF_pos.le hFt_dom hBPhi_nn hΦH_BPhi hBid_nn le_rfl
    exact hc.trans (mul_le_mul_of_nonneg_left hΦH_sub_r hCcomp_nn)
  have hFt_Φ_r : ContDiffOn ℝ (r : ℕ∞) (fun x ↦ F_t (Φ_H x)) U_S :=
    (hFt_cd_Ω.of_le (Nat.cast_le.mpr (Nat.le_succ r))).comp hΦH_r hΦH_maps_Ω
  have hFt_id_r : ContDiffOn ℝ (r : ℕ∞) (fun x ↦ F_t (id x)) U_S :=
    hFt_cd_US.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hsm_F : crNormOn r S (fun x ↦ Δt • (F_t (Φ_H x) - F_t (id x))) ≤
      (C_comp * C_H) * Δt ^ 2 := by
    calc crNormOn r S (fun x ↦ Δt • (F_t (Φ_H x) - F_t (id x)))
      _ ≤ |Δt| * crNormOn r S (fun x ↦ F_t (Φ_H x) - F_t (id x)) :=
          crNormOn_const_smul_le hS hU_open hSU Δt (hFt_Φ_r.sub hFt_id_r)
      _ ≤ Δt * (C_comp * (C_H * Δt)) := by
          rw [abs_of_pos hΔt.1]; exact mul_le_mul_of_nonneg_left hcomp_F hΔt.1.le
      _ = (C_comp * C_H) * Δt ^ 2 := by ring
  have hLT_eu : crNormOn r S (fun x ↦ paramLieTrotterStep H f (t₀ + Δt) t₀ x -
      (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2)) ≤
      (M_H + C_comp * C_H) * Δt ^ 2 := by
    have hvf_eq : ∀ x : PhaseSpace n × ConfigSpace l,
        paramForcedHamiltonianVecField H f x.1 t₀ x.2 =
          paramForcedHamiltonianVecField H 0 x.1 t₀ x.2 + F_t (id x) :=
      fun x ↦ Prod.ext (by simp [F_t, F_aug]) (by simp [F_t, F_aug])
    have heq_sum : (fun x ↦ paramLieTrotterStep H f (t₀ + Δt) t₀ x -
        (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2)) =
        fun x ↦ (Φ_H_step x - (x.1 + Δt • paramForcedHamiltonianVecField H 0 x.1 t₀ x.2)) +
          Δt • (F_t (Φ_H x) - F_t (id x)) := funext fun x ↦ by
      rw [hLT_eq, Function.comp_apply, hvf_eq]; dsimp only [kick, Φ_H, Φ_H_step, id_eq]
      simp [augOneStep_fst]; module
    have hvf0_cd : ContDiffOn ℝ (r : ℕ∞)
        (fun x : PhaseSpace n × ConfigSpace l ↦ paramForcedHamiltonianVecField H 0 x.1 t₀ x.2)
        U_S :=
      ((contDiffOn_paramForcedHamiltonianVecField hsys.1 hsys.2.1 hsys.2.2.1
        contDiffOn_const).of_le (Nat.cast_le.mpr (Nat.le_succ r))).comp
        ((by fun_prop : ContDiff ℝ (r : ℕ∞)
          fun x : PhaseSpace n × ConfigSpace l ↦ (x.1, t₀, x.2)).contDiffOn)
        fun x hx ↦ ⟨trivial, ht₀_Icc, (hUI hx).2⟩
    have hcd1 : ContDiffOn ℝ (r : ℕ∞)
        (fun x ↦ Φ_H_step x - (x.1 + Δt • paramForcedHamiltonianVecField H 0 x.1 t₀ x.2)) U_S :=
      (hΦH_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r))).sub
        (contDiff_fst.contDiffOn.add (hvf0_cd.const_smul Δt))
    have hcd2 : ContDiffOn ℝ (r : ℕ∞) (fun x ↦ Δt • (F_t (Φ_H x) - F_t (id x))) U_S :=
      (hFt_Φ_r.sub hFt_id_r).const_smul Δt
    rw [heq_sum]
    exact (crNormOn_add_le hS hU_open hSU hcd1 hcd2).trans
      ((add_le_add hΦH_cons hsm_F).trans_eq (by ring))
  have hflow_cd : ContDiffOn ℝ (r : ℕ∞) (paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀) U_S :=
    ((contDiffOn_paramLagrangeDAlembertFlow hsys ht₀_Icc ht₁_Icc).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))).mono hUI
  have heu_cd : ContDiffOn ℝ (r : ℕ∞)
      (fun x ↦ x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2) U_S := by
    have hvf : ContDiffOn ℝ (r : ℕ∞)
        (fun x : PhaseSpace n × ConfigSpace l ↦ paramForcedHamiltonianVecField H f x.1 t₀ x.2)
        U_S :=
      ((contDiffOn_paramForcedHamiltonianVecField hsys.1 hsys.2.1 hsys.2.2.1 hsys.2.2.2.1).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).comp
        ((by fun_prop : ContDiff ℝ (r : ℕ∞)
          fun x : PhaseSpace n × ConfigSpace l ↦ (x.1, t₀, x.2)).contDiffOn)
        fun x hx ↦ ⟨trivial, ht₀_Icc, (hUI hx).2⟩
    exact contDiff_fst.contDiffOn.add (hvf.const_smul Δt)
  have htri := crNormOn_sub_triangle hS hU_open hSU hLT_cd heu_cd hflow_cd
  have heu_neg : crNormOn r S (fun x ↦
      (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2) -
        paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x) ≤ C_eu * Δt ^ 2 := by
    have hneg : (fun x ↦ (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2) -
        paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x) =
        fun x ↦ -(paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x -
          (x.1 + Δt • paramForcedHamiltonianVecField H f x.1 t₀ x.2)) := funext fun _ ↦ by abel
    rw [hneg, crNormOn_neg]
    exact hCeu Δt hΔt.1.le hΔt_T t₀ ht₀
  refine ⟨hLT_cd, ?_, fun x hx ↦ ?_⟩
  · calc crNormOn r S (fun x ↦ paramLieTrotterStep H f (t₀ + Δt) t₀ x -
          paramLagrangeDAlembertFlow T H f (t₀ + Δt) t₀ x)
      _ ≤ _ := htri
      _ ≤ (M_H + C_comp * C_H) * Δt ^ 2 + C_eu * Δt ^ 2 := add_le_add hLT_eu heu_neg
      _ = M_S * Δt ^ 2 := by dsimp only [M_S]; ring
  · have hdΦ_step : DifferentiableAt ℝ Φ_H_step x :=
      ((hΦH_cd.of_le (Nat.cast_le.mpr (by omega))).contDiffAt
        (hU_open.mem_nhds (hSU hx))).differentiableAt one_ne_zero
    have hdΦ : DifferentiableAt ℝ Φ_H x :=
      ((hΦH_aug_cd.of_le (Nat.cast_le.mpr (by omega))).contDiffAt
        (hU_open.mem_nhds (hSU hx))).differentiableAt one_ne_zero
    have hdk : DifferentiableAt ℝ kick (Φ_H x) :=
      ((hkick_cd.of_le (Nat.cast_le.mpr (by omega))).contDiffAt
        ((isOpen_univ.prod hsys.2.1).mem_nhds (hΦH_maps_Ω (hSU hx)))).differentiableAt one_ne_zero
    have hfd_k : ‖fderiv ℝ kick (Φ_H x)‖ ≤ 1 + B_F * Δt := by
      have hdf : DifferentiableAt ℝ F_t (Φ_H x) :=
        ((hFt_cd_V.of_le (Nat.cast_le.mpr (by omega))).contDiffAt
          (hV_open.mem_nhds (hKV (hΦH_K x hx)))).differentiableAt one_ne_zero
      have heq_k : kick = ⇑fstCLM + Δt • F_t := rfl
      rw [heq_k, fderiv_add fstCLM.differentiableAt (hdf.const_smul Δt), fstCLM.fderiv,
        fderiv_const_smul hdf]
      have hfd_Ft : ‖fderiv ℝ F_t (Φ_H x)‖ ≤ B_F := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hBF 1 (by omega) t₀ ht₀_Icc (Φ_H x) (hΦH_K x hx)
      have hsm : ‖Δt • fderiv ℝ F_t (Φ_H x)‖ ≤ B_F * Δt := by
        rw [norm_smul, Real.norm_of_nonneg hΔt.1.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hfd_Ft hΔt.1.le
      exact (norm_add_le _ _).trans (add_le_add hfst_norm hsm)
    have hfd_comp : fderiv ℝ (paramLieTrotterStep H f (t₀ + Δt) t₀) x =
        (fderiv ℝ kick (Φ_H x)).comp (fderiv ℝ Φ_H x) := by
      rw [hLT_eq]; exact (hdk.hasFDerivAt.comp x hdΦ.hasFDerivAt).fderiv
    have hstab_x : ‖fderiv ℝ Φ_H x‖ ≤ 1 + L_H * Δt := by
      have h := hΦH_stab x hx
      rw [abs_of_pos hΔt.1] at h
      exact norm_fderiv_augOneStep_le hdΦ_step (by linarith [mul_pos hLH_pos hΔt.1]) h
    rw [hfd_comp]
    calc ‖(fderiv ℝ kick (Φ_H x)).comp (fderiv ℝ Φ_H x)‖
      _ ≤ ‖fderiv ℝ kick (Φ_H x)‖ * ‖fderiv ℝ Φ_H x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 + B_F * Δt) * (1 + L_H * Δt) :=
          mul_le_mul hfd_k hstab_x (norm_nonneg _)
            (add_nonneg zero_le_one (mul_nonneg hBF_pos.le hΔt.1.le))
      _ = 1 + (B_F + L_H + B_F * L_H * Δt) * Δt := by ring
      _ ≤ 1 + (B_F + L_H + B_F * L_H * δ_S) * Δt := by gcongr; exact hΔt.1.le
      _ = 1 + L_S * Δt := rfl

/-- Global $O(\Delta t)$ $C^r(K)$ convergence of the parametric Lie-Trotter splitting integrator
`paramLieTrotterStep` on compact `K ⊆ PhaseSpace n × I`. -/
theorem exists_crNormOn_paramLieTrotterStep_convergence {n l r : ℕ} {T : ℝ}
    {I : Set (ConfigSpace l)} {H : PhaseSpace n × ℝ × ConfigSpace l → ℝ}
    {f : PhaseSpace n × ℝ × ConfigSpace l → ConfigSpace n}
    (hsys : IsRegularParamForcedHamiltonianSystem r T I H f)
    {K : Set (PhaseSpace n × ConfigSpace l)} (hK : IsCompact K) (hKI : K ⊆ Set.univ ×ˢ I) :
    ∃ (C_K Δt_K : ℝ), 0 < C_K ∧ 0 < Δt_K ∧
      ∀ Δt ∈ Set.Ioo 0 (min Δt_K T), ∀ k ≤ ⌊T / Δt⌋₊,
        crNormOn r K (fun x ↦ (oneStepIter (augOneStep (paramLieTrotterStep H f)) Δt k x).1 -
          paramLagrangeDAlembertFlow T H f ((k : ℝ) * Δt) 0 x) ≤ C_K * Δt :=
  crNormOn_paramHam_oneStep_convergence_local hsys
    (fun _ hS hSI ↦ by
      obtain ⟨U_S, δ_S, M_S, L_S, hU, hSU, _, hδ, hM, hL, hmain⟩ :=
        exists_crNormOn_paramLieTrotterStep_consistency_stability hsys hS hSI
      exact ⟨U_S, δ_S, M_S, L_S, hU, hSU, hδ, hM, hL, hmain⟩)
    hK hKI

end ParametricLieTrotterConvergence

end Papers.arxiv_2608_19688
end
end
