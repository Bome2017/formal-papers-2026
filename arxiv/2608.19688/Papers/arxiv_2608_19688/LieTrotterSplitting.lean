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
public import Papers.arxiv_2608_19688.ImplicitEulerSplitting
public import Papers.arxiv_2608_19688.OneStepErrorBounds

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Symplectic Euler, Forcing Euler Kick, Lie-Trotter Splitting, and Convergence

Formalization of the conservative symplectic Euler integrator (`symplecticEulerStep`), explicit
forcing Euler kick (`forcingEulerStep`, Eq. 3.10), and Lie-Trotter splitting integrator
(`lieTrotterStep`, Eq. 2.14) on `PhaseSpace n`, together with:
- Exact symplecticity of `symplecticEulerStep` wrt `TauCeti.stdSymplecticForm`;
- Exact LDE-map representation `forcingEulerStep f t₁ t₀ ∈ LdeMapSet n r`;
- Remark (Section 2.4, `main.tex` line 568) local $O(\Delta t^2)$ $C^r(S)$ consistency against
  `lagrangeDAlembertFlow` and $1 + L_S \Delta t$ Jacobian stability for both `generalLdeStep` and
  `lieTrotterStep`;
- Local-step $O(\Delta t)$ global $C^r(K)$ convergence of both integrators under
  `IsRegularForcedHamiltonianSystem`.

## Main declarations

- **Symplectic Euler and exact symplecticity**: `symplecticEulerStep`,
  `symplecticEulerStep_def`, `symplecticEulerStep_self`,
  `stdSymplecticForm_fderiv_symplecticEulerStep`, `exists_isOpen_symplectic_symplecticEulerStep`.
- **Forcing Euler kick (Eq. 3.10)**: `forcingEulerStep`, `forcingEulerStep_def`,
  `forcingEulerStep_fst`, `forcingEulerStep_snd`, `forcingEulerStep_self`,
  `generalLdeStep_zero_ham`, `forcingEulerStep_eq_ldeMap`, `forcingEulerStep_mem_ldeMapSet`.
- **Lie-Trotter splitting (Eq. 2.14)**: `lieTrotterStep`, `lieTrotterStep_def`,
  `lieTrotterStep_self`.
- **Consistency, stability, and $C^r(K)$ convergence (Section 2.4 Remark)**:
  `exists_crNormOn_generalLdeStep_consistency_stability`,
  `exists_crNormOn_lieTrotterStep_consistency_stability`,
  `exists_crNormOn_generalLdeStep_convergence`, `exists_crNormOn_lieTrotterStep_convergence`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- Split subsystems and Eq. (2.14) `\label{eq:Lie-Trotter splitting method}` (`main.tex`
  lines 363–394): `symplecticEulerStep`, `forcingEulerStep`, `generalLdeStep_zero_ham`,
  `lieTrotterStep`.
- Section 2.4 Remark (`main.tex` line 568):
  `exists_crNormOn_generalLdeStep_consistency_stability`,
  `exists_crNormOn_lieTrotterStep_consistency_stability`,
  `exists_crNormOn_generalLdeStep_convergence`, `exists_crNormOn_lieTrotterStep_convergence`.
- Symplecticity of $\Phi^H$ and Eq. (3.10) (`main.tex` lines 776–781):
  `stdSymplecticForm_fderiv_symplecticEulerStep`, `exists_isOpen_symplectic_symplecticEulerStep`,
  `forcingEulerStep_eq_ldeMap`, `forcingEulerStep_mem_ldeMapSet`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology Pointwise

namespace Papers.arxiv_2608_19688

/-! ### 1. Symplectic Euler Step and Exact Symplecticity -/

section SymplecticEuler

/-- Symplectic Euler integrator `Φ^H_{t₁, t₀} := generalLdeStep H 0 t₁ t₀` for the conservative
Hamiltonian subsystem `ż = X_{H, 0}(z, t)`. -/
@[expose] noncomputable def symplecticEulerStep {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) : PhaseSpace n :=
  generalLdeStep H 0 t₁ t₀ z₀

theorem symplecticEulerStep_def {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) :
    symplecticEulerStep H t₁ t₀ z₀ = generalLdeStep H 0 t₁ t₀ z₀ := rfl

/-- Zero-step identity `symplecticEulerStep H t₀ t₀ z = z`. -/
@[simp, grind =] theorem symplecticEulerStep_self {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (t₀ : ℝ) (z : PhaseSpace n) : symplecticEulerStep H t₀ t₀ z = z :=
  generalLdeStep_self H 0 t₀ z

/-- **Exact symplecticity of `symplecticEulerStep`**: wherever `Φ := symplecticEulerStep H
(t₀ + Δt) t₀` satisfies the implicit Euler equations on an open set `U_S` around `z`, is
differentiable at `z`, and `H(·, t₀)` is $C^2$ around `((Φ z).1, z.2)`, `fderiv ℝ Φ z` preserves
`TauCeti.stdSymplecticForm`. -/
theorem stdSymplecticForm_fderiv_symplecticEulerStep {n : ℕ} {H : PhaseSpace n × ℝ → ℝ}
    {t₀ Δt : ℝ} {U_S : Set (PhaseSpace n)} (hU : IsOpen U_S) {z : PhaseSpace n} (hz : z ∈ U_S)
    (hstep : ∀ y ∈ U_S, IsGeneralLdeEulerStep H 0 t₀ Δt y (symplecticEulerStep H (t₀ + Δt) t₀ y))
    (hΦ_diff : DifferentiableAt ℝ (symplecticEulerStep H (t₀ + Δt) t₀) z)
    (hH_at : ContDiffAt ℝ 2 (fun w : PhaseSpace n ↦ H (w, t₀))
      ((symplecticEulerStep H (t₀ + Δt) t₀ z).1, z.2)) :
    ∀ u w : PhaseSpace n,
      TauCeti.stdSymplecticForm
        (fderiv ℝ (symplecticEulerStep H (t₀ + Δt) t₀) z u)
        (fderiv ℝ (symplecticEulerStep H (t₀ + Δt) t₀) z w) =
        TauCeti.stdSymplecticForm u w := by
  let Φ : PhaseSpace n → PhaseSpace n := symplecticEulerStep H (t₀ + Δt) t₀
  let q₁ : PhaseSpace n → ConfigSpace n := fun y ↦ (Φ y).1
  let p₁ : PhaseSpace n → ConfigSpace n := fun y ↦ (Φ y).2
  let Ψ : PhaseSpace n → PhaseSpace n := fun y ↦ (q₁ y, y.2)
  let S₁ : PhaseSpace n → ℝ := fun x ↦ Δt * H (x, t₀)
  have hS₁ : ContDiffAt ℝ 2 S₁ (Ψ z) := contDiffAt_const.mul hH_at
  have hS₁_fderiv : DifferentiableAt ℝ (fderiv ℝ S₁) (Ψ z) :=
    (hS₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hΨ_diff : DifferentiableAt ℝ Ψ z :=
    (ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace n)).differentiableAt.comp z hΦ_diff
      |>.prodMk differentiableAt_snd
  have hq₁_diff : DifferentiableAt ℝ q₁ z :=
    (ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace n)).differentiableAt.comp z hΦ_diff
  have hp₁_diff : DifferentiableAt ℝ p₁ z :=
    (ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace n)).differentiableAt.comp z hΦ_diff
  let dualInv :=
    (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm.toLinearIsometry.toContinuousLinearMap
  let projP : (PhaseSpace n →L[ℝ] ℝ) →L[ℝ] ConfigSpace n :=
    dualInv.comp ((ContinuousLinearMap.compL ℝ (ConfigSpace n) (PhaseSpace n) ℝ).flip
      (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)))
  let projQ : (PhaseSpace n →L[ℝ] ℝ) →L[ℝ] ConfigSpace n :=
    dualInv.comp ((ContinuousLinearMap.compL ℝ (ConfigSpace n) (PhaseSpace n) ℝ).flip
      (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)))
  have hprojP_inner : ∀ (L : PhaseSpace n →L[ℝ] ℝ) (v : ConfigSpace n),
      ⟪projP L, v⟫_ℝ = L (0, v) := fun L v ↦ by
    simp [projP, dualInv]
  have hprojQ_inner : ∀ (L : PhaseSpace n →L[ℝ] ℝ) (v : ConfigSpace n),
      ⟪projQ L, v⟫_ℝ = L (v, 0) := fun L v ↦ by
    simp [projQ, dualInv]
  have hS₁_nhds : ∀ᶠ x in 𝓝 (Ψ z), DifferentiableAt ℝ S₁ x := by
    obtain ⟨u, hu_mem, hu_cd⟩ := hS₁.contDiffOn (m := 2) (by norm_num) (by simp)
    obtain ⟨V, hVu, hV_open, hVz⟩ := mem_nhds_iff.mp hu_mem
    filter_upwards [hV_open.mem_nhds hVz] with x hx
    exact ((hu_cd.mono hVu).contDiffAt (hV_open.mem_nhds hx)).differentiableAt (by norm_num)
  have hΦ_cont_Ψ : Filter.Tendsto Ψ (𝓝 z) (𝓝 (Ψ z)) := hΨ_diff.continuousAt.tendsto
  have hq_ev : (fun y ↦ q₁ y - y.1) =ᶠ[𝓝 z] fun y ↦ projP (fderiv ℝ S₁ (Ψ y)) := by
    filter_upwards [hU.mem_nhds hz, hΦ_cont_Ψ hS₁_nhds] with y hy hyS
    have hyS' : DifferentiableAt ℝ S₁ (Ψ y) := hyS
    by_cases hdt : Δt = 0
    · have hS0 : S₁ = 0 := funext fun _ ↦ by simp [S₁, hdt]
      have hq0 : q₁ y - y.1 = 0 := by
        dsimp only [q₁, Φ]; rw [sub_eq_zero]; simp [hdt]
      simp [hq0, hS0]
    · have hs1 := ((isGeneralLdeEulerStep_iff _ _ _ _ _ _).mp (hstep y hy)).1
      have hfd_p_at : HasFDerivAt (fun p ↦ S₁ (q₁ y, p))
          ((fderiv ℝ S₁ (Ψ y)).comp (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)))
          y.2 :=
        hyS'.hasFDerivAt.comp y.2
          ((hasFDerivAt_const (q₁ y) y.2).prodMk (hasFDerivAt_id y.2))
      have hdiff_p : DifferentiableAt ℝ (fun p ↦ S₁ (q₁ y, p)) y.2 := hfd_p_at.differentiableAt
      have hfd_p : fderiv ℝ (fun p ↦ S₁ (q₁ y, p)) y.2 =
          (fderiv ℝ S₁ (Ψ y)).comp (ContinuousLinearMap.inr ℝ (ConfigSpace n) (ConfigSpace n)) :=
        hfd_p_at.fderiv
      have hs1' : q₁ y - y.1 = Δt • gradVec (fun p ↦ H ((q₁ y, p), t₀)) y.2 :=
        sub_eq_iff_eq_add'.mpr hs1
      have hdiff_H : DifferentiableAt ℝ (fun p ↦ H ((q₁ y, p), t₀)) y.2 := by
        have heq_H : (fun p ↦ H ((q₁ y, p), t₀)) = fun p ↦ Δt⁻¹ * S₁ (q₁ y, p) :=
          funext fun p ↦ by dsimp only [S₁]; field_simp [hdt]
        rw [heq_H]; exact hdiff_p.const_mul Δt⁻¹
      rw [hs1', ← gradVec_const_smul Δt hdiff_H]
      apply ext_inner_right ℝ; intro v
      rw [hprojP_inner, inner_gradVec_left, hfd_p, ContinuousLinearMap.comp_apply]
      rfl
  have hp_ev : (fun y ↦ y.2 - p₁ y) =ᶠ[𝓝 z] fun y ↦ projQ (fderiv ℝ S₁ (Ψ y)) := by
    filter_upwards [hU.mem_nhds hz, hΦ_cont_Ψ hS₁_nhds] with y hy hyS
    have hyS' : DifferentiableAt ℝ S₁ (Ψ y) := hyS
    by_cases hdt : Δt = 0
    · have hS0 : S₁ = 0 := funext fun _ ↦ by simp [S₁, hdt]
      have hp0 : y.2 - p₁ y = 0 := by
        dsimp only [p₁, Φ]; rw [sub_eq_zero]; simp [hdt]
      simp [hp0, hS0]
    · have hs2 := ((isGeneralLdeEulerStep_iff _ _ _ _ _ _).mp (hstep y hy)).2
      have hinl_eq : (ContinuousLinearMap.id ℝ (ConfigSpace n)).prod
          (0 : ConfigSpace n →L[ℝ] ConfigSpace n) =
          ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n) := by ext <;> simp
      have hfd_q_at : HasFDerivAt (fun q ↦ S₁ (q, y.2))
          ((fderiv ℝ S₁ (Ψ y)).comp (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)))
          (q₁ y) := by
        rw [← hinl_eq]
        exact hyS'.hasFDerivAt.comp (q₁ y)
          ((hasFDerivAt_id (𝕜 := ℝ) (q₁ y)).prodMk (hasFDerivAt_const (𝕜 := ℝ) y.2 (q₁ y)))
      have hdiff_q : DifferentiableAt ℝ (fun q ↦ S₁ (q, y.2)) (q₁ y) := hfd_q_at.differentiableAt
      have hfd_q : fderiv ℝ (fun q ↦ S₁ (q, y.2)) (q₁ y) =
          (fderiv ℝ S₁ (Ψ y)).comp (ContinuousLinearMap.inl ℝ (ConfigSpace n) (ConfigSpace n)) :=
        hfd_q_at.fderiv
      have hs2' : y.2 - p₁ y = Δt • gradVec (fun q ↦ H ((q, y.2), t₀)) (q₁ y) := by
        dsimp only [p₁, q₁, Φ] at hs2 ⊢
        rw [hs2, Pi.zero_apply, add_zero, smul_neg]
        abel
      have hdiff_H : DifferentiableAt ℝ (fun q ↦ H ((q, y.2), t₀)) (q₁ y) := by
        have heq_H : (fun q ↦ H ((q, y.2), t₀)) = fun q ↦ Δt⁻¹ * S₁ (q, y.2) :=
          funext fun q ↦ by dsimp only [S₁]; field_simp [hdt]
        rw [heq_H]; exact hdiff_q.const_mul Δt⁻¹
      rw [hs2', ← gradVec_const_smul Δt hdiff_H]
      apply ext_inner_right ℝ; intro v
      rw [hprojQ_inner, inner_gradVec_left, hfd_q, ContinuousLinearMap.comp_apply]
      rfl
  have hcomp_fd : fderiv ℝ (fun y ↦ fderiv ℝ S₁ (Ψ y)) z =
      (fderiv ℝ (fderiv ℝ S₁) (Ψ z)).comp (fderiv ℝ Ψ z) :=
    (hS₁_fderiv.hasFDerivAt.comp z hΨ_diff.hasFDerivAt).fderiv
  have hq_der : fderiv ℝ (fun y ↦ q₁ y - y.1) z =
      projP.comp ((fderiv ℝ (fderiv ℝ S₁) (Ψ z)).comp (fderiv ℝ Ψ z)) :=
    hq_ev.fderiv_eq.trans
      (projP.hasFDerivAt.comp z (hS₁_fderiv.hasFDerivAt.comp z hΨ_diff.hasFDerivAt)).fderiv
  have hp_der : fderiv ℝ (fun y ↦ y.2 - p₁ y) z =
      projQ.comp ((fderiv ℝ (fderiv ℝ S₁) (Ψ z)).comp (fderiv ℝ Ψ z)) :=
    hp_ev.fderiv_eq.trans
      (projQ.hasFDerivAt.comp z (hS₁_fderiv.hasFDerivAt.comp z hΨ_diff.hasFDerivAt)).fderiv
  have hDΦ_split : ∀ v : PhaseSpace n,
      (fderiv ℝ Φ z v).1 = fderiv ℝ q₁ z v ∧ (fderiv ℝ Φ z v).2 = fderiv ℝ p₁ z v := fun v ↦ by
    have h1 : fderiv ℝ q₁ z =
        (ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace n)).comp (fderiv ℝ Φ z) :=
      ((ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace n)).hasFDerivAt.comp z
        hΦ_diff.hasFDerivAt).fderiv
    have h2 : fderiv ℝ p₁ z =
        (ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace n)).comp (fderiv ℝ Φ z) :=
      ((ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace n)).hasFDerivAt.comp z
        hΦ_diff.hasFDerivAt).fderiv
    exact ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
  have hDΨ_split : ∀ v : PhaseSpace n, fderiv ℝ Ψ z v = ((fderiv ℝ Φ z v).1, v.2) := fun v ↦ by
    have h1 : HasFDerivAt Ψ ((fderiv ℝ q₁ z).prod
        (ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace n))) z :=
      hq₁_diff.hasFDerivAt.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    rw [h1.fderiv]; exact Prod.ext (hDΦ_split v).1.symm rfl
  have hbilin : ∀ u₁ u₂ : PhaseSpace n,
      ⟪(fderiv ℝ Φ z u₁).1 - u₁.1, u₂.2⟫_ℝ + ⟪u₁.2 - (fderiv ℝ Φ z u₁).2, (fderiv ℝ Φ z u₂).1⟫_ℝ =
        fderiv ℝ (fderiv ℝ S₁) (Ψ z) (fderiv ℝ Ψ z u₁) (fderiv ℝ Ψ z u₂) := by
    intro u₁ u₂
    have hfq : fderiv ℝ (fun y ↦ q₁ y - y.1) z u₁ = (fderiv ℝ Φ z u₁).1 - u₁.1 := by
      have h : fderiv ℝ (fun y ↦ q₁ y - y.1) z =
          fderiv ℝ q₁ z - ContinuousLinearMap.fst ℝ (ConfigSpace n) (ConfigSpace n) :=
        (hq₁_diff.hasFDerivAt.sub (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).fderiv
      rw [h]; simp [(hDΦ_split u₁).1]
    have hfp : fderiv ℝ (fun y ↦ y.2 - p₁ y) z u₁ = u₁.2 - (fderiv ℝ Φ z u₁).2 := by
      have h : fderiv ℝ (fun y ↦ y.2 - p₁ y) z =
          ContinuousLinearMap.snd ℝ (ConfigSpace n) (ConfigSpace n) - fderiv ℝ p₁ z :=
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub hp₁_diff.hasFDerivAt).fderiv
      rw [h]; simp [(hDΦ_split u₁).2]
    rw [← hfq, ← hfp, hq_der, hp_der]
    simp only [ContinuousLinearMap.comp_apply, hprojP_inner, hprojQ_inner]
    rw [← map_add]
    congr 1; rw [hDΨ_split u₂]; ext <;> simp
  intro u w
  have hsym := hS₁.isSymmSndFDerivAt (by norm_num) (fderiv ℝ Ψ z u) (fderiv ℝ Ψ z w)
  have heq_uw := (hbilin u w).trans (hsym.trans (hbilin w u).symm)
  simp only [TauCeti.stdSymplecticForm_apply, inner_sub_left] at heq_uw ⊢
  have hc1 : ⟪(fderiv ℝ Φ z u).1, w.2⟫_ℝ = ⟪w.2, (fderiv ℝ Φ z u).1⟫_ℝ := real_inner_comm _ _
  have hc2 : ⟪u.2, (fderiv ℝ Φ z w).1⟫_ℝ = ⟪(fderiv ℝ Φ z w).1, u.2⟫_ℝ := real_inner_comm _ _
  have hc4 : ⟪(fderiv ℝ Φ z w).2, (fderiv ℝ Φ z u).1⟫_ℝ =
      ⟪(fderiv ℝ Φ z u).1, (fderiv ℝ Φ z w).2⟫_ℝ := real_inner_comm _ _
  have hc5 : ⟪u.2, w.1⟫_ℝ = ⟪w.1, u.2⟫_ℝ := real_inner_comm _ _
  linarith

/-- On any compact set `S`, under `H ∈ C^{r+2}` on `Set.univ ×ˢ Set.Icc 0 T`, there exist an open
neighborhood `U_S ⊇ S` and step bound `δ_S > 0` such that `symplecticEulerStep H (t₀ + Δt) t₀`
is `C^{r+1}` and everywhere symplectic on `U_S` for all `|Δt| < δ_S` and `t₀ ∈ [0, T]`. -/
theorem exists_isOpen_symplectic_symplecticEulerStep {n r : ℕ} {T : ℝ} (hT : 0 < T)
    {H : PhaseSpace n × ℝ → ℝ}
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ Set.Icc 0 T))
    {S : Set (PhaseSpace n)} (hS : IsCompact S) :
    ∃ (U_S : Set (PhaseSpace n)) (δ_S : ℝ), IsOpen U_S ∧ S ⊆ U_S ∧ 0 < δ_S ∧
      ∀ Δt ∈ Set.Ioo (-δ_S) δ_S, ∀ t₀ ∈ Set.Icc 0 T,
        ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (symplecticEulerStep H (t₀ + Δt) t₀) U_S ∧
        ∀ z ∈ U_S, ∀ u w : PhaseSpace n,
          TauCeti.stdSymplecticForm
            (fderiv ℝ (symplecticEulerStep H (t₀ + Δt) t₀) z u)
            (fderiv ℝ (symplecticEulerStep H (t₀ + Δt) t₀) z w) =
            TauCeti.stdSymplecticForm u w := by
  obtain ⟨U_S, δ_S, _, _, _, hU_open, hSU, hδS, _, _, _, hmain⟩ :=
    exists_generalLdeStep_local_bounds hT hH (contDiffOn_const :
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (0 : PhaseSpace n × ℝ → ConfigSpace n) _) hS
  refine ⟨U_S, δ_S, hU_open, hSU, hδS, fun Δt hΔt t₀ ht₀ ↦ ?_⟩
  obtain ⟨hstep, hcd, _⟩ := hmain Δt hΔt t₀ ht₀
  refine ⟨hcd, fun z hz u w ↦ ?_⟩
  have hΦ_diff : DifferentiableAt ℝ (symplecticEulerStep H (t₀ + Δt) t₀) z :=
    ((hcd.of_le (by exact_mod_cast (by omega : 1 ≤ r + 1))).contDiffAt
      (hU_open.mem_nhds hz)).differentiableAt one_ne_zero
  have hH_at : ContDiffAt ℝ 2 (fun w : PhaseSpace n ↦ H (w, t₀))
      ((symplecticEulerStep H (t₀ + Δt) t₀ z).1, z.2) := by
    have hin : ContDiff ℝ 2 (fun w : PhaseSpace n ↦ (w, t₀)) := contDiff_id.prodMk contDiff_const
    have hcon : ContDiffOn ℝ 2 (fun w : PhaseSpace n ↦ H (w, t₀)) Set.univ :=
      (hH.of_le (WithTop.coe_le_coe.mpr (by norm_cast; omega))).comp hin.contDiffOn
        fun _ _ ↦ ⟨trivial, ht₀⟩
    exact hcon.contDiffAt (isOpen_univ.mem_nhds trivial)
  exact stdSymplecticForm_fderiv_symplecticEulerStep hU_open hz hstep hΦ_diff hH_at u w

end SymplecticEuler

/-! ### 2. Explicit Forcing Euler Kick and Lie-Trotter Splitting (Eqs. 2.14, 3.10) -/

section ForcingAndLieTrotter

/-- Explicit forcing Euler kick `Φ^f_{t₁, t₀}(q, p) = (q, p + (t₁ - t₀) • f((q, p), t₀))`
for the non-conservative subsystem `q̇ = 0, ṗ = f(q, p, t)`. -/
@[expose] noncomputable def forcingEulerStep {n : ℕ}
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) : PhaseSpace n :=
  (z₀.1, z₀.2 + (t₁ - t₀) • f (z₀, t₀))

theorem forcingEulerStep_def {n : ℕ} (f : PhaseSpace n × ℝ → ConfigSpace n)
    (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) :
    forcingEulerStep f t₁ t₀ z₀ = (z₀.1, z₀.2 + (t₁ - t₀) • f (z₀, t₀)) := rfl

@[simp, grind =] theorem forcingEulerStep_fst {n : ℕ} (f : PhaseSpace n × ℝ → ConfigSpace n)
    (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) : (forcingEulerStep f t₁ t₀ z₀).1 = z₀.1 := rfl

@[simp, grind =] theorem forcingEulerStep_snd {n : ℕ} (f : PhaseSpace n × ℝ → ConfigSpace n)
    (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) :
    (forcingEulerStep f t₁ t₀ z₀).2 = z₀.2 + (t₁ - t₀) • f (z₀, t₀) := rfl

@[simp, grind =] theorem forcingEulerStep_self {n : ℕ} (f : PhaseSpace n × ℝ → ConfigSpace n)
    (t₀ : ℝ) (z₀ : PhaseSpace n) : forcingEulerStep f t₀ t₀ z₀ = z₀ := by
  ext <;> simp

/-- For zero Hamiltonian `H = 0`, `generalLdeStep 0 f t₁ t₀` coincides everywhere with
`forcingEulerStep f t₁ t₀`. -/
@[simp] theorem generalLdeStep_zero_ham {n : ℕ} (f : PhaseSpace n × ℝ → ConfigSpace n)
    (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) :
    generalLdeStep (0 : PhaseSpace n × ℝ → ℝ) f t₁ t₀ z₀ = forcingEulerStep f t₁ t₀ z₀ := by
  have hsp := generalLdeStep_spec_of_contraction (0 : PhaseSpace n × ℝ → ℝ) f t₁ t₀ z₀ zero_lt_one
    (fun q₁ _ ↦ by simp [gradVec_const])
    (fun q₁ _ q₂ _ ↦ by simp [gradVec_const, dist_nonneg])
  have hq : (generalLdeStep (0 : PhaseSpace n × ℝ → ℝ) f t₁ t₀ z₀).1 = z₀.1 :=
    (hsp.2.2 z₀.1 (Metric.mem_closedBall_self zero_le_one) (by simp [gradVec_const])).symm
  refine Prod.ext hq ?_
  rw [generalLdeStep_snd, hq]
  simp [gradVec_const, forcingEulerStep_snd]

/-- Exact LDE-map representation (Eq. 3.10): `Φ^f_{t₁, t₀} = LDE_{0, 0, (t₁ - t₀) • f(·, t₀)}`. -/
theorem forcingEulerStep_eq_ldeMap {n : ℕ} (f : PhaseSpace n × ℝ → ConfigSpace n)
    (t₁ t₀ : ℝ) :
    forcingEulerStep f t₁ t₀ = ldeMap 0 0 (fun z ↦ (t₁ - t₀) • f (z, t₀)) := by
  funext z; ext <;> simp [ldeMap_def]

/-- Whenever `z ↦ f (z, t₀)` is $C^r$, `forcingEulerStep f t₁ t₀` belongs to `LdeMapSet n r`. -/
theorem forcingEulerStep_mem_ldeMapSet {n r : ℕ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (t₁ t₀ : ℝ) (hf : ContDiff ℝ (r : ℕ∞) (fun z ↦ f (z, t₀))) :
    forcingEulerStep f t₁ t₀ ∈ LdeMapSet n r := by
  rw [forcingEulerStep_eq_ldeMap]
  exact ⟨0, 0, fun z ↦ (t₁ - t₀) • f (z, t₀), contDiff_const, contDiff_const,
    hf.const_smul (t₁ - t₀), rfl⟩

/-- Lie-Trotter splitting integrator `Φ^{LT}_{t₁, t₀} := Φ^f_{t₁, t₀} ∘ Φ^H_{t₁, t₀}` (Eq. 2.14)
on `PhaseSpace n`. -/
@[expose] noncomputable def lieTrotterStep {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) : PhaseSpace n :=
  forcingEulerStep f t₁ t₀ (symplecticEulerStep H t₁ t₀ z₀)

theorem lieTrotterStep_def {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) :
    lieTrotterStep H f t₁ t₀ z₀ = forcingEulerStep f t₁ t₀ (symplecticEulerStep H t₁ t₀ z₀) := rfl

@[simp, grind =] theorem lieTrotterStep_self {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t₀ : ℝ) (z₀ : PhaseSpace n) :
    lieTrotterStep H f t₀ t₀ z₀ = z₀ := by
  simp [lieTrotterStep]

end ForcingAndLieTrotter

/-! ### 3. Local Consistency, Stability, and $C^r(K)$ Convergence (Section 2.4 Remark) -/

section ConsistencyStabilityAndConvergence

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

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

/-- Local $O(\Delta t^2)$ $C^r(S)$ consistency against `lagrangeDAlembertFlow` and
$1 + L_S \Delta t$ Jacobian stability for the general Lagrange-d'Alembert-Euler scheme (Section 2.4
Remark, `main.tex` line 568). -/
theorem exists_crNormOn_generalLdeStep_consistency_stability {n r : ℕ} {T : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hsys : IsRegularForcedHamiltonianSystem r T H f)
    {S : Set (PhaseSpace n)} (hS : IsCompact S) :
    ∃ (U_S : Set (PhaseSpace n)) (δ_S M_S L_S : ℝ),
      IsOpen U_S ∧ S ⊆ U_S ∧ 0 < δ_S ∧ 0 < M_S ∧ 0 < L_S ∧
      ∀ Δt ∈ Set.Ioo 0 (min δ_S T), ∀ t₀ ∈ Set.Icc 0 (T - Δt),
        ContDiffOn ℝ (r : ℕ∞) (generalLdeStep H f (t₀ + Δt) t₀) U_S ∧
        crNormOn r S (fun z ↦ generalLdeStep H f (t₀ + Δt) t₀ z -
          lagrangeDAlembertFlow T H f (t₀ + Δt) t₀ z) ≤ M_S * Δt ^ 2 ∧
        (∀ z ∈ S, ‖fderiv ℝ (generalLdeStep H f (t₀ + Δt) t₀) z‖ ≤ 1 + L_S * Δt) := by
  obtain ⟨U_S, δ_S, M_1, L_S, _, hU_open, hSU, hδS_pos, hM1_pos, hLS_pos, _, hgen⟩ :=
    exists_generalLdeStep_local_bounds hsys.1 hsys.2.1 hsys.2.2.1 hS
  obtain ⟨C_eu, hCeu_pos, hCeu⟩ :=
    exists_crNormOn_odeTimeFlow_sub_euler_le hsys.isRegularGlobalOde hS
  refine ⟨U_S, δ_S, M_1 + C_eu, L_S, hU_open, hSU, hδS_pos, add_pos hM1_pos hCeu_pos, hLS_pos,
    fun Δt hΔt t₀ ht₀ ↦ ?_⟩
  have hΔt_neg : Δt ∈ Set.Ioo (-δ_S) δ_S :=
    ⟨by linarith [hδS_pos, hΔt.1], hΔt.2.trans_le (min_le_left _ _)⟩
  have hΔt_T : Δt ≤ T := hΔt.2.le.trans (min_le_right _ _)
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1, by linarith [ht₀.2, hΔt.1]⟩
  have ht₁_Icc : t₀ + Δt ∈ Set.Icc 0 T := ⟨by linarith [ht₀.1, hΔt.1], by linarith [ht₀.2]⟩
  obtain ⟨_, hΦ_cd, _, _, hcons, hstab⟩ := hgen Δt hΔt_neg t₀ ht₀_Icc
  have hΦ_r : ContDiffOn ℝ (r : ℕ∞) (generalLdeStep H f (t₀ + Δt) t₀) U_S :=
    hΦ_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hflow_cd : ContDiffOn ℝ (r : ℕ∞) (lagrangeDAlembertFlow T H f (t₀ + Δt) t₀) U_S :=
    ((contDiff_lagrangeDAlembertFlow hsys ht₀_Icc ht₁_Icc).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn
  have heu_cd : ContDiffOn ℝ (r : ℕ∞)
      (fun z ↦ z + Δt • forcedHamiltonianVecField H f z t₀) U_S := by
    have hvf : ContDiff ℝ (r : ℕ∞) (fun z ↦ forcedHamiltonianVecField H f z t₀) := by
      rw [← contDiffOn_univ]
      exact ((contDiffOn_forcedHamiltonianVecField hsys.1 hsys.2.1 hsys.2.2.1).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ _ ↦ ⟨trivial, ht₀_Icc⟩
    exact contDiffOn_id.add (hvf.contDiffOn.const_smul Δt)
  have htri := crNormOn_sub_triangle hS hU_open hSU hΦ_r heu_cd hflow_cd
  have heu_neg : crNormOn r S (fun z ↦ (z + Δt • forcedHamiltonianVecField H f z t₀) -
      lagrangeDAlembertFlow T H f (t₀ + Δt) t₀ z) ≤ C_eu * Δt ^ 2 := by
    have hneg : (fun z ↦ (z + Δt • forcedHamiltonianVecField H f z t₀) -
        lagrangeDAlembertFlow T H f (t₀ + Δt) t₀ z) =
        fun z ↦ -(lagrangeDAlembertFlow T H f (t₀ + Δt) t₀ z -
          (z + Δt • forcedHamiltonianVecField H f z t₀)) := funext fun _ ↦ by abel
    rw [hneg, crNormOn_neg]
    exact hCeu Δt hΔt.1.le hΔt_T t₀ ht₀
  refine ⟨hΦ_r, ?_, fun z hz ↦ ?_⟩
  · calc crNormOn r S (fun z ↦ generalLdeStep H f (t₀ + Δt) t₀ z -
          lagrangeDAlembertFlow T H f (t₀ + Δt) t₀ z)
      _ ≤ _ := htri
      _ ≤ M_1 * Δt ^ 2 + C_eu * Δt ^ 2 := add_le_add hcons heu_neg
      _ = (M_1 + C_eu) * Δt ^ 2 := by ring
  · simpa [abs_of_pos hΔt.1] using hstab z hz

/-- Global $O(\Delta t)$ $C^r(K)$ convergence of the implicit general Lagrange-d'Alembert-Euler
integrator on compact sets `K`. -/
theorem exists_crNormOn_generalLdeStep_convergence {n r : ℕ} {T : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hsys : IsRegularForcedHamiltonianSystem r T H f)
    {K : Set (PhaseSpace n)} (hK : IsCompact K) :
    ∃ (C_K Δt_K : ℝ), 0 < C_K ∧ 0 < Δt_K ∧
      ∀ Δt ∈ Set.Ioo 0 (min Δt_K T), ∀ k ≤ ⌊T / Δt⌋₊,
        crNormOn r K (fun z ↦ oneStepIter (generalLdeStep H f) Δt k z -
          lagrangeDAlembertFlow T H f ((k : ℝ) * Δt) 0 z) ≤ C_K * Δt :=
  crNormOn_oneStep_convergence_local hsys.isRegularGlobalOde
    (fun _ hS ↦ exists_crNormOn_generalLdeStep_consistency_stability hsys hS) hK

/-- Local $O(\Delta t^2)$ $C^r(S)$ consistency against `lagrangeDAlembertFlow` and
$1 + L_S \Delta t$ Jacobian stability for the Lie-Trotter splitting integrator `lieTrotterStep`
(Section 2.4 Remark, `main.tex` line 568). -/
theorem exists_crNormOn_lieTrotterStep_consistency_stability {n r : ℕ} {T : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hsys : IsRegularForcedHamiltonianSystem r T H f)
    {S : Set (PhaseSpace n)} (hS : IsCompact S) :
    ∃ (U_S : Set (PhaseSpace n)) (δ_S M_S L_S : ℝ),
      IsOpen U_S ∧ S ⊆ U_S ∧ 0 < δ_S ∧ 0 < M_S ∧ 0 < L_S ∧
      ∀ Δt ∈ Set.Ioo 0 (min δ_S T), ∀ t₀ ∈ Set.Icc 0 (T - Δt),
        ContDiffOn ℝ (r : ℕ∞) (lieTrotterStep H f (t₀ + Δt) t₀) U_S ∧
        crNormOn r S (fun z ↦ lieTrotterStep H f (t₀ + Δt) t₀ z -
          lagrangeDAlembertFlow T H f (t₀ + Δt) t₀ z) ≤ M_S * Δt ^ 2 ∧
        (∀ z ∈ S, ‖fderiv ℝ (lieTrotterStep H f (t₀ + Δt) t₀) z‖ ≤ 1 + L_S * Δt) := by
  obtain ⟨U_S, δ_H, M_H, L_H, C_H, hU_open, hSU, hδH_pos, hMH_pos, hLH_pos, hCH_pos, hsymp⟩ :=
    exists_generalLdeStep_local_bounds hsys.1 hsys.2.1 (contDiffOn_const :
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (0 : PhaseSpace n × ℝ → ConfigSpace n) _) hS
  obtain ⟨C_eu, hCeu_pos, hCeu⟩ :=
    exists_crNormOn_odeTimeFlow_sub_euler_le hsys.isRegularGlobalOde hS
  let K_dom : Set (PhaseSpace n) := Metric.cthickening 1 S
  let V_dom : Set (PhaseSpace n) := Metric.thickening 2 S
  have hK_comp : IsCompact K_dom := hS.cthickening
  have hV_open : IsOpen V_dom := Metric.isOpen_thickening
  have hKV : K_dom ⊆ V_dom := Metric.cthickening_subset_thickening
    (δ₁ := (⟨1, by positivity⟩ : NNReal)) (by change (1 : ℝ) < 2; norm_num) S
  let F_aug : PhaseSpace n × ℝ → PhaseSpace n := fun p ↦ (0, f p)
  have hF_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) F_aug (V_dom ×ˢ Set.Icc 0 T) :=
    (contDiffOn_const.prodMk hsys.2.2.1).mono (Set.prod_mono_left (Set.subset_univ _))
  obtain ⟨B_F, hBF_pos, hBF⟩ :=
    exists_uniform_iteratedFDeriv_slice_bound hsys.1 hK_comp hV_open hKV hF_cd
  let δ_S : ℝ := min δ_H (min (1 / C_H) 1)
  have hδS_pos : 0 < δ_S := lt_min hδH_pos (lt_min (div_pos zero_lt_one hCH_pos) zero_lt_one)
  let B_id : ℝ := crNormOn r S (id : PhaseSpace n → PhaseSpace n)
  let B_Phi : ℝ := B_id + C_H * δ_S
  have hBid_nn : 0 ≤ B_id := crNormOn_nonneg r S id
  have hBPhi_nn : 0 ≤ B_Phi := by dsimp only [B_Phi]; positivity
  let C_comp : ℝ := crCompDiffConst r B_F B_Phi B_id
  let M_S : ℝ := M_H + C_comp * C_H + C_eu
  let L_S : ℝ := B_F + L_H + B_F * L_H * δ_S
  have hCcomp_nn : 0 ≤ C_comp := crCompDiffConst_nonneg r hBF_pos.le hBPhi_nn hBid_nn
  have hMS_pos : 0 < M_S := by dsimp only [M_S]; positivity
  have hLS_pos : 0 < L_S := by dsimp only [L_S]; positivity
  refine ⟨U_S, δ_S, M_S, L_S, hU_open, hSU, hδS_pos, hMS_pos, hLS_pos, fun Δt hΔt t₀ ht₀ ↦ ?_⟩
  have hΔt_neg : Δt ∈ Set.Ioo (-δ_H) δ_H :=
    ⟨by linarith [hδH_pos, hΔt.1], hΔt.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hΔt_δS : Δt ≤ δ_S := (hΔt.2.trans_le (min_le_left _ _)).le
  have hΔt_one : C_H * Δt ≤ 1 := by
    have hlt : Δt < 1 / C_H :=
      (hΔt.2.trans_le (min_le_left _ _)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [mul_comm]; exact ((lt_div_iff₀ hCH_pos).mp hlt).le
  have hΔt_T : Δt ≤ T := hΔt.2.le.trans (min_le_right _ _)
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := ⟨ht₀.1, by linarith [ht₀.2, hΔt.1]⟩
  have ht₁_Icc : t₀ + Δt ∈ Set.Icc 0 T := ⟨by linarith [ht₀.1, hΔt.1], by linarith [ht₀.2]⟩
  obtain ⟨_, hΦH_cd, hΦH_pt_le, hΦH_sub_cr, hΦH_cons, hΦH_stab⟩ :=
    hsymp Δt hΔt_neg t₀ ht₀_Icc
  let Φ_H : PhaseSpace n → PhaseSpace n := symplecticEulerStep H (t₀ + Δt) t₀
  let F_t : PhaseSpace n → PhaseSpace n := fun w ↦ F_aug (w, t₀)
  let kick : PhaseSpace n → PhaseSpace n := fun w ↦ w + Δt • F_t w
  have hFt_cd_glob : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) F_t := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_const.prodMk hsys.2.2.1).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun _ _ ↦ ⟨trivial, ht₀_Icc⟩
  have hkick_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) kick :=
    contDiff_id.add (hFt_cd_glob.const_smul Δt)
  have hLT_eq : lieTrotterStep H f (t₀ + Δt) t₀ = kick ∘ Φ_H := funext fun z ↦ by
    ext <;> simp [lieTrotterStep, forcingEulerStep, Φ_H, kick, F_t, F_aug]
  have hLT_cd : ContDiffOn ℝ (r : ℕ∞) (lieTrotterStep H f (t₀ + Δt) t₀) U_S := by
    rw [hLT_eq]
    exact (hkick_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r))).comp_contDiffOn
      (hΦH_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r)))
  have hΦH_r : ContDiffOn ℝ (r : ℕ∞) Φ_H U_S := hΦH_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hΦH_K : ∀ z ∈ S, Φ_H z ∈ K_dom := fun z hz ↦ by
    have hdist : dist (Φ_H z) z ≤ 1 := by
      rw [dist_eq_norm]
      exact (hΦH_pt_le z (hSU hz)).trans (by rw [abs_of_pos hΔt.1]; exact hΔt_one)
    exact Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hz).trans
      (by simpa [edist_dist] using ENNReal.ofReal_le_ofReal hdist))
  have hseg_K : ∀ z ∈ S, ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • z + θ • Φ_H z ∈ K_dom := by
    intro z hz θ hθ
    have hdist : dist ((1 - θ) • z + θ • Φ_H z) z ≤ 1 := by
      rw [dist_eq_norm, show (1 - θ) • z + θ • Φ_H z - z = θ • (Φ_H z - z) by module,
        norm_smul, Real.norm_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans
        ((hΦH_pt_le z (hSU hz)).trans (by simpa [abs_of_pos hΔt.1] using hΔt_one))
    exact Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hz).trans (by
      simpa [edist_dist] using ENNReal.ofReal_le_ofReal hdist))
  have hΦH_sub_r : crNormOn r S (fun z ↦ Φ_H z - id z) ≤ C_H * Δt := by
    rw [abs_of_pos hΔt.1] at hΦH_sub_cr
    exact (crNormOn_mono_order (Nat.le_succ r) S _).trans hΦH_sub_cr
  have hΦH_BPhi : crNormOn r S Φ_H ≤ B_Phi := by
    have heq : Φ_H = fun z ↦ id z + (Φ_H z - id z) := funext fun _ ↦ by abel
    rw [heq]
    have hadd := crNormOn_add_le hS hU_open hSU contDiffOn_id (hΦH_r.sub contDiffOn_id)
    have hle := hΦH_sub_r.trans (mul_le_mul_of_nonneg_left hΔt_δS hCH_pos.le)
    dsimp only [B_Phi, B_id]; linarith
  have hFt_dom : crNormOn (r + 1) K_dom F_t ≤ B_F := by
    rw [crNormOn_le_iff hK_comp (fun _ hm ↦ contOn_norm_iteratedFDeriv_open hV_open hKV
      hFt_cd_glob.contDiffOn hm) hBF_pos.le]
    intro m hm y hy; exact hBF m hm t₀ ht₀_Icc y hy
  have hcomp_F : crNormOn r S (fun z ↦ F_t (Φ_H z) - F_t (id z)) ≤ C_comp * (C_H * Δt) := by
    have hc := crNormOn_comp_sub_le hS hU_open hSU hK_comp hV_open hKV hseg_K hΦH_r
      contDiffOn_id hFt_cd_glob.contDiffOn hBF_pos.le hFt_dom hBPhi_nn hΦH_BPhi hBid_nn le_rfl
    exact hc.trans (mul_le_mul_of_nonneg_left hΦH_sub_r hCcomp_nn)
  have hsm_F : crNormOn r S (fun z ↦ Δt • (F_t (Φ_H z) - F_t (id z))) ≤
      (C_comp * C_H) * Δt ^ 2 := by
    have hcd_diff : ContDiffOn ℝ (r : ℕ∞) (fun z ↦ F_t (Φ_H z) - F_t (id z)) U_S :=
      ((hFt_cd_glob.of_le (Nat.cast_le.mpr (Nat.le_succ r))).comp_contDiffOn hΦH_r).sub
        ((hFt_cd_glob.of_le (Nat.cast_le.mpr (Nat.le_succ r))).comp_contDiffOn contDiffOn_id)
    calc crNormOn r S (fun z ↦ Δt • (F_t (Φ_H z) - F_t (id z)))
      _ ≤ |Δt| * crNormOn r S (fun z ↦ F_t (Φ_H z) - F_t (id z)) :=
          crNormOn_const_smul_le hS hU_open hSU Δt hcd_diff
      _ ≤ Δt * (C_comp * (C_H * Δt)) := by
          rw [abs_of_pos hΔt.1]; exact mul_le_mul_of_nonneg_left hcomp_F hΔt.1.le
      _ = (C_comp * C_H) * Δt ^ 2 := by ring
  have hLT_eu : crNormOn r S (fun z ↦ lieTrotterStep H f (t₀ + Δt) t₀ z -
      (z + Δt • forcedHamiltonianVecField H f z t₀)) ≤ (M_H + C_comp * C_H) * Δt ^ 2 := by
    have hvf_eq : ∀ z : PhaseSpace n,
        forcedHamiltonianVecField H f z t₀ = forcedHamiltonianVecField H 0 z t₀ + F_t z :=
      fun z ↦ Prod.ext (by simp [F_t, F_aug]) (by simp [F_t, F_aug])
    have heq_sum : (fun z ↦ lieTrotterStep H f (t₀ + Δt) t₀ z -
        (z + Δt • forcedHamiltonianVecField H f z t₀)) =
        fun z ↦ (Φ_H z - (z + Δt • forcedHamiltonianVecField H 0 z t₀)) +
          Δt • (F_t (Φ_H z) - F_t (id z)) := funext fun z ↦ by
      rw [hLT_eq, Function.comp_apply, hvf_eq]; dsimp only [kick, id_eq]; module
    have hvf0_cd : ContDiff ℝ (r : ℕ∞) (fun z ↦ forcedHamiltonianVecField H 0 z t₀) := by
      rw [← contDiffOn_univ]
      exact ((contDiffOn_forcedHamiltonianVecField hsys.1 hsys.2.1 contDiffOn_const).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ _ ↦ ⟨trivial, ht₀_Icc⟩
    have hcd1 : ContDiffOn ℝ (r : ℕ∞)
        (fun z ↦ Φ_H z - (z + Δt • forcedHamiltonianVecField H 0 z t₀)) U_S :=
      hΦH_r.sub (contDiffOn_id.add (hvf0_cd.contDiffOn.const_smul Δt))
    have hcd2 : ContDiffOn ℝ (r : ℕ∞) (fun z ↦ Δt • (F_t (Φ_H z) - F_t (id z))) U_S :=
      (((hFt_cd_glob.of_le (Nat.cast_le.mpr (Nat.le_succ r))).comp_contDiffOn hΦH_r).sub
        (hFt_cd_glob.of_le (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn).const_smul Δt
    rw [heq_sum]
    exact (crNormOn_add_le hS hU_open hSU hcd1 hcd2).trans
      ((add_le_add hΦH_cons hsm_F).trans_eq (by ring))
  have hflow_cd : ContDiffOn ℝ (r : ℕ∞) (lagrangeDAlembertFlow T H f (t₀ + Δt) t₀) U_S :=
    ((contDiff_lagrangeDAlembertFlow hsys ht₀_Icc ht₁_Icc).of_le
      (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn
  have heu_cd : ContDiffOn ℝ (r : ℕ∞)
      (fun z ↦ z + Δt • forcedHamiltonianVecField H f z t₀) U_S := by
    have hvf : ContDiff ℝ (r : ℕ∞) (fun z ↦ forcedHamiltonianVecField H f z t₀) := by
      rw [← contDiffOn_univ]
      exact ((contDiffOn_forcedHamiltonianVecField hsys.1 hsys.2.1 hsys.2.2.1).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ _ ↦ ⟨trivial, ht₀_Icc⟩
    exact contDiffOn_id.add (hvf.contDiffOn.const_smul Δt)
  have htri := crNormOn_sub_triangle hS hU_open hSU hLT_cd heu_cd hflow_cd
  have heu_neg : crNormOn r S (fun z ↦ (z + Δt • forcedHamiltonianVecField H f z t₀) -
      lagrangeDAlembertFlow T H f (t₀ + Δt) t₀ z) ≤ C_eu * Δt ^ 2 := by
    have hneg : (fun z ↦ (z + Δt • forcedHamiltonianVecField H f z t₀) -
        lagrangeDAlembertFlow T H f (t₀ + Δt) t₀ z) =
        fun z ↦ -(lagrangeDAlembertFlow T H f (t₀ + Δt) t₀ z -
          (z + Δt • forcedHamiltonianVecField H f z t₀)) := funext fun _ ↦ by abel
    rw [hneg, crNormOn_neg]
    exact hCeu Δt hΔt.1.le hΔt_T t₀ ht₀
  refine ⟨hLT_cd, ?_, fun z hz ↦ ?_⟩
  · calc crNormOn r S (fun z ↦ lieTrotterStep H f (t₀ + Δt) t₀ z -
          lagrangeDAlembertFlow T H f (t₀ + Δt) t₀ z)
      _ ≤ _ := htri
      _ ≤ (M_H + C_comp * C_H) * Δt ^ 2 + C_eu * Δt ^ 2 := add_le_add hLT_eu heu_neg
      _ = M_S * Δt ^ 2 := by dsimp only [M_S]; ring
  · have hdΦ : DifferentiableAt ℝ Φ_H z :=
      ((hΦH_cd.of_le (Nat.cast_le.mpr (by omega))).contDiffAt
        (hU_open.mem_nhds (hSU hz))).differentiableAt one_ne_zero
    have hdk : DifferentiableAt ℝ kick (Φ_H z) := hkick_cd.differentiable (by simp) (Φ_H z)
    have hfd_k : ‖fderiv ℝ kick (Φ_H z)‖ ≤ 1 + B_F * Δt := by
      have hdf : DifferentiableAt ℝ F_t (Φ_H z) := hFt_cd_glob.differentiable (by simp) (Φ_H z)
      have heq_k : kick = id + Δt • F_t := rfl
      rw [heq_k, fderiv_add differentiableAt_id (hdf.const_smul Δt), fderiv_id,
        fderiv_const_smul hdf]
      have hfd_Ft : ‖fderiv ℝ F_t (Φ_H z)‖ ≤ B_F := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact hBF 1 (by omega) t₀ ht₀_Icc (Φ_H z) (hΦH_K z hz)
      have hsm : ‖Δt • fderiv ℝ F_t (Φ_H z)‖ ≤ B_F * Δt := by
        rw [norm_smul, Real.norm_of_nonneg hΔt.1.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hfd_Ft hΔt.1.le
      exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hsm)
    have hfd_comp : fderiv ℝ (lieTrotterStep H f (t₀ + Δt) t₀) z =
        (fderiv ℝ kick (Φ_H z)).comp (fderiv ℝ Φ_H z) := by
      rw [hLT_eq]; exact (hdk.hasFDerivAt.comp z hdΦ.hasFDerivAt).fderiv
    have hstab_z : ‖fderiv ℝ Φ_H z‖ ≤ 1 + L_H * Δt := by
      have h := hΦH_stab z hz
      rwa [abs_of_pos hΔt.1] at h
    rw [hfd_comp]
    calc ‖(fderiv ℝ kick (Φ_H z)).comp (fderiv ℝ Φ_H z)‖
      _ ≤ ‖fderiv ℝ kick (Φ_H z)‖ * ‖fderiv ℝ Φ_H z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 + B_F * Δt) * (1 + L_H * Δt) :=
          mul_le_mul hfd_k hstab_z (norm_nonneg _)
            (add_nonneg zero_le_one (mul_nonneg hBF_pos.le hΔt.1.le))
      _ = 1 + (B_F + L_H + B_F * L_H * Δt) * Δt := by ring
      _ ≤ 1 + (B_F + L_H + B_F * L_H * δ_S) * Δt := by gcongr; exact hΔt.1.le
      _ = 1 + L_S * Δt := rfl

/-- Global $O(\Delta t)$ $C^r(K)$ convergence of the Lie-Trotter splitting integrator on compact
sets `K` towards `lagrangeDAlembertFlow`. -/
theorem exists_crNormOn_lieTrotterStep_convergence {n r : ℕ} {T : ℝ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hsys : IsRegularForcedHamiltonianSystem r T H f)
    {K : Set (PhaseSpace n)} (hK : IsCompact K) :
    ∃ (C_K Δt_K : ℝ), 0 < C_K ∧ 0 < Δt_K ∧
      ∀ Δt ∈ Set.Ioo 0 (min Δt_K T), ∀ k ≤ ⌊T / Δt⌋₊,
        crNormOn r K (fun z ↦ oneStepIter (lieTrotterStep H f) Δt k z -
          lagrangeDAlembertFlow T H f ((k : ℝ) * Δt) 0 z) ≤ C_K * Δt :=
  crNormOn_oneStep_convergence_local hsys.isRegularGlobalOde
    (fun _ hS ↦ exists_crNormOn_lieTrotterStep_consistency_stability hsys hS) hK

end ConsistencyStabilityAndConvergence

end Papers.arxiv_2608_19688
end
end
