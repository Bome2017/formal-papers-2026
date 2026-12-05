module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyun Tang, Kim-Chuan Toh, "A
   preconditioned augmented Lagrangian method for solving semidefinite programming problems",
   arXiv:2605.17089, https://arxiv.org/abs/2605.17089. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17089.Convergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Practical KKT Residuals, Weak Duality, Non-Vacuity Witness, and Adjoint Counterexample

This module connects the theoretical KKT residual of `Papers.arxiv_2605_17089.Convergence` to the
practical stopping-criterion residuals (`pfeas`, `dfeas`, `comp`, `pdgap`) of Section 3 of Tang and
Toh (`arXiv:2605.17089`), establishes weak duality for standard-form linear SDPs, constructs a
concrete non-degenerate $2 \times 2$ nonlinear SDP instance jointly satisfying every hypothesis of
the main convergence theorem, and formalizes a scalar counterexample showing that omitting the
constraint adjoint $\mathcal{A}^*$ in Assumption 2 prevents KKT convergence. All proofs use only
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_17089.pfeas_eq_zero_iff`, `Papers.arxiv_2605_17089.dfeas_eq_zero_iff`,
  `Papers.arxiv_2605_17089.comp_eq_zero_iff`: vanishing characterizations of the practical
  primal feasibility, dual feasibility, and complementarity residuals.
- `Papers.arxiv_2605_17089.zero_mem_normalCone_psdCone_add_iff`: self-dual normal-cone
  complementarity characterization for the positive semidefinite cone.
- `Papers.arxiv_2605_17089.kktResidual_eq_zero_iff_practical_residuals`: exact equivalence
  between vanishing of `kktResidual` and simultaneous vanishing of `pfeas`, `dfeas`, and `comp`.
- `Papers.arxiv_2605_17089.linear_sdp_weak_duality`,
  `Papers.arxiv_2605_17089.pdgap_eq_zero_iff_comp_zero`: weak duality and primal-dual gap
  characterization for linear SDPs.
- `Papers.arxiv_2605_17089.exists_nontrivial_palmg_instance`: non-degenerate nonlinear
  $2 \times 2$ SDP instance jointly satisfying every hypothesis of
  `palmg_kktResidual_tendsto_zero`.
- `Papers.arxiv_2605_17089.counterexample_omitted_adjoint_assALMsub`: concrete scalar SDP
  counterexample showing convergence fails if $\mathcal{A}^*$ is omitted in Assumption 2.

## Source correspondence

Compiled source `SDPF+.tex` (`arXiv:2605.17089`):
- Section 3:
  `pfeas_eq_zero_iff`, `dfeas_eq_zero_iff`, `comp_eq_zero_iff`,
  `kktResidual_eq_zero_iff_practical_residuals`, `linear_sdp_weak_duality`,
  `pdgap_eq_zero_iff_comp_zero`.
- Section 2.4:
  `exists_nontrivial_palmg_instance`, `counterexample_omitted_adjoint_assALMsub`.

## Formalization Notes

`counterexample_omitted_adjoint_assALMsub` formalizes the counterexample showing why the omitted
adjoint $\mathcal{A}^*$ in `\label{optALMsub}` (`SDPF+.tex:534`) must be restored; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_17089

open scoped InnerProductSpace Matrix Pointwise

private lemma mem_add_singleton_iff' {G : Type*} [AddCommGroup G] {s : Set G} {a x : G} :
    x ∈ s + {a} ↔ x - a ∈ s := by
  simp only [Set.mem_add, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hu, _, rfl, rfl⟩
    simpa using hu
  · intro h
    exact ⟨x - a, h, a, rfl, sub_add_cancel x a⟩

private lemma withLp_fst_toLp' {α β : Type*} (a : α) (b : β) :
    WithLp.fst (WithLp.toLp 2 (a, b)) = a := rfl

private lemma withLp_snd_toLp' {α β : Type*} (a : α) (b : β) :
    WithLp.snd (WithLp.toLp 2 (a, b)) = b := rfl

/-! ### Practical KKT residuals and linear SDP weak duality -/

section PracticalResiduals

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- The relative primal feasibility residual vanishes if and only if
$\mathcal{H}(X, y) = c$. -/
theorem pfeas_eq_zero_iff
    (A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    (B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ)
    (X : Matrix.SymmFrobenius ι) (y : EuclideanSpace ℝ ρ) :
    pfeas A b B X y = 0 ↔ sdpgLinearOp A B (WithLp.toLp 2 (X, y)) = sdpgRhs b := by
  rw [pfeas_def]
  have hd1 : 0 < 1 + ‖b‖ := by positivity
  have hd2 : 0 < 1 + ‖B X‖ := by positivity
  have h1 : 0 ≤ ‖A X - b‖ / (1 + ‖b‖) := div_nonneg (norm_nonneg _) hd1.le
  have h2 : 0 ≤ ‖B X - y‖ / (1 + ‖B X‖) := div_nonneg (norm_nonneg _) hd2.le
  have hmax : max (‖A X - b‖ / (1 + ‖b‖)) (‖B X - y‖ / (1 + ‖B X‖)) = 0 ↔
      ‖A X - b‖ / (1 + ‖b‖) = 0 ∧ ‖B X - y‖ / (1 + ‖B X‖) = 0 := by
    constructor
    · intro h
      exact ⟨le_antisymm (h ▸ le_max_left _ _) h1, le_antisymm (h ▸ le_max_right _ _) h2⟩
    · rintro ⟨ha, hb⟩
      rw [ha, hb, max_self]
  rw [hmax, div_eq_zero_iff, div_eq_zero_iff]
  simp only [hd1.ne', hd2.ne', or_false, norm_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨hA, hB⟩
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change WithLp.fst (sdpgLinearOp A B (WithLp.toLp 2 (X, y))) =
        WithLp.fst (sdpgRhs b : SdpgDualSpace κ ρ)
      simp [hA]
    · change WithLp.snd (sdpgLinearOp A B (WithLp.toLp 2 (X, y))) =
        WithLp.snd (sdpgRhs b : SdpgDualSpace κ ρ)
      simp [hB]
  · intro hH
    have hA := congrArg WithLp.fst hH
    have hB := congrArg WithLp.snd hH
    simp only [sdpgLinearOp_fst, sdpgLinearOp_snd, sdpgRhs_fst, sdpgRhs_snd, withLp_fst_toLp',
      withLp_snd_toLp', sub_eq_zero] at hA hB
    exact ⟨hA, hB⟩

/-- The relative dual feasibility residual vanishes if and only if $S \in \mathbb{S}^\iota_+$. -/
theorem dfeas_eq_zero_iff (S : Matrix.SymmFrobenius ι) :
    dfeas S = 0 ↔ S ∈ ProperCone.psdCone ι := by
  rw [dfeas_def]
  have hd : 0 < 1 + ‖S‖ := by positivity
  rw [div_eq_zero_iff]
  simp only [hd.ne', or_false, norm_eq_zero, ProperCone.proj_eq_zero_iff,
    ProperCone.mem_polar_psdCone_iff, neg_neg]

/-- The relative complementarity residual vanishes if and only if $\langle X, S \rangle_F = 0$. -/
theorem comp_eq_zero_iff (f : Matrix.SymmFrobenius ι → ℝ) (X S : Matrix.SymmFrobenius ι) :
    comp f X S = 0 ↔ ⟪X, S⟫_ℝ = 0 := by
  rw [comp_def]
  have hd : 0 < 1 + ‖gradient f X‖ := by positivity
  rw [div_eq_zero_iff]
  simp only [hd.ne', or_false, abs_eq_zero]

/-- Normal-cone complementarity characterization for the positive semidefinite cone:
for $X \in \mathbb{S}^\iota_+$, $0 \in N_{\mathbb{S}^\iota_+}(X) + \{S\}$ if and only if
$S \in \mathbb{S}^\iota_+$ and $\langle X, S \rangle_F = 0$. -/
theorem zero_mem_normalCone_psdCone_add_iff {X S : Matrix.SymmFrobenius ι}
    (hX : X ∈ ProperCone.psdCone ι) :
    (0 : Matrix.SymmFrobenius ι) ∈
        Optimization.normalCone (ProperCone.psdCone ι : Set _) X + {S} ↔
      S ∈ ProperCone.psdCone ι ∧ ⟪X, S⟫_ℝ = 0 := by
  rw [mem_add_singleton_iff', zero_sub, Optimization.mem_normalCone_iff]
  constructor
  · rintro ⟨_, hle⟩
    have h0 : ⟪-S, (0 : Matrix.SymmFrobenius ι) - X⟫_ℝ ≤ 0 :=
      hle 0 (ProperCone.psdCone ι).zero_mem
    have h2 : ⟪-S, (2 : ℝ) • X - X⟫_ℝ ≤ 0 :=
      hle ((2 : ℝ) • X) ((ProperCone.psdCone ι).smul_mem hX (by norm_num))
    have hXS_le : ⟪S, X⟫_ℝ ≤ 0 := by
      simpa [inner_neg_left, inner_neg_right] using h0
    have hXS_ge : 0 ≤ ⟪S, X⟫_ℝ := by
      have hsub : (2 : ℝ) • X - X = X := by module
      rw [hsub, inner_neg_left] at h2
      linarith
    have hSX_eq : ⟪S, X⟫_ℝ = 0 := le_antisymm hXS_le hXS_ge
    refine ⟨?_, by rwa [real_inner_comm]⟩
    rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro Y hY
    have hYle := hle Y hY
    rw [inner_neg_left, inner_sub_right, hSX_eq, sub_zero] at hYle
    linarith
  · rintro ⟨hS, hXS⟩
    refine ⟨hX, fun Y hY ↦ ?_⟩
    rw [inner_neg_left, inner_sub_right, real_inner_comm X S] at *
    have hSY : 0 ≤ ⟪S, Y⟫_ℝ := ProperCone.inner_nonneg_of_mem_psdCone hS hY
    linarith

/-- Equivalence between vanishing of the theoretical KKT residual and simultaneous vanishing of
the practical primal feasibility, dual feasibility, and complementarity residuals whenever
$X \in \mathbb{S}^\iota_+$, $y \in \mathcal{P}$, and $0 \in N_{\mathcal{P}}(y) + \{\mu\}$. -/
theorem kktResidual_eq_zero_iff_practical_residuals
    {f : Matrix.SymmFrobenius ι → ℝ}
    {A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ} {b : EuclideanSpace ℝ κ}
    {B : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ ρ} {P : Set (EuclideanSpace ℝ ρ)}
    {X : Matrix.SymmFrobenius ι} {y : EuclideanSpace ℝ ρ}
    {lam : EuclideanSpace ℝ κ} {mu : EuclideanSpace ℝ ρ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (hX : X ∈ ProperCone.psdCone ι) (hy : y ∈ P)
    (hmu : (0 : EuclideanSpace ℝ ρ) ∈ Optimization.normalCone P y + {mu}) :
    kktResidual f A b B P (WithLp.toLp 2 (X, y)) (WithLp.toLp 2 (lam, mu)) = 0 ↔
      pfeas A b B X y = 0 ∧
        dfeas (dualSlack f A B X lam mu) = 0 ∧
        comp f X (dualSlack f A B X lam mu) = 0 := by
  set z : SdpgPrimalSpace ι ρ := WithLp.toLp 2 (X, y)
  set γ : SdpgDualSpace κ ρ := WithLp.toLp 2 (lam, mu)
  set K : Set (SdpgPrimalSpace ι ρ) :=
    Optimization.erealSubdifferential (sdpgExtendedObj f P) z - {(sdpgLinearOp A B).adjoint γ}
  have hz : z ∈ sdpgConeSet P := mem_sdpgConeSet_iff.mpr ⟨hX, hy⟩
  have hKne : K.Nonempty := nonempty_kkt_subdiff hf_conv hf_diff hz γ
  have hKclosed : IsClosed K := by
    have hKeq : K =
        (fun v : SdpgPrimalSpace ι ρ ↦ WithLp.fst v - dualSlack f A B X lam mu) ⁻¹'
            Optimization.normalCone (ProperCone.psdCone ι : Set _) X ∩
          (fun v : SdpgPrimalSpace ι ρ ↦ WithLp.snd v - mu) ⁻¹'
            Optimization.normalCone P y := by
      ext v
      simp only [K, Set.mem_inter_iff, Set.mem_preimage]
      rw [mem_erealSubdifferential_sub_adjoint_iff hf_conv hf_diff hz,
        mem_add_singleton_iff', mem_add_singleton_iff']
      rfl
    rw [hKeq]
    have hfst_cont : Continuous (fun v : SdpgPrimalSpace ι ρ ↦ WithLp.fst v) :=
      WithLp.continuous_fst 2 (Matrix.SymmFrobenius ι) (EuclideanSpace ℝ ρ)
    have hsnd_cont : Continuous (fun v : SdpgPrimalSpace ι ρ ↦ WithLp.snd v) :=
      WithLp.continuous_snd 2 (Matrix.SymmFrobenius ι) (EuclideanSpace ℝ ρ)
    exact ((Optimization.isClosed_normalCone _ _).preimage (hfst_cont.sub continuous_const)).inter
      ((Optimization.isClosed_normalCone _ _).preimage (hsnd_cont.sub continuous_const))
  rw [kktResidual_def]
  have hmax : max (Metric.infDist (0 : SdpgPrimalSpace ι ρ) K)
      ‖sdpgLinearOp A B z - sdpgRhs b‖ = 0 ↔
      Metric.infDist (0 : SdpgPrimalSpace ι ρ) K = 0 ∧
        ‖sdpgLinearOp A B z - sdpgRhs b‖ = 0 := by
    constructor
    · intro h
      exact ⟨le_antisymm (h ▸ le_max_left _ _) Metric.infDist_nonneg,
        le_antisymm (h ▸ le_max_right _ _) (norm_nonneg _)⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2, max_self]
  rw [hmax, ← Metric.mem_closure_iff_infDist_zero hKne, hKclosed.closure_eq,
    norm_eq_zero, sub_eq_zero, ← pfeas_eq_zero_iff]
  change (0 : SdpgPrimalSpace ι ρ) ∈ K ∧ pfeas A b B X y = 0 ↔ _
  rw [mem_erealSubdifferential_sub_adjoint_iff hf_conv hf_diff hz]
  have h0fst : WithLp.fst (0 : SdpgPrimalSpace ι ρ) = 0 := rfl
  have h0snd : WithLp.snd (0 : SdpgPrimalSpace ι ρ) = 0 := rfl
  rw [h0fst, h0snd]
  change ((0 : Matrix.SymmFrobenius ι) ∈
        Optimization.normalCone (ProperCone.psdCone ι : Set _) X + {dualSlack f A B X lam mu} ∧
      (0 : EuclideanSpace ℝ ρ) ∈ Optimization.normalCone P y + {mu}) ∧
      pfeas A b B X y = 0 ↔ _
  rw [zero_mem_normalCone_psdCone_add_iff hX, ← dfeas_eq_zero_iff, ← comp_eq_zero_iff f]
  tauto

/-- Weak duality and exact duality gap identity for a standard-form linear SDP:
for primal-feasible $X$ and dual-feasible $\lambda$ ($C - \mathcal{A}^*(\lambda) \succeq 0$),
$\langle \lambda, b \rangle \le \langle C, X \rangle_F$ and
$\langle C, X \rangle_F - \langle \lambda, b \rangle =
\langle X, C - \mathcal{A}^*(\lambda) \rangle_F$. -/
theorem linear_sdp_weak_duality
    {A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ} {b : EuclideanSpace ℝ κ}
    {C X : Matrix.SymmFrobenius ι} {lam : EuclideanSpace ℝ κ}
    (hX : X ∈ sdpFeasibleSet A b) (hS : C - A.adjoint lam ∈ ProperCone.psdCone ι) :
    ⟪lam, b⟫_ℝ ≤ ⟪C, X⟫_ℝ ∧ ⟪C, X⟫_ℝ - ⟪lam, b⟫_ℝ = ⟪X, C - A.adjoint lam⟫_ℝ := by
  rw [mem_sdpFeasibleSet_iff] at hX
  obtain ⟨hAX, hXpsd⟩ := hX
  have hgap : ⟪C, X⟫_ℝ - ⟪lam, b⟫_ℝ = ⟪X, C - A.adjoint lam⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm C X, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm lam (A X), hAX]
  have hnonneg : 0 ≤ ⟪X, C - A.adjoint lam⟫_ℝ :=
    ProperCone.inner_nonneg_of_mem_psdCone hXpsd hS
  exact ⟨by linarith, hgap⟩

/-- For primal-dual feasible linear SDP pairs, the relative primal-dual gap vanishes if and only
if complementarity holds. -/
theorem pdgap_eq_zero_iff_comp_zero
    {A : Matrix.SymmFrobenius ι →L[ℝ] EuclideanSpace ℝ κ} {b : EuclideanSpace ℝ κ}
    {C X : Matrix.SymmFrobenius ι} {lam : EuclideanSpace ℝ κ}
    (hX : X ∈ sdpFeasibleSet A b) (hS : C - A.adjoint lam ∈ ProperCone.psdCone ι) :
    pdgap C X b lam = 0 ↔ ⟪X, C - A.adjoint lam⟫_ℝ = 0 := by
  rw [pdgap_def]
  have hd : 0 < 1 + |⟪lam, b⟫_ℝ| + |⟪C, X⟫_ℝ| := by positivity
  rw [div_eq_zero_iff]
  simp only [hd.ne', or_false, abs_eq_zero]
  have hgap := (linear_sdp_weak_duality hX hS).2
  constructor
  · intro h; linarith
  · intro h; linarith

end PracticalResiduals

/-! ### Non-vacuity witness and counterexample for omitted adjoint -/

section Witnesses

private lemma convexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun X : E ↦ (1 / 2 : ℝ) * ‖X‖ ^ 2) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : ‖a • X + b • Y‖ ^ 2 =
      a ^ 2 * ‖X‖ ^ 2 + 2 * a * b * ⟪X, Y⟫_ℝ + b ^ 2 * ‖Y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : ‖X - Y‖ ^ 2 = ‖X‖ ^ 2 - 2 * ⟪X, Y⟫_ℝ + ‖Y‖ ^ 2 := norm_sub_sq_real X Y
  have hdiff : a * ‖X‖ ^ 2 + b * ‖Y‖ ^ 2 - ‖a • X + b • Y‖ ^ 2 = a * b * ‖X - Y‖ ^ 2 := by
    rw [h1, h2]
    have ha' : a - a ^ 2 = a * b := by nlinarith
    have hb' : b - b ^ 2 = a * b := by nlinarith
    nlinarith
  have hnonneg : 0 ≤ a * b * ‖X - Y‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private lemma hasGradientAt_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (X : E) :
    HasGradientAt (fun Y : E ↦ (1 / 2 : ℝ) * ‖Y‖ ^ 2) X X := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hinner : HasFDerivAt (fun Y : E ↦ ⟪Y, Y⟫_ℝ)
      ((fderivInnerCLM ℝ (X, X)).comp ((ContinuousLinearMap.id ℝ E).prod
        (ContinuousLinearMap.id ℝ E))) X :=
    (hasFDerivAt_id X).inner ℝ (hasFDerivAt_id X)
  have hmul := hinner.const_mul (1 / 2 : ℝ)
  have hfun : (fun Y : E ↦ (1 / 2 : ℝ) * ⟪Y, Y⟫_ℝ) = fun Y : E ↦ (1 / 2 : ℝ) * ‖Y‖ ^ 2 := by
    ext Y
    rw [real_inner_self_eq_norm_sq]
  have hderiv :
      (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (X, X)).comp ((ContinuousLinearMap.id ℝ E).prod
        (ContinuousLinearMap.id ℝ E))) = InnerProductSpace.toDual ℝ E X := by
    ext H
    simp [fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm H X]
    ring
  rw [hfun, hderiv] at hmul
  exact hmul

/-- Concrete non-degenerate $2 \times 2$ nonlinear SDP instance jointly satisfying every
hypothesis of `palmg_kktResidual_tendsto_zero`, with nonzero primal iterates, nonzero dual
multipliers, non-identity preconditioner $W^k = 2 I_1$, and nontrivial closed convex set
$\mathcal{P} = [1, \infty)$. -/
theorem exists_nontrivial_palmg_instance :
    ∃ (f : Matrix.SymmFrobenius (Fin 2) → ℝ)
      (A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (b : EuclideanSpace ℝ (Fin 1))
      (B : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (P : Set (EuclideanSpace ℝ (Fin 1)))
      (β₁ β₂ σ : ℝ) (W : ℕ → Matrix.SymmFrobenius (Fin 1))
      (R : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ℕ → EuclideanSpace ℝ (Fin 1))
      (lam : ℕ → EuclideanSpace ℝ (Fin 1)) (mu : ℕ → EuclideanSpace ℝ (Fin 1))
      (ε : ℕ → ℝ),
      ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      IsClosed P ∧ Convex ℝ P ∧
      0 < β₁ ∧ 0 < β₂ ∧ 0 < σ ∧
      (∀ k : ℕ, ((W k).toMatrix - σ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef) ∧
      HasSDPGFeasible A b B P ∧
      IsPALMGSequence A b B P β₁ β₂ W R y lam mu ∧
      HasSummableSubproblemAccuracy f A b B P β₁ β₂ W R lam mu ε ∧
      Bornology.IsBounded (Set.range (palmgPrimalIterate R y)) ∧
      (∀ k : ℕ, factorMatrix (R k) ≠ 0) ∧
      (∀ k : ℕ, lam k ≠ 0) ∧
      (∀ k : ℕ, W k ≠ symmOne) ∧
      P ≠ Set.univ ∧ P ≠ {0} := by
  let f : Matrix.SymmFrobenius (Fin 2) → ℝ := fun X ↦ (1 / 2 : ℝ) * ‖X‖ ^ 2
  let A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    sdpConstraintMap (fun _ : Fin 1 ↦ (symmOne : Matrix.SymmFrobenius (Fin 2)))
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
  let B : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    sdpConstraintMap (fun _ : Fin 1 ↦ Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0)
  let P : Set (EuclideanSpace ℝ (Fin 1)) := {v | (1 : ℝ) ≤ v.ofLp 0}
  let W : ℕ → Matrix.SymmFrobenius (Fin 1) := fun _ ↦ (2 : ℝ) • symmOne
  let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let y0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ y0
  let lam : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ y0
  let mu : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hXeq : ∀ k : ℕ, factorMatrix (R k) = (symmOne : Matrix.SymmFrobenius (Fin 2)) := by
    intro k
    apply Matrix.SymmFrobenius.toMatrix_injective
    simp [R]
  have hA1 : A symmOne = b := by
    apply WithLp.ofLp_injective
    ext i
    fin_cases i
    change (sdpConstraintMap (fun _ : Fin 1 ↦ (symmOne : Matrix.SymmFrobenius (Fin 2)))
        symmOne).ofLp 0 = b.ofLp 0
    rw [sdpConstraintMap_apply, Matrix.SymmFrobenius.inner_eq_trace_mul]
    simp [b, Matrix.trace, Matrix.diag]
  have hB1 : B symmOne = y0 := by
    apply WithLp.ofLp_injective
    ext i
    fin_cases i
    change (sdpConstraintMap (fun _ : Fin 1 ↦ Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0)
        symmOne).ofLp 0 = y0.ofLp 0
    rw [sdpConstraintMap_apply, Matrix.SymmFrobenius.inner_eq_trace_mul]
    simp [y0, Matrix.SymmFrobenius.toMatrix_symmSingle_self, Matrix.trace, Matrix.diag]
  have hy0_mem : y0 ∈ P := by
    change (1 : ℝ) ≤ y0.ofLp 0
    simp [y0]
  have hAadj : A.adjoint y0 = (symmOne : Matrix.SymmFrobenius (Fin 2)) := by
    simp [A, y0, sdpConstraintMap_adjoint_apply]
  have hgrad : ∀ X, gradient f X = X := fun X ↦ (hasGradientAt_half_norm_sq X).gradient
  refine ⟨f, A, b, B, P, 1, 1, 1, W, R, y, lam, mu, ε,
    convexOn_half_norm_sq, fun X ↦ (hasGradientAt_half_norm_sq X).differentiableAt,
    ?_, ?_, one_pos, one_pos, one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hPeq : P = (EuclideanSpace.proj (0 : Fin 1)) ⁻¹' Set.Ici (1 : ℝ) := rfl
    rw [hPeq]
    exact isClosed_Ici.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  · intro u hu v hv a b' ha hb' hab
    change (1 : ℝ) ≤ (a • u + b' • v).ofLp 0
    have hu' : (1 : ℝ) ≤ u.ofLp 0 := hu
    have hv' : (1 : ℝ) ≤ v.ofLp 0 := hv
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  · intro k
    have hmat : (W k).toMatrix - (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      simp [W]
      ring
    rw [hmat]
    exact Matrix.PosSemidef.one
  · rw [hasSDPGFeasible_def]
    refine ⟨WithLp.toLp 2 (symmOne, y0), mem_sdpgConeSet_iff.mpr ⟨?_, hy0_mem⟩, ?_⟩
    · rw [withLp_fst_toLp', ← hXeq 0]
      exact factorMatrix_mem_psdCone (R 0)
    · apply WithLp.ofLp_injective
      apply Prod.ext
      · change WithLp.fst (sdpgLinearOp A B (WithLp.toLp 2 (symmOne, y0))) =
          WithLp.fst (sdpgRhs b : SdpgDualSpace (Fin 1) (Fin 1))
        simp [hA1]
      · change WithLp.snd (sdpgLinearOp A B (WithLp.toLp 2 (symmOne, y0))) =
          WithLp.snd (sdpgRhs b : SdpgDualSpace (Fin 1) (Fin 1))
        simp [hB1]
  · rw [isPALMGSequence_def]
    intro k
    have hproj : Optimization.metricProj P y0 = y0 := Optimization.metricProj_eq_self hy0_mem
    refine ⟨?_, ?_, ?_⟩
    · simp [hXeq (k + 1), hB1, mu, y, hproj]
    · simp [hXeq (k + 1), hA1, lam, symmMulVec_def]
    · simp [hXeq (k + 1), hB1, mu, hproj]
  · rw [hasSummableSubproblemAccuracy_def]
    refine ⟨fun k ↦ by positivity, ?_, fun k ↦ ?_⟩
    · have hgeo : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact (summable_nat_add_iff 1).mpr hgeo
    · have hsubgrad :
          palmgSubproblemGrad f A b B P (W k) 1 1 (lam k) (mu k)
            (factorMatrix (R (k + 1))) = 0 := by
        have hproj : Optimization.metricProj P y0 = y0 := Optimization.metricProj_eq_self hy0_mem
        rw [palmgSubproblemGrad_def, hXeq (k + 1), hgrad, hA1, hB1, sub_self]
        simp [lam, mu, hAadj, symmMulVec_def, hproj]
      rw [hsubgrad, Optimization.erealSubdifferential_erealIndicator_eq_normalCone]
      have h0mem : (0 : Matrix.SymmFrobenius (Fin 2)) ∈
          Optimization.normalCone (ProperCone.psdCone (Fin 2) : Set _)
            (factorMatrix (R (k + 1))) + {0} := by
        rw [mem_add_singleton_iff', sub_zero]
        exact Optimization.zero_mem_normalCone (factorMatrix_mem_psdCone _)
      rw [Metric.infDist_zero_of_mem h0mem]
      positivity
  · refine (Bornology.isBounded_singleton (x := WithLp.toLp 2
        ((symmOne : Matrix.SymmFrobenius (Fin 2)), y0))).subset ?_
    rintro z ⟨k, rfl⟩
    simp [palmgPrimalIterate_def, hXeq k, y]
  · intro k h0
    rw [hXeq k] at h0
    have h1 := congrArg (fun X : Matrix.SymmFrobenius (Fin 2) ↦ X.toMatrix 0 0) h0
    simp at h1
  · intro k h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    simp [lam, y0] at h1
  · intro k h0
    have h1 := congrArg (fun X : Matrix.SymmFrobenius (Fin 1) ↦ X.toMatrix 0 0) h0
    simp [W] at h1
  · intro hU
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ P := by rw [hU]; trivial
    change (1 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 at h0
    simp only [WithLp.ofLp_zero, Pi.zero_apply] at h0
    norm_num at h0
  · intro h0
    have h1 : y0 = 0 := by
      have : y0 ∈ ({0} : Set (EuclideanSpace ℝ (Fin 1))) := h0 ▸ hy0_mem
      exact this
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h1
    simp [y0] at h2

/-- Counterexample showing that if the adjoint $\mathcal{A}^*$ is omitted in front of
$W^k(\mathcal{A}(X^{k+1}) - b)$ in the inexact subproblem condition, then a bounded feasible
scalar SDP sequence can satisfy every hypothesis of the convergence theorem (with the literal
adjoint-omitted subproblem residual identically zero) while its KKT residual remains bounded
below by $1$ and fails to converge to zero. -/
theorem counterexample_omitted_adjoint_assALMsub :
    ∃ (f : Matrix.SymmFrobenius (Fin 1) → ℝ)
      (A : Matrix.SymmFrobenius (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (b : EuclideanSpace ℝ (Fin 1))
      (B : Matrix.SymmFrobenius (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (P : Set (EuclideanSpace ℝ (Fin 1)))
      (β₁ β₂ σ : ℝ) (W : ℕ → Matrix.SymmFrobenius (Fin 1))
      (R : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (y : ℕ → EuclideanSpace ℝ (Fin 1))
      (lam : ℕ → EuclideanSpace ℝ (Fin 1)) (mu : ℕ → EuclideanSpace ℝ (Fin 1))
      (ε : ℕ → ℝ),
      ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      IsClosed P ∧ Convex ℝ P ∧
      0 < β₁ ∧ 0 < β₂ ∧ 0 < σ ∧
      (∀ k : ℕ, ((W k).toMatrix - σ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef) ∧
      HasSDPGFeasible A b B P ∧
      IsPALMGSequence A b B P β₁ β₂ W R y lam mu ∧
      Bornology.IsBounded (Set.range (palmgPrimalIterate R y)) ∧
      (∀ k : ℕ, 0 < ε k) ∧ Summable ε ∧
      (∀ k : ℕ,
        Metric.infDist (0 : Matrix.SymmFrobenius (Fin 1))
          (Optimization.erealSubdifferential
              (Optimization.erealIndicator
                (ProperCone.psdCone (Fin 1) : Set (Matrix.SymmFrobenius (Fin 1))))
              (factorMatrix (R (k + 1))) +
            {gradient f (factorMatrix (R (k + 1))) - A.adjoint (lam k) +
              β₁ • ((symmMulVec (W k) (A (factorMatrix (R (k + 1))) - b)).ofLp 0 •
                (symmOne : Matrix.SymmFrobenius (Fin 1))) +
              β₂ • B.adjoint (B (factorMatrix (R (k + 1))) - β₂⁻¹ • mu k -
                Optimization.metricProj P
                  (B (factorMatrix (R (k + 1))) - β₂⁻¹ • mu k))}) <
          ε k) ∧
      (∀ k : ℕ, 1 ≤ kktResidual f A b B P (palmgPrimalIterate R y k)
        (palmgDualIterate lam mu k)) ∧
      ¬ Filter.Tendsto
          (fun k ↦ kktResidual f A b B P (palmgPrimalIterate R y k) (palmgDualIterate lam mu k))
          Filter.atTop (nhds 0) := by
  let f : Matrix.SymmFrobenius (Fin 1) → ℝ := fun _ ↦ 0
  let A : Matrix.SymmFrobenius (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    sdpConstraintMap (fun _ : Fin 1 ↦ (2 : ℝ) • (symmOne : Matrix.SymmFrobenius (Fin 1)))
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
  let B : Matrix.SymmFrobenius (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 0
  let P : Set (EuclideanSpace ℝ (Fin 1)) := {(0 : EuclideanSpace ℝ (Fin 1))}
  let W : ℕ → Matrix.SymmFrobenius (Fin 1) := fun _ ↦ symmOne
  let R : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦
    if Even k then Matrix.of (fun _ _ ↦ Real.sqrt (1 / 2))
    else Matrix.of (fun _ _ ↦ Real.sqrt (3 / 2))
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let lam : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦
    if Even k then WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    else WithLp.toLp 2 (fun _ ↦ (-1 / 2 : ℝ))
  let mu : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hX_even : ∀ k : ℕ, Even k →
      factorMatrix (R k) = (1 / 2 : ℝ) • (symmOne : Matrix.SymmFrobenius (Fin 1)) := by
    intro k hk
    apply Matrix.SymmFrobenius.toMatrix_injective
    ext i j
    fin_cases i; fin_cases j
    rw [toMatrix_factorMatrix, Matrix.mul_apply, map_smul, toMatrix_symmOne]
    simp only [R, hk, ↓reduceIte, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact Real.mul_self_sqrt (by norm_num)
  have hX_odd : ∀ k : ℕ, ¬ Even k →
      factorMatrix (R k) = (3 / 2 : ℝ) • (symmOne : Matrix.SymmFrobenius (Fin 1)) := by
    intro k hk
    apply Matrix.SymmFrobenius.toMatrix_injective
    ext i j
    fin_cases i; fin_cases j
    rw [toMatrix_factorMatrix, Matrix.mul_apply, map_smul, toMatrix_symmOne]
    simp only [R, hk, ↓reduceIte, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact Real.mul_self_sqrt (by norm_num)
  have hA_smul : ∀ c : ℝ,
      A (c • (symmOne : Matrix.SymmFrobenius (Fin 1))) =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 * c) := by
    intro c
    apply WithLp.ofLp_injective
    ext i
    fin_cases i
    simp [A, Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.trace, Matrix.diag]
    ring
  have hA_res_even : ∀ k : ℕ, Even k →
      A (factorMatrix (R k)) - b = WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
    intro k hk
    rw [hX_even k hk, hA_smul]
    apply WithLp.ofLp_injective
    ext i
    fin_cases i
    simp [b]
    norm_num
  have hA_res_odd : ∀ k : ℕ, ¬ Even k →
      A (factorMatrix (R k)) - b = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    intro k hk
    rw [hX_odd k hk, hA_smul]
    apply WithLp.ofLp_injective
    ext i
    fin_cases i
    simp [b]
    norm_num
  have hW_id : ∀ (k : ℕ) (v : EuclideanSpace ℝ (Fin 1)), symmMulVec (W k) v = v := by
    intro k v
    apply WithLp.ofLp_injective
    simp [W, symmMulVec_ofLp]
  have hgrad0 : ∀ X, gradient f X = 0 := fun X ↦
    (hasGradientAt_const (c := (0 : ℝ)) (x := X)).gradient
  have hAadj : ∀ v : EuclideanSpace ℝ (Fin 1),
      A.adjoint v = (2 * v.ofLp 0) • (symmOne : Matrix.SymmFrobenius (Fin 1)) := by
    intro v
    simp [A, sdpConstraintMap_adjoint_apply, smul_smul, mul_comm]
  have hkkt_ge_one : ∀ k : ℕ,
      1 ≤ kktResidual f A b B P (palmgPrimalIterate R y k) (palmgDualIterate lam mu k) := by
    intro k
    rw [kktResidual_def]
    refine le_max_of_le_right ?_
    have hnorm_sq : ‖sdpgLinearOp A B (palmgPrimalIterate R y k) - sdpgRhs b‖ ^ 2 = 1 := by
      rw [norm_sdpgLinearOp_sub_sdpgRhs_sq, palmgPrimalIterate_fst, palmgPrimalIterate_snd]
      by_cases hk : Even k
      · rw [hA_res_even k hk]
        simp [B, y, EuclideanSpace.norm_sq_eq]
      · rw [hA_res_odd k hk]
        simp [B, y, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg (sdpgLinearOp A B (palmgPrimalIterate R y k) - sdpgRhs b)]
  refine ⟨f, A, b, B, P, 1, 1, 1, W, R, y, lam, mu, ε,
    convexOn_const 0 convex_univ, differentiable_const 0,
    isClosed_singleton, convex_singleton 0, one_pos, one_pos, one_pos,
    ?_, ?_, ?_, ?_, fun k ↦ by positivity, ?_, ?_, hkkt_ge_one, ?_⟩
  · intro k
    have hmat : (W k).toMatrix - (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      simp [W]
    rw [hmat]
    exact Matrix.PosSemidef.zero
  · rw [hasSDPGFeasible_def]
    refine ⟨WithLp.toLp 2 ((symmOne : Matrix.SymmFrobenius (Fin 1)), 0),
      mem_sdpgConeSet_iff.mpr ⟨?_, rfl⟩, ?_⟩
    · have h1 : (symmOne : Matrix.SymmFrobenius (Fin 1)) =
          factorMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        apply Matrix.SymmFrobenius.toMatrix_injective
        simp
      rw [withLp_fst_toLp', h1]
      exact factorMatrix_mem_psdCone _
    · apply WithLp.ofLp_injective
      apply Prod.ext
      · change WithLp.fst (sdpgLinearOp A B (WithLp.toLp 2 (symmOne, 0))) =
          WithLp.fst (sdpgRhs b : SdpgDualSpace (Fin 1) (Fin 1))
        have h1 : A symmOne = b := by
          simpa using hA_smul 1
        simp [h1]
      · change WithLp.snd (sdpgLinearOp A B (WithLp.toLp 2 (symmOne, 0))) =
          WithLp.snd (sdpgRhs b : SdpgDualSpace (Fin 1) (Fin 1))
        simp [B]
  · rw [isPALMGSequence_def]
    intro k
    have hproj : Optimization.metricProj P 0 = 0 := Optimization.metricProj_eq_self rfl
    refine ⟨?_, ?_, ?_⟩
    · simp [B, mu, y, hproj]
    · rw [hW_id k]
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        rw [hA_res_odd (k + 1) hk1]
        apply WithLp.ofLp_injective
        ext i
        fin_cases i
        simp [lam, hk, hk1]
        norm_num
      · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        rw [hA_res_even (k + 1) hk1]
        apply WithLp.ofLp_injective
        ext i
        fin_cases i
        simp [lam, hk, hk1]
        norm_num
    · simp [B, mu, hproj]
  · refine Set.Finite.isBounded (s :=
        {WithLp.toLp 2 ((1 / 2 : ℝ) • (symmOne : Matrix.SymmFrobenius (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin 1))),
         WithLp.toLp 2 ((3 / 2 : ℝ) • (symmOne : Matrix.SymmFrobenius (Fin 1)),
            (0 : EuclideanSpace ℝ (Fin 1)))}) (by simp) |>.subset ?_
    rintro z ⟨k, rfl⟩
    by_cases hk : Even k
    · left
      simp [palmgPrimalIterate_def, hX_even k hk, y]
    · right
      simp [palmgPrimalIterate_def, hX_odd k hk, y]
  · have hgeo : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (summable_nat_add_iff 1).mpr hgeo
  · intro k
    have hlit :
        gradient f (factorMatrix (R (k + 1))) - A.adjoint (lam k) +
            (1 : ℝ) • ((symmMulVec (W k) (A (factorMatrix (R (k + 1))) - b)).ofLp 0 •
              (symmOne : Matrix.SymmFrobenius (Fin 1))) +
            (1 : ℝ) • B.adjoint (B (factorMatrix (R (k + 1))) - (1 : ℝ)⁻¹ • mu k -
              Optimization.metricProj P (B (factorMatrix (R (k + 1))) - (1 : ℝ)⁻¹ • mu k)) =
          0 := by
      rw [hgrad0, hAadj, hW_id k]
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        rw [hA_res_odd (k + 1) hk1]
        simp [B, lam, hk]
      · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        rw [hA_res_even (k + 1) hk1]
        have hcoef : (2 : ℝ) * (-1 / 2) = -1 := by norm_num
        simp [B, lam, hk, hcoef]
    rw [hlit, Optimization.erealSubdifferential_erealIndicator_eq_normalCone]
    have h0mem : (0 : Matrix.SymmFrobenius (Fin 1)) ∈
        Optimization.normalCone (ProperCone.psdCone (Fin 1) : Set _)
          (factorMatrix (R (k + 1))) + {0} := by
      rw [mem_add_singleton_iff', sub_zero]
      exact Optimization.zero_mem_normalCone (factorMatrix_mem_psdCone _)
    rw [Metric.infDist_zero_of_mem h0mem]
    positivity
  · intro htend
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hkkt_ge_one)
    linarith

end Witnesses

end Papers.arxiv_2605_17089
