module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daozhi Han, Nan Jiang, Jonah H. Nissan,
   Sayantan Sarkar, "A family of second order, linear, unconditionally stable methods for the
   Cahn-Hilliard-Navier-Stokes equations", arXiv:2608.26046, https://arxiv.org/abs/2608.26046.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26046.ClassicalStepIdentities

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Classical Unconditional Long-Time Stability

Formalizes the classical PDE energy-stability proof from `arXiv:2608.26046`
(`CHNS_final.tex`, Section `\label{uncon_stab}`, Theorem
`\label{main-th}`) on any bounded Gauss--Green domain $\Omega \subseteq \mathbb{R}^d$ under
standard Lean axioms:
- telescoping sum `\eqref{cpf7}` over $1 \le n \le N - 1$ built on the step-level energy
  identities in `ClassicalStepIdentities.lean`;
- unconditional long-time stability theorem `unconditional_stability_classical`
  for all $N \ge 2$, $\Delta t > 0$, $\theta \in (1/2, 1]$, $\varepsilon \ge 0$, $\nu > 0$,
  $M > 0$, $\lambda > 0$, and $\eta \ne 0$.

## Main declarations

- **Telescoping & main stability theorem (`\eqref{cpf7}`)**:
  `classical_telescoping_cpf7`, `unconditional_stability_classical`.

## Source correspondence

- `CHNS_final.tex` (Section `\label{uncon_stab}`):
  - Telescoping energy equality `\eqref{cpf7}`: `classical_telescoping_cpf7`.
  - Theorem `\label{main-th}` (`\eqref{cpf8}` and induction):
    `unconditional_stability_classical`.

## Formalization Notes

None (note that Lemma `\label{lm:G-form}` non-negativity of the $G$-norm, correcting the remark on
line 276 of `CHNS_final.tex`, is established in `DiscreteOperators.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_26046

open InnerProductSpace Laplacian MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace

section ClassicalStability

variable {d : ℕ}

private lemma isChnsSchemeClassical_of_succ
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {m : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u (m + 1)) :
    IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u m := by
  rw [IsChnsSchemeClassical_def] at hs ⊢
  rcases hs with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨h1, h2, h3, h4, h5, fun k hk ↦ h6 k (by omega), fun k hk ↦ h7 k (by omega),
    fun k hk ↦ h8 k (by omega), fun k hk ↦ h9 k (by omega), fun k hk ↦ h10 k (by omega),
    h11, h12, h13, h14, fun n hn ↦ h15 n (Finset.Ico_subset_Ico_right (by omega) hn)⟩

private lemma integrableOn_of_contOn_cl_sub
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω) (hcl : closure Ω ⊆ U)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g U) :
    IntegrableOn g Ω volume :=
  (hg.mono hcl).integrableOn_compact hΩ_bdd.isCompact_closure |>.mono_set subset_closure

private lemma contOn_grad_of_cd2
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (∇ f) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    (hf.fderivWithin hU.uniqueDiffOn le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hU hx).symm
  have hd : ContinuousOn (fderiv ℝ f) U := h1.continuousOn
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn hd

private lemma integrableOn_gNormSq_pair
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hcl : closure Ω ⊆ U)
    (θ ν ε : ℝ) (hν : ν ≠ 0) {u v : EuclideanSpace ℝ (Fin d) → E}
    (hu : ContinuousOn u U) (hv : ContinuousOn v U) :
    IntegrableOn (fun x ↦ LinearMultistep.gNormSq (matG2 θ ν ε) ![u x, v x]) Ω volume := by
  have heq : (fun x ↦ LinearMultistep.gNormSq (matG2 θ ν ε) ![u x, v x]) =
      fun x ↦ (2 * θ + 1) / 4 * ‖u x‖ ^ 2 + (-2 * θ + 1) / 4 * ‖v x‖ ^ 2 +
        (θ + 1) * (2 * θ - 1) / 4 * ‖u x - v x‖ ^ 2 +
        θ / 2 * (ε / ν) * ‖u x - v x‖ ^ 2 := by
    ext x; exact lm_G_form_eq θ hν ε (u x) (v x)
  rw [heq]
  have hcd := (hu.sub hv).norm.pow 2
  exact integrableOn_of_contOn_cl_sub hΩ_bdd hcl
    ((((continuousOn_const.mul (hu.norm.pow 2)).add
      (continuousOn_const.mul (hv.norm.pow 2))).add
      (continuousOn_const.mul hcd)).add (continuousOn_const.mul hcd))

private lemma integral_gNormSq_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω U : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hcl : closure Ω ⊆ U)
    {θ ν ε : ℝ} (hθ : 1 / 2 ≤ θ) (hε : 0 ≤ ε) (hν : 0 < ν)
    {u v : EuclideanSpace ℝ (Fin d) → E} (hu : ContinuousOn u U) (hv : ContinuousOn v U) :
    (2 * θ + 1) / 4 * (∫ x in Ω, ‖u x‖ ^ 2) - (2 * θ - 1) / 4 * (∫ x in Ω, ‖v x‖ ^ 2) ≤
      ∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![u x, v x] := by
  have hint_u : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl (hu.norm.pow 2)
  have hint_v : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) Ω volume :=
    integrableOn_of_contOn_cl_sub hΩ_bdd hcl (hv.norm.pow 2)
  have hint_G := integrableOn_gNormSq_pair hΩ_bdd hcl θ ν ε hν.ne' hu hv
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub
      (f := fun x ↦ (2 * θ + 1) / 4 * ‖u x‖ ^ 2)
      (g := fun x ↦ (2 * θ - 1) / 4 * ‖v x‖ ^ 2)
      (hint_u.const_mul _) (hint_v.const_mul _)]
  exact setIntegral_mono_on
    ((hint_u.const_mul _).sub (hint_v.const_mul _))
    hint_G hΩ_open.measurableSet fun x _ ↦
      (lm_G_form_eq_and_ge hθ hε hν (u x) (v x)).2

/-- **Classical telescoping energy identity `\eqref{cpf7}`**: summing `\eqref{cpf6}` over
$1 \le n \le N - 1$ for any $N \ge 1$. -/
theorem classical_telescoping_cpf7
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    (hΔt : Δt ≠ 0) (hν : ν ≠ 0) (hη : η ≠ 0) (hN : 1 ≤ N) :
    classicalInitialPairEnergyG Ω θ ν ε lam η (φ (N - 1)) (φ N) (q (N - 1)) (q N)
        (u (N - 1)) (u N) +
      (lam / 4) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) +
      (lam * η ^ 2 / 8) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2) +
      (1 / 4 : ℝ) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ∫ x in Ω, ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2) +
      Δt * ν * ∑ n ∈ Finset.Ico 1 N, vecGradL2NormSq Ω (interpOpSeq θ ν ε u n) +
      Δt * M * ∑ n ∈ Finset.Ico 1 N, (∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2) =
      classicalInitialPairEnergyG Ω θ ν ε lam η (φ 0) (φ 1) (q 0) (q 1) (u 0) (u 1) := by
  revert hs
  induction N, hN using Nat.le_induction with
  | base => intro _; simp
  | succ m hm ih =>
    intro hs
    have hstep :=
      classical_step_identity_cpf6 hs hΔt hν hη (Finset.mem_Ico.mpr ⟨hm, Nat.lt_succ_self m⟩)
    have him := ih (isChnsSchemeClassical_of_succ hs)
    rw [Nat.add_sub_cancel, Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm,
      Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
    simp only [mul_add]
    linarith

/-- **Theorem `\label{main-th}` (Unconditional long-time energy stability — classical PDE
formulation)**: for any bounded Gauss--Green domain $\Omega \subseteq \mathbb{R}^d$, any step count
$N \ge 2$, and parameters $\Delta t > 0$, $\theta > 1/2$ (in particular $\theta \in (1/2, 1]$),
$\varepsilon \ge 0$, $\nu > 0$, $M > 0$, $\lambda > 0$, $\eta \ne 0$, every classical solution
trajectory of Algorithm `\label{Algo-CHNS}` satisfies
$$E_N + \frac{4}{2\theta+1}\sum_{n=1}^{N-1} D_n \le
  \left(\frac{2\theta-1}{2\theta+1}\right)^N E_0 +
  2\left(1 - \left(\frac{2\theta-1}{2\theta+1}\right)^N\right) G_1.$$ -/
theorem unconditional_stability_classical
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Δt θ ν ε M lam η : ℝ} {φ q μ p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {N : ℕ}
    (hs : IsChnsSchemeClassical Ω U D Δt θ ν ε M lam η φ q μ p u N)
    (hN : 2 ≤ N) (hΔt : 0 < Δt) (hθ1 : 1 / 2 < θ)
    (hε : 0 ≤ ε) (hν : 0 < ν) (hM : 0 < M) (hlam : 0 < lam) (hη : η ≠ 0) :
    classicalSpatialEnergy Ω lam η (φ N) (q N) (u N) +
      (lam / (2 * θ + 1)) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) +
      (lam * η ^ 2 / (2 * (2 * θ + 1))) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2) +
      (1 / (2 * θ + 1)) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ∫ x in Ω, ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2) +
      (4 * Δt * ν / (2 * θ + 1)) *
        ∑ n ∈ Finset.Ico 1 N, vecGradL2NormSq Ω (interpOpSeq θ ν ε u n) +
      (4 * Δt * M / (2 * θ + 1)) *
        ∑ n ∈ Finset.Ico 1 N, (∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2) ≤
      ((2 * θ - 1) / (2 * θ + 1)) ^ N *
        classicalSpatialEnergy Ω lam η (φ 0) (q 0) (u 0) +
      2 * (1 - ((2 * θ - 1) / (2 * θ + 1)) ^ N) *
        classicalInitialPairEnergyG Ω θ ν ε lam η (φ 0) (φ 1) (q 0) (q 1) (u 0) (u 1) := by
  have htel_orig := classical_telescoping_cpf7 hs hΔt.ne' hν.ne' hη (by omega : 1 ≤ N)
  have hstep_orig : ∀ n ∈ Finset.Ico 1 N,
      (classicalInitialPairEnergyG Ω θ ν ε lam η (φ n) (φ (n + 1)) (q n) (q (n + 1))
          (u n) (u (n + 1)) -
        classicalInitialPairEnergyG Ω θ ν ε lam η (φ (n - 1)) (φ n) (q (n - 1)) (q n)
          (u (n - 1)) (u n)) +
        ((lam / 4) * (coeffF θ ν ε *
            ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) +
          (lam * η ^ 2 / 8) * (coeffF θ ν ε *
            ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2) +
          (1 / 4 : ℝ) * (coeffF θ ν ε *
            ∫ x in Ω, ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2) +
          Δt * ν * vecGradL2NormSq Ω (interpOpSeq θ ν ε u n) +
          Δt * M * (∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2)) = 0 :=
    fun n hn ↦ classical_step_identity_cpf6 hs hΔt.ne' hν.ne' hη hn
  rcases (IsChnsSchemeClassical_def Ω U D Δt θ ν ε M lam η φ q μ p u N).mp hs with
    ⟨hΩ_open, hΩ_bdd, hU, hcl, _, hφ, hq, _, _, hu, _, _, _, _, _⟩
  let E : ℕ → ℝ := fun k ↦
    if k ≤ N then classicalSpatialEnergy Ω lam η (φ k) (q k) (u k) else 0
  let Dstep : ℕ → ℝ := fun n ↦
    if n < N then
      (lam / 4) * (coeffF θ ν ε *
        ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) +
      (lam * η ^ 2 / 8) * (coeffF θ ν ε *
        ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2) +
      (1 / 4 : ℝ) * (coeffF θ ν ε *
        ∫ x in Ω, ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2) +
      Δt * ν * vecGradL2NormSq Ω (interpOpSeq θ ν ε u n) +
      Δt * M * (∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2)
    else 0
  let Graw : ℕ → ℝ := fun k ↦
    classicalInitialPairEnergyG Ω θ ν ε lam η (φ (k - 1)) (φ k) (q (k - 1)) (q k)
      (u (k - 1)) (u k)
  let G : ℕ → ℝ := fun k ↦
    if k ≤ N then Graw k else Graw 1 - ∑ n ∈ Finset.Ico 1 k, Dstep n
  have hD_nn : ∀ n ≥ 1, 0 ≤ Dstep n := by
    intro n _
    dsimp only [Dstep]
    split_ifs with hnN
    · have hcF := coeffF_nonneg hθ1.le hε hν
      have hi1 : 0 ≤ ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hi2 : 0 ≤ ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hi3 : 0 ≤ ∫ x in Ω, ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hi4 : 0 ≤ vecGradL2NormSq Ω (interpOpSeq θ ν ε u n) := vecGradL2NormSq_nonneg _ _
      have hi5 : 0 ≤ ∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have ht1 : 0 ≤ (lam / 4) * (coeffF θ ν ε *
          ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) :=
        mul_nonneg (by positivity) (mul_nonneg hcF hi1)
      have ht2 : 0 ≤ (lam * η ^ 2 / 8) * (coeffF θ ν ε *
          ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2) :=
        mul_nonneg (by positivity) (mul_nonneg hcF hi2)
      have ht3 : 0 ≤ (1 / 4 : ℝ) * (coeffF θ ν ε *
          ∫ x in Ω, ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2) :=
        mul_nonneg (by positivity) (mul_nonneg hcF hi3)
      have ht4 : 0 ≤ Δt * ν * vecGradL2NormSq Ω (interpOpSeq θ ν ε u n) :=
        mul_nonneg (by positivity) hi4
      have ht5 : 0 ≤ Δt * M * (∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2) :=
        mul_nonneg (by positivity) hi5
      linarith
    · exact le_rfl
  have hsum_eq : ∑ n ∈ Finset.Ico 1 N, Dstep n =
      (lam / 4) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) +
      (lam * η ^ 2 / 8) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2) +
      (1 / 4 : ℝ) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ∫ x in Ω, ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2) +
      Δt * ν * ∑ n ∈ Finset.Ico 1 N, vecGradL2NormSq Ω (interpOpSeq θ ν ε u n) +
      Δt * M * ∑ n ∈ Finset.Ico 1 N, (∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2) := by
    have hcongr : ∑ n ∈ Finset.Ico 1 N, Dstep n =
        ∑ n ∈ Finset.Ico 1 N,
          ((lam / 4) * (coeffF θ ν ε *
            ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) +
          (lam * η ^ 2 / 8) * (coeffF θ ν ε *
            ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2) +
          (1 / 4 : ℝ) * (coeffF θ ν ε *
            ∫ x in Ω, ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2) +
          Δt * ν * vecGradL2NormSq Ω (interpOpSeq θ ν ε u n) +
          Δt * M * (∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2)) :=
      Finset.sum_congr rfl fun n hn ↦ by
        simp only [Dstep, (Finset.mem_Ico.mp hn).2, ↓reduceIte]
    rw [hcongr]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have htel_N : Graw N + ∑ n ∈ Finset.Ico 1 N, Dstep n = Graw 1 := by
    dsimp only [Graw]; linarith
  have hGD : ∀ n ≥ 1, G (n + 1) - G n + Dstep n = 0 := by
    intro n hn1
    by_cases hn_lt : n < N
    · have h1 : n + 1 ≤ N := by omega
      have h2 : n ≤ N := by omega
      have hstep := hstep_orig n (Finset.mem_Ico.mpr ⟨hn1, hn_lt⟩)
      dsimp only [G, Graw, Dstep]
      simp only [h1, h2, hn_lt, ↓reduceIte]
      exact hstep
    · by_cases hn_eq : n = N
      · subst n
        dsimp only [G, Dstep]
        simp only [Nat.not_add_one_le_self, le_rfl, lt_self_iff_false, ↓reduceIte,
          Finset.sum_Ico_succ_top (by omega : 1 ≤ N)]
        linarith
      · dsimp only [G, Dstep]
        have h1 : ¬(n + 1 ≤ N) := by omega
        have h2 : ¬(n ≤ N) := by omega
        simp only [h1, h2, hn_lt, ↓reduceIte, Finset.sum_Ico_succ_top hn1]
        ring
  have hEG : ∀ n ≥ 1, (2 * θ + 1) / 4 * E n - (2 * θ - 1) / 4 * E (n - 1) ≤ G n := by
    intro n hn1
    by_cases hnN : n ≤ N
    · have hgrad_c : ∀ k ≤ N, ContinuousOn (∇ (φ k)) U := fun k hk ↦
        contOn_grad_of_cd2 hU (hφ k hk)
      have hb_φ := integral_gNormSq_lower_bound hΩ_open hΩ_bdd hcl hθ1.le hε hν
        (hgrad_c n hnN) (hgrad_c (n - 1) (by omega))
      have hb_q : (2 * θ + 1) / 4 * (∫ x in Ω, (q n x) ^ 2) -
          (2 * θ - 1) / 4 * (∫ x in Ω, (q (n - 1) x) ^ 2) ≤
          ∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![q n x, q (n - 1) x] := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          integral_gNormSq_lower_bound hΩ_open hΩ_bdd hcl hθ1.le hε hν
            (hq n hnN).continuousOn (hq (n - 1) (by omega)).continuousOn
      have hb_u := integral_gNormSq_lower_bound hΩ_open hΩ_bdd hcl hθ1.le hε hν
        (hu n hnN).continuousOn (hu (n - 1) (by omega)).continuousOn
      have hnm1 : n - 1 ≤ N := by omega
      dsimp only [E, G, Graw]
      rw [classicalSpatialEnergy_def, classicalSpatialEnergy_def, classicalInitialPairEnergyG_def]
      simp only [hnN, hnm1, ↓reduceIte]
      nlinarith [show 0 < lam * η ^ 2 / 2 by positivity]
    · have hGn_eq : G n = Graw N := by
        have hsum_cut : ∑ j ∈ Finset.Ico 1 n, Dstep j = ∑ j ∈ Finset.Ico 1 N, Dstep j := by
          symm
          refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega)) fun j hj hjn ↦ ?_
          rw [Finset.mem_Ico] at hj hjn
          have hnotlt : ¬j < N := by omega
          dsimp only [Dstep]
          simp only [hnotlt, ↓reduceIte]
        dsimp only [G]
        simp only [hnN, ↓reduceIte, hsum_cut]
        linarith
      have hGrawN_nn : 0 ≤ Graw N := by
        dsimp only [Graw]
        rw [classicalInitialPairEnergyG_def]
        have hi1 :
            0 ≤ ∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![∇ (φ N) x, ∇ (φ (N - 1)) x] :=
          integral_nonneg fun x ↦ gNormSq_matG2_nonneg hθ1 hε hν _
        have hi2 : 0 ≤ ∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![q N x, q (N - 1) x] :=
          integral_nonneg fun x ↦ gNormSq_matG2_nonneg hθ1 hε hν _
        have hi3 : 0 ≤ ∫ x in Ω, LinearMultistep.gNormSq (matG2 θ ν ε) ![u N x, u (N - 1) x] :=
          integral_nonneg fun x ↦ gNormSq_matG2_nonneg hθ1 hε hν _
        nlinarith [show 0 < lam * η ^ 2 / 2 by positivity]
      have hE_prev_nn : 0 ≤ E (n - 1) := by
        dsimp only [E]
        split_ifs with hle
        · rw [classicalSpatialEnergy_def]
          have hi1 : 0 ≤ ∫ x in Ω, ‖∇ (φ (n - 1)) x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
          have hi2 : 0 ≤ ∫ x in Ω, (q (n - 1) x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
          have hi3 : 0 ≤ ∫ x in Ω, ‖u (n - 1) x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
          nlinarith [show 0 < lam * η ^ 2 / 2 by positivity]
        · exact le_rfl
      dsimp only [E]
      simp only [hnN, ↓reduceIte, hGn_eq]
      have hcoef_nn : 0 ≤ (2 * θ - 1) / 4 := by linarith
      nlinarith
  have hind := energy_stability_induction hθ1 hD_nn hEG hGD (by omega : 1 ≤ N)
  dsimp only [E, G, Graw] at hind
  simp only [le_rfl, Nat.zero_le N, (by omega : 1 ≤ N), ↓reduceIte] at hind
  have hden_pos : 0 < 2 * θ + 1 := by linarith
  rw [hsum_eq] at hind
  have h1 : (4 / (2 * θ + 1)) * ((lam / 4) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
      ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2)) =
      (lam / (2 * θ + 1)) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ∫ x in Ω, ‖∇ (φ (n + 1)) x - (2 : ℝ) • ∇ (φ n) x + ∇ (φ (n - 1)) x‖ ^ 2) := by
    field_simp [hden_pos.ne']
  have h2 : (4 / (2 * θ + 1)) * ((lam * η ^ 2 / 8) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
      ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2)) =
      (lam * η ^ 2 / (2 * (2 * θ + 1))) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ∫ x in Ω, ‖q (n + 1) x - (2 : ℝ) • q n x + q (n - 1) x‖ ^ 2) := by
    field_simp [hden_pos.ne']; ring
  have h3 : (4 / (2 * θ + 1)) * ((1 / 4 : ℝ) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
      ∫ x in Ω, ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2)) =
      (1 / (2 * θ + 1)) * (coeffF θ ν ε * ∑ n ∈ Finset.Ico 1 N,
        ∫ x in Ω, ‖u (n + 1) x - (2 : ℝ) • u n x + u (n - 1) x‖ ^ 2) := by
    field_simp [hden_pos.ne']
  have h4 : (4 / (2 * θ + 1)) *
      (Δt * ν * ∑ n ∈ Finset.Ico 1 N, vecGradL2NormSq Ω (interpOpSeq θ ν ε u n)) =
      (4 * Δt * ν / (2 * θ + 1)) *
        ∑ n ∈ Finset.Ico 1 N, vecGradL2NormSq Ω (interpOpSeq θ ν ε u n) := by
    field_simp [hden_pos.ne']
  have h5 : (4 / (2 * θ + 1)) *
      (Δt * M * ∑ n ∈ Finset.Ico 1 N, (∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2)) =
      (4 * Δt * M / (2 * θ + 1)) *
        ∑ n ∈ Finset.Ico 1 N, (∫ x in Ω, ‖∇ (extrapOpSeq θ μ n) x‖ ^ 2) := by
    field_simp [hden_pos.ne']
  linarith

end ClassicalStability

end Papers.arxiv_2608_26046

end
