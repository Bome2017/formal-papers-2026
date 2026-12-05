module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ConicalAveraged

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Relocated Fixed-Point Iterations for Conically Averaged Operators

Formalization of Sections 2 and 3 of Atenas, Dao, and Tam (`arXiv:2601.15531v2`,
`final-arxiv.tex`, *Variable Stepsize Distributed Forward-Backward Splitting Methods as
Relocated Fixed-Point Iterations*):

1. **Preliminary Opial and Robbins–Siegmund bridges**: combined approximate-anchor Opial
   boundedness and weak-cluster convergence (`opial_approx_bounded_and_cluster`),
   together with the nonnegative-sequence Robbins–Siegmund theorem
   (`robbins_siegmund`).
2. **Fixed-point relocators**: the predicate `IsFixedPointRelocator` (`d:FPR`),
   identity-on-fixed-points and inverse properties
   (`IsFixedPointRelocator.self_eqOn_id`, `IsFixedPointRelocator.invOn`), and the
   fixed-point agreement transfer principle (`IsFixedPointRelocator.of_eqOn`).
3. **Relocated anchor sequences and convergence**: recursive anchor sequence `relocAnchorSeq`
   (`l:aux-seq`), relocated Krasnosel'skii–Mann iteration `relocIter`, boundedness and strong
   residual convergence (`relocIter_isBounded_and_residual_tendsto_zero`), weak convergence of
   both `z_k` and `T_{θ_k, γ_k} z_k` (`relocIter_tendsto_toWeakSpace`, `t:FPR-convergence`), and
   the `o(1/(k+1))` minimum-squared-residual and `O(1/√(k+1))` ergodic residual complexity
   estimates under summable squared-Lipschitz excesses.

## Main declarations

- `opial_approx_bounded_and_cluster`, `robbins_siegmund`
- `IsFixedPointRelocator`, `isFixedPointRelocator_def`,
  `isFixedPointRelocator_iff`,
  `IsFixedPointRelocator.self_eqOn_id`,
  `IsFixedPointRelocator.invOn`, `IsFixedPointRelocator.of_eqOn`
- `relocAnchorSeq`, `relocAnchorSeq_mem_and_tendsto`
- `relocIter`, `relocIter_isOpialSeq`,
  `relocIter_isBounded_and_residual_tendsto_zero`,
  `relocIter_tendsto_toWeakSpace`,
  `relocIter_residual_complexity`

## Source correspondence

- Section 2: `\label{l:known-J}` (`IsMaximalMonotone.resolvent_relocate`,
  `IsMaximalMonotone.continuousOn_resolvent`), `\label{t:edemi}`
  (`isParametricallyDemiclosed_id_sub_of_lipschitzWith_one`), `\label{l:parametric-DCP-extended}`
  (`isParametricallyDemiclosed_id_sub_of_isConicallyAveraged`), `\label{l:Opial}`
  (`opial_approx_bounded_and_cluster`), `\label{f:RS}` (`robbins_siegmund`).
- Section 3: `\label{d:FPR}` (`IsFixedPointRelocator`),
  `\label{r:FPR-inverse}` (`IsFixedPointRelocator.self_eqOn_id`, `IsFixedPointRelocator.invOn`),
  `\label{r:FPR}` (`IsFixedPointRelocator.of_eqOn`), `\label{l:aux-seq}`
  (`relocAnchorSeq_mem_and_tendsto`), `\label{t:FPR-convergence}`
  (`relocIter_isBounded_and_residual_tendsto_zero`, `relocIter_tendsto_toWeakSpace`), and the
  residual complexity remark (`relocIter_residual_complexity`).
-/

public section

open Bornology Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2601_15531

open MonotoneOperator

/-! ### Preliminary Bridges (Section 2) -/

section PreliminaryBridges

/-- **Approximate-anchor Opial theorem**: if $C \subseteq E$ is nonempty and for every $c \in C$
there exists $c_k \to c$ strongly such that $\lim_{k \to \infty} \|z_k - c_k\|$ exists, then
$(z_k)$ is bounded, and $(z_k)$ converges weakly to a point of $C$ if and only if all weak
cluster points of $(z_k)$ lie in $C$. -/
theorem opial_approx_bounded_and_cluster {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} {z : ℕ → E} (hC : C.Nonempty)
    (h : ∀ c ∈ C, ∃ cSeq : ℕ → E, Tendsto cSeq atTop (𝓝 c) ∧
      ∃ l : ℝ, Tendsto (fun k ↦ ‖z k - cSeq k‖) atTop (𝓝 l)) :
    Bornology.IsBounded (Set.range z) ∧
      ((∃ zStar ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (𝓝 (toWeakSpace ℝ E zStar))) ↔
        ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w : E,
          Tendsto (fun k ↦ toWeakSpace ℝ E (z (φ k))) atTop (𝓝 (toWeakSpace ℝ E w)) → w ∈ C) :=
  have hopial : IsOpialSeq C z := isOpialSeq_of_tendsto_approx h
  ⟨hopial.isBounded_range hC, hopial.tendsto_toWeakSpace_iff_cluster hC⟩

/-- **Robbins–Siegmund lemma (Lemma `\label{f:RS}`)**: if $(\alpha_k), (\beta_k), (\varepsilon_k)$
are nonnegative sequences ($\mathbb{R}_+$) satisfying $\sum_k \varepsilon_k < \infty$ and
$\alpha_{k+1} \le (1 + \varepsilon_k) \alpha_k - \beta_k$ for all $k$, then $(\alpha_k)$
converges to a nonnegative limit and $\sum_k \beta_k < \infty$. -/
theorem robbins_siegmund {α β ε : ℕ → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k) (hε : ∀ k, 0 ≤ ε k)
    (hrec : ∀ k, α (k + 1) ≤ (1 + ε k) * α k - β k) (hε_sum : Summable ε) :
    (∃ l ≥ 0, Tendsto α atTop (𝓝 l)) ∧ Summable β := by
  have hdet := robbins_siegmund_deterministic hα hε hβ (fun _ ↦ le_rfl)
    (fun k ↦ by simpa using hrec k) hε_sum summable_zero
  exact ⟨hdet.2.2.2, hdet.2.1⟩

end PreliminaryBridges

/-! ### Fixed-Point Relocators -/

section FixedPointRelocator

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A family of operators $(Q_{\delta \gets \gamma})_{\gamma, \delta \in \Gamma}$ on $E$ defines
*fixed-point relocators* for $(T_\gamma)_{\gamma \in \Gamma}$ with Lipschitz constants
$(L_{\delta \gets \gamma})_{\gamma, \delta \in \Gamma}$ in $[1, \infty)$ if:
1. $Q_{\delta \gets \gamma}$ maps $\mathrm{Fix}(T_\gamma)$ bijectively onto
   $\mathrm{Fix}(T_\delta)$;
2. $\delta \mapsto Q_{\delta \gets \gamma}(x)$ is continuous on $\Gamma$ for each
   $x \in \mathrm{Fix}(T_\gamma)$;
3. $Q_{\varepsilon \gets \delta}(Q_{\delta \gets \gamma}(x)) = Q_{\varepsilon \gets \gamma}(x)$
   for all $\gamma, \delta, \varepsilon \in \Gamma$ and $x \in \mathrm{Fix}(T_\gamma)$;
4. $L_{\delta \gets \gamma} \ge 1$ and $Q_{\delta \gets \gamma}$ is
   $L_{\delta \gets \gamma}$-Lipschitz. -/
@[expose] def IsFixedPointRelocator (Γ : Set ℝ) (T : ℝ → E → E)
    (Q : ℝ → ℝ → E → E) (L : ℝ → ℝ → ℝ) : Prop :=
  (∀ γ ∈ Γ, ∀ δ ∈ Γ,
    Set.BijOn (Q δ γ) (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ))) ∧
  (∀ γ ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ), ContinuousOn (fun δ ↦ Q δ γ x) Γ) ∧
  (∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ),
    Q ε δ (Q δ γ x) = Q ε γ x) ∧
  (∀ γ ∈ Γ, ∀ δ ∈ Γ, 1 ≤ L δ γ ∧ ∀ x y : E, ‖Q δ γ x - Q δ γ y‖ ≤ L δ γ * ‖x - y‖)

/-- Definitional equality for `IsFixedPointRelocator`. -/
theorem isFixedPointRelocator_def (Γ : Set ℝ) (T : ℝ → E → E)
    (Q : ℝ → ℝ → E → E) (L : ℝ → ℝ → ℝ) :
    IsFixedPointRelocator Γ T Q L =
      ((∀ γ ∈ Γ, ∀ δ ∈ Γ,
          Set.BijOn (Q δ γ) (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ))) ∧
        (∀ γ ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ), ContinuousOn (fun δ ↦ Q δ γ x) Γ) ∧
        (∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ),
          Q ε δ (Q δ γ x) = Q ε γ x) ∧
        (∀ γ ∈ Γ, ∀ δ ∈ Γ, 1 ≤ L δ γ ∧ ∀ x y : E, ‖Q δ γ x - Q δ γ y‖ ≤ L δ γ * ‖x - y‖)) :=
  rfl

/-- Characterization of `IsFixedPointRelocator`. -/
theorem isFixedPointRelocator_iff {Γ : Set ℝ} {T : ℝ → E → E}
    {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ} :
    IsFixedPointRelocator Γ T Q L ↔
      (∀ γ ∈ Γ, ∀ δ ∈ Γ,
        Set.BijOn (Q δ γ) (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ))) ∧
      (∀ γ ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ), ContinuousOn (fun δ ↦ Q δ γ x) Γ) ∧
      (∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ, ∀ x ∈ Function.fixedPoints (T γ),
        Q ε δ (Q δ γ x) = Q ε γ x) ∧
      (∀ γ ∈ Γ, ∀ δ ∈ Γ, 1 ≤ L δ γ ∧ ∀ x y : E, ‖Q δ γ x - Q δ γ y‖ ≤ L δ γ * ‖x - y‖) :=
  Iff.rfl

/-- Bijectivity projection of `IsFixedPointRelocator`: $Q_{\delta \gets \gamma}$ maps
$\mathrm{Fix}(T_\gamma)$ bijectively onto $\mathrm{Fix}(T_\delta)$. -/
theorem IsFixedPointRelocator.bijOn {Γ : Set ℝ} {T : ℝ → E → E}
    {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    {γ δ : ℝ} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) :
    Set.BijOn (Q δ γ) (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ)) :=
  hQ.1 γ hγ δ hδ

/-- Continuity projection of `IsFixedPointRelocator`: $\delta \mapsto Q_{\delta \gets \gamma}(x)$
is continuous on $\Gamma$ for every $x \in \mathrm{Fix}(T_\gamma)$. -/
theorem IsFixedPointRelocator.continuousOn {Γ : Set ℝ} {T : ℝ → E → E}
    {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    {γ : ℝ} (hγ : γ ∈ Γ) {x : E} (hx : x ∈ Function.fixedPoints (T γ)) :
    ContinuousOn (fun δ ↦ Q δ γ x) Γ :=
  hQ.2.1 γ hγ x hx

/-- Semigroup projection of `IsFixedPointRelocator`:
$Q_{\varepsilon \gets \delta}(Q_{\delta \gets \gamma}(x)) = Q_{\varepsilon \gets \gamma}(x)$ on
$\mathrm{Fix}(T_\gamma)$. -/
theorem IsFixedPointRelocator.comp_eq {Γ : Set ℝ} {T : ℝ → E → E}
    {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    {γ δ ε : ℝ} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) (hε : ε ∈ Γ) {x : E}
    (hx : x ∈ Function.fixedPoints (T γ)) :
    Q ε δ (Q δ γ x) = Q ε γ x :=
  hQ.2.2.1 γ hγ δ hδ ε hε x hx

/-- Lower bound $1 \le L_{\delta \gets \gamma}$ for a fixed-point relocator. -/
theorem IsFixedPointRelocator.one_le_lip {Γ : Set ℝ} {T : ℝ → E → E}
    {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    {γ δ : ℝ} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) :
    1 ≤ L δ γ :=
  (hQ.2.2.2 γ hγ δ hδ).1

/-- Lipschitz norm estimate for $Q_{\delta \gets \gamma}$. -/
theorem IsFixedPointRelocator.norm_sub_le {Γ : Set ℝ} {T : ℝ → E → E}
    {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    {γ δ : ℝ} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) (x y : E) :
    ‖Q δ γ x - Q δ γ y‖ ≤ L δ γ * ‖x - y‖ :=
  (hQ.2.2.2 γ hγ δ hδ).2 x y

/-- Bundled `LipschitzWith` bound for $Q_{\delta \gets \gamma}$. -/
theorem IsFixedPointRelocator.lipschitzWith {Γ : Set ℝ} {T : ℝ → E → E}
    {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    {γ δ : ℝ} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) :
    LipschitzWith (Real.toNNReal (L δ γ)) (Q δ γ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hL0 : 0 ≤ L δ γ := zero_le_one.trans (hQ.one_le_lip hγ hδ)
  rw [Real.coe_toNNReal _ hL0, dist_eq_norm, dist_eq_norm]
  exact hQ.norm_sub_le hγ hδ x y

/-- Self-relocation acts as the identity on $\mathrm{Fix}(T_\gamma)$:
$Q_{\gamma \gets \gamma}(y) = y$ for all $y \in \mathrm{Fix}(T_\gamma)$. -/
theorem IsFixedPointRelocator.self_eqOn_id {Γ : Set ℝ} {T : ℝ → E → E}
    {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    {γ : ℝ} (hγ : γ ∈ Γ) :
    Set.EqOn (Q γ γ) id (Function.fixedPoints (T γ)) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (hQ.bijOn hγ hγ).surjOn hy
  exact hQ.comp_eq hγ hγ hγ hx

/-- Mutual inversion of fixed-point relocators on fixed-point sets:
$Q_{\gamma \gets \delta}|_{\mathrm{Fix}(T_\delta)}$ is the two-sided inverse of
$Q_{\delta \gets \gamma}|_{\mathrm{Fix}(T_\gamma)}$. -/
theorem IsFixedPointRelocator.invOn {Γ : Set ℝ} {T : ℝ → E → E}
    {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ} (hQ : IsFixedPointRelocator Γ T Q L)
    {γ δ : ℝ} (hγ : γ ∈ Γ) (hδ : δ ∈ Γ) :
    Set.InvOn (Q γ δ) (Q δ γ) (Function.fixedPoints (T γ)) (Function.fixedPoints (T δ)) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · exact (hQ.comp_eq hγ hδ hγ hx).trans (hQ.self_eqOn_id hγ hx)
  · exact (hQ.comp_eq hδ hγ hδ hy).trans (hQ.self_eqOn_id hδ hy)

/-- **Multiple fixed-point relocators**: any Lipschitz family $\tilde{Q}_{\delta \gets \gamma}$
with constants $\tilde{L}_{\delta \gets \gamma} \ge 1$ that agrees with a fixed-point relocator
$Q_{\delta \gets \gamma}$ on $\mathrm{Fix}(T_\gamma)$ for all $\gamma, \delta \in \Gamma$ is
itself a fixed-point relocator for $(T_\gamma)_{\gamma \in \Gamma}$. -/
theorem IsFixedPointRelocator.of_eqOn {Γ : Set ℝ} {T : ℝ → E → E}
    {Q Q' : ℝ → ℝ → E → E} {L L' : ℝ → ℝ → ℝ}
    (hQ : IsFixedPointRelocator Γ T Q L)
    (heq : ∀ γ ∈ Γ, ∀ δ ∈ Γ, Set.EqOn (Q' δ γ) (Q δ γ) (Function.fixedPoints (T γ)))
    (hL' : ∀ γ ∈ Γ, ∀ δ ∈ Γ, 1 ≤ L' δ γ ∧ ∀ x y : E, ‖Q' δ γ x - Q' δ γ y‖ ≤ L' δ γ * ‖x - y‖) :
    IsFixedPointRelocator Γ T Q' L' := by
  refine ⟨fun γ hγ δ hδ ↦ ?_, fun γ hγ x hx ↦ ?_, fun γ hγ δ hδ ε hε x hx ↦ ?_, hL'⟩
  · exact (hQ.bijOn hγ hδ).congr (heq γ hγ δ hδ).symm
  · exact (hQ.continuousOn hγ hx).congr (fun δ hδ ↦ heq γ hγ δ hδ hx)
  · have hmem : Q δ γ x ∈ Function.fixedPoints (T δ) := (hQ.bijOn hγ hδ).mapsTo hx
    rw [heq γ hγ δ hδ hx, heq δ hδ ε hε hmem, heq γ hγ ε hε hx]
    exact hQ.comp_eq hγ hδ hε hx

end FixedPointRelocator

/-! ### Auxiliary Anchor Sequences and Relocated Fixed-Point Convergence -/

section RelocatedIteration

/-- Recursive anchor sequence $c_0 \in E$, $c_{k+1} = Q_{\gamma_{k+1} \gets \gamma_k}(c_k)$. -/
@[expose] def relocAnchorSeq {E : Type*} (Q : ℝ → ℝ → E → E) (γ : ℕ → ℝ) (c₀ : E) : ℕ → E
  | 0 => c₀
  | k + 1 => Q (γ (k + 1)) (γ k) (relocAnchorSeq Q γ c₀ k)

/-- Definitional unfolding of `relocAnchorSeq`. -/
theorem relocAnchorSeq_def {E : Type*} (Q : ℝ → ℝ → E → E) (γ : ℕ → ℝ) (c₀ : E) :
    ∀ k : ℕ, relocAnchorSeq Q γ c₀ k =
      match k with
      | 0 => c₀
      | m + 1 => Q (γ (m + 1)) (γ m) (relocAnchorSeq Q γ c₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value `relocAnchorSeq Q γ c₀ 0 = c₀`. -/
@[simp, grind =]
theorem relocAnchorSeq_zero {E : Type*} (Q : ℝ → ℝ → E → E) (γ : ℕ → ℝ) (c₀ : E) :
    relocAnchorSeq Q γ c₀ 0 = c₀ :=
  rfl

/-- Recursive step `relocAnchorSeq Q γ c₀ (k + 1)`. -/
@[simp, grind =]
theorem relocAnchorSeq_succ {E : Type*} (Q : ℝ → ℝ → E → E) (γ : ℕ → ℝ) (c₀ : E) (k : ℕ) :
    relocAnchorSeq Q γ c₀ (k + 1) = Q (γ (k + 1)) (γ k) (relocAnchorSeq Q γ c₀ k) :=
  rfl

/-- **Anchor-sequence invariance and strong convergence**: for a family $(T_{\theta, \gamma})$
whose fixed-point sets are independent of $\theta \in \Theta$ and relocator operators
$Q_{\delta \gets \gamma}$ satisfying bijection, continuity, and semigroup properties for
$(T_{\bar\theta, \gamma})_{\gamma \in \Gamma}$, if $\gamma_k \to \bar{\gamma}$ in $\Gamma$ and
$c_0 \in \mathrm{Fix}(T_{\theta_0, \gamma_0})$, then
$c_k \in \mathrm{Fix}(T_{\theta_k, \gamma_k})$ for all $k$ and
$c_k \to Q_{\bar\gamma \gets \gamma_0}(c_0) \in \mathrm{Fix}(T_{\bar\theta, \bar\gamma})$
strongly. -/
theorem relocAnchorSeq_mem_and_tendsto {E : Type*} [TopologicalSpace E]
    {Θ Γ : Set ℝ} {T : ℝ → ℝ → E → E} {Q : ℝ → ℝ → E → E} {θBar : ℝ}
    (hfix_eq : ∀ θ ∈ Θ, ∀ γ ∈ Γ, Function.fixedPoints (T θ γ) = Function.fixedPoints (T θBar γ))
    (hQ_bij : ∀ γ ∈ Γ, ∀ δ ∈ Γ,
      Set.BijOn (Q δ γ) (Function.fixedPoints (T θBar γ)) (Function.fixedPoints (T θBar δ)))
    (hQ_cont : ∀ γ ∈ Γ, ∀ x ∈ Function.fixedPoints (T θBar γ), ContinuousOn (fun δ ↦ Q δ γ x) Γ)
    (hQ_comp : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ, ∀ x ∈ Function.fixedPoints (T θBar γ),
      Q ε δ (Q δ γ x) = Q ε γ x)
    {θ γ : ℕ → ℝ} {γBar : ℝ} {c₀ : E}
    (hθ_mem : ∀ k, θ k ∈ Θ) (hγ_mem : ∀ k, γ k ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γBar)) (hγBar_mem : γBar ∈ Γ)
    (hc₀ : c₀ ∈ Function.fixedPoints (T (θ 0) (γ 0))) :
    (∀ k, relocAnchorSeq Q γ c₀ k ∈ Function.fixedPoints (T (θ k) (γ k))) ∧
      Q γBar (γ 0) c₀ ∈ Function.fixedPoints (T θBar γBar) ∧
      Tendsto (relocAnchorSeq Q γ c₀) atTop (𝓝 (Q γBar (γ 0) c₀)) := by
  have hc₀_bar : c₀ ∈ Function.fixedPoints (T θBar (γ 0)) := by
    rwa [← hfix_eq (θ 0) (hθ_mem 0) (γ 0) (hγ_mem 0)]
  have hmem_bar : ∀ k, relocAnchorSeq Q γ c₀ k ∈ Function.fixedPoints (T θBar (γ k)) := by
    intro k
    induction k with
    | zero => exact hc₀_bar
    | succ m ih => exact (hQ_bij (γ m) (hγ_mem m) (γ (m + 1)) (hγ_mem (m + 1))).mapsTo ih
  have hmem : ∀ k, relocAnchorSeq Q γ c₀ k ∈ Function.fixedPoints (T (θ k) (γ k)) := fun k ↦ by
    rw [hfix_eq (θ k) (hθ_mem k) (γ k) (hγ_mem k)]
    exact hmem_bar k
  have hclosed : ∀ k, relocAnchorSeq Q γ c₀ k = Q (γ k) (γ 0) c₀ := by
    intro k
    induction k with
    | zero =>
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := (hQ_bij (γ 0) (hγ_mem 0) (γ 0) (hγ_mem 0)).surjOn hc₀_bar
      rw [relocAnchorSeq_zero, ← hx₀_eq]
      exact (hQ_comp (γ 0) (hγ_mem 0) (γ 0) (hγ_mem 0) (γ 0) (hγ_mem 0) x₀ hx₀).symm
    | succ m ih =>
      rw [relocAnchorSeq_succ, ih]
      exact hQ_comp (γ 0) (hγ_mem 0) (γ m) (hγ_mem m) (γ (m + 1)) (hγ_mem (m + 1)) c₀ hc₀_bar
  have hlim_mem : Q γBar (γ 0) c₀ ∈ Function.fixedPoints (T θBar γBar) :=
    (hQ_bij (γ 0) (hγ_mem 0) γBar hγBar_mem).mapsTo hc₀_bar
  have hlim : Tendsto (relocAnchorSeq Q γ c₀) atTop (𝓝 (Q γBar (γ 0) c₀)) := by
    have ht : Tendsto (fun k ↦ Q (γ k) (γ 0) c₀) atTop (𝓝 (Q γBar (γ 0) c₀)) :=
      (hQ_cont (γ 0) (hγ_mem 0) c₀ hc₀_bar γBar hγBar_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hγ_lim, Eventually.of_forall hγ_mem⟩)
    exact ht.congr fun k ↦ (hclosed k).symm
  exact ⟨hmem, hlim_mem, hlim⟩

/-- Relocated fixed-point iteration
$z_{k+1} = Q_{\gamma_{k+1} \gets \gamma_k}\bigl((1 - \lambda_k) z_k +
\lambda_k T_{\theta_k, \gamma_k}(z_k)\bigr)$. -/
@[expose] def relocIter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℝ → ℝ → E → E) (Q : ℝ → ℝ → E → E)
    (θ γ lam : ℕ → ℝ) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 =>
    Q (γ (k + 1)) (γ k)
      ((1 - lam k) • relocIter T Q θ γ lam z₀ k +
        lam k • T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k))

/-- Definitional unfolding of `relocIter`. -/
theorem relocIter_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℝ → ℝ → E → E) (Q : ℝ → ℝ → E → E) (θ γ lam : ℕ → ℝ) (z₀ : E) :
    ∀ k : ℕ, relocIter T Q θ γ lam z₀ k =
      match k with
      | 0 => z₀
      | m + 1 =>
        Q (γ (m + 1)) (γ m)
          ((1 - lam m) • relocIter T Q θ γ lam z₀ m +
            lam m • T (θ m) (γ m) (relocIter T Q θ γ lam z₀ m))
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value `relocIter T Q θ γ lam z₀ 0 = z₀`. -/
@[simp, grind =]
theorem relocIter_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℝ → ℝ → E → E) (Q : ℝ → ℝ → E → E) (θ γ lam : ℕ → ℝ) (z₀ : E) :
    relocIter T Q θ γ lam z₀ 0 = z₀ :=
  rfl

/-- Recursive step `relocIter T Q θ γ lam z₀ (k + 1)`. -/
@[simp, grind =]
theorem relocIter_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ℝ → ℝ → E → E) (Q : ℝ → ℝ → E → E) (θ γ lam : ℕ → ℝ) (z₀ : E) (k : ℕ) :
    relocIter T Q θ γ lam z₀ (k + 1) =
      Q (γ (k + 1)) (γ k)
        ((1 - lam k) • relocIter T Q θ γ lam z₀ k +
          lam k • T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)) :=
  rfl

private lemma relocIter_one_step_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Set ℝ} {T : ℝ → ℝ → E → E} {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ}
    {η : ℝ → ℝ → ℝ} {θBar : ℝ} {θ γ lam : ℕ → ℝ} {k : ℕ}
    (hT_ca : IsConicallyAveraged (η (θ k) (γ k)) (T (θ k) (γ k)))
    (hQ : IsFixedPointRelocator Γ (T θBar) Q L)
    (hγk : γ k ∈ Γ) (hγk1 : γ (k + 1) ∈ Γ)
    {c : E} (hc : c ∈ Function.fixedPoints (T (θ k) (γ k)))
    (hlam : 0 ≤ lam k) (z₀ : E) :
    ‖relocIter T Q θ γ lam z₀ (k + 1) - Q (γ (k + 1)) (γ k) c‖ ^ 2 ≤
      L (γ (k + 1)) (γ k) ^ 2 *
        (‖relocIter T Q θ γ lam z₀ k - c‖ ^ 2 -
          lam k * ((1 - η (θ k) (γ k) * lam k) / η (θ k) (γ k)) *
            ‖relocIter T Q θ γ lam z₀ k -
              T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)‖ ^ 2) := by
  have hlip := hQ.norm_sub_le hγk hγk1
    ((1 - lam k) • relocIter T Q θ γ lam z₀ k +
      lam k • T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)) c
  have hsq : ‖relocIter T Q θ γ lam z₀ (k + 1) - Q (γ (k + 1)) (γ k) c‖ ^ 2 ≤
      (L (γ (k + 1)) (γ k) *
        ‖((1 - lam k) • relocIter T Q θ γ lam z₀ k +
          lam k • T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)) - c‖) ^ 2 := by
    rw [relocIter_succ]
    exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
  rw [mul_pow] at hsq
  have hdesc := hT_ca.norm_one_sub_smul_add_smul_sub_sq_le (relocIter T Q θ γ lam z₀ k) hc hlam
  exact hsq.trans (mul_le_mul_of_nonneg_left hdesc (sq_nonneg _))

private lemma eventually_ge_of_pos_lt_liminf {f : ℕ → ℝ}
    (hlim : (0 : EReal) < Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop) :
    ∃ δ > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, δ ≤ f k := by
  by_cases htop : Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop = ⊤
  · refine ⟨1, zero_lt_one, ?_⟩
    have hev : ∀ᶠ k in atTop, ((1 : ℝ) : EReal) < ((f k : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf (by rw [htop]; exact EReal.coe_lt_top 1)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
    exact ⟨k₀, fun k hk ↦ (EReal.coe_lt_coe_iff.mp (hk₀ k hk)).le⟩
  · have hbot : Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop ≠ ⊥ := by
      intro hb
      rw [hb] at hlim
      exact not_lt_bot hlim
    set L : ℝ := (Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop).toReal
    have hL_eq : (L : EReal) = Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop :=
      EReal.coe_toReal htop hbot
    have hL_pos : 0 < L := by
      rw [← EReal.coe_lt_coe_iff, hL_eq]
      exact hlim
    have hev : ∀ᶠ k in atTop, (((L / 2 : ℝ) : ℝ) : EReal) < ((f k : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf (by
        rw [← hL_eq, EReal.coe_lt_coe_iff]
        linarith)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
    exact ⟨L / 2, half_pos hL_pos, k₀, fun k hk ↦ (EReal.coe_lt_coe_iff.mp (hk₀ k hk)).le⟩

/-- **Opial property and residual decay for relocated iterations**: under the hypotheses of
Section 3, for any anchor $c_0 \in \mathrm{Fix}(T_{\bar\theta, \gamma_0})$ the shifted distance
$\|z_k - c_k\|$ converges, $(z_k)$ is an Opial sequence with respect to
$\mathrm{Fix}(T_{\bar\theta, \bar\gamma})$, $(z_k)$ is bounded, and
$z_k - T_{\theta_k, \gamma_k}(z_k) \to 0$ strongly. -/
theorem relocIter_isBounded_and_residual_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Θ Γ : Set ℝ} {T : ℝ → ℝ → E → E} {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ}
    {η : ℝ → ℝ → ℝ} {θBar : ℝ}
    (hT_ca : ∀ θ ∈ Θ, ∀ γ ∈ Γ, IsConicallyAveraged (η θ γ) (T θ γ))
    (hfix_eq : ∀ θ ∈ Θ, ∀ γ ∈ Γ, Function.fixedPoints (T θ γ) = Function.fixedPoints (T θBar γ))
    (hfix_ne : ∀ γ ∈ Γ, (Function.fixedPoints (T θBar γ)).Nonempty)
    (hQ : IsFixedPointRelocator Γ (T θBar) Q L)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : E)
    (hθ_mem : ∀ k, θ k ∈ Θ) (hγ_mem : ∀ k, γ k ∈ Γ)
    (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hL_sum : Summable (fun k ↦ L (γ (k + 1)) (γ k) - 1))
    (hlam_pos : ∀ k, 0 < lam k)
    (hliminf : (0 : EReal) <
      Filter.liminf (fun k ↦ (((η (θ k) (γ k))⁻¹ * lam k *
        (1 - η (θ k) (γ k) * lam k) : ℝ) : EReal)) atTop) :
    IsOpialSeq (Function.fixedPoints (T θBar γBar)) (relocIter T Q θ γ lam z₀) ∧
      Bornology.IsBounded (Set.range (relocIter T Q θ γ lam z₀)) ∧
      Tendsto (fun k ↦ relocIter T Q θ γ lam z₀ k -
        T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, k₀, hk₀⟩ := eventually_ge_of_pos_lt_liminf hliminf
  have hanchor : ∀ c₀ ∈ Function.fixedPoints (T θBar (γ 0)),
      ∃ l ≥ 0, Tendsto (fun k ↦ ‖relocIter T Q θ γ lam z₀ k - relocAnchorSeq Q γ c₀ k‖)
        atTop (𝓝 l) := by
    intro c₀ hc₀
    have hc₀' : c₀ ∈ Function.fixedPoints (T (θ 0) (γ 0)) := by
      rwa [hfix_eq (θ 0) (hθ_mem 0) (γ 0) (hγ_mem 0)]
    obtain ⟨hmem, -, -⟩ := relocAnchorSeq_mem_and_tendsto hfix_eq
      (fun γ₁ hγ₁ γ₂ hγ₂ ↦ hQ.bijOn hγ₁ hγ₂)
      (fun γ₁ hγ₁ x hx ↦ hQ.continuousOn hγ₁ hx)
      (fun γ₁ hγ₁ γ₂ hγ₂ γ₃ hγ₃ x hx ↦ hQ.comp_eq hγ₁ hγ₂ hγ₃ hx)
      hθ_mem hγ_mem hγ_lim hγBar_mem hc₀'
    let u : ℕ → ℝ := fun k ↦
      ‖relocIter T Q θ γ lam z₀ (k + k₀) - relocAnchorSeq Q γ c₀ (k + k₀)‖
    let α : ℕ → ℝ := fun k ↦ L (γ (k + k₀ + 1)) (γ (k + k₀)) - 1
    have hu_nn : ∀ k, 0 ≤ u k := fun _ ↦ norm_nonneg _
    have hα_nn : ∀ k, 0 ≤ α k := fun k ↦
      sub_nonneg.mpr (hQ.one_le_lip (hγ_mem (k + k₀)) (hγ_mem (k + k₀ + 1)))
    have hα_sum : Summable α := by
      simpa only [α, Nat.add_right_comm] using (summable_nat_add_iff k₀).mpr hL_sum
    have hrec : ∀ k, u (k + 1) ≤ (1 + α k) * u k - 0 + 0 := by
      intro k
      have hk_ge : k₀ ≤ k + k₀ := Nat.le_add_left k₀ k
      have hrate : δ ≤ (η (θ (k + k₀)) (γ (k + k₀)))⁻¹ * lam (k + k₀) *
          (1 - η (θ (k + k₀)) (γ (k + k₀)) * lam (k + k₀)) := hk₀ (k + k₀) hk_ge
      have hca := hT_ca (θ (k + k₀)) (hθ_mem (k + k₀)) (γ (k + k₀)) (hγ_mem (k + k₀))
      have hlam_k := hlam_pos (k + k₀)
      have hstep_sq := relocIter_one_step_sq hca hQ (hγ_mem (k + k₀)) (hγ_mem (k + k₀ + 1))
        (hmem (k + k₀)) hlam_k.le z₀
      have hcoef_pos : 0 ≤ lam (k + k₀) *
          ((1 - η (θ (k + k₀)) (γ (k + k₀)) * lam (k + k₀)) / η (θ (k + k₀)) (γ (k + k₀))) := by
        have heq : lam (k + k₀) *
            ((1 - η (θ (k + k₀)) (γ (k + k₀)) * lam (k + k₀)) / η (θ (k + k₀)) (γ (k + k₀))) =
            (η (θ (k + k₀)) (γ (k + k₀)))⁻¹ * lam (k + k₀) *
              (1 - η (θ (k + k₀)) (γ (k + k₀)) * lam (k + k₀)) := by
          field_simp [hca.1.ne']
        rw [heq]
        exact hδ_pos.le.trans hrate
      have hsub_sq : u (k + 1) ^ 2 ≤ (L (γ (k + k₀ + 1)) (γ (k + k₀)) * u k) ^ 2 := by
        rw [mul_pow]
        have hdrop : 0 ≤ lam (k + k₀) *
            ((1 - η (θ (k + k₀)) (γ (k + k₀)) * lam (k + k₀)) / η (θ (k + k₀)) (γ (k + k₀))) *
            ‖relocIter T Q θ γ lam z₀ (k + k₀) -
              T (θ (k + k₀)) (γ (k + k₀)) (relocIter T Q θ γ lam z₀ (k + k₀))‖ ^ 2 :=
          mul_nonneg hcoef_pos (sq_nonneg _)
        have hstep_sq' : u (k + 1) ^ 2 ≤
            L (γ (k + k₀ + 1)) (γ (k + k₀)) ^ 2 *
              (u k ^ 2 -
                lam (k + k₀) *
                  ((1 - η (θ (k + k₀)) (γ (k + k₀)) * lam (k + k₀)) /
                    η (θ (k + k₀)) (γ (k + k₀))) *
                  ‖relocIter T Q θ γ lam z₀ (k + k₀) -
                    T (θ (k + k₀)) (γ (k + k₀)) (relocIter T Q θ γ lam z₀ (k + k₀))‖ ^ 2) := by
          dsimp only [u]
          rw [Nat.add_right_comm k 1 k₀, relocAnchorSeq_succ]
          exact hstep_sq
        refine hstep_sq'.trans ?_
        exact mul_le_mul_of_nonneg_left (sub_le_self _ hdrop) (sq_nonneg _)
      have hL0 : 0 ≤ L (γ (k + k₀ + 1)) (γ (k + k₀)) :=
        zero_le_one.trans (hQ.one_le_lip (hγ_mem (k + k₀)) (hγ_mem (k + k₀ + 1)))
      have hle := le_of_sq_le_sq hsub_sq (mul_nonneg hL0 (hu_nn k))
      simpa only [α, add_sub_cancel, sub_zero, add_zero] using hle
    obtain ⟨l, hl0, hl⟩ :=
      (robbins_siegmund_deterministic hu_nn hα_nn (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hrec
        hα_sum summable_zero).2.2.2
    refine ⟨l, hl0, ?_⟩
    exact (tendsto_add_atTop_iff_nat k₀).mp hl
  have hopial : IsOpialSeq (Function.fixedPoints (T θBar γBar)) (relocIter T Q θ γ lam z₀) := by
    refine isOpialSeq_of_tendsto_approx fun cBar hcBar ↦ ?_
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := (hQ.bijOn (hγ_mem 0) hγBar_mem).surjOn hcBar
    have hc₀' : c₀ ∈ Function.fixedPoints (T (θ 0) (γ 0)) := by
      rwa [hfix_eq (θ 0) (hθ_mem 0) (γ 0) (hγ_mem 0)]
    obtain ⟨-, -, hclim⟩ := relocAnchorSeq_mem_and_tendsto hfix_eq
      (fun γ₁ hγ₁ γ₂ hγ₂ ↦ hQ.bijOn hγ₁ hγ₂)
      (fun γ₁ hγ₁ x hx ↦ hQ.continuousOn hγ₁ hx)
      (fun γ₁ hγ₁ γ₂ hγ₂ γ₃ hγ₃ x hx ↦ hQ.comp_eq hγ₁ hγ₂ hγ₃ hx)
      hθ_mem hγ_mem hγ_lim hγBar_mem hc₀'
    obtain ⟨l, -, hl⟩ := hanchor c₀ hc₀
    exact ⟨relocAnchorSeq Q γ c₀, hc₀_eq ▸ hclim, l, hl⟩
  have hbdd : Bornology.IsBounded (Set.range (relocIter T Q θ γ lam z₀)) :=
    hopial.isBounded_range (hfix_ne γBar hγBar_mem)
  have hres : Tendsto (fun k ↦ relocIter T Q θ γ lam z₀ k -
      T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)) atTop (𝓝 0) := by
    obtain ⟨c₀, hc₀⟩ := hfix_ne (γ 0) (hγ_mem 0)
    have hc₀' : c₀ ∈ Function.fixedPoints (T (θ 0) (γ 0)) := by
      rwa [hfix_eq (θ 0) (hθ_mem 0) (γ 0) (hγ_mem 0)]
    obtain ⟨hmem, -, -⟩ := relocAnchorSeq_mem_and_tendsto hfix_eq
      (fun γ₁ hγ₁ γ₂ hγ₂ ↦ hQ.bijOn hγ₁ hγ₂)
      (fun γ₁ hγ₁ x hx ↦ hQ.continuousOn hγ₁ hx)
      (fun γ₁ hγ₁ γ₂ hγ₂ γ₃ hγ₃ x hx ↦ hQ.comp_eq hγ₁ hγ₂ hγ₃ hx)
      hθ_mem hγ_mem hγ_lim hγBar_mem hc₀'
    obtain ⟨l, -, hl⟩ := hanchor c₀ hc₀
    have hL_lim : Tendsto (fun k ↦ L (γ (k + 1)) (γ k)) atTop (𝓝 1) := by
      have h0 := hL_sum.tendsto_atTop_zero
      simpa only [sub_add_cancel, zero_add] using h0.add_const 1
    have hrhs_lim : Tendsto (fun k ↦
        L (γ (k + 1)) (γ k) ^ 2 * ‖relocIter T Q θ γ lam z₀ k - relocAnchorSeq Q γ c₀ k‖ ^ 2 -
          ‖relocIter T Q θ γ lam z₀ (k + 1) - relocAnchorSeq Q γ c₀ (k + 1)‖ ^ 2)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦
          L (γ (k + 1)) (γ k) ^ 2 *
              ‖relocIter T Q θ γ lam z₀ k - relocAnchorSeq Q γ c₀ k‖ ^ 2 -
            ‖relocIter T Q θ γ lam z₀ (k + 1) - relocAnchorSeq Q γ c₀ (k + 1)‖ ^ 2)
          atTop (𝓝 (1 ^ 2 * l ^ 2 - l ^ 2)) :=
        ((hL_lim.pow 2).mul (hl.pow 2)).sub ((hl.comp (tendsto_add_atTop_nat 1)).pow 2)
      simpa only [one_pow, one_mul, sub_self] using h1
    have hsq_bound : ∀ᶠ k in atTop,
        δ * ‖relocIter T Q θ γ lam z₀ k - T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)‖ ^ 2 ≤
          L (γ (k + 1)) (γ k) ^ 2 *
              ‖relocIter T Q θ γ lam z₀ k - relocAnchorSeq Q γ c₀ k‖ ^ 2 -
            ‖relocIter T Q θ γ lam z₀ (k + 1) - relocAnchorSeq Q γ c₀ (k + 1)‖ ^ 2 := by
      refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
      have hca := hT_ca (θ k) (hθ_mem k) (γ k) (hγ_mem k)
      have hstep_sq := relocIter_one_step_sq hca hQ (hγ_mem k) (hγ_mem (k + 1))
        (hmem k) (hlam_pos k).le z₀
      have hrate : δ ≤ lam k * ((1 - η (θ k) (γ k) * lam k) / η (θ k) (γ k)) := by
        have heq : lam k * ((1 - η (θ k) (γ k) * lam k) / η (θ k) (γ k)) =
            (η (θ k) (γ k))⁻¹ * lam k * (1 - η (θ k) (γ k) * lam k) := by
          field_simp [hca.1.ne']
        rw [heq]
        exact hk₀ k hk
      have hL1 : 1 ≤ L (γ (k + 1)) (γ k) ^ 2 :=
        one_le_pow₀ (hQ.one_le_lip (hγ_mem k) (hγ_mem (k + 1)))
      have hmul1 : δ * ‖relocIter T Q θ γ lam z₀ k -
            T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)‖ ^ 2 ≤
          L (γ (k + 1)) (γ k) ^ 2 *
            (lam k * ((1 - η (θ k) (γ k) * lam k) / η (θ k) (γ k)) *
              ‖relocIter T Q θ γ lam z₀ k -
                T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)‖ ^ 2) := by
        calc δ * ‖relocIter T Q θ γ lam z₀ k -
              T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)‖ ^ 2
            ≤ 1 * (lam k * ((1 - η (θ k) (γ k) * lam k) / η (θ k) (γ k)) *
                ‖relocIter T Q θ γ lam z₀ k -
                  T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)‖ ^ 2) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right hrate (sq_nonneg _)
          _ ≤ L (γ (k + 1)) (γ k) ^ 2 * _ := by
              exact mul_le_mul_of_nonneg_right hL1
                (mul_nonneg (hδ_pos.le.trans hrate) (sq_nonneg _))
      rw [mul_sub] at hstep_sq
      rw [relocAnchorSeq_succ]
      linarith
    have hsq_lim : Tendsto (fun k ↦ ‖relocIter T Q θ γ lam z₀ k -
        T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)‖ ^ 2) atTop (𝓝 0) := by
      have hδ_sq : Tendsto (fun k ↦ δ * ‖relocIter T Q θ γ lam z₀ k -
          T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hsq_bound hrhs_lim
      simpa only [inv_mul_cancel_left₀ hδ_pos.ne', mul_zero] using hδ_sq.const_mul δ⁻¹
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm : Tendsto (fun k ↦ Real.sqrt (‖relocIter T Q θ γ lam z₀ k -
        T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      hsq_lim.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hnorm
  exact ⟨hopial, hbdd, hres⟩

/-- **Opial property helper for relocated iterations**: `(relocIter T Q θ γ lam z₀)` is an Opial
sequence with respect to $\mathrm{Fix}(T_{\bar\theta, \bar\gamma})$. -/
theorem relocIter_isOpialSeq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Θ Γ : Set ℝ} {T : ℝ → ℝ → E → E} {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ}
    {η : ℝ → ℝ → ℝ} {θBar : ℝ}
    (hT_ca : ∀ θ ∈ Θ, ∀ γ ∈ Γ, IsConicallyAveraged (η θ γ) (T θ γ))
    (hfix_eq : ∀ θ ∈ Θ, ∀ γ ∈ Γ, Function.fixedPoints (T θ γ) = Function.fixedPoints (T θBar γ))
    (hfix_ne : ∀ γ ∈ Γ, (Function.fixedPoints (T θBar γ)).Nonempty)
    (hQ : IsFixedPointRelocator Γ (T θBar) Q L)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : E)
    (hθ_mem : ∀ k, θ k ∈ Θ) (hγ_mem : ∀ k, γ k ∈ Γ)
    (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hL_sum : Summable (fun k ↦ L (γ (k + 1)) (γ k) - 1))
    (hlam_pos : ∀ k, 0 < lam k)
    (hliminf : (0 : EReal) <
      Filter.liminf (fun k ↦ (((η (θ k) (γ k))⁻¹ * lam k *
        (1 - η (θ k) (γ k) * lam k) : ℝ) : EReal)) atTop) :
    IsOpialSeq (Function.fixedPoints (T θBar γBar)) (relocIter T Q θ γ lam z₀) :=
  (relocIter_isBounded_and_residual_tendsto_zero hT_ca hfix_eq hfix_ne hQ z₀ hθ_mem hγ_mem
    hγBar_mem hγ_lim hL_sum hlam_pos hliminf).1

/-- **Weak convergence of relocated fixed-point iterations for conically averaged operators**:
if additionally $E$ is a real Hilbert space, $\Theta$ is closed, $(\theta_k)$ is bounded,
$\liminf_k \eta(\theta_k, \gamma_k) > 0$, and $(\theta, \gamma) \mapsto T_{\theta, \gamma}(z)$
is strongly continuous on $\Theta \times \Gamma$ for every $z \in E$, then both $(z_k)$ and
$(T_{\theta_k, \gamma_k}(z_k))$ converge weakly to the same fixed point in
$\mathrm{Fix}(T_{\bar\theta, \bar\gamma})$. -/
theorem relocIter_tendsto_toWeakSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Θ Γ : Set ℝ} {T : ℝ → ℝ → E → E} {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ}
    {η : ℝ → ℝ → ℝ} {θBar : ℝ}
    (hΘ_closed : IsClosed Θ)
    (hT_ca : ∀ θ ∈ Θ, ∀ γ ∈ Γ, IsConicallyAveraged (η θ γ) (T θ γ))
    (hfix_eq : ∀ θ ∈ Θ, ∀ γ ∈ Γ, Function.fixedPoints (T θ γ) = Function.fixedPoints (T θBar γ))
    (hfix_ne : ∀ γ ∈ Γ, (Function.fixedPoints (T θBar γ)).Nonempty)
    (hQ : IsFixedPointRelocator Γ (T θBar) Q L)
    (hT_cont : ∀ z : E, ContinuousOn (fun p : ℝ × ℝ ↦ T p.1 p.2 z) (Θ ×ˢ Γ))
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : E)
    (hθ_mem : ∀ k, θ k ∈ Θ) (hθ_bd : Bornology.IsBounded (Set.range θ))
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hL_sum : Summable (fun k ↦ L (γ (k + 1)) (γ k) - 1))
    (hlam_pos : ∀ k, 0 < lam k)
    (hliminf : (0 : EReal) <
      Filter.liminf (fun k ↦ (((η (θ k) (γ k))⁻¹ * lam k *
        (1 - η (θ k) (γ k) * lam k) : ℝ) : EReal)) atTop)
    (hliminf_η : (0 : EReal) <
      Filter.liminf (fun k ↦ ((η (θ k) (γ k) : ℝ) : EReal)) atTop) :
    ∃ zBar ∈ Function.fixedPoints (T θBar γBar),
      Tendsto (fun k ↦ toWeakSpace ℝ E (relocIter T Q θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ E zBar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ E
          (T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k))) atTop (𝓝 (toWeakSpace ℝ E zBar)) := by
  obtain ⟨hopial, -, hres⟩ := relocIter_isBounded_and_residual_tendsto_zero
    hT_ca hfix_eq hfix_ne hQ z₀ hθ_mem hγ_mem hγBar_mem hγ_lim hL_sum hlam_pos hliminf
  obtain ⟨δ, hδ_pos, k₁, hk₁⟩ := eventually_ge_of_pos_lt_liminf hliminf
  obtain ⟨c₁, hc₁_pos, k₂, hk₂⟩ := eventually_ge_of_pos_lt_liminf hliminf_η
  let c₂ : ℝ := 1 / (2 * Real.sqrt δ)
  let K : ℕ := max k₁ k₂
  have hη_bd_all : ∀ k ≥ K, c₁ ≤ η (θ k) (γ k) ∧ η (θ k) (γ k) ≤ c₂ := by
    intro k hk
    have hlow : c₁ ≤ η (θ k) (γ k) := hk₂ k (le_trans (le_max_right k₁ k₂) hk)
    have hrate : δ ≤ (η (θ k) (γ k))⁻¹ * lam k * (1 - η (θ k) (γ k) * lam k) :=
      hk₁ k (le_trans (le_max_left k₁ k₂) hk)
    have hη_pos : 0 < η (θ k) (γ k) := (hT_ca (θ k) (hθ_mem k) (γ k) (hγ_mem k)).1
    have hquad_le : (η (θ k) (γ k))⁻¹ * lam k * (1 - η (θ k) (γ k) * lam k) ≤
        1 / (4 * η (θ k) (γ k) ^ 2) := by
      have ht : η (θ k) (γ k) * lam k * (1 - η (θ k) (γ k) * lam k) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (η (θ k) (γ k) * lam k - 1 / 2)]
      calc (η (θ k) (γ k))⁻¹ * lam k * (1 - η (θ k) (γ k) * lam k)
          = (η (θ k) (γ k) * lam k * (1 - η (θ k) (γ k) * lam k)) / η (θ k) (γ k) ^ 2 := by
            field_simp [hη_pos.ne']
        _ ≤ (1 / 4) / η (θ k) (γ k) ^ 2 := by gcongr
        _ = 1 / (4 * η (θ k) (γ k) ^ 2) := by ring
    have hsq_le : η (θ k) (γ k) ^ 2 ≤ c₂ ^ 2 := by
      have hmul : δ * (4 * η (θ k) (γ k) ^ 2) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp (hrate.trans hquad_le)
      have hc₂_sq : c₂ ^ 2 = 1 / (4 * δ) := by
        dsimp only [c₂]
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hδ_pos.le]
        ring
      rw [hc₂_sq, le_div_iff₀ (by positivity)]
      linarith
    exact ⟨hlow, le_of_sq_le_sq hsq_le (by dsimp only [c₂]; positivity)⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hθ_bd
  have hθ_compact : IsCompact (Icc (-R) R) := isCompact_Icc
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w : E,
      Tendsto (fun k ↦ toWeakSpace ℝ E (relocIter T Q θ γ lam z₀ (φ k)))
        atTop (𝓝 (toWeakSpace ℝ E w)) →
      w ∈ Function.fixedPoints (T θBar γBar) := by
    intro φ hφ w hw
    let ψ : ℕ → ℕ := fun k ↦ φ (k + K)
    have hψ : StrictMono ψ := fun a b hab ↦ hφ (Nat.add_lt_add_right hab K)
    have hψ_mem : ∀ k, θ (ψ k) ∈ Icc (-R) R := fun k ↦ by
      have hb : |θ (ψ k)| ≤ R := hR (θ (ψ k)) (Set.mem_range_self _)
      exact abs_le.mp hb
    obtain ⟨θStar, -, τ, hτ, hθ_sub⟩ := hθ_compact.isSeqCompact hψ_mem
    have hθStar_mem : θStar ∈ Θ :=
      hΘ_closed.mem_of_tendsto hθ_sub (Eventually.of_forall fun k ↦ hθ_mem (ψ (τ k)))
    let σ : ℕ → ℕ := fun k ↦ ψ (τ k)
    have hσ_ge : ∀ k, K ≤ σ k := fun k ↦ by
      have hge := hφ.id_le (τ k + K)
      exact le_trans (Nat.le_add_left K (τ k)) hge
    have hp_lim : Tendsto (fun k ↦ (θ (σ k), γ (σ k))) atTop (𝓝 (θStar, γBar)) :=
      hθ_sub.prodMk_nhds (hγ_lim.comp (hψ.comp hτ).tendsto_atTop)
    have hx_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (relocIter T Q θ γ lam z₀ (σ k)))
        atTop (𝓝 (toWeakSpace ℝ E w)) :=
      hw.comp ((strictMono_id.add_const K).comp hτ).tendsto_atTop
    have hres_sub : Tendsto (fun k ↦ relocIter T Q θ γ lam z₀ (σ k) -
        T (θ (σ k)) (γ (σ k)) (relocIter T Q θ γ lam z₀ (σ k))) atTop (𝓝 0) :=
      hres.comp (hψ.comp hτ).tendsto_atTop
    have hw_fix : Function.IsFixedPt (T θStar γBar) w :=
      isFixedPt_of_tendsto_toWeakSpace_of_isConicallyAveraged
        (S := Θ ×ˢ Γ) (T := fun p : ℝ × ℝ ↦ T p.1 p.2)
        (x := fun k ↦ relocIter T Q θ γ lam z₀ (σ k))
        (p := fun k ↦ (θ (σ k), γ (σ k)))
        (η := fun k ↦ η (θ (σ k)) (γ (σ k)))
        hp_lim hx_weak hres_sub
        (fun k ↦ hT_ca (θ (σ k)) (hθ_mem (σ k)) (γ (σ k)) (hγ_mem (σ k)))
        hc₁_pos (fun k ↦ hη_bd_all (σ k) (hσ_ge k))
        (fun k ↦ ⟨hθ_mem (σ k), hγ_mem (σ k)⟩)
        (fun z ↦ hT_cont z (θStar, γBar) ⟨hθStar_mem, hγBar_mem⟩)
    rw [← hfix_eq θStar hθStar_mem γBar hγBar_mem]
    exact hw_fix
  obtain ⟨zBar, hzBar_mem, hzBar_weak⟩ :=
    (hopial.tendsto_toWeakSpace_iff_cluster (hfix_ne γBar hγBar_mem)).mpr hcluster
  have hres_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (relocIter T Q θ γ lam z₀ k -
      T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k))) atTop (𝓝 (toWeakSpace ℝ E 0)) :=
    ((toWeakSpaceCLM ℝ E).continuous.tendsto 0).comp hres
  have hT_weak : Tendsto (fun k ↦ toWeakSpace ℝ E
      (T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k))) atTop (𝓝 (toWeakSpace ℝ E zBar)) := by
    have heq : (fun k ↦ toWeakSpace ℝ E (T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k))) =
        fun k ↦ toWeakSpace ℝ E (relocIter T Q θ γ lam z₀ k) -
          toWeakSpace ℝ E (relocIter T Q θ γ lam z₀ k -
            T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)) := by
      ext k
      rw [← map_sub, sub_sub_cancel]
    rw [heq]
    simpa only [map_zero, sub_zero] using hzBar_weak.sub hres_weak
  exact ⟨zBar, hzBar_mem, hzBar_weak, hT_weak⟩

/-- **Residual complexity estimates**: if additionally
$\sum_k (L_{\gamma_{k+1} \gets \gamma_k}^2 - 1) < \infty$, then the squared residuals
$\|z_k - T_{\theta_k, \gamma_k}(z_k)\|^2$ are summable,
$\min_{i=0,\dots,k} \|z_i - T_{\theta_i, \gamma_i}(z_i)\|^2 = o\bigl(\frac{1}{k+1}\bigr)$, and
$\bigl\|\frac{1}{k+1} \sum_{i=0}^k (z_i - T_{\theta_i, \gamma_i}(z_i))\bigr\| =
O\bigl(\frac{1}{\sqrt{k+1}}\bigr)$. -/
theorem relocIter_residual_complexity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Θ Γ : Set ℝ} {T : ℝ → ℝ → E → E} {Q : ℝ → ℝ → E → E} {L : ℝ → ℝ → ℝ}
    {η : ℝ → ℝ → ℝ} {θBar : ℝ}
    (hT_ca : ∀ θ ∈ Θ, ∀ γ ∈ Γ, IsConicallyAveraged (η θ γ) (T θ γ))
    (hfix_eq : ∀ θ ∈ Θ, ∀ γ ∈ Γ, Function.fixedPoints (T θ γ) = Function.fixedPoints (T θBar γ))
    (hfix_ne : ∀ γ ∈ Γ, (Function.fixedPoints (T θBar γ)).Nonempty)
    (hQ : IsFixedPointRelocator Γ (T θBar) Q L)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : E)
    (hθ_mem : ∀ k, θ k ∈ Θ) (hγ_mem : ∀ k, γ k ∈ Γ)
    (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hLsq_sum : Summable (fun k ↦ L (γ (k + 1)) (γ k) ^ 2 - 1))
    (hlam_pos : ∀ k, 0 < lam k)
    (hliminf : (0 : EReal) <
      Filter.liminf (fun k ↦ (((η (θ k) (γ k))⁻¹ * lam k *
        (1 - η (θ k) (γ k) * lam k) : ℝ) : EReal)) atTop) :
    Summable (fun k ↦ ‖relocIter T Q θ γ lam z₀ k -
        T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)‖ ^ 2) ∧
      Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) *
        (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
          (fun i ↦ ‖relocIter T Q θ γ lam z₀ i -
            T (θ i) (γ i) (relocIter T Q θ γ lam z₀ i)‖ ^ 2)) atTop (𝓝 0) ∧
      Asymptotics.IsBigO atTop
        (fun k : ℕ ↦ ‖((k : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (k + 1),
          (relocIter T Q θ γ lam z₀ i - T (θ i) (γ i) (relocIter T Q θ γ lam z₀ i))‖)
        (fun k : ℕ ↦ 1 / Real.sqrt ((k : ℝ) + 1)) := by
  obtain ⟨δ, hδ_pos, k₀, hk₀⟩ := eventually_ge_of_pos_lt_liminf hliminf
  obtain ⟨c₀, hc₀⟩ := hfix_ne (γ 0) (hγ_mem 0)
  have hc₀' : c₀ ∈ Function.fixedPoints (T (θ 0) (γ 0)) := by
    rwa [hfix_eq (θ 0) (hθ_mem 0) (γ 0) (hγ_mem 0)]
  obtain ⟨hmem, -, -⟩ := relocAnchorSeq_mem_and_tendsto hfix_eq
    (fun γ₁ hγ₁ γ₂ hγ₂ ↦ hQ.bijOn hγ₁ hγ₂)
    (fun γ₁ hγ₁ x hx ↦ hQ.continuousOn hγ₁ hx)
    (fun γ₁ hγ₁ γ₂ hγ₂ γ₃ hγ₃ x hx ↦ hQ.comp_eq hγ₁ hγ₂ hγ₃ hx)
    hθ_mem hγ_mem hγ_lim hγBar_mem hc₀'
  let r : ℕ → E := fun k ↦
    relocIter T Q θ γ lam z₀ k - T (θ k) (γ k) (relocIter T Q θ γ lam z₀ k)
  let u : ℕ → ℝ := fun k ↦
    ‖relocIter T Q θ γ lam z₀ (k + k₀) - relocAnchorSeq Q γ c₀ (k + k₀)‖ ^ 2
  let α : ℕ → ℝ := fun k ↦ L (γ (k + k₀ + 1)) (γ (k + k₀)) ^ 2 - 1
  let b : ℕ → ℝ := fun k ↦ δ * ‖r (k + k₀)‖ ^ 2
  have hu_nn : ∀ k, 0 ≤ u k := fun _ ↦ sq_nonneg _
  have hα_nn : ∀ k, 0 ≤ α k := fun k ↦
    sub_nonneg.mpr (one_le_pow₀ (hQ.one_le_lip (hγ_mem (k + k₀)) (hγ_mem (k + k₀ + 1))))
  have hb_nn : ∀ k, 0 ≤ b k := fun _ ↦ by positivity
  have hα_sum : Summable α := by
    simpa only [α, Nat.add_right_comm] using (summable_nat_add_iff k₀).mpr hLsq_sum
  have hrec : ∀ k, u (k + 1) ≤ (1 + α k) * u k - b k + 0 := by
    intro k
    have hca := hT_ca (θ (k + k₀)) (hθ_mem (k + k₀)) (γ (k + k₀)) (hγ_mem (k + k₀))
    have hstep := relocIter_one_step_sq hca hQ (hγ_mem (k + k₀)) (hγ_mem (k + k₀ + 1))
      (hmem (k + k₀)) (hlam_pos (k + k₀)).le z₀
    have hrate : δ ≤ lam (k + k₀) *
        ((1 - η (θ (k + k₀)) (γ (k + k₀)) * lam (k + k₀)) / η (θ (k + k₀)) (γ (k + k₀))) := by
      have heq : lam (k + k₀) *
          ((1 - η (θ (k + k₀)) (γ (k + k₀)) * lam (k + k₀)) / η (θ (k + k₀)) (γ (k + k₀))) =
          (η (θ (k + k₀)) (γ (k + k₀)))⁻¹ * lam (k + k₀) *
            (1 - η (θ (k + k₀)) (γ (k + k₀)) * lam (k + k₀)) := by
        field_simp [hca.1.ne']
      rw [heq]
      exact hk₀ (k + k₀) (Nat.le_add_left k₀ k)
    have hL1 : 1 ≤ L (γ (k + k₀ + 1)) (γ (k + k₀)) ^ 2 :=
      one_le_pow₀ (hQ.one_le_lip (hγ_mem (k + k₀)) (hγ_mem (k + k₀ + 1)))
    have hmul : b k ≤ L (γ (k + k₀ + 1)) (γ (k + k₀)) ^ 2 *
        (lam (k + k₀) *
          ((1 - η (θ (k + k₀)) (γ (k + k₀)) * lam (k + k₀)) / η (θ (k + k₀)) (γ (k + k₀))) *
          ‖r (k + k₀)‖ ^ 2) := by
      calc b k = δ * ‖r (k + k₀)‖ ^ 2 := rfl
        _ ≤ 1 * (lam (k + k₀) *
              ((1 - η (θ (k + k₀)) (γ (k + k₀)) * lam (k + k₀)) /
                η (θ (k + k₀)) (γ (k + k₀))) * ‖r (k + k₀)‖ ^ 2) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right hrate (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hL1 (mul_nonneg (hδ_pos.le.trans hrate) (sq_nonneg _))
    have hstep' : u (k + 1) ≤ (1 + α k) * u k - L (γ (k + k₀ + 1)) (γ (k + k₀)) ^ 2 *
        (lam (k + k₀) *
          ((1 - η (θ (k + k₀)) (γ (k + k₀)) * lam (k + k₀)) / η (θ (k + k₀)) (γ (k + k₀))) *
          ‖r (k + k₀)‖ ^ 2) := by
      dsimp only [u, α, r]
      rw [Nat.add_right_comm k 1 k₀, relocAnchorSeq_succ, add_sub_cancel]
      rw [mul_sub] at hstep
      exact hstep
    linarith
  have hb_sum : Summable b :=
    (robbins_siegmund_deterministic hu_nn hα_nn hb_nn (fun _ ↦ le_rfl) hrec
      hα_sum summable_zero).2.1
  have hr_sum_shift : Summable (fun k ↦ ‖r (k + k₀)‖ ^ 2) := by
    have hrew : (fun k ↦ ‖r (k + k₀)‖ ^ 2) = fun k ↦ δ⁻¹ * b k := by
      ext k
      dsimp only [b]
      rw [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
    rw [hrew]
    exact hb_sum.mul_left δ⁻¹
  have hr_sum : Summable (fun k ↦ ‖r k‖ ^ 2) := (summable_nat_add_iff k₀).mp hr_sum_shift
  have hmin_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) *
      (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ (fun i ↦ ‖r i‖ ^ 2))
      atTop (𝓝 0) := by
    have htail : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.Ico m (2 * m + 2), ‖r i‖ ^ 2)
        atTop (𝓝 0) := by
      have htsum : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, ‖r i‖ ^ 2)
          atTop (𝓝 (∑' i, ‖r i‖ ^ 2)) := hr_sum.hasSum.tendsto_sum_nat
      have h2m : Tendsto (fun m : ℕ ↦ 2 * m + 2) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
      have hsub : Tendsto (fun m : ℕ ↦
          ∑ i ∈ Finset.range (2 * m + 2), ‖r i‖ ^ 2 - ∑ i ∈ Finset.range m, ‖r i‖ ^ 2)
          atTop (𝓝 ((∑' i, ‖r i‖ ^ 2) - ∑' i, ‖r i‖ ^ 2)) := (htsum.comp h2m).sub htsum
      simp only [sub_self] at hsub
      refine hsub.congr fun m ↦ ?_
      have hle : m ≤ 2 * m + 2 := by omega
      exact (eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico (fun i ↦ ‖r i‖ ^ 2) hle)).symm
    have hbound : ∀ k : ℕ, ((k : ℝ) + 1) *
        (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ (fun i ↦ ‖r i‖ ^ 2) ≤
        2 * ∑ i ∈ Finset.Ico (k / 2) (2 * (k / 2) + 2), ‖r i‖ ^ 2 := by
      intro k
      let m := k / 2
      let mn :=
        (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ (fun i ↦ ‖r i‖ ^ 2)
      have hmn_nn : 0 ≤ mn := (Finset.le_inf'_iff _ _).mpr fun _ _ ↦ sq_nonneg _
      have hsub : Finset.Ico m (k + 1) ⊆ Finset.Ico m (2 * m + 2) :=
        Finset.Ico_subset_Ico_right (by dsimp only [m]; omega)
      have hcard : (k + 1 : ℝ) ≤ 2 * ((Finset.Ico m (k + 1)).card : ℝ) := by
        rw [Nat.card_Ico]
        have hm : k + 1 ≤ 2 * (k + 1 - m) := by dsimp only [m]; omega
        exact_mod_cast hm
      have hsum_ge : ((Finset.Ico m (k + 1)).card : ℝ) * mn ≤
          ∑ i ∈ Finset.Ico m (k + 1), ‖r i‖ ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun i hi ↦
          Finset.inf'_le (fun j ↦ ‖r j‖ ^ 2)
            (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
      have hsum_le : ∑ i ∈ Finset.Ico m (k + 1), ‖r i‖ ^ 2 ≤
          ∑ i ∈ Finset.Ico m (2 * m + 2), ‖r i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      calc ((k : ℝ) + 1) * mn ≤ 2 * ((Finset.Ico m (k + 1)).card : ℝ) * mn :=
            mul_le_mul_of_nonneg_right hcard hmn_nn
        _ = 2 * (((Finset.Ico m (k + 1)).card : ℝ) * mn) := mul_assoc _ _ _
        _ ≤ 2 * ∑ i ∈ Finset.Ico m (2 * m + 2), ‖r i‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hsum_ge.trans hsum_le) zero_le_two
    have hdiv_tendsto : Tendsto (fun k : ℕ ↦ k / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun k hk ↦ by omega⟩
    have h2_lim : Tendsto (fun k : ℕ ↦
        2 * ∑ i ∈ Finset.Ico (k / 2) (2 * (k / 2) + 2), ‖r i‖ ^ 2) atTop (𝓝 (2 * 0)) :=
      (htail.comp hdiv_tendsto).const_mul 2
    exact squeeze_zero (fun k ↦ mul_nonneg (by positivity)
      ((Finset.le_inf'_iff _ _).mpr fun _ _ ↦ sq_nonneg _)) hbound
      (by simpa only [mul_zero] using h2_lim)
  have hergodic : Asymptotics.IsBigO atTop
      (fun k : ℕ ↦ ‖((k : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (k + 1), r i‖)
      (fun k : ℕ ↦ 1 / Real.sqrt ((k : ℝ) + 1)) := by
    let S : ℝ := ∑' i, ‖r i‖ ^ 2
    refine Asymptotics.isBigO_iff.mpr ⟨Real.sqrt S, Eventually.of_forall fun k ↦ ?_⟩
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsum_sq : (∑ i ∈ Finset.range (k + 1), ‖r i‖) ^ 2 ≤
        ((k : ℝ) + 1) * S := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖r i‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one] at hcs
      have htsum : ∑ i ∈ Finset.range (k + 1), ‖r i‖ ^ 2 ≤ S :=
        hr_sum.sum_le_tsum (Finset.range (k + 1)) fun _ _ ↦ sq_nonneg _
      exact hcs.trans (mul_le_mul_of_nonneg_left htsum hk1_pos.le)
    have hsum_le : ‖∑ i ∈ Finset.range (k + 1), r i‖ ≤
        Real.sqrt ((k : ℝ) + 1) * Real.sqrt S := by
      have htri : ‖∑ i ∈ Finset.range (k + 1), r i‖ ≤ ∑ i ∈ Finset.range (k + 1), ‖r i‖ :=
        norm_sum_le _ _
      have hsqrt := Real.le_sqrt_of_sq_le hsum_sq
      rw [Real.sqrt_mul hk1_pos.le] at hsqrt
      exact htri.trans hsqrt
    rw [norm_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk1_pos.le)]
    have hinv : ((k : ℝ) + 1)⁻¹ * Real.sqrt ((k : ℝ) + 1) =
        (Real.sqrt ((k : ℝ) + 1))⁻¹ := by
      have hsq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
        Real.mul_self_sqrt hk1_pos.le
      have hne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hk1_pos).ne'
      calc ((k : ℝ) + 1)⁻¹ * Real.sqrt ((k : ℝ) + 1)
          = (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1))⁻¹ *
              Real.sqrt ((k : ℝ) + 1) := by rw [hsq]
        _ = (Real.sqrt ((k : ℝ) + 1))⁻¹ := by field_simp [hne]
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), one_div]
    calc ((k : ℝ) + 1)⁻¹ * ‖∑ i ∈ Finset.range (k + 1), r i‖
        ≤ ((k : ℝ) + 1)⁻¹ * (Real.sqrt ((k : ℝ) + 1) * Real.sqrt S) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hk1_pos.le)
      _ = Real.sqrt S * (Real.sqrt ((k : ℝ) + 1))⁻¹ := by rw [← mul_assoc, hinv, mul_comm]
  exact ⟨hr_sum, hmin_lim, hergodic⟩

end RelocatedIteration

end Papers.arxiv_2601_15531
