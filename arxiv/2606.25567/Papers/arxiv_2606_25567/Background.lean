module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Jannis Krüger,
   "Convergence of the Safeguarded Augmented Lagrangian Method under the Polyak-Lojasiewicz
   constraint qualification for Constrained Composite Optimization", arXiv:2606.25567v1,
   https://arxiv.org/abs/2606.25567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.CompositeVariational.ClarkeRegularSubdiff

/-!
# Composite Optimization Problems and Nonsmooth Variational Analysis Background

Foundational definitions and nonsmooth calculus results for constrained composite optimization
programs of the form
$$\min_{x \in \mathbb{R}^n} f(x) + \varphi(x) \quad \text{s.t.} \quad g(x) \le 0, \quad h(x) = 0,$$
recalled into `Papers.arxiv_2606_25567` from
`PaperLib.Optimization.Nonconvex.CompositeVariational.ClarkeRegularSubdiff`.

## Main declarations

- `Papers.arxiv_2606_25567.CompositeProgram`, `CompositeProgram.IsRegular`,
  `CompositeProgram.IsFeasible`, `CompositeProgram.feasibleSet`, `CompositeProgram.activeSet`:
  constrained composite programs, $C^1$ plus locally Lipschitz regularity, feasibility, and active
  inequality indices.
- `Papers.arxiv_2606_25567.posPart`, `Papers.arxiv_2606_25567.vecMin`,
  `Papers.arxiv_2606_25567.l0Scalar`: Euclidean orthant projection, coordinatewise minimum, and
  scalar counting indicator.
- `Papers.arxiv_2606_25567.effectiveDom`, `Papers.arxiv_2606_25567.IsProper`,
  `Papers.arxiv_2606_25567.TendstoAttentive`,
  `Papers.arxiv_2606_25567.tendsto_ereal_iff_tendsto_toReal`,
  `Papers.arxiv_2606_25567.IsEpsStationary`:
  extended-real effective domain, properness, attentive convergence, finite-limit `.toReal`
  bridge, and $\varepsilon$-stationarity.
- `Papers.arxiv_2606_25567.mem_innerFrechetSubdiff_iff_liminf`,
  `Papers.arxiv_2606_25567.fermat_rule`,
  `Papers.arxiv_2606_25567.innerLimitingSubdiff_eq_limsup_attentive`,
  `Papers.arxiv_2606_25567.innerFrechetSubdiff_add_coe`,
  `Papers.arxiv_2606_25567.innerLimitingSubdiff_add_coe`,
  `Papers.arxiv_2606_25567.norm_le_of_mem_innerLimitingSubdiff`:
  Fréchet and Mordukhovich limiting subdifferential characterizations, Fermat rule, graph
  robustness, smooth sum rules, and local Lipschitz subgradient norm bounds.
- `Papers.arxiv_2606_25567.contDiff_euclideanSpace_iff`,
  `Papers.arxiv_2606_25567.hasDerivAt_half_posPart_sq`,
  `Papers.arxiv_2606_25567.contDiff_half_posPart_sq`,
  `Papers.arxiv_2606_25567.hasGradientAt_comp_real`,
  `Papers.arxiv_2606_25567.hasGradientAt_sum`,
  `Papers.arxiv_2606_25567.hasGradientAt_inner_const_left`,
  `Papers.arxiv_2606_25567.contDiff_and_hasGradientAt_augEq`:
  smooth $C^1$ and gradient calculus helpers for composite programs and augmented Lagrangians.

## Source correspondence

Anchored to `SALM_PLCQ.tex` (`arXiv:2606.25567v1`, Sections 1–2):
- `\eqref{optProb}`, Assumption `\ref{assu:optProb}`, and Notation: `CompositeProgram`,
  `CompositeProgram.IsRegular`, `CompositeProgram.IsFeasible`, `CompositeProgram.feasibleSet`,
  `CompositeProgram.activeSet`, `posPart`, `vecMin`.
- Section 2 definitions and `\eqref{eq:inclusionFrechetMord}`: `effectiveDom`, `IsProper`,
  `TendstoAttentive`, `mem_innerFrechetSubdiff_iff_liminf`,
  `innerFrechetSubdiff_subset_innerLimitingSubdiff`, `IsEpsStationary`.
- Lemma `\ref{lem:genFermat}`: `fermat_rule_frechet`, `fermat_rule_limiting`, `fermat_rule`.
- Theorem `\ref{thm:robustnessMord}`: `innerLimitingSubdiff_eq_limsup_attentive`.
- Theorem `\ref{thm:SumRuleMord}` (a) and (b): `innerFrechetSubdiff_add_coe`,
  `innerLimitingSubdiff_add_coe`, `innerLimitingSubdiff_add_coe_of_contDiffAt`.
- Proposition `\ref{prop:LipschitzSubdiffBounded}`: `norm_le_of_mem_innerLimitingSubdiff_real`,
  `norm_le_of_mem_innerLimitingSubdiff`.
-/

public section

open Filter Set InnerProductSpace VariationalAnalysis
open scoped Topology Gradient

namespace Papers.arxiv_2606_25567

/-! ### Constrained Composite Optimization Problems -/

/-- A constrained composite optimization program on `ℝ^n` with `m` inequality constraints
`g(x) ≤ 0` and `p` equality constraints `h(x) = 0`. -/
abbrev CompositeProgram (n m p : ℕ) := Optimization.CompositeProgram n m p

namespace CompositeProgram

variable {n m p : ℕ}

/-- Standing regularity assumptions: `f`, `g`, `h` are `C^1` and `φ` is locally Lipschitz. -/
abbrev IsRegular (P : CompositeProgram n m p) : Prop :=
  Optimization.CompositeProgram.IsRegular P

/-- Definitional unfolding of `CompositeProgram.IsRegular`. -/
theorem isRegular_def (P : CompositeProgram n m p) :
    P.IsRegular =
      (ContDiff ℝ 1 P.f ∧ ContDiff ℝ 1 P.g ∧ ContDiff ℝ 1 P.h ∧ LocallyLipschitz P.φ) :=
  Optimization.CompositeProgram.isRegular_def P

/-- Characterization of `CompositeProgram.IsRegular`. -/
@[grind =]
theorem isRegular_iff {P : CompositeProgram n m p} :
    P.IsRegular ↔
      ContDiff ℝ 1 P.f ∧ ContDiff ℝ 1 P.g ∧ ContDiff ℝ 1 P.h ∧ LocallyLipschitz P.φ :=
  Optimization.CompositeProgram.isRegular_iff

/-- Smoothness (`C^1`) of the smooth objective term `P.f` under `P.IsRegular`. -/
theorem IsRegular.contDiff_f {P : CompositeProgram n m p} (hP : P.IsRegular) :
    ContDiff ℝ 1 P.f :=
  Optimization.CompositeProgram.IsRegular.contDiff_f hP

/-- Smoothness (`C^1`) of the inequality constraint map `P.g` under `P.IsRegular`. -/
theorem IsRegular.contDiff_g {P : CompositeProgram n m p} (hP : P.IsRegular) :
    ContDiff ℝ 1 P.g :=
  Optimization.CompositeProgram.IsRegular.contDiff_g hP

/-- Smoothness (`C^1`) of the equality constraint map `P.h` under `P.IsRegular`. -/
theorem IsRegular.contDiff_h {P : CompositeProgram n m p} (hP : P.IsRegular) :
    ContDiff ℝ 1 P.h :=
  Optimization.CompositeProgram.IsRegular.contDiff_h hP

/-- Local Lipschitz continuity of the nonsmooth objective term `P.φ` under `P.IsRegular`. -/
theorem IsRegular.locallyLipschitz_φ {P : CompositeProgram n m p} (hP : P.IsRegular) :
    LocallyLipschitz P.φ :=
  Optimization.CompositeProgram.IsRegular.locallyLipschitz_φ hP

/-- Feasibility of `x` for `P`: `g_i(x) ≤ 0` for all `i` and `h(x) = 0`. -/
abbrev IsFeasible (P : CompositeProgram n m p) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Optimization.CompositeProgram.IsFeasible P x

/-- Definitional unfolding of `CompositeProgram.IsFeasible`. -/
theorem isFeasible_def (P : CompositeProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x = ((∀ i : Fin m, P.g x i ≤ 0) ∧ P.h x = 0) :=
  Optimization.CompositeProgram.isFeasible_def P x

/-- Characterization of `CompositeProgram.IsFeasible`. -/
@[grind =]
theorem isFeasible_iff {P : CompositeProgram n m p} {x : EuclideanSpace ℝ (Fin n)} :
    P.IsFeasible x ↔ (∀ i : Fin m, P.g x i ≤ 0) ∧ P.h x = 0 :=
  Optimization.CompositeProgram.isFeasible_iff

/-- The feasible set `Ω` of `P`. -/
abbrev feasibleSet (P : CompositeProgram n m p) : Set (EuclideanSpace ℝ (Fin n)) :=
  Optimization.CompositeProgram.feasibleSet P

/-- Definitional unfolding of `CompositeProgram.feasibleSet`. -/
theorem feasibleSet_def (P : CompositeProgram n m p) :
    P.feasibleSet = {x | P.IsFeasible x} :=
  Optimization.CompositeProgram.feasibleSet_def P

/-- Membership characterization for `CompositeProgram.feasibleSet`. -/
@[grind =]
theorem mem_feasibleSet_iff {P : CompositeProgram n m p} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x :=
  Optimization.CompositeProgram.mem_feasibleSet_iff

/-- Active inequality constraint index set `I(x)` at `x`. -/
noncomputable abbrev activeSet (P : CompositeProgram n m p)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  Optimization.CompositeProgram.activeSet P x

/-- Definitional unfolding of `CompositeProgram.activeSet`. -/
theorem activeSet_def (P : CompositeProgram n m p) (x : EuclideanSpace ℝ (Fin n)) :
    P.activeSet x = @Finset.filter (Fin m) (fun i ↦ P.g x i = 0) (Classical.decPred _)
      Finset.univ :=
  Optimization.CompositeProgram.activeSet_def P x

/-- Membership characterization for `CompositeProgram.activeSet`. -/
@[grind =]
theorem mem_activeSet_iff {P : CompositeProgram n m p} {x : EuclideanSpace ℝ (Fin n)}
    {i : Fin m} : i ∈ P.activeSet x ↔ P.g x i = 0 :=
  Optimization.CompositeProgram.mem_activeSet_iff

end CompositeProgram

/-! ### Vector Projections and Counting Indicator -/

/-- Projection `v_+` of `v ∈ ℝ^k` onto the nonnegative orthant `ℝ^k_+`. -/
noncomputable abbrev posPart {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  0 ⊔ v

/-- Definitional unfolding of `posPart`. -/
theorem posPart_def {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    posPart v = WithLp.toLp 2 (fun i ↦ max 0 (v i)) := rfl

/-- Coordinate evaluation of `posPart`. -/
@[grind =]
theorem posPart_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    posPart v i = max 0 (v i) := rfl

/-- Every coordinate of `posPart v` is nonnegative. -/
theorem posPart_nonneg {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    0 ≤ posPart v i := le_max_left 0 (v i)

/-- Nonexpansiveness of the nonnegative-orthant projection `posPart`. -/
theorem norm_posPart_sub_le {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    ‖posPart u - posPart v‖ ≤ ‖u - v‖ := by
  have hu : posPart u = u⁺ := sup_comm 0 u
  have hv : posPart v = v⁺ := sup_comm 0 v
  rw [hu, hv]
  exact Optimization.norm_posPart_sub_le u v

/-- Norm bound `‖posPart v‖ ≤ ‖v‖`. -/
theorem norm_posPart_le {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    ‖posPart v‖ ≤ ‖v‖ := by
  have hv : posPart v = v⁺ := sup_comm 0 v
  rw [hv]
  exact Optimization.norm_posPart_le v

/-- Coordinatewise minimum `min(u, v)` of two vectors in `ℝ^k`. -/
noncomputable abbrev vecMin {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  u ⊓ v

/-- Definitional unfolding of `vecMin`. -/
theorem vecMin_def {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    vecMin u v = WithLp.toLp 2 (fun i ↦ min (u i) (v i)) := rfl

/-- Coordinate evaluation of `vecMin`. -/
@[grind =]
theorem vecMin_apply {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    vecMin u v i = min (u i) (v i) := rfl

/-- Scalar counting term `|a|_0`, equal to `0` if `a = 0` and `1` otherwise. -/
noncomputable abbrev l0Scalar (a : ℝ) : ℝ :=
  Optimization.l0Scalar a

/-- Definitional unfolding of `l0Scalar`. -/
theorem l0Scalar_def (a : ℝ) :
    l0Scalar a = @ite ℝ (a = 0) (Classical.propDecidable _) 0 1 :=
  Optimization.l0Scalar_def a

/-- Evaluation of `l0Scalar` at `0`. -/
@[grind =]
theorem l0Scalar_zero : l0Scalar 0 = 0 :=
  Optimization.l0Scalar_zero

/-- Evaluation of `l0Scalar` away from `0`. -/
theorem l0Scalar_of_ne_zero {a : ℝ} (ha : a ≠ 0) : l0Scalar a = 1 :=
  Optimization.l0Scalar_of_ne_zero ha

/-- Nonnegativity of `l0Scalar`. -/
theorem l0Scalar_nonneg (a : ℝ) : 0 ≤ l0Scalar a :=
  Optimization.l0Scalar_nonneg a

/-- Upper bound `l0Scalar a ≤ 1`. -/
theorem l0Scalar_le_one (a : ℝ) : l0Scalar a ≤ 1 :=
  Optimization.l0Scalar_le_one a

/-! ### Extended-Real Domains, Attentive Convergence, and Subdifferentials -/

/-- Effective domain `dom(φ) = {x | φ(x) < +∞}` of an extended-real function. -/
abbrev effectiveDom {E : Type*} (φ : E → EReal) : Set E :=
  VariationalAnalysis.effectiveDomain φ

/-- Definitional unfolding of `effectiveDom`. -/
theorem effectiveDom_def {E : Type*} (φ : E → EReal) :
    effectiveDom φ = {x | φ x < ⊤} :=
  VariationalAnalysis.effectiveDomain_def φ

/-- Membership characterization for `effectiveDom`. -/
@[grind =]
theorem mem_effectiveDom_iff {E : Type*} {φ : E → EReal} {x : E} :
    x ∈ effectiveDom φ ↔ φ x < ⊤ :=
  VariationalAnalysis.mem_effectiveDomain_iff

/-- Properness of `φ : E → EReal`: `dom(φ)` is nonempty and `φ` never takes the value `-∞`. -/
@[expose] def IsProper {E : Type*} (φ : E → EReal) : Prop :=
  (effectiveDom φ).Nonempty ∧ ∀ x, φ x ≠ ⊥

/-- Definitional unfolding of `IsProper`. -/
theorem isProper_def {E : Type*} (φ : E → EReal) :
    IsProper φ = ((effectiveDom φ).Nonempty ∧ ∀ x, φ x ≠ ⊥) := rfl

/-- Characterization of `IsProper`. -/
@[grind =]
theorem isProper_iff {E : Type*} {φ : E → EReal} :
    IsProper φ ↔ (effectiveDom φ).Nonempty ∧ ∀ x, φ x ≠ ⊥ := Iff.rfl

private lemma IsProper.toIsProperPotential {E : Type*} {φ : E → EReal} (hφ : IsProper φ) :
    VariationalAnalysis.IsProperPotential φ :=
  ⟨hφ.2, let ⟨x₀, hx₀⟩ := hφ.1; ⟨x₀, VariationalAnalysis.ne_top_of_mem_effectiveDomain hx₀⟩⟩

/-- A proper function never takes the value `-∞`. -/
theorem IsProper.ne_bot {E : Type*} {φ : E → EReal} (hφ : IsProper φ) (x : E) :
    φ x ≠ ⊥ := hφ.2 x

/-- Any point in `effectiveDom φ` satisfies `φ x ≠ ⊤`. -/
theorem ne_top_of_mem_effectiveDom {E : Type*} {φ : E → EReal} {x : E}
    (hx : x ∈ effectiveDom φ) : φ x ≠ ⊤ :=
  VariationalAnalysis.ne_top_of_mem_effectiveDomain hx

/-- At any point in `effectiveDom φ`, a proper function takes a finite value. -/
theorem IsProper.ne_bot_and_ne_top_of_mem {E : Type*} {φ : E → EReal} (hφ : IsProper φ) {x : E}
    (hx : x ∈ effectiveDom φ) : φ x ≠ ⊥ ∧ φ x ≠ ⊤ :=
  hφ.toIsProperPotential.ne_bot_and_ne_top_of_mem hx

/-- Attentive convergence `u_k →^φ x`: `u_k → x` and `φ(u_k) → φ(x)`. -/
abbrev TendstoAttentive {E : Type*} [TopologicalSpace E] (φ : E → EReal)
    (u : ℕ → E) (x : E) : Prop :=
  VariationalAnalysis.TendstoAttentive φ u x

/-- Definitional unfolding of `TendstoAttentive`. -/
theorem tendstoAttentive_def {E : Type*} [TopologicalSpace E] (φ : E → EReal) (u : ℕ → E)
    (x : E) : TendstoAttentive φ u x =
      (Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ x))) :=
  VariationalAnalysis.tendstoAttentive_def φ u x

/-- Characterization of `TendstoAttentive`. -/
@[grind =]
theorem tendstoAttentive_iff {E : Type*} [TopologicalSpace E] {φ : E → EReal} {u : ℕ → E}
    {x : E} : TendstoAttentive φ u x ↔
      Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ x)) :=
  VariationalAnalysis.tendstoAttentive_iff

/-- Bridge between extended-real convergence to a finite limit and real `.toReal` convergence. -/
theorem tendsto_ereal_iff_tendsto_toReal {a : ℕ → EReal} {r : ℝ} :
    Tendsto a atTop (𝓝 (r : EReal)) ↔
      (∀ᶠ k in atTop, a k ≠ ⊥ ∧ a k ≠ ⊤) ∧ Tendsto (fun k ↦ (a k).toReal) atTop (𝓝 r) :=
  VariationalAnalysis.tendsto_ereal_iff_tendsto_toReal

/-- Characterization of `TendstoAttentive` at a finite point in terms of `.toReal`. -/
theorem tendstoAttentive_iff_toReal {E : Type*} [TopologicalSpace E] {φ : E → EReal}
    {u : ℕ → E} {x : E} (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤) :
    TendstoAttentive φ u x ↔
      Tendsto u atTop (𝓝 x) ∧ (∀ᶠ k in atTop, φ (u k) ≠ ⊥ ∧ φ (u k) ≠ ⊤) ∧
        Tendsto (fun k ↦ (φ (u k)).toReal) atTop (𝓝 (φ x).toReal) :=
  VariationalAnalysis.tendstoAttentive_iff_toReal hbot htop

/-- Attentive convergence for coerced real functions reduces to value convergence in `ℝ`. -/
theorem tendstoAttentive_coe_iff {E : Type*} [TopologicalSpace E] {φ : E → ℝ}
    {u : ℕ → E} {x : E} :
    TendstoAttentive (fun z ↦ (φ z : EReal)) u x ↔
      Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ φ (u k)) atTop (𝓝 (φ x)) :=
  VariationalAnalysis.tendstoAttentive_coe_iff

/-- Inclusion of the Fréchet subdifferential in the Mordukhovich limiting subdifferential. -/
theorem innerFrechetSubdiff_subset_innerLimitingSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → EReal) (x : H) :
    innerFrechetSubdiff φ x ⊆ innerLimitingSubdiff φ x :=
  VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff φ x

/-- Liminf characterization of the primal Fréchet subdifferential for finite extended-real
functions. -/
theorem mem_innerFrechetSubdiff_iff_liminf {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {x v : H}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤) :
    v ∈ innerFrechetSubdiff φ x ↔
      ∀ u : ℕ → H, (∀ k, u k ≠ x) → Tendsto u atTop (𝓝 x) →
        (0 : EReal) ≤ liminf
          (fun k ↦ (φ (u k) - φ x - ((⟪v, u k - x⟫_ℝ : ℝ) : EReal)) /
            ((‖u k - x‖ : ℝ) : EReal)) atTop :=
  VariationalAnalysis.mem_innerFrechetSubdiff_iff_liminf hbot htop

/-- Generalized Fermat rule for the Fréchet subdifferential: at a local minimizer `xStar` in the
effective domain of a proper function `φ`, `0 ∈ innerFrechetSubdiff φ xStar`. -/
theorem fermat_rule_frechet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} {xStar : H} (hφ : IsProper φ) (hx : xStar ∈ effectiveDom φ)
    (hmin : IsLocalMin φ xStar) : (0 : H) ∈ innerFrechetSubdiff φ xStar :=
  VariationalAnalysis.fermat_rule_frechet hφ.toIsProperPotential hx hmin

/-- Generalized Fermat rule for the Mordukhovich limiting subdifferential: at a local minimizer
`xStar` in the effective domain of a proper function `φ`, `0 ∈ innerLimitingSubdiff φ xStar`. -/
theorem fermat_rule_limiting {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} {xStar : H} (hφ : IsProper φ) (hx : xStar ∈ effectiveDom φ)
    (hmin : IsLocalMin φ xStar) : (0 : H) ∈ innerLimitingSubdiff φ xStar :=
  VariationalAnalysis.fermat_rule_limiting hφ.toIsProperPotential hx hmin

/-- Combined generalized Fermat rule (`0 ∈ innerFrechetSubdiff φ xStar` and
`0 ∈ innerLimitingSubdiff φ xStar`) for a proper function at a local minimizer
`xStar ∈ dom(φ)`. -/
theorem fermat_rule {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} {xStar : H} (hφ : IsProper φ) (hx : xStar ∈ effectiveDom φ)
    (hmin : IsLocalMin φ xStar) :
    (0 : H) ∈ innerFrechetSubdiff φ xStar ∧ (0 : H) ∈ innerLimitingSubdiff φ xStar :=
  VariationalAnalysis.fermat_rule hφ.toIsProperPotential hx hmin

/-- `ε`-stationarity of `xStar ∈ dom(φ)` for `φ : H → EReal`: there exists
`η ∈ innerLimitingSubdiff φ xStar` with `‖η‖ ≤ ε`. -/
abbrev IsEpsStationary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → EReal) (ε : ℝ) (xStar : H) : Prop :=
  VariationalAnalysis.IsEpsStationary φ ε xStar

/-- Definitional unfolding of `IsEpsStationary`. -/
theorem isEpsStationary_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → EReal) (ε : ℝ) (xStar : H) :
    IsEpsStationary φ ε xStar =
      (xStar ∈ effectiveDom φ ∧ ∃ η ∈ innerLimitingSubdiff φ xStar, ‖η‖ ≤ ε) :=
  VariationalAnalysis.isEpsStationary_def φ ε xStar

/-- Characterization of `IsEpsStationary`. -/
@[grind =]
theorem isEpsStationary_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → EReal} {ε : ℝ} {xStar : H} :
    IsEpsStationary φ ε xStar ↔
      xStar ∈ effectiveDom φ ∧ ∃ η ∈ innerLimitingSubdiff φ xStar, ‖η‖ ≤ ε :=
  VariationalAnalysis.isEpsStationary_iff

/-- `ε`-stationarity for a real-valued function `ψ : H → ℝ`. -/
abbrev IsEpsStationaryReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : H → ℝ) (ε : ℝ) (xStar : H) : Prop :=
  VariationalAnalysis.IsEpsStationaryReal ψ ε xStar

/-- Definitional unfolding of `IsEpsStationaryReal`. -/
theorem isEpsStationaryReal_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ : H → ℝ) (ε : ℝ) (xStar : H) :
    IsEpsStationaryReal ψ ε xStar =
      (∃ η ∈ innerLimitingSubdiff (fun z ↦ (ψ z : EReal)) xStar, ‖η‖ ≤ ε) :=
  VariationalAnalysis.isEpsStationaryReal_def ψ ε xStar

/-- Characterization of `IsEpsStationaryReal`. -/
@[grind =]
theorem isEpsStationaryReal_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : H → ℝ} {ε : ℝ} {xStar : H} :
    IsEpsStationaryReal ψ ε xStar ↔
      ∃ η ∈ innerLimitingSubdiff (fun z ↦ (ψ z : EReal)) xStar, ‖η‖ ≤ ε :=
  VariationalAnalysis.isEpsStationaryReal_iff

/-- Equivalence between `IsEpsStationary (fun z ↦ (ψ z : EReal))` and `IsEpsStationaryReal ψ`. -/
theorem isEpsStationary_coe_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : H → ℝ} {ε : ℝ} {xStar : H} :
    IsEpsStationary (fun z ↦ (ψ z : EReal)) ε xStar ↔ IsEpsStationaryReal ψ ε xStar :=
  VariationalAnalysis.isEpsStationary_coe_iff

/-- Robustness (sequential outer semicontinuity with respect to `φ`-attentive convergence) of the
Mordukhovich limiting subdifferential. -/
theorem innerLimitingSubdiff_eq_limsup_attentive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → EReal} {xBar : H}
    (hφ : IsProper φ) (hx : xBar ∈ effectiveDom φ) :
    innerLimitingSubdiff φ xBar =
      {v : H | ∃ (u : ℕ → H) (d : ℕ → H),
        TendstoAttentive φ u xBar ∧ Tendsto d atTop (𝓝 v) ∧
          ∀ k, d k ∈ innerLimitingSubdiff φ (u k)} :=
  VariationalAnalysis.innerLimitingSubdiff_eq_limsup_attentive hφ.toIsProperPotential hx

/-- Smooth sum rule for the Fréchet subdifferential when `f : H → ℝ` is differentiable at
`xBar`. -/
theorem innerFrechetSubdiff_add_coe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {φ : H → EReal} {xBar : H}
    (hf : DifferentiableAt ℝ f xBar) :
    innerFrechetSubdiff (fun y ↦ (f y : EReal) + φ y) xBar =
      {gradient f xBar + v | v ∈ innerFrechetSubdiff φ xBar} :=
  VariationalAnalysis.innerFrechetSubdiff_add_coe hf

/-- Smooth sum rule for the Mordukhovich limiting subdifferential when `f : H → ℝ` is
differentiable near `xBar` and has continuous derivative at `xBar`. -/
theorem innerLimitingSubdiff_add_coe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {φ : H → EReal} {xBar : H}
    (hdiff : ∀ᶠ y in 𝓝 xBar, DifferentiableAt ℝ f y)
    (hcont : ContinuousAt (fderiv ℝ f) xBar) :
    innerLimitingSubdiff (fun y ↦ (f y : EReal) + φ y) xBar =
      {gradient f xBar + v | v ∈ innerLimitingSubdiff φ xBar} :=
  VariationalAnalysis.innerLimitingSubdiff_add_coe hdiff hcont

/-- Smooth sum rule for the Mordukhovich limiting subdifferential when `f : H → ℝ` is `C^1` at
`xBar`. -/
theorem innerLimitingSubdiff_add_coe_of_contDiffAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {φ : H → EReal} {xBar : H}
    (hf : ContDiffAt ℝ 1 f xBar) :
    innerLimitingSubdiff (fun y ↦ (f y : EReal) + φ y) xBar =
      {gradient f xBar + v | v ∈ innerLimitingSubdiff φ xBar} :=
  VariationalAnalysis.innerLimitingSubdiff_add_coe_of_contDiffAt hf

/-- Boundedness of the Mordukhovich limiting subdifferential for a real-valued locally Lipschitz
function. -/
theorem norm_le_of_mem_innerLimitingSubdiff_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {φ : H → ℝ} {xBar v : H}
    (hlip : IsLocallyLipschitzWithAt L φ xBar)
    (hv : v ∈ innerLimitingSubdiff (fun z ↦ (φ z : EReal)) xBar) :
    ‖v‖ ≤ L :=
  VariationalAnalysis.norm_le_of_mem_innerLimitingSubdiff_real hlip hv

/-- Boundedness of the Mordukhovich limiting subdifferential for an extended-real function
that is finite and locally Lipschitz on a neighborhood of `xBar`. -/
theorem norm_le_of_mem_innerLimitingSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {φ : H → EReal} {xBar v : H}
    (hL : 0 ≤ L) (hfin : ∀ᶠ y in 𝓝 xBar, φ y ≠ ⊥ ∧ φ y ≠ ⊤)
    (hlip : ∃ U ∈ 𝓝 xBar, ∀ y ∈ U, ∀ z ∈ U, |(φ y).toReal - (φ z).toReal| ≤ L * ‖y - z‖)
    (hv : v ∈ innerLimitingSubdiff φ xBar) :
    ‖v‖ ≤ L :=
  VariationalAnalysis.norm_le_of_mem_innerLimitingSubdiff hL hfin hlip hv

/-! ### Smooth Calculus Helpers for Composite Programs -/

/-- Coordinatewise `C^1` characterization for maps into `EuclideanSpace ℝ (Fin m)`. -/
theorem contDiff_euclideanSpace_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {g : E → EuclideanSpace ℝ (Fin m)} :
    ContDiff ℝ 1 g ↔ ∀ i : Fin m, ContDiff ℝ 1 (fun x ↦ g x i) :=
  Optimization.contDiff_euclideanSpace_iff

/-- Derivative of `t ↦ (1 / 2) * (max 0 t) ^ 2` on `ℝ`. -/
theorem hasDerivAt_half_posPart_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (max 0 s) ^ 2) (max 0 t) t :=
  Optimization.hasDerivAt_half_posPart_sq t

/-- Global `C^1` smoothness of `t ↦ (1 / 2) * (max 0 t) ^ 2` on `ℝ`. -/
theorem contDiff_half_posPart_sq :
    ContDiff ℝ 1 (fun t : ℝ ↦ (1 / 2 : ℝ) * (max 0 t) ^ 2) :=
  Optimization.contDiff_half_posPart_sq

/-- Chain rule for gradients with a scalar outer derivative. -/
theorem hasGradientAt_comp_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {k : ℝ → ℝ} {g : H → ℝ} {k' : ℝ} {g' x : H}
    (hk : HasDerivAt k k' (g x)) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ k (g y)) (k' • g') x :=
  Optimization.hasGradientAt_comp_real hk hg

/-- Sum rule for gradients over a finite index type. -/
theorem hasGradientAt_sum {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (s : Finset ι) {f : ι → H → ℝ} {f' : ι → H} {x : H}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x :=
  Optimization.hasGradientAt_sum s hf

/-- Gradient of `x ↦ ⟪c, g x⟫_ℝ` for a constant vector `c : ℝ^m` and `C^1` map `g : ℝ^n → ℝ^m`. -/
theorem hasGradientAt_inner_const_left {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiff ℝ 1 g) (c : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ ⟪c, g y⟫_ℝ)
      (∑ i : Fin m, c i • gradient (fun y ↦ g y i) x) x :=
  Optimization.hasGradientAt_inner_const_left hg c x

/-- Continuous differentiability and gradient of `x ↦ (ρ / 2) * ‖posPart (g x + ρ⁻¹ • u)‖ ^ 2`. -/
theorem contDiff_and_hasGradientAt_augIneq {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiff ℝ 1 g) {ρ : ℝ} (hρ : 0 < ρ)
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun y ↦ (ρ / 2) * ‖posPart (g y + ρ⁻¹ • u)‖ ^ 2) ∧
      HasGradientAt (fun y ↦ (ρ / 2) * ‖posPart (g y + ρ⁻¹ • u)‖ ^ 2)
        (∑ i : Fin m, max 0 (u i + ρ * g x i) • gradient (fun y ↦ g y i) x) x := by
  have hfun : (fun y ↦ (ρ / 2) * ‖posPart (g y + ρ⁻¹ • u)‖ ^ 2) =
      fun y ↦ (ρ / 2) * ‖(g y + ρ⁻¹ • u)⁺‖ ^ 2 := by
    ext y
    have hcomm : posPart (g y + ρ⁻¹ • u) = (g y + ρ⁻¹ • u)⁺ := sup_comm 0 _
    rw [hcomm]
  rw [hfun]
  exact Optimization.contDiff_and_hasGradientAt_augIneq hg hρ u x

/-- Continuous differentiability and gradient of `x ↦ (ρ / 2) * ‖h x + ρ⁻¹ • v‖ ^ 2`. -/
theorem contDiff_and_hasGradientAt_augEq {n p : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hh : ContDiff ℝ 1 h) {ρ : ℝ} (hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun y ↦ (ρ / 2) * ‖h y + ρ⁻¹ • v‖ ^ 2) ∧
      HasGradientAt (fun y ↦ (ρ / 2) * ‖h y + ρ⁻¹ • v‖ ^ 2)
        (∑ j : Fin p, (v j + ρ * h x j) • gradient (fun y ↦ h y j) x) x :=
  Optimization.contDiff_and_hasGradientAt_augEq hh hρ v x

end Papers.arxiv_2606_25567
