module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Zheng, Junshan Yin, Shaofu Yang, and
Xuyang Wu, "An Accelerated Proximal Bundle Method with Momentum", arXiv:2604.00569 (v1),
https://arxiv.org/abs/2604.00569v1. Original paper copyright (c) 2026 Zhuoqing Zheng, Junshan Yin,
Shaofu Yang, and Xuyang Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Convex.MaxAffineEnvelope
public import Papers.arxiv_2604_00569.AlgorithmModels

/-!
# Bundle Surrogate Models and Admissibility for APBM

This module formalizes the bundle model admissibility assumption (Assumption 1) and the four
candidate surrogate model families (Polyak, cutting-plane, Polyak cutting-plane, and iterative
two-cut) from Section II-B and Appendix A of `arXiv:2604.00569v1`, proving that all four models
satisfy Assumption 1 (Lemma 1) and constructing canonical APBM trajectories for each model.

## Main declarations

* `Papers.arxiv_2604_00569.IsBundleModel`: bundle model admissibility predicate (Assumption 1).
* `Papers.arxiv_2604_00569.polyakModel`, `Papers.arxiv_2604_00569.isBundleModel_polyakModel`,
  `Papers.arxiv_2604_00569.polyakAPBMX`, `Papers.arxiv_2604_00569.polyakAPBMY`,
  `Papers.arxiv_2604_00569.polyakAPBMModel`, `Papers.arxiv_2604_00569.isAPBMSeq_polyakAPBM`:
  Polyak surrogate model (`\eqref{eq:pol_model}`) and constructive APBM trajectory.
* `Papers.arxiv_2604_00569.cuttingPlaneModel`,
  `Papers.arxiv_2604_00569.isBundleModel_cuttingPlaneModel`,
  `Papers.arxiv_2604_00569.cuttingPlaneAPBMX`, `Papers.arxiv_2604_00569.cuttingPlaneAPBMY`,
  `Papers.arxiv_2604_00569.cuttingPlaneAPBMModel`,
  `Papers.arxiv_2604_00569.isAPBMSeq_cuttingPlaneAPBM`: cutting-plane surrogate model
  (`\eqref{eq:cpm}`) and constructive causal APBM trajectory.
* `Papers.arxiv_2604_00569.polyakCuttingPlaneModel`,
  `Papers.arxiv_2604_00569.isBundleModel_polyakCuttingPlaneModel`,
  `Papers.arxiv_2604_00569.polyakCuttingPlaneAPBMX`,
  `Papers.arxiv_2604_00569.polyakCuttingPlaneAPBMY`,
  `Papers.arxiv_2604_00569.polyakCuttingPlaneAPBMModel`,
  `Papers.arxiv_2604_00569.isAPBMSeq_polyakCuttingPlaneAPBM`: Polyak cutting-plane surrogate
  model (`\eqref{eq:pcpm}`) and constructive causal APBM trajectory.
* `Papers.arxiv_2604_00569.twoCutStep`, `Papers.arxiv_2604_00569.IsTwoCutModelSeq`,
  `Papers.arxiv_2604_00569.isBundleModel_of_isTwoCutModelSeq`,
  `Papers.arxiv_2604_00569.smul_sub_mem_subdifferential_of_isTwoCutModelSeq`,
  `Papers.arxiv_2604_00569.twoCutAPBMX`, `Papers.arxiv_2604_00569.twoCutAPBMY`,
  `Papers.arxiv_2604_00569.twoCutAPBMModel`, `Papers.arxiv_2604_00569.isAPBMSeq_twoCutAPBM`:
  iterative two-cut surrogate model (`\eqref{eq:two-cut}`) and constructive APBM trajectory.

## Source correspondence

Read against `root.tex`:

* Section II-B & Appendix A (`\label{ssec:candidates}`,
  `\eqref{eq:pol_model}`, `\eqref{eq:cpm}`, `\eqref{eq:pcpm}`, `\eqref{eq:two-cut}`, lines
  207–255, 431–445):
  `IsBundleModel`, `polyakModel`, `cuttingPlaneModel`, `polyakCuttingPlaneModel`, `twoCutStep`,
  `IsTwoCutModelSeq`, `isBundleModel_polyakModel`, `isBundleModel_cuttingPlaneModel`,
  `isBundleModel_polyakCuttingPlaneModel`, `isBundleModel_of_isTwoCutModelSeq`, and
  `smul_sub_mem_subdifferential_of_isTwoCutModelSeq` (note: line 441 of Appendix A writes $y^k$ in
  the intermediate display for $\hat{f}^{k+1}(x)$, while `\eqref{eq:two-cut}` uses $y^{k+1}$;
  both linearizations minorize $f$, and `twoCutStep` / `IsTwoCutModelSeq` follow
  `\eqref{eq:two-cut}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2604_00569

/-! ### Bundle Model Admissibility and Four Candidate Surrogate Models -/

section BundleModels

variable {n : ℕ}

/-- Admissibility condition for a proximal bundle surrogate $\hat{f}^k$ of $f$ anchored at $y^k$:
$\hat{f}^k$ is globally convex on $\mathbb{R}^n$, majorizes the first-order Taylor expansion of $f$
at $y^k$, and minorizes $f$ everywhere on $\mathbb{R}^n$. -/
def IsBundleModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) (fHatk : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ConvexOn ℝ univ fHatk ∧
    (∀ x : EuclideanSpace ℝ (Fin n), f yk + ⟪gradient f yk, x - yk⟫ ≤ fHatk x) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), fHatk x ≤ f x

/-- Definitional unfolding of `Papers.arxiv_2604_00569.IsBundleModel`. -/
theorem isBundleModel_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) (fHatk : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsBundleModel f yk fHatk =
      (ConvexOn ℝ univ fHatk ∧
        (∀ x : EuclideanSpace ℝ (Fin n), f yk + ⟪gradient f yk, x - yk⟫ ≤ fHatk x) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), fHatk x ≤ f x) := by rfl

@[simp, grind =]
theorem isBundleModel_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {yk : EuclideanSpace ℝ (Fin n)} {fHatk : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsBundleModel f yk fHatk ↔
      ConvexOn ℝ univ fHatk ∧
        (∀ x : EuclideanSpace ℝ (Fin n), f yk + ⟪gradient f yk, x - yk⟫ ≤ fHatk x) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), fHatk x ≤ f x := Iff.rfl

/-- Convexity of an admissible bundle model $\hat{f}^k$ on $\mathbb{R}^n$. -/
theorem IsBundleModel.convexOn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {yk : EuclideanSpace ℝ (Fin n)} {fHatk : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsBundleModel f yk fHatk) : ConvexOn ℝ univ fHatk := h.1

/-- First-order Taylor bound $f(y^k) + \langle \nabla f(y^k), x - y^k \rangle \le \hat{f}^k(x)$
for an admissible bundle model. -/
theorem IsBundleModel.firstOrder_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {yk : EuclideanSpace ℝ (Fin n)} {fHatk : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsBundleModel f yk fHatk) (x : EuclideanSpace ℝ (Fin n)) :
    f yk + ⟪gradient f yk, x - yk⟫ ≤ fHatk x := h.2.1 x

/-- Objective minorization $\hat{f}^k(x) \le f(x)$ for an admissible bundle model. -/
theorem IsBundleModel.le_obj {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {yk : EuclideanSpace ℝ (Fin n)} {fHatk : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsBundleModel f yk fHatk) (x : EuclideanSpace ℝ (Fin n)) :
    fHatk x ≤ f x := h.2.2 x

/-- Exact value agreement $\hat{f}^k(y^k) = f(y^k)$ at the anchor point $y^k$. -/
theorem IsBundleModel.apply_self_eq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {yk : EuclideanSpace ℝ (Fin n)} {fHatk : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsBundleModel f yk fHatk) : fHatk yk = f yk :=
  le_antisymm (h.le_obj yk) (by simpa using h.firstOrder_le yk)

/-! #### 1. Polyak model -/

/-- Polyak surrogate model $\hat{f}^k(x) = \max\{f(y^k) + \langle \nabla f(y^k), x - y^k \rangle,
\ell_f\}$ incorporating a lower bound $\ell_f$ of $f$. -/
def polyakModel (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (yk x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (f yk + ⟪gradient f yk, x - yk⟫) ℓf

/-- Definitional unfolding of `Papers.arxiv_2604_00569.polyakModel`. -/
theorem polyakModel_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) :
    polyakModel f ℓf yk = fun x ↦ max (f yk + ⟪gradient f yk, x - yk⟫) ℓf := by rfl

@[simp, grind =]
theorem polyakModel_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (yk x : EuclideanSpace ℝ (Fin n)) :
    polyakModel f ℓf yk x = max (f yk + ⟪gradient f yk, x - yk⟫) ℓf := by rfl

/-- Global convexity of `polyakModel f ℓf yk` on $\mathbb{R}^n$. -/
theorem convexOn_polyakModel (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) : ConvexOn ℝ univ (polyakModel f ℓf yk) :=
  (convexOn_affine_anchor (f yk) (gradient f yk) yk).sup (convexOn_const ℓf convex_univ)

/-- If $f$ is convex and differentiable on $\mathbb{R}^n$ and $\ell_f \le f(x)$ for all $x$, then
`polyakModel f ℓf yk` satisfies `IsBundleModel f yk`. -/
theorem isBundleModel_polyakModel {f : EuclideanSpace ℝ (Fin n) → ℝ} {ℓf : ℝ}
    (hf : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hℓ : ∀ x : EuclideanSpace ℝ (Fin n), ℓf ≤ f x) (yk : EuclideanSpace ℝ (Fin n)) :
    IsBundleModel f yk (polyakModel f ℓf yk) :=
  ⟨convexOn_polyakModel f ℓf yk, fun _ ↦ le_max_left _ _,
    fun x ↦ max_le (add_inner_gradient_le_of_convexOn hf hd x yk) (hℓ x)⟩

/-- Coupled state recursion `(x^m, y^{m+1})` for APBM equipped with the Polyak model. -/
def polyakAPBMState (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, x₀)
  | m + 1 =>
    let p := polyakAPBMState L f ℓf x₀ m
    let xNext := proxBundleStep L (polyakModel f ℓf p.2) p.2
    (xNext, xNext + ((apbmMomentum (m + 1) - 1) / apbmMomentum (m + 2)) • (xNext - p.1))

/-- Primal iterate sequence $x^k$ of APBM with the Polyak model. -/
def polyakAPBMX (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (polyakAPBMState L f ℓf x₀ k).1

/-- Extrapolated sequence $y^k$ of APBM with the Polyak model. -/
def polyakAPBMY (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | m + 1 => (polyakAPBMState L f ℓf x₀ m).2

/-- Surrogate model sequence $\hat{f}^k$ of APBM with the Polyak model. -/
def polyakAPBMModel (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  polyakModel f ℓf (polyakAPBMY L f ℓf x₀ k)

/-- Definitional unfolding of `Papers.arxiv_2604_00569.polyakAPBMModel`. -/
theorem polyakAPBMModel_def (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    polyakAPBMModel L f ℓf x₀ k = polyakModel f ℓf (polyakAPBMY L f ℓf x₀ k) := by rfl

@[simp, grind =]
theorem polyakAPBMX_zero (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : polyakAPBMX L f ℓf x₀ 0 = x₀ := by rfl

/-- For $0 < L$, the constructive Polyak APBM trajectory satisfies `IsAPBMSeq`. -/
theorem isAPBMSeq_polyakAPBM {L : ℝ} (hL : 0 < L) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsAPBMSeq L x₀ (polyakAPBMModel L f ℓf x₀) (polyakAPBMX L f ℓf x₀) (polyakAPBMY L f ℓf x₀)
      apbmMomentum := by
  rw [isAPBMSeq_iff]
  refine ⟨rfl, rfl, apbmMomentum_one, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨isMinOn_proxBundleStep hL (convexOn_polyakModel f ℓf _) _,
    apbmMomentum_succ (m + 1), rfl⟩

/-- Every surrogate along the constructive Polyak APBM trajectory satisfies `IsBundleModel` when
$f$ is convex and differentiable and $\ell_f$ minorizes $f$. -/
theorem isBundleModel_polyakAPBMModel (L : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ} {ℓf : ℝ}
    (hf : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hℓ : ∀ x : EuclideanSpace ℝ (Fin n), ℓf ≤ f x)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    IsBundleModel f (polyakAPBMY L f ℓf x₀ k) (polyakAPBMModel L f ℓf x₀ k) :=
  isBundleModel_polyakModel hf hd hℓ (polyakAPBMY L f ℓf x₀ k)

/-! #### 2. Cutting-plane model and causal history APBM engine -/

/-- Cutting-plane surrogate model
$\hat{f}^k(x) = \max_{t \in S} \{f(y^t) + \langle \nabla f(y^t), x - y^t \rangle\}$ over a nonempty
finite index set $S \subseteq \mathbb{N}$. -/
def cuttingPlaneModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hS : S.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  S.sup' hS (fun t ↦ f (y t) + ⟪gradient f (y t), x - y t⟫)

/-- Definitional unfolding of `Papers.arxiv_2604_00569.cuttingPlaneModel`. -/
theorem cuttingPlaneModel_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hS : S.Nonempty) :
    cuttingPlaneModel f y S hS =
      fun x ↦ S.sup' hS (fun t ↦ f (y t) + ⟪gradient f (y t), x - y t⟫) := by rfl

@[simp, grind =]
theorem cuttingPlaneModel_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hS : S.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    cuttingPlaneModel f y S hS x =
      S.sup' hS (fun t ↦ f (y t) + ⟪gradient f (y t), x - y t⟫) := by rfl

/-- Exact identification of `cuttingPlaneModel` with `TauCeti.maxAffineFun`. -/
theorem cuttingPlaneModel_eq_maxAffineFun (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hS : S.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    cuttingPlaneModel f y S hS x =
      TauCeti.maxAffineFun S hS (fun t ↦ f (y t)) (fun t ↦ gradient f (y t)) y x := by
  rw [TauCeti.maxAffineFun_def, TauCeti.finsetSupFun_def, cuttingPlaneModel_apply]

/-- On a singleton index set $\{k\}$, `cuttingPlaneModel` reduces to the first-order Taylor model
at $y^k$. -/
@[grind =]
theorem cuttingPlaneModel_singleton (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    cuttingPlaneModel f y {k} (Finset.singleton_nonempty k) x =
      f (y k) + ⟪gradient f (y k), x - y k⟫ :=
  Finset.sup'_singleton (f := fun t ↦ f (y t) + ⟪gradient f (y t), x - y t⟫)

/-- Global convexity of `cuttingPlaneModel f y S hS` on $\mathbb{R}^n$. -/
theorem convexOn_cuttingPlaneModel (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hS : S.Nonempty) :
    ConvexOn ℝ univ (cuttingPlaneModel f y S hS) := by
  rw [show cuttingPlaneModel f y S hS =
      TauCeti.maxAffineFun S hS (fun t ↦ f (y t)) (fun t ↦ gradient f (y t)) y from
    funext (cuttingPlaneModel_eq_maxAffineFun f y S hS)]
  exact TauCeti.convexOn_maxAffineFun hS (fun t ↦ f (y t)) (fun t ↦ gradient f (y t)) y

/-- If $f$ is convex and differentiable on $\mathbb{R}^n$ and $k \in S$, then
`cuttingPlaneModel f y S ⟨k, hk⟩` satisfies `IsBundleModel f (y k)`. -/
theorem isBundleModel_cuttingPlaneModel {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) {S : Finset ℕ} {k : ℕ} (hk : k ∈ S) :
    IsBundleModel f (y k) (cuttingPlaneModel f y S ⟨k, hk⟩) :=
  ⟨convexOn_cuttingPlaneModel f y S ⟨k, hk⟩,
    fun x ↦ Finset.le_sup' (fun t ↦ f (y t) + ⟪gradient f (y t), x - y t⟫) hk,
    fun x ↦ (Finset.sup'_le_iff ⟨k, hk⟩ _).mpr fun t _ ↦
      add_inner_gradient_le_of_convexOn hf hd x (y t)⟩

/-- Causal history recursion `(xHist_m, yHist_m)` for APBM with history-dependent surrogates
`stepModel k yHist` depending only on `yHist t` for $t \le k$. -/
private def causalAPBMHist (L : ℝ)
    (stepModel : ℕ → (ℕ → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → (ℕ → EuclideanSpace ℝ (Fin n)) × (ℕ → EuclideanSpace ℝ (Fin n))
  | 0 => (fun _ ↦ x₀, fun _ ↦ x₀)
  | m + 1 =>
    let p := causalAPBMHist L stepModel x₀ m
    let xNext := proxBundleStep L (stepModel (m + 1) p.2) (p.2 (m + 1))
    let yNext := xNext + ((apbmMomentum (m + 1) - 1) / apbmMomentum (m + 2)) • (xNext - p.1 m)
    (fun j ↦ if j = m + 1 then xNext else p.1 j,
      fun j ↦ if j = m + 2 then yNext else p.2 j)

private def causalAPBMX (L : ℝ)
    (stepModel : ℕ → (ℕ → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (causalAPBMHist L stepModel x₀ k).1 k

private def causalAPBMY (L : ℝ)
    (stepModel : ℕ → (ℕ → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | m + 1 => (causalAPBMHist L stepModel x₀ m).2 (m + 1)

private lemma causalAPBMHist_y_eq (L : ℝ)
    (stepModel : ℕ → (ℕ → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {t m : ℕ} (ht : t ≤ m + 1) :
    (causalAPBMHist L stepModel x₀ m).2 t = causalAPBMY L stepModel x₀ t := by
  induction m with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl <;> rfl
  | succ m ih =>
    rcases Nat.of_le_succ ht with hle | rfl
    · simp only [causalAPBMHist, show t ≠ m + 2 by omega, ↓reduceIte]
      exact ih hle
    · rfl

private lemma isAPBMSeq_causalAPBM {L : ℝ} (hL : 0 < L)
    (stepModel : ℕ → (ℕ → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hconv : ∀ k : ℕ, 1 ≤ k →
      ConvexOn ℝ univ (stepModel k (causalAPBMY L stepModel x₀)))
    (hcausal : ∀ (m : ℕ) (y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin n)),
      (∀ t ≤ m + 1, y₁ t = y₂ t) → stepModel (m + 1) y₁ = stepModel (m + 1) y₂) :
    IsAPBMSeq L x₀ (fun k ↦ stepModel k (causalAPBMY L stepModel x₀))
      (causalAPBMX L stepModel x₀) (causalAPBMY L stepModel x₀) apbmMomentum := by
  rw [isAPBMSeq_iff]
  refine ⟨rfl, rfl, apbmMomentum_one, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmod_eq : stepModel (m + 1) (causalAPBMHist L stepModel x₀ m).2 =
      stepModel (m + 1) (causalAPBMY L stepModel x₀) :=
    hcausal m _ _ fun t ht ↦ causalAPBMHist_y_eq L stepModel x₀ ht
  have hx_eq : causalAPBMX L stepModel x₀ (m + 1) =
      proxBundleStep L (stepModel (m + 1) (causalAPBMY L stepModel x₀))
        (causalAPBMY L stepModel x₀ (m + 1)) := by
    simp only [causalAPBMX, causalAPBMHist, ↓reduceIte, hmod_eq]
    rfl
  have hx_prev : (causalAPBMHist L stepModel x₀ m).1 m = causalAPBMX L stepModel x₀ m := by
    cases m <;> simp [causalAPBMX, causalAPBMHist]
  have hy_eq : causalAPBMY L stepModel x₀ (m + 2) =
      causalAPBMX L stepModel x₀ (m + 1) +
        ((apbmMomentum (m + 1) - 1) / apbmMomentum (m + 2)) •
          (causalAPBMX L stepModel x₀ (m + 1) - causalAPBMX L stepModel x₀ m) := by
    simp only [causalAPBMY, causalAPBMHist, ↓reduceIte, hmod_eq, hx_prev]
    have hy_curr : (causalAPBMHist L stepModel x₀ m).2 (m + 1) =
        causalAPBMY L stepModel x₀ (m + 1) := rfl
    rw [hy_curr, ← hx_eq]
  refine ⟨?_, apbmMomentum_succ (m + 1), by simpa using hy_eq⟩
  rw [hx_eq]
  exact isMinOn_proxBundleStep hL (hconv (m + 1) hk) _

/-- Step-wise cutting-plane surrogate functional used by the constructive cutting-plane APBM
trajectory. -/
private def cuttingPlaneStepFun (f : EuclideanSpace ℝ (Fin n) → ℝ) (S : ℕ → Finset ℕ)
    (k : ℕ) (y : ℕ → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) → ℝ :=
  if hne : (S k).Nonempty then cuttingPlaneModel f y (S k) hne else fun _ ↦ 0

/-- Primal iterate sequence $x^k$ of APBM equipped with the cutting-plane model under index-set
schedule $S$. -/
def cuttingPlaneAPBMX (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (S : ℕ → Finset ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  causalAPBMX L (cuttingPlaneStepFun f S) x₀ k

/-- Extrapolated sequence $y^k$ of APBM equipped with the cutting-plane model under index-set
schedule $S$. -/
def cuttingPlaneAPBMY (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (S : ℕ → Finset ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  causalAPBMY L (cuttingPlaneStepFun f S) x₀ k

/-- Surrogate model sequence $\hat{f}^k$ of APBM equipped with the cutting-plane model under
index-set schedule $S$. -/
def cuttingPlaneAPBMModel (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (S : ℕ → Finset ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  cuttingPlaneStepFun f S k (cuttingPlaneAPBMY L f S x₀)

@[simp, grind =]
theorem cuttingPlaneAPBMX_zero (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (S : ℕ → Finset ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : cuttingPlaneAPBMX L f S x₀ 0 = x₀ := by rfl

/-- Whenever $k \in S(k)$, `cuttingPlaneAPBMModel L f S x₀ k` equals
`cuttingPlaneModel f (cuttingPlaneAPBMY L f S x₀) (S k) ⟨k, hk⟩`. -/
theorem cuttingPlaneAPBMModel_eq (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {S : ℕ → Finset ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k ∈ S k) :
    cuttingPlaneAPBMModel L f S x₀ k =
      cuttingPlaneModel f (cuttingPlaneAPBMY L f S x₀) (S k) ⟨k, hk⟩ := by
  have hne : (S k).Nonempty := ⟨k, hk⟩
  simp only [cuttingPlaneAPBMModel, cuttingPlaneStepFun, hne, ↓reduceDIte]

/-- For $0 < L$ and any causal index-set schedule $S$ satisfying $k \in S(k)$ and
$\forall t \in S(k), t \le k$ for all $k \ge 1$, the constructive cutting-plane APBM trajectory
satisfies `IsAPBMSeq`. -/
theorem isAPBMSeq_cuttingPlaneAPBM {L : ℝ} (hL : 0 < L) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {S : ℕ → Finset ℕ} (hS : ∀ k : ℕ, 1 ≤ k → k ∈ S k ∧ ∀ t ∈ S k, t ≤ k)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsAPBMSeq L x₀ (cuttingPlaneAPBMModel L f S x₀)
      (cuttingPlaneAPBMX L f S x₀) (cuttingPlaneAPBMY L f S x₀) apbmMomentum := by
  refine isAPBMSeq_causalAPBM hL (cuttingPlaneStepFun f S) x₀ (fun k hk ↦ ?_)
    (fun m y₁ y₂ hy ↦ ?_)
  · change ConvexOn ℝ univ (cuttingPlaneAPBMModel L f S x₀ k)
    rw [cuttingPlaneAPBMModel_eq L f x₀ (hS k hk).1]
    exact convexOn_cuttingPlaneModel f _ (S k) ⟨k, (hS k hk).1⟩
  · have hne : (S (m + 1)).Nonempty := ⟨m + 1, (hS (m + 1) (Nat.succ_pos m)).1⟩
    have hle : ∀ t ∈ S (m + 1), t ≤ m + 1 := (hS (m + 1) (Nat.succ_pos m)).2
    simp only [cuttingPlaneStepFun, hne, ↓reduceDIte]
    ext z
    exact Finset.sup'_congr hne rfl fun t ht ↦ by rw [hy t (hle t ht)]

/-- For convex differentiable $f$ and $k \in S(k)$, `cuttingPlaneAPBMModel L f S x₀ k` satisfies
`IsBundleModel` at `cuttingPlaneAPBMY L f S x₀ k`. -/
theorem isBundleModel_cuttingPlaneAPBMModel (L : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    {S : ℕ → Finset ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k ∈ S k) :
    IsBundleModel f (cuttingPlaneAPBMY L f S x₀ k) (cuttingPlaneAPBMModel L f S x₀ k) := by
  rw [cuttingPlaneAPBMModel_eq L f x₀ hk]
  exact isBundleModel_cuttingPlaneModel hf hd (cuttingPlaneAPBMY L f S x₀) hk

/-! #### 3. Polyak cutting-plane model -/

/-- Polyak cutting-plane surrogate model
$\hat{f}^k(x) = \max\{\ell_f, \max_{t \in S} (f(y^t) + \langle \nabla f(y^t), x - y^t \rangle)\}$.
-/
def polyakCuttingPlaneModel (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hS : S.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max ℓf (cuttingPlaneModel f y S hS x)

/-- Definitional unfolding of `Papers.arxiv_2604_00569.polyakCuttingPlaneModel`. -/
theorem polyakCuttingPlaneModel_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hS : S.Nonempty) :
    polyakCuttingPlaneModel f ℓf y S hS =
      fun x ↦ max ℓf (cuttingPlaneModel f y S hS x) := by rfl

@[simp, grind =]
theorem polyakCuttingPlaneModel_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hS : S.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyakCuttingPlaneModel f ℓf y S hS x = max ℓf (cuttingPlaneModel f y S hS x) := by rfl

/-- Global convexity of `polyakCuttingPlaneModel f ℓf y S hS` on $\mathbb{R}^n$. -/
theorem convexOn_polyakCuttingPlaneModel (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hS : S.Nonempty) :
    ConvexOn ℝ univ (polyakCuttingPlaneModel f ℓf y S hS) :=
  (convexOn_const ℓf convex_univ).sup (convexOn_cuttingPlaneModel f y S hS)

/-- If $f$ is convex and differentiable on $\mathbb{R}^n$, $\ell_f \le f(x)$ for all $x$, and
$k \in S$, then `polyakCuttingPlaneModel f ℓf y S ⟨k, hk⟩` satisfies `IsBundleModel f (y k)`. -/
theorem isBundleModel_polyakCuttingPlaneModel {f : EuclideanSpace ℝ (Fin n) → ℝ} {ℓf : ℝ}
    (hf : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hℓ : ∀ x : EuclideanSpace ℝ (Fin n), ℓf ≤ f x)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) {S : Finset ℕ} {k : ℕ} (hk : k ∈ S) :
    IsBundleModel f (y k) (polyakCuttingPlaneModel f ℓf y S ⟨k, hk⟩) := by
  have hcpm := isBundleModel_cuttingPlaneModel hf hd y hk
  exact ⟨convexOn_polyakCuttingPlaneModel f ℓf y S ⟨k, hk⟩,
    fun x ↦ (hcpm.firstOrder_le x).trans (le_max_right _ _),
    fun x ↦ max_le (hℓ x) (hcpm.le_obj x)⟩

/-- Step-wise Polyak cutting-plane surrogate functional used by the constructive APBM trajectory. -/
private def polyakCuttingPlaneStepFun (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (S : ℕ → Finset ℕ) (k : ℕ) (y : ℕ → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  if hne : (S k).Nonempty then polyakCuttingPlaneModel f ℓf y (S k) hne else fun _ ↦ 0

/-- Primal iterate sequence $x^k$ of APBM equipped with the Polyak cutting-plane model. -/
def polyakCuttingPlaneAPBMX (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (S : ℕ → Finset ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  causalAPBMX L (polyakCuttingPlaneStepFun f ℓf S) x₀ k

/-- Extrapolated sequence $y^k$ of APBM equipped with the Polyak cutting-plane model. -/
def polyakCuttingPlaneAPBMY (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (S : ℕ → Finset ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  causalAPBMY L (polyakCuttingPlaneStepFun f ℓf S) x₀ k

/-- Surrogate model sequence $\hat{f}^k$ of APBM equipped with the Polyak cutting-plane model. -/
def polyakCuttingPlaneAPBMModel (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (S : ℕ → Finset ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  polyakCuttingPlaneStepFun f ℓf S k (polyakCuttingPlaneAPBMY L f ℓf S x₀)

@[simp, grind =]
theorem polyakCuttingPlaneAPBMX_zero (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    (S : ℕ → Finset ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    polyakCuttingPlaneAPBMX L f ℓf S x₀ 0 = x₀ := by rfl

/-- Whenever $k \in S(k)$, `polyakCuttingPlaneAPBMModel L f ℓf S x₀ k` equals
`polyakCuttingPlaneModel f ℓf (polyakCuttingPlaneAPBMY L f ℓf S x₀) (S k) ⟨k, hk⟩`. -/
theorem polyakCuttingPlaneAPBMModel_eq (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    {S : ℕ → Finset ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k ∈ S k) :
    polyakCuttingPlaneAPBMModel L f ℓf S x₀ k =
      polyakCuttingPlaneModel f ℓf (polyakCuttingPlaneAPBMY L f ℓf S x₀) (S k) ⟨k, hk⟩ := by
  have hne : (S k).Nonempty := ⟨k, hk⟩
  simp only [polyakCuttingPlaneAPBMModel, polyakCuttingPlaneStepFun, hne, ↓reduceDIte]

/-- For $0 < L$ and any causal index-set schedule $S$ satisfying $k \in S(k)$ and
$\forall t \in S(k), t \le k$ for all $k \ge 1$, the constructive Polyak cutting-plane APBM
trajectory satisfies `IsAPBMSeq`. -/
theorem isAPBMSeq_polyakCuttingPlaneAPBM {L : ℝ} (hL : 0 < L)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ℓf : ℝ)
    {S : ℕ → Finset ℕ} (hS : ∀ k : ℕ, 1 ≤ k → k ∈ S k ∧ ∀ t ∈ S k, t ≤ k)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsAPBMSeq L x₀ (polyakCuttingPlaneAPBMModel L f ℓf S x₀)
      (polyakCuttingPlaneAPBMX L f ℓf S x₀) (polyakCuttingPlaneAPBMY L f ℓf S x₀)
      apbmMomentum := by
  refine isAPBMSeq_causalAPBM hL (polyakCuttingPlaneStepFun f ℓf S) x₀ (fun k hk ↦ ?_)
    (fun m y₁ y₂ hy ↦ ?_)
  · change ConvexOn ℝ univ (polyakCuttingPlaneAPBMModel L f ℓf S x₀ k)
    rw [polyakCuttingPlaneAPBMModel_eq L f ℓf x₀ (hS k hk).1]
    exact convexOn_polyakCuttingPlaneModel f ℓf _ (S k) ⟨k, (hS k hk).1⟩
  · have hne : (S (m + 1)).Nonempty := ⟨m + 1, (hS (m + 1) (Nat.succ_pos m)).1⟩
    have hle : ∀ t ∈ S (m + 1), t ≤ m + 1 := (hS (m + 1) (Nat.succ_pos m)).2
    simp only [polyakCuttingPlaneStepFun, hne, ↓reduceDIte]
    ext z
    simp only [polyakCuttingPlaneModel_apply, cuttingPlaneModel_apply]
    congr 1
    exact Finset.sup'_congr hne rfl fun t ht ↦ by rw [hy t (hle t ht)]

/-- For convex differentiable $f$, lower bound $\ell_f \le f$, and $k \in S(k)$,
`polyakCuttingPlaneAPBMModel L f ℓf S x₀ k` satisfies `IsBundleModel` at
`polyakCuttingPlaneAPBMY L f ℓf S x₀ k`. -/
theorem isBundleModel_polyakCuttingPlaneAPBMModel (L : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {ℓf : ℝ} (hf : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hℓ : ∀ x : EuclideanSpace ℝ (Fin n), ℓf ≤ f x)
    {S : ℕ → Finset ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : k ∈ S k) :
    IsBundleModel f (polyakCuttingPlaneAPBMY L f ℓf S x₀ k)
      (polyakCuttingPlaneAPBMModel L f ℓf S x₀ k) := by
  rw [polyakCuttingPlaneAPBMModel_eq L f ℓf x₀ hk]
  exact isBundleModel_polyakCuttingPlaneModel hf hd hℓ
    (polyakCuttingPlaneAPBMY L f ℓf S x₀) hk

/-! #### 4. Two-cut model -/

/-- Single-step two-cut surrogate update taking the pointwise maximum of the aggregated subgradient
cut $\hat{f}^{k-1}(x^{k-1}) + \langle L(y^{k-1} - x^{k-1}), x - x^{k-1} \rangle$ and the fresh
objective cut $f(y^k) + \langle \nabla f(y^k), x - y^k \rangle$. -/
def twoCutStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (fHatPrev : EuclideanSpace ℝ (Fin n) → ℝ)
    (xPrev yPrev yCurr x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (fHatPrev xPrev + ⟪L • (yPrev - xPrev), x - xPrev⟫)
    (f yCurr + ⟪gradient f yCurr, x - yCurr⟫)

/-- Definitional unfolding of `Papers.arxiv_2604_00569.twoCutStep`. -/
theorem twoCutStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (fHatPrev : EuclideanSpace ℝ (Fin n) → ℝ)
    (xPrev yPrev yCurr : EuclideanSpace ℝ (Fin n)) :
    twoCutStep f L fHatPrev xPrev yPrev yCurr =
      fun x ↦ max (fHatPrev xPrev + ⟪L • (yPrev - xPrev), x - xPrev⟫)
        (f yCurr + ⟪gradient f yCurr, x - yCurr⟫) := by rfl

@[simp, grind =]
theorem twoCutStep_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (fHatPrev : EuclideanSpace ℝ (Fin n) → ℝ)
    (xPrev yPrev yCurr x : EuclideanSpace ℝ (Fin n)) :
    twoCutStep f L fHatPrev xPrev yPrev yCurr x =
      max (fHatPrev xPrev + ⟪L • (yPrev - xPrev), x - xPrev⟫)
        (f yCurr + ⟪gradient f yCurr, x - yCurr⟫) := by rfl

/-- Global convexity of `twoCutStep f L fHatPrev xPrev yPrev yCurr` on $\mathbb{R}^n$. -/
theorem convexOn_twoCutStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (fHatPrev : EuclideanSpace ℝ (Fin n) → ℝ)
    (xPrev yPrev yCurr : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ univ (twoCutStep f L fHatPrev xPrev yPrev yCurr) :=
  (convexOn_affine_anchor (fHatPrev xPrev) (L • (yPrev - xPrev)) xPrev).sup
    (convexOn_affine_anchor (f yCurr) (gradient f yCurr) yCurr)

/-- Iterative specification of the two-cut surrogate model sequence $(\hat{f}^k)_{k \ge 1}$:
$\hat{f}^1(z) = f(y^1) + \langle \nabla f(y^1), z - y^1 \rangle$, and for $k \ge 1$,
$\hat{f}^{k+1}(z) = \mathrm{twoCutStep}(f, L, \hat{f}^k, x^k, y^k, y^{k+1})(z)$. -/
def IsTwoCutModelSeq (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (x y : ℕ → EuclideanSpace ℝ (Fin n))
    (fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ z : EuclideanSpace ℝ (Fin n), fHat 1 z = f (y 1) + ⟪gradient f (y 1), z - y 1⟫) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ z : EuclideanSpace ℝ (Fin n),
      fHat (k + 1) z = twoCutStep f L (fHat k) (x k) (y k) (y (k + 1)) z

/-- Definitional unfolding of `Papers.arxiv_2604_00569.IsTwoCutModelSeq`. -/
theorem isTwoCutModelSeq_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (L : ℝ)
    (x y : ℕ → EuclideanSpace ℝ (Fin n))
    (fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsTwoCutModelSeq f L x y fHat =
      ((∀ z : EuclideanSpace ℝ (Fin n), fHat 1 z = f (y 1) + ⟪gradient f (y 1), z - y 1⟫) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ z : EuclideanSpace ℝ (Fin n),
          fHat (k + 1) z = twoCutStep f L (fHat k) (x k) (y k) (y (k + 1)) z) := by rfl

@[simp, grind =]
theorem isTwoCutModelSeq_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {x y : ℕ → EuclideanSpace ℝ (Fin n)}
    {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsTwoCutModelSeq f L x y fHat ↔
      (∀ z : EuclideanSpace ℝ (Fin n), fHat 1 z = f (y 1) + ⟪gradient f (y 1), z - y 1⟫) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ z : EuclideanSpace ℝ (Fin n),
          fHat (k + 1) z = twoCutStep f L (fHat k) (x k) (y k) (y (k + 1)) z := Iff.rfl

/-- Every surrogate $\hat{f}^k$ ($k \ge 1$) generated by `IsTwoCutModelSeq` along proximal bundle
minimizers $x^k$ of convex differentiable $f$ satisfies `IsBundleModel f (y k) (fHat k)`. -/
theorem isBundleModel_of_isTwoCutModelSeq {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {x y : ℕ → EuclideanSpace ℝ (Fin n)} {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hmod : IsTwoCutModelSeq f L x y fHat)
    (hmin : ∀ k : ℕ, 1 ≤ k → IsMinOn (proxBundleObj L (fHat k) (y k)) univ (x k))
    {k : ℕ} (hk : 1 ≤ k) :
    IsBundleModel f (y k) (fHat k) := by
  have hind : ∀ m : ℕ, IsBundleModel f (y (m + 1)) (fHat (m + 1)) := fun m ↦ by
    induction m with
    | zero =>
      have h1 : fHat 1 = fun z ↦ f (y 1) + ⟪gradient f (y 1), z - y 1⟫ := funext hmod.1
      rw [h1]
      exact ⟨convexOn_affine_anchor (f (y 1)) (gradient f (y 1)) (y 1),
        fun _ ↦ le_rfl, fun z ↦ add_inner_gradient_le_of_convexOn hf hd z (y 1)⟩
    | succ m ih =>
      have hstep : fHat (m + 2) =
          twoCutStep f L (fHat (m + 1)) (x (m + 1)) (y (m + 1)) (y (m + 2)) :=
        funext (hmod.2 (m + 1) (Nat.succ_pos m))
      rw [hstep]
      refine ⟨convexOn_twoCutStep f L (fHat (m + 1)) (x (m + 1)) (y (m + 1)) (y (m + 2)),
        fun _ ↦ le_max_right _ _, fun z ↦ max_le ?_ ?_⟩
      · exact (add_inner_smul_sub_le_of_isMinOn_proxBundleObj ih.convexOn
          (hmin (m + 1) (Nat.succ_pos m)) z).trans (ih.le_obj z)
      · exact add_inner_gradient_le_of_convexOn hf hd z (y (m + 2))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hind m

/-- Along any two-cut model sequence with proximal bundle minimizers $x^k$, the aggregated vector
$L(y^k - x^k)$ belongs to the subdifferential $\partial \hat{f}^k(x^k)$ for every $k \ge 1$. -/
theorem smul_sub_mem_subdifferential_of_isTwoCutModelSeq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {x y : ℕ → EuclideanSpace ℝ (Fin n)} {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hmod : IsTwoCutModelSeq f L x y fHat)
    (hmin : ∀ k : ℕ, 1 ≤ k → IsMinOn (proxBundleObj L (fHat k) (y k)) univ (x k))
    {k : ℕ} (hk : 1 ≤ k) :
    L • (y k - x k) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (fHat k z : EReal)) (x k) :=
  smul_sub_mem_subdifferential_of_isMinOn_proxBundleObj
    (isBundleModel_of_isTwoCutModelSeq hf hd hmod hmin hk).convexOn (hmin k hk)

/-- Coupled state recursion `(x^m, y^{m+1}, fHat^{m+1})` for APBM equipped with the iterative
two-cut surrogate model. -/
def twoCutAPBMState (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) → ℝ)
  | 0 => (x₀, x₀, fun z ↦ f x₀ + ⟪gradient f x₀, z - x₀⟫)
  | m + 1 =>
    let s := twoCutAPBMState L f x₀ m
    let xNext := proxBundleStep L s.2.2 s.2.1
    let yNext := xNext + ((apbmMomentum (m + 1) - 1) / apbmMomentum (m + 2)) • (xNext - s.1)
    (xNext, yNext, twoCutStep f L s.2.2 xNext s.2.1 yNext)

/-- Primal iterate sequence $x^k$ of APBM equipped with the two-cut model. -/
def twoCutAPBMX (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (twoCutAPBMState L f x₀ k).1

/-- Extrapolated sequence $y^k$ of APBM equipped with the two-cut model. -/
def twoCutAPBMY (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | m + 1 => (twoCutAPBMState L f x₀ m).2.1

/-- Surrogate model sequence $\hat{f}^k$ of APBM equipped with the two-cut model. -/
def twoCutAPBMModel (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0 => fun z ↦ f x₀ + ⟪gradient f x₀, z - x₀⟫
  | m + 1 => (twoCutAPBMState L f x₀ m).2.2

/-- Every surrogate generated by `twoCutAPBMModel` is globally convex on $\mathbb{R}^n$. -/
theorem convexOn_twoCutAPBMModel (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ConvexOn ℝ univ (twoCutAPBMModel L f x₀ k) := by
  cases k with
  | zero => exact convexOn_affine_anchor (f x₀) (gradient f x₀) x₀
  | succ m =>
    induction m with
    | zero => exact convexOn_affine_anchor (f x₀) (gradient f x₀) x₀
    | succ m _ => exact convexOn_twoCutStep f L _ _ _ _

/-- The constructive two-cut APBM sequences satisfy `IsTwoCutModelSeq`. -/
theorem isTwoCutModelSeq_twoCutAPBM (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsTwoCutModelSeq f L (twoCutAPBMX L f x₀) (twoCutAPBMY L f x₀)
      (twoCutAPBMModel L f x₀) := by
  refine ⟨fun _ ↦ rfl, fun k hk z ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

@[simp, grind =]
theorem twoCutAPBMX_zero (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : twoCutAPBMX L f x₀ 0 = x₀ := by rfl

/-- For $0 < L$, the constructive two-cut APBM trajectory satisfies `IsAPBMSeq`. -/
theorem isAPBMSeq_twoCutAPBM {L : ℝ} (hL : 0 < L) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsAPBMSeq L x₀ (twoCutAPBMModel L f x₀) (twoCutAPBMX L f x₀) (twoCutAPBMY L f x₀)
      apbmMomentum := by
  rw [isAPBMSeq_iff]
  refine ⟨rfl, rfl, apbmMomentum_one, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨isMinOn_proxBundleStep hL (convexOn_twoCutAPBMModel L f x₀ (m + 1)) _,
    apbmMomentum_succ (m + 1), rfl⟩

/-- When $0 < L$ and $f$ is convex and differentiable on $\mathbb{R}^n$, every surrogate
`twoCutAPBMModel L f x₀ k` ($k \ge 1$) satisfies `IsBundleModel` at `twoCutAPBMY L f x₀ k`. -/
theorem isBundleModel_twoCutAPBMModel {L : ℝ} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k) :
    IsBundleModel f (twoCutAPBMY L f x₀ k) (twoCutAPBMModel L f x₀ k) :=
  isBundleModel_of_isTwoCutModelSeq hf hd (isTwoCutModelSeq_twoCutAPBM L f x₀)
    (fun _ hj ↦ (isAPBMSeq_twoCutAPBM hL f x₀).isMinOn_x hj) hk

end BundleModels

end Papers.arxiv_2604_00569

end
