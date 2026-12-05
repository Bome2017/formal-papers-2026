module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuche Wang, Adarsh Barik, Vincent Y. F.
   Tan, "Bandit Convex Optimization with Gradient Prediction Adaptivity", arXiv:2605.22191 (v1),
   https://arxiv.org/abs/2605.22191v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22191.TwoPointVR

/-!
# Coordinate-Persistent Estimator Definitions and Rollout (`arXiv:2605.22191v1`)

Definitions and pointwise/measurability properties for the coordinate-persistent variant of
two-point variance-reduced optimistic gradient descent in gradually evolving environments.

## Main declarations
* `gradVarRound`, `gradVariation`: per-round and cumulative squared gradient variation $D_T$
  with initial convention $\nabla f_{-1} = 0$.
* `coordSlope`, `abs_coordSlope_sub_grad_le`, `abs_coordSlope_le`: coordinate finite-difference
  slope and smoothness bias / Lipschitz bounds.
* `chiangState`, `chiangAux`, `chiangPred`, `chiangCenter`, `chiangPlay`, `chiangGrad`: state
  rollout, center iterates, played actions, and variance-reduced gradient estimator.
* `lastCoordHit`, `prevCoordGrad`, `hatD`, `chiangGrad_sub_pred_sq_le_hatD`: coordinate-persistent
  history representation and pointwise squared residual decomposition.

## Source correspondence
* Section 4.2 (`sec:comp_chiang`, `alg:variant_tpvr`, `twopoint_vr.tex:180-213`) of
  `arXiv:2605.22191v1`.
* Appendix B.3 (`app:comp_chiang`, `app_two_point.tex:485-522`) of `arXiv:2605.22191v1`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_22191

/-! ### Gradient Variation -/

section GradientVariation

/-- Per-round worst-case squared gradient variation over `X`, using `‖∇f_0(x)‖^2` at `t = 0`
(corresponding to the convention `∇f_{-1} = 0`) and `‖∇f_{t+1}(x) - ∇f_t(x)‖^2` at `t + 1`. -/
def gradVarRound {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) : ℕ → ℝ
  | 0 => sSup ((fun x ↦ ‖(f 0).grad x‖ ^ 2) '' X)
  | t + 1 => sSup ((fun x ↦ ‖(f (t + 1)).grad x - (f t).grad x‖ ^ 2) '' X)

@[simp] lemma gradVarRound_zero {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) :
    gradVarRound X f 0 = sSup ((fun x ↦ ‖(f 0).grad x‖ ^ 2) '' X) := by rfl

@[simp] lemma gradVarRound_succ {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) (t : ℕ) :
    gradVarRound X f (t + 1) =
      sSup ((fun x ↦ ‖(f (t + 1)).grad x - (f t).grad x‖ ^ 2) '' X) := by rfl

/-- Boundedness above of the initial squared gradient norm image on `X`. -/
lemma bddAbove_gradVarRound_zero {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    {L β : ℝ} (f : ℕ → SmoothConvexLoss X L β) :
    BddAbove ((fun x ↦ ‖(f 0).grad x‖ ^ 2) '' X) := by
  refine ⟨L ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact pow_le_pow_left₀ (norm_nonneg _) ((f 0).grad_norm_le x hx) 2

/-- Boundedness above of the per-step squared gradient difference image on `X`. -/
lemma bddAbove_gradVarRound_succ {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    {L β : ℝ} (f : ℕ → SmoothConvexLoss X L β) (s : ℕ) :
    BddAbove ((fun x ↦ ‖(f (s + 1)).grad x - (f s).grad x‖ ^ 2) '' X) := by
  refine ⟨(2 * L) ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := (f (s + 1)).grad_norm_le x hx
  have h2 := (f s).grad_norm_le x hx
  have hdiff : ‖(f (s + 1)).grad x - (f s).grad x‖ ≤ 2 * L := by
    linarith [norm_sub_le ((f (s + 1)).grad x) ((f s).grad x)]
  exact pow_le_pow_left₀ (norm_nonneg _) hdiff 2

/-- Pointwise bound `‖∇f_0(x)‖^2 ≤ gradVarRound X f 0` for `x ∈ X`. -/
lemma norm_grad_zero_sq_le_gradVarRound {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ‖(f 0).grad x‖ ^ 2 ≤ gradVarRound X f 0 := by
  rw [gradVarRound_zero]
  exact le_csSup (bddAbove_gradVarRound_zero X f) ⟨x, hx, rfl⟩

/-- Pointwise bound `‖∇f_{s+1}(x) - ∇f_s(x)‖^2 ≤ gradVarRound X f (s + 1)` for `x ∈ X`. -/
lemma norm_grad_succ_sub_sq_le_gradVarRound {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    {L β : ℝ} (f : ℕ → SmoothConvexLoss X L β) (s : ℕ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ X) :
    ‖(f (s + 1)).grad x - (f s).grad x‖ ^ 2 ≤ gradVarRound X f (s + 1) := by
  rw [gradVarRound_succ]
  exact le_csSup (bddAbove_gradVarRound_succ X f s) ⟨x, hx, rfl⟩

/-- Nonnegativity of per-round squared gradient variation. -/
lemma gradVarRound_nonneg {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) (t : ℕ) : 0 ≤ gradVarRound X f t := by
  by_cases hX : X.Nonempty
  · obtain ⟨x, hx⟩ := hX
    cases t with
    | zero => exact (sq_nonneg _).trans (norm_grad_zero_sq_le_gradVarRound X f hx)
    | succ s => exact (sq_nonneg _).trans (norm_grad_succ_sub_sq_le_gradVarRound X f s hx)
  · have hXe : X = ∅ := Set.not_nonempty_iff_eq_empty.1 hX
    cases t <;> simp [hXe]

/-- Cumulative squared gradient variation `∑_{t < T} gradVarRound X f t` over horizon `T`. -/
def gradVariation {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, gradVarRound X f t

lemma gradVariation_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) (T : ℕ) :
    gradVariation X f T = ∑ t ∈ Finset.range T, gradVarRound X f t := by rfl

@[simp] lemma gradVariation_zero {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) : gradVariation X f 0 = 0 := by
  simp [gradVariation_def]

@[simp] lemma gradVariation_succ {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) (T : ℕ) :
    gradVariation X f (T + 1) = gradVariation X f T + gradVarRound X f T := by
  simp [gradVariation_def, Finset.sum_range_succ]

/-- Nonnegativity of cumulative squared gradient variation. -/
lemma gradVariation_nonneg {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss X L β) (T : ℕ) : 0 ≤ gradVariation X f T := by
  exact Finset.sum_nonneg fun t _ ↦ gradVarRound_nonneg X f t

end GradientVariation

/-! ### Coordinate Finite-Difference Slope and Coordinate-Persistent Rollout -/

section CoordinateAlgorithm

/-- Symmetric coordinate finite-difference slope `(f(y + δ e_i) - f(y - δ e_i)) / (2 δ)`. -/
def coordSlope (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) (δ : ℝ) : ℝ :=
  (f (y + δ • EuclideanSpace.single i (1 : ℝ)) -
    f (y - δ • EuclideanSpace.single i (1 : ℝ))) / (2 * δ)

lemma coordSlope_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) (δ : ℝ) :
    coordSlope d f y i δ =
      (f (y + δ • EuclideanSpace.single i (1 : ℝ)) -
        f (y - δ • EuclideanSpace.single i (1 : ℝ))) / (2 * δ) := by rfl

/-- Smoothness bias bound `|coordSlope d f.fn y i δ - f.grad y i| ≤ β * δ / 2` for `y` in the
shrunken domain `dom.shrunkSet (δ / dom.r)`. -/
lemma abs_coordSlope_sub_grad_le {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β) {y : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    (hy : y ∈ dom.shrunkSet (δ / dom.r)) :
    |coordSlope d f.fn y i δ - f.grad y i| ≤ β * δ / 2 := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have he1 : ‖e‖ = 1 := by simp [e]
  have hrem := abs_diffRemainder_le_of_mem_shrunkSet dom f hβ hδ0.le hδr hy he1.le
  have hinner : ⟪f.grad y, e⟫_ℝ = f.grad y i := by
    simp [e, EuclideanSpace.inner_single_right]
  have hdiff : diffRemainder f.fn f.grad y e δ =
      f.fn (y + δ • e) - f.fn (y - δ • e) - 2 * δ * f.grad y i := by
    rw [← hinner]; rfl
  have hid : coordSlope d f.fn y i δ - f.grad y i =
      diffRemainder f.fn f.grad y e δ / (2 * δ) := by
    rw [coordSlope_def, hdiff]; dsimp [e]; field_simp [hδ0.ne']
  rw [hid, abs_div, abs_of_pos (mul_pos two_pos hδ0)]
  calc |diffRemainder f.fn f.grad y e δ| / (2 * δ)
      ≤ (β * δ ^ 2) / (2 * δ) := div_le_div_of_nonneg_right hrem (by positivity)
    _ = β * δ / 2 := by field_simp [hδ0.ne']

/-- Lipschitz bound `|coordSlope d f.fn y i δ| ≤ L` for `y ∈ dom.shrunkSet (δ / dom.r)`. -/
lemma abs_coordSlope_le {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : SmoothConvexLoss dom.X L β) (hL : 0 ≤ L) {y : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    (hy : y ∈ dom.shrunkSet (δ / dom.r)) :
    |coordSlope d f.fn y i δ| ≤ L := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have he1 : ‖e‖ = 1 := by simp [e]
  have hplus : y + δ • e ∈ dom.X := dom.add_perturbation_mem_X hδ0.le hδr hy he1.le
  have hminus : y - δ • e ∈ dom.X := by
    rw [sub_eq_add_neg, ← smul_neg]
    exact dom.add_perturbation_mem_X hδ0.le hδr hy (by simp [he1])
  have hdist : ‖(y + δ • e) - (y - δ • e)‖ = 2 * δ := by
    rw [show (y + δ • e) - (y - δ • e) = (2 * δ) • e by module, norm_smul,
      Real.norm_of_nonneg (mul_pos two_pos hδ0).le, he1, mul_one]
  have hlip := f.abs_sub_le_of_mem hL hplus hminus
  rw [hdist] at hlip
  rw [coordSlope_def, abs_div, abs_of_pos (mul_pos two_pos hδ0), div_le_iff₀ (mul_pos two_pos hδ0)]
  exact hlip

private lemma measurable_coord_eval {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    {m : Ω → EuclideanSpace ℝ (Fin d)} {i : Ω → Fin d}
    (hm : Measurable[mΩ] m) (hi : Measurable[mΩ] i) :
    Measurable[mΩ] (fun ω ↦ m ω (i ω)) := by
  have heq : (fun ω ↦ m ω (i ω)) = fun ω ↦ ∑ j : Fin d, if i ω = j then m ω j else 0 := by
    ext ω; simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_singleton j).preimage hi
  · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hm

/-- Measurability of `ω ↦ coordSlope d f (y ω) (i ω) δ` for measurable `f`, `y`, and `i`. -/
lemma measurable_coordSlope_of {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Measurable f)
    {y : Ω → EuclideanSpace ℝ (Fin d)} (hy : Measurable[mΩ] y)
    {i : Ω → Fin d} (hi : Measurable[mΩ] i) (δ : ℝ) :
    Measurable[mΩ] (fun ω ↦ coordSlope d f (y ω) (i ω) δ) := by
  have heq : (fun ω ↦ coordSlope d f (y ω) (i ω) δ) =
      fun ω ↦ ∑ j : Fin d, if i ω = j then coordSlope d f (y ω) j δ else 0 := by
    ext ω; simp
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_singleton j).preimage hi
  · exact ((hf.comp (hy.add_const _)).sub (hf.comp (hy.sub_const _))).div_const _

/-- Joint auxiliary-iterate and coordinate-persistent predictor state `(y'_t, m_t)` initialized at
`(y0, 0)` under coordinate sequence `i`, step size `η`, and exploration radius `δ`. -/
def chiangState {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0, _ => (y0, 0)
  | t + 1, ω =>
      let st := chiangState dom f i y0 η δ t ω
      let y := dom.projShrunk (δ / dom.r) (st.1 - η • st.2)
      let j := i t ω
      let vHat := coordSlope d (f t) y j δ
      let e := EuclideanSpace.single j (1 : ℝ)
      let gHat := st.2 + ((d : ℝ) * (vHat - st.2 j)) • e
      (dom.projShrunk (δ / dom.r) (st.1 - η • gHat), st.2 + (vHat - st.2 j) • e)

/-- Auxiliary projected iterate `y'_t` of the coordinate-persistent optimistic gradient rollout. -/
def chiangAux {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (chiangState dom f i y0 η δ t ω).1

/-- Coordinate-persistent gradient predictor `m_t` storing the latest finite-difference slope along
each coordinate. -/
def chiangPred {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (chiangState dom f i y0 η δ t ω).2

/-- Shrunken-domain center iterate `y_t = Π_{X_α}(y'_t - η • m_t)` with `α = δ / dom.r`. -/
def chiangCenter {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  dom.projShrunk (δ / dom.r) (chiangAux dom f i y0 η δ t ω - η • chiangPred dom f i y0 η δ t ω)

/-- Perturbed decision point `x_t = y_t + δ • e_{i_t}` played at round `t`. -/
def chiangPlay {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  chiangCenter dom f i y0 η δ t ω + δ • EuclideanSpace.single (i t ω) (1 : ℝ)

/-- Coordinate importance-weighted variance-reduced gradient estimator
`m_t + d * (coordSlope(y_t, i_t) - m_{t, i_t}) • e_{i_t}`. -/
def chiangGrad {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  let m := chiangPred dom f i y0 η δ t ω
  let y := chiangCenter dom f i y0 η δ t ω
  let j := i t ω
  let vHat := coordSlope d (f t) y j δ
  m + ((d : ℝ) * (vHat - m j)) • EuclideanSpace.single j (1 : ℝ)

lemma chiangAux_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    chiangAux dom f i y0 η δ t ω = (chiangState dom f i y0 η δ t ω).1 := by rfl

lemma chiangPred_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    chiangPred dom f i y0 η δ t ω = (chiangState dom f i y0 η δ t ω).2 := by rfl

lemma chiangCenter_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    chiangCenter dom f i y0 η δ t ω =
      dom.projShrunk (δ / dom.r)
        (chiangAux dom f i y0 η δ t ω - η • chiangPred dom f i y0 η δ t ω) := by rfl

lemma chiangPlay_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    chiangPlay dom f i y0 η δ t ω =
      chiangCenter dom f i y0 η δ t ω + δ • EuclideanSpace.single (i t ω) (1 : ℝ) := by rfl

lemma chiangGrad_def {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    chiangGrad dom f i y0 η δ t ω =
      chiangPred dom f i y0 η δ t ω +
        ((d : ℝ) * (coordSlope d (f t) (chiangCenter dom f i y0 η δ t ω) (i t ω) δ -
          chiangPred dom f i y0 η δ t ω (i t ω))) •
          EuclideanSpace.single (i t ω) (1 : ℝ) := by rfl

@[simp] lemma chiangAux_zero {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (ω : Ω) :
    chiangAux dom f i y0 η δ 0 ω = y0 := by rfl

@[simp] lemma chiangAux_succ {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    chiangAux dom f i y0 η δ (t + 1) ω =
      dom.projShrunk (δ / dom.r)
        (chiangAux dom f i y0 η δ t ω - η • chiangGrad dom f i y0 η δ t ω) := by rfl

@[simp] lemma chiangPred_zero {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (ω : Ω) :
    chiangPred dom f i y0 η δ 0 ω = 0 := by rfl

lemma chiangPred_succ {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    chiangPred dom f i y0 η δ (t + 1) ω =
      chiangPred dom f i y0 η δ t ω +
        (coordSlope d (f t) (chiangCenter dom f i y0 η δ t ω) (i t ω) δ -
          chiangPred dom f i y0 η δ t ω (i t ω)) •
          EuclideanSpace.single (i t ω) (1 : ℝ) := by rfl

@[simp] lemma chiangPred_succ_apply {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) (j : Fin d) :
    chiangPred dom f i y0 η δ (t + 1) ω j =
      if j = i t ω then coordSlope d (f t) (chiangCenter dom f i y0 η δ t ω) j δ
      else chiangPred dom f i y0 η δ t ω j := by
  rw [chiangPred_succ]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs with h
  · subst h; ring
  · ring

lemma chiangGrad_sub_pred {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    chiangGrad dom f i y0 η δ t ω - chiangPred dom f i y0 η δ t ω =
      ((d : ℝ) * (coordSlope d (f t) (chiangCenter dom f i y0 η δ t ω) (i t ω) δ -
        chiangPred dom f i y0 η δ t ω (i t ω))) •
        EuclideanSpace.single (i t ω) (1 : ℝ) := by
  rw [chiangGrad_def, add_sub_cancel_left]

/-- Exact squared Euclidean norm identity for `chiangGrad - chiangPred`. -/
lemma norm_sq_chiangGrad_sub_pred {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    ‖chiangGrad dom f i y0 η δ t ω - chiangPred dom f i y0 η δ t ω‖ ^ 2 =
      (d : ℝ) ^ 2 * (coordSlope d (f t) (chiangCenter dom f i y0 η δ t ω) (i t ω) δ -
        chiangPred dom f i y0 η δ t ω (i t ω)) ^ 2 := by
  rw [chiangGrad_sub_pred, norm_smul, Real.norm_eq_abs,
    show ‖EuclideanSpace.single (i t ω) (1 : ℝ)‖ = 1 by simp, mul_one, sq_abs, mul_pow]

/-- Shrunken-domain membership of auxiliary iterates `chiangAux`. -/
lemma chiangAux_mem_shrunkSet {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    {y0 : EuclideanSpace ℝ (Fin d)} (η δ : ℝ) (hy0 : y0 ∈ dom.shrunkSet (δ / dom.r))
    (t : ℕ) (ω : Ω) :
    chiangAux dom f i y0 η δ t ω ∈ dom.shrunkSet (δ / dom.r) := by
  cases t with
  | zero => exact hy0
  | succ t => rw [chiangAux_succ]; exact dom.projShrunk_mem _ _

/-- Shrunken-domain membership of center iterates `chiangCenter`. -/
lemma chiangCenter_mem_shrunkSet {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) :
    chiangCenter dom f i y0 η δ t ω ∈ dom.shrunkSet (δ / dom.r) := by
  rw [chiangCenter_def]; exact dom.projShrunk_mem _ _

/-- Domain feasibility `chiangPlay ... ∈ dom.X` when `0 ≤ δ ≤ dom.r`. -/
lemma chiangPlay_mem_X {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδr : δ ≤ dom.r)
    (t : ℕ) (ω : Ω) :
    chiangPlay dom f i y0 η δ t ω ∈ dom.X := by
  rw [chiangPlay_def]
  exact dom.add_perturbation_mem_X hδ0 hδr (chiangCenter_mem_shrunkSet dom f i y0 η δ t ω)
    (by simp)

/-- Coordinatewise `L`-boundedness of the persistent predictor `chiangPred`. -/
lemma abs_chiangPred_apply_le {Ω : Type*} {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss dom.X L β) (hL : 0 ≤ L) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    (t : ℕ) (ω : Ω) (j : Fin d) :
    |chiangPred dom (fun s ↦ (f s).fn) i y0 η δ t ω j| ≤ L := by
  induction t generalizing j with
  | zero => simp [hL]
  | succ t ih =>
      rw [chiangPred_succ_apply]
      split_ifs
      · exact abs_coordSlope_le dom (f t) hL j hδ0 hδr
          (chiangCenter_mem_shrunkSet dom _ i y0 η δ t ω)
      · exact ih j

/-- Euclidean norm bound `‖chiangPred ...‖ ≤ d * L`. -/
lemma norm_chiangPred_le {Ω : Type*} {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss dom.X L β) (hL : 0 ≤ L) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    (t : ℕ) (ω : Ω) :
    ‖chiangPred dom (fun s ↦ (f s).fn) i y0 η δ t ω‖ ≤ (d : ℝ) * L := by
  have hle : ‖chiangPred dom (fun s ↦ (f s).fn) i y0 η δ t ω‖ ≤
      ∑ j : Fin d, |chiangPred dom (fun s ↦ (f s).fn) i y0 η δ t ω j| := by
    have hsq : ‖chiangPred dom (fun s ↦ (f s).fn) i y0 η δ t ω‖ ^ 2 ≤
        (∑ j : Fin d, |chiangPred dom (fun s ↦ (f s).fn) i y0 η δ t ω j|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
    exact le_of_pow_le_pow_left₀ (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsq
  calc ‖chiangPred dom (fun s ↦ (f s).fn) i y0 η δ t ω‖
      ≤ ∑ j : Fin d, |chiangPred dom (fun s ↦ (f s).fn) i y0 η δ t ω j| := hle
    _ ≤ ∑ _ : Fin d, L :=
        Finset.sum_le_sum fun j _ ↦ abs_chiangPred_apply_le dom f hL i y0 η hδ0 hδr t ω j
    _ = (d : ℝ) * L := by simp [nsmul_eq_mul]

/-- Predictable (`F t`-measurable) adaptedness of the joint state `chiangState`. -/
lemma measurable_chiangState {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : ∀ t, Measurable (f t)) {i : ℕ → Ω → Fin d}
    (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t))
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) :
    Measurable[F t] (chiangState dom f i y0 η δ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
      have ih' := ih.mono (F.mono (Nat.le_succ t)) le_rfl
      have hy' := measurable_fst.comp ih'
      have hm := measurable_snd.comp ih'
      have hy := (dom.measurable_projShrunk (δ / dom.r)).comp (hy'.sub (hm.const_smul η))
      have hv := measurable_coordSlope_of (f t) (hf_meas t) hy (hi_adapt t) δ
      have hmi := measurable_coord_eval hm (hi_adapt t)
      have he : Measurable[F (t + 1)] (fun ω ↦ EuclideanSpace.single (i t ω) (1 : ℝ)) :=
        (measurable_of_finite fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ)).comp (hi_adapt t)
      have hgHat := hm.add (((hv.sub hmi).const_mul (d : ℝ)).smul he)
      have hmNext := hm.add ((hv.sub hmi).smul he)
      exact ((dom.measurable_projShrunk (δ / dom.r)).comp (hy'.sub (hgHat.const_smul η))).prodMk
        hmNext

/-- Predictable (`F t`-measurable) adaptedness of `chiangAux`. -/
lemma measurable_chiangAux {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : ∀ t, Measurable (f t)) {i : ℕ → Ω → Fin d}
    (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t))
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) :
    Measurable[F t] (chiangAux dom f i y0 η δ t) := by
  exact measurable_fst.comp (measurable_chiangState F dom hf_meas hi_adapt y0 η δ t)

/-- Predictable (`F t`-measurable) adaptedness of `chiangPred`. -/
lemma measurable_chiangPred {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : ∀ t, Measurable (f t)) {i : ℕ → Ω → Fin d}
    (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t))
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) :
    Measurable[F t] (chiangPred dom f i y0 η δ t) := by
  exact measurable_snd.comp (measurable_chiangState F dom hf_meas hi_adapt y0 η δ t)

/-- Predictable (`F t`-measurable) adaptedness of `chiangCenter`. -/
lemma measurable_chiangCenter {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : ∀ t, Measurable (f t)) {i : ℕ → Ω → Fin d}
    (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t))
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) :
    Measurable[F t] (chiangCenter dom f i y0 η δ t) := by
  exact (dom.measurable_projShrunk (δ / dom.r)).comp
    ((measurable_chiangAux F dom hf_meas hi_adapt y0 η δ t).sub
      ((measurable_chiangPred F dom hf_meas hi_adapt y0 η δ t).const_smul η))

/-- Adaptedness (`F (t + 1)`-measurability) of the played decision `chiangPlay`. -/
lemma measurable_chiangPlay {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : ∀ t, Measurable (f t)) {i : ℕ → Ω → Fin d}
    (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t))
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) :
    Measurable[F (t + 1)] (chiangPlay dom f i y0 η δ t) := by
  exact ((measurable_chiangCenter F dom hf_meas hi_adapt y0 η δ t).mono
    (F.mono (Nat.le_succ t)) le_rfl).add
    (((measurable_of_finite fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ)).comp
      (hi_adapt t)).const_smul δ)

/-- Adaptedness (`F (t + 1)`-measurability) of the gradient estimator `chiangGrad`. -/
lemma measurable_chiangGrad {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) (dom : BcoDomain d) {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : ∀ t, Measurable (f t)) {i : ℕ → Ω → Fin d}
    (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t))
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) :
    Measurable[F (t + 1)] (chiangGrad dom f i y0 η δ t) := by
  have hm := (measurable_chiangPred F dom hf_meas hi_adapt y0 η δ t).mono
    (F.mono (Nat.le_succ t)) le_rfl
  have hy := (measurable_chiangCenter F dom hf_meas hi_adapt y0 η δ t).mono
    (F.mono (Nat.le_succ t)) le_rfl
  have hv := measurable_coordSlope_of (f t) (hf_meas t) hy (hi_adapt t) δ
  have hmi := measurable_coord_eval hm (hi_adapt t)
  have he : Measurable[F (t + 1)] (fun ω ↦ EuclideanSpace.single (i t ω) (1 : ℝ)) :=
    (measurable_of_finite fun j : Fin d ↦ EuclideanSpace.single j (1 : ℝ)).comp (hi_adapt t)
  exact hm.add (((hv.sub hmi).const_mul (d : ℝ)).smul he)

end CoordinateAlgorithm

/-! ### Coordinate-Persistent History and Pointwise Residual Decomposition -/

section CoordinatePersistence

/-- Most recent round `s < t` at which coordinate `j` was sampled, or `none` if coordinate `j`
has not been sampled prior to round `t`. -/
def lastCoordHit {d : ℕ} (i : ℕ → Fin d) : ℕ → Fin d → Option ℕ
  | 0, _ => none
  | t + 1, j => if i t = j then some t else lastCoordHit i t j

@[simp] lemma lastCoordHit_zero {d : ℕ} (i : ℕ → Fin d) (j : Fin d) :
    lastCoordHit i 0 j = none := by rfl

@[simp] lemma lastCoordHit_succ {d : ℕ} (i : ℕ → Fin d) (t : ℕ) (j : Fin d) :
    lastCoordHit i (t + 1) j = if i t = j then some t else lastCoordHit i t j := by rfl

lemma lastCoordHit_lt {d : ℕ} {i : ℕ → Fin d} {t : ℕ} {j : Fin d} {s : ℕ}
    (h : lastCoordHit i t j = some s) : s < t := by
  induction t with
  | zero => simp at h
  | succ t ih =>
      rw [lastCoordHit_succ] at h
      split_ifs at h
      · cases h; exact Nat.lt_succ_self s
      · exact (ih h).trans (Nat.lt_succ_self t)

/-- Characterization of `lastCoordHit i t j = some s` as the greatest index `< t` hitting `j`. -/
lemma lastCoordHit_eq_some_iff {d : ℕ} (i : ℕ → Fin d) (t : ℕ) (j : Fin d) (s : ℕ) :
    lastCoordHit i t j = some s ↔ s < t ∧ i s = j ∧ ∀ u, s < u → u < t → i u ≠ j := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [lastCoordHit_succ]
      split_ifs with h
      · constructor
        · intro hs; cases hs
          exact ⟨Nat.lt_succ_self s, h,
            fun u hu1 hu2 ↦ absurd hu1 (not_lt.2 (Nat.lt_succ_iff.1 hu2))⟩
        · rintro ⟨hs1, _, hmax⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hs1 with hlt | rfl
          · exact absurd h (hmax t hlt (Nat.lt_succ_self t))
          · rfl
      · rw [ih]
        constructor
        · rintro ⟨hs1, hs2, hmax⟩
          refine ⟨hs1.trans (Nat.lt_succ_self t), hs2, fun u hu1 hu2 ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hu2 with hlt | rfl
          · exact hmax u hu1 hlt
          · exact h
        · rintro ⟨hs1, hs2, hmax⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hs1 with hlt | rfl
          · exact ⟨hlt, hs2, fun u hu1 hu2 ↦ hmax u hu1 (hu2.trans (Nat.lt_succ_self t))⟩
          · exact absurd hs2 h

/-- Characterization of `lastCoordHit i t j = none` as coordinate `j` never occurring before `t`. -/
lemma lastCoordHit_eq_none_iff {d : ℕ} (i : ℕ → Fin d) (t : ℕ) (j : Fin d) :
    lastCoordHit i t j = none ↔ ∀ s < t, i s ≠ j := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [lastCoordHit_succ]
      split_ifs with h
      · constructor
        · intro hn; simp at hn
        · intro hall; exact absurd h (hall t (Nat.lt_succ_self t))
      · rw [ih]
        refine ⟨fun hall s hs ↦ ?_, fun hall s hs ↦ hall s (hs.trans (Nat.lt_succ_self t))⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hlt | rfl
        · exact hall s hlt
        · exact h

/-- Most recent true gradient coordinate `(g s (y s)) j` at `lastCoordHit i t j`, or `0` when
coordinate `j` has not been sampled before round `t`. -/
def prevCoordGrad {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ → Fin d) (t : ℕ) (j : Fin d) : ℝ :=
  (lastCoordHit i t j).elim 0 fun s ↦ g s (y s) j

lemma prevCoordGrad_def {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ → Fin d) (t : ℕ) (j : Fin d) :
    prevCoordGrad g y i t j = (lastCoordHit i t j).elim 0 fun s ↦ g s (y s) j := by rfl

@[simp] lemma prevCoordGrad_zero {d : ℕ}
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ → Fin d) (j : Fin d) :
    prevCoordGrad g y i 0 j = 0 := by rfl

@[simp] lemma prevCoordGrad_succ {d : ℕ}
    (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ → Fin d) (t : ℕ) (j : Fin d) :
    prevCoordGrad g y i (t + 1) j =
      if i t = j then g t (y t) j else prevCoordGrad g y i t j := by
  simp only [prevCoordGrad, lastCoordHit_succ]
  split_ifs <;> rfl

/-- Squared gradient drift `(g_t(y_t)_{i_t} - prevCoordGrad_t(i_t))^2` along the sampled
coordinate since its most recent prior visit. -/
def hatD {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ → Fin d) (t : ℕ) : ℝ :=
  (g t (y t) (i t) - prevCoordGrad g y i t (i t)) ^ 2

lemma hatD_def {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ → Fin d) (t : ℕ) :
    hatD g y i t = (g t (y t) (i t) - prevCoordGrad g y i t (i t)) ^ 2 := by rfl

/-- Nonnegativity of `hatD`. -/
lemma hatD_nonneg {d : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (i : ℕ → Fin d) (t : ℕ) : 0 ≤ hatD g y i t := by
  exact sq_nonneg _

/-- Representation of `chiangPred` at coordinate `j` via `lastCoordHit`. -/
lemma chiangPred_apply_eq_lastCoordHit {Ω : Type*} {d : ℕ} (dom : BcoDomain d)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η δ : ℝ) (t : ℕ) (ω : Ω) (j : Fin d) :
    chiangPred dom f i y0 η δ t ω j =
      (lastCoordHit (fun s ↦ i s ω) t j).elim 0
        fun s ↦ coordSlope d (f s) (chiangCenter dom f i y0 η δ s ω) j δ := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [chiangPred_succ_apply, lastCoordHit_succ]
      by_cases h : i t ω = j
      · simp [h]
      · simp [h, Ne.symm h, ih]

/-- Smoothness approximation bound `|chiangPred_t(j) - prevCoordGrad_t(j)| ≤ β * δ / 2`. -/
lemma abs_chiangPred_sub_prevCoordGrad_le {Ω : Type*} {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    (t : ℕ) (ω : Ω) (j : Fin d) :
    |chiangPred dom (fun s ↦ (f s).fn) i y0 η δ t ω j -
        prevCoordGrad (fun s ↦ (f s).grad)
          (fun s ↦ chiangCenter dom (fun s ↦ (f s).fn) i y0 η δ s ω)
          (fun s ↦ i s ω) t j| ≤
      β * δ / 2 := by
  rw [chiangPred_apply_eq_lastCoordHit, prevCoordGrad_def]
  cases h : lastCoordHit (fun s ↦ i s ω) t j with
  | none => simp only [Option.elim_none, sub_zero, abs_zero]; positivity
  | some s =>
      simp only [Option.elim_some]
      exact abs_coordSlope_sub_grad_le dom (f s) hβ j hδ0 hδr
        (chiangCenter_mem_shrunkSet dom _ i y0 η δ s ω)

/-- Predictable (`F t`-measurable) adaptedness of `prevCoordGrad`. -/
lemma measurable_prevCoordGrad {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) {g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_meas : ∀ t, Measurable (g t)) {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hy_adapt : ∀ t, Measurable[F t] (y t)) {i : ℕ → Ω → Fin d}
    (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t)) (t : ℕ) (j : Fin d) :
    Measurable[F t] (fun ω ↦ prevCoordGrad g (fun s ↦ y s ω) (fun s ↦ i s ω) t j) := by
  induction t with
  | zero => simp [measurable_const]
  | succ t ih =>
      simp_rw [prevCoordGrad_succ]
      refine Measurable.ite ?_ ?_ ?_
      · exact (measurableSet_singleton j).preimage (hi_adapt t)
      · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
          ((hg_meas t).comp ((hy_adapt t).mono (F.mono (Nat.le_succ t)) le_rfl))
      · exact ih.mono (F.mono (Nat.le_succ t)) le_rfl

/-- Adaptedness (`F (t + 1)`-measurability) of `hatD`. -/
lemma measurable_hatD {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
    (F : Filtration ℕ mΩ) {g : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_meas : ∀ t, Measurable (g t)) {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hy_adapt : ∀ t, Measurable[F t] (y t)) {i : ℕ → Ω → Fin d}
    (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t)) (t : ℕ) :
    Measurable[F (t + 1)] (fun ω ↦ hatD g (fun s ↦ y s ω) (fun s ↦ i s ω) t) := by
  have hg1 := measurable_coord_eval
    ((hg_meas t).comp ((hy_adapt t).mono (F.mono (Nat.le_succ t)) le_rfl)) (hi_adapt t)
  have hprev : Measurable[F (t + 1)]
      (fun ω ↦ prevCoordGrad g (fun s ↦ y s ω) (fun s ↦ i s ω) t (i t ω)) := by
    have heq : (fun ω ↦ prevCoordGrad g (fun s ↦ y s ω) (fun s ↦ i s ω) t (i t ω)) =
        fun ω ↦ ∑ j : Fin d, if i t ω = j then
          prevCoordGrad g (fun s ↦ y s ω) (fun s ↦ i s ω) t j else 0 := by ext ω; simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_singleton j).preimage (hi_adapt t)
    · exact (measurable_prevCoordGrad F hg_meas hy_adapt hi_adapt t j).mono
        (F.mono (Nat.le_succ t)) le_rfl
  exact (hg1.sub hprev).pow_const 2

private lemma integrable_sq_real_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ : Measurable[mΩ] φ) {C : ℝ}
    (hbdd : ∀ ω, |φ ω| ≤ C) : Integrable (fun ω ↦ φ ω ^ 2) P :=
  Integrable.of_bound (hφ.pow_const 2).aestronglyMeasurable (C ^ 2)
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbdd ω) 2)

/-- Integrability of `hatD` under a probability measure for `L`-Lipschitz smooth convex losses. -/
lemma integrable_hatD {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (F : Filtration ℕ mΩ) {X : Set (EuclideanSpace ℝ (Fin d))}
    {L β : ℝ} (f : ℕ → SmoothConvexLoss X L β) (hL : 0 ≤ L)
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hy_meas : ∀ t, Measurable[F t] (y t))
    (hy_mem : ∀ t ω, y t ω ∈ X) {i : ℕ → Ω → Fin d}
    (hi_adapt : ∀ t, Measurable[F (t + 1)] (i t)) (t : ℕ) :
    Integrable (fun ω ↦ hatD (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t) P := by
  have hmeas : Measurable[mΩ]
      (fun ω ↦ (f t).grad (y t ω) (i t ω) -
        prevCoordGrad (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t (i t ω)) := by
    have hg1 := measurable_coord_eval
      ((f t).measurable_grad.comp ((hy_meas t).mono (F.le t) le_rfl))
      ((hi_adapt t).mono (F.le (t + 1)) le_rfl)
    have hprev : Measurable[mΩ]
        (fun ω ↦ prevCoordGrad (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t (i t ω)) :=
      by
        have heq : (fun ω ↦ prevCoordGrad (fun s ↦ (f s).grad) (fun s ↦ y s ω)
            (fun s ↦ i s ω) t (i t ω)) = fun ω ↦ ∑ j : Fin d, if i t ω = j then
            prevCoordGrad (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t j else 0 := by
          ext ω; simp
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite ?_ ?_ measurable_const
        · exact (measurableSet_singleton j).preimage ((hi_adapt t).mono (F.le (t + 1)) le_rfl)
        · exact (measurable_prevCoordGrad F (fun s ↦ (f s).measurable_grad) hy_meas hi_adapt t j
            ).mono (F.le t) le_rfl
    exact hg1.sub hprev
  refine integrable_sq_real_of_bound hmeas (C := 2 * L) fun ω ↦ ?_
  have h1 : |(f t).grad (y t ω) (i t ω)| ≤ L :=
    (PiLp.norm_apply_le _ _).trans ((f t).grad_norm_le _ (hy_mem t ω))
  have h2 : |prevCoordGrad (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t (i t ω)| ≤
      L := by
    rw [prevCoordGrad_def]
    cases hhit : lastCoordHit (fun s ↦ i s ω) t (i t ω) with
    | none => simpa using hL
    | some s => exact (PiLp.norm_apply_le _ _).trans ((f s).grad_norm_le _ (hy_mem s ω))
  linarith [abs_sub ((f t).grad (y t ω) (i t ω))
    (prevCoordGrad (fun s ↦ (f s).grad) (fun s ↦ y s ω) (fun s ↦ i s ω) t (i t ω))]

/-- Pointwise bound `‖chiangGrad_t - chiangPred_t‖^2 ≤ 3 d^2 hatD_t + (3/2) d^2 β^2 δ^2`. -/
lemma chiangGrad_sub_pred_sq_le_hatD {Ω : Type*} {d : ℕ} (dom : BcoDomain d) {L β : ℝ}
    (f : ℕ → SmoothConvexLoss dom.X L β) (hβ : 0 ≤ β) (i : ℕ → Ω → Fin d)
    (y0 : EuclideanSpace ℝ (Fin d)) (η : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ dom.r)
    (t : ℕ) (ω : Ω) :
    ‖chiangGrad dom (fun s ↦ (f s).fn) i y0 η δ t ω -
        chiangPred dom (fun s ↦ (f s).fn) i y0 η δ t ω‖ ^ 2 ≤
      3 * (d : ℝ) ^ 2 *
          hatD (fun s ↦ (f s).grad)
            (fun s ↦ chiangCenter dom (fun s ↦ (f s).fn) i y0 η δ s ω)
            (fun s ↦ i s ω) t +
        (3 / 2 : ℝ) * (d : ℝ) ^ 2 * β ^ 2 * δ ^ 2 := by
  let y := fun s ↦ chiangCenter dom (fun s ↦ (f s).fn) i y0 η δ s ω
  let m := chiangPred dom (fun s ↦ (f s).fn) i y0 η δ t ω
  let j := i t ω
  let a : ℝ := (f t).grad (y t) j -
    prevCoordGrad (fun s ↦ (f s).grad) y (fun s ↦ i s ω) t j
  let b : ℝ := coordSlope d (f t).fn (y t) j δ - (f t).grad (y t) j
  let c : ℝ := prevCoordGrad (fun s ↦ (f s).grad) y (fun s ↦ i s ω) t j - m j
  have hdec : coordSlope d (f t).fn (y t) j δ - m j = a + b + c := by dsimp [a, b, c]; ring
  have hsq3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hb : |b| ≤ β * δ / 2 :=
    abs_coordSlope_sub_grad_le dom (f t) hβ j hδ0 hδr
      (chiangCenter_mem_shrunkSet dom _ i y0 η δ t ω)
  have hc : |c| ≤ β * δ / 2 := by
    rw [show |c| = |m j - prevCoordGrad (fun s ↦ (f s).grad) y (fun s ↦ i s ω) t j|
      from abs_sub_comm _ _]
    exact abs_chiangPred_sub_prevCoordGrad_le dom f hβ i y0 η hδ0 hδr t ω j
  have hb2 : b ^ 2 ≤ (β * δ / 2) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hc2 : c ^ 2 ≤ (β * δ / 2) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  have hdiff : (coordSlope d (f t).fn (y t) j δ - m j) ^ 2 ≤
      3 * hatD (fun s ↦ (f s).grad) y (fun s ↦ i s ω) t + (3 / 2 : ℝ) * β ^ 2 * δ ^ 2 := by
    rw [hdec]
    have ha2 : a ^ 2 = hatD (fun s ↦ (f s).grad) y (fun s ↦ i s ω) t := by rfl
    nlinarith [show (3 : ℝ) * ((β * δ / 2) ^ 2 + (β * δ / 2) ^ 2) =
      (3 / 2 : ℝ) * β ^ 2 * δ ^ 2 by ring]
  rw [norm_sq_chiangGrad_sub_pred]
  nlinarith [sq_nonneg (d : ℝ)]

end CoordinatePersistence

end Papers.arxiv_2605_22191

end
