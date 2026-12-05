module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cotrina, Raúl Fierro, Rubén López,
   "Sequential Stability of the Value Function and the Solution Mapping in Berge's Maximum
   Theorem via Variational Convergence", arXiv:2608.25789, https://arxiv.org/abs/2608.25789.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_25789/README.md.
-/

public import Papers.arxiv_2608_25789.MainStability
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Stability of Finite-Horizon Dynamic Programming Models

Formalization of the finite-horizon discrete-time discounted dynamic programming model with horizon
$T \in \mathbb{N}$ ($1 \le T$ where path-chaining seam projections require an initial step),
discount rate $\beta \in (0, 1]$, real-valued return function $v : X \times X \to \mathbb{R}$, and
feasibility multifunction $\Gamma : X \rightrightarrows X$ (instantiated in particular on Euclidean
spaces $\mathbb{R}^m$).

## Main declarations

- `Papers.arxiv_2608_25789.dpIter`: iterated composition $\Gamma^{(j+1)}$ of $\Gamma$ for
  $j \in \mathbb{N}$ (corresponding to $1$-based indices $1, \dots, T$).
- `Papers.arxiv_2608_25789.dpState`, `Papers.arxiv_2608_25789.dpFeasible`,
  `Papers.arxiv_2608_25789.dpFeasible_subset_pi_dpIter`: trajectory state indexing, path feasible
  multifunction $\Phi_\Gamma : X \to \mathcal{P}(\mathrm{Fin}\,T \to X)$ enforcing
  $y_{j+1} \in \Gamma(y_j)$ with $y_0 = y$, and inclusion into
  $\prod_{j=0}^{T-1} \Gamma^{(j+1)}(y)$.
- `Papers.arxiv_2608_25789.dpObjective`, `Papers.arxiv_2608_25789.dpValue`,
  `Papers.arxiv_2608_25789.dpSolution`, `Papers.arxiv_2608_25789.dp_berge_remark`: discounted
  total return $f(x, y) = \sum_{j=0}^{T-1} \beta^j v(y_j, y_{j+1})$, value function $\mu$,
  optimal-trajectory multifunction $\Lambda$, and classical Berge continuity and single-valuedness
  consequences.
- `Papers.arxiv_2608_25789.dpProdMap`, `Papers.arxiv_2608_25789.dpTheta`: product multifunction
  $\Gamma^T$ and seam subspace $\Theta$ linking adjacent steps.
- `Papers.arxiv_2608_25789.prop_phi_gamma_a`–`Papers.arxiv_2608_25789.prop_phi_gamma_f`,
  `Papers.arxiv_2608_25789.isContinuousMap_dpFeasible`: variational convergence, boundedness, and
  eventual nonempty-valuedness properties of $\{\Phi_{\Gamma_k}\}$.
- `Papers.arxiv_2608_25789.theorem_d1_a`, `Papers.arxiv_2608_25789.theorem_d1_b`: sequential
  stability of value functions and optimal trajectories under continuous convergence
  $v^k \xrightarrow{c} v$ and $\Gamma_k \xrightarrow{c} \Gamma$.
- `Papers.arxiv_2608_25789.theorem_dd_a`, `Papers.arxiv_2608_25789.theorem_dd_b`: sequential
  stability under graphical convergence of path constraints via the seam subspace $\Theta$.
- `Papers.arxiv_2608_25789.dp_witness_two_period`: concrete two-period dynamic programming
  witness on $\mathbb{R}$ verifying joint satisfiability of all hypotheses and conclusions.

## Source correspondence

- `ArXiv.tex`, Section 4.2 (lines 1202–1345):
  - Equation `(10)` (`\label{eq:model-dpm}`, lines 1210–1248): `dpState`, `dpFeasible`,
    `dpObjective`, `dpValue`, `dpSolution`. Note: `dpObjective` sums
    $\beta^j v(y_j, y_{j+1})$ over $j = 0, \dots, T - 1$ for $x = (y_1, \dots, y_T)$ with
    $y_0 = y$, matching equation `(10)` and the definitions of $\Lambda$ and $\Lambda^k$ on lines
    1247 and 1269 and avoiding the out-of-range upper index $T$ written in the split sums on lines
    1238 and 1274.
  - Remark (lines 1250–1252): `dp_berge_remark`, `isContinuousMap_dpFeasible`.
  - Line 1279: `dpFeasible_subset_pi_dpIter` (and `dpFeasible_mem_dpIter`).
  - Proposition 4.1 (`\label{prop:propertie-phi-gamma}`, lines 1281–1290):
    `prop_phi_gamma_a`–`prop_phi_gamma_f`.
  - Theorem 4.2 (`\label{d1}`, lines 1310–1321): `theorem_d1_a`, `theorem_d1_b`.
  - Theorem 4.3 (`\label{dd}`, lines 1330–1341): `theorem_dd_a`, `theorem_dd_b`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_25789

open Filter Set Topology
open scoped Topology

section DPSetup

variable {X : Type*}

/-- Iterated composition of a multifunction $\Gamma : X \rightrightarrows X$:
`dpIter Γ 0 y = Γ y` (representing $\Gamma^{(1)}$) and
`dpIter Γ (j + 1) y = ⋃ z ∈ dpIter Γ j y, Γ z` (representing $\Gamma^{(j+2)}$). -/
def dpIter (Γ : X → Set X) : ℕ → X → Set X
  | 0 => Γ
  | j + 1 => fun y ↦ ⋃ z ∈ dpIter Γ j y, Γ z

@[simp]
lemma dpIter_zero (Γ : X → Set X) : dpIter Γ 0 = Γ := rfl

lemma dpIter_succ (Γ : X → Set X) (j : ℕ) (y : X) :
    dpIter Γ (j + 1) y = ⋃ z ∈ dpIter Γ j y, Γ z := rfl

@[simp, grind =]
lemma mem_dpIter_succ_iff {Γ : X → Set X} {j : ℕ} {y w : X} :
    w ∈ dpIter Γ (j + 1) y ↔ ∃ z ∈ dpIter Γ j y, w ∈ Γ z := by
  simp [dpIter]

/-- State at step `j : Fin (T + 1)` along a trajectory `x : Fin T → X` starting from `y₀ = y`:
`dpState y x 0 = y` and `dpState y x (j + 1) = x j`. -/
def dpState {T : ℕ} (y : X) (x : Fin T → X) (j : Fin (T + 1)) : X :=
  Fin.cases y x j

@[simp]
lemma dpState_zero {T : ℕ} (y : X) (x : Fin T → X) : dpState y x 0 = y := rfl

@[simp]
lemma dpState_succ {T : ℕ} (y : X) (x : Fin T → X) (j : Fin T) :
    dpState y x j.succ = x j := rfl

/-- Continuity of the trajectory state projection `(y, x) ↦ dpState y x j` at each step `j`. -/
theorem continuous_dpState [TopologicalSpace X] {T : ℕ} (j : Fin (T + 1)) :
    Continuous (fun p : X × (Fin T → X) ↦ dpState p.1 p.2 j) := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · exact continuous_fst
  · exact (continuous_apply i).comp continuous_snd

/-- Feasible trajectory multifunction $\Phi_\Gamma(y) \subseteq X^T$:
all `x = (y₁, …, y_T)` satisfying `y_{j+1} ∈ Γ(y_j)` for `j = 0, …, T - 1` with `y₀ = y`. -/
def dpFeasible {T : ℕ} (Γ : X → Set X) (y : X) : Set (Fin T → X) :=
  {x | ∀ j : Fin T, dpState y x j.succ ∈ Γ (dpState y x j.castSucc)}

lemma dpFeasible_def {T : ℕ} (Γ : X → Set X) (y : X) :
    dpFeasible Γ y = {x | ∀ j : Fin T, dpState y x j.succ ∈ Γ (dpState y x j.castSucc)} :=
  rfl

@[simp, grind =]
lemma mem_dpFeasible_iff {T : ℕ} {Γ : X → Set X} {y : X} {x : Fin T → X} :
    x ∈ dpFeasible Γ y ↔ ∀ j : Fin T, x j ∈ Γ (dpState y x j.castSucc) :=
  Iff.rfl

/-- Coordinatewise iterate membership along a feasible trajectory: for every
$x \in \Phi_\Gamma(y)$ and $j \in \mathrm{Fin}\,T$, $x_j \in \Gamma^{(j+1)}(y)$. -/
theorem dpFeasible_mem_dpIter {T : ℕ} {Γ : X → Set X} {y : X} {x : Fin T → X}
    (hx : x ∈ dpFeasible Γ y) (j : Fin T) :
    x j ∈ dpIter Γ j.1 y := by
  rcases j with ⟨n, hn⟩
  induction n with
  | zero =>
    simpa [dpIter, dpState] using hx ⟨0, hn⟩
  | succ m ih =>
    have hm_lt : m < T := Nat.lt_of_succ_lt hn
    have hstep := hx ⟨m + 1, hn⟩
    have hprev : dpState y x ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ = x ⟨m, hm_lt⟩ := rfl
    have hcast : (⟨m + 1, hn⟩ : Fin T).castSucc = ⟨m + 1, Nat.succ_lt_succ hm_lt⟩ := rfl
    rw [hcast, hprev] at hstep
    exact mem_dpIter_succ_iff.mpr ⟨x ⟨m, hm_lt⟩, ih hm_lt, hstep⟩

/-- Every feasible trajectory starting from $y$ lies in the Cartesian product
$\prod_{j=0}^{T-1} \Gamma^{(j+1)}(y)$ of iterated compositions of $\Gamma$. -/
theorem dpFeasible_subset_pi_dpIter {T : ℕ} {Γ : X → Set X} {y : X} :
    dpFeasible (T := T) Γ y ⊆ Set.pi Set.univ (fun j : Fin T ↦ dpIter Γ j.1 y) :=
  fun _ hx j _ ↦ dpFeasible_mem_dpIter hx j

/-- Discounted objective function $f(x, y) = \sum_{j=0}^{T-1} \beta^j v(y_j, y_{j+1})$
for a real-valued return function $v : X \times X \to \mathbb{R}$. -/
noncomputable def dpObjective {T : ℕ} (β : ℝ) (v : X → X → ℝ)
    (x : Fin T → X) (y : X) : EReal :=
  ((∑ j : Fin T, β ^ j.1 * v (dpState y x j.castSucc) (x j) : ℝ) : EReal)

lemma dpObjective_def {T : ℕ} (β : ℝ) (v : X → X → ℝ) (x : Fin T → X) (y : X) :
    dpObjective β v x y =
      ((∑ j : Fin T, β ^ j.1 * v (dpState y x j.castSucc) (x j) : ℝ) : EReal) :=
  rfl

/-- Value function $\mu(y) = \sup_{x \in \Phi_\Gamma(y)} f(x, y)$. -/
noncomputable def dpValue (T : ℕ) (β : ℝ) (v : X → X → ℝ) (Γ : X → Set X) (y : X) : EReal :=
  valueFn (dpObjective (T := T) β v) (dpFeasible (T := T) Γ) y

lemma dpValue_def (T : ℕ) (β : ℝ) (v : X → X → ℝ) (Γ : X → Set X) (y : X) :
    dpValue T β v Γ y = valueFn (dpObjective (T := T) β v) (dpFeasible (T := T) Γ) y := rfl

/-- Optimal trajectory multifunction $\Lambda(y) = \arg\max_{x \in \Phi_\Gamma(y)} f(x, y)$. -/
noncomputable def dpSolution (T : ℕ) (β : ℝ) (v : X → X → ℝ) (Γ : X → Set X) (y : X) :
    Set (Fin T → X) :=
  solMap (dpObjective (T := T) β v) (dpFeasible (T := T) Γ) y

lemma dpSolution_def (T : ℕ) (β : ℝ) (v : X → X → ℝ) (Γ : X → Set X) (y : X) :
    dpSolution T β v Γ y = solMap (dpObjective (T := T) β v) (dpFeasible (T := T) Γ) y := rfl

/-- Classical Berge maximum theorem and single-valuedness consequences for the finite-horizon
dynamic programming model: if $v$ is continuous and $\Phi_\Gamma$ is nonempty-valued,
compact-valued, and $K$-continuous, then $\mu$ is continuous and $\Lambda$ is nonempty-valued,
compact-valued, and upper hemicontinuous; moreover, if $\Gamma$ is single-valued, then both
$\Phi_\Gamma$ and $\Lambda$ are single-valued. -/
theorem dp_berge_remark [TopologicalSpace X] {T : ℕ} {β : ℝ} {v : X → X → ℝ}
    {Γ : X → Set X} :
    (Continuous (fun p : X × X ↦ v p.1 p.2) →
      IsNonemptyValued (dpFeasible (T := T) Γ) →
      IsCompactValued (dpFeasible (T := T) Γ) →
      IsKContinuousMap (dpFeasible (T := T) Γ) →
      Continuous (dpValue T β v Γ) ∧
        IsNonemptyValued (dpSolution T β v Γ) ∧
        IsCompactValued (dpSolution T β v Γ) ∧
        UpperHemicontinuous (dpSolution T β v Γ)) ∧
    ((∀ z : X, ∃! w : X, w ∈ Γ z) →
      ∀ y : X, (∃! x : Fin T → X, x ∈ dpFeasible (T := T) Γ y) ∧
        (∃! x : Fin T → X, x ∈ dpSolution T β v Γ y)) := by
  refine ⟨fun hv hne hcomp hkcont ↦ ?_, fun hsingle y ↦ ?_⟩
  · have hterm : ∀ j : Fin T, Continuous (fun p : (Fin T → X) × X ↦
        β ^ j.1 * v (dpState p.2 p.1 j.castSucc) (p.1 j)) := fun j ↦
      continuous_const.mul (hv.comp
        (((continuous_dpState j.castSucc).comp (continuous_snd.prodMk continuous_fst)).prodMk
          ((continuous_apply j).comp continuous_fst)))
    have hu : Continuous (fun p : (Fin T → X) × X ↦
        ∑ j : Fin T, β ^ j.1 * v (dpState p.2 p.1 j.castSucc) (p.1 j)) := by
      refine continuous_iff_continuousAt.mpr fun p ↦ ?_
      change Tendsto _ _ _
      induction (Finset.univ : Finset (Fin T)) using Finset.induction_on with
      | empty => simp
      | @insert j s hjs ih =>
        simpa only [Finset.sum_insert hjs] using (hterm j).continuousAt.tendsto.add ih
    exact prop_berge_c hu hne hcomp hkcont
  · classical
    let g : X → X := fun z ↦ (hsingle z).choose
    have hg_mem : ∀ z : X, g z ∈ Γ z := fun z ↦ (hsingle z).choose_spec.1
    let x₀ : Fin T → X := fun j ↦ g^[j.1 + 1] y
    have hx₀_step : ∀ j : Fin T, x₀ j = g (dpState y x₀ j.castSucc) := fun ⟨n, hn⟩ ↦ by
      cases n with
      | zero => simp [x₀, dpState]
      | succ m =>
        have hcast : (⟨m + 1, hn⟩ : Fin T).castSucc =
            (⟨m, Nat.lt_of_succ_lt hn⟩ : Fin T).succ := rfl
        rw [hcast, dpState_succ]
        exact Function.iterate_succ_apply' g (m + 1) y
    have hx₀_feas : x₀ ∈ dpFeasible (T := T) Γ y := fun j ↦ by
      rw [dpState_succ, hx₀_step j]
      exact hg_mem _
    have hx₀_uniq : ∀ x : Fin T → X, x ∈ dpFeasible (T := T) Γ y → x = x₀ := fun x hx ↦ by
      funext ⟨n, hn⟩
      induction n with
      | zero => exact (hsingle y).unique (hx ⟨0, hn⟩) (hx₀_feas ⟨0, hn⟩)
      | succ m ih =>
        have hm_lt : m < T := Nat.lt_of_succ_lt hn
        have hcast : (⟨m + 1, hn⟩ : Fin T).castSucc = (⟨m, hm_lt⟩ : Fin T).succ := rfl
        have hstate : dpState y x (⟨m + 1, hn⟩ : Fin T).castSucc =
            dpState y x₀ (⟨m + 1, hn⟩ : Fin T).castSucc := by
          rw [hcast, dpState_succ, dpState_succ, ih hm_lt]
        have hx_m : x ⟨m + 1, hn⟩ ∈ Γ (dpState y x₀ (⟨m + 1, hn⟩ : Fin T).castSucc) :=
          hstate ▸ hx ⟨m + 1, hn⟩
        exact (hsingle _).unique hx_m (hx₀_feas ⟨m + 1, hn⟩)
    have hfeas_eq : dpFeasible (T := T) Γ y = {x₀} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀_feas, hx₀_uniq⟩
    have hx₀_sol : x₀ ∈ dpSolution T β v Γ y := by
      rw [dpSolution_def, mem_solMap_iff, valueFn_def, hfeas_eq]
      exact ⟨mem_singleton x₀, by simp⟩
    refine ⟨⟨x₀, hx₀_feas, hx₀_uniq⟩, ⟨x₀, hx₀_sol, fun x hx ↦ hx₀_uniq x hx.1⟩⟩

/-- Product multifunction $\Gamma^T : X^T \rightrightarrows X^T$, sending
$(u_0, \dots, u_{T-1})$ to $\prod_{j=0}^{T-1} \Gamma(u_j)$. -/
def dpProdMap {T : ℕ} (Γ : X → Set X) (u : Fin T → X) : Set (Fin T → X) :=
  {w | ∀ j : Fin T, w j ∈ Γ (u j)}

lemma dpProdMap_def {T : ℕ} (Γ : X → Set X) (u : Fin T → X) :
    dpProdMap Γ u = {w | ∀ j : Fin T, w j ∈ Γ (u j)} := rfl

@[simp, grind =]
lemma mem_dpProdMap_iff {T : ℕ} {Γ : X → Set X} {u w : Fin T → X} :
    w ∈ dpProdMap Γ u ↔ ∀ j : Fin T, w j ∈ Γ (u j) := Iff.rfl

/-- Seam diagonal set $\Theta_T \subseteq (X^T) \times (X^T)$ capturing the path-chaining
condition $u_{j+1} = w_j$ for all $j < T - 1$ (equivalently
$\Theta = X \times \{(z, z) \mid z \in X^{T-1}\} \times X$). -/
def dpTheta (T : ℕ) (X : Type*) : Set ((Fin T → X) × (Fin T → X)) :=
  {p | ∀ j : ℕ, (hj : j + 1 < T) → p.1 ⟨j + 1, hj⟩ = p.2 ⟨j, Nat.lt_of_succ_lt hj⟩}

lemma dpTheta_def (T : ℕ) (X : Type*) :
    dpTheta T X =
      {p | ∀ j : ℕ, (hj : j + 1 < T) → p.1 ⟨j + 1, hj⟩ = p.2 ⟨j, Nat.lt_of_succ_lt hj⟩} :=
  rfl

@[simp, grind =]
lemma mem_dpTheta_iff {T : ℕ} {p : (Fin T → X) × (Fin T → X)} :
    p ∈ dpTheta T X ↔
      ∀ j : ℕ, (hj : j + 1 < T) → p.1 ⟨j + 1, hj⟩ = p.2 ⟨j, Nat.lt_of_succ_lt hj⟩ :=
  Iff.rfl

/-- Characterization of `graphMap (dpFeasible Γ)` via `graphMap (dpProdMap Γ) ∩ dpTheta T X`. -/
theorem mem_graphMap_dpFeasible_iff_dpProdMap {T : ℕ} {Γ : X → Set X}
    {y : X} {x : Fin T → X} :
    (y, x) ∈ graphMap (dpFeasible Γ) ↔
      (dpState y x ∘ Fin.castSucc, x) ∈ graphMap (dpProdMap Γ) ∩ dpTheta T X := by
  simp only [mem_graphMap_iff, mem_dpFeasible_iff, mem_inter_iff, mem_dpProdMap_iff,
    mem_dpTheta_iff, Function.comp_apply]
  constructor
  · intro hx
    refine ⟨hx, fun j hj ↦ ?_⟩
    have h1 : (⟨j + 1, hj⟩ : Fin T).castSucc = (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin T).succ := rfl
    rw [h1, dpState_succ]
  · intro ⟨hprod, _⟩
    exact hprod

private lemma mem_dpTheta_of_graphMap_dpFeasible {T : ℕ} {Γ : X → Set X}
    {u w : Fin T → X} (hmem : (u, w) ∈ graphMap (dpProdMap Γ) ∩ dpTheta T X) :
    ∀ hT : 1 ≤ T,
      w ∈ dpFeasible Γ (u ⟨0, hT⟩) := fun hT j ↦ by
  rcases j with ⟨k, hk⟩
  cases k with
  | zero =>
    simpa [dpState] using hmem.1 ⟨0, hk⟩
  | succ m =>
    have hseam := hmem.2 m hk
    have hcast : (⟨m + 1, hk⟩ : Fin T).castSucc =
        (⟨m, Nat.lt_of_succ_lt hk⟩ : Fin T).succ := rfl
    rw [hcast, dpState_succ]
    change w ⟨m + 1, hk⟩ ∈ Γ (w ⟨m, Nat.lt_of_succ_lt hk⟩)
    have hseam' : u ⟨m + 1, hk⟩ = w ⟨m, Nat.lt_of_succ_lt hk⟩ := hseam
    rw [← hseam']
    exact hmem.1 ⟨m + 1, hk⟩

end DPSetup

section DPProps

variable {X : Type*}

/-- Continuous convergence of the return functions $v^k \xrightarrow{c} v$ implies continuous
convergence of the discounted finite-horizon objective $f^k \xrightarrow{c} f$. -/
theorem tendstoCont_dpObjective [TopologicalSpace X] {T : ℕ} (β : ℝ)
    {vk : ℕ → X → X → ℝ} {v : X → X → ℝ}
    (hv : TendstoCont (fun k (p : X × X) ↦ (vk k p.1 p.2 : EReal))
      (fun p : X × X ↦ (v p.1 p.2 : EReal))) :
    TendstoCont (fun k (p : (Fin T → X) × X) ↦ dpObjective β (vk k) p.1 p.2)
      (fun p : (Fin T → X) × X ↦ dpObjective β v p.1 p.2) := by
  rintro ⟨x, y⟩ pk hpk
  refine EReal.tendsto_coe.mpr ?_
  dsimp [dpObjective]
  have hterm : ∀ j : Fin T, Tendsto
      (fun k ↦ β ^ j.1 * vk k (dpState (pk k).2 (pk k).1 j.castSucc) ((pk k).1 j))
      atTop (𝓝 (β ^ j.1 * v (dpState y x j.castSucc) (x j))) := fun j ↦ by
    refine Tendsto.const_mul (β ^ j.1) ?_
    have h1 : Tendsto (fun k ↦ dpState (pk k).2 (pk k).1 j.castSucc) atTop
        (𝓝 (dpState y x j.castSucc)) :=
      (continuous_dpState j.castSucc).continuousAt.tendsto.comp
        ((continuous_snd.prodMk continuous_fst).continuousAt.tendsto.comp hpk)
    have h2 : Tendsto (fun k ↦ (pk k).1 j) atTop (𝓝 (x j)) :=
      (continuous_apply j).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hpk)
    exact EReal.tendsto_coe.mp (hv (dpState y x j.castSucc, x j)
      (fun k ↦ (dpState (pk k).2 (pk k).1 j.castSucc, (pk k).1 j)) (h1.prodMk_nhds h2))
  induction (Finset.univ : Finset (Fin T)) using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    simpa only [Finset.sum_insert hjs] using (hterm j).add ih

/-- Continuous convergence of the step constraints $\Gamma_k \xrightarrow{c} \Gamma$ implies
continuous convergence of the feasible trajectory multifunctions
$\Phi_{\Gamma_k} \xrightarrow{c} \Phi_\Gamma$. -/
theorem prop_phi_gamma_a [TopologicalSpace X] [FirstCountableTopology X] {T : ℕ}
    {Γk : ℕ → X → Set X} {Γ : X → Set X}
    (hΓ : TendstoContMap Γk Γ) :
    TendstoContMap (fun k ↦ dpFeasible (T := T) (Γk k)) (dpFeasible (T := T) Γ) := by
  rw [tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset]
  refine ⟨fun y x hx yk hyk ↦ ?_, fun y x hx ↦ ?_⟩
  · have hstep : ∀ n : ℕ, n ≤ T →
        ∃ xseq : (i : Fin T) → ℕ → X,
          (∀ i : Fin T, i.1 < n → Tendsto (xseq i) atTop (𝓝 (x i))) ∧
          (∀ i : Fin T, i.1 < n → ∀ᶠ k in atTop,
            xseq i k ∈ Γk k (dpState (yk k) (fun m ↦ xseq m k) i.castSucc)) := by
      intro n
      induction n with
      | zero =>
        intro _
        exact ⟨fun i _ ↦ x i, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi),
          fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
      | succ n ih =>
        intro hnT
        obtain ⟨prev, hprev_t, hprev_mem⟩ := ih (Nat.le_of_succ_le hnT)
        let nFin : Fin T := ⟨n, hnT⟩
        let prevState : ℕ → X := fun k ↦ dpState (yk k) (fun m ↦ prev m k) nFin.castSucc
        have hprevState_t : Tendsto prevState atTop (𝓝 (dpState y x nFin.castSucc)) := by
          cases n with
          | zero => exact hyk
          | succ m =>
            have hm_lt : m < T := Nat.lt_of_succ_lt hnT
            have hcast : (⟨m + 1, hnT⟩ : Fin T).castSucc = (⟨m, hm_lt⟩ : Fin T).succ := rfl
            have hcast_eq : prevState = fun k ↦ prev ⟨m, hm_lt⟩ k := funext fun k ↦ by
              dsimp [prevState]; rw [hcast, dpState_succ]
            rw [hcast_eq]
            exact hprev_t ⟨m, hm_lt⟩ (Nat.lt_succ_self m)
        have hx_in : x nFin ∈ Γ (dpState y x nFin.castSucc) := hx nFin
        have hclim := (tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp hΓ).1
          (dpState y x nFin.castSucc) hx_in prevState hprevState_t
        obtain ⟨wn, hwn_t, hwn_mem⟩ :=
          TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hclim
        let next : Fin T → ℕ → X := fun i k ↦ if i.1 = n then wn k else prev i k
        refine ⟨next, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · by_cases hin : i.1 = n
          · have hieq : i = nFin := Fin.ext hin
            subst hieq
            have heq : next nFin = wn := funext fun k ↦ ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
            rw [heq]; exact hwn_t
          · have heq : next i = prev i := funext fun k ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hin)
            rw [heq]; exact hprev_t i (by omega)
        · have hstate_eq : ∀ j : Fin T, j.1 < n + 1 →
              (fun k ↦ dpState (yk k) (fun m ↦ next m k) j.castSucc) =
                fun k ↦ dpState (yk k) (fun m ↦ prev m k) j.castSucc := fun j hj ↦ by
            funext k
            rcases j with ⟨jv, hjv⟩
            cases jv with
            | zero => rfl
            | succ m =>
              have hcast : (⟨m + 1, hjv⟩ : Fin T).castSucc =
                  (⟨m, Nat.lt_of_succ_lt hjv⟩ : Fin T).succ := rfl
              rw [hcast, dpState_succ, dpState_succ]
              dsimp [next]
              exact ite_eq_right_iff.mpr (fun h ↦ by simp at hj; omega)
          by_cases hin : i.1 = n
          · have hieq : i = nFin := Fin.ext hin
            subst hieq
            have hnext_eq : next nFin = wn :=
              funext fun k ↦ ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
            rw [hnext_eq]
            have hs := hstate_eq nFin hi
            filter_upwards [hwn_mem] with k hk
            rwa [congrFun hs k]
          · have hnext_eq : next i = prev i :=
              funext fun k ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hin)
            rw [hnext_eq]
            have hs := hstate_eq i hi
            filter_upwards [hprev_mem i (by omega)] with k hk
            rwa [congrFun hs k]
    obtain ⟨xseq, hxseq_t, hxseq_mem⟩ := hstep T le_rfl
    let xk : ℕ → Fin T → X := fun k i ↦ xseq i k
    have hxk_t : Tendsto xk atTop (𝓝 x) :=
      tendsto_pi_nhds.mpr fun i ↦ hxseq_t i i.2
    have hev : ∀ᶠ k in atTop, xk k ∈ dpFeasible (Γk k) (yk k) := by
      have hall : ∀ᶠ k in atTop, ∀ i : Fin T,
          xseq i k ∈ Γk k (dpState (yk k) (fun m ↦ xseq m k) i.castSucc) :=
        eventually_all.mpr fun i ↦ hxseq_mem i i.2
      exact hall
    exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr ⟨xk, hxk_t, hev⟩
  · obtain ⟨φ, yk, xj, hφ, hyk, hxj, hmem⟩ := mem_gLimsup_iff_exists_subseq.mp hx
    intro i
    have hsup := (tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp hΓ).2
      (dpState y x i.castSucc)
    have hstate_t : Tendsto (fun j ↦ dpState (yk j) (xj j) i.castSucc) atTop
        (𝓝 (dpState y x i.castSucc)) :=
      (continuous_dpState i.castSucc).continuousAt.tendsto.comp (hyk.prodMk_nhds hxj)
    have hxj_t : Tendsto (fun j ↦ xj j i) atTop (𝓝 (x i)) :=
      (tendsto_pi_nhds.mp hxj) i
    exact hsup (mem_gLimsup_iff_exists_subseq.mpr
      ⟨φ, fun j ↦ dpState (yk j) (xj j) i.castSucc, fun j ↦ xj j i, hφ, hstate_t, hxj_t,
        fun j ↦ hmem j i⟩)

/-- Sequential continuity of the step multifunction $\Gamma$ implies sequential continuity of the
feasible trajectory multifunction $\Phi_\Gamma$. -/
theorem isContinuousMap_dpFeasible [TopologicalSpace X] [FirstCountableTopology X] {T : ℕ}
    {Γ : X → Set X} (hΓ : IsContinuousMap Γ) :
    IsContinuousMap (dpFeasible (T := T) Γ) :=
  isContinuousMap_iff_tendstoContMap_const.mpr
    (prop_phi_gamma_a (isContinuousMap_iff_tendstoContMap_const.mp hΓ))

/-- Outer graphical limit inclusion $g\text{-}\limsup_k \Gamma_k \subseteq \Gamma$ implies
$g\text{-}\limsup_k \Phi_{\Gamma_k} \subseteq \Phi_\Gamma$. -/
theorem prop_phi_gamma_b [TopologicalSpace X] [FirstCountableTopology X] {T : ℕ}
    {Γk : ℕ → X → Set X} {Γ : X → Set X}
    (hΓ : ∀ y : X, gLimsup Γk y ⊆ Γ y) :
    ∀ y : X, gLimsup (fun k ↦ dpFeasible (T := T) (Γk k)) y ⊆ dpFeasible (T := T) Γ y := by
  intro y x hx i
  obtain ⟨φ, yk, xj, hφ, hyk, hxj, hmem⟩ := mem_gLimsup_iff_exists_subseq.mp hx
  have hstate_t : Tendsto (fun j ↦ dpState (yk j) (xj j) i.castSucc) atTop
      (𝓝 (dpState y x i.castSucc)) :=
    (continuous_dpState i.castSucc).continuousAt.tendsto.comp (hyk.prodMk_nhds hxj)
  have hxj_t : Tendsto (fun j ↦ xj j i) atTop (𝓝 (x i)) :=
    (tendsto_pi_nhds.mp hxj) i
  exact hΓ (dpState y x i.castSucc) (mem_gLimsup_iff_exists_subseq.mpr
    ⟨φ, fun j ↦ dpState (yk j) (xj j) i.castSucc, fun j ↦ xj j i, hφ, hstate_t, hxj_t,
      fun j ↦ hmem j i⟩)

/-- Inner graphical limit inclusion $\Phi_\Gamma \subseteq g\text{-}\liminf_k \Phi_{\Gamma_k}$ for
$1 \le T$ when
$\mathrm{gph}(\Gamma^T) \cap \Theta_T \subseteq \liminf_k (\mathrm{gph}(\Gamma_k^T) \cap \Theta_T)$.
-/
theorem prop_phi_gamma_c [TopologicalSpace X] [FirstCountableTopology X] {T : ℕ} (hT : 1 ≤ T)
    {Γk : ℕ → X → Set X} {Γ : X → Set X}
    (hΓ : graphMap (dpProdMap (T := T) Γ) ∩ dpTheta T X ⊆
      TopologicalSpace.seqSetLiminf (fun k ↦ graphMap (dpProdMap (T := T) (Γk k)) ∩ dpTheta T X)) :
    ∀ y : X, dpFeasible (T := T) Γ y ⊆ gLiminf (fun k ↦ dpFeasible (T := T) (Γk k)) y := by
  intro y x hx
  have hmem : (dpState y x ∘ Fin.castSucc, x) ∈
      graphMap (dpProdMap (T := T) Γ) ∩ dpTheta T X :=
    (mem_graphMap_dpFeasible_iff_dpProdMap).mp hx
  obtain ⟨pk, hpk_t, hev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (hΓ hmem)
  let yk : ℕ → X := fun k ↦ (pk k).1 ⟨0, hT⟩
  let xk : ℕ → Fin T → X := fun k ↦ (pk k).2
  have hyk_t : Tendsto yk atTop (𝓝 y) := by
    have h1 : Tendsto (fun k ↦ (pk k).1 ⟨0, hT⟩) atTop
        (𝓝 ((dpState y x ∘ Fin.castSucc) ⟨0, hT⟩)) :=
      (continuous_apply (⟨0, hT⟩ : Fin T)).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hpk_t)
    simpa [dpState] using h1
  have hxk_t : Tendsto xk atTop (𝓝 x) :=
    continuous_snd.continuousAt.tendsto.comp hpk_t
  have hev_feas : ∀ᶠ k in atTop, xk k ∈ dpFeasible (Γk k) (yk k) :=
    hev.mono fun k hk ↦ mem_dpTheta_of_graphMap_dpFeasible hk hT
  exact mem_gLiminf_iff_exists_seq.mpr ⟨yk, xk, hyk_t, hxk_t, hev_feas⟩

/-- Eventual uniform boundedness of $\{\Gamma_k\}$ implies eventual uniform boundedness of
$\{\Phi_{\Gamma_k}\}$. -/
theorem prop_phi_gamma_d [MetricSpace X] {T : ℕ}
    {Γk : ℕ → X → Set X}
    (heub : IsEub Γk) :
    IsEub (fun k ↦ dpFeasible (T := T) (Γk k)) := by
  obtain ⟨N, hB⟩ := heub
  refine ⟨N, ?_⟩
  have hsub : ⋃ k ≥ N, ⋃ y : X, dpFeasible (T := T) (Γk k) y ⊆
      Set.pi univ (fun _ : Fin T ↦ ⋃ k ≥ N, ⋃ y : X, Γk k y) := by
    intro x hx i _
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨k, hk, y, hxk⟩ := hx
    exact mem_iUnion₂.mpr ⟨k, hk, mem_iUnion.mpr ⟨dpState y x i.castSucc, hxk i⟩⟩
  have hbdd_pi : Bornology.IsBounded
      (Set.pi univ (fun _ : Fin T ↦ ⋃ k ≥ N, ⋃ y : X, Γk k y)) :=
    Bornology.isBounded_pi.mpr (Or.inr fun _ ↦ hB)
  exact hbdd_pi.subset hsub

/-- Eventual local boundedness of every iterated composition sequence $\{\Gamma_k^{(j+1)}\}$ for
$j \in \mathrm{Fin}\,T$ implies eventual local boundedness of $\{\Phi_{\Gamma_k}\}$. -/
theorem prop_phi_gamma_e [MetricSpace X] {T : ℕ}
    {Γk : ℕ → X → Set X}
    (helb : ∀ j : Fin T, IsElb (fun k ↦ dpIter (Γk k) j.1)) :
    IsElb (fun k ↦ dpFeasible (T := T) (Γk k)) := by
  rw [isElb_iff_exists_nhds]
  intro y
  have hstep : ∀ j : Fin T,
      ∃ V ∈ 𝓝 y, ∃ N : ℕ, Bornology.IsBounded (⋃ k ≥ N, ⋃ z ∈ V, dpIter (Γk k) j.1 z) :=
    fun j ↦ isElb_iff_exists_nhds.mp (helb j) y
  choose V hV N hB using hstep
  let V_all : Set X := ⋂ j : Fin T, V j
  let N_all : ℕ := Finset.univ.sup N
  have hV_all : V_all ∈ 𝓝 y := Filter.iInter_mem.mpr hV
  refine ⟨V_all, hV_all, N_all, ?_⟩
  have hsub : ⋃ k ≥ N_all, ⋃ z ∈ V_all, dpFeasible (T := T) (Γk k) z ⊆
      Set.pi univ (fun j : Fin T ↦ ⋃ k ≥ N j, ⋃ z ∈ V j, dpIter (Γk k) j.1 z) := by
    intro x hx j _
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨k, hk, z, hz, hxz⟩ := hx
    have hkj : N j ≤ k := (Finset.le_sup (Finset.mem_univ j)).trans hk
    have hzj : z ∈ V j := (mem_iInter.mp hz) j
    exact mem_iUnion₂.mpr ⟨k, hkj,
      mem_iUnion₂.mpr ⟨z, hzj, dpFeasible_subset_pi_dpIter hxz j trivial⟩⟩
  have hbdd_pi : Bornology.IsBounded
      (Set.pi univ (fun j : Fin T ↦ ⋃ k ≥ N j, ⋃ z ∈ V j, dpIter (Γk k) j.1 z)) :=
    Bornology.isBounded_pi.mpr (Or.inr hB)
  exact hbdd_pi.subset hsub

/-- Eventual nonempty-valuedness of $\{\Gamma_k\}$ implies eventual nonempty-valuedness of
$\{\Phi_{\Gamma_k}\}$. -/
theorem prop_phi_gamma_f {T : ℕ} {Γk : ℕ → X → Set X}
    (henv : IsEnv Γk) :
    IsEnv (fun k ↦ dpFeasible (T := T) (Γk k)) := by
  obtain ⟨N, hN⟩ := henv
  refine ⟨N, fun k hk y ↦ ?_⟩
  have hstep : ∀ n : ℕ, n ≤ T → ∃ x : Fin T → X,
      ∀ i : Fin T, i.1 < n → x i ∈ Γk k (dpState y x i.castSucc) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ ↦ y, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
    | succ n ih =>
      intro hnT
      obtain ⟨prev, hprev⟩ := ih (Nat.le_of_succ_le hnT)
      let nFin : Fin T := ⟨n, hnT⟩
      let prevS : X := dpState y prev nFin.castSucc
      obtain ⟨wn, hwn⟩ := hN k hk prevS
      let next : Fin T → X := fun i ↦ if i.1 = n then wn else prev i
      refine ⟨next, fun i hi ↦ ?_⟩
      have hstate_eq : ∀ j : Fin T, j.1 < n + 1 →
          dpState y next j.castSucc = dpState y prev j.castSucc := fun j hj ↦ by
        rcases j with ⟨jv, hjv⟩
        cases jv with
        | zero => rfl
        | succ m =>
          have hcast : (⟨m + 1, hjv⟩ : Fin T).castSucc =
              (⟨m, Nat.lt_of_succ_lt hjv⟩ : Fin T).succ := rfl
          rw [hcast, dpState_succ, dpState_succ]
          dsimp [next]
          exact ite_eq_right_iff.mpr (fun h ↦ by simp at hj; omega)
      by_cases hin : i.1 = n
      · have hieq : i = nFin := Fin.ext hin
        subst hieq
        have hnext_eq : next nFin = wn := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
        rw [hnext_eq, hstate_eq nFin hi]
        exact hwn
      · have hnext_eq : next i = prev i := ite_eq_right_iff.mpr (fun h ↦ absurd h hin)
        rw [hnext_eq, hstate_eq i hi]
        exact hprev i (by omega)
  obtain ⟨xseq, hxseq⟩ := hstep T le_rfl
  exact ⟨xseq, fun i ↦ hxseq i i.2⟩

end DPProps

section DPStability

variable {X : Type*} [MetricSpace X]

private lemma isClosed_graphMap_of_isOsc {Γ : X → Set X} (hosc : IsOsc Γ) :
    IsClosed (graphMap Γ) := by
  rw [← isSeqClosed_iff_isClosed]
  intro pk p hmem hpk
  exact hosc p.1 (fun k ↦ (pk k).1) (continuous_fst.continuousAt.tendsto.comp hpk)
    (TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨id, fun k ↦ (pk k).2, strictMono_id,
        continuous_snd.continuousAt.tendsto.comp hpk, hmem⟩)

private lemma isClosedValued_dpFeasible_of_isClosedGraph {T : ℕ} {Γ : X → Set X}
    (hgraph : IsClosed (graphMap Γ)) :
    IsClosedValued (dpFeasible (T := T) Γ) := fun y ↦ by
  have heq : dpFeasible (T := T) Γ y =
      ⋂ j : Fin T, (fun x : Fin T → X ↦ (dpState y x j.castSucc, x j)) ⁻¹' graphMap Γ := by
    ext x; simp [mem_dpFeasible_iff, mem_graphMap_iff]
  rw [heq]
  refine isClosed_iInter fun j ↦ hgraph.preimage ?_
  exact ((continuous_dpState j.castSucc).comp (continuous_const.prodMk continuous_id)).prodMk
    (continuous_apply j)

private lemma upperSemicontinuous_const_mul {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : UpperSemicontinuous f) :
    UpperSemicontinuous (fun x ↦ c * f x) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using upperSemicontinuous_const
  · intro x r hr
    have h1 : f x < r / c := (lt_div_iff₀' hc_pos).mpr hr
    exact (hf x (r / c) h1).mono fun z hz ↦ (lt_div_iff₀' hc_pos).mp hz

private lemma usc_dpObjective {T : ℕ} {β : ℝ} (hβ : 0 ≤ β) {v : X → X → ℝ}
    (hv : UpperSemicontinuous (fun p : X × X ↦ (v p.1 p.2 : EReal))) :
    ∀ y : X, UpperSemicontinuous (fun x : Fin T → X ↦ dpObjective β v x y) := by
  intro y
  have hv_real : UpperSemicontinuous (fun p : X × X ↦ v p.1 p.2) := by
    intro p r hr
    exact (hv p (r : EReal) (EReal.coe_lt_coe_iff.mpr hr)).mono fun q hq ↦
      EReal.coe_lt_coe_iff.mp hq
  have hsum : UpperSemicontinuous (fun x : Fin T → X ↦
      ∑ j : Fin T, β ^ j.1 * v (dpState y x j.castSucc) (x j)) := by
    refine upperSemicontinuous_sum fun j _ ↦ ?_
    have hj_usc : UpperSemicontinuous
        (fun x : Fin T → X ↦ v (dpState y x j.castSucc) (x j)) :=
      hv_real.comp
        (((continuous_dpState j.castSucc).comp (continuous_const.prodMk continuous_id)).prodMk
          (continuous_apply j))
    exact upperSemicontinuous_const_mul (pow_nonneg hβ j.1) hj_usc
  intro x r hr
  induction r with
  | bot => exact absurd hr not_lt_bot
  | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
  | coe s =>
    exact (hsum x s (EReal.coe_lt_coe_iff.mp hr)).mono fun z hz ↦
      EReal.coe_lt_coe_iff.mpr hz

/-- Outer graphical limit inclusion $g\text{-}\limsup_k \Lambda^k \subseteq \Lambda$ of optimal
trajectory mappings under continuous convergence $v^k \xrightarrow{c} v$ and
$\Gamma_k \xrightarrow{c} \Gamma$. -/
theorem theorem_d1_a (T : ℕ) (β : ℝ)
    {vk : ℕ → X → X → ℝ} {v : X → X → ℝ}
    {Γk : ℕ → X → Set X} {Γ : X → Set X}
    (hv : TendstoCont (fun k (p : X × X) ↦ (vk k p.1 p.2 : EReal))
      (fun p : X × X ↦ (v p.1 p.2 : EReal)))
    (hΓ : TendstoContMap Γk Γ) :
    ∀ y : X, gLimsup (fun k ↦ dpSolution T β (vk k) (Γk k)) y ⊆
      dpSolution T β v Γ y :=
  theorem_MT0_a (tendstoCont_dpObjective β hv) (prop_phi_gamma_a hΓ)

/-- Sequential stability of value functions and optimal trajectories under continuous convergence
$v^k \xrightarrow{c} v$ and $\Gamma_k \xrightarrow{c} \Gamma$, with $\Gamma$ nonempty-valued,
$\{\Gamma_k\}$ eventually nonempty-valued, $\beta \in (0, 1]$, and $\{\Gamma_k^{(j+1)}\}$
eventually locally bounded for every $j \in \mathrm{Fin}\,T$:
- (i) $\mu^k \xrightarrow{c} \mu$, $\{\Lambda^k\}$ is eventually locally bounded, and $\Lambda$ is
  nonempty-valued, locally bounded, and outer semicontinuous;
- (ii) if in addition $\Gamma_k$ is outer semicontinuous and $v^k$ is upper semicontinuous for
  every $k$, then $\{\Lambda^k\}$ is strongly eventually locally bounded and
  $g\text{-}\limsup_k \Lambda^k$ is nonempty- and bounded-valued. -/
theorem theorem_d1_b [ProperSpace X] (T : ℕ) {β : ℝ} (hβ : β ∈ Set.Ioc 0 1)
    {vk : ℕ → X → X → ℝ} {v : X → X → ℝ}
    {Γk : ℕ → X → Set X} {Γ : X → Set X}
    (hne : IsNonemptyValued Γ)
    (henv : IsEnv Γk)
    (hv : TendstoCont (fun k (p : X × X) ↦ (vk k p.1 p.2 : EReal))
      (fun p : X × X ↦ (v p.1 p.2 : EReal)))
    (hΓ : TendstoContMap Γk Γ)
    (helb : ∀ j : Fin T, IsElb (fun k ↦ dpIter (Γk k) j.1)) :
    (TendstoCont (fun k ↦ dpValue T β (vk k) (Γk k)) (dpValue T β v Γ) ∧
      IsElb (fun k ↦ dpSolution T β (vk k) (Γk k)) ∧
      IsNonemptyValued (dpSolution T β v Γ) ∧
      IsLocallyBoundedMap (dpSolution T β v Γ) ∧
      IsOsc (dpSolution T β v Γ)) ∧
    ((∀ k : ℕ, IsOsc (Γk k)) →
      (∀ k : ℕ, UpperSemicontinuous (fun p : X × X ↦ (vk k p.1 p.2 : EReal))) →
      IsSelb (fun k ↦ dpSolution T β (vk k) (Γk k)) ∧
      ∀ y : X, (gLimsup (fun k ↦ dpSolution T β (vk k) (Γk k)) y).Nonempty ∧
        Bornology.IsBounded (gLimsup (fun k ↦ dpSolution T β (vk k) (Γk k)) y)) := by
  have hf := tendstoCont_dpObjective (T := T) β hv
  have hΦ := prop_phi_gamma_a (T := T) hΓ
  have helb_Φ : IsElb (fun k ↦ dpFeasible (T := T) (Γk k)) := prop_phi_gamma_e helb
  have henv_Φ : IsEnv (fun k ↦ dpFeasible (T := T) (Γk k)) := prop_phi_gamma_f henv
  have hmt := theorem_MT0_b hf hΦ helb_Φ
  have hΦ_lb : IsLocallyBoundedMap (dpFeasible (T := T) Γ) :=
    prop_elb_cont.1 helb_Φ (tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp hΦ).1
  have hS_lb : IsLocallyBoundedMap (dpSolution T β v Γ) := fun y ↦ by
    obtain ⟨V, hV, hB⟩ := hΦ_lb y
    refine ⟨V, hV, hB.subset ?_⟩
    exact biUnion_mono Subset.rfl fun w _ ↦
      solMap_subset (dpObjective (T := T) β v) (dpFeasible (T := T) Γ) w
  have hS_osc : IsOsc (dpSolution T β v Γ) := by
    intro y yk hyk x hx
    obtain ⟨φ, xj, hφ, hxj, hmem⟩ :=
      TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
    have hyk_sub : Tendsto (fun j ↦ yk (φ j)) atTop (𝓝 y) := hyk.comp hφ.tendsto_atTop
    have hx_in : x ∈ dpFeasible (T := T) Γ y :=
      hΦ.isClosedGraph.mem_of_tendsto (hyk_sub.prodMk_nhds hxj)
        (Eventually.of_forall fun j ↦ (hmem j).1)
    have hf_cont : Continuous (fun p : (Fin T → X) × X ↦ dpObjective (T := T) β v p.1 p.2) :=
      hf.continuous
    have hv_cont : Continuous (dpValue T β v Γ) := hmt.1.continuous
    have hval_j : (fun j ↦ dpObjective (T := T) β v (xj j) (yk (φ j))) =
        fun j ↦ dpValue T β v Γ (yk (φ j)) := funext fun j ↦ (hmem j).2
    have hlim1 : Tendsto (fun j ↦ dpObjective (T := T) β v (xj j) (yk (φ j))) atTop
        (𝓝 (dpObjective (T := T) β v x y)) :=
      hf_cont.continuousAt.tendsto.comp (hxj.prodMk_nhds hyk_sub)
    have hlim2 : Tendsto (fun j ↦ dpObjective (T := T) β v (xj j) (yk (φ j))) atTop
        (𝓝 (dpValue T β v Γ y)) := by
      rw [hval_j]
      exact hv_cont.continuousAt.tendsto.comp hyk_sub
    exact ⟨hx_in, tendsto_nhds_unique hlim1 hlim2⟩
  have hS_ne : IsNonemptyValued (dpSolution T β v Γ) := fun y ↦ by
    have hΦ_closed : IsClosed (dpFeasible (T := T) Γ y) :=
      (isClosedValued_of_isClosedGraph hΦ.isClosedGraph) y
    have hΦ_bdd : Bornology.IsBounded (dpFeasible (T := T) Γ y) := by
      obtain ⟨V, hV, hB⟩ := hΦ_lb y
      exact hB.subset fun z hz ↦ mem_iUnion₂.mpr ⟨y, mem_of_mem_nhds hV, hz⟩
    have hΦ_ne : (dpFeasible (T := T) Γ y).Nonempty := by
      have henv_const : IsEnv (fun _ : ℕ ↦ Γ) := ⟨0, fun _ _ ↦ hne⟩
      obtain ⟨N, hN⟩ := prop_phi_gamma_f (T := T) henv_const
      exact hN N le_rfl y
    obtain ⟨x₀, hx₀⟩ := hΦ_ne
    obtain ⟨R, hR⟩ := hΦ_bdd.subset_closedBall x₀
    have hΦ_comp : IsCompact (dpFeasible (T := T) Γ y) :=
      (isCompact_closedBall x₀ R).of_isClosed_subset hΦ_closed hR
    have hu_usc : UpperSemicontinuous (fun x : Fin T → X ↦ dpObjective (T := T) β v x y) :=
      hf.continuous.upperSemicontinuous.comp (Continuous.prodMk_left y)
    exact exists_mem_solMap_of_isCompact_of_usc hΦ_comp ⟨x₀, hx₀⟩ hu_usc
  refine ⟨⟨hmt.1, hmt.2, hS_ne, hS_lb, hS_osc⟩, fun hosc_k husc_k ↦ ?_⟩
  have hclosed_Φ : ∀ k : ℕ, IsClosedValued (dpFeasible (T := T) (Γk k)) := fun k ↦
    isClosedValued_dpFeasible_of_isClosedGraph (isClosed_graphMap_of_isOsc (hosc_k k))
  have husc_Φ : ∀ k : ℕ, ∀ y : X,
      UpperSemicontinuous (fun x : Fin T → X ↦ dpObjective (T := T) β (vk k) x y) :=
    fun k ↦ usc_dpObjective (le_of_lt hβ.1) (husc_k k)
  have hselb_Φ : IsSelb (fun k ↦ dpFeasible (T := T) (Γk k)) :=
    helb_Φ.isSelb_of_isEnv henv_Φ
  have hmtc := theorem_MT0_c hf hΦ hselb_Φ hclosed_Φ husc_Φ
  exact ⟨hmtc.1, hmtc.2.1⟩

/-- Eventual uniform boundedness of $\{\Lambda^k\}$ and uniform boundedness and compact-valuedness
of $\Lambda$ for $1 \le T$ when $v^k \xrightarrow{c} v$,
$g\text{-}\limsup_k \Gamma_k \subseteq \Gamma$,
$\mathrm{gph}(\Gamma^T) \cap \Theta_T \subseteq \liminf_k (\mathrm{gph}(\Gamma_k^T) \cap \Theta_T)$,
and $\{\Gamma_k\}$ is eventually uniformly bounded. -/
theorem theorem_dd_a [ProperSpace X] {T : ℕ} (hT : 1 ≤ T) (β : ℝ)
    {vk : ℕ → X → X → ℝ} {v : X → X → ℝ}
    {Γk : ℕ → X → Set X} {Γ : X → Set X}
    (hv : TendstoCont (fun k (p : X × X) ↦ (vk k p.1 p.2 : EReal))
      (fun p : X × X ↦ (v p.1 p.2 : EReal)))
    (hΓ_sup : ∀ y : X, gLimsup Γk y ⊆ Γ y)
    (hΓ_inf : graphMap (dpProdMap (T := T) Γ) ∩ dpTheta T X ⊆
      TopologicalSpace.seqSetLiminf (fun k ↦ graphMap (dpProdMap (T := T) (Γk k)) ∩ dpTheta T X))
    (heub : IsEub Γk) :
    IsEub (fun k ↦ dpSolution T β (vk k) (Γk k)) ∧
      Bornology.IsBounded (⋃ y : X, dpSolution T β v Γ y) ∧
      IsCompactValued (dpSolution T β v Γ) := by
  have hf := tendstoCont_dpObjective (T := T) β hv
  have hsup := prop_phi_gamma_b (T := T) hΓ_sup
  have hinf := prop_phi_gamma_c hT hΓ_inf
  have hgraph : TendstoGraph (fun k ↦ dpFeasible (T := T) (Γk k)) (dpFeasible (T := T) Γ) :=
    ⟨fun y ↦ subset_antisymm ((gLiminf_subset_gLimsup _ y).trans (hsup y)) (hinf y),
      fun y ↦ subset_antisymm ((hinf y).trans (gLiminf_subset_gLimsup _ y)) (hsup y)⟩
  exact theorem_MT1_a hf hgraph (prop_phi_gamma_d heub)

/-- Sequential stability under graphical convergence of path constraints for $1 \le T$ and
$\beta \in (0, 1]$, when $\{\Gamma_k\}$ is eventually nonempty-valued, $v^k \xrightarrow{c} v$,
$g\text{-}\limsup_k \Gamma_k \subseteq \Gamma$,
$\mathrm{gph}(\Gamma^T) \cap \Theta_T \subseteq \liminf_k (\mathrm{gph}(\Gamma_k^T) \cap \Theta_T)$,
and $\{\Gamma_k^{(j+1)}\}$ is eventually locally bounded for every $j \in \mathrm{Fin}\,T$:
- (i) $\mu^k \xrightarrow{h} \mu$ and $\{\Lambda^k\}$ is eventually locally bounded;
- (ii) for every $y \in X$, there exists $y^k \to y$ such that $\mu^k(y^k) \to \mu(y)$ and
  $\limsup_k \Lambda^k(y^k) \subseteq \Lambda(y)$;
- (iii) if $\Gamma_k$ is outer semicontinuous and $v^k$ is upper semicontinuous for every $k$, then
  for every $y^k \to y$, $\limsup_k \Lambda^k(y^k)$ is nonempty and compact and
  $(g\text{-}\limsup_k \Lambda^k)(y) \cap \Lambda(y) \ne \emptyset$. -/
theorem theorem_dd_b [ProperSpace X] {T : ℕ} (hT : 1 ≤ T) {β : ℝ} (hβ : β ∈ Set.Ioc 0 1)
    {vk : ℕ → X → X → ℝ} {v : X → X → ℝ}
    {Γk : ℕ → X → Set X} {Γ : X → Set X}
    (henv : IsEnv Γk)
    (hv : TendstoCont (fun k (p : X × X) ↦ (vk k p.1 p.2 : EReal))
      (fun p : X × X ↦ (v p.1 p.2 : EReal)))
    (hΓ_sup : ∀ y : X, gLimsup Γk y ⊆ Γ y)
    (hΓ_inf : graphMap (dpProdMap (T := T) Γ) ∩ dpTheta T X ⊆
      TopologicalSpace.seqSetLiminf (fun k ↦ graphMap (dpProdMap (T := T) (Γk k)) ∩ dpTheta T X))
    (helb : ∀ j : Fin T, IsElb (fun k ↦ dpIter (Γk k) j.1)) :
    (TendstoHypo (fun k ↦ dpValue T β (vk k) (Γk k)) (dpValue T β v Γ) ∧
      IsElb (fun k ↦ dpSolution T β (vk k) (Γk k))) ∧
    (∀ y : X, ∃ yk : ℕ → X, Tendsto yk atTop (𝓝 y) ∧
      Tendsto (fun k ↦ dpValue T β (vk k) (Γk k) (yk k)) atTop (𝓝 (dpValue T β v Γ y)) ∧
      TopologicalSpace.seqSetLimsup (fun k ↦ dpSolution T β (vk k) (Γk k) (yk k)) ⊆
        dpSolution T β v Γ y) ∧
    ((∀ k : ℕ, IsOsc (Γk k)) →
      (∀ k : ℕ, UpperSemicontinuous (fun p : X × X ↦ (vk k p.1 p.2 : EReal))) →
      (∀ y : X, ∀ yk : ℕ → X, Tendsto yk atTop (𝓝 y) →
        (TopologicalSpace.seqSetLimsup (fun k ↦ dpSolution T β (vk k) (Γk k) (yk k))).Nonempty ∧
          IsCompact (TopologicalSpace.seqSetLimsup (fun k ↦ dpSolution T β (vk k) (Γk k) (yk k)))) ∧
      (∀ y : X, (gLimsup (fun k ↦ dpSolution T β (vk k) (Γk k)) y ∩
        dpSolution T β v Γ y).Nonempty)) := by
  have hf := tendstoCont_dpObjective (T := T) β hv
  have hsup := prop_phi_gamma_b (T := T) hΓ_sup
  have hinf := prop_phi_gamma_c hT hΓ_inf
  have hgraph : TendstoGraph (fun k ↦ dpFeasible (T := T) (Γk k)) (dpFeasible (T := T) Γ) :=
    ⟨fun y ↦ subset_antisymm ((gLiminf_subset_gLimsup _ y).trans (hsup y)) (hinf y),
      fun y ↦ subset_antisymm ((hinf y).trans (gLiminf_subset_gLimsup _ y)) (hsup y)⟩
  have helb_Φ : IsElb (fun k ↦ dpFeasible (T := T) (Γk k)) := prop_phi_gamma_e helb
  have henv_Φ : IsEnv (fun k ↦ dpFeasible (T := T) (Γk k)) := prop_phi_gamma_f henv
  have hmt := theorem_MT1_b hf hgraph helb_Φ
  refine ⟨hmt.1, hmt.2, fun hosc_k husc_k ↦ ?_⟩
  have hclosed_Φ : ∀ k : ℕ, IsClosedValued (dpFeasible (T := T) (Γk k)) := fun k ↦
    isClosedValued_dpFeasible_of_isClosedGraph (isClosed_graphMap_of_isOsc (hosc_k k))
  have husc_Φ : ∀ k : ℕ, ∀ y : X,
      UpperSemicontinuous (fun x : Fin T → X ↦ dpObjective β (vk k) x y) :=
    fun k ↦ usc_dpObjective (le_of_lt hβ.1) (husc_k k)
  exact cor_stability_c_g hf hgraph helb_Φ henv_Φ hclosed_Φ husc_Φ

end DPStability

section Witness

/-- Non-degenerate two-period ($T = 2$) dynamic programming witness on $\mathbb{R}$ verifying joint
satisfiability of both continuous-convergence and graphical-convergence stability hypotheses and
conclusions. Here $\beta = 1/2$, $v^k(y, z) = -(z - 1/(k+1))^2$, $v(y, z) = -z^2$,
$\Gamma_k(y) = [0, 1 + 1/(k+1)]$, and $\Gamma(y) = [0, 1]$, so
$\Phi_{\Gamma_k}(y) = [0, 1 + 1/(k+1)]^2 \xrightarrow{c} [0, 1]^2 = \Phi_\Gamma(y)$,
$\mu^k \xrightarrow{c} \mu$ and $\mu^k \xrightarrow{h} \mu$, $(0, 0) \in \Lambda(y)$, and
$(g\text{-}\limsup_k \Lambda^k)(y) \cap \Lambda(y) \ne \emptyset$. -/
theorem dp_witness_two_period :
    let β : ℝ := 1 / 2
    let vk : ℕ → ℝ → ℝ → ℝ := fun k _ z ↦ -((z - 1 / ((k : ℝ) + 1)) ^ 2)
    let v : ℝ → ℝ → ℝ := fun _ z ↦ -(z ^ 2)
    let Γk : ℕ → ℝ → Set ℝ := fun k _ ↦ Set.Icc 0 (1 + 1 / ((k : ℝ) + 1))
    let Γ : ℝ → Set ℝ := fun _ ↦ Set.Icc 0 1
    IsNonemptyValued Γ ∧
    IsEnv Γk ∧
    IsEub Γk ∧
    (∀ j : Fin 2, IsElb (fun k ↦ dpIter (Γk k) j.1)) ∧
    (∀ k : ℕ, IsOsc (Γk k)) ∧
    (∀ k : ℕ, UpperSemicontinuous (fun p : ℝ × ℝ ↦ (vk k p.1 p.2 : EReal))) ∧
    TendstoCont (fun k (p : ℝ × ℝ) ↦ (vk k p.1 p.2 : EReal))
      (fun p : ℝ × ℝ ↦ (v p.1 p.2 : EReal)) ∧
    TendstoContMap Γk Γ ∧
    (graphMap (dpProdMap (T := 2) Γ) ∩ dpTheta 2 ℝ ⊆
      TopologicalSpace.seqSetLiminf
        (fun k ↦ graphMap (dpProdMap (T := 2) (Γk k)) ∩ dpTheta 2 ℝ)) ∧
    TendstoCont (fun k ↦ dpValue 2 β (vk k) (Γk k)) (dpValue 2 β v Γ) ∧
    TendstoHypo (fun k ↦ dpValue 2 β (vk k) (Γk k)) (dpValue 2 β v Γ) ∧
    (∀ y : ℝ, (gLimsup (fun k ↦ dpSolution 2 β (vk k) (Γk k)) y ∩
      dpSolution 2 β v Γ y).Nonempty) ∧
    (∀ y : ℝ, (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ dpSolution 2 β v Γ y) := by
  intro β vk v Γk Γ
  have hne : IsNonemptyValued Γ := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
  have henv : IsEnv Γk := ⟨0, fun k _ _ ↦ ⟨0, ⟨le_rfl, by positivity⟩⟩⟩
  have heub : IsEub Γk := ⟨0, (Metric.isBounded_Icc (0 : ℝ) 2).subset fun z hz ↦ by
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨k, -, _, hzk⟩ := hz
    have hzk' : z ∈ Set.Icc 0 (1 + 1 / ((k : ℝ) + 1)) := hzk
    refine ⟨hzk'.1, hzk'.2.trans ?_⟩
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ k by positivity]
    linarith⟩
  have helb : ∀ j : Fin 2, IsElb (fun k ↦ dpIter (Γk k) j.1) := fun j _ yk _ ↦ by
    refine ⟨0, (Metric.isBounded_Icc (0 : ℝ) 2).subset fun z hz ↦ ?_⟩
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨k, -, hzk⟩ := hz
    fin_cases j
    · have hzk' : z ∈ Set.Icc 0 (1 + 1 / ((k : ℝ) + 1)) := hzk
      refine ⟨hzk'.1, hzk'.2.trans ?_⟩
      have : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ k by positivity]
      linarith
    · change z ∈ dpIter (Γk k) 1 (yk k) at hzk
      rw [mem_dpIter_succ_iff] at hzk
      obtain ⟨_, -, hzw⟩ := hzk
      have hzw' : z ∈ Set.Icc 0 (1 + 1 / ((k : ℝ) + 1)) := hzw
      refine ⟨hzw'.1, hzw'.2.trans ?_⟩
      have : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ k by positivity]
      linarith
  have hosc_k : ∀ k : ℕ, IsOsc (Γk k) := fun k _ _ _ z hz ↦ by
    dsimp [Γk] at hz ⊢
    rwa [TopologicalSpace.seqSetLimsup_const, isClosed_Icc.closure_eq] at hz
  have husc_k : ∀ k : ℕ, UpperSemicontinuous (fun p : ℝ × ℝ ↦ (vk k p.1 p.2 : EReal)) := fun k ↦
    (continuous_coe_real_ereal.comp (((continuous_snd.sub continuous_const).pow 2).neg)
      ).upperSemicontinuous
  have hv : TendstoCont (fun k (p : ℝ × ℝ) ↦ (vk k p.1 p.2 : EReal))
      (fun p : ℝ × ℝ ↦ (v p.1 p.2 : EReal)) := by
    rintro ⟨y, z⟩ pk hpk
    refine EReal.tendsto_coe.mpr ?_
    have hz_t : Tendsto (fun k ↦ (pk k).2) atTop (𝓝 z) :=
      continuous_snd.continuousAt.tendsto.comp hpk
    have ht := ((hz_t.sub tendsto_one_div_add_atTop_nhds_zero_nat).pow 2).neg
    simpa [vk, v] using ht
  have hΓ : TendstoContMap Γk Γ := fun y yk _ ↦ by
    rw [tendstoPK_iff_subset]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨φ, xj, hφ, hxj, hmem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hz
      have h0 : 0 ≤ z := le_of_tendsto_of_tendsto tendsto_const_nhds hxj
        (Eventually.of_forall fun j ↦ (hmem j).1)
      have h1 : z ≤ 1 := by
        have ht : Tendsto (fun j : ℕ ↦ (1 : ℝ) + 1 / ((φ j : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
        rw [add_zero] at ht
        exact le_of_tendsto_of_tendsto hxj ht (Eventually.of_forall fun j ↦ (hmem j).2)
      exact ⟨h0, h1⟩
    · exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
        ⟨fun _ ↦ z, tendsto_const_nhds, Eventually.of_forall fun k ↦
          ⟨hz.1, hz.2.trans (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩⟩
  have hΓ_sup : ∀ y : ℝ, gLimsup Γk y ⊆ Γ y :=
    (tendstoContMap_iff_subset_cLiminf_and_gLimsup_subset.mp hΓ).2
  have hΓ_inf : graphMap (dpProdMap (T := 2) Γ) ∩ dpTheta 2 ℝ ⊆
      TopologicalSpace.seqSetLiminf
        (fun k ↦ graphMap (dpProdMap (T := 2) (Γk k)) ∩ dpTheta 2 ℝ) := fun p hp ↦
    TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
      ⟨fun _ ↦ p, tendsto_const_nhds, Eventually.of_forall fun k ↦
        ⟨fun j ↦ ⟨(hp.1 j).1,
          (hp.1 j).2.trans (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩,
          hp.2⟩⟩
  have hβ_mem : β ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num [β], by norm_num [β]⟩
  have hd1 := theorem_d1_b 2 hβ_mem hne henv hv hΓ helb
  have hdd := theorem_dd_b (by decide : 1 ≤ 2) hβ_mem henv hv hΓ_sup hΓ_inf helb
  have h0_sol : ∀ y : ℝ, (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ dpSolution 2 β v Γ y := fun y ↦ by
    have h0_feas : (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ dpFeasible (T := 2) Γ y := fun _ ↦
      ⟨le_rfl, zero_le_one⟩
    have h0_obj : dpObjective (T := 2) β v (fun _ ↦ (0 : ℝ)) y = 0 := by
      simp [dpObjective, v]
    have hval_eq : dpValue 2 β v Γ y = 0 := by
      rw [dpValue_def]
      refine le_antisymm (iSup₂_le fun x _ ↦ ?_) ?_
      · refine EReal.coe_le_coe_iff.mpr ?_
        dsimp [v]
        refine Finset.sum_nonpos fun j _ ↦ ?_
        have h1 : 0 ≤ β ^ j.1 := pow_nonneg (by norm_num [β]) j.1
        nlinarith [sq_nonneg (x j)]
      · rw [← h0_obj]
        exact le_valueFn (u := dpObjective (T := 2) β v) (Φ := dpFeasible (T := 2) Γ) h0_feas
    refine ⟨h0_feas, ?_⟩
    change dpObjective (T := 2) β v (fun _ ↦ (0 : ℝ)) y = dpValue 2 β v Γ y
    rw [h0_obj, hval_eq]
  exact ⟨hne, henv, heub, helb, hosc_k, husc_k, hv, hΓ, hΓ_inf,
    hd1.1.1, hdd.1.1, (hdd.2.2 hosc_k husc_k).2, h0_sol⟩

end Witness

end Papers.arxiv_2608_25789
