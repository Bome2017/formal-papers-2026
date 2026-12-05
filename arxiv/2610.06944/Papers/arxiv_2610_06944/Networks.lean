module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alper Ferudun, "Equilibria of
   Inverse-Square Repulsion on the Line Are Arithmetic Progressions", arXiv:2610.06944 (v1),
   https://arxiv.org/abs/2610.06944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.Recurrence

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Reversible Random Walks with Long-Range Jumps

This module formalizes reversible random walks, harmonic functions, Dirichlet energies, Green's
identity, the Dirichlet principle, the Liouville property for positive harmonic functions, and the
Doob $h$-transform on countable electrical networks with long-range jumps (not assumed locally
finite, requiring only positive finite vertex weights $\pi(x) = \sum_y c(x, y) \in (0, \infty)$)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.06944».IsNetwork`: symmetric nonnegative conductances `c : V → V → ℝ` with
  zero diagonal and positive summable row sums.
* `Papers.«arxiv-2610.06944».networkWeight`, `Papers.«arxiv-2610.06944».networkProb`: vertex
  weights $\pi(x) = \sum_y c(x, y)$ and transition probabilities $P(x, y) = c(x, y) / \pi(x)$.
* `Papers.«arxiv-2610.06944».networkKernel`, `Papers.«arxiv-2610.06944».networkWalkLaw`: the
  Markov transition kernel on a countable state space `V` and path law $P_x$ started at $x$.
* `Papers.«arxiv-2610.06944».IsNetworkHarmonic`, `Papers.«arxiv-2610.06944».IsRecurrentWalk`:
  harmonic functions ($P u = u$ with integrable steps) and walk recurrence.
* `Papers.«arxiv-2610.06944».networkEnergy`, `Papers.«arxiv-2610.06944».networkEnergyReal`:
  Dirichlet energy $\mathcal{E}_c(f) = \frac{1}{2} \sum_{x, y} c(x, y) (f(x) - f(y))^2$ in
  `ℝ≥0∞` and `ℝ`.
* `Papers.«arxiv-2610.06944».summable_green_identity`, `Papers.«arxiv-2610.06944».green_identity`:
  Green's identity with unconditional summability for finitely supported test functions.
* `Papers.«arxiv-2610.06944».dirichlet_no_return_le_energyReal`,
  `Papers.«arxiv-2610.06944».dirichlet_no_return_le_energy`,
  `Papers.«arxiv-2610.06944».isRecurrentWalk_of_sInf_energyReal_eq_zero`: the Dirichlet principle
  and vanishing-energy criterion for recurrence.
* `Papers.«arxiv-2610.06944».eq_of_isRecurrentWalk_of_isNetworkHarmonic`: the Liouville property
  for positive harmonic functions of irreducible recurrent network walks.
* `Papers.«arxiv-2610.06944».doobNetwork`, `Papers.«arxiv-2610.06944».isNetwork_doobNetwork`,
  `Papers.«arxiv-2610.06944».isNetworkHarmonic_inv_doobNetwork`,
  `Papers.«arxiv-2610.06944».networkKernel_doobNetwork_pow_singleton`,
  `Papers.«arxiv-2610.06944».returnProb_doobNetwork_eq`,
  `Papers.«arxiv-2610.06944».isRecurrentWalk_doobNetwork_iff`,
  `Papers.«arxiv-2610.06944».networkEnergyReal_mul_eq_doobNetwork`: the Doob $h$-transform $c^h$.

## Source correspondence

* Section 3 (`\label{sec:networks}`, lines 319–341): `IsNetwork`, `networkWeight`, `networkProb`,
  `networkKernel`, `networkWalkLaw`, `IsNetworkHarmonic`, `IsRecurrentWalk`, `networkEnergy`,
  `networkEnergyReal`.
* Equation (3) (`\label{eq:green}`, lines 342–354): `summable_abs_green_identity`,
  `summable_green_identity`, `green_identity`.
* Lemma 3.1 (`\label{lem:dirichlet}`, lines 356–398): `dirichlet_no_return_le_energyReal`,
  `dirichlet_no_return_le_energy`, `isRecurrentWalk_of_forall_pos_exists_energyReal_lt`,
  `isRecurrentWalk_of_sInf_energyReal_eq_zero`, `isRecurrentWalk_of_iInf_energy_eq_zero`.
* Lemma 3.2 (`\label{lem:liouville}`, lines 400–409):
  `eq_of_isRecurrentWalk_of_isNetworkHarmonic_of_nonneg`,
  `eq_of_isRecurrentWalk_of_isNetworkHarmonic`.
* Lemma 3.3 (`\label{lem:doob}`, lines 411–445): `doobNetwork`, `networkWeight_doobNetwork`,
  `isNetwork_doobNetwork`, `networkProb_doobNetwork`, `isIrreducible_doobNetwork`,
  `isNetworkHarmonic_inv_doobNetwork`, `networkKernel_doobNetwork_pow_singleton`,
  `networkKernel_doobNetwork_pow_real_singleton`, `returnProb_doobNetwork_eq`,
  `isRecurrentWalk_doobNetwork_iff`, `networkEnergyReal_mul_eq_doobNetwork`,
  `networkEnergy_mul_eq_doobNetwork`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_06944

/-! ### Networks, weights, transition probabilities, harmonicity, and energy -/

section Algebraic

variable {V : Type*}

/-- Conductance network on a vertex type `V`: `c` is symmetric, nonnegative, vanishes on the
diagonal, and has summable strictly positive total conductance at every vertex. -/
def IsNetwork (c : V → V → ℝ) : Prop :=
  (∀ x y, c x y = c y x) ∧ (∀ x y, 0 ≤ c x y) ∧ (∀ x, c x x = 0) ∧
    (∀ x, Summable (c x)) ∧ (∀ x, 0 < ∑' y, c x y)

/-- Unfolding characterization of `IsNetwork`. -/
theorem isNetwork_def (c : V → V → ℝ) :
    IsNetwork c ↔
      (∀ x y, c x y = c y x) ∧ (∀ x y, 0 ≤ c x y) ∧ (∀ x, c x x = 0) ∧
        (∀ x, Summable (c x)) ∧ (∀ x, 0 < ∑' y, c x y) :=
  Iff.rfl

/-- Total conductance (vertex weight) $\pi(x) = \sum_y c(x, y)$ at `x`. -/
noncomputable def networkWeight (c : V → V → ℝ) (x : V) : ℝ :=
  ∑' y, c x y

/-- Unfolding characterization of `networkWeight`. -/
theorem networkWeight_def (c : V → V → ℝ) (x : V) :
    networkWeight c x = ∑' y, c x y := by
  rfl

/-- One-step transition probability $P(x, y) = c(x, y) / \pi(x)$ associated with `c`. -/
noncomputable def networkProb (c : V → V → ℝ) (x y : V) : ℝ :=
  c x y / networkWeight c x

/-- Unfolding characterization of `networkProb`. -/
theorem networkProb_def (c : V → V → ℝ) (x y : V) :
    networkProb c x y = c x y / networkWeight c x := by
  rfl

section BasicProps

variable {c : V → V → ℝ}

/-- Conductances of a network are symmetric. -/
theorem IsNetwork.symm (hc : IsNetwork c) (x y : V) : c x y = c y x :=
  hc.1 x y

/-- Conductances of a network are nonnegative. -/
theorem IsNetwork.nonneg (hc : IsNetwork c) (x y : V) : 0 ≤ c x y :=
  hc.2.1 x y

/-- Self-loop conductances of a network vanish. -/
theorem IsNetwork.diag (hc : IsNetwork c) (x : V) : c x x = 0 :=
  hc.2.2.1 x

/-- Outgoing conductances from any vertex of a network are summable. -/
theorem IsNetwork.summable (hc : IsNetwork c) (x : V) : Summable (c x) :=
  hc.2.2.2.1 x

/-- Every vertex of a network has strictly positive weight. -/
theorem IsNetwork.networkWeight_pos (hc : IsNetwork c) (x : V) : 0 < networkWeight c x :=
  hc.2.2.2.2 x

/-- Every vertex of a network has nonnegative weight. -/
theorem IsNetwork.networkWeight_nonneg (hc : IsNetwork c) (x : V) : 0 ≤ networkWeight c x :=
  (hc.networkWeight_pos x).le

/-- Every vertex weight of a network is nonzero. -/
theorem IsNetwork.networkWeight_ne_zero (hc : IsNetwork c) (x : V) : networkWeight c x ≠ 0 :=
  (hc.networkWeight_pos x).ne'

/-- Multiplying the transition probability by the vertex weight recovers the conductance. -/
theorem networkWeight_mul_networkProb (hc : IsNetwork c) (x y : V) :
    networkWeight c x * networkProb c x y = c x y :=
  mul_div_cancel₀ (c x y) (hc.networkWeight_ne_zero x)

/-- Detailed balance (reversibility) $\pi(x) P(x, y) = \pi(y) P(y, x)$ for a network. -/
theorem networkWeight_mul_networkProb_comm (hc : IsNetwork c) (x y : V) :
    networkWeight c x * networkProb c x y = networkWeight c y * networkProb c y x := by
  rw [networkWeight_mul_networkProb hc, networkWeight_mul_networkProb hc, hc.symm]

/-- Transition probabilities of a network are nonnegative. -/
theorem networkProb_nonneg (hc : IsNetwork c) (x y : V) : 0 ≤ networkProb c x y :=
  div_nonneg (hc.nonneg x y) (hc.networkWeight_nonneg x)

/-- Diagonal transition probabilities of a network vanish. -/
@[simp, grind =]
theorem networkProb_diag (hc : IsNetwork c) (x : V) : networkProb c x x = 0 := by
  simp [networkProb, hc.diag]

/-- Transition probabilities from any fixed state of a network are summable. -/
theorem summable_networkProb (hc : IsNetwork c) (x : V) : Summable (networkProb c x) :=
  (hc.summable x).div_const (networkWeight c x)

/-- Transition probabilities from any fixed state of a network sum to `1`. -/
@[simp, grind =]
theorem tsum_networkProb_eq_one (hc : IsNetwork c) (x : V) : ∑' y, networkProb c x y = 1 := by
  simp_rw [networkProb_def, div_eq_mul_inv]
  rw [tsum_mul_right, ← networkWeight_def, mul_inv_cancel₀ (hc.networkWeight_ne_zero x)]

end BasicProps

/-- Harmonicity of `u : V → ℝ` on a network `c`: `y ↦ P(x, y) |u(y)|` is summable and
$\sum_y P(x, y) u(y) = u(x)$ for every $x \in V$. -/
def IsNetworkHarmonic (c : V → V → ℝ) (u : V → ℝ) : Prop :=
  (∀ x, Summable fun y ↦ networkProb c x y * |u y|) ∧
    (∀ x, ∑' y, networkProb c x y * u y = u x)

/-- Unfolding characterization of `IsNetworkHarmonic`. -/
theorem isNetworkHarmonic_def (c : V → V → ℝ) (u : V → ℝ) :
    IsNetworkHarmonic c u ↔
      (∀ x, Summable fun y ↦ networkProb c x y * |u y|) ∧
        (∀ x, ∑' y, networkProb c x y * u y = u x) :=
  Iff.rfl

section HarmonicProps

variable {c : V → V → ℝ} {u : V → ℝ}

/-- Every constant function on a network is harmonic. -/
theorem isNetworkHarmonic_const (hc : IsNetwork c) (a : ℝ) :
    IsNetworkHarmonic c (fun _ ↦ a) := by
  refine ⟨fun x ↦ (summable_networkProb hc x).mul_right |a|, fun x ↦ ?_⟩
  rw [tsum_mul_right, tsum_networkProb_eq_one hc x, one_mul]

/-- Characterization of harmonic functions directly in terms of conductances $c(x, y)$ and vertex
weights $\pi(x)$. -/
theorem isNetworkHarmonic_iff_conductance (hc : IsNetwork c) :
    IsNetworkHarmonic c u ↔
      (∀ x, Summable fun y ↦ c x y * |u y|) ∧
        (∀ x, ∑' y, c x y * u y = networkWeight c x * u x) := by
  have hprob_eq : ∀ x y (r : ℝ), networkProb c x y * r = (networkWeight c x)⁻¹ * (c x y * r) := by
    intro x y r
    rw [networkProb_def]
    ring
  refine and_congr (forall_congr' fun x ↦ ?_) (forall_congr' fun x ↦ ?_)
  · simp_rw [hprob_eq x]
    exact ⟨fun h ↦ by simpa [hc.networkWeight_ne_zero x] using h.mul_left (networkWeight c x),
      fun h ↦ h.mul_left (networkWeight c x)⁻¹⟩
  · simp_rw [hprob_eq x, tsum_mul_left]
    have hw := hc.networkWeight_ne_zero x
    constructor
    · intro h
      calc
        ∑' y, c x y * u y = networkWeight c x * ((networkWeight c x)⁻¹ * ∑' y, c x y * u y) := by
          rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
        _ = networkWeight c x * u x := by rw [h]
    · intro h
      rw [h, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]

/-- A strictly positive function `u` satisfying $\sum_y c(x, y) u(y) = \pi(x) u(x)$ at every vertex
is automatically summable against `c x` and harmonic for `c`. -/
theorem isNetworkHarmonic_of_pos_tsum_eq (hc : IsNetwork c) (hpos : ∀ x, 0 < u x)
    (htsum : ∀ x, ∑' y, c x y * u y = networkWeight c x * u x) :
    IsNetworkHarmonic c u := by
  rw [isNetworkHarmonic_iff_conductance hc]
  refine ⟨fun x ↦ ?_, htsum⟩
  have hsum : Summable fun y ↦ c x y * u y := by
    by_contra hns
    have hzero : ∑' y, c x y * u y = 0 := tsum_eq_zero_of_not_summable hns
    have hgt : 0 < networkWeight c x * u x := mul_pos (hc.networkWeight_pos x) (hpos x)
    linarith [htsum x]
  simpa only [abs_of_pos (hpos _)] using hsum

end HarmonicProps

/-- Extended nonnegative Dirichlet energy
$\mathcal{E}_c(f) = \frac{1}{2} \sum_{x, y} c(x, y) (f(x) - f(y))^2 \in [0, \infty]$. -/
noncomputable def networkEnergy (c : V → V → ℝ) (f : V → ℝ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∑' p : V × V, ENNReal.ofReal (c p.1 p.2 * (f p.1 - f p.2) ^ 2)

/-- Unfolding characterization of `networkEnergy`. -/
theorem networkEnergy_def (c : V → V → ℝ) (f : V → ℝ) :
    networkEnergy c f =
      (2 : ℝ≥0∞)⁻¹ * ∑' p : V × V, ENNReal.ofReal (c p.1 p.2 * (f p.1 - f p.2) ^ 2) := by
  rfl

/-- Real-valued Dirichlet energy
$\mathcal{E}_c(f) = \frac{1}{2} \sum_{x, y} c(x, y) (f(x) - f(y))^2$. -/
noncomputable def networkEnergyReal (c : V → V → ℝ) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' p : V × V, c p.1 p.2 * (f p.1 - f p.2) ^ 2

/-- Unfolding characterization of `networkEnergyReal`. -/
theorem networkEnergyReal_def (c : V → V → ℝ) (f : V → ℝ) :
    networkEnergyReal c f = (1 / 2 : ℝ) * ∑' p : V × V, c p.1 p.2 * (f p.1 - f p.2) ^ 2 := by
  rfl

/-! ### Green's identity and finite-support energy -/

section GreenIdentity

variable {c : V → V → ℝ}

private theorem summable_of_support_finite {g : V → ℝ} (hg : (Function.support g).Finite) :
    Summable g :=
  summable_of_ne_finset_zero fun _ hx ↦
    Classical.not_not.mp fun hgx ↦ hx (hg.mem_toFinset.mpr hgx)

private theorem summable_conductance_mul_abs_of_support_finite {f : V → ℝ}
    (hf : (Function.support f).Finite) (x : V) :
    Summable fun y ↦ c x y * |f y| := by
  refine summable_of_support_finite (hf.subset fun y hy ↦ ?_)
  intro hfy
  exact hy (by simp [hfy])

private theorem summable_half_green (hc : IsNetwork c) {u w : V → ℝ}
    (hu : (Function.support u).Finite) (hw : ∀ x, Summable fun y ↦ c x y * |w y|) :
    Summable fun p : V × V ↦ c p.1 p.2 * u p.1 * (w p.1 - w p.2) := by
  let B : V × V → ℝ := fun p ↦ |u p.1| * (c p.1 p.2 * |w p.1| + c p.1 p.2 * |w p.2|)
  have hB_nonneg : 0 ≤ B := fun p ↦ by
    dsimp only [B]
    exact mul_nonneg (abs_nonneg _)
      (add_nonneg (mul_nonneg (hc.nonneg p.1 p.2) (abs_nonneg _))
        (mul_nonneg (hc.nonneg p.1 p.2) (abs_nonneg _)))
  have hB_row : ∀ x, Summable fun y ↦ B (x, y) := fun x ↦
    (((hc.summable x).mul_right |w x|).add (hw x)).mul_left |u x|
  have hB_col : Summable fun x ↦ ∑' y, B (x, y) := by
    refine summable_of_support_finite (hu.subset fun x hx hux ↦ hx ?_)
    simp [B, hux]
  have hB_sum : Summable B := (summable_prod_of_nonneg hB_nonneg).mpr ⟨hB_row, hB_col⟩
  refine Summable.of_norm_bounded hB_sum fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hc.nonneg p.1 p.2)]
  calc
    c p.1 p.2 * |u p.1| * |w p.1 - w p.2|
      ≤ c p.1 p.2 * |u p.1| * (|w p.1| + |w p.2|) :=
        mul_le_mul_of_nonneg_left (abs_sub (w p.1) (w p.2))
          (mul_nonneg (hc.nonneg p.1 p.2) (abs_nonneg _))
    _ = B p := by dsimp only [B]; ring

/-- Absolute summability of the double series in Green's identity when `u` is finitely supported
and `y ↦ c x y * |w y|` is summable for every `x`. -/
theorem summable_abs_green_identity (hc : IsNetwork c) {u w : V → ℝ}
    (hu : (Function.support u).Finite) (hw : ∀ x, Summable fun y ↦ c x y * |w y|) :
    Summable fun p : V × V ↦ |c p.1 p.2 * (u p.1 - u p.2) * (w p.1 - w p.2)| := by
  have hg₁ := summable_half_green hc hu hw
  have hg₂ : Summable fun p : V × V ↦ c p.1 p.2 * u p.2 * (w p.1 - w p.2) := by
    have hswap := hg₁.prod_symm
    have heq : (fun p : V × V ↦ c p.1 p.2 * u p.2 * (w p.1 - w p.2)) =
        fun p : V × V ↦ -(c p.2 p.1 * u p.2 * (w p.2 - w p.1)) := by
      funext p
      rw [hc.symm p.1 p.2]
      ring
    rw [heq]
    exact hswap.neg
  have hdiff : ∀ p : V × V, c p.1 p.2 * (u p.1 - u p.2) * (w p.1 - w p.2) =
      c p.1 p.2 * u p.1 * (w p.1 - w p.2) - c p.1 p.2 * u p.2 * (w p.1 - w p.2) :=
    fun _ ↦ by ring
  simp_rw [hdiff]
  exact (hg₁.sub hg₂).abs

/-- Unconditional summability of the double series in Green's identity. -/
theorem summable_green_identity (hc : IsNetwork c) {u w : V → ℝ}
    (hu : (Function.support u).Finite) (hw : ∀ x, Summable fun y ↦ c x y * |w y|) :
    Summable fun p : V × V ↦ c p.1 p.2 * (u p.1 - u p.2) * (w p.1 - w p.2) :=
  (summable_abs_green_identity hc hu hw).of_abs

/-- Green's identity on a network with long-range jumps: for finitely supported `u` and any `w`
with $\sum_y c(x, y) |w(y)| < \infty$ at every vertex,
$\frac{1}{2} \sum_{x, y} c(x, y) (u(x) - u(y)) (w(x) - w(y))
= \sum_x u(x) \sum_y c(x, y) (w(x) - w(y))$. -/
theorem green_identity (hc : IsNetwork c) {u w : V → ℝ}
    (hu : (Function.support u).Finite) (hw : ∀ x, Summable fun y ↦ c x y * |w y|) :
    (1 / 2 : ℝ) * ∑' p : V × V, c p.1 p.2 * (u p.1 - u p.2) * (w p.1 - w p.2) =
      ∑' x : V, u x * ∑' y : V, c x y * (w x - w y) := by
  let g₁ : V × V → ℝ := fun p ↦ c p.1 p.2 * u p.1 * (w p.1 - w p.2)
  let g₂ : V × V → ℝ := fun p ↦ c p.1 p.2 * u p.2 * (w p.1 - w p.2)
  have hg₁ : Summable g₁ := summable_half_green hc hu hw
  have hg₂_eq : g₂ = fun p : V × V ↦ -g₁ p.swap := by
    funext p
    simp only [g₁, g₂, Prod.fst_swap, Prod.snd_swap, hc.symm p.1 p.2]
    ring
  have hg₂ : Summable g₂ := by
    rw [hg₂_eq]
    exact hg₁.prod_symm.neg
  have hsplit : (fun p : V × V ↦ c p.1 p.2 * (u p.1 - u p.2) * (w p.1 - w p.2)) =
      fun p ↦ g₁ p - g₂ p := by
    funext p
    simp only [g₁, g₂]
    ring
  have htsum_g₂ : ∑' p, g₂ p = -∑' p, g₁ p := by
    rw [hg₂_eq, tsum_neg]
    congr 1
    exact (Equiv.prodComm V V).tsum_eq g₁
  rw [hsplit, hg₁.tsum_sub hg₂, htsum_g₂]
  have hhalf : (1 / 2 : ℝ) * (∑' p, g₁ p - -∑' p, g₁ p) = ∑' p, g₁ p := by ring
  rw [hhalf, hg₁.tsum_prod]
  refine tsum_congr fun x ↦ ?_
  have hfactor : (fun y : V ↦ g₁ (x, y)) = fun y ↦ u x * (c x y * (w x - w y)) := by
    funext y
    simp only [g₁]
    ring
  rw [hfactor, tsum_mul_left]

private theorem tsum_conductance_mul_sub (hc : IsNetwork c) {w : V → ℝ} (x : V)
    (hwx : Summable fun y ↦ c x y * |w y|) :
    ∑' y : V, c x y * (w x - w y) = networkWeight c x * w x - ∑' y : V, c x y * w y := by
  have hw_sum : Summable fun y ↦ c x y * w y := by
    refine Summable.of_norm_bounded hwx fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc.nonneg x y)]
  have hsub : (fun y : V ↦ c x y * (w x - w y)) = fun y ↦ c x y * w x - c x y * w y := by
    funext y
    ring
  rw [hsub, ((hc.summable x).mul_right (w x)).tsum_sub hw_sum, tsum_mul_right, networkWeight_def]

private theorem tsum_conductance_mul_sub_eq_prob (hc : IsNetwork c) {w : V → ℝ} (x : V)
    (hwx : Summable fun y ↦ c x y * |w y|) :
    ∑' y : V, c x y * (w x - w y) =
      networkWeight c x * (w x - ∑' y : V, networkProb c x y * w y) := by
  rw [tsum_conductance_mul_sub hc x hwx]
  have hprob : (fun y : V ↦ networkProb c x y * w y) =
      fun y ↦ (networkWeight c x)⁻¹ * (c x y * w y) := by
    funext y
    rw [networkProb_def]
    ring
  rw [hprob, tsum_mul_left, mul_sub, ← mul_assoc,
    mul_inv_cancel₀ (hc.networkWeight_ne_zero x), one_mul]

/-- For a finitely supported function `f` on a network `c`, the double series defining
`networkEnergyReal c f` is summable. -/
theorem summable_networkEnergyReal (hc : IsNetwork c) {f : V → ℝ}
    (hf : (Function.support f).Finite) :
    Summable fun p : V × V ↦ c p.1 p.2 * (f p.1 - f p.2) ^ 2 := by
  have h := summable_green_identity hc hf (summable_conductance_mul_abs_of_support_finite hf)
  simpa only [sq, mul_assoc] using h

/-- The real Dirichlet energy of any function on a network is nonnegative. -/
theorem networkEnergyReal_nonneg (hc : IsNetwork c) (f : V → ℝ) :
    0 ≤ networkEnergyReal c f := by
  rw [networkEnergyReal_def]
  exact mul_nonneg (by positivity)
    (tsum_nonneg fun p ↦ mul_nonneg (hc.nonneg p.1 p.2) (sq_nonneg _))

/-- For a finitely supported function `f` on a network `c`, the `ℝ≥0∞`-valued energy coincides
with `ENNReal.ofReal` of `networkEnergyReal c f`. -/
theorem networkEnergy_eq_ofReal (hc : IsNetwork c) {f : V → ℝ}
    (hf : (Function.support f).Finite) :
    networkEnergy c f = ENNReal.ofReal (networkEnergyReal c f) := by
  have hnonneg : ∀ p : V × V, 0 ≤ c p.1 p.2 * (f p.1 - f p.2) ^ 2 :=
    fun p ↦ mul_nonneg (hc.nonneg p.1 p.2) (sq_nonneg _)
  rw [networkEnergy_def, networkEnergyReal_def, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_tsum_of_nonneg hnonneg (summable_networkEnergyReal hc hf)]
  congr 1
  rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

/-- Every finitely supported function on a network has finite Dirichlet energy. -/
theorem networkEnergy_lt_top (hc : IsNetwork c) {f : V → ℝ}
    (hf : (Function.support f).Finite) :
    networkEnergy c f < ⊤ := by
  rw [networkEnergy_eq_ofReal hc hf]
  exact ENNReal.ofReal_lt_top

/-- On a linearly ordered vertex set, the restriction of the energy summand to strictly ordered
pairs `p.1 < p.2` is summable for every finitely supported `f`. -/
theorem summable_networkEnergyReal_lt [LinearOrder V] (hc : IsNetwork c) {f : V → ℝ}
    (hf : (Function.support f).Finite) :
    Summable fun p : {p : V × V // p.1 < p.2} ↦ c p.1.1 p.1.2 * (f p.1.1 - f p.1.2) ^ 2 :=
  (summable_networkEnergyReal hc hf).comp_injective Subtype.val_injective

/-- On a linearly ordered vertex set, the factor `1 / 2` in `networkEnergyReal c f` cancels against
symmetry of the conductances to give the sum over strictly ordered pairs `p.1 < p.2`. -/
theorem networkEnergyReal_eq_tsum_lt [LinearOrder V] (hc : IsNetwork c) {f : V → ℝ}
    (hf : (Function.support f).Finite) :
    networkEnergyReal c f =
      ∑' p : {p : V × V // p.1 < p.2}, c p.1.1 p.1.2 * (f p.1.1 - f p.1.2) ^ 2 := by
  classical
  let g : V × V → ℝ := fun p ↦ c p.1 p.2 * (f p.1 - f p.2) ^ 2
  let U : Set (V × V) := {p : V × V | p.1 < p.2}
  have hg : Summable g := summable_networkEnergyReal hc hf
  have hgU : Summable (U.indicator g) := by
    refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) hg
    · by_cases hp : p ∈ U <;>
        simp [hp, g, mul_nonneg (hc.nonneg p.1 p.2) (sq_nonneg _)]
    · by_cases hp : p ∈ U <;>
        simp [hp, g, mul_nonneg (hc.nonneg p.1 p.2) (sq_nonneg _)]
  have hsplit : g = fun p ↦ U.indicator g p + U.indicator g p.swap := by
    funext p
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · have hnot : p.swap ∉ U := not_lt.mpr hlt.le
      simp [U, hlt, Set.mem_ofPred_eq] at hnot ⊢
      simp [hnot]
    · simp [U, g, heq, hc.diag]
    · have hnot : p ∉ U := not_lt.mpr hgt.le
      have hmem : p.swap ∈ U := hgt
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add]
      simp only [g, Prod.fst_swap, Prod.snd_swap, hc.symm p.1 p.2]
      ring
  have hswap_sum : ∑' p : V × V, U.indicator g p.swap = ∑' p : V × V, U.indicator g p :=
    (Equiv.prodComm V V).tsum_eq (U.indicator g)
  have hhalf : (1 / 2 : ℝ) * (∑' p : V × V, U.indicator g p + ∑' p : V × V, U.indicator g p) =
      ∑' p : V × V, U.indicator g p := by ring
  rw [networkEnergyReal_def, show (fun p : V × V ↦ c p.1 p.2 * (f p.1 - f p.2) ^ 2) = g from rfl,
    hsplit, hgU.tsum_add hgU.prod_symm, hswap_sum, hhalf, ← tsum_subtype U g]
  rfl

end GreenIdentity

/-! ### Doob transform: algebraic and energy properties -/

section DoobAlgebraic

/-- Doob $h$-transformed conductances $c^h(x, y) = c(x, y) h(x) h(y)$. -/
def doobNetwork (c : V → V → ℝ) (h : V → ℝ) (x y : V) : ℝ :=
  c x y * h x * h y

/-- Unfolding characterization of `doobNetwork`. -/
theorem doobNetwork_def (c : V → V → ℝ) (h : V → ℝ) (x y : V) :
    doobNetwork c h x y = c x y * h x * h y := by
  rfl

/-- Evaluation of `doobNetwork` at `(x, y)`. -/
@[simp, grind =]
theorem doobNetwork_apply (c : V → V → ℝ) (h : V → ℝ) (x y : V) :
    doobNetwork c h x y = c x y * h x * h y := by
  rfl

section DoobProps

variable {c : V → V → ℝ} {h : V → ℝ}

/-- Vertex weight of the Doob-transformed network: $\pi^h(x) = \pi(x) h(x)^2$. -/
theorem networkWeight_doobNetwork (hc : IsNetwork c) (hh : IsNetworkHarmonic c h) (x : V) :
    networkWeight (doobNetwork c h) x = networkWeight c x * h x ^ 2 := by
  have hcond := (isNetworkHarmonic_iff_conductance hc).mp hh
  have hfactor : (fun y ↦ doobNetwork c h x y) = fun y ↦ h x * (c x y * h y) := by
    funext y
    simp only [doobNetwork_apply]
    ring
  rw [networkWeight_def, hfactor, tsum_mul_left, hcond.2 x]
  ring

/-- For a positive harmonic function `h` on a network `c`, the Doob transform `doobNetwork c h`
is again a network. -/
theorem isNetwork_doobNetwork (hc : IsNetwork c) (hpos : ∀ x, 0 < h x)
    (hh : IsNetworkHarmonic c h) :
    IsNetwork (doobNetwork c h) := by
  have hcond := (isNetworkHarmonic_iff_conductance hc).mp hh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [doobNetwork_apply, hc.symm x y]
    ring
  · intro x y
    exact mul_nonneg (mul_nonneg (hc.nonneg x y) (hpos x).le) (hpos y).le
  · intro x
    simp [doobNetwork_apply, hc.diag x]
  · intro x
    have hsum : Summable fun y ↦ c x y * h y := by
      simpa only [abs_of_pos (hpos _)] using hcond.1 x
    have hfactor : doobNetwork c h x = fun y ↦ h x * (c x y * h y) := by
      funext y
      simp only [doobNetwork_apply]
      ring
    rw [hfactor]
    exact hsum.mul_left (h x)
  · intro x
    rw [← networkWeight_def, networkWeight_doobNetwork hc hh x]
    exact mul_pos (hc.networkWeight_pos x) (sq_pos_of_pos (hpos x))

/-- One-step transition probabilities of the Doob-transformed network:
$P^h(x, y) = P(x, y) h(y) / h(x)$. -/
theorem networkProb_doobNetwork (hc : IsNetwork c) (hpos : ∀ x, 0 < h x)
    (hh : IsNetworkHarmonic c h) (x y : V) :
    networkProb (doobNetwork c h) x y = networkProb c x y * h y / h x := by
  rw [networkProb_def, networkWeight_doobNetwork hc hh x, doobNetwork_apply, networkProb_def]
  have hw := hc.networkWeight_ne_zero x
  have hhx := (hpos x).ne'
  field_simp

/-- On the Doob-transformed network $c^h$, the reciprocal function $1 / h$ is harmonic. -/
theorem isNetworkHarmonic_inv_doobNetwork (hc : IsNetwork c) (hpos : ∀ x, 0 < h x)
    (hh : IsNetworkHarmonic c h) :
    IsNetworkHarmonic (doobNetwork c h) (fun x ↦ 1 / h x) := by
  have hterm : ∀ x y,
      networkProb (doobNetwork c h) x y * (1 / h y) = networkProb c x y * (1 / h x) := by
    intro x y
    rw [networkProb_doobNetwork hc hpos hh x y]
    have hhx := (hpos x).ne'
    have hhy := (hpos y).ne'
    field_simp
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have habs : (fun y ↦ networkProb (doobNetwork c h) x y * |1 / h y|) =
        fun y ↦ networkProb c x y * (1 / h x) := by
      funext y
      rw [abs_of_pos (one_div_pos.mpr (hpos y)), hterm x y]
    rw [habs]
    exact (summable_networkProb hc x).mul_right (1 / h x)
  · simp_rw [hterm]
    rw [tsum_mul_right, tsum_networkProb_eq_one hc x, one_mul]

/-- Doob energy identity (real form): $\mathcal{E}_c(h \varphi) = \mathcal{E}_{c^h}(\varphi)$ for
every finitely supported $\varphi : V \to \mathbb{R}$. -/
theorem networkEnergyReal_mul_eq_doobNetwork (hc : IsNetwork c) (hpos : ∀ x, 0 < h x)
    (hh : IsNetworkHarmonic c h) {φ : V → ℝ} (hφ : (Function.support φ).Finite) :
    networkEnergyReal c (fun x ↦ h x * φ x) = networkEnergyReal (doobNetwork c h) φ := by
  have hdoob := isNetwork_doobNetwork hc hpos hh
  have hcond := (isNetworkHarmonic_iff_conductance hc).mp hh
  let u : V → ℝ := fun x ↦ h x * φ x ^ 2
  have hu : (Function.support u).Finite := by
    refine hφ.subset fun x hx hφx ↦ hx ?_
    simp [u, hφx]
  have hdecomp : (fun p : V × V ↦ c p.1 p.2 * (h p.1 * φ p.1 - h p.2 * φ p.2) ^ 2) =
      fun p ↦ doobNetwork c h p.1 p.2 * (φ p.1 - φ p.2) ^ 2 +
        c p.1 p.2 * (u p.1 - u p.2) * (h p.1 - h p.2) := by
    funext p
    simp only [doobNetwork_apply, u]
    ring
  have hs₁ := summable_networkEnergyReal hdoob hφ
  have hs₂ := summable_green_identity hc hu hcond.1
  rw [networkEnergyReal_def, hdecomp, hs₁.tsum_add hs₂, mul_add, ← networkEnergyReal_def,
    green_identity hc hu hcond.1]
  have hzero : ∑' x : V, u x * ∑' y : V, c x y * (h x - h y) = 0 := by
    have hterm : ∀ x : V, u x * ∑' y : V, c x y * (h x - h y) = 0 := by
      intro x
      rw [tsum_conductance_mul_sub hc x (hcond.1 x), hcond.2 x, sub_self, mul_zero]
    simp [hterm]
  rw [hzero, add_zero]

/-- Doob energy identity (`ℝ≥0∞` form): $\mathcal{E}_c(h \varphi) = \mathcal{E}_{c^h}(\varphi)$ for
every finitely supported $\varphi : V \to \mathbb{R}$. -/
theorem networkEnergy_mul_eq_doobNetwork (hc : IsNetwork c) (hpos : ∀ x, 0 < h x)
    (hh : IsNetworkHarmonic c h) {φ : V → ℝ} (hφ : (Function.support φ).Finite) :
    networkEnergy c (fun x ↦ h x * φ x) = networkEnergy (doobNetwork c h) φ := by
  have hhφ : (Function.support fun x ↦ h x * φ x).Finite := by
    refine hφ.subset fun x hx hφx ↦ hx ?_
    simp [hφx]
  rw [networkEnergy_eq_ofReal hc hhφ,
    networkEnergy_eq_ofReal (isNetwork_doobNetwork hc hpos hh) hφ,
    networkEnergyReal_mul_eq_doobNetwork hc hpos hh hφ]

end DoobProps

end DoobAlgebraic

end Algebraic

/-! ### Markov kernel, walk law, recurrence, Dirichlet principle, Liouville, and Doob walk -/

section PathSpaceHelpers

private theorem setOf_hittingAfter_one_ne_top_eq {V : Type*} (x : V) :
    {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {x} 1 ω ≠ ⊤} =
      {ω : ℕ → V | ∃ t ≥ 1, ω t = x} := by
  ext ω
  simp only [Set.mem_ofPred_eq, ne_eq, hittingAfter_eq_top_iff, Set.mem_singleton_iff]
  push Not
  rfl

private theorem measurableSet_exists_return {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (x : V) :
    MeasurableSet {ω : ℕ → V | ∃ t ≥ 1, ω t = x} := by
  rw [← setOf_hittingAfter_one_ne_top_eq x]
  exact measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton x) 1

private theorem compl_exists_return_eq_no_return {V : Type*} (x : V) :
    {ω : ℕ → V | ∃ t ≥ 1, ω t = x}ᶜ = {ω : ℕ → V | ∀ t ≥ 1, ω t ≠ x} := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  push Not
  rfl

private theorem measurableSet_hittingAfter_lt {V : Type*} [MeasurableSpace V] {S₁ S₂ : Set V}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) :
    MeasurableSet {ω : ℕ → V |
      hittingAfter (fun t ω ↦ ω t) S₁ 0 ω < hittingAfter (fun t ω ↦ ω t) S₂ 0 ω} := by
  have heq : {ω : ℕ → V |
      hittingAfter (fun t ω ↦ ω t) S₁ 0 ω < hittingAfter (fun t ω ↦ ω t) S₂ 0 ω} =
      ⋃ n : ℕ, ({ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) S₁ 0 ω ≤ n} ∩
        {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) S₂ 0 ω ≤ n}ᶜ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
    set a := hittingAfter (fun t (ω : ℕ → V) ↦ ω t) S₁ 0 ω
    set b := hittingAfter (fun t (ω : ℕ → V) ↦ ω t) S₂ 0 ω
    cases a using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      cases b using WithTop.recTopCoe with
      | top =>
        simp only [WithTop.coe_lt_top, Nat.cast_withTop, WithTop.coe_le_coe, top_le_iff,
          WithTop.coe_ne_top, not_false_eq_true, and_true, true_iff]
        exact ⟨m, le_rfl⟩
      | coe k =>
        simp only [Nat.cast_withTop, WithTop.coe_lt_coe, WithTop.coe_le_coe, not_le]
        exact ⟨fun hmk ↦ ⟨m, le_rfl, hmk⟩, fun ⟨n, hmn, hnk⟩ ↦ lt_of_le_of_lt hmn hnk⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hm₁ := Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hS₁ n
  have hm₂ := Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hS₂ n
  exact (Filtration.piLE.le n _ hm₁).inter (Filtration.piLE.le n _ hm₂).compl

private theorem hittingAfter_zero_lt_iff_shift {V : Type*} {S₁ S₂ : Set V} {ω : ℕ → V}
    (h₁ : ω 0 ∉ S₁) (h₂ : ω 0 ∉ S₂) :
    hittingAfter (fun t ω ↦ ω t) S₁ 0 ω < hittingAfter (fun t ω ↦ ω t) S₂ 0 ω ↔
      hittingAfter (fun t ω ↦ ω t) S₁ 0 ((shift V)^[1] ω) <
        hittingAfter (fun t ω ↦ ω t) S₂ 0 ((shift V)^[1] ω) := by
  have hstep : ∀ (S : Set V), ω 0 ∉ S → ∀ n : ℕ,
      (hittingAfter (fun t ω ↦ ω t) S 0 ((shift V)^[1] ω) ≤ n ↔
        hittingAfter (fun t ω ↦ ω t) S 0 ω ≤ (n + 1 : ℕ)) := by
    intro S h0 n
    simp only [Nat.cast_withTop, hittingAfter_le_iff, Set.mem_Icc, zero_le, true_and,
      shift_iterate_apply]
    constructor
    · rintro ⟨j, hjn, hjS⟩
      exact ⟨j + 1, Nat.succ_le_succ hjn, hjS⟩
    · rintro ⟨j, hjn, hjS⟩
      cases j with
      | zero => exact False.elim (h0 hjS)
      | succ j => exact ⟨j, Nat.le_of_succ_le_succ hjn, hjS⟩
  have hchar : ∀ (u : ℕ → V),
      (hittingAfter (fun t ω ↦ ω t) S₁ 0 u < hittingAfter (fun t ω ↦ ω t) S₂ 0 u) ↔
        ∃ n : ℕ, hittingAfter (fun t ω ↦ ω t) S₁ 0 u ≤ n ∧
          ¬ hittingAfter (fun t ω ↦ ω t) S₂ 0 u ≤ n := by
    intro u
    set a := hittingAfter (fun t (ω : ℕ → V) ↦ ω t) S₁ 0 u
    set b := hittingAfter (fun t (ω : ℕ → V) ↦ ω t) S₂ 0 u
    cases a using WithTop.recTopCoe with
    | top => simp
    | coe m =>
      cases b using WithTop.recTopCoe with
      | top =>
        simp only [WithTop.coe_lt_top, Nat.cast_withTop, WithTop.coe_le_coe, top_le_iff,
          WithTop.coe_ne_top, not_false_eq_true, and_true, true_iff]
        exact ⟨m, le_rfl⟩
      | coe k =>
        simp only [Nat.cast_withTop, WithTop.coe_lt_coe, WithTop.coe_le_coe, not_le]
        exact ⟨fun hmk ↦ ⟨m, le_rfl, hmk⟩, fun ⟨n, hmn, hnk⟩ ↦ lt_of_le_of_lt hmn hnk⟩
  rw [hchar ω, hchar ((shift V)^[1] ω)]
  constructor
  · rintro ⟨n, hn₁, hn₂⟩
    cases n with
    | zero =>
      rw [Nat.cast_withTop, hittingAfter_le_iff] at hn₁
      obtain ⟨j, ⟨_, hj0⟩, hjS⟩ := hn₁
      rw [Nat.le_zero.mp hj0] at hjS
      exact False.elim (h₁ hjS)
    | succ n =>
      exact ⟨n, (hstep S₁ h₁ n).mpr hn₁, fun h ↦ hn₂ ((hstep S₂ h₂ n).mp h)⟩
  · rintro ⟨n, hn₁, hn₂⟩
    exact ⟨n + 1, (hstep S₁ h₁ n).mp hn₁, fun h ↦ hn₂ ((hstep S₂ h₂ n).mpr h)⟩

end PathSpaceHelpers

section Walk

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Transition kernel of the random walk on `c`: when `IsNetwork c`, the discrete probability
measure $\sum_y P(x, y) \delta_y$; otherwise $\delta_x$ so that the kernel is unconditionally
Markov. -/
noncomputable def networkKernel (c : V → V → ℝ) : Kernel V V :=
  Kernel.ofFunOfCountable fun x ↦
    @ite _ (IsNetwork c) (Classical.propDecidable _)
      (Measure.sum fun y : V ↦ ENNReal.ofReal (networkProb c x y) • Measure.dirac y)
      (Measure.dirac x)

/-- `networkKernel c` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelNetworkKernel (c : V → V → ℝ) : IsMarkovKernel (networkKernel c) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure
      (@ite _ (IsNetwork c) (Classical.propDecidable _)
        (Measure.sum fun y : V ↦ ENNReal.ofReal (networkProb c x y) • Measure.dirac y)
        (Measure.dirac x))
    split_ifs with hc
    · refine ⟨?_⟩
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp_rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg (networkProb_nonneg hc x) (summable_networkProb hc x),
        tsum_networkProb_eq_one hc x, ENNReal.ofReal_one]
    · infer_instance

/-- One-step mass of `networkKernel c` on a singleton `{y}`. -/
@[simp, grind =]
theorem networkKernel_apply_singleton {c : V → V → ℝ} (hc : IsNetwork c) (x y : V) :
    networkKernel c x {y} = ENNReal.ofReal (networkProb c x y) := by
  change (@ite _ (IsNetwork c) (Classical.propDecidable _)
      (Measure.sum fun z : V ↦ ENNReal.ofReal (networkProb c x z) • Measure.dirac z)
      (Measure.dirac x)) {y} = _
  rw [ite_eq_left hc, Measure.sum_apply _ (measurableSet_singleton y), tsum_eq_single y]
  · simp [Measure.dirac_apply' y (measurableSet_singleton y)]
  · intro z hzy
    simp [Measure.dirac_apply' z (measurableSet_singleton y), hzy]

/-- Real-valued one-step mass of `networkKernel c` on a singleton `{y}`. -/
@[simp, grind =]
theorem networkKernel_real_singleton {c : V → V → ℝ} (hc : IsNetwork c) (x y : V) :
    (networkKernel c x).real {y} = networkProb c x y := by
  rw [measureReal_def, networkKernel_apply_singleton hc x y,
    ENNReal.toReal_ofReal (networkProb_nonneg hc x y)]

private theorem lintegral_networkKernel {c : V → V → ℝ} (hc : IsNetwork c) (x : V)
    (g : V → ℝ≥0∞) :
    ∫⁻ y, g y ∂networkKernel c x = ∑' y, ENNReal.ofReal (networkProb c x y) * g y := by
  have hker : networkKernel c x =
      Measure.sum fun y : V ↦ ENNReal.ofReal (networkProb c x y) • Measure.dirac y := by
    change @ite _ (IsNetwork c) (Classical.propDecidable _) _ _ = _
    exact ite_eq_left hc
  rw [hker, lintegral_sum_measure]
  refine tsum_congr fun y ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- If every off-diagonal conductance of a network is strictly positive, its walk kernel is
irreducible with respect to the counting measure. -/
theorem isIrreducible_networkKernel_of_pos_of_ne {c : V → V → ℝ} (hc : IsNetwork c)
    (hpos : ∀ x y, x ≠ y → 0 < c x y) :
    Kernel.IsIrreducible Measure.count (networkKernel c) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  by_cases hxy : x = y
  · subst hxy
    exact Kernel.Reaches.refl x
  · refine Kernel.reaches_of_pos ?_
    rw [networkKernel_apply_singleton hc x y, ENNReal.ofReal_pos]
    exact div_pos (hpos x y hxy) (hc.networkWeight_pos x)

/-- Path law $P_x$ on `ℕ → V` of the homogeneous Markov chain with kernel `networkKernel c`
started at `x`. -/
noncomputable def networkWalkLaw (c : V → V → ℝ) (x : V) : Measure (ℕ → V) :=
  markovChainLaw (Measure.dirac x) (networkKernel c)

/-- Unfolding characterization of `networkWalkLaw`. -/
theorem networkWalkLaw_def (c : V → V → ℝ) (x : V) :
    networkWalkLaw c x = markovChainLaw (Measure.dirac x) (networkKernel c) := by
  rfl

/-- `networkWalkLaw c x` is a probability measure on path space `ℕ → V`. -/
instance instIsProbabilityMeasureNetworkWalkLaw (c : V → V → ℝ) (x : V) :
    IsProbabilityMeasure (networkWalkLaw c x) :=
  inferInstanceAs (IsProbabilityMeasure (markovChainLaw (Measure.dirac x) (networkKernel c)))

/-- Walk recurrence on `c`: every state is recurrent for `networkKernel c`. -/
def IsRecurrentWalk (c : V → V → ℝ) : Prop :=
  ∀ x : V, (networkKernel c).IsRecurrent x

/-- Unfolding characterization of `IsRecurrentWalk`. -/
theorem isRecurrentWalk_def (c : V → V → ℝ) :
    IsRecurrentWalk c ↔ ∀ x : V, (networkKernel c).IsRecurrent x :=
  Iff.rfl

/-- State `x` is recurrent iff the walk started at `x` returns to `x` at some time `t ≥ 1` with
probability `1`. -/
theorem isRecurrent_networkKernel_iff_exists_return (c : V → V → ℝ) (x : V) :
    (networkKernel c).IsRecurrent x ↔
      networkWalkLaw c x {ω : ℕ → V | ∃ t ≥ 1, ω t = x} = 1 := by
  rw [Kernel.isRecurrent_iff, ← networkWalkLaw_def, setOf_hittingAfter_one_ne_top_eq]

/-- State `x` is recurrent iff the event of never returning to `x` at times `t ≥ 1` has
probability `0`. -/
theorem isRecurrent_networkKernel_iff_no_return_eq_zero (c : V → V → ℝ) (x : V) :
    (networkKernel c).IsRecurrent x ↔
      networkWalkLaw c x {ω : ℕ → V | ∀ t ≥ 1, ω t ≠ x} = 0 := by
  rw [isRecurrent_networkKernel_iff_exists_return, ← compl_exists_return_eq_no_return x,
    prob_compl_eq_zero_iff (measurableSet_exists_return x)]

/-- State `x` is recurrent iff the real probability of never returning to `x` at times `t ≥ 1`
vanishes. -/
theorem isRecurrent_networkKernel_iff_real_no_return_eq_zero (c : V → V → ℝ) (x : V) :
    (networkKernel c).IsRecurrent x ↔
      (networkWalkLaw c x).real {ω : ℕ → V | ∀ t ≥ 1, ω t ≠ x} = 0 := by
  rw [isRecurrent_networkKernel_iff_no_return_eq_zero, measureReal_eq_zero_iff]

/-- Under counting-measure irreducibility on a nonempty vertex set, recurrence of a single vertex
is equivalent to recurrence of the entire walk. -/
theorem exists_isRecurrent_iff_isRecurrentWalk (c : V → V → ℝ) [Nonempty V]
    [Kernel.IsIrreducible Measure.count (networkKernel c)] :
    (∃ x : V, (networkKernel c).IsRecurrent x) ↔ IsRecurrentWalk c := by
  constructor
  · rintro ⟨x₀, hx₀⟩ x
    exact (Kernel.isRecurrent_iff_isRecurrent x₀ x).mp hx₀
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty V›
    exact ⟨x₀, h x₀⟩

/-! ### Dirichlet principle -/

section Dirichlet

private theorem networkWalkLaw_real_preimage_shift {c : V → V → ℝ} (hc : IsNetwork c)
    {E : Set (ℕ → V)} (hE : MeasurableSet E) (x : V) :
    (networkWalkLaw c x).real ((shift V)^[1] ⁻¹' E) =
      ∑' y : V, networkProb c x y * (networkWalkLaw c y).real E := by
  have hmap : networkWalkLaw c x ((shift V)^[1] ⁻¹' E) =
      markovChainLaw (networkKernel c x) (networkKernel c) E := by
    rw [networkWalkLaw_def, ← Measure.map_apply (measurable_shift_iterate 1) hE,
      Measure.markovChainLaw_map_shift_iterate, pow_one,
      Measure.dirac_bind (networkKernel c).measurable]
  have hbind : markovChainLaw (networkKernel c x) (networkKernel c) E =
      ∑' y : V, ENNReal.ofReal (networkProb c x y * (networkWalkLaw c y).real E) := by
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hE (Kernel.aemeasurable _),
      lintegral_networkKernel hc x]
    refine tsum_congr fun y ↦ ?_
    rw [Kernel.markovChainKernel_apply, ← networkWalkLaw_def,
      ENNReal.ofReal_mul (networkProb_nonneg hc x y), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hle_one : ∀ y : V, (networkWalkLaw c y).real E ≤ 1 := fun y ↦ by
    rw [measureReal_def]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hsum : Summable fun y : V ↦ networkProb c x y * (networkWalkLaw c y).real E := by
    refine Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (networkProb_nonneg hc x y) measureReal_nonneg)
      (fun y ↦ mul_le_of_le_one_right (networkProb_nonneg hc x y) (hle_one y))
      (summable_networkProb hc x)
  have hnonneg : ∀ y : V, 0 ≤ networkProb c x y * (networkWalkLaw c y).real E :=
    fun y ↦ mul_nonneg (networkProb_nonneg hc x y) measureReal_nonneg
  rw [measureReal_def, hmap, hbind, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum,
    ENNReal.toReal_ofReal (tsum_nonneg hnonneg)]

/-- Dirichlet principle (real form): for any network `c`, vertex `x₀ : V`, and finitely supported
function `f : V → ℝ` with `f x₀ = 1`,
$\pi(x_0) P_{x_0}[X_t \ne x_0 \text{ for all } t \ge 1] \le \mathcal{E}_c(f)$. -/
theorem dirichlet_no_return_le_energyReal {c : V → V → ℝ} (hc : IsNetwork c) (x₀ : V)
    {f : V → ℝ} (hf : (Function.support f).Finite) (hfx₀ : f x₀ = 1) :
    networkWeight c x₀ * (networkWalkLaw c x₀).real {ω : ℕ → V | ∀ t ≥ 1, ω t ≠ x₀} ≤
      networkEnergyReal c f := by
  let B : Set V := {x₀} ∪ Function.support f
  have hB_fin : B.Finite := (Set.finite_singleton x₀).union hf
  have hB_meas : MeasurableSet B := hB_fin.countable.measurableSet
  let E : Set (ℕ → V) :=
    {ω : ℕ → V | hittingAfter (fun t ω ↦ ω t) {x₀} 0 ω < hittingAfter (fun t ω ↦ ω t) Bᶜ 0 ω}
  have hE_meas : MeasurableSet E :=
    measurableSet_hittingAfter_lt (measurableSet_singleton x₀) hB_meas.compl
  let h : V → ℝ := fun x ↦ (networkWalkLaw c x).real E
  have hh_x₀ : h x₀ = 1 := by
    have hae : ∀ᵐ ω ∂networkWalkLaw c x₀, ω ∈ E := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (networkKernel c) x₀] with ω hω0
      change hittingAfter (fun t ω ↦ ω t) {x₀} 0 ω < hittingAfter (fun t ω ↦ ω t) Bᶜ 0 ω
      have hle0 : hittingAfter (fun t ω ↦ ω t) {x₀} 0 ω ≤ (0 : ℕ) :=
        hittingAfter_le_of_mem le_rfl (Set.mem_singleton_iff.mpr hω0)
      have h0eq : hittingAfter (fun t ω ↦ ω t) {x₀} 0 ω = (0 : ℕ) :=
        le_antisymm hle0 (le_hittingAfter ω)
      rw [h0eq]
      refine lt_of_le_of_ne (le_hittingAfter ω) fun heq ↦ ?_
      have hleB : hittingAfter (fun t ω ↦ ω t) Bᶜ 0 ω ≤ (0 : ℕ) := heq.symm.le
      rw [Nat.cast_withTop, hittingAfter_le_iff] at hleB
      obtain ⟨j, ⟨_, hj0⟩, hjB⟩ := hleB
      rw [Nat.le_zero.mp hj0, hω0] at hjB
      exact hjB (Set.mem_union_left _ (Set.mem_singleton x₀))
    have hprob : networkWalkLaw c x₀ E = 1 :=
      (prob_compl_eq_zero_iff hE_meas).mp (ae_iff.mp hae)
    simp [h, measureReal_def, hprob]
  have hh_outside : ∀ x, x ∉ B → h x = 0 := by
    intro x hxB
    have hae : ∀ᵐ ω ∂networkWalkLaw c x, ω ∉ E := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (networkKernel c) x] with ω hω0 hmem
      change hittingAfter (fun t ω ↦ ω t) {x₀} 0 ω < hittingAfter (fun t ω ↦ ω t) Bᶜ 0 ω at hmem
      have hle0 : hittingAfter (fun t ω ↦ ω t) Bᶜ 0 ω ≤ (0 : ℕ) :=
        hittingAfter_le_of_mem le_rfl (by simpa [hω0] using hxB)
      exact not_lt_of_ge (hle0.trans (le_hittingAfter ω)) hmem
    have hprob : networkWalkLaw c x E = 0 := by
      have h0 : networkWalkLaw c x {ω : ℕ → V | ¬ ω ∉ E} = 0 := ae_iff.mp hae
      have hsub : E ⊆ {ω : ℕ → V | ¬ ω ∉ E} := fun _ hmem hnot ↦ hnot hmem
      exact measure_mono_null hsub h0
    simp [h, measureReal_def, hprob]
  have hh_supp : (Function.support h).Finite :=
    hB_fin.subset fun x hx ↦ Classical.byContradiction fun hxB ↦ hx (hh_outside x hxB)
  have hh_harm_A : ∀ x, x ∈ B → x ≠ x₀ → ∑' y : V, networkProb c x y * h y = h x := by
    intro x hxB hxx₀
    rw [← networkWalkLaw_real_preimage_shift hc hE_meas x]
    symm
    dsimp only [h]
    rw [measureReal_def, measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (networkKernel c) x] with ω hω0
    exact hittingAfter_zero_lt_iff_shift (S₁ := {x₀}) (S₂ := Bᶜ) (ω := ω)
      (by simpa [hω0] using hxx₀) (by simpa [hω0] using hxB)
  have hno_return_le :
      (networkWalkLaw c x₀).real {ω : ℕ → V | ∀ t ≥ 1, ω t ≠ x₀} ≤
        h x₀ - ∑' y : V, networkProb c x₀ y * h y := by
    rw [hh_x₀, ← networkWalkLaw_real_preimage_shift hc hE_meas x₀]
    have hsub : {ω : ℕ → V | ∀ t ≥ 1, ω t ≠ x₀} ⊆ ((shift V)^[1] ⁻¹' E)ᶜ := by
      intro ω hω hshift
      change hittingAfter (fun t u ↦ u t) {x₀} 0 ((shift V)^[1] ω) <
        hittingAfter (fun t u ↦ u t) Bᶜ 0 ((shift V)^[1] ω) at hshift
      have htop : hittingAfter (fun t u ↦ u t) {x₀} 0 ((shift V)^[1] ω) = ⊤ := by
        rw [hittingAfter_eq_top_iff]
        intro j _
        simpa [shift_iterate_apply] using hω (j + 1) (by omega)
      rw [htop] at hshift
      exact not_top_lt hshift
    have hcompl :
        (networkWalkLaw c x₀).real (((shift V)^[1] ⁻¹' E)ᶜ) =
          1 - (networkWalkLaw c x₀).real ((shift V)^[1] ⁻¹' E) :=
      probReal_compl_eq_one_sub (hE_meas.preimage (measurable_shift_iterate 1))
    rw [← hcompl]
    exact measureReal_mono hsub
  let η : V → ℝ := fun x ↦ f x - h x
  have hη_supp : (Function.support η).Finite := by
    refine (hf.union hh_supp).subset fun x hx ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Function.mem_support, not_or, Classical.not_not] at hnot
    exact hx (by simp [η, hnot.1, hnot.2])
  have hw_abs : ∀ x, Summable fun y ↦ c x y * |h y| :=
    summable_conductance_mul_abs_of_support_finite hh_supp
  have horth : (1 / 2 : ℝ) * ∑' p : V × V, c p.1 p.2 * (η p.1 - η p.2) * (h p.1 - h p.2) = 0 := by
    rw [green_identity hc hη_supp hw_abs]
    have hterm : ∀ x : V, η x * ∑' y : V, c x y * (h x - h y) = 0 := by
      intro x
      by_cases hxx₀ : x = x₀
      · subst hxx₀
        simp [η, hfx₀, hh_x₀]
      · by_cases hxB : x ∈ B
        · rw [tsum_conductance_mul_sub_eq_prob hc x (hw_abs x), hh_harm_A x hxB hxx₀,
            sub_self, mul_zero, mul_zero]
        · have hfx : f x = 0 := by
            by_contra hfx
            exact hxB (Set.mem_union_right _ hfx)
          simp [η, hfx, hh_outside x hxB]
    simp [hterm]
  have henergy_h :
      networkEnergyReal c h =
        networkWeight c x₀ * (h x₀ - ∑' y : V, networkProb c x₀ y * h y) := by
    have hsq : (fun p : V × V ↦ c p.1 p.2 * (h p.1 - h p.2) ^ 2) =
        fun p ↦ c p.1 p.2 * (h p.1 - h p.2) * (h p.1 - h p.2) := by
      funext p
      ring
    rw [networkEnergyReal_def, hsq, green_identity hc hh_supp hw_abs, tsum_eq_single x₀]
    · rw [tsum_conductance_mul_sub_eq_prob hc x₀ (hw_abs x₀), hh_x₀, one_mul]
    · intro x hxx₀
      by_cases hxB : x ∈ B
      · rw [tsum_conductance_mul_sub_eq_prob hc x (hw_abs x), hh_harm_A x hxB hxx₀,
          sub_self, mul_zero, mul_zero]
      · simp [hh_outside x hxB]
  have henergy_split : networkEnergyReal c f = networkEnergyReal c h + networkEnergyReal c η := by
    have hfg : (fun p : V × V ↦ c p.1 p.2 * (f p.1 - f p.2) ^ 2) =
        fun p ↦ (c p.1 p.2 * (h p.1 - h p.2) ^ 2 + c p.1 p.2 * (η p.1 - η p.2) ^ 2) +
          2 * (c p.1 p.2 * (η p.1 - η p.2) * (h p.1 - h p.2)) := by
      funext p
      simp only [η]
      ring
    have hs_h := summable_networkEnergyReal hc hh_supp
    have hs_η := summable_networkEnergyReal hc hη_supp
    have hs_cross := (summable_green_identity hc hη_supp hw_abs).mul_left 2
    rw [networkEnergyReal_def, hfg, (hs_h.add hs_η).tsum_add hs_cross, hs_h.tsum_add hs_η,
      tsum_mul_left]
    have hcross0 : ∑' p : V × V, c p.1 p.2 * (η p.1 - η p.2) * (h p.1 - h p.2) = 0 := by
      linarith [horth]
    rw [hcross0, mul_zero, add_zero, mul_add, ← networkEnergyReal_def, ← networkEnergyReal_def]
  calc
    networkWeight c x₀ * (networkWalkLaw c x₀).real {ω : ℕ → V | ∀ t ≥ 1, ω t ≠ x₀}
      ≤ networkWeight c x₀ * (h x₀ - ∑' y : V, networkProb c x₀ y * h y) :=
        mul_le_mul_of_nonneg_left hno_return_le (hc.networkWeight_nonneg x₀)
    _ = networkEnergyReal c h := henergy_h.symm
    _ ≤ networkEnergyReal c h + networkEnergyReal c η :=
        le_add_of_nonneg_right (networkEnergyReal_nonneg hc η)
    _ = networkEnergyReal c f := henergy_split.symm

/-- Dirichlet principle (`ℝ≥0∞` form): for any network `c`, vertex `x₀ : V`, and finitely supported
function `f : V → ℝ` with `f x₀ = 1`,
$\pi(x_0) P_{x_0}[X_t \ne x_0 \text{ for all } t \ge 1] \le \mathcal{E}_c(f)$. -/
theorem dirichlet_no_return_le_energy {c : V → V → ℝ} (hc : IsNetwork c) (x₀ : V)
    {f : V → ℝ} (hf : (Function.support f).Finite) (hfx₀ : f x₀ = 1) :
    ENNReal.ofReal (networkWeight c x₀) *
        networkWalkLaw c x₀ {ω : ℕ → V | ∀ t ≥ 1, ω t ≠ x₀} ≤
      networkEnergy c f := by
  rw [networkEnergy_eq_ofReal hc hf]
  have hprob : networkWalkLaw c x₀ {ω : ℕ → V | ∀ t ≥ 1, ω t ≠ x₀} =
      ENNReal.ofReal ((networkWalkLaw c x₀).real {ω : ℕ → V | ∀ t ≥ 1, ω t ≠ x₀}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hprob, ← ENNReal.ofReal_mul (hc.networkWeight_nonneg x₀)]
  exact ENNReal.ofReal_le_ofReal (dirichlet_no_return_le_energyReal hc x₀ hf hfx₀)

/-- If an irreducible network admits finitely supported functions `f` with `f x₀ = 1` of
arbitrarily small real Dirichlet energy, then the walk on `c` is recurrent. -/
theorem isRecurrentWalk_of_forall_pos_exists_energyReal_lt {c : V → V → ℝ} (hc : IsNetwork c)
    [Kernel.IsIrreducible Measure.count (networkKernel c)] (x₀ : V)
    (h : ∀ ε > 0, ∃ f : V → ℝ,
      (Function.support f).Finite ∧ f x₀ = 1 ∧ networkEnergyReal c f < ε) :
    IsRecurrentWalk c := by
  have hx₀ : (networkKernel c).IsRecurrent x₀ := by
    rw [isRecurrent_networkKernel_iff_real_no_return_eq_zero]
    by_contra hp_ne
    have hp_pos : 0 < (networkWalkLaw c x₀).real {ω : ℕ → V | ∀ t ≥ 1, ω t ≠ x₀} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hp_ne)
    obtain ⟨f, hf, hfx₀, hlt⟩ :=
      h _ (mul_pos (hc.networkWeight_pos x₀) hp_pos)
    exact not_le_of_gt hlt (dirichlet_no_return_le_energyReal hc x₀ hf hfx₀)
  intro x
  exact (Kernel.isRecurrent_iff_isRecurrent x₀ x).mp hx₀

/-- If the infimum of `networkEnergyReal c f` over finitely supported `f` with `f x₀ = 1` is `0`,
then the irreducible walk on `c` is recurrent. -/
theorem isRecurrentWalk_of_sInf_energyReal_eq_zero {c : V → V → ℝ} (hc : IsNetwork c)
    [Kernel.IsIrreducible Measure.count (networkKernel c)] (x₀ : V)
    (hsInf : sInf (networkEnergyReal c '' {f : V → ℝ | (Function.support f).Finite ∧ f x₀ = 1}) =
      0) :
    IsRecurrentWalk c := by
  classical
  refine isRecurrentWalk_of_forall_pos_exists_energyReal_lt hc x₀ fun ε hε ↦ ?_
  let f₀ : V → ℝ := fun x ↦ if x = x₀ then 1 else 0
  have hf₀_mem : f₀ ∈ {f : V → ℝ | (Function.support f).Finite ∧ f x₀ = 1} := by
    refine ⟨(Set.finite_singleton x₀).subset fun x hx ↦ ?_, by simp [f₀]⟩
    rw [Set.mem_singleton_iff]
    by_contra hne
    exact hx (by simp [f₀, hne])
  have hne : (networkEnergyReal c ''
      {f : V → ℝ | (Function.support f).Finite ∧ f x₀ = 1}).Nonempty :=
    ⟨networkEnergyReal c f₀, f₀, hf₀_mem, rfl⟩
  have hlt : sInf (networkEnergyReal c ''
      {f : V → ℝ | (Function.support f).Finite ∧ f x₀ = 1}) < ε := by
    rwa [hsInf]
  obtain ⟨_, ⟨f, ⟨hf, hfx₀⟩, rfl⟩, hfe⟩ := (csInf_lt_iff
    ⟨0, by rintro _ ⟨g, -, rfl⟩; exact networkEnergyReal_nonneg hc g⟩ hne).mp hlt
  exact ⟨f, hf, hfx₀, hfe⟩

/-- If the infimum of the `ℝ≥0∞`-valued Dirichlet energy over finitely supported `f` with
`f x₀ = 1` is `0`, then the irreducible walk on `c` is recurrent. -/
theorem isRecurrentWalk_of_iInf_energy_eq_zero {c : V → V → ℝ} (hc : IsNetwork c)
    [Kernel.IsIrreducible Measure.count (networkKernel c)] (x₀ : V)
    (hiInf : (⨅ f : {f : V → ℝ // (Function.support f).Finite ∧ f x₀ = 1},
      networkEnergy c f.1) = 0) :
    IsRecurrentWalk c := by
  refine isRecurrentWalk_of_forall_pos_exists_energyReal_lt hc x₀ fun ε hε ↦ ?_
  have hlt : (⨅ f : {f : V → ℝ // (Function.support f).Finite ∧ f x₀ = 1},
      networkEnergy c f.1) < ENNReal.ofReal ε := by
    rw [hiInf]
    exact ENNReal.ofReal_pos.mpr hε
  obtain ⟨⟨f, hf, hfx₀⟩, hfe⟩ := iInf_lt_iff.mp hlt
  rw [networkEnergy_eq_ofReal hc hf, ENNReal.ofReal_lt_ofReal_iff hε] at hfe
  exact ⟨f, hf, hfx₀, hfe⟩

end Dirichlet

/-! ### Liouville property for positive harmonic functions -/

section Liouville

private theorem lintegral_ofReal_pow_networkKernel {c : V → V → ℝ} (hc : IsNetwork c)
    {u : V → ℝ} (hu : IsNetworkHarmonic c u) (hnonneg : ∀ x, 0 ≤ u x) :
    ∀ (t : ℕ) (z : V),
      ∫⁻ w, ENNReal.ofReal (u w) ∂((networkKernel c ^ t) z) = ENNReal.ofReal (u z) := by
  intro t
  induction t with
  | zero =>
    intro z
    rw [show (networkKernel c ^ 0 : Kernel V V) = Kernel.id from rfl,
      Kernel.id_apply, lintegral_dirac]
  | succ t ih =>
    intro z
    rw [Kernel.pow_add, pow_one, Kernel.lintegral_comp _ _ _ (measurable_of_countable _)]
    simp_rw [ih]
    rw [lintegral_networkKernel hc z]
    have hmul : (fun y ↦ ENNReal.ofReal (networkProb c z y) * ENNReal.ofReal (u y)) =
        fun y ↦ ENNReal.ofReal (networkProb c z y * u y) := by
      funext y
      rw [ENNReal.ofReal_mul (networkProb_nonneg hc z y)]
    have hsum : Summable fun y ↦ networkProb c z y * u y := by
      simpa only [abs_of_nonneg (hnonneg _)] using hu.1 z
    rw [hmul, ← ENNReal.ofReal_tsum_of_nonneg
      (fun y ↦ mul_nonneg (networkProb_nonneg hc z y) (hnonneg y)) hsum, hu.2 z]

private theorem integrable_pow_networkKernel_of_harmonic {c : V → V → ℝ} (hc : IsNetwork c)
    {u : V → ℝ} (hu : IsNetworkHarmonic c u) (hnonneg : ∀ x, 0 ≤ u x) (t : ℕ) (z : V) :
    Integrable u ((networkKernel c ^ t) z) := by
  refine ⟨(measurable_of_countable u).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  change ∫⁻ w, ‖u w‖ₑ ∂((networkKernel c ^ t) z) < ⊤
  have henorm : ∀ w, ‖u w‖ₑ = ENNReal.ofReal (u w) := fun w ↦ by
    rw [Real.eNorm_eq_ofReal (hnonneg w)]
  simp_rw [henorm]
  rw [lintegral_ofReal_pow_networkKernel hc hu hnonneg t z]
  exact ENNReal.ofReal_lt_top

private theorem integral_pow_networkKernel_of_harmonic {c : V → V → ℝ} (hc : IsNetwork c)
    {u : V → ℝ} (hu : IsNetworkHarmonic c u) (hnonneg : ∀ x, 0 ≤ u x) (t : ℕ) (z : V) :
    ∫ w, u w ∂((networkKernel c ^ t) z) = u z := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg)
    (measurable_of_countable u).stronglyMeasurable.aestronglyMeasurable,
    lintegral_ofReal_pow_networkKernel hc hu hnonneg t z, ENNReal.toReal_ofReal (hnonneg z)]

/-- Every nonnegative harmonic function of an irreducible recurrent network walk is constant. -/
theorem eq_of_isRecurrentWalk_of_isNetworkHarmonic_of_nonneg {c : V → V → ℝ} (hc : IsNetwork c)
    [Kernel.IsIrreducible Measure.count (networkKernel c)]
    (hrec : IsRecurrentWalk c) {u : V → ℝ} (hu : IsNetworkHarmonic c u)
    (hnonneg : ∀ x, 0 ≤ u x) (x y : V) :
    u x = u y := by
  set μ : Measure (ℕ → V) := markovChainLaw (Measure.dirac x) (networkKernel c)
  let Y : ℕ → (ℕ → V) → ℝ := fun t ω ↦ u (ω t)
  have hY_adapt : StronglyAdapted Filtration.piLE Y := fun t ↦
    ((measurable_of_countable u).comp (Filtration.adapted_piLE t)).stronglyMeasurable
  have hmap_law : ∀ (z : V) (k : ℕ),
      (markovChainLaw (Measure.dirac z) (networkKernel c)).map (fun ω ↦ ω k) =
        (networkKernel c ^ k) z := by
    intro z k
    rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (networkKernel c ^ k).measurable]
  have hint_shift : ∀ (i k : ℕ),
      Integrable (fun ω : ℕ → V ↦ u (ω k))
        (markovChainLaw ((networkKernel c ^ i : Kernel V V) ∘ₘ Measure.dirac x)
          (networkKernel c)) := by
    intro i k
    have hpush :
        (markovChainLaw ((networkKernel c ^ i : Kernel V V) ∘ₘ Measure.dirac x)
            (networkKernel c)).map (fun ω ↦ ω k) =
          (networkKernel c ^ (k + i)) x := by
      rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (networkKernel c ^ i).measurable,
        ← Kernel.comp_apply, ← Kernel.pow_add]
    have hi := integrable_pow_networkKernel_of_harmonic hc hu hnonneg (k + i) x
    rw [← hpush] at hi
    exact (integrable_map_measure hi.1 (measurable_pi_apply k).aemeasurable).mp hi
  have hmart : Martingale Y Filtration.piLE μ := by
    refine ⟨hY_adapt, fun i j hij ↦ ?_⟩
    set k := j - i
    have hkj : k + i = j := Nat.sub_add_cancel hij
    have hcond := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac x) (networkKernel c)
      i (hint_shift i k)
    have hlhs : (fun ω : ℕ → V ↦ u (((shift V)^[i] ω) k)) = Y j := by
      funext ω
      simp only [Y, shift_iterate_apply, hkj]
    rw [hlhs] at hcond
    refine hcond.trans (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Y]
    have h_eval : ∫ w, u (w k) ∂markovChainLaw (Measure.dirac (ω i)) (networkKernel c) =
        ∫ z, u z ∂((markovChainLaw (Measure.dirac (ω i)) (networkKernel c)).map fun w ↦ w k) :=
      (integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_countable u).stronglyMeasurable.aestronglyMeasurable).symm
    rw [h_eval, hmap_law (ω i) k, integral_pow_networkKernel_of_harmonic hc hu hnonneg k (ω i)]
  let R : ℝ≥0 := ⟨u x, hnonneg x⟩
  have hbdd : ∀ t, eLpNorm (Y t) 1 μ ≤ (R : ℝ≥0∞) := by
    intro t
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((hY_adapt t).mono (Filtration.piLE.le t)).aestronglyMeasurable]
    have henorm : (fun ω : ℕ → V ↦ ‖Y t ω‖ₑ) = fun ω ↦ ENNReal.ofReal (u (ω t)) := by
      funext ω
      exact Real.eNorm_eq_ofReal (hnonneg (ω t))
    rw [henorm]
    have hlin : ∫⁻ ω, ENNReal.ofReal (u (ω t)) ∂μ =
        ∫⁻ z, ENNReal.ofReal (u z) ∂(μ.map fun ω ↦ ω t) :=
      (lintegral_map (f := fun z : V ↦ ENNReal.ofReal (u z))
        (measurable_of_countable _) (measurable_pi_apply t)).symm
    rw [hlin, hmap_law x t, lintegral_ofReal_pow_networkKernel hc hu hnonneg t x,
      ENNReal.ofReal_eq_coe_nnreal (hnonneg x)]
    exact le_rfl
  have hae_conv :=
    hmart.submartingale.exists_ae_tendsto_of_bdd ((iSup_le hbdd).trans_lt ENNReal.coe_lt_top)
  have hae_vis : ∀ᵐ ω ∂μ, ∀ z : V, {t : ℕ | ω t = z}.Infinite :=
    (hrec x).ae_forall_infinite_setOf_eq (Measure.dirac x)
  obtain ⟨ω, ⟨L, hL⟩, hvis⟩ := (hae_conv.and hae_vis).exists
  have heq_lim : ∀ z : V, u z = L := by
    intro z
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL ε hε
    obtain ⟨t, ht, hNt⟩ := (hvis z).exists_gt N
    have hdist := hN t hNt.le
    dsimp only [Y, Set.mem_ofPred_eq] at hdist ht
    rw [ht] at hdist
    exact hdist.le
  rw [heq_lim x, heq_lim y]

/-- Liouville property: on an irreducible recurrent network, every positive harmonic function is
constant. -/
theorem eq_of_isRecurrentWalk_of_isNetworkHarmonic {c : V → V → ℝ} (hc : IsNetwork c)
    [Kernel.IsIrreducible Measure.count (networkKernel c)]
    (hrec : IsRecurrentWalk c) {u : V → ℝ} (hu : IsNetworkHarmonic c u)
    (hpos : ∀ x, 0 < u x) (x y : V) :
    u x = u y :=
  eq_of_isRecurrentWalk_of_isNetworkHarmonic_of_nonneg hc hrec hu (fun z ↦ (hpos z).le) x y

end Liouville

/-! ### Doob transform: transition powers, irreducibility, and recurrence -/

section DoobWalk

variable {c : V → V → ℝ} {h : V → ℝ}

/-- Multi-step transition probabilities of the Doob-transformed walk:
$(P^h)^t(x, y) = P^t(x, y) h(y) / h(x)$ in `ℝ≥0∞` for all $t \ge 0$. -/
theorem networkKernel_doobNetwork_pow_singleton (hc : IsNetwork c) (hpos : ∀ x, 0 < h x)
    (hh : IsNetworkHarmonic c h) (t : ℕ) (x y : V) :
    ((networkKernel (doobNetwork c h) ^ t) x) {y} =
      ((networkKernel c ^ t) x) {y} * ENNReal.ofReal (h y / h x) := by
  have hdoob := isNetwork_doobNetwork hc hpos hh
  induction t generalizing x with
  | zero =>
    rw [show (networkKernel (doobNetwork c h) ^ 0 : Kernel V V) = Kernel.id from rfl,
      show (networkKernel c ^ 0 : Kernel V V) = Kernel.id from rfl,
      Kernel.id_apply]
    by_cases hxy : x = y
    · subst hxy
      simp [Measure.dirac_apply' x (measurableSet_singleton x), div_self (hpos x).ne']
    · simp [Measure.dirac_apply' x (measurableSet_singleton y), hxy]
  | succ t ih =>
    rw [Nat.add_comm t 1,
      Kernel.pow_add_apply_eq_lintegral _ 1 t x (measurableSet_singleton y),
      Kernel.pow_add_apply_eq_lintegral _ 1 t x (measurableSet_singleton y),
      pow_one, pow_one, lintegral_networkKernel hdoob x, lintegral_networkKernel hc x,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun z ↦ ?_
    rw [ih z, networkProb_doobNetwork hc hpos hh x z]
    have hprob_eq :
        ENNReal.ofReal (networkProb c x z * h z / h x) =
          ENNReal.ofReal (networkProb c x z) * ENNReal.ofReal (h z / h x) := by
      rw [mul_div_assoc, ENNReal.ofReal_mul (networkProb_nonneg hc x z)]
    have hcancel :
        ENNReal.ofReal (h z / h x) * ENNReal.ofReal (h y / h z) =
          ENNReal.ofReal (h y / h x) := by
      rw [← ENNReal.ofReal_mul (div_nonneg (hpos z).le (hpos x).le)]
      congr 1
      have hhx := (hpos x).ne'
      have hhz := (hpos z).ne'
      field_simp
    calc
      ENNReal.ofReal (networkProb c x z * h z / h x) *
          (((networkKernel c ^ t) z) {y} * ENNReal.ofReal (h y / h z))
        = ENNReal.ofReal (networkProb c x z) * ((networkKernel c ^ t) z) {y} *
            (ENNReal.ofReal (h z / h x) * ENNReal.ofReal (h y / h z)) := by
          rw [hprob_eq]
          ring
      _ = ENNReal.ofReal (networkProb c x z) * ((networkKernel c ^ t) z) {y} *
            ENNReal.ofReal (h y / h x) := by
          rw [hcancel]

/-- Real-valued multi-step transition probabilities of the Doob-transformed walk:
$(P^h)^t(x, y) = P^t(x, y) h(y) / h(x)$ for all $t \ge 0$. -/
theorem networkKernel_doobNetwork_pow_real_singleton (hc : IsNetwork c) (hpos : ∀ x, 0 < h x)
    (hh : IsNetworkHarmonic c h) (t : ℕ) (x y : V) :
    ((networkKernel (doobNetwork c h) ^ t) x).real {y} =
      ((networkKernel c ^ t) x).real {y} * (h y / h x) := by
  rw [measureReal_def, networkKernel_doobNetwork_pow_singleton hc hpos hh t x y,
    ENNReal.toReal_mul, measureReal_def,
    ENNReal.toReal_ofReal (div_nonneg (hpos y).le (hpos x).le)]

/-- If the walk on `c` is irreducible with respect to counting measure, then so is the walk on the
Doob-transformed network `doobNetwork c h`. -/
theorem isIrreducible_doobNetwork (hc : IsNetwork c) (hpos : ∀ x, 0 < h x)
    (hh : IsNetworkHarmonic c h) [Kernel.IsIrreducible Measure.count (networkKernel c)] :
    Kernel.IsIrreducible Measure.count (networkKernel (doobNetwork c h)) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  obtain ⟨t, ht⟩ := (Kernel.reaches_def x y).mp
    ((Kernel.isIrreducible_count_iff_forall_reaches (κ := networkKernel c)).mp inferInstance x y)
  refine (Kernel.reaches_def x y).mpr ⟨t, ?_⟩
  rw [networkKernel_doobNetwork_pow_singleton hc hpos hh t x y]
  exact ENNReal.mul_pos ht.ne'
    (ENNReal.ofReal_pos.mpr (div_pos (hpos y) (hpos x))).ne'

/-- The Doob-transformed walk $P^h$ and the original walk $P$ have identical return probabilities
at every vertex. -/
theorem returnProb_doobNetwork_eq (hc : IsNetwork c) (hpos : ∀ x, 0 < h x)
    (hh : IsNetworkHarmonic c h) (x : V) :
    networkWalkLaw (doobNetwork c h) x {ω : ℕ → V | ∃ t ≥ 1, ω t = x} =
      networkWalkLaw c x {ω : ℕ → V | ∃ t ≥ 1, ω t = x} := by
  simp_rw [← setOf_hittingAfter_one_ne_top_eq x, networkWalkLaw_def]
  have hdiag :
      (∑' t : ℕ, ((networkKernel (doobNetwork c h) ^ t) x) {x}) =
        ∑' t : ℕ, ((networkKernel c ^ t) x) {x} := by
    refine tsum_congr fun t ↦ ?_
    rw [networkKernel_doobNetwork_pow_singleton hc hpos hh t x x, div_self (hpos x).ne',
      ENNReal.ofReal_one, mul_one]
  rw [Kernel.tsum_pow_apply_singleton_self, Kernel.tsum_pow_apply_singleton_self] at hdiag
  have hdiag' :
      1 - markovChainLaw (Measure.dirac x) (networkKernel (doobNetwork c h))
          {ω | hittingAfter (fun n ω ↦ ω n) {x} 1 ω ≠ ⊤} =
        1 - markovChainLaw (Measure.dirac x) (networkKernel c)
          {ω | hittingAfter (fun n ω ↦ ω n) {x} 1 ω ≠ ⊤} := by
    simpa only [inv_inv] using congrArg Inv.inv hdiag
  calc
    markovChainLaw (Measure.dirac x) (networkKernel (doobNetwork c h))
        {ω | hittingAfter (fun n ω ↦ ω n) {x} 1 ω ≠ ⊤}
      = 1 - (1 - markovChainLaw (Measure.dirac x) (networkKernel (doobNetwork c h))
          {ω | hittingAfter (fun n ω ↦ ω n) {x} 1 ω ≠ ⊤}) :=
        (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
    _ = 1 - (1 - markovChainLaw (Measure.dirac x) (networkKernel c)
          {ω | hittingAfter (fun n ω ↦ ω n) {x} 1 ω ≠ ⊤}) := by rw [hdiag']
    _ = markovChainLaw (Measure.dirac x) (networkKernel c)
          {ω | hittingAfter (fun n ω ↦ ω n) {x} 1 ω ≠ ⊤} :=
        ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one

/-- Real-valued return probabilities of the Doob-transformed walk coincide with those of the
original walk. -/
theorem returnProbReal_doobNetwork_eq (hc : IsNetwork c) (hpos : ∀ x, 0 < h x)
    (hh : IsNetworkHarmonic c h) (x : V) :
    (networkWalkLaw (doobNetwork c h) x).real {ω : ℕ → V | ∃ t ≥ 1, ω t = x} =
      (networkWalkLaw c x).real {ω : ℕ → V | ∃ t ≥ 1, ω t = x} := by
  rw [measureReal_def, returnProb_doobNetwork_eq hc hpos hh x, measureReal_def]

/-- The Doob-transformed network $c^h$ is recurrent if and only if $c$ is recurrent. -/
theorem isRecurrentWalk_doobNetwork_iff (hc : IsNetwork c) (hpos : ∀ x, 0 < h x)
    (hh : IsNetworkHarmonic c h) :
    IsRecurrentWalk (doobNetwork c h) ↔ IsRecurrentWalk c := by
  refine forall_congr' fun x ↦ ?_
  rw [isRecurrent_networkKernel_iff_exists_return, isRecurrent_networkKernel_iff_exists_return,
    returnProb_doobNetwork_eq hc hpos hh x]

end DoobWalk

end Walk

end Papers.arxiv_2610_06944
