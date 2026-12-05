module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Potthink, Jasmin Raissy, "Non-bulging
   Fatou components for transcendental skew-products", arXiv:2603.26202,
   https://arxiv.org/abs/2603.26202v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2603_26202.Approximation
public import Papers.arxiv_2603_26202.Preliminaries

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Nth
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Bulging Wandering Domains for Transcendental Skew-Products

This module formalizes the sufficient conditions for wandering Fatou components on attracting
invariant fibers of holomorphic skew-products $F(z, w) = (z + p(z) + T + w h(z, w), g(w))$ to
bulge into two-dimensional Fatou components across all three compactifications
$\widehat{\mathbb{C}^2}$, $\mathbf{P}_2\mathbb{C}$, and $(\widehat{\mathbb{C}})^2$, proved under
standard Lean axioms:

1. **Shifted bidisc maximum modulus**:
   the supremum `shiftedBidiscSup h c δ ρ` of $\|h(z, w)\|$ on
   $\{(z, w) \in \mathbb{C}^2 \mid \|z - c\| \leq \delta,\; \|w\| \leq \rho\}$, its compactness,
   pointwise upper bound, monotonicity, and comparison with the origin-centered bivariate maximum
   modulus `maxModulus2`.
2. **Uniform escape on shifted bidiscs**:
   uniform divergence of $\pi_z(F^{[k]}(z, w))$ to $\infty$ and uniform convergence of
   $\pi_w(F^{[k]}(z, w))$ to $0$ on $D(z_0 + l T, \delta / 2) \times D(0, \rho_l)$ for $l \geq L$
   once $\delta > 0$ lies within the local contraction radius of $b(z) = z + p(z)$ around $z_0$
   (and hence after shrinking $\delta$ around any attracting fixed point $z_0$ of $b$), together
   with a concrete counterexample when $\delta$ is not shrunk.
3. **Summability and partial-order criteria for bulging wandering domains**:
   bulging of the Herman--Baker wandering domain $U_0$ of $f(z) = z + p(z) + T$ at $z_0$ whenever
   the shifted-bidisc perturbation series converges, and in particular whenever either $0$ is a
   geometrically attracting fixed point of $g$ with $\rho_1(h) < 1$ or $0$ is a superattracting
   fixed point of $g$ with $\rho_1(h) < \infty$, instantiated on concrete Herman--Baker examples.

## Main declarations

- `Papers.arxiv_2603_26202.shiftedBidiscSup`,
  `Papers.arxiv_2603_26202.norm_le_shiftedBidiscSup`,
  `Papers.arxiv_2603_26202.shiftedBidiscSup_nonneg`,
  `Papers.arxiv_2603_26202.shiftedBidiscSup_mono`,
  `Papers.arxiv_2603_26202.shiftedBidiscSup_le_maxModulus2`: shifted bidisc maximum helper and
  basic bounds.
- `Papers.arxiv_2603_26202.tendstoUniformlyOn_skewProduct_shiftedBidisc`,
  `Papers.arxiv_2603_26202.exists_shrunk_radius_tendstoUniformlyOn_skewProduct`,
  `Papers.arxiv_2603_26202.not_tendsto_cobounded_unshrunk_delta_sublemma`: uniform coordinate
  asymptotics on shifted bidiscs under local contraction, shrunk-radius version at an attracting
  fixed point, and unshrunk-radius counterexample.
- `Papers.arxiv_2603_26202.fatouComponentAt_add_periodic_shift_eq`,
  `Papers.arxiv_2603_26202.bulging_wanderingDomain_of_summable`: summability criterion for
  bulging wandering domains across $\widehat{\mathbb{C}^2}$, $\mathbf{P}_2\mathbb{C}$, and
  $(\widehat{\mathbb{C}})^2$.
- `Papers.arxiv_2603_26202.bulging_wanderingDomain_of_partialOrderZ`,
  `Papers.arxiv_2603_26202.bulging_herman_baker_attracting_example`,
  `Papers.arxiv_2603_26202.bulging_herman_baker_superattracting_example`: partial-order growth
  criterion in the first coordinate and concrete Herman--Baker skew-product examples.

## Source correspondence

Corresponds to Section 4 (`\label{SECTION:3}`, lines 712--947) of
`main_wd-final.tex` (arXiv:2603.26202v1):
- Equation (6) (`\label{THEOREM:BULGINGORDER:EQ1}`, line 725): `shiftedBidiscSup`.
- Lemma 4.2 (`\label{THEOREM:BULGINGORDER:PROOF:SUBLEMMA1}`, lines 760--823):
  `tendstoUniformlyOn_skewProduct_shiftedBidisc`,
  `exists_shrunk_radius_tendstoUniformlyOn_skewProduct`,
  `not_tendsto_cobounded_unshrunk_delta_sublemma`.
- Theorem 4.1 (`\label{THEOREM:BULGINGORDER}`, lines 718--777):
  `bulging_wanderingDomain_of_summable`.
- Corollary 4.5 (`\label{COROLLARY:GROWTH}`, lines 848--947):
  `bulging_wanderingDomain_of_partialOrderZ`,
  `bulging_herman_baker_attracting_example`,
  `bulging_herman_baker_superattracting_example`.

## Formalization Notes

In `arXiv:2603.26202v1`, Lemma 4.2 (`\label{THEOREM:BULGINGORDER:PROOF:SUBLEMMA1}`, lines
760--762) appears inside the proof of Theorem 4.1 after line 743 conjugates $z_0$ to $0$ and line
746 shrinks $\delta > 0$ so that $|b(z)| < |z|$ on $D(0, \delta)$ (yielding equation (8) on lines
749--755, which is applied on line 808 in the proof of Lemma 4.2). Read literally as a standalone
statement for the unshrunk $\delta > 0$ from equation (6) ("Under the hypotheses of Theorem 4.1
with $\lim_{k\to\infty}\rho_k = 0$..."), the conclusion need not hold when $D(z_0, \delta / 2)$ is
large enough to contain a fixed point of $f(z) = z + p(z) + T$: for $T = 2\pi i$,
$p(z) = 1 - e^z$, $z_0 = 0$, $g(w) = w / 2$, $h = 0$, $\rho_k = 2^{-k}$, and $\delta = 16$, every
hypothesis of Theorem 4.1 together with $\lim_{k\to\infty}\rho_k = 0$ is satisfied, yet
$q_l = (\log(1 + 2\pi i) + l T, 0) \in D(l T, \delta / 2) \times D(0, \rho_l)$ is fixed by $F$ for
every $l \in \mathbb{N}$ (`not_tendsto_cobounded_unshrunk_delta_sublemma`). Incorporating the
local contraction bound from line 746 (`tendstoUniformlyOn_skewProduct_shiftedBidisc`) or passing
to a shrunk radius $\delta' \in (0, \delta)$ (`exists_shrunk_radius_tendstoUniformlyOn_skewProduct`)
recovers the exact sublemma used in the proof of Theorem 4.1, and Theorem 4.1 itself holds without
any change to its hypotheses (`bulging_wanderingDomain_of_summable`).
-/

public section

namespace Papers.arxiv_2603_26202

open Filter Function Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Real

/-! ### Part 1: Shifted Bidisc Maximum Helper -/

section ShiftedBidiscSup

/-- Supremum of $\|h(z, w)\|$ over the shifted closed bidisc
$\{(z, w) \in \mathbb{C}^2 \mid \|z - c\| \leq \delta,\; \|w\| \leq \rho\}$. -/
noncomputable def shiftedBidiscSup (h : EuclideanSpace ℂ (Fin 2) → ℂ) (c : ℂ) (δ ρ : ℝ) : ℝ :=
  sSup ((norm ∘ h) '' {q : EuclideanSpace ℂ (Fin 2) | ‖q 0 - c‖ ≤ δ ∧ ‖q 1‖ ≤ ρ})

/-- Definitional unfolding of `shiftedBidiscSup`. -/
theorem shiftedBidiscSup_def (h : EuclideanSpace ℂ (Fin 2) → ℂ) (c : ℂ) (δ ρ : ℝ) :
    shiftedBidiscSup h c δ ρ =
      sSup ((norm ∘ h) '' {q : EuclideanSpace ℂ (Fin 2) | ‖q 0 - c‖ ≤ δ ∧ ‖q 1‖ ≤ ρ}) := by
  rw [shiftedBidiscSup]

/-- Compactness of the shifted closed bidisc
`{q : EuclideanSpace ℂ (Fin 2) | ‖q 0 - c‖ ≤ δ ∧ ‖q 1‖ ≤ ρ}`. -/
theorem isCompact_shiftedBidisc (c : ℂ) (δ ρ : ℝ) :
    IsCompact {q : EuclideanSpace ℂ (Fin 2) | ‖q 0 - c‖ ≤ δ ∧ ‖q 1‖ ≤ ρ} := by
  have hclosed : IsClosed {q : EuclideanSpace ℂ (Fin 2) | ‖q 0 - c‖ ≤ δ ∧ ‖q 1‖ ≤ ρ} :=
    (isClosed_le (((PiLp.continuous_apply 2 _ 0).sub continuous_const).norm)
      continuous_const).inter
      (isClosed_le ((PiLp.continuous_apply 2 _ 1).norm) continuous_const)
  have hbdd : Bornology.IsBounded
      {q : EuclideanSpace ℂ (Fin 2) | ‖q 0 - c‖ ≤ δ ∧ ‖q 1‖ ≤ ρ} := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(‖c‖ + max δ 0) + max ρ 0, fun q hq ↦ ?_⟩
    have hq0 : ‖q 0‖ ≤ ‖c‖ + max δ 0 := by
      have htri : ‖q 0‖ ≤ ‖c‖ + ‖q 0 - c‖ := by
        simpa [add_sub_cancel] using norm_add_le c (q 0 - c)
      linarith [hq.1, le_max_left δ 0]
    have hq1 : ‖q 1‖ ≤ max ρ 0 := hq.2.trans (le_max_left _ _)
    have hsq : ‖q‖ ^ 2 ≤ ((‖c‖ + max δ 0) + max ρ 0) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      nlinarith [norm_nonneg (q 0), norm_nonneg (q 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  exact isCompact_of_isClosed_isBounded hclosed hbdd

/-- Pointwise upper bound $\|h(q)\| \leq \mathrm{shiftedBidiscSup}(h, c, \delta, \rho)$ for a
continuous function $h$ on $\|q_0 - c\| \leq \delta$, $\|q_1\| \leq \rho$. -/
theorem norm_le_shiftedBidiscSup {h : EuclideanSpace ℂ (Fin 2) → ℂ} (hh : Continuous h)
    {c : ℂ} {δ ρ : ℝ} {q : EuclideanSpace ℂ (Fin 2)} (hq₀ : ‖q 0 - c‖ ≤ δ)
    (hq₁ : ‖q 1‖ ≤ ρ) :
    ‖h q‖ ≤ shiftedBidiscSup h c δ ρ := by
  rw [shiftedBidiscSup_def]
  exact le_csSup ((isCompact_shiftedBidisc c δ ρ).image (continuous_norm.comp hh)).bddAbove
    ⟨q, ⟨hq₀, hq₁⟩, rfl⟩

/-- Nonnegativity of `shiftedBidiscSup h c δ ρ` for continuous $h$ and $\delta, \rho \geq 0$. -/
theorem shiftedBidiscSup_nonneg {h : EuclideanSpace ℂ (Fin 2) → ℂ} (hh : Continuous h)
    {c : ℂ} {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) :
    0 ≤ shiftedBidiscSup h c δ ρ :=
  (norm_nonneg (h !₂[c, 0])).trans
    (norm_le_shiftedBidiscSup hh (q := !₂[c, 0]) (by simpa using hδ) (by simpa using hρ))

/-- Least-upper-bound property of `shiftedBidiscSup` when $\delta, \rho \geq 0$. -/
theorem shiftedBidiscSup_le_of_forall_le {h : EuclideanSpace ℂ (Fin 2) → ℂ} {c : ℂ}
    {δ ρ M : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hM : ∀ q : EuclideanSpace ℂ (Fin 2), ‖q 0 - c‖ ≤ δ → ‖q 1‖ ≤ ρ → ‖h q‖ ≤ M) :
    shiftedBidiscSup h c δ ρ ≤ M := by
  rw [shiftedBidiscSup_def]
  refine csSup_le ⟨‖h !₂[c, 0]‖, !₂[c, 0], ⟨by simpa using hδ, by simpa using hρ⟩, rfl⟩ ?_
  rintro _ ⟨q, ⟨hq₀, hq₁⟩, rfl⟩
  exact hM q hq₀ hq₁

/-- Monotonicity of `shiftedBidiscSup h c` in $\delta$ and $\rho$ for continuous $h$ and
nonnegative lower radii. -/
theorem shiftedBidiscSup_mono {h : EuclideanSpace ℂ (Fin 2) → ℂ} (hh : Continuous h)
    {c : ℂ} {δ δ' ρ ρ' : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hδ_le : δ ≤ δ') (hρ_le : ρ ≤ ρ') :
    shiftedBidiscSup h c δ ρ ≤ shiftedBidiscSup h c δ' ρ' :=
  shiftedBidiscSup_le_of_forall_le hδ hρ fun _ hq₀ hq₁ ↦
    norm_le_shiftedBidiscSup hh (hq₀.trans hδ_le) (hq₁.trans hρ_le)

/-- Comparison between `shiftedBidiscSup` and the origin-centered `maxModulus2`: for continuous $h$
and $\delta, \rho \geq 0$, $\mathrm{shiftedBidiscSup}(h, c, \delta, \rho) \leq
M(\|c\| + \delta, \rho; h)$. -/
theorem shiftedBidiscSup_le_maxModulus2 {h : EuclideanSpace ℂ (Fin 2) → ℂ} (hh : Continuous h)
    {c : ℂ} {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) :
    shiftedBidiscSup h c δ ρ ≤ maxModulus2 h (‖c‖ + δ) ρ :=
  shiftedBidiscSup_le_of_forall_le hδ hρ fun q hq₀ hq₁ ↦ by
    have htri : ‖q 0‖ ≤ ‖c‖ + δ := by
      have h1 : ‖q 0‖ ≤ ‖c‖ + ‖q 0 - c‖ := by
        simpa [add_sub_cancel] using norm_add_le c (q 0 - c)
      linarith
    exact norm_le_maxModulus2 hh htri hq₁

end ShiftedBidiscSup

/-! ### Part 2: Uniform Coordinate Escape on Shifted Bidiscs and Unshrunk-Radius Counterexample -/

section ShiftedBidiscEscape

private lemma pair_mk_self (q : EuclideanSpace ℂ (Fin 2)) : !₂[q 0, q 1] = q := by
  ext i
  fin_cases i <;> rfl

private lemma periodic_sub_nat_mul {T : ℂ} {p : ℂ → ℂ} (hp_per : Function.Periodic p T)
    (m : ℕ) (z : ℂ) : p (z - (m : ℂ) * T) = p z := by
  have hadd : ∀ n : ℕ, ∀ w : ℂ, p (w + (n : ℂ) * T) = p w := fun n ↦ by
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      have heq : w + ((n + 1 : ℕ) : ℂ) * T = (w + (n : ℂ) * T) + T := by push_cast; ring
      rw [heq, hp_per, ih w]
  simpa [sub_add_cancel] using (hadd m (z - (m : ℂ) * T)).symm

private lemma mapsTo_iterate_shifted_closedBall {g : ℂ → ℂ} {ρ : ℕ → ℝ}
    (hρ_maps : ∀ k, MapsTo g (closedBall 0 (ρ k)) (closedBall 0 (ρ (k + 1))))
    (l k : ℕ) {w : ℂ} (hw : w ∈ closedBall 0 (ρ l)) :
    g^[k] w ∈ closedBall 0 (ρ (l + k)) := by
  induction k with
  | zero => simpa using hw
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact hρ_maps (l + k) ih

/-- **Uniform coordinate escape and fiber convergence on shifted bidiscs**:
for $f(z) = z + p(z) + T$ with $T \neq 0$ and $T$-periodic $p$, if $b(z) = z + p(z)$ contracts
distance to $z_0$ on $D(z_0, \delta)$, $g(\overline{D(0, \rho_k)}) \subseteq
\overline{D(0, \rho_{k+1})}$ with $\rho_k > 0$ and $\rho_k \to 0$, and
$\sum_{k=0}^\infty \rho_k \sup_{\|z - (z_0 + k T)\| \leq \delta,\, \|w\| \leq \rho_k} \|h(z, w)\|
< \infty$, then there exists $L \in \mathbb{N}$ such that for every $l \geq L$, on
$V_l = D(z_0 + l T, \delta / 2) \times D(0, \rho_l)$, $\pi_z(F^{[k]}(q))$ diverges uniformly to
$\infty$ and $\pi_w(F^{[k]}(q))$ converges uniformly to $0$ as $k \to \infty$. -/
theorem tendstoUniformlyOn_skewProduct_shiftedBidisc {T z₀ : ℂ} (hT : T ≠ 0)
    {p g : ℂ → ℂ} (hp_per : Function.Periodic p T)
    {h : EuclideanSpace ℂ (Fin 2) → ℂ} (hh : Continuous h)
    {δ : ℝ} (hδ : 0 < δ)
    (hb_contract : ∀ z ∈ ball z₀ δ, ‖(z + p z) - z₀‖ ≤ ‖z - z₀‖)
    {ρ : ℕ → ℝ} (hρ_pos : ∀ k, 0 < ρ k) (hρ_tendsto : Tendsto ρ atTop (𝓝 0))
    (hρ_maps : ∀ k, MapsTo g (closedBall 0 (ρ k)) (closedBall 0 (ρ (k + 1))))
    (hsum : Summable (fun k : ℕ ↦ ρ k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) δ (ρ k))) :
    let f : ℂ → ℂ := fun z ↦ z + p z + T
    let F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      skewProduct f g (fun z w ↦ h !₂[z, w])
    ∃ L : ℕ, ∀ l ≥ L,
      let V_l : Set (EuclideanSpace ℂ (Fin 2)) :=
        {q | q 0 ∈ ball (z₀ + (l : ℂ) * T) (δ / 2) ∧ q 1 ∈ ball 0 (ρ l)}
      (∀ M : ℝ, ∀ᶠ k in atTop, ∀ q ∈ V_l, M ≤ ‖projZ (F^[k] q)‖) ∧
        TendstoUniformlyOn (fun k q ↦ projW (F^[k] q)) (fun _ ↦ 0) atTop V_l := by
  intro f F
  let a : ℕ → ℝ := fun k ↦ ρ k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) δ (ρ k)
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦
    mul_nonneg (hρ_pos k).le (shiftedBidiscSup_nonneg hh hδ.le (hρ_pos k).le)
  have htail_tendsto : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, a (k + n)) atTop (𝓝 0) := by
    have hconv := hsum.hasSum.tendsto_sum_nat
    have heq : (fun n : ℕ ↦ ∑' k : ℕ, a (k + n)) =
        fun n : ℕ ↦ (∑' k : ℕ, a k) - ∑ k ∈ Finset.range n, a k := by
      ext n
      linarith [hsum.sum_add_tsum_nat_add n]
    rw [heq, ← sub_self (∑' k : ℕ, a k)]
    exact tendsto_const_nhds.sub hconv
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (htail_tendsto.eventually (Iio_mem_nhds (half_pos hδ)))
  refine ⟨L, fun l hl ↦ ?_⟩
  intro V_l
  have htail_l : (∑' j : ℕ, a (j + l)) < δ / 2 := hL l hl
  have hf_shift : ∀ (m : ℕ) (z : ℂ), z ∈ ball (z₀ + (m : ℂ) * T) δ →
      ‖f z - (z₀ + ((m + 1 : ℕ) : ℂ) * T)‖ ≤ ‖z - (z₀ + (m : ℂ) * T)‖ := by
    intro m z hz
    have hsub_ball : z - (m : ℂ) * T ∈ ball z₀ δ := by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have heq : z - (m : ℂ) * T - z₀ = z - (z₀ + (m : ℂ) * T) := by ring
      rwa [heq]
    have hper : p z = p (z - (m : ℂ) * T) := (periodic_sub_nat_mul hp_per m z).symm
    have hrew : f z - (z₀ + ((m + 1 : ℕ) : ℂ) * T) =
        ((z - (m : ℂ) * T) + p (z - (m : ℂ) * T)) - z₀ := by
      dsimp [f]
      rw [hper]
      push_cast
      ring
    have hrhs : (z - (m : ℂ) * T) - z₀ = z - (z₀ + (m : ℂ) * T) := by ring
    rw [hrew, ← hrhs]
    exact hb_contract (z - (m : ℂ) * T) hsub_ball
  have hw_iter : ∀ q ∈ V_l, ∀ k : ℕ, ‖projW (F^[k] q)‖ ≤ ρ (l + k) := by
    intro q hq k
    have hq_mk : q = !₂[q 0, q 1] := (pair_mk_self q).symm
    rw [hq_mk, projW_skewProduct_iterate]
    have hw0 : q 1 ∈ closedBall 0 (ρ l) := ball_subset_closedBall hq.2
    simpa [mem_closedBall_zero_iff] using mapsTo_iterate_shifted_closedBall hρ_maps l k hw0
  have hz_ind : ∀ q ∈ V_l, ∀ k : ℕ,
      ‖projZ (F^[k] q) - (z₀ + ((l + k : ℕ) : ℂ) * T)‖ <
        (∑ j ∈ Finset.range k, a (j + l)) + δ / 2 := by
    intro q hq k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.add_zero, Finset.range_zero, Finset.sum_empty,
        zero_add, projZ_def]
      simpa [mem_ball, dist_eq_norm] using hq.1
    | succ k ih =>
      have hsum_l : Summable (fun j : ℕ ↦ a (j + l)) := (summable_nat_add_iff l).mpr hsum
      have hpart_le : (∑ j ∈ Finset.range k, a (j + l)) ≤ ∑' j : ℕ, a (j + l) :=
        hsum_l.sum_le_tsum (Finset.range k) fun j _ ↦ ha_nonneg (j + l)
      have hzk_lt_δ : ‖projZ (F^[k] q) - (z₀ + ((l + k : ℕ) : ℂ) * T)‖ < δ := by
        linarith [ih, hpart_le, htail_l]
      have hzk_ball : projZ (F^[k] q) ∈ ball (z₀ + ((l + k : ℕ) : ℂ) * T) δ := by
        rwa [mem_ball, dist_eq_norm]
      have hwk_le : ‖projW (F^[k] q)‖ ≤ ρ (l + k) := hw_iter q hq k
      have hstep_eq : projZ (F^[k + 1] q) =
          f (projZ (F^[k] q)) + projW (F^[k] q) * h (F^[k] q) := by
        rw [Function.iterate_succ_apply']
        dsimp only [F]
        rw [skewProduct_def, projZ_mk, projZ_def, projW_def, pair_mk_self]
      have hh_bound : ‖h (F^[k] q)‖ ≤
          shiftedBidiscSup h (z₀ + ((l + k : ℕ) : ℂ) * T) δ (ρ (l + k)) :=
        norm_le_shiftedBidiscSup hh hzk_lt_δ.le hwk_le
      have hprod_le : ‖projW (F^[k] q) * h (F^[k] q)‖ ≤ a (k + l) := by
        rw [norm_mul, Nat.add_comm k l]
        exact mul_le_mul hwk_le hh_bound (norm_nonneg _) (hρ_pos (l + k)).le
      have hf_le := hf_shift (l + k) (projZ (F^[k] q)) hzk_ball
      calc ‖projZ (F^[k + 1] q) - (z₀ + ((l + (k + 1) : ℕ) : ℂ) * T)‖
          = ‖(f (projZ (F^[k] q)) - (z₀ + ((l + k + 1 : ℕ) : ℂ) * T)) +
              projW (F^[k] q) * h (F^[k] q)‖ := by
            rw [hstep_eq, ← Nat.add_assoc]
            ring_nf
        _ ≤ ‖f (projZ (F^[k] q)) - (z₀ + ((l + k + 1 : ℕ) : ℂ) * T)‖ +
              ‖projW (F^[k] q) * h (F^[k] q)‖ := norm_add_le _ _
        _ ≤ ‖projZ (F^[k] q) - (z₀ + ((l + k : ℕ) : ℂ) * T)‖ + a (k + l) :=
            add_le_add hf_le hprod_le
        _ < ((∑ j ∈ Finset.range k, a (j + l)) + δ / 2) + a (k + l) := by linarith [ih]
        _ = (∑ j ∈ Finset.range (k + 1), a (j + l)) + δ / 2 := by
            rw [Finset.sum_range_succ]; ring
  refine ⟨fun M ↦ ?_, ?_⟩
  · have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
    obtain ⟨K, hK⟩ := exists_nat_gt ((max M 0 + ‖z₀‖ + δ) / ‖T‖)
    filter_upwards [eventually_ge_atTop K] with k hk q hq
    have hsum_l : Summable (fun j : ℕ ↦ a (j + l)) := (summable_nat_add_iff l).mpr hsum
    have hpart_le : (∑ j ∈ Finset.range k, a (j + l)) ≤ ∑' j : ℕ, a (j + l) :=
      hsum_l.sum_le_tsum (Finset.range k) fun j _ ↦ ha_nonneg (j + l)
    have hdist_lt : ‖projZ (F^[k] q) - (z₀ + ((l + k : ℕ) : ℂ) * T)‖ < δ := by
      linarith [hz_ind q hq k, hpart_le, htail_l]
    have hmul_gt : max M 0 + ‖z₀‖ + δ < ((l + k : ℕ) : ℝ) * ‖T‖ := by
      have hk_le : (K : ℝ) ≤ ((l + k : ℕ) : ℝ) := by exact_mod_cast (hk.trans (Nat.le_add_left k l))
      exact (div_lt_iff₀ hT_pos).mp (hK.trans_le hk_le)
    have htri1 : ‖((l + k : ℕ) : ℂ) * T‖ ≤
        ‖z₀ + ((l + k : ℕ) : ℂ) * T‖ + ‖z₀‖ := by
      simpa [add_comm] using norm_add_le (z₀ + ((l + k : ℕ) : ℂ) * T) (-z₀)
    have htri2 : ‖z₀ + ((l + k : ℕ) : ℂ) * T‖ ≤
        ‖projZ (F^[k] q)‖ + ‖projZ (F^[k] q) - (z₀ + ((l + k : ℕ) : ℂ) * T)‖ := by
      have h := norm_sub_le (projZ (F^[k] q)) (projZ (F^[k] q) - (z₀ + ((l + k : ℕ) : ℂ) * T))
      simpa [sub_sub_cancel] using h
    rw [norm_mul, Complex.norm_natCast] at htri1
    linarith [le_max_left M 0]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hshift_tendsto : Tendsto (fun k : ℕ ↦ ρ (l + k)) atTop (𝓝 0) := by
      simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat l).mpr hρ_tendsto
    filter_upwards [hshift_tendsto.eventually (Iio_mem_nhds hε)] with k hk q hq
    rw [dist_zero_left]
    exact (hw_iter q hq k).trans_lt hk

/-- **Shrunk-radius uniform coordinate escape at an attracting fixed point**:
if $z_0$ is an attracting fixed point of $b(z) = z + p(z)$ and the hypotheses of the shifted-bidisc
perturbation criterion hold together with $\lim_{k\to\infty}\rho_k = 0$, then there exist a shrunk
radius $\delta' \in (0, \delta)$ and $L \in \mathbb{N}$ such that on
$D(z_0 + l T, \delta' / 2) \times D(0, \rho_l)$ ($l \geq L$), $\pi_z(F^{[k]})$ diverges uniformly
to $\infty$ and $\pi_w(F^{[k]})$ tends uniformly to $0$. -/
theorem exists_shrunk_radius_tendstoUniformlyOn_skewProduct {T z₀ : ℂ} (hT : T ≠ 0)
    {p g : ℂ → ℂ} (hp_per : Function.Periodic p T)
    (hz₀ : Dynamics.IsAttractingFixedPt (fun z ↦ z + p z) z₀)
    {h : EuclideanSpace ℂ (Fin 2) → ℂ} (hh : Continuous h)
    {δ : ℝ} (hδ : 0 < δ)
    {ρ : ℕ → ℝ} (hρ_pos : ∀ k, 0 < ρ k) (hρ_tendsto : Tendsto ρ atTop (𝓝 0))
    (hρ_maps : ∀ k, MapsTo g (closedBall 0 (ρ k)) (closedBall 0 (ρ (k + 1))))
    (hsum : Summable (fun k : ℕ ↦ ρ k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) δ (ρ k))) :
    let f : ℂ → ℂ := fun z ↦ z + p z + T
    let F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      skewProduct f g (fun z w ↦ h !₂[z, w])
    ∃ δ' ∈ Set.Ioo 0 δ, ∃ L : ℕ, ∀ l ≥ L,
      let V_l : Set (EuclideanSpace ℂ (Fin 2)) :=
        {q | q 0 ∈ ball (z₀ + (l : ℂ) * T) (δ' / 2) ∧ q 1 ∈ ball 0 (ρ l)}
      (∀ M : ℝ, ∀ᶠ k in atTop, ∀ q ∈ V_l, M ≤ ‖projZ (F^[k] q)‖) ∧
        TendstoUniformlyOn (fun k q ↦ projW (F^[k] q)) (fun _ ↦ 0) atTop V_l := by
  intro f F
  let b : ℂ → ℂ := fun z ↦ z + p z
  have hmid1 : ‖deriv b z₀‖ < (‖deriv b z₀‖ + 1) / 2 := by linarith [hz₀.norm_deriv_lt_one]
  have hmid2 : (‖deriv b z₀‖ + 1) / 2 < 1 := by linarith [hz₀.norm_deriv_lt_one]
  obtain ⟨r_b, hr_b, _, hb_lip, _, _⟩ := hz₀.exists_ball_mapsTo_and_norm_iterate_le hmid1 hmid2
  let δ' : ℝ := min (δ / 2) r_b
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) hr_b
  have hδ'_lt : δ' < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hb_contract : ∀ z ∈ ball z₀ δ', ‖(z + p z) - z₀‖ ≤ ‖z - z₀‖ := fun z hz ↦ by
    have hz_rb : z ∈ ball z₀ r_b := ball_subset_ball (min_le_right _ _) hz
    have h1 := hb_lip z hz_rb
    have h2 : ((‖deriv b z₀‖ + 1) / 2) * ‖z - z₀‖ ≤ 1 * ‖z - z₀‖ :=
      mul_le_mul_of_nonneg_right hmid2.le (norm_nonneg _)
    dsimp [b] at h1
    linarith
  have hsum' : Summable (fun k : ℕ ↦ ρ k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) δ' (ρ k)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hρ_pos k).le (shiftedBidiscSup_nonneg hh hδ'_pos.le (hρ_pos k).le))
      (fun k ↦ mul_le_mul_of_nonneg_left
        (shiftedBidiscSup_mono hh hδ'_pos.le (hρ_pos k).le hδ'_lt.le le_rfl) (hρ_pos k).le)
      hsum
  obtain ⟨L, hL⟩ := tendstoUniformlyOn_skewProduct_shiftedBidisc hT hp_per hh hδ'_pos hb_contract
    hρ_pos hρ_tendsto hρ_maps hsum'
  exact ⟨δ', ⟨hδ'_pos, hδ'_lt⟩, L, hL⟩

/-- **Counterexample to unshrunk-radius uniform escape on
$D(l T, \delta / 2) \times D(0, \rho_l)$**:
for $T = 2\pi i$, $p(z) = 1 - e^z$, $z_0 = 0$, $g(w) = w / 2$, $h = 0$, $\rho_k = 2^{-k}$, and
$\delta = 16$, every hypothesis of the summable perturbation theorem together with
$\lim_{k\to\infty}\rho_k = 0$ holds, yet for every $l \in \mathbb{N}$ the point
$q_l = (\log(1 + 2\pi i) + l T, 0)$ lies in $D(l T, \delta / 2) \times D(0, \rho_l)$ and satisfies
$F^{[k]}(q_l) = q_l$ for all $k \in \mathbb{N}$, so $\pi_z(F^{[k]})$ does not diverge to $\infty$
on $D(l T, \delta / 2) \times D(0, \rho_l)$. -/
theorem not_tendsto_cobounded_unshrunk_delta_sublemma :
    let T : ℂ := 2 * Real.pi * Complex.I
    let p : ℂ → ℂ := fun z ↦ 1 - Complex.exp z
    let z₀ : ℂ := 0
    let f : ℂ → ℂ := fun z ↦ z + p z + T
    let g : ℂ → ℂ := fun w ↦ w / 2
    let h : EuclideanSpace ℂ (Fin 2) → ℂ := 0
    let F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      skewProduct f g (fun z w ↦ h !₂[z, w])
    let ρ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let δ : ℝ := 16
    T ≠ 0 ∧
      Differentiable ℂ p ∧
      Function.Periodic p T ∧
      Dynamics.IsAttractingFixedPt (fun z ↦ z + p z) z₀ ∧
      Differentiable ℂ g ∧
      Dynamics.IsAttractingFixedPt g 0 ∧
      Differentiable ℂ h ∧
      0 < δ ∧
      (∀ k : ℕ, 0 < ρ k) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      (∀ k : ℕ, MapsTo g (closedBall 0 (ρ k)) (closedBall 0 (ρ (k + 1)))) ∧
      Summable (fun k : ℕ ↦ ρ k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) δ (ρ k)) ∧
      (∀ l : ℕ,
        let q_l : EuclideanSpace ℂ (Fin 2) := !₂[Complex.log (1 + T) + (l : ℂ) * T, 0]
        q_l 0 ∈ ball ((l : ℂ) * T) (δ / 2) ∧
          q_l 1 ∈ ball 0 (ρ l) ∧
          (∀ k : ℕ, F^[k] q_l = q_l) ∧
          ¬ ∀ M : ℝ, ∀ᶠ k in atTop,
            ∀ q : EuclideanSpace ℂ (Fin 2),
              q 0 ∈ ball (z₀ + (l : ℂ) * T) (δ / 2) ∧ q 1 ∈ ball 0 (ρ l) →
                M ≤ ‖projZ (F^[k] q)‖) ∧
      ¬ ∃ L : ℕ, ∀ l ≥ L, ∀ M : ℝ, ∀ᶠ k in atTop,
        ∀ q : EuclideanSpace ℂ (Fin 2),
          q 0 ∈ ball (z₀ + (l : ℂ) * T) (δ / 2) ∧ q 1 ∈ ball 0 (ρ l) →
            M ≤ ‖projZ (F^[k] q)‖ := by
  intro T p z₀ f g h F ρ δ
  have hT_ne : T ≠ 0 := Complex.two_pi_I_ne_zero
  have hp_diff : Differentiable ℂ p := (differentiable_const 1).sub Complex.differentiable_exp
  have hp_per : Function.Periodic p T := fun z ↦ by
    dsimp [p, T]
    rw [Complex.exp_periodic z]
  have hz₀_attr : Dynamics.IsAttractingFixedPt (fun z ↦ z + p z) z₀ := by
    have hd : HasDerivAt (fun z ↦ z + (1 - Complex.exp z)) (1 + (0 - Complex.exp 0)) 0 :=
      (hasDerivAt_id 0).add ((hasDerivAt_const 0 1).sub (Complex.hasDerivAt_exp 0))
    rw [Complex.exp_zero] at hd
    refine ⟨by simp [Function.IsFixedPt, z₀, p], hd.differentiableAt, ?_⟩
    rw [show (fun z ↦ z + p z) = fun z ↦ z + (1 - Complex.exp z) from rfl, show z₀ = 0 from rfl,
      hd.deriv]
    norm_num
  have hg_diff : Differentiable ℂ g := differentiable_id.div_const 2
  have hg0_attr : Dynamics.IsAttractingFixedPt g 0 := by
    have hd : HasDerivAt g (1 / 2) 0 := by
      simpa [g] using (hasDerivAt_id (0 : ℂ)).div_const (2 : ℂ)
    refine ⟨by simp [Function.IsFixedPt, g], hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    norm_num
  have hh_diff : Differentiable ℂ h := differentiable_const 0
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hρ_pos : ∀ k : ℕ, 0 < ρ k := fun k ↦ by dsimp [ρ]; positivity
  have hρ_tendsto : Tendsto ρ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hρ_maps : ∀ k : ℕ, MapsTo g (closedBall 0 (ρ k)) (closedBall 0 (ρ (k + 1))) := by
    intro k w hw
    rw [mem_closedBall_zero_iff] at hw ⊢
    dsimp [g, ρ] at hw ⊢
    rw [norm_div, Complex.norm_ofNat, pow_succ]
    linarith
  have hsum : Summable (fun k : ℕ ↦ ρ k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) δ (ρ k)) := by
    have hzero : (fun k : ℕ ↦ ρ k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) δ (ρ k)) = 0 := by
      ext k
      have hsup0 : shiftedBidiscSup h (z₀ + (k : ℂ) * T) δ (ρ k) = 0 :=
        le_antisymm
          (shiftedBidiscSup_le_of_forall_le hδ_pos.le (hρ_pos k).le fun _ _ _ ↦ by simp [h])
          (shiftedBidiscSup_nonneg hh_diff.continuous hδ_pos.le (hρ_pos k).le)
      simp [hsup0]
    rw [hzero]
    exact summable_zero
  have hlog_lt : ‖Complex.log (1 + T)‖ < 8 := by
    have hre1 : (1 + T).re = 1 := by simp [T]
    have hnorm_ge1 : 1 ≤ ‖1 + T‖ := by
      calc (1 : ℝ) = |(1 + T).re| := by rw [hre1]; norm_num
        _ ≤ ‖1 + T‖ := Complex.abs_re_le_norm (1 + T)
    have hnorm_pos : 0 < ‖1 + T‖ := zero_lt_one.trans_le hnorm_ge1
    have hnorm_lt_exp4 : ‖1 + T‖ < Real.exp 4 := by
      have hT_norm : ‖T‖ = 2 * Real.pi := by
        dsimp [T]
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg Real.pi_pos.le]
      have htri : ‖1 + T‖ ≤ 1 + 2 * Real.pi := by
        calc ‖1 + T‖ ≤ ‖(1 : ℂ)‖ + ‖T‖ := norm_add_le 1 T
          _ = 1 + 2 * Real.pi := by rw [norm_one, hT_norm]
      have h9 : 1 + 2 * Real.pi < 16 := by linarith [Real.pi_lt_four]
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
        calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hexp1 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      exact (htri.trans_lt h9).trans_le hexp4
    have hlog_nn : 0 ≤ Real.log ‖1 + T‖ := Real.log_nonneg hnorm_ge1
    have hlog_lt4 : Real.log ‖1 + T‖ < 4 := by
      have hlt := Real.log_lt_log hnorm_pos hnorm_lt_exp4
      rwa [Real.log_exp] at hlt
    have harg_lt4 : |Complex.arg (1 + T)| < 4 :=
      (Complex.abs_arg_le_pi (1 + T)).trans_lt Real.pi_lt_four
    calc ‖Complex.log (1 + T)‖
        = ‖(Real.log ‖1 + T‖ : ℂ) + (Complex.arg (1 + T) : ℂ) * Complex.I‖ := by
          rw [Complex.log]
      _ ≤ ‖(Real.log ‖1 + T‖ : ℂ)‖ + ‖(Complex.arg (1 + T) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |Real.log ‖1 + T‖| + |Complex.arg (1 + T)| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < 4 + 4 := by rw [abs_of_nonneg hlog_nn]; linarith
      _ = 8 := by norm_num
  have h1T_ne : 1 + T ≠ 0 := fun h0 ↦ by
    have hre : (1 + T).re = 0 := by rw [h0, Complex.zero_re]
    simp [T] at hre
  have hql_all : ∀ l : ℕ,
      let q_l : EuclideanSpace ℂ (Fin 2) := !₂[Complex.log (1 + T) + (l : ℂ) * T, 0]
      q_l 0 ∈ ball ((l : ℂ) * T) (δ / 2) ∧
        q_l 1 ∈ ball 0 (ρ l) ∧
        (∀ k : ℕ, F^[k] q_l = q_l) ∧
        ¬ ∀ M : ℝ, ∀ᶠ k in atTop,
          ∀ q : EuclideanSpace ℂ (Fin 2),
            q 0 ∈ ball (z₀ + (l : ℂ) * T) (δ / 2) ∧ q 1 ∈ ball 0 (ρ l) →
              M ≤ ‖projZ (F^[k] q)‖ := by
    intro l q_l
    have hq0 : q_l 0 ∈ ball ((l : ℂ) * T) (δ / 2) := by
      rw [mem_ball, dist_eq_norm]
      change ‖Complex.log (1 + T) + (l : ℂ) * T - (l : ℂ) * T‖ < 16 / 2
      rw [add_sub_cancel_right]
      linarith
    have hq1 : q_l 1 ∈ ball 0 (ρ l) := by
      change (0 : ℂ) ∈ ball 0 (ρ l)
      exact mem_ball_self (hρ_pos l)
    have hexp_ql : Complex.exp (q_l 0) = 1 + T := by
      change Complex.exp (Complex.log (1 + T) + (l : ℂ) * T) = 1 + T
      have hper_nat : Complex.exp (Complex.log (1 + T) + (l : ℂ) * T) =
          Complex.exp (Complex.log (1 + T)) := by
        simpa [T, mul_assoc] using Complex.exp_periodic.nat_mul l (Complex.log (1 + T))
      rw [hper_nat, Complex.exp_log h1T_ne]
    have hfix_ql : Function.IsFixedPt F q_l := by
      change skewProduct f g (fun z w ↦ h !₂[z, w]) !₂[Complex.log (1 + T) + (l : ℂ) * T, 0] =
        !₂[Complex.log (1 + T) + (l : ℂ) * T, 0]
      rw [skewProduct_apply]
      have hf_ql : f (Complex.log (1 + T) + (l : ℂ) * T) =
          Complex.log (1 + T) + (l : ℂ) * T := by
        dsimp [f, p]
        have hexp' : Complex.exp (Complex.log (1 + T) + (l : ℂ) * T) = 1 + T := hexp_ql
        rw [hexp']
        ring
      have hg0 : g 0 = 0 := by simp [g]
      rw [hf_ql, zero_mul, add_zero, hg0]
    have hiter_ql : ∀ k : ℕ, F^[k] q_l = q_l := fun k ↦ hfix_ql.iterate k
    refine ⟨hq0, hq1, hiter_ql, fun hesc ↦ ?_⟩
    obtain ⟨k, hk⟩ := (hesc (‖q_l 0‖ + 1)).exists
    have hq0_z₀ : q_l 0 ∈ ball (z₀ + (l : ℂ) * T) (δ / 2) := by simpa [z₀] using hq0
    have hle := hk q_l ⟨hq0_z₀, hq1⟩
    rw [hiter_ql k, projZ_def] at hle
    linarith
  refine ⟨hT_ne, hp_diff, hp_per, hz₀_attr, hg_diff, hg0_attr, hh_diff, hδ_pos, hρ_pos,
    hρ_tendsto, hρ_maps, hsum, hql_all, ?_⟩
  rintro ⟨L, hL⟩
  exact (hql_all L).2.2.2 (hL L le_rfl)

end ShiftedBidiscEscape

/-! ### Part 3: Summability Criterion for Bulging Wandering Domains -/

section BulgingTheorem

private lemma nat_seq_tendsto_atTop_or_exists_infinite_fiber (idx : ℕ → ℕ) :
    Tendsto idx atTop atTop ∨ ∃ m : ℕ, {j : ℕ | idx j = m}.Infinite := by
  by_cases ht : Tendsto idx atTop atTop
  · exact Or.inl ht
  · right
    rw [Filter.tendsto_atTop] at ht
    push Not at ht
    obtain ⟨M, hM⟩ := ht
    have hinf_lt : {j : ℕ | idx j < M}.Infinite := by
      rw [Set.infinite_iff_frequently_cofinite, Nat.cofinite_eq_atTop]
      exact hM
    have hpig : ∀ N : ℕ, {j : ℕ | idx j < N}.Infinite → ∃ m : ℕ, {j : ℕ | idx j = m}.Infinite := by
      intro N
      induction N with
      | zero =>
        intro h0
        simp at h0
      | succ N ih =>
        intro hN
        have hsplit : {j : ℕ | idx j < N + 1} = {j : ℕ | idx j < N} ∪ {j : ℕ | idx j = N} := by
          ext j
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          omega
        rw [hsplit, Set.infinite_union] at hN
        rcases hN with hlt | heq
        · exact ih hlt
        · exact ⟨N, heq⟩
    exact hpig M hinf_lt

private lemma tendstoUniformlyOnCompacts_const_of_forall_nhds {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {G : ℕ → X → Y} {y₀ : Y}
    (hnhds : ∀ B ∈ 𝓝 y₀, ∀ᶠ k in atTop, ∀ x : X, G k x ∈ B) :
    TendstoUniformlyOnCompacts G (fun _ ↦ y₀) := by
  intro K _ W hW
  have hWy₀ : W ∈ 𝓝 (y₀, y₀) := nhds_le_nhdsSet (mem_diagonal y₀) hW
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hWy₀
  obtain ⟨A, hA, B, hB, hAB⟩ := hWy₀
  have hy₀A : y₀ ∈ A := mem_of_mem_nhds hA
  filter_upwards [hnhds B hB] with k hk x _
  exact hAB ⟨hy₀A, hk x⟩

private lemma normal_of_eventually_nhds_const
    {Y MY HY : Type*} [TopologicalSpace Y] [NormedAddCommGroup MY] [NormedSpace ℂ MY]
    [TopologicalSpace HY] [ChartedSpace HY Y] {I_Y : ModelWithCorners ℂ MY HY}
    (U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin 2)))
    {F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)} (hF : Differentiable ℂ F)
    (emb : EuclideanSpace ℂ (Fin 2) → Y)
    (hemb : MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) I_Y emb)
    (y₀ : Y)
    (hnhds : ∀ B ∈ 𝓝 y₀, ∀ᶠ k in atTop, ∀ p : U, emb (F^[k] p.1) ∈ B) :
    ∀ seq : ℕ → U → EuclideanSpace ℂ (Fin 2),
      (∀ j, seq j ∈ Set.range fun k : ℕ ↦ fun p : U ↦ F^[k] p.1) →
      ∃ (φ : ℕ → ℕ) (Φ : U → Y),
        StrictMono φ ∧
        (let : ChartedSpace (EuclideanSpace ℂ (Fin 2)) U :=
          TopologicalSpace.Opens.instChartedSpace U
        MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) I_Y Φ) ∧
        TendstoUniformlyOnCompacts (fun j ↦ emb ∘ seq (φ j)) Φ := by
  let : ChartedSpace (EuclideanSpace ℂ (Fin 2)) U := TopologicalSpace.Opens.instChartedSpace U
  intro seq hseq
  choose idx hidx using hseq
  rcases nat_seq_tendsto_atTop_or_exists_infinite_fiber idx with htop | ⟨m, hm_inf⟩
  · refine ⟨id, fun _ ↦ y₀, strictMono_id, mdifferentiable_const, ?_⟩
    have hfull : TendstoUniformlyOnCompacts (fun k (p : U) ↦ emb (F^[k] p.1)) (fun _ ↦ y₀) :=
      tendstoUniformlyOnCompacts_const_of_forall_nhds hnhds
    intro K hK W hW
    filter_upwards [htop.eventually (hfull K hK W hW)] with j hj p hp
    have heq := congrFun (hidx j) p
    dsimp only [Function.comp_apply, id_eq]
    rw [← heq]
    exact hj p hp
  · classical
    let φ : ℕ → ℕ := Nat.nth (fun j ↦ idx j = m)
    let Φ : U → Y := fun p ↦ emb (F^[m] p.1)
    have hsub_diff : MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin 2))
        𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) (Subtype.val : U → EuclideanSpace ℂ (Fin 2)) :=
      (contMDiff_subtype_val (n := 1) (U := U)).mdifferentiable one_ne_zero
    have hΦ_diff : MDifferentiable 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) I_Y Φ := fun p ↦
      (hemb (F^[m] p.1)).comp p (((hF.iterate m).mdifferentiable p.1).comp p (hsub_diff p))
    refine ⟨φ, Φ, Nat.nth_strictMono hm_inf, hΦ_diff, fun K _ W hW ↦ ?_⟩
    have hdiag : ∀ p : U, (Φ p, Φ p) ∈ W :=
      fun p ↦ mem_of_mem_nhds (nhds_le_nhdsSet (mem_diagonal (Φ p)) hW)
    filter_upwards with j p _
    have hjm : idx (φ j) = m := Nat.nth_mem_of_infinite hm_inf j
    have heq := congrFun (hidx (φ j)) p
    change (Φ p, emb (seq (φ j) p)) ∈ W
    rw [← heq, hjm]
    exact hdiag p

private lemma toProjectiveSpace_eq_affineParam_zero {q : EuclideanSpace ℂ (Fin 2)}
    (hq0 : q 0 ≠ 0) :
    toProjectiveSpace 2 q =
      TauCeti.ComplexProjectiveSpace.affineParam 0 ![q 1 / q 0, 1 / q 0] := by
  have hins0 : Fin.insertNth (α := fun _ ↦ ℂ) (Fin.last 2) 1 q.ofLp 0 = q 0 := rfl
  have hmem : toProjectiveSpace 2 q ∈ (TauCeti.ComplexProjectiveSpace.affineChart 0).source := by
    rw [TauCeti.ComplexProjectiveSpace.affineChart_source, toProjectiveSpace_apply,
      TauCeti.ComplexProjectiveSpace.affineParam_mem_affineOpen_iff, hins0]
    exact hq0
  have hchart : TauCeti.ComplexProjectiveSpace.affineChart 0 (toProjectiveSpace 2 q) =
      ![q 1 / q 0, 1 / q 0] := by
    ext j
    rw [toProjectiveSpace_def, TauCeti.ComplexProjectiveSpace.affineChart_transition]
    fin_cases j <;> rfl
  have hleft := (TauCeti.ComplexProjectiveSpace.affineChart 0).left_inv hmem
  rw [hchart, TauCeti.ComplexProjectiveSpace.affineChart_symm_apply] at hleft
  exact hleft.symm

private lemma subset_projectiveFatouSet_of_escape {V : Set (EuclideanSpace ℂ (Fin 2))}
    (hVo : IsOpen V) {F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hF : Differentiable ℂ F)
    (hescZ : ∀ M : ℝ, ∀ᶠ k in atTop, ∀ q ∈ V, M ≤ ‖projZ (F^[k] q)‖)
    (hconvW : TendstoUniformlyOn (fun k q ↦ projW (F^[k] q)) (fun _ ↦ 0) atTop V) :
    V ⊆ projectiveFatouSet F := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin 2)) := ⟨V, hVo⟩
  let y₀ : TauCeti.ComplexProjectiveSpace 2 :=
    TauCeti.ComplexProjectiveSpace.affineParam 0 0
  have hnorm : let : ChartedSpace (EuclideanSpace ℂ (Fin 2)) U :=
      TopologicalSpace.Opens.instChartedSpace U
      IsProjectiveNormal (EuclideanSpace ℂ (Fin 2)) 2
        (Set.range fun k : ℕ ↦ fun p : U ↦ F^[k] p.1) := by
    refine normal_of_eventually_nhds_const U hF (toProjectiveSpace 2)
      (mdifferentiable_toProjectiveSpace 2) y₀ fun B hB ↦ ?_
    have hpre : (TauCeti.ComplexProjectiveSpace.affineParam 0) ⁻¹' B ∈ 𝓝 (0 : Fin 2 → ℂ) :=
      (TauCeti.ComplexProjectiveSpace.continuous_affineParam 0).continuousAt.preimage_mem_nhds hB
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    have hw_lt1 : ∀ᶠ k in atTop, ∀ q ∈ V, ‖projW (F^[k] q)‖ < 1 := by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconvW) 1 one_pos] with k hk q hq
      simpa [dist_zero_left] using hk q hq
    filter_upwards [hescZ (max 1 (1 / ε + 1)), hw_lt1] with k hkZ hkW p
    have hz_ge : max 1 (1 / ε + 1) ≤ ‖(F^[k] p.1) 0‖ := hkZ p.1 p.2
    have hz_gt_inv : 1 / ε < ‖(F^[k] p.1) 0‖ :=
      (lt_of_lt_of_le (by linarith) (le_max_right 1 (1 / ε + 1))).trans_le hz_ge
    have hz_pos : 0 < ‖(F^[k] p.1) 0‖ := (div_pos one_pos hε).trans hz_gt_inv
    have hz_ne : (F^[k] p.1) 0 ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
    have hinv_lt : 1 / ‖(F^[k] p.1) 0‖ < ε := (div_lt_iff₀ hz_pos).mpr
      ((div_lt_iff₀ hε).mp hz_gt_inv |> fun h ↦ by linarith)
    have hw_lt : ‖(F^[k] p.1) 1‖ < 1 := hkW p.1 p.2
    have hcoord_ball : ![(F^[k] p.1) 1 / (F^[k] p.1) 0, 1 / (F^[k] p.1) 0] ∈
        ball (0 : Fin 2 → ℂ) ε := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hε]
      intro j
      fin_cases j
      · dsimp
        rw [norm_div]
        have hdiv_le : ‖(F^[k] p.1) 1‖ / ‖(F^[k] p.1) 0‖ ≤ 1 / ‖(F^[k] p.1) 0‖ :=
          div_le_div_of_nonneg_right hw_lt.le hz_pos.le
        exact hdiv_le.trans_lt hinv_lt
      · dsimp
        rw [norm_div, norm_one]
        exact hinv_lt
    rw [toProjectiveSpace_eq_affineParam_zero hz_ne]
    exact hball hcoord_ball
  exact fun z hz ↦ ⟨U, hz, hnorm⟩

private lemma subset_productSphereFatouSet_of_escape {V : Set (EuclideanSpace ℂ (Fin 2))}
    (hVo : IsOpen V) {F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hF : Differentiable ℂ F)
    (hescZ : ∀ M : ℝ, ∀ᶠ k in atTop, ∀ q ∈ V, M ≤ ‖projZ (F^[k] q)‖)
    (hconvW : TendstoUniformlyOn (fun k q ↦ projW (F^[k] q)) (fun _ ↦ 0) atTop V) :
    V ⊆ productSphereFatouSet F := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℂ (Fin 2)) := ⟨V, hVo⟩
  let y₀ : Fin 2 → OnePoint ℂ := ![OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)]
  have hnorm : let : ChartedSpace (EuclideanSpace ℂ (Fin 2)) U :=
      TopologicalSpace.Opens.instChartedSpace U
      IsProductSphereNormal (EuclideanSpace ℂ (Fin 2)) 2
        (Set.range fun k : ℕ ↦ fun p : U ↦ F^[k] p.1) := by
    refine normal_of_eventually_nhds_const U hF (toProductSphere 2)
      (mdifferentiable_toProductSphere 2) y₀ fun B hB ↦ ?_
    rw [nhds_pi, Filter.mem_pi'] at hB
    obtain ⟨I, t, ht_mem, ht_sub⟩ := hB
    have h0_nhds : t 0 ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) := ht_mem 0
    have h1_nhds : t 1 ∈ 𝓝 ((0 : ℂ) : OnePoint ℂ) := ht_mem 1
    obtain ⟨C, ⟨_, hCcpt⟩, hCsub⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp h0_nhds
    obtain ⟨R, hR⟩ := hCcpt.isBounded.subset_closedBall (0 : ℂ)
    have hpre1 : ((↑) : ℂ → OnePoint ℂ) ⁻¹' (t 1) ∈ 𝓝 (0 : ℂ) :=
      OnePoint.continuous_coe.continuousAt.preimage_mem_nhds h1_nhds
    obtain ⟨ε, hε, hball1⟩ := Metric.mem_nhds_iff.mp hpre1
    have hw_lt : ∀ᶠ k in atTop, ∀ q ∈ V, ‖projW (F^[k] q)‖ < ε := by
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconvW) ε hε] with k hk q hq
      simpa [dist_zero_left] using hk q hq
    filter_upwards [hescZ (max R 0 + 1), hw_lt] with k hkZ hkW p
    refine ht_sub fun i _ ↦ ?_
    fin_cases i
    · rw [toProductSphere_apply]
      have hnotC : (F^[k] p.1) 0 ∉ C := fun hmemC ↦ by
        have hle : ‖(F^[k] p.1) 0‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hmemC
        have hge : max R 0 + 1 ≤ ‖(F^[k] p.1) 0‖ := hkZ p.1 p.2
        linarith [le_max_left R 0]
      exact hCsub (Or.inl (mem_image_of_mem _ hnotC))
    · rw [toProductSphere_apply]
      exact hball1 (mem_ball_zero_iff.mpr (hkW p.1 p.2))
  exact fun z hz ↦ ⟨U, hz, hnorm⟩

private lemma preimage_iterate_subset_of_preimage_subset {α : Type*} {F : α → α} {S : Set α}
    (hpre : F ⁻¹' S ⊆ S) (n : ℕ) : F^[n] ⁻¹' S ⊆ S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ, Set.preimage_comp]
    exact (Set.preimage_mono ih).trans hpre

/-- For $T \neq 0$, an entire $T$-periodic function $p$, and an attracting fixed point $z_0$ of
$b(z) = z + p(z)$, the Fatou component of $f(z) = z + p(z) + T$ at $z_0$ coincides with
`fatouComponentAt b z₀`. -/
theorem fatouComponentAt_add_periodic_shift_eq {T z₀ : ℂ} (hT : T ≠ 0) {p : ℂ → ℂ}
    (hp : Differentiable ℂ p) (hp_per : Function.Periodic p T)
    (hz₀ : Dynamics.IsAttractingFixedPt (fun z ↦ z + p z) z₀) :
    fatouComponentAt (fun z ↦ z + p z + T) z₀ = fatouComponentAt (fun z ↦ z + p z) z₀ := by
  simp only [fatouComponentAt_def, fatouSet_add_periodic_shift hT hp hp_per hz₀]

/-- **Summability criterion for bulging wandering domains**:
let $F(z, w) = (z + p(z) + T + w h(z, w), g(w))$ where $T \neq 0$, $p$ is entire and $T$-periodic,
$b(z) = z + p(z)$ has an attracting fixed point at $z_0$, $g$ is entire with an attracting fixed
point at $0$, and $h : \mathbb{C}^2 \to \mathbb{C}$ is entire. Suppose there exist $\delta > 0$
and a sequence $(\rho_k)_{k \in \mathbb{N}}$ of positive real numbers such that
$g(\overline{D(0, \rho_k)}) \subseteq \overline{D(0, \rho_{k+1})}$ for all $k \in \mathbb{N}$ and
$\sum_{k=0}^\infty \rho_k \sup_{\|z - (z_0 + k T)\| \leq \delta,\, \|w\| \leq \rho_k} \|h(z, w)\|
< \infty$. Then the Fatou component $U_0$ of $f(z) = z + p(z) + T$ around $z_0$ is a wandering
domain of $f$ that bulges on $\{w = 0\}$ in $\widehat{\mathbb{C}^2}$, $\mathbf{P}_2\mathbb{C}$,
and $(\widehat{\mathbb{C}})^2$. -/
theorem bulging_wanderingDomain_of_summable {T z₀ : ℂ} (hT : T ≠ 0)
    {p : ℂ → ℂ} (hp : Differentiable ℂ p) (hp_per : Function.Periodic p T)
    (hz₀ : Dynamics.IsAttractingFixedPt (fun z ↦ z + p z) z₀)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0 : Dynamics.IsAttractingFixedPt g 0)
    {h : EuclideanSpace ℂ (Fin 2) → ℂ} (hh : Differentiable ℂ h)
    {δ : ℝ} (hδ : 0 < δ)
    {ρ : ℕ → ℝ} (hρ_pos : ∀ k, 0 < ρ k)
    (hρ_maps : ∀ k, MapsTo g (closedBall 0 (ρ k)) (closedBall 0 (ρ (k + 1))))
    (hsum : Summable (fun k : ℕ ↦ ρ k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) δ (ρ k))) :
    let f : ℂ → ℂ := fun z ↦ z + p z + T
    let F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      skewProduct f g (fun z w ↦ h !₂[z, w])
    let U₀ : Set ℂ := fatouComponentAt (fun z ↦ z + p z) z₀
    IsWanderingFatouComponent f U₀ ∧
      IsOnePointBulging F U₀ 0 ∧
      IsProjectiveBulging F U₀ 0 ∧
      IsProductSphereBulging F U₀ 0 := by
  intro f F U₀
  let b : ℂ → ℂ := fun z ↦ z + p z
  have hf_diff : Differentiable ℂ f := (differentiable_id.add hp).add_const T
  have hF_diff : Differentiable ℂ F :=
    differentiable_skewProduct hf_diff hg (by simpa only [pair_mk_self] using hh)
  obtain ⟨hU₀_basin, _, _, _, _, _, hwand⟩ :=
    wanderingDomains_of_periodic_perturbation hT hp hp_per hz₀
  have hU₀_wand : IsWanderingFatouComponent f U₀ := by
    simpa [U₀] using hwand 0
  let α_g : ℝ := (1 + ‖deriv g 0‖) / 2
  have hα_gt : ‖deriv g 0‖ < α_g := by dsimp [α_g]; linarith [hg0.norm_deriv_lt_one]
  have hα_lt1 : α_g < 1 := by dsimp [α_g]; linarith [hg0.norm_deriv_lt_one]
  have hα_pos : 0 < α_g := by dsimp [α_g]; linarith [norm_nonneg (deriv g 0)]
  obtain ⟨r₀, hr₀, _, hg_lip, _, _⟩ := hg0.exists_ball_mapsTo_and_norm_iterate_le hα_gt hα_lt1
  let r_g : ℝ := r₀ / 2
  have hr_g : 0 < r_g := half_pos hr₀
  let ρTilde : ℕ → ℝ := fun k ↦ min (ρ k) (α_g ^ k * r_g)
  have hρT_pos : ∀ k, 0 < ρTilde k := fun k ↦
    lt_min (hρ_pos k) (mul_pos (pow_pos hα_pos k) hr_g)
  have hρT_tendsto : Tendsto ρTilde atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hρT_pos k).le) (fun k ↦ min_le_right _ _)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt1).mul_const r_g)
  have hρT_maps : ∀ k, MapsTo g (closedBall 0 (ρTilde k)) (closedBall 0 (ρTilde (k + 1))) := by
    intro k w hw
    have hw_ρ : w ∈ closedBall 0 (ρ k) :=
      closedBall_subset_closedBall (min_le_left _ _) hw
    have hgw_ρ : ‖g w‖ ≤ ρ (k + 1) := mem_closedBall_zero_iff.mp (hρ_maps k hw_ρ)
    have hw_α : ‖w‖ ≤ α_g ^ k * r_g :=
      (mem_closedBall_zero_iff.mp hw).trans (min_le_right _ _)
    have hw_r₀ : w ∈ ball 0 r₀ := by
      rw [mem_ball_zero_iff]
      have hpow_le1 : α_g ^ k ≤ 1 := pow_le_one₀ hα_pos.le hα_lt1.le
      calc ‖w‖ ≤ α_g ^ k * r_g := hw_α
        _ ≤ 1 * r_g := mul_le_mul_of_nonneg_right hpow_le1 hr_g.le
        _ < r₀ := by dsimp [r_g]; linarith
    have hgw_α : ‖g w‖ ≤ α_g ^ (k + 1) * r_g := by
      have hlip := hg_lip w hw_r₀
      rw [sub_zero, sub_zero] at hlip
      calc ‖g w‖ ≤ α_g * ‖w‖ := hlip
        _ ≤ α_g * (α_g ^ k * r_g) := mul_le_mul_of_nonneg_left hw_α hα_pos.le
        _ = α_g ^ (k + 1) * r_g := by rw [pow_succ', mul_assoc]
    exact mem_closedBall_zero_iff.mpr (le_min hgw_ρ hgw_α)
  have hρT_sum :
      Summable (fun k : ℕ ↦ ρTilde k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) δ (ρTilde k)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hρT_pos k).le
        (shiftedBidiscSup_nonneg hh.continuous hδ.le (hρT_pos k).le))
      (fun k ↦ mul_le_mul (min_le_left _ _)
        (shiftedBidiscSup_mono hh.continuous hδ.le (hρT_pos k).le le_rfl (min_le_left _ _))
        (shiftedBidiscSup_nonneg hh.continuous hδ.le (hρT_pos k).le) (hρ_pos k).le)
      hsum
  obtain ⟨δ', ⟨hδ'_pos, _⟩, L, hL⟩ :=
    exists_shrunk_radius_tendstoUniformlyOn_skewProduct hT hp_per hz₀ hh.continuous hδ
      hρT_pos hρT_tendsto hρT_maps hρT_sum
  let V : ℕ → Set (EuclideanSpace ℂ (Fin 2)) := fun l ↦
    {q | q 0 ∈ ball (z₀ + (l : ℂ) * T) (δ' / 2) ∧ q 1 ∈ ball 0 (ρTilde l)}
  have hV_open : ∀ l, IsOpen (V l) := fun l ↦
    (isOpen_ball.preimage differentiable_projZ.continuous).inter
      (isOpen_ball.preimage differentiable_projW.continuous)
  have hV_proj : ∀ l ≥ L, V l ⊆ projectiveFatouSet F := fun l hl ↦
    subset_projectiveFatouSet_of_escape (hV_open l) hF_diff (hL l hl).1 (hL l hl).2
  have hV_prod : ∀ l ≥ L, V l ⊆ productSphereFatouSet F := fun l hl ↦
    subset_productSphereFatouSet_of_escape (hV_open l) hF_diff (hL l hl).1 (hL l hl).2
  have hreach : ∀ z ∈ U₀, ∃ N ≥ L, F^[N] !₂[z, 0] ∈ V N := by
    intro z hz
    have htend : Tendsto (fun n : ℕ ↦ b^[n] z) atTop (𝓝 z₀) :=
      Dynamics.mem_attractingBasin_iff.mp (hU₀_basin hz)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (htend.eventually (ball_mem_nhds z₀ (half_pos hδ'_pos)))
    let N : ℕ := max N₀ L
    refine ⟨N, le_max_right _ _, ?_⟩
    rw [skewProduct_iterate_fiber_zero hg0.isFixedPt N z, iterate_add_periodic_shift hp_per N z]
    refine ⟨?_, ?_⟩
    · change b^[N] z + (N : ℂ) * T ∈ ball (z₀ + (N : ℂ) * T) (δ' / 2)
      rw [mem_ball, dist_add_right]
      exact hN₀ N (le_max_left _ _)
    · change (0 : ℂ) ∈ ball 0 (ρTilde N)
      exact mem_ball_self (hρT_pos N)
  have hproj_bulge : IsProjectiveBulging F U₀ 0 := by
    rw [isProjectiveBulging_iff]
    intro z hz
    obtain ⟨N, hNL, hFN⟩ := hreach z hz
    exact preimage_iterate_subset_of_preimage_subset
      (preimage_projectiveFatouSet_subset hF_diff) N (hV_proj N hNL hFN)
  have hprod_bulge : IsProductSphereBulging F U₀ 0 := by
    rw [isProductSphereBulging_iff]
    intro z hz
    obtain ⟨N, hNL, hFN⟩ := hreach z hz
    exact preimage_iterate_subset_of_preimage_subset
      (preimage_productSphereFatouSet_subset hF_diff) N (hV_prod N hNL hFN)
  exact ⟨hU₀_wand, hproj_bulge.isOnePointBulging hF_diff, hproj_bulge, hprod_bulge⟩

end BulgingTheorem

/-! ### Part 4: Partial-Order Growth Criterion and Herman--Baker Skew-Product Examples -/

section GrowthCorollaryAndExamples

private lemma norm_shift_add_one_le_mul {T z₀ : ℂ} (k : ℕ) :
    ‖z₀ + (k : ℂ) * T‖ + 1 ≤ (‖z₀‖ + ‖T‖ + 1) * ((k : ℝ) + 1) := by
  have htri : ‖z₀ + (k : ℂ) * T‖ ≤ ‖z₀‖ + (k : ℝ) * ‖T‖ := by
    calc ‖z₀ + (k : ℂ) * T‖ ≤ ‖z₀‖ + ‖(k : ℂ) * T‖ := norm_add_le _ _
      _ = ‖z₀‖ + (k : ℝ) * ‖T‖ := by rw [norm_mul, Complex.norm_natCast]
  nlinarith [norm_nonneg z₀, norm_nonneg T]

private lemma summable_shiftedBidiscSup_of_attracting_lt_one {T z₀ : ℂ}
    {g : ℂ → ℂ} (hg0 : Dynamics.IsAttractingFixedPt g 0)
    {h : EuclideanSpace ℂ (Fin 2) → ℂ} (hh : Differentiable ℂ h)
    (hord : partialOrderZ h < 1) :
    ∃ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) ∧
      (∀ k, MapsTo g (closedBall 0 (ρ k)) (closedBall 0 (ρ (k + 1)))) ∧
      Summable (fun k : ℕ ↦ ρ k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) 1 (ρ k)) := by
  let α : ℝ := (1 + ‖deriv g 0‖) / 2
  have hα_gt : ‖deriv g 0‖ < α := by dsimp [α]; linarith [hg0.norm_deriv_lt_one]
  have hα_lt1 : α < 1 := by dsimp [α]; linarith [hg0.norm_deriv_lt_one]
  have hα_pos : 0 < α := by dsimp [α]; linarith [norm_nonneg (deriv g 0)]
  obtain ⟨r₀, hr₀, _, hg_lip, _, _⟩ := hg0.exists_ball_mapsTo_and_norm_iterate_le hα_gt hα_lt1
  let δ_g : ℝ := r₀ / 2
  have hδ_g : 0 < δ_g := half_pos hr₀
  let ρ : ℕ → ℝ := fun k ↦ α ^ k * δ_g
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ mul_pos (pow_pos hα_pos k) hδ_g
  have hρ_le : ∀ k, ρ k ≤ δ_g := fun k ↦ by
    dsimp [ρ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hα_pos.le hα_lt1.le) hδ_g.le).trans_eq
      (one_mul δ_g)
  have hρ_maps : ∀ k, MapsTo g (closedBall 0 (ρ k)) (closedBall 0 (ρ (k + 1))) := by
    intro k w hw
    have hw_norm : ‖w‖ ≤ ρ k := mem_closedBall_zero_iff.mp hw
    have hw_ball : w ∈ ball 0 r₀ := by
      rw [mem_ball_zero_iff]
      exact (hw_norm.trans (hρ_le k)).trans_lt (half_lt_self hr₀)
    have hlip := hg_lip w hw_ball
    rw [sub_zero, sub_zero] at hlip
    refine mem_closedBall_zero_iff.mpr ?_
    calc ‖g w‖ ≤ α * ‖w‖ := hlip
      _ ≤ α * (α ^ k * δ_g) := mul_le_mul_of_nonneg_left hw_norm hα_pos.le
      _ = ρ (k + 1) := by dsimp [ρ]; rw [pow_succ', mul_assoc]
  have hord_ne_top : partialOrderZ h ≠ ⊤ := hord.ne_top
  have htoReal_lt1 : (partialOrderZ h).toReal < 1 := by
    have h := (ENNReal.toReal_lt_toReal hord_ne_top ENNReal.one_ne_top).mpr hord
    simpa using h
  let β : ℝ := ((partialOrderZ h).toReal + 1) / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith [ENNReal.toReal_nonneg (a := partialOrderZ h)]
  have hβ_lt1 : β < 1 := by dsimp [β]; linarith
  have hord_lt_β : partialOrderZ h < ENNReal.ofReal β := by
    rw [← ENNReal.ofReal_toReal hord_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hβ_pos).mpr (by dsimp [β]; linarith)
  obtain ⟨L, _, hL_bound⟩ :=
    exists_maxModulus2_le_exp_rpow_of_partialOrderZ_lt hh hδ_g hβ_pos hord_lt_β
  let C : ℝ := ‖z₀‖ + ‖T‖ + 1
  have hC_ge1 : 1 ≤ C := by dsimp [C]; linarith [norm_nonneg z₀, norm_nonneg T]
  have hlogα_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt1
  have hdecay : Tendsto (fun k : ℕ ↦ (2 * C) ^ β * (k : ℝ) ^ (-(1 - β))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ_lt1)).comp tendsto_natCast_atTop_atTop).const_mul
        ((2 * C) ^ β)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hdecay.eventually (Iio_mem_nhds (by linarith : 0 < -Real.log α / 2)))
  let K : ℕ := max (max K₀ 1) (Nat.ceil L)
  let q : ℝ := Real.exp (Real.log α / 2)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_tail : Summable (fun j : ℕ ↦
      ρ (j + K) * shiftedBidiscSup h (z₀ + ((j + K : ℕ) : ℂ) * T) 1 (ρ (j + K))) := by
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (hρ_pos (j + K)).le
        (shiftedBidiscSup_nonneg hh.continuous zero_le_one (hρ_pos (j + K)).le))
      (fun j ↦ ?_)
      (((summable_geometric_of_lt_one hq_pos.le hq_lt1).comp_injective
        (add_left_injective K)).mul_left δ_g)
    set k : ℕ := j + K
    have hk_ge_K : K ≤ k := Nat.le_add_left K j
    have hk_ge1 : 1 ≤ k := ((le_max_right K₀ 1).trans (le_max_left _ _)).trans hk_ge_K
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
    have hk_ge_K₀ : K₀ ≤ k := ((le_max_left K₀ 1).trans (le_max_left _ _)).trans hk_ge_K
    have hσ_ge_L : L ≤ C * ((k : ℝ) + 1) := by
      have hceil : L ≤ (K : ℝ) :=
        (Nat.le_ceil L).trans (Nat.cast_le.mpr (le_max_right _ _))
      have hk_real : (K : ℝ) ≤ (k : ℝ) + 1 := by
        have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge_K
        linarith
      exact (hceil.trans hk_real).trans
        (le_mul_of_one_le_left (by positivity) hC_ge1)
    have hsup_le : shiftedBidiscSup h (z₀ + (k : ℂ) * T) 1 (ρ k) ≤
        Real.exp ((C * ((k : ℝ) + 1)) ^ β) := by
      calc shiftedBidiscSup h (z₀ + (k : ℂ) * T) 1 (ρ k)
          ≤ maxModulus2 h (‖z₀ + (k : ℂ) * T‖ + 1) (ρ k) :=
            shiftedBidiscSup_le_maxModulus2 hh.continuous zero_le_one (hρ_pos k).le
        _ ≤ maxModulus2 h (C * ((k : ℝ) + 1)) δ_g :=
            maxModulus2_mono hh.continuous (by positivity) (hρ_pos k).le
              (norm_shift_add_one_le_mul k) (hρ_le k)
        _ ≤ Real.exp ((C * ((k : ℝ) + 1)) ^ β) := hL_bound _ hσ_ge_L
    have hrpow_le : (C * ((k : ℝ) + 1)) ^ β ≤ (k : ℝ) * (-Real.log α / 2) := by
      have hk1_le : C * ((k : ℝ) + 1) ≤ (2 * C) * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
        nlinarith [hC_ge1]
      have h1 : (C * ((k : ℝ) + 1)) ^ β ≤ ((2 * C) * (k : ℝ)) ^ β :=
        Real.rpow_le_rpow (by positivity) hk1_le hβ_pos.le
      have h2 : ((2 * C) * (k : ℝ)) ^ β = (k : ℝ) * ((2 * C) ^ β * (k : ℝ) ^ (-(1 - β))) := by
        rw [Real.mul_rpow (by positivity) hk_pos.le, mul_left_comm, ← Real.rpow_one_add' hk_pos.le]
        · ring_nf
        · linarith
      have h3 : (2 * C) ^ β * (k : ℝ) ^ (-(1 - β)) ≤ -Real.log α / 2 :=
        (hK₀ k hk_ge_K₀).le
      calc (C * ((k : ℝ) + 1)) ^ β
          ≤ (k : ℝ) * ((2 * C) ^ β * (k : ℝ) ^ (-(1 - β))) := h1.trans_eq h2
        _ ≤ (k : ℝ) * (-Real.log α / 2) := mul_le_mul_of_nonneg_left h3 hk_pos.le
    have hexp_le : α ^ k * Real.exp ((C * ((k : ℝ) + 1)) ^ β) ≤ q ^ k := by
      have hα_pow : α ^ k = Real.exp ((k : ℝ) * Real.log α) := by
        rw [Real.exp_nat_mul, Real.exp_log hα_pos]
      have hq_pow : q ^ k = Real.exp ((k : ℝ) * (Real.log α / 2)) := by
        dsimp [q]; rw [← Real.exp_nat_mul]
      rw [hα_pow, ← Real.exp_add, hq_pow]
      exact Real.exp_le_exp.mpr (by linarith)
    dsimp only [Function.comp_def]
    calc ρ k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) 1 (ρ k)
        ≤ (α ^ k * δ_g) * Real.exp ((C * ((k : ℝ) + 1)) ^ β) :=
          mul_le_mul_of_nonneg_left hsup_le (hρ_pos k).le
      _ = δ_g * (α ^ k * Real.exp ((C * ((k : ℝ) + 1)) ^ β)) := by ring
      _ ≤ δ_g * q ^ k := mul_le_mul_of_nonneg_left hexp_le hδ_g.le
  exact ⟨ρ, hρ_pos, hρ_maps, (summable_nat_add_iff K).mp hsum_tail⟩

private lemma summable_shiftedBidiscSup_of_superattracting_lt_top {T z₀ : ℂ}
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0 : Dynamics.IsSuperattractingFixedPt g 0)
    {h : EuclideanSpace ℂ (Fin 2) → ℂ} (hh : Differentiable ℂ h)
    (hord : partialOrderZ h < ⊤) :
    ∃ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) ∧
      (∀ k, MapsTo g (closedBall 0 (ρ k)) (closedBall 0 (ρ (k + 1)))) ∧
      Summable (fun k : ℕ ↦ ρ k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) 1 (ρ k)) := by
  let g₁ : ℂ → ℂ := dslope g 0
  have hg₁_diff : Differentiable ℂ g₁ :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hg.differentiableOn)
  have hg₁_zero : g₁ 0 = 0 := by
    dsimp [g₁]
    rw [dslope_same, hg0.deriv_eq_zero]
  let g₂ : ℂ → ℂ := dslope g₁ 0
  have hg₂_diff : Differentiable ℂ g₂ :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope univ_mem).mpr hg₁_diff.differentiableOn)
  have hg_eq : ∀ w : ℂ, g w = w ^ 2 * g₂ w := fun w ↦ by
    have h1 : w * g₁ w = g w := by
      simpa [g₁, hg0.1.eq] using sub_smul_dslope g 0 w
    have h2 : w * g₂ w = g₁ w := by
      simpa [g₂, hg₁_zero] using sub_smul_dslope g₁ 0 w
    rw [← h1, ← h2, sq, mul_assoc]
  let C_g : ℝ := max 1 (sSup ((norm ∘ g₂) '' closedBall (0 : ℂ) 1))
  have hCg_ge1 : 1 ≤ C_g := le_max_left _ _
  have hCg_pos : 0 < C_g := zero_lt_one.trans_le hCg_ge1
  have hg_quad : ∀ w ∈ closedBall (0 : ℂ) 1, ‖g w‖ ≤ C_g * ‖w‖ ^ 2 := fun w hw ↦ by
    have hg₂_le : ‖g₂ w‖ ≤ C_g :=
      (le_csSup ((isCompact_closedBall (0 : ℂ) 1).image
        (continuous_norm.comp hg₂_diff.continuous)).bddAbove ⟨w, hw, rfl⟩).trans
        (le_max_right _ _)
    rw [hg_eq w, norm_mul, norm_pow]
    calc ‖w‖ ^ 2 * ‖g₂ w‖ ≤ ‖w‖ ^ 2 * C_g :=
          mul_le_mul_of_nonneg_left hg₂_le (sq_nonneg _)
      _ = C_g * ‖w‖ ^ 2 := mul_comm _ _
  let ρ : ℕ → ℝ := fun k ↦ C_g⁻¹ * (1 / 2 : ℝ) ^ (2 ^ k)
  have hρ_pos : ∀ k, 0 < ρ k := fun k ↦ mul_pos (inv_pos.mpr hCg_pos) (by positivity)
  have hρ_le1 : ∀ k, ρ k ≤ 1 := fun k ↦ by
    dsimp [ρ]
    calc C_g⁻¹ * (1 / 2 : ℝ) ^ (2 ^ k)
        ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ hCg_ge1)
            (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hρ_maps : ∀ k, MapsTo g (closedBall 0 (ρ k)) (closedBall 0 (ρ (k + 1))) := by
    intro k w hw
    have hw_norm : ‖w‖ ≤ ρ k := mem_closedBall_zero_iff.mp hw
    have hw1 : w ∈ closedBall 0 1 := closedBall_subset_closedBall (hρ_le1 k) hw
    refine mem_closedBall_zero_iff.mpr ?_
    calc ‖g w‖ ≤ C_g * ‖w‖ ^ 2 := hg_quad w hw1
      _ ≤ C_g * (ρ k) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2) hCg_pos.le
      _ = ρ (k + 1) := by
          dsimp [ρ]
          rw [mul_pow, ← pow_mul, ← pow_succ]
          field_simp [hCg_pos.ne']
  have hord_ne_top : partialOrderZ h ≠ ⊤ := hord.ne_top
  let β : ℝ := (partialOrderZ h).toReal + 1
  have hβ_pos : 0 < β := by dsimp [β]; linarith [ENNReal.toReal_nonneg (a := partialOrderZ h)]
  have hord_lt_β : partialOrderZ h < ENNReal.ofReal β := by
    rw [← ENNReal.ofReal_toReal hord_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hβ_pos).mpr (by dsimp [β]; linarith)
  obtain ⟨L, _, hL_bound⟩ :=
    exists_maxModulus2_le_exp_rpow_of_partialOrderZ_lt hh zero_lt_one hβ_pos hord_lt_β
  let C : ℝ := ‖z₀‖ + ‖T‖ + 1
  have hC_ge1 : 1 ≤ C := by dsimp [C]; linarith [norm_nonneg z₀, norm_nonneg T]
  let m : ℕ := Nat.ceil β
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpoly_exp : Tendsto (fun k : ℕ ↦ (2 * C) ^ m * ((k : ℝ) ^ m / (2 : ℝ) ^ k))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : (1 : ℝ) < 2)).const_mul
        ((2 * C) ^ m)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hpoly_exp.eventually (Iio_mem_nhds (half_pos hlog2_pos)))
  let K : ℕ := max (max K₀ 1) (Nat.ceil L)
  let q : ℝ := Real.exp (-Real.log 2 / 2)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_tail : Summable (fun j : ℕ ↦
      ρ (j + K) * shiftedBidiscSup h (z₀ + ((j + K : ℕ) : ℂ) * T) 1 (ρ (j + K))) := by
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (hρ_pos (j + K)).le
        (shiftedBidiscSup_nonneg hh.continuous zero_le_one (hρ_pos (j + K)).le))
      (fun j ↦ ?_)
      (((summable_geometric_of_lt_one hq_pos.le hq_lt1).comp_injective
        (add_left_injective K)).mul_left C_g⁻¹)
    set k : ℕ := j + K
    have hk_ge_K : K ≤ k := Nat.le_add_left K j
    have hk_ge1 : 1 ≤ k := ((le_max_right K₀ 1).trans (le_max_left _ _)).trans hk_ge_K
    have hk_ge_K₀ : K₀ ≤ k := ((le_max_left K₀ 1).trans (le_max_left _ _)).trans hk_ge_K
    have hσ_ge_L : L ≤ C * ((k : ℝ) + 1) := by
      have hceil : L ≤ (K : ℝ) :=
        (Nat.le_ceil L).trans (Nat.cast_le.mpr (le_max_right _ _))
      have hk_real : (K : ℝ) ≤ (k : ℝ) + 1 := by
        have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge_K
        linarith
      exact (hceil.trans hk_real).trans
        (le_mul_of_one_le_left (by positivity) hC_ge1)
    have hsup_le : shiftedBidiscSup h (z₀ + (k : ℂ) * T) 1 (ρ k) ≤
        Real.exp ((C * ((k : ℝ) + 1)) ^ β) := by
      calc shiftedBidiscSup h (z₀ + (k : ℂ) * T) 1 (ρ k)
          ≤ maxModulus2 h (‖z₀ + (k : ℂ) * T‖ + 1) (ρ k) :=
            shiftedBidiscSup_le_maxModulus2 hh.continuous zero_le_one (hρ_pos k).le
        _ ≤ maxModulus2 h (C * ((k : ℝ) + 1)) 1 :=
            maxModulus2_mono hh.continuous (by positivity) (hρ_pos k).le
              (norm_shift_add_one_le_mul k) (hρ_le1 k)
        _ ≤ Real.exp ((C * ((k : ℝ) + 1)) ^ β) := hL_bound _ hσ_ge_L
    have hrpow_le : (C * ((k : ℝ) + 1)) ^ β ≤ (2 : ℝ) ^ k * (Real.log 2 / 2) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hσ_ge1 : 1 ≤ C * ((k : ℝ) + 1) :=
        one_le_mul_of_one_le_of_one_le hC_ge1 (by linarith)
      have h1 : (C * ((k : ℝ) + 1)) ^ β ≤ (C * ((k : ℝ) + 1)) ^ (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hσ_ge1 (Nat.le_ceil β)
      rw [Real.rpow_natCast] at h1
      have hk1_le : C * ((k : ℝ) + 1) ≤ (2 * C) * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
        nlinarith [hC_ge1]
      have h2 : (C * ((k : ℝ) + 1)) ^ m ≤ ((2 * C) * (k : ℝ)) ^ m :=
        pow_le_pow_left₀ (by positivity) hk1_le m
      have h3 : (2 * C) ^ m * ((k : ℝ) ^ m / (2 : ℝ) ^ k) ≤ Real.log 2 / 2 :=
        (hK₀ k hk_ge_K₀).le
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h4 : ((2 * C) * (k : ℝ)) ^ m ≤ (2 : ℝ) ^ k * (Real.log 2 / 2) := by
        rw [mul_pow]
        have hmul := mul_le_mul_of_nonneg_left h3 h2k_pos.le
        have hlhs : (2 : ℝ) ^ k * ((2 * C) ^ m * ((k : ℝ) ^ m / (2 : ℝ) ^ k)) =
            (2 * C) ^ m * (k : ℝ) ^ m := by
          field_simp [h2k_pos.ne']
        linarith
      exact (h1.trans h2).trans h4
    have hexp_le : (1 / 2 : ℝ) ^ (2 ^ k) * Real.exp ((C * ((k : ℝ) + 1)) ^ β) ≤ q ^ k := by
      have hhalf_pow : (1 / 2 : ℝ) ^ (2 ^ k) = Real.exp (-((2 : ℝ) ^ k) * Real.log 2) := by
        have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
          rw [one_div, Real.log_inv]
        calc (1 / 2 : ℝ) ^ (2 ^ k)
            = (Real.exp (Real.log (1 / 2 : ℝ))) ^ (2 ^ k) := by
                rw [Real.exp_log (by norm_num)]
          _ = Real.exp (((2 ^ k : ℕ) : ℝ) * Real.log (1 / 2 : ℝ)) := by
                rw [← Real.exp_nat_mul]
          _ = Real.exp (-((2 : ℝ) ^ k) * Real.log 2) := by
                rw [hlog_half, Nat.cast_pow, Nat.cast_ofNat]; congr 1; ring
      have hq_pow : q ^ k = Real.exp ((k : ℝ) * (-Real.log 2 / 2)) := by
        dsimp [q]; rw [← Real.exp_nat_mul]
      have hk_le_2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
      rw [hhalf_pow, ← Real.exp_add, hq_pow]
      refine Real.exp_le_exp.mpr ?_
      have h2k_ge : (k : ℝ) * (Real.log 2 / 2) ≤ (2 : ℝ) ^ k * (Real.log 2 / 2) :=
        mul_le_mul_of_nonneg_right hk_le_2k (half_pos hlog2_pos).le
      linarith
    dsimp only [Function.comp_def]
    calc ρ k * shiftedBidiscSup h (z₀ + (k : ℂ) * T) 1 (ρ k)
        ≤ (C_g⁻¹ * (1 / 2 : ℝ) ^ (2 ^ k)) * Real.exp ((C * ((k : ℝ) + 1)) ^ β) :=
          mul_le_mul_of_nonneg_left hsup_le (hρ_pos k).le
      _ = C_g⁻¹ * ((1 / 2 : ℝ) ^ (2 ^ k) * Real.exp ((C * ((k : ℝ) + 1)) ^ β)) := by ring
      _ ≤ C_g⁻¹ * q ^ k := mul_le_mul_of_nonneg_left hexp_le (inv_pos.mpr hCg_pos).le
  exact ⟨ρ, hρ_pos, hρ_maps, (summable_nat_add_iff K).mp hsum_tail⟩

/-- **Partial-order growth criterion for bulging wandering domains**:
let $F(z, w) = (z + p(z) + T + w h(z, w), g(w))$ where $T \neq 0$, $p$ is entire and $T$-periodic,
$b(z) = z + p(z)$ has an attracting fixed point at $z_0$, and $g, h$ are entire. If either
1. $0$ is an attracting fixed point of $g$ and $\rho_1(h) < 1$, or
2. $0$ is a superattracting fixed point of $g$ and $\rho_1(h) < \infty$,
then the Fatou component $U_0$ of $f(z) = z + p(z) + T$ around $z_0$ is a wandering domain of $f$
that bulges on $\{w = 0\}$ in $\widehat{\mathbb{C}^2}$, $\mathbf{P}_2\mathbb{C}$, and
$(\widehat{\mathbb{C}})^2$. -/
theorem bulging_wanderingDomain_of_partialOrderZ {T z₀ : ℂ} (hT : T ≠ 0)
    {p : ℂ → ℂ} (hp : Differentiable ℂ p) (hp_per : Function.Periodic p T)
    (hz₀ : Dynamics.IsAttractingFixedPt (fun z ↦ z + p z) z₀)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {h : EuclideanSpace ℂ (Fin 2) → ℂ} (hh : Differentiable ℂ h)
    (hcond : (Dynamics.IsAttractingFixedPt g 0 ∧ partialOrderZ h < 1) ∨
      (Dynamics.IsSuperattractingFixedPt g 0 ∧ partialOrderZ h < ⊤)) :
    let f : ℂ → ℂ := fun z ↦ z + p z + T
    let F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      skewProduct f g (fun z w ↦ h !₂[z, w])
    let U₀ : Set ℂ := fatouComponentAt (fun z ↦ z + p z) z₀
    IsWanderingFatouComponent f U₀ ∧
      IsOnePointBulging F U₀ 0 ∧
      IsProjectiveBulging F U₀ 0 ∧
      IsProductSphereBulging F U₀ 0 := by
  rcases hcond with ⟨hg0, hord⟩ | ⟨hg0_sup, hord⟩
  · obtain ⟨ρ, hρ_pos, hρ_maps, hsum⟩ :=
      summable_shiftedBidiscSup_of_attracting_lt_one hg0 hh hord
    exact bulging_wanderingDomain_of_summable hT hp hp_per hz₀ hg hg0 hh zero_lt_one
      hρ_pos hρ_maps hsum
  · have hg0 : Dynamics.IsAttractingFixedPt g 0 :=
      ⟨hg0_sup.1, hg0_sup.2.1, by rw [hg0_sup.deriv_eq_zero, norm_zero]; exact zero_lt_one⟩
    obtain ⟨ρ, hρ_pos, hρ_maps, hsum⟩ :=
      summable_shiftedBidiscSup_of_superattracting_lt_top hg hg0_sup hh hord
    exact bulging_wanderingDomain_of_summable hT hp hp_per hz₀ hg hg0 hh zero_lt_one
      hρ_pos hρ_maps hsum

private lemma herman_baker_base_setup :
    let T : ℂ := 2 * Real.pi * Complex.I
    let p : ℂ → ℂ := fun z ↦ Complex.exp (-z) - 1
    T ≠ 0 ∧
      Differentiable ℂ p ∧
      Function.Periodic p T ∧
      Dynamics.IsAttractingFixedPt (fun z ↦ z + p z) 0 := by
  intro T p
  have hT_ne : T ≠ 0 := Complex.two_pi_I_ne_zero
  have hp_diff : Differentiable ℂ p :=
    (Complex.differentiable_exp.comp differentiable_neg).sub (differentiable_const 1)
  have hp_per : Function.Periodic p T := fun z ↦ by
    dsimp [p, T]
    have hneg : -(z + 2 * Real.pi * Complex.I) = -z + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hneg, Complex.exp_periodic.int_mul (-1) (-z)]
  have hz₀ : Dynamics.IsAttractingFixedPt (fun z ↦ z + p z) 0 := by
    have hexp_neg : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z)) (Complex.exp (-0) * (-1)) 0 :=
      (Complex.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_id (0 : ℂ)).neg
    have hd : HasDerivAt (fun z ↦ z + (Complex.exp (-z) - 1))
        (1 + (Complex.exp (-0) * (-1) - 0)) 0 :=
      (hasDerivAt_id 0).add (hexp_neg.sub (hasDerivAt_const 0 1))
    simp only [neg_zero, Complex.exp_zero, one_mul, sub_zero, add_neg_cancel] at hd
    exact ⟨by simp [Function.IsFixedPt, p], hd.differentiableAt,
      by rw [show (fun z ↦ z + p z) = fun z ↦ z + (Complex.exp (-z) - 1) from rfl, hd.deriv,
          norm_zero]; exact zero_lt_one⟩
  exact ⟨hT_ne, hp_diff, hp_per, hz₀⟩

/-- **Concrete attracting-fiber Herman--Baker bulging example**:
for $f(z) = z + (e^{-z} - 1) + 2\pi i$, $g(w) = w / 2$, and $h(z, w) = z^2 + e^w$ (which has
partial order $\rho_1(h) = 0 < 1$ despite exponential growth in $w$), the Fatou component $U_0$ of
$f$ containing $0$ is a wandering domain of $f$ that bulges on $\{w = 0\}$ across all three
compactifications. -/
theorem bulging_herman_baker_attracting_example :
    let T : ℂ := 2 * Real.pi * Complex.I
    let p : ℂ → ℂ := fun z ↦ Complex.exp (-z) - 1
    let f : ℂ → ℂ := fun z ↦ z + p z + T
    let g : ℂ → ℂ := fun w ↦ w / 2
    let F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      skewProduct f g (fun z w ↦ z ^ 2 + Complex.exp w)
    let U₀ : Set ℂ := fatouComponentAt (fun z ↦ z + p z) 0
    (0 : ℂ) ∈ U₀ ∧
      U₀ = fatouComponentAt f 0 ∧
      IsWanderingFatouComponent f U₀ ∧
      IsOnePointBulging F U₀ 0 ∧
      IsProjectiveBulging F U₀ 0 ∧
      IsProductSphereBulging F U₀ 0 := by
  intro T p f g F U₀
  obtain ⟨hT, hp, hp_per, hz₀⟩ := herman_baker_base_setup
  have hg : Differentiable ℂ g := differentiable_id.div_const 2
  have hg0 : Dynamics.IsAttractingFixedPt g 0 := by
    have hd : HasDerivAt g (1 / 2) 0 := by
      simpa [g] using (hasDerivAt_id (0 : ℂ)).div_const (2 : ℂ)
    exact ⟨by simp [Function.IsFixedPt, g], hd.differentiableAt, by rw [hd.deriv]; norm_num⟩
  let h : EuclideanSpace ℂ (Fin 2) → ℂ := fun q ↦ q 0 ^ 2 + Complex.exp (q 1)
  have hh : Differentiable ℂ h :=
    (differentiable_projZ.pow 2).add (Complex.differentiable_exp.comp differentiable_projW)
  have hord : partialOrderZ h < 1 := by
    rw [show h = fun q : EuclideanSpace ℂ (Fin 2) ↦ q 0 ^ 2 + Complex.exp (q 1) from rfl,
      partialOrderZ_sq_z_add_exp_w]
    exact zero_lt_one
  have hbulge := bulging_wanderingDomain_of_partialOrderZ hT hp hp_per hz₀ hg hh
    (Or.inl ⟨hg0, hord⟩)
  have h0_mem : (0 : ℂ) ∈ U₀ :=
    mem_fatouComponentAt_self
      (fatouComponentAt_subset_attractingBasin (differentiable_id.add hp) hz₀).1
  exact ⟨h0_mem, (fatouComponentAt_add_periodic_shift_eq hT hp hp_per hz₀).symm,
    hbulge.1, hbulge.2.1, hbulge.2.2.1, hbulge.2.2.2⟩

/-- **Concrete superattracting-fiber Herman--Baker bulging example**:
for $f(z) = z + (e^{-z} - 1) + 2\pi i$, $g(w) = w^2$, and $h(z, w) = e^z$ (which has partial order
$\rho_1(h) = 1 < \infty$), the Fatou component $U_0$ of $f$ containing $0$ is a wandering domain
of $f$ that bulges on $\{w = 0\}$ across all three compactifications. -/
theorem bulging_herman_baker_superattracting_example :
    let T : ℂ := 2 * Real.pi * Complex.I
    let p : ℂ → ℂ := fun z ↦ Complex.exp (-z) - 1
    let f : ℂ → ℂ := fun z ↦ z + p z + T
    let g : ℂ → ℂ := fun w ↦ w ^ 2
    let F : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      skewProduct f g (fun z _ ↦ Complex.exp z)
    let U₀ : Set ℂ := fatouComponentAt (fun z ↦ z + p z) 0
    (0 : ℂ) ∈ U₀ ∧
      U₀ = fatouComponentAt f 0 ∧
      IsWanderingFatouComponent f U₀ ∧
      IsOnePointBulging F U₀ 0 ∧
      IsProjectiveBulging F U₀ 0 ∧
      IsProductSphereBulging F U₀ 0 := by
  intro T p f g F U₀
  obtain ⟨hT, hp, hp_per, hz₀⟩ := herman_baker_base_setup
  have hg : Differentiable ℂ g := differentiable_id.pow 2
  have hg0 : Dynamics.IsSuperattractingFixedPt g 0 := by
    have hd : HasDerivAt g 0 0 := by
      simpa [g, sq] using (hasDerivAt_id (0 : ℂ)).fun_mul (hasDerivAt_id (0 : ℂ))
    exact hd.isSuperattractingFixedPt (by simp [Function.IsFixedPt, g])
  let h : EuclideanSpace ℂ (Fin 2) → ℂ := fun q ↦ Complex.exp (q 0)
  have hh : Differentiable ℂ h := Complex.differentiable_exp.comp differentiable_projZ
  have hord : partialOrderZ h < ⊤ := by
    rw [show h = fun q : EuclideanSpace ℂ (Fin 2) ↦ Complex.exp (q 0) from rfl,
      partialOrderZ_exp_z]
    exact ENNReal.one_lt_top
  have hbulge := bulging_wanderingDomain_of_partialOrderZ hT hp hp_per hz₀ hg hh
    (Or.inr ⟨hg0, hord⟩)
  have h0_mem : (0 : ℂ) ∈ U₀ :=
    mem_fatouComponentAt_self
      (fatouComponentAt_subset_attractingBasin (differentiable_id.add hp) hz₀).1
  exact ⟨h0_mem, (fatouComponentAt_add_periodic_shift_eq hT hp hp_per hz₀).symm,
    hbulge.1, hbulge.2.1, hbulge.2.2.1, hbulge.2.2.2⟩

end GrowthCorollaryAndExamples

end Papers.arxiv_2603_26202
