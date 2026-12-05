module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kharlampovich, Alina Vdovina, "Aleshin
   graphs are expanders", arXiv:2610.30662, https://arxiv.org/abs/2610.30662. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2610_30662.EdgeExpansion

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Diameter Bounds for Bellaterra and Aleshin Level Graphs

This module formalizes Section 4 of Kharlampovich and Vdovina (`arXiv:2610.30662`), proving:
1. Trigonometric and hyperbolic identities for Chebyshev polynomials $T_j$ (`\eqref{eq:chebyshev}`)
   and the spectral polynomial diameter criterion (Lemma `\ref{lem:polydiameter}`);
2. Theorem `\ref{thm:diameter}` (`\eqref{eq:lineardiameter}`): under `BellaterraRamanujanBound`,
   $\mathrm{diam}(B_n) \le 2n + 2$ and $\mathrm{diam}(A_n) \le 2n + 2$ for all
   $n \ge 1$;
3. Proposition `\ref{prop:directeddiameter}` (`\eqref{eq:directeddiameter}`): under
   `BellaterraRamanujanBound`, $\mathrm{diam}_{\mathrm{dir}}(A_n) \le 12n$ for all $n \ge 1$;
4. Corollary `\ref{cor:diameterorder}` (`\eqref{eq:bellaterralower}`–`\eqref{eq:directedlower}`):
   logarithmic lower bounds and $\Theta(n)$ asymptotic growth for all three diameter sequences.

## Main declarations

- **Chebyshev identities and Lemma `\ref{lem:polydiameter}`**:
  `chebyshevT_cos`, `chebyshevT_cosh`, `abs_chebyshevT_le_one`,
  `chebyshevT_eval_three_div_two_sqrt_two`, `diam_le_of_chebyshev_bound`.
- **Linear undirected diameters (`\ref{thm:diameter}`)**:
  `bellaterraGraph_diam_le`, `aleshinGraph_diam_le`.
- **Linear directed diameter (`\ref{prop:directeddiameter}`)**:
  `aleshinDirStep`, `aleshinDirReachIn`, `aleshinDirDist`, `aleshinDirDiam`,
  `aleshinDirDiam_le`.
- **Lower bounds and $\Theta(n)$ growth (`\ref{cor:diameterorder}`)**:
  `bellaterraGraph_diam_lower_bound`, `aleshinGraph_diam_lower_bound`,
  `aleshinDirDiam_lower_bound`, `diameters_theta_n`.

## Source correspondence

Corresponds to `aleshin_graphs_are_expanders.tex`
(`arXiv:2610.30662`), Section 4 (lines 770–964):
- `\eqref{eq:chebyshev}`: `chebyshevT_cos`, `chebyshevT_cosh`, `abs_chebyshevT_le_one`.
- `\ref{lem:polydiameter}` (`\eqref{eq:chebcriterion}`, `\eqref{eq:positivepoly}`):
  `diam_le_of_chebyshev_bound`.
- `\ref{thm:diameter}` (`\eqref{eq:lineardiameter}`):
  `bellaterraGraph_diam_le`, `aleshinGraph_diam_le`.
- `\ref{prop:directeddiameter}` (`\eqref{eq:directeddiameter}`):
  `aleshinDirDiam_le`.
- `\ref{cor:diameterorder}` (`\eqref{eq:bellaterralower}`, `\eqref{eq:aleshinlower}`,
  `\eqref{eq:directedlower}`):
  `bellaterraGraph_diam_lower_bound`, `aleshinGraph_diam_lower_bound`,
  `aleshinDirDiam_lower_bound`, `diameters_theta_n`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_30662

open Finset Matrix Polynomial
open scoped InnerProductSpace

/-! ### 1. Chebyshev Identities (`\eqref{eq:chebyshev}`) and Lemma `\ref{lem:polydiameter}` -/

section ChebyshevDiameter

/-- Trigonometric identity $T_j(\cos \theta) = \cos(j \theta)$ (`\eqref{eq:chebyshev}`). -/
theorem chebyshevT_cos (j : ℕ) (θ : ℝ) :
    (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (Real.cos θ) = Real.cos ((j : ℝ) * θ) := by
  simp

/-- Hyperbolic identity $T_j(\cosh u) = \cosh(j u)$ (`\eqref{eq:chebyshev}`). -/
theorem chebyshevT_cosh (j : ℕ) (u : ℝ) :
    (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (Real.cosh u) = Real.cosh ((j : ℝ) * u) := by
  simp

/-- Uniform bound $|T_j(x)| \le 1$ on $[-1, 1]$ (line 799). -/
theorem abs_chebyshevT_le_one (j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x| ≤ 1 := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos, chebyshevT_cos]
  exact Real.abs_cos_le_one _

/-- Exact evaluation $T_t\!\left(\frac{3}{2\sqrt{2}}\right) = \frac{2^{t/2} + 2^{-t/2}}{2}$
(line 879). -/
theorem chebyshevT_eval_three_div_two_sqrt_two (t : ℕ) :
    (Polynomial.Chebyshev.T ℝ (t : ℤ)).eval (1 / (2 * Real.sqrt 2 / 3)) =
      ((Real.sqrt 2) ^ t + ((Real.sqrt 2) ^ t)⁻¹) / 2 := by
  let u : ℝ := Real.log (Real.sqrt 2)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hexp_u : Real.exp u = Real.sqrt 2 := Real.exp_log hsqrt_pos
  have hcosh_u : Real.cosh u = 1 / (2 * Real.sqrt 2 / 3) := by
    rw [Real.cosh_eq, hexp_u, Real.exp_neg, hexp_u]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
    field_simp [hne]
    linarith [hsq]
  rw [← hcosh_u, chebyshevT_cosh, Real.cosh_eq, Real.exp_nat_mul, hexp_u, Real.exp_neg,
    Real.exp_nat_mul, hexp_u]

/-- Strict threshold $T_{2n+2}\!\left(\frac{3}{2\sqrt{2}}\right) = 2^n + \frac{1}{4 \cdot 2^n} >
2^n - 1$ for every $n \ge 1$ (line 884). -/
theorem chebyshevT_two_mul_add_two_gt (n : ℕ) :
    (2 : ℝ) ^ n - 1 <
      (Polynomial.Chebyshev.T ℝ ((2 * n + 2 : ℕ) : ℤ)).eval (1 / (2 * Real.sqrt 2 / 3)) := by
  rw [chebyshevT_eval_three_div_two_sqrt_two]
  have hpow : (Real.sqrt 2) ^ (2 * n + 2) = 2 * (2 : ℝ) ^ n := by
    calc
      (Real.sqrt 2) ^ (2 * n + 2) = ((Real.sqrt 2) ^ 2) ^ (n + 1) := by
        rw [← pow_mul]
        congr 1
      _ = (2 : ℝ) ^ (n + 1) := by rw [Real.sq_sqrt (by norm_num)]
      _ = 2 * (2 : ℝ) ^ n := by rw [pow_succ']
  rw [hpow]
  have hpos : (0 : ℝ) < (2 * (2 : ℝ) ^ n)⁻¹ := by positivity
  linarith

/-- Nonnegativity of matrix powers for an entrywise nonnegative matrix. -/
private theorem matrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hP_nonneg : ∀ a b, 0 ≤ P a b) :
    ∀ (k : ℕ) (a b : V), 0 ≤ (P ^ k) a b
  | 0, a, b => by
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | k + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦
      mul_nonneg (matrix_pow_nonneg P hP_nonneg k a z) (hP_nonneg z b)

/-- Helper: if `(P ^ j) v u > 0` for a nonnegative matrix `P`, then `u` and `v` are joined by a
walk of length at most `j` in the underlying simple graph `G`. -/
private theorem reachable_and_dist_le_of_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hP_nonneg : ∀ a b, 0 ≤ P a b)
    (G : SimpleGraph V) (hG : ∀ a b, G.Adj a b ↔ a ≠ b ∧ 0 < P b a) :
    ∀ (j : ℕ) (u v : V), 0 < (P ^ j) v u → G.Reachable u v ∧ G.dist u v ≤ j := by
  intro j
  induction j with
  | zero =>
    intro u v hpos
    rw [pow_zero, Matrix.one_apply] at hpos
    if hvu : v = u then
      subst hvu
      exact ⟨SimpleGraph.Reachable.refl v, by simp⟩
    else
      simp [hvu] at hpos
  | succ j ih =>
    intro u v hpos
    rw [pow_succ, Matrix.mul_apply] at hpos
    have hex : ∃ w ∈ (Finset.univ : Finset V), 0 < (P ^ j) v w * P w u := by
      by_contra hall
      push Not at hall
      have hle : ∑ w : V, (P ^ j) v w * P w u ≤ 0 :=
        Finset.sum_nonpos fun w hw ↦ hall w hw
      linarith
    obtain ⟨w, _, hw_pos⟩ := hex
    have h1 : 0 < (P ^ j) v w := by
      by_contra hle
      have h0 : (P ^ j) v w = 0 :=
        le_antisymm (not_lt.mp hle) (matrix_pow_nonneg P hP_nonneg j v w)
      simp [h0] at hw_pos
    have h2 : 0 < P w u := by
      by_contra hle
      have h0 : P w u = 0 := le_antisymm (not_lt.mp hle) (hP_nonneg w u)
      simp [h0] at hw_pos
    obtain ⟨hr_wv, hd_wv⟩ := ih w v h1
    by_cases huw : u = w
    · subst huw
      exact ⟨hr_wv, le_trans hd_wv (Nat.le_succ j)⟩
    · have hadj : G.Adj u w := (hG u w).mpr ⟨huw, h2⟩
      obtain ⟨p, hp_len⟩ := hr_wv.exists_walk_length_eq_dist
      let p' : G.Walk u v := SimpleGraph.Walk.cons hadj p
      refine ⟨⟨p'⟩, ?_⟩
      calc
        G.dist u v ≤ p'.length := SimpleGraph.dist_le p'
        _ = p.length + 1 := by simp [p']
        _ = G.dist w v + 1 := by rw [hp_len]
        _ ≤ j + 1 := Nat.add_le_add_right hd_wv 1

/-- Helper: `Polynomial.aeval T p` acts on eigenvectors of `T` by `p.eval μ`. -/
private theorem aeval_apply_of_apply_eq {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (T : Module.End R M) {v : M} {μ : R} (hv : T v = μ • v) (p : Polynomial R) :
    Polynomial.aeval T p v = (p.eval μ) • v := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, ihp, ihq]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    change a • ((T ^ k) v) = (a * μ ^ k) • v
    have hpow : (T ^ k) v = (μ ^ k) • v := by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ']
        change T ((T ^ k) v) = _
        rw [ihk, map_smul, hv, smul_smul, mul_comm (μ ^ k) μ, ← pow_succ']
    rw [hpow, smul_smul]

private theorem natDegree_chebyshevT_le (t : ℕ) :
    (Polynomial.Chebyshev.T ℝ (t : ℤ)).natDegree ≤ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | k
    · simp
    · simp
    · have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
            Polynomial.Chebyshev.T ℝ (k : ℤ) := by
        simp [Nat.cast_add]
      rw [hrec]
      have hk1 : (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).natDegree ≤ k + 1 :=
        ih (k + 1) (by omega)
      have hk0 : (Polynomial.Chebyshev.T ℝ (k : ℤ)).natDegree ≤ k :=
        ih k (by omega)
      compute_degree!
      omega

/-- Lemma `\ref{lem:polydiameter}` (Diameter from a spectral interval):
let $P$ be a symmetric doubly-stochastic matrix on $N \ge 2$ vertices with
$\|P|_{\mathbf{1}^\perp}\| \le \rho$ ($\rho > 0$). If $t \ge 1$ satisfies $T_t(1/\rho) > N - 1$,
then the underlying graph $G$ is connected and $\mathrm{diam}(G) \le t$. -/
theorem diam_le_of_chebyshev_bound {V : Type*} [Fintype V]
    (P : Matrix V V ℝ) (hP_symm : P.IsSymm) (hP_nonneg : ∀ a b, 0 ≤ P a b)
    (hP_const : P *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (hV : 2 ≤ Fintype.card V)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hP_norm : ∀ g : EuclideanSpace ℝ V, ∑ w : V, g.ofLp w = 0 →
      ‖(WithLp.toLp 2 (P *ᵥ g.ofLp) : EuclideanSpace ℝ V)‖ ≤ ρ * ‖g‖)
    {t : ℕ} (ht_cheb : (Fintype.card V : ℝ) - 1 < (Polynomial.Chebyshev.T ℝ (t : ℤ)).eval (1 / ρ))
    (G : SimpleGraph V) (hG : ∀ a b, G.Adj a b ↔ a ≠ b ∧ 0 < P b a) :
    G.Connected ∧ G.diam ≤ t := by
  classical
  let N : ℝ := (Fintype.card V : ℝ)
  have hN_pos : 0 < N := by
    dsimp [N]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hV)
  let Qpoly : Polynomial ℝ :=
    (Polynomial.Chebyshev.T ℝ (t : ℤ)).comp (Polynomial.C (1 / ρ) * Polynomial.X)
  let MT : Matrix V V ℝ := Polynomial.aeval P Qpoly
  let a_t : ℝ := (Polynomial.Chebyshev.T ℝ (t : ℤ)).eval (1 / ρ)
  have hQ_one : Qpoly.eval 1 = a_t := by
    simp [Qpoly, a_t, Polynomial.eval_comp]
  let J : Matrix V V ℝ := (1 / N) • Matrix.of (fun _ _ : V ↦ (1 : ℝ))
  let R : Matrix V V ℝ := MT - a_t • J
  have hP_pres_zero : ∀ g : EuclideanSpace ℝ V, ∑ w : V, g.ofLp w = 0 →
      ∑ w : V, (P *ᵥ g.ofLp) w = 0 := by
    intro g hg
    simp_rw [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    have hcol : ∀ u : V, ∑ w : V, P w u = 1 := by
      intro u
      have hsym : ∑ w : V, P w u = ∑ w : V, P u w :=
        Finset.sum_congr rfl fun w _ ↦ hP_symm.apply u w
      rw [hsym]
      simpa [Matrix.mulVec, dotProduct] using congrFun hP_const u
    simp_rw [← Finset.sum_mul, hcol, one_mul, hg]
  let H : Submodule ℝ (EuclideanSpace ℝ V) :=
    { carrier := { g | ∑ w : V, g.ofLp w = 0 }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change ∑ w : V, (a.ofLp w + b.ofLp w) = 0
        rw [Finset.sum_add_distrib, ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by
        change ∑ w : V, c * a.ofLp w = 0
        rw [← Finset.mul_sum, ha, mul_zero] }
  let TH : H →ₗ[ℝ] H :=
    { toFun := fun g ↦ ⟨WithLp.toLp 2 (P *ᵥ g.1.ofLp), hP_pres_zero g.1 g.2⟩
      map_add' := fun g₁ g₂ ↦ by
        ext w
        simp [Matrix.mulVec_add]
      map_smul' := fun c g ↦ by
        ext w
        simp [Matrix.mulVec_smul] }
  have hTH_symm : TH.IsSymmetric := by
    intro g₁ g₂
    change inner (𝕜 := ℝ) (WithLp.toLp 2 (P *ᵥ g₁.1.ofLp) : EuclideanSpace ℝ V) g₂.1 =
      inner (𝕜 := ℝ) g₁.1 (WithLp.toLp 2 (P *ᵥ g₂.1.ofLp) : EuclideanSpace ℝ V)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hP_symm.apply i j]
    ring
  let b := hTH_symm.eigenvectorBasis rfl
  let μ := hTH_symm.eigenvalues rfl
  have hR_norm_H : ∀ g : H, ‖Polynomial.aeval TH Qpoly g‖ ≤ ‖g‖ := by
    intro g
    have hcoeff : ∀ i : Fin (Module.finrank ℝ H),
        |Qpoly.eval (μ i)| ≤ 1 := by
      intro i
      have heig : TH (b i) = (μ i) • b i := hTH_symm.apply_eigenvectorBasis rfl i
      have hbi_norm : ‖(b i).1‖ = 1 := by
        change ‖b i‖ = 1
        exact b.orthonormal.1 i
      have hle_ρ : |μ i| ≤ ρ := by
        have h1 := hP_norm (b i).1 (b i).2
        have h2 : (WithLp.toLp 2 (P *ᵥ (b i).1.ofLp) : EuclideanSpace ℝ V) =
            (μ i) • (b i).1 := congrArg Subtype.val heig
        rw [h2, norm_smul, Real.norm_eq_abs, hbi_norm, mul_one, mul_one] at h1
        exact h1
      have hdiv : μ i / ρ ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hρ_pos, div_le_one hρ_pos]
        exact hle_ρ
      have heval : Qpoly.eval (μ i) = (Polynomial.Chebyshev.T ℝ (t : ℤ)).eval (μ i / ρ) := by
        simp only [Qpoly, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        ring_nf
      rw [heval]
      exact abs_chebyshevT_le_one t hdiv
    have haeval_repr : ∀ i : Fin (Module.finrank ℝ H),
        b.repr (Polynomial.aeval TH Qpoly g) i = Qpoly.eval (μ i) * b.repr g i := by
      intro i
      have hsym_i : inner (𝕜 := ℝ) (b i) (Polynomial.aeval TH Qpoly g) =
          inner (𝕜 := ℝ) (Polynomial.aeval TH Qpoly (b i)) g := by
        induction Qpoly using Polynomial.induction_on' with
        | add p q ihp ihq =>
          simp only [map_add, LinearMap.add_apply, inner_add_right, inner_add_left, ihp, ihq]
        | monomial k a =>
          rw [Polynomial.aeval_monomial]
          change inner (𝕜 := ℝ) (b i) (a • ((TH ^ k) g)) =
            inner (𝕜 := ℝ) (a • ((TH ^ k) (b i))) g
          rw [inner_smul_right, inner_smul_left, conj_trivial]
          congr 1
          have hpow_symm : ∀ (m : ℕ) (x y : H),
              inner (𝕜 := ℝ) x ((TH ^ m) y) = inner (𝕜 := ℝ) ((TH ^ m) x) y := by
            intro m
            induction m with
            | zero => intro x y; simp
            | succ m ihm =>
              intro x y
              calc
                inner (𝕜 := ℝ) x ((TH ^ (m + 1)) y)
                    = inner (𝕜 := ℝ) (TH x) ((TH ^ m) y) := by
                        rw [pow_succ', mul_apply_eq_comp, ← hTH_symm]
                _ = inner (𝕜 := ℝ) ((TH ^ m) (TH x)) y := ihm _ _
                _ = inner (𝕜 := ℝ) ((TH ^ (m + 1)) x) y := by
                        rw [pow_succ, mul_apply_eq_comp]
          exact hpow_symm k (b i) g
      rw [b.repr_apply_apply, b.repr_apply_apply, hsym_i,
        aeval_apply_of_apply_eq TH (hTH_symm.apply_eigenvectorBasis rfl i) Qpoly,
        inner_smul_left, conj_trivial]
      rfl
    have hsq : ‖Polynomial.aeval TH Qpoly g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      rw [← b.repr.norm_map (Polynomial.aeval TH Qpoly g), ← b.repr.norm_map g,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [haeval_repr i, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
      have hci : Qpoly.eval (μ i) ^ 2 ≤ 1 := by
        have h1 : |Qpoly.eval (μ i)| ≤ |(1 : ℝ)| := by simpa using hcoeff i
        simpa using (sq_le_sq.mpr h1)
      nlinarith [sq_nonneg (b.repr g i)]
    nlinarith [norm_nonneg (Polynomial.aeval TH Qpoly g), norm_nonneg g]
  have haeval_val : ∀ (p : Polynomial ℝ) (g : H),
      (Polynomial.aeval TH p g).1.ofLp = Polynomial.aeval P p *ᵥ g.1.ofLp := by
    intro p g
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, LinearMap.add_apply, map_add, Matrix.add_mulVec]
      ext w
      change (Polynomial.aeval TH p g).1.ofLp w + (Polynomial.aeval TH q g).1.ofLp w =
        (Polynomial.aeval P p *ᵥ g.1.ofLp) w + (Polynomial.aeval P q *ᵥ g.1.ofLp) w
      rw [ihp, ihq]
    | monomial k a =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Matrix.mulVec_mulVec,
        Matrix.algebraMap_eq_diagonal]
      ext w
      rw [Matrix.mulVec_diagonal]
      change a * ((TH ^ k) g).1.ofLp w = a * ((P ^ k) *ᵥ g.1.ofLp) w
      congr 1
      induction k generalizing w with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', ← Matrix.mulVec_mulVec]
        change (P *ᵥ ((TH ^ k) g).1.ofLp) w = (P *ᵥ ((P ^ k) *ᵥ g.1.ofLp)) w
        congr 1
        ext u
        exact ihk u
  have hMT_entry_pos : ∀ u v : V, 0 < MT u v := by
    intro u v
    let fu : EuclideanSpace ℝ V := WithLp.toLp 2 (fun w ↦ (if w = u then 1 else 0) - 1 / N)
    let fv : EuclideanSpace ℝ V := WithLp.toLp 2 (fun w ↦ (if w = v then 1 else 0) - 1 / N)
    have hsum_f : ∀ z : V, ∑ w : V, ((if w = z then (1 : ℝ) else 0) - 1 / N) = 0 := by
      intro z
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change 1 - N * (1 / N) = 0
      field_simp [ne_of_gt hN_pos]
      ring
    let gu : H := ⟨fu, hsum_f u⟩
    let gv : H := ⟨fv, hsum_f v⟩
    have hnorm_f : ∀ z : V, ‖WithLp.toLp 2 (fun w ↦ (if w = z then (1 : ℝ) else 0) - 1 / N)‖ ^ 2 =
        1 - 1 / N := by
      intro z
      rw [EuclideanSpace.norm_sq_eq]
      have hsplit : ∑ w : V, ‖(if w = z then (1 : ℝ) else 0) - 1 / N‖ ^ 2 =
          ‖(1 : ℝ) - 1 / N‖ ^ 2 + ∑ w ∈ Finset.univ.erase z, ‖(0 : ℝ) - 1 / N‖ ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hne : w ≠ z := (Finset.mem_erase.mp hw).1
          simp [hne]
      rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ, nsmul_eq_mul]
      have hcard_sub : ((Fintype.card V - 1 : ℕ) : ℝ) = N - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
      rw [hcard_sub]
      simp only [Real.norm_eq_abs, sq_abs]
      change (1 - 1 / N) ^ 2 + (N - 1) * (0 - 1 / N) ^ 2 = 1 - 1 / N
      field_simp [ne_of_gt hN_pos]
      ring
    have hJ_fv : J *ᵥ fv.ofLp = 0 := by
      ext w
      change ∑ x : V, ((1 / N) * 1) * ((if x = v then (1 : ℝ) else 0) - 1 / N) = 0
      rw [← Finset.mul_sum, hsum_f v, mul_zero]
    have hJ_const : J *ᵥ (fun _ : V ↦ 1) = fun _ : V ↦ 1 := by
      ext w
      simp only [J, Matrix.mulVec, dotProduct]
      change ∑ _ : V, ((1 / N) * 1) * 1 = 1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change N * ((1 / N) * 1 * 1) = 1
      field_simp [ne_of_gt hN_pos]
    have hMT_const : MT *ᵥ (fun _ : V ↦ 1) = fun _ : V ↦ a_t := by
      have hpow_c : ∀ k : ℕ, (P ^ k) *ᵥ (fun _ : V ↦ 1) = fun _ : V ↦ 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk => rw [pow_succ', ← Matrix.mulVec_mulVec, ihk, hP_const]
      have haev_c : ∀ p : Polynomial ℝ,
          Polynomial.aeval P p *ᵥ (fun _ : V ↦ 1) = fun _ : V ↦ p.eval 1 := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q ihp ihq =>
          ext w
          simp [Matrix.add_mulVec, Polynomial.eval_add, ihp, ihq]
        | monomial k a =>
          ext w
          rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, ← Matrix.mulVec_mulVec,
            hpow_c k, Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
          simp
      rw [← hQ_one]
      exact haev_c Qpoly
    have hR_const : R *ᵥ (fun _ : V ↦ 1) = 0 := by
      ext w
      simp [R, Matrix.sub_mulVec, Matrix.smul_mulVec, hMT_const, hJ_const]
    have hR_uv : R u v = inner (𝕜 := ℝ) gu (Polynomial.aeval TH Qpoly gv) := by
      have hR_fv : (R *ᵥ fv.ofLp) u = R u v := by
        have hfv_eq :
            fv.ofLp = (fun w ↦ if w = v then (1 : ℝ) else 0) - (1 / N) • (fun _ ↦ 1) := by
          ext w; simp [fv]
        rw [hfv_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hR_const, smul_zero, sub_zero]
        simp [Matrix.mulVec, dotProduct]
      have hR_fv' : (R *ᵥ fv.ofLp) u = (Polynomial.aeval TH Qpoly gv).1.ofLp u := by
        rw [haeval_val Qpoly gv]
        simp [R, Matrix.sub_mulVec, Matrix.smul_mulVec, hJ_fv, MT]
        rfl
      change _ = inner (𝕜 := ℝ) fu (Polynomial.aeval TH Qpoly gv).1
      rw [PiLp.inner_apply]
      have hsum_inner : ∑ w : V,
          inner (𝕜 := ℝ) (fu.ofLp w) ((Polynomial.aeval TH Qpoly gv).1.ofLp w) =
          (Polynomial.aeval TH Qpoly gv).1.ofLp u -
            (1 / N) * ∑ w : V, (Polynomial.aeval TH Qpoly gv).1.ofLp w := by
        change ∑ w : V,
            ((Polynomial.aeval TH Qpoly gv).1.ofLp w) *
              ((if w = u then (1 : ℝ) else 0) - 1 / N) = _
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← Finset.sum_mul, mul_comm]
      rw [hsum_inner]
      have hstep : ∑ w : V, (Polynomial.aeval TH Qpoly gv).1.ofLp w = 0 :=
        (Polynomial.aeval TH Qpoly gv).2
      rw [hstep, mul_zero, sub_zero, ← hR_fv', hR_fv]
    have hR_abs : |R u v| ≤ 1 - 1 / N := by
      rw [hR_uv]
      calc
        |inner (𝕜 := ℝ) gu (Polynomial.aeval TH Qpoly gv)|
            ≤ ‖gu‖ * ‖Polynomial.aeval TH Qpoly gv‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖gu‖ * ‖gv‖ :=
            mul_le_mul_of_nonneg_left (hR_norm_H gv) (norm_nonneg gu)
        _ = 1 - 1 / N := by
            have hnu : ‖gu‖ ^ 2 = 1 - 1 / N := hnorm_f u
            have hnv : ‖gv‖ ^ 2 = 1 - 1 / N := hnorm_f v
            have hnonneg : 0 ≤ 1 - 1 / N := by
              have h1N : 1 / N ≤ 1 := by
                rw [div_le_one hN_pos]
                dsimp [N]
                exact_mod_cast (le_trans (by norm_num) hV)
              linarith
            have hmul_nonneg : 0 ≤ ‖gu‖ * ‖gv‖ := mul_nonneg (norm_nonneg gu) (norm_nonneg gv)
            have hsq : (‖gu‖ * ‖gv‖) ^ 2 = (1 - 1 / N) ^ 2 := by
              calc
                (‖gu‖ * ‖gv‖) ^ 2 = ‖gu‖ ^ 2 * ‖gv‖ ^ 2 := by ring
                _ = (1 - 1 / N) ^ 2 := by rw [hnu, hnv]; ring
            nlinarith
    have hJ_uv : J u v = 1 / N := by simp [J]
    have hMT_eq : MT u v = a_t / N + R u v := by
      simp only [R, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hJ_uv]
      ring
    have habs_lower := (abs_le.mp hR_abs).1
    have hnum_pos : 0 < (a_t - (N - 1)) / N := by
      refine div_pos ?_ hN_pos
      dsimp [a_t, N]
      linarith
    have hcalc : (a_t - (N - 1)) / N ≤ a_t / N + R u v := by
      rw [sub_div]
      have hdiv : (N - 1) / N = 1 - 1 / N := by
        field_simp [ne_of_gt hN_pos]
      linarith
    linarith
  have hreach_and_dist : ∀ u v : V, G.Reachable u v ∧ G.dist u v ≤ t := by
    intro u v
    have hpos : 0 < MT v u := hMT_entry_pos v u
    have hex_j : ∃ j ≤ t, 0 < (P ^ j) v u := by
      by_contra hall
      push Not at hall
      have hpj_zero : ∀ j ≤ t, (P ^ j) v u = 0 := fun j hj ↦
        le_antisymm (hall j hj) (matrix_pow_nonneg P hP_nonneg j v u)
      have hdeg : Qpoly.natDegree ≤ t := by
        calc
          Qpoly.natDegree ≤ (Polynomial.Chebyshev.T ℝ (t : ℤ)).natDegree *
              (Polynomial.C (1 / ρ) * Polynomial.X).natDegree := Polynomial.natDegree_comp_le
          _ ≤ t * 1 := Nat.mul_le_mul (natDegree_chebyshevT_le t)
              (by compute_degree!)
          _ = t := mul_one t
      have hMT_zero : MT v u = 0 := by
        dsimp [MT]
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_le : j ≤ t := by
          have := Finset.mem_range.mp hj
          omega
        rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul, hpj_zero j hj_le, mul_zero]
      linarith
    obtain ⟨j, hj_le, hj_pos⟩ := hex_j
    obtain ⟨hr, hd⟩ := reachable_and_dist_le_of_pow_pos P hP_nonneg G hG j u v hj_pos
    exact ⟨hr, le_trans hd hj_le⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨⟨fun u v ↦ (hreach_and_dist u v).1⟩, ?_⟩
  have hediam : G.ediam ≤ (t : ℕ∞) := by
    refine G.ediam_le_of_edist_le fun u v ↦ ?_
    obtain ⟨hr, hd⟩ := hreach_and_dist u v
    rw [← hr.coe_dist_eq_edist]
    exact WithTop.coe_le_coe.mpr hd
  exact ENat.toNat_le_toNat hediam (by simp)

end ChebyshevDiameter

/-! ### 2. Linear Undirected Diameters (`\ref{thm:diameter}`) -/

section LinearUndirectedDiameter

/-- Helper: real mean-zero operator norm bound for `bellaterraWalk n`. -/
private theorem bellaterraWalk_real_meanZero_opNorm_le (hBell : BellaterraRamanujanBound)
    {n : ℕ} (hn : 1 ≤ n) (g : EuclideanSpace ℝ (WordVec n)) (hg : ∑ w : WordVec n, g.ofLp w = 0) :
    ‖(WithLp.toLp 2 (bellaterraWalk n *ᵥ g.ofLp) : EuclideanSpace ℝ (WordVec n))‖ ≤
      (2 * Real.sqrt 2 / 3) * ‖g‖ := by
  obtain ⟨_, _, hM⟩ := bellaterra_spectral_bound hBell hn
  have hR : ‖bellaterraWalkH n‖ ≤ 2 * Real.sqrt 2 / 3 := by
    rw [norm_bellaterraWalkH_eq]
    linarith
  let gC : EuclideanSpace ℂ (WordVec n) := WithLp.toLp 2 (fun w ↦ (g.ofLp w : ℂ))
  have hgC_mem : gC ∈ meanZeroSubspaceComplex n := by
    rw [mem_meanZeroSubspaceComplex_iff]
    have hsum : (∑ w : WordVec n, (g.ofLp w : ℂ)) = ((∑ w : WordVec n, g.ofLp w : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum, hg, Complex.ofReal_zero]
  let f : meanZeroSubspaceComplex n := ⟨gC, hgC_mem⟩
  have hnorm_g : ‖f‖ = ‖g‖ := by
    change ‖gC‖ = ‖g‖
    have hsq : ‖gC‖ ^ 2 = ‖g‖ ^ 2 := by
      simp [gC, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg gC, norm_nonneg g]
  have hnorm_Rg :
      ‖(WithLp.toLp 2 (bellaterraWalk n *ᵥ g.ofLp) : EuclideanSpace ℝ (WordVec n))‖ =
        ‖bellaterraWalkH n f‖ := by
    change _ = ‖(matCLM (toComplexMat (bellaterraWalk n)) gC)‖
    have hsq :
        ‖(WithLp.toLp 2 (bellaterraWalk n *ᵥ g.ofLp) : EuclideanSpace ℝ (WordVec n))‖ ^ 2 =
          ‖(matCLM (toComplexMat (bellaterraWalk n)) gC)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hmul : (matCLM (toComplexMat (bellaterraWalk n)) gC).ofLp w =
          ((bellaterraWalk n *ᵥ g.ofLp) w : ℂ) := by
        simp [matCLM_def, toComplexMat_def, gC, Matrix.mulVec, dotProduct]
      rw [hmul]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 (bellaterraWalk n *ᵥ g.ofLp) :
        EuclideanSpace ℝ (WordVec n)),
      norm_nonneg (matCLM (toComplexMat (bellaterraWalk n)) gC)]
  rw [hnorm_Rg, ← hnorm_g]
  calc
    ‖bellaterraWalkH n f‖ ≤ ‖bellaterraWalkH n‖ * ‖f‖ := (bellaterraWalkH n).le_opNorm f
    _ ≤ (2 * Real.sqrt 2 / 3) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hR (norm_nonneg f)

/-- Helper: real mean-zero operator norm bound for `aleshinWalk n`. -/
private theorem aleshinWalk_real_meanZero_opNorm_le (hBell : BellaterraRamanujanBound)
    {n : ℕ} (hn : 1 ≤ n) (g : EuclideanSpace ℝ (WordVec n)) (hg : ∑ w : WordVec n, g.ofLp w = 0) :
    ‖(WithLp.toLp 2 (aleshinWalk n *ᵥ g.ofLp) : EuclideanSpace ℝ (WordVec n))‖ ≤
      (2 * Real.sqrt 2 / 3) * ‖g‖ := by
  obtain ⟨_, _, hP, _, _, _⟩ := aleshin_spectral_expansion hBell hn
  let gC : EuclideanSpace ℂ (WordVec n) := WithLp.toLp 2 (fun w ↦ (g.ofLp w : ℂ))
  have hgC_mem : gC ∈ meanZeroSubspaceComplex n := by
    rw [mem_meanZeroSubspaceComplex_iff]
    have hsum : (∑ w : WordVec n, (g.ofLp w : ℂ)) = ((∑ w : WordVec n, g.ofLp w : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum, hg, Complex.ofReal_zero]
  let f : meanZeroSubspaceComplex n := ⟨gC, hgC_mem⟩
  have hnorm_g : ‖f‖ = ‖g‖ := by
    change ‖gC‖ = ‖g‖
    have hsq : ‖gC‖ ^ 2 = ‖g‖ ^ 2 := by
      simp [gC, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg gC, norm_nonneg g]
  have hnorm_Pg :
      ‖(WithLp.toLp 2 (aleshinWalk n *ᵥ g.ofLp) : EuclideanSpace ℝ (WordVec n))‖ =
        ‖aleshinWalkH n f‖ := by
    change _ = ‖(matCLM (toComplexMat (aleshinWalk n)) gC)‖
    have hsq :
        ‖(WithLp.toLp 2 (aleshinWalk n *ᵥ g.ofLp) : EuclideanSpace ℝ (WordVec n))‖ ^ 2 =
          ‖(matCLM (toComplexMat (aleshinWalk n)) gC)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hmul : (matCLM (toComplexMat (aleshinWalk n)) gC).ofLp w =
          ((aleshinWalk n *ᵥ g.ofLp) w : ℂ) := by
        simp [matCLM_def, toComplexMat_def, gC, Matrix.mulVec, dotProduct]
      rw [hmul]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 (aleshinWalk n *ᵥ g.ofLp) :
        EuclideanSpace ℝ (WordVec n)),
      norm_nonneg (matCLM (toComplexMat (aleshinWalk n)) gC)]
  rw [hnorm_Pg, ← hnorm_g]
  calc
    ‖aleshinWalkH n f‖ ≤ ‖aleshinWalkH n‖ * ‖f‖ := (aleshinWalkH n).le_opNorm f
    _ ≤ (2 * Real.sqrt 2 / 3) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hP (norm_nonneg f)

/-- Theorem `\ref{thm:diameter}` (`\eqref{eq:lineardiameter}`, Bellaterra part):
under `BellaterraRamanujanBound`, for every $n \ge 1$, $\mathrm{diam}(B_n) \le 2n + 2$. -/
theorem bellaterraGraph_diam_le (hBell : BellaterraRamanujanBound) {n : ℕ} (hn : 1 ≤ n) :
    (bellaterraGraph n).diam ≤ 2 * n + 2 := by
  have hcard : Fintype.card (WordVec n) = 2 ^ n := by simp [WordVec_def]
  have hV : 2 ≤ Fintype.card (WordVec n) := by
    rw [hcard]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hsymm : (bellaterraWalk n).IsSymm := by
    rw [bellaterraWalk_def]
    exact (isSymm_bellaterraAdj n).smul _
  have hnonneg : ∀ a b : WordVec n, 0 ≤ bellaterraWalk n a b := by
    intro a b
    rw [bellaterraWalk_def, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num) (bellaterraAdj_nonneg n a b)
  have hconst : bellaterraWalk n *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext v
    rw [bellaterraWalk_def, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_one,
      sum_bellaterraAdj_row]
    norm_num
  have hcheb : (Fintype.card (WordVec n) : ℝ) - 1 <
      (Polynomial.Chebyshev.T ℝ ((2 * n + 2 : ℕ) : ℤ)).eval (1 / (2 * Real.sqrt 2 / 3)) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
    exact chebyshevT_two_mul_add_two_gt n
  have hG : ∀ a b : WordVec n, (bellaterraGraph n).Adj a b ↔ a ≠ b ∧ 0 < bellaterraWalk n b a := by
    intro a b
    simp only [bellaterraGraph_adj_iff, bellaterraWalk_def, Matrix.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨hne, hpos⟩
      exact ⟨hne, mul_pos (by norm_num) hpos⟩
    · rintro ⟨hne, hpos⟩
      refine ⟨hne, ?_⟩
      linarith
  exact (diam_le_of_chebyshev_bound (bellaterraWalk n) hsymm hnonneg hconst hV
    (by positivity)
    (bellaterraWalk_real_meanZero_opNorm_le hBell hn) hcheb (bellaterraGraph n) hG).2

/-- Theorem `\ref{thm:diameter}` (`\eqref{eq:lineardiameter}`, Aleshin part):
under `BellaterraRamanujanBound`, for every $n \ge 1$, $\mathrm{diam}(A_n) \le 2n + 2$. -/
theorem aleshinGraph_diam_le (hBell : BellaterraRamanujanBound) {n : ℕ} (hn : 1 ≤ n) :
    (aleshinGraph n).diam ≤ 2 * n + 2 := by
  have hcard : Fintype.card (WordVec n) = 2 ^ n := by simp [WordVec_def]
  have hV : 2 ≤ Fintype.card (WordVec n) := by
    rw [hcard]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hsymm : (aleshinWalk n).IsSymm := by
    rw [aleshinWalk_def]
    exact (isSymm_aleshinAdj n).smul _
  have hnonneg : ∀ a b : WordVec n, 0 ≤ aleshinWalk n a b := by
    intro a b
    rw [aleshinWalk_def, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by norm_num) (aleshinAdj_nonneg n a b)
  have hconst : aleshinWalk n *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext v
    rw [aleshinWalk_def, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_one,
      sum_aleshinAdj_row]
    norm_num
  have hcheb : (Fintype.card (WordVec n) : ℝ) - 1 <
      (Polynomial.Chebyshev.T ℝ ((2 * n + 2 : ℕ) : ℤ)).eval (1 / (2 * Real.sqrt 2 / 3)) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
    exact chebyshevT_two_mul_add_two_gt n
  have hG : ∀ a b : WordVec n, (aleshinGraph n).Adj a b ↔ a ≠ b ∧ 0 < aleshinWalk n b a := by
    intro a b
    simp only [aleshinGraph_adj_iff, aleshinWalk_def, Matrix.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨hne, hpos⟩
      exact ⟨hne, mul_pos (by norm_num) hpos⟩
    · rintro ⟨hne, hpos⟩
      refine ⟨hne, ?_⟩
      linarith
  exact (diam_le_of_chebyshev_bound (aleshinWalk n) hsymm hnonneg hconst hV
    (by positivity)
    (aleshinWalk_real_meanZero_opNorm_le hBell hn) hcheb (aleshinGraph n) hG).2

end LinearUndirectedDiameter

/-! ### 3. Directed Aleshin Diameter (`\ref{prop:directeddiameter}`) -/

section DirectedDiameter

/-- Single directed transition $u \to s(u)$ ($s \in \{a, b, c\}$) in the directed Aleshin graph
at level $n$. -/
def aleshinDirStep (n : ℕ) (u v : WordVec n) : Prop :=
  ∃ s : AutomatonState, aleshinLevelPerm n s u = v

/-- Existence of a directed path of length $k$ from $u$ to $v$ in the directed Aleshin graph. -/
def aleshinDirReachIn (n : ℕ) : ℕ → WordVec n → WordVec n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : WordVec n, aleshinDirStep n u w ∧ aleshinDirReachIn n k w v

/-- Directed distance $\mathrm{dist}_{\mathrm{dir}}(u, v)$ in the directed Aleshin graph at
level $n$ (shortest directed path length from $u$ to $v$). -/
noncomputable def aleshinDirDist (n : ℕ) (u v : WordVec n) : ℕ :=
  sInf { k : ℕ | aleshinDirReachIn n k u v }

/-- Directed diameter $\mathrm{diam}_{\mathrm{dir}}(A_n) = \max_{u, v \in V_n}
\mathrm{dist}_{\mathrm{dir}}(u, v)$. -/
noncomputable def aleshinDirDiam (n : ℕ) : ℕ :=
  Finset.univ.sup fun p : WordVec n × WordVec n ↦ aleshinDirDist n p.1 p.2

/-- Nonnegativity of `aleshinDirWalk n` entries. -/
private theorem aleshinDirWalk_nonneg (n : ℕ) (v u : WordVec n) :
    0 ≤ aleshinDirWalk n v u := by
  rw [aleshinDirWalk_def, aleshinDirAdj_def]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, aleshinPermMat_def]
  have h1 : 0 ≤ permMat ℝ (aleshinLevelPerm n .a) v u := by
    rw [permMat_apply]; split_ifs <;> norm_num
  have h2 : 0 ≤ permMat ℝ (aleshinLevelPerm n .b) v u := by
    rw [permMat_apply]; split_ifs <;> norm_num
  have h3 : 0 ≤ permMat ℝ (aleshinLevelPerm n .c) v u := by
    rw [permMat_apply]; split_ifs <;> norm_num
  linarith

/-- Positive entry `((aleshinDirWalk n ^ k) v u) > 0` implies a directed walk of length `k` from
`u` to `v`. -/
private theorem aleshinDirReachIn_of_pow_pos (n : ℕ) :
    ∀ (k : ℕ) (u v : WordVec n), 0 < (aleshinDirWalk n ^ k) v u → aleshinDirReachIn n k u v
  | 0, u, v, hpos => by
    rw [pow_zero, Matrix.one_apply] at hpos
    if hvu : v = u then
      exact hvu.symm
    else
      simp [hvu] at hpos
  | k + 1, u, v, hpos => by
    rw [pow_succ', Matrix.mul_apply] at hpos
    have hex : ∃ w ∈ (Finset.univ : Finset (WordVec n)),
        0 < aleshinDirWalk n v w * (aleshinDirWalk n ^ k) w u := by
      by_contra hall
      push Not at hall
      have hle : ∑ w : WordVec n, aleshinDirWalk n v w * (aleshinDirWalk n ^ k) w u ≤ 0 :=
        Finset.sum_nonpos fun w hw ↦ hall w hw
      linarith
    obtain ⟨w, _, hw_pos⟩ := hex
    have h1 : 0 < aleshinDirWalk n v w := by
      by_contra hle
      have h0 : aleshinDirWalk n v w = 0 :=
        le_antisymm (not_lt.mp hle) (aleshinDirWalk_nonneg n v w)
      simp [h0] at hw_pos
    have h2 : 0 < (aleshinDirWalk n ^ k) w u := by
      by_contra hle
      have h0 : (aleshinDirWalk n ^ k) w u = 0 :=
        le_antisymm (not_lt.mp hle) (matrix_pow_nonneg (aleshinDirWalk n)
          (aleshinDirWalk_nonneg n) k w u)
      simp [h0] at hw_pos
    have hstep : aleshinDirStep n w v := by
      rw [aleshinDirWalk_def, aleshinDirAdj_def] at h1
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, aleshinPermMat_def,
        permMat_apply] at h1
      by_cases ha : v = aleshinLevelPerm n .a w
      · exact ⟨.a, ha.symm⟩
      · by_cases hb : v = aleshinLevelPerm n .b w
        · exact ⟨.b, hb.symm⟩
        · by_cases hc : v = aleshinLevelPerm n .c w
          · exact ⟨.c, hc.symm⟩
          · simp [ha, hb, hc] at h1
    have hreach : aleshinDirReachIn n k u w := aleshinDirReachIn_of_pow_pos n k u w h2
    have hconcat : ∀ (m : ℕ) (a b c : WordVec n),
        aleshinDirReachIn n m a b → aleshinDirStep n b c → aleshinDirReachIn n (m + 1) a c := by
      intro m
      induction m with
      | zero =>
        intro a b c hab hbc
        subst hab
        exact ⟨c, hbc, rfl⟩
      | succ m ihm =>
        rintro a b c ⟨x, hax, hxb⟩ hbc
        exact ⟨x, hax, ihm x b c hxb hbc⟩
    exact hconcat k u w v hreach hstep

/-- Exact numerical bound $\left(\frac{2\sqrt{2}}{3}\right)^{12} = \frac{262144}{531441} <
\frac{1}{2}$ (line 916). -/
theorem rho_pow_twelve_lt_half :
    (2 * Real.sqrt 2 / 3) ^ 12 < 1 / 2 := by
  have hsq : (2 * Real.sqrt 2 / 3) ^ 2 = 8 / 9 := by
    calc
      (2 * Real.sqrt 2 / 3) ^ 2 = 4 * (Real.sqrt 2) ^ 2 / 9 := by ring
      _ = 4 * 2 / 9 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 8 / 9 := by norm_num
  have h12 : (2 * Real.sqrt 2 / 3) ^ 12 = ((2 * Real.sqrt 2 / 3) ^ 2) ^ 6 := by
    rw [← pow_mul]
  rw [h12, hsq]
  norm_num

/-- Reachability in `12 * n` directed steps between any two vertices of $V_n$ (line 918). -/
private theorem aleshinDirReachIn_twelve_mul (hBell : BellaterraRamanujanBound) {n : ℕ}
    (hn : 1 ≤ n) (u v : WordVec n) :
    aleshinDirReachIn n (12 * n) u v := by
  suffices hpos : 0 < (aleshinDirWalk n ^ (12 * n)) v u from
    aleshinDirReachIn_of_pow_pos n (12 * n) u v hpos
  let N : ℝ := (Fintype.card (WordVec n) : ℝ)
  have hcardN : Fintype.card (WordVec n) = 2 ^ n := by simp [WordVec_def]
  have hN_pos : 0 < N := by
    dsimp [N]
    rw [hcardN]
    positivity
  let eu : WordVec n → ℝ := fun w ↦ if w = u then 1 else 0
  have heu_sum : ∑ w : WordVec n, eu w = 1 := by
    simp [eu]
  have hdiff_norm :
      ‖(WithLp.toLp 2 (eu - uniformDist n) : EuclideanSpace ℝ (WordVec n))‖ ≤ 1 := by
    have hsq :
        ‖(WithLp.toLp 2 (eu - uniformDist n) : EuclideanSpace ℝ (WordVec n))‖ ^ 2 = 1 - 1 / N := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply]
      have hsplit : ∑ w : WordVec n, (eu w - uniformDist n w) ^ 2 =
          (eu u - uniformDist n u) ^ 2 +
            ∑ w ∈ Finset.univ.erase u, (eu w - uniformDist n w) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have herase : ∑ w ∈ Finset.univ.erase u, (eu w - uniformDist n w) ^ 2 =
          (N - 1) * (0 - 1 / N) ^ 2 := by
        have hcongr : ∑ w ∈ Finset.univ.erase u, (eu w - uniformDist n w) ^ 2 =
            ∑ _w ∈ Finset.univ.erase u, (0 - 1 / N) ^ 2 := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hne : w ≠ u := (Finset.mem_erase.mp hw).1
          simp [eu, uniformDist_def, N, hne]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, nsmul_eq_mul,
          Nat.cast_sub (by rw [hcardN]; exact Nat.one_le_two_pow), Nat.cast_one]
      rw [hsplit, herase]
      have hu_term : (eu u - uniformDist n u) ^ 2 = (1 - 1 / N) ^ 2 := by
        simp [eu, uniformDist_def, N]
      rw [hu_term]
      field_simp [ne_of_gt hN_pos]
      ring
    have hnonneg : 0 ≤ 1 / N := by positivity
    nlinarith [norm_nonneg (WithLp.toLp 2 (eu - uniformDist n) : EuclideanSpace ℝ (WordVec n))]
  have hcontract := aleshinDirWalk_pow_dist_to_uniform_le hBell hn eu heu_sum (12 * n)
  have hcomp_le :
      |((aleshinDirWalk n ^ (12 * n)) *ᵥ eu - uniformDist n) v| ≤
        ‖(WithLp.toLp 2 ((aleshinDirWalk n ^ (12 * n)) *ᵥ eu - uniformDist n) :
          EuclideanSpace ℝ (WordVec n))‖ := by
    have h1 := PiLp.norm_apply_le (WithLp.toLp 2 ((aleshinDirWalk n ^ (12 * n)) *ᵥ eu -
      uniformDist n) : EuclideanSpace ℝ (WordVec n)) v
    simpa [Real.norm_eq_abs] using h1
  have hmul_eu : ((aleshinDirWalk n ^ (12 * n)) *ᵥ eu) v = (aleshinDirWalk n ^ (12 * n)) v u := by
    simp [Matrix.mulVec, dotProduct, eu]
  have habs_le :
      |(aleshinDirWalk n ^ (12 * n)) v u - 1 / N| ≤ (2 * Real.sqrt 2 / 3) ^ (12 * n) := by
    have h2 : ((aleshinDirWalk n ^ (12 * n)) *ᵥ eu - uniformDist n) v =
        (aleshinDirWalk n ^ (12 * n)) v u - 1 / N := by
      simp [hmul_eu, uniformDist_def, N]
    rw [← h2]
    calc
      |((aleshinDirWalk n ^ (12 * n)) *ᵥ eu - uniformDist n) v|
          ≤ ‖(WithLp.toLp 2 ((aleshinDirWalk n ^ (12 * n)) *ᵥ eu - uniformDist n) :
              EuclideanSpace ℝ (WordVec n))‖ := hcomp_le
      _ ≤ (2 * Real.sqrt 2 / 3) ^ (12 * n) *
            ‖(WithLp.toLp 2 (eu - uniformDist n) : EuclideanSpace ℝ (WordVec n))‖ := hcontract
      _ ≤ (2 * Real.sqrt 2 / 3) ^ (12 * n) * 1 :=
            mul_le_mul_of_nonneg_left hdiff_norm (by positivity)
      _ = (2 * Real.sqrt 2 / 3) ^ (12 * n) := mul_one _
  have hrho_lt : (2 * Real.sqrt 2 / 3) ^ (12 * n) < 1 / N := by
    calc
      (2 * Real.sqrt 2 / 3) ^ (12 * n) = ((2 * Real.sqrt 2 / 3) ^ 12) ^ n := by
        rw [← pow_mul]
      _ < (1 / 2 : ℝ) ^ n := pow_lt_pow_left₀ rho_pow_twelve_lt_half (by positivity) (by omega)
      _ = 1 / N := by
        dsimp [N]
        rw [hcardN, Nat.cast_pow, Nat.cast_ofNat, _root_.one_div_pow]
  have hlower := (abs_le.mp habs_le).1
  linarith

/-- Proposition `\ref{prop:directeddiameter}` (`\eqref{eq:directeddiameter}`):
under `BellaterraRamanujanBound`, for every $n \ge 1$, $\mathrm{diam}_{\mathrm{dir}}(A_n)
\le 12n$. -/
theorem aleshinDirDiam_le (hBell : BellaterraRamanujanBound) {n : ℕ} (hn : 1 ≤ n) :
    aleshinDirDiam n ≤ 12 * n := by
  refine Finset.sup_le fun ⟨u, v⟩ _ ↦ ?_
  exact Nat.sInf_le (aleshinDirReachIn_twelve_mul hBell hn u v)

end DirectedDiameter

/-! ### 4. Logarithmic Lower Bounds and $\Theta(n)$ Growth (`\ref{cor:diameterorder}`) -/

section DiameterLowerBounds

/-- Sphere-growth upper bound in a connected simple graph of maximum degree at most `d ≥ 3`:
for every vertex `u₀` and radius `D`, the number of vertices at distance at most `D` from `u₀`
is at most `1 + d * ∑ j ∈ range D, (d - 1) ^ j` (line 946). -/
private theorem card_ball_le_of_deg_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (d : ℕ)
    (hdeg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card ≤ d)
    (u₀ : V) (D : ℕ) [DecidablePred fun v : V ↦ G.dist u₀ v ≤ D] :
    (Finset.univ.filter fun v : V ↦ G.dist u₀ v ≤ D).card ≤
      1 + d * ∑ j ∈ Finset.range D, (d - 1) ^ j := by
  classical
  let S : ℕ → Finset V := fun k ↦ Finset.univ.filter fun v : V ↦ G.dist u₀ v = k
  have hS0 : (S 0).card ≤ 1 := by
    have hsub : S 0 ⊆ {u₀} := by
      intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        (hconn u₀ v).dist_eq_zero_iff] at hv
      simp [hv.symm]
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hS1 : (S 1).card ≤ d := by
    have hsub : S 1 ⊆ Finset.univ.filter (G.Adj u₀) := by
      intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨p, hp⟩ := (hconn u₀ v).exists_walk_length_eq_dist
      rw [hv] at hp
      cases p with
      | nil => simp at hp
      | @cons _ w _ hadj q =>
        simp only [SimpleGraph.Walk.length_cons] at hp
        cases q with
        | nil => simp [hadj]
        | cons _ _ => simp at hp
    exact le_trans (Finset.card_le_card hsub) (hdeg u₀)
  have hS_succ : ∀ k : ℕ, 1 ≤ k → (S (k + 1)).card ≤ (d - 1) * (S k).card := by
    intro k hk
    have hwit : ∀ w : V, w ∈ S k → ∃ z ∈ S (k - 1), G.Adj w z := by
      intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨p, hp⟩ := (hconn u₀ w).exists_walk_length_eq_dist
      rw [hw] at hp
      cases hrev : p.reverse with
      | nil =>
        have hlen := congrArg SimpleGraph.Walk.length hrev
        simp [hp] at hlen
        omega
      | @cons _ z _ hwz q =>
        refine ⟨z, ?_, hwz⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlen := congrArg SimpleGraph.Walk.length hrev
        simp only [SimpleGraph.Walk.length_reverse, hp, SimpleGraph.Walk.length_cons] at hlen
        have hzu : G.dist u₀ z ≤ k - 1 := by
          calc
            G.dist u₀ z ≤ q.reverse.length := SimpleGraph.dist_le q.reverse
            _ = q.length := SimpleGraph.Walk.length_reverse q
            _ = k - 1 := by omega
        have hwz_dist : G.dist u₀ w ≤ G.dist u₀ z + 1 := by
          obtain ⟨qz, hqz⟩ := (hconn u₀ z).exists_walk_length_eq_dist
          calc
            G.dist u₀ w ≤ (qz.append (SimpleGraph.Walk.cons hwz.symm .nil)).length :=
              SimpleGraph.dist_le _
            _ = G.dist u₀ z + 1 := by simp [hqz]
        omega
    choose z hz_mem hz_adj using hwit
    have hsub : S (k + 1) ⊆
        (S k).biUnion fun w ↦ if hw : w ∈ S k then
          (Finset.univ.filter (G.Adj w)).erase (z w hw) else ∅ := by
      intro v hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨p, hp⟩ := (hconn u₀ v).exists_walk_length_eq_dist
      rw [hv] at hp
      cases hrev : p.reverse with
      | nil =>
        have hlen := congrArg SimpleGraph.Walk.length hrev
        simp [hp] at hlen
      | @cons _ w _ hvw q =>
        have hlen := congrArg SimpleGraph.Walk.length hrev
        simp only [SimpleGraph.Walk.length_reverse, hp, SimpleGraph.Walk.length_cons] at hlen
        have hw_mem : w ∈ S k := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          have hwu : G.dist u₀ w ≤ k := by
            calc
              G.dist u₀ w ≤ q.reverse.length := SimpleGraph.dist_le q.reverse
              _ = q.length := SimpleGraph.Walk.length_reverse q
              _ = k := by omega
          have hvw_dist : G.dist u₀ v ≤ G.dist u₀ w + 1 := by
            obtain ⟨qw, hqw⟩ := (hconn u₀ w).exists_walk_length_eq_dist
            calc
              G.dist u₀ v ≤ (qw.append (SimpleGraph.Walk.cons hvw.symm .nil)).length :=
                SimpleGraph.dist_le _
              _ = G.dist u₀ w + 1 := by simp [hqw]
          omega
        refine Finset.mem_biUnion.mpr ⟨w, hw_mem, ?_⟩
        simp only [hw_mem, ↓reduceDIte, Finset.mem_erase]
        refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw.symm⟩⟩
        intro hvz
        have hz_dist := (Finset.mem_filter.mp (hz_mem w hw_mem)).2
        rw [← hvz, hv] at hz_dist
        omega
    calc
      (S (k + 1)).card ≤ ∑ w ∈ S k,
          (if hw : w ∈ S k then (Finset.univ.filter (G.Adj w)).erase (z w hw) else ∅).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ S k, (d - 1) := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        simp only [hw, ↓reduceDIte]
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_adj w hw⟩)]
        exact Nat.sub_le_sub_right (hdeg w) 1
      _ = (d - 1) * (S k).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hSk_bound : ∀ j : ℕ, (S (j + 1)).card ≤ d * (d - 1) ^ j := by
    intro j
    induction j with
    | zero => simpa using hS1
    | succ j ihj =>
      calc
        (S (j + 2)).card ≤ (d - 1) * (S (j + 1)).card := hS_succ (j + 1) (by omega)
        _ ≤ (d - 1) * (d * (d - 1) ^ j) := Nat.mul_le_mul_left _ ihj
        _ = d * (d - 1) ^ (j + 1) := by rw [pow_succ']; ring
  have hball_sub : (Finset.univ.filter fun v : V ↦ G.dist u₀ v ≤ D) ⊆
      (Finset.range (D + 1)).biUnion S := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Finset.mem_biUnion.mpr ⟨G.dist u₀ v, Finset.mem_range.mpr (Nat.lt_succ_of_le hv),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc
    (Finset.univ.filter fun v : V ↦ G.dist u₀ v ≤ D).card
        ≤ ∑ k ∈ Finset.range (D + 1), (S k).card :=
          le_trans (Finset.card_le_card hball_sub) Finset.card_biUnion_le
    _ = (S 0).card + ∑ j ∈ Finset.range D, (S (j + 1)).card := by
          rw [Finset.sum_range_succ']
          ring
    _ ≤ 1 + d * ∑ j ∈ Finset.range D, (d - 1) ^ j := by
          rw [Finset.mul_sum]
          exact Nat.add_le_add hS0 (Finset.sum_le_sum fun j _ ↦ hSk_bound j)

/-- Vertex degree bound `≤ 3` in `bellaterraGraph n`. -/
private theorem bellaterraGraph_deg_le (n : ℕ) [DecidableRel (bellaterraGraph n).Adj]
    (u : WordVec n) :
    (Finset.univ.filter ((bellaterraGraph n).Adj u)).card ≤ 3 := by
  classical
  have hsub : Finset.univ.filter ((bellaterraGraph n).Adj u) ⊆
      {bellaterraLevelPerm n .a u, bellaterraLevelPerm n .b u, bellaterraLevelPerm n .c u} := by
    intro v hv
    have hadj : 0 < bellaterraAdj n v u := (Finset.mem_filter.mp hv).2.2
    simp only [bellaterraAdj_def, bellaterraPermMat_def, Matrix.add_apply, permMat_apply] at hadj
    by_cases ha : v = bellaterraLevelPerm n .a u
    · simp [ha]
    · by_cases hb : v = bellaterraLevelPerm n .b u
      · simp [hb]
      · by_cases hc : v = bellaterraLevelPerm n .c u
        · simp [hc]
        · simp [ha, hb, hc] at hadj
  calc
    (Finset.univ.filter ((bellaterraGraph n).Adj u)).card
        ≤ ({bellaterraLevelPerm n .a u, bellaterraLevelPerm n .b u,
            bellaterraLevelPerm n .c u} : Finset (WordVec n)).card :=
          Finset.card_le_card hsub
    _ ≤ 3 := by
          refine le_trans (Finset.card_insert_le _ _) ?_
          refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
          simp

/-- Vertex degree bound `≤ 6` in `aleshinGraph n`. -/
private theorem aleshinGraph_deg_le (n : ℕ) [DecidableRel (aleshinGraph n).Adj]
    (u : WordVec n) :
    (Finset.univ.filter ((aleshinGraph n).Adj u)).card ≤ 6 := by
  classical
  let S6 : Finset (WordVec n) :=
    {aleshinLevelPerm n .a u, aleshinLevelPerm n .b u, aleshinLevelPerm n .c u,
     (aleshinLevelPerm n .a)⁻¹ u, (aleshinLevelPerm n .b)⁻¹ u, (aleshinLevelPerm n .c)⁻¹ u}
  have hsub : Finset.univ.filter ((aleshinGraph n).Adj u) ⊆ S6 := by
    intro v hv
    have hadj : 0 < aleshinAdj n v u := (Finset.mem_filter.mp hv).2.2
    simp only [aleshinAdj_def, aleshinDirAdj_def, aleshinPermMat_def, Matrix.add_apply,
      Matrix.transpose_apply, permMat_apply] at hadj
    by_cases ha : v = aleshinLevelPerm n .a u
    · simp [S6, ha]
    · by_cases hb : v = aleshinLevelPerm n .b u
      · simp [S6, hb]
      · by_cases hc : v = aleshinLevelPerm n .c u
        · simp [S6, hc]
        · by_cases ha' : u = aleshinLevelPerm n .a v
          · have : v = (aleshinLevelPerm n .a)⁻¹ u := by simp [ha']
            simp [S6, this]
          · by_cases hb' : u = aleshinLevelPerm n .b v
            · have : v = (aleshinLevelPerm n .b)⁻¹ u := by simp [hb']
              simp [S6, this]
            · by_cases hc' : u = aleshinLevelPerm n .c v
              · have : v = (aleshinLevelPerm n .c)⁻¹ u := by simp [hc']
                simp [S6, this]
              · simp [ha, hb, hc, ha', hb', hc'] at hadj
  calc
    (Finset.univ.filter ((aleshinGraph n).Adj u)).card ≤ S6.card := Finset.card_le_card hsub
    _ ≤ 6 := by
          dsimp [S6]
          refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
          refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
          refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
          refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
          refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
          simp

/-- Corollary `\ref{cor:diameterorder}` (`\eqref{eq:bellaterralower}`):
under `BellaterraRamanujanBound`, for every $n \ge 1$,
$\log_2\!\left(\frac{2^n + 2}{3}\right) \le \mathrm{diam}(B_n) \le 2n + 2$. -/
theorem bellaterraGraph_diam_lower_bound (hBell : BellaterraRamanujanBound) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (((2 : ℝ) ^ n + 2) / 3) ≤ ((bellaterraGraph n).diam : ℝ) ∧
      (bellaterraGraph n).diam ≤ 2 * n + 2 := by
  classical
  refine ⟨?_, bellaterraGraph_diam_le hBell hn⟩
  obtain ⟨hconn, _, _⟩ := bellaterra_spectral_bound hBell hn
  have hediam_ne : (bellaterraGraph n).ediam ≠ ⊤ := by
    have hle : (bellaterraGraph n).ediam ≤
        ((Finset.univ.sup fun p : WordVec n × WordVec n ↦
          (bellaterraGraph n).dist p.1 p.2 : ℕ) : ℕ∞) := by
      refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
      rw [← (hconn u v).coe_dist_eq_edist]
      exact WithTop.coe_le_coe.mpr (Finset.le_sup
        (f := fun p : WordVec n × WordVec n ↦ (bellaterraGraph n).dist p.1 p.2)
        (Finset.mem_univ (u, v)))
    exact ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top _))
  let u₀ : WordVec n := List.Vector.replicate n 0
  let D : ℕ := (bellaterraGraph n).diam
  have hall_ball : (Finset.univ.filter fun v ↦ (bellaterraGraph n).dist u₀ v ≤ D).card =
      Fintype.card (WordVec n) := by
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact SimpleGraph.dist_le_diam hediam_ne
  have hball := card_ball_le_of_deg_le (bellaterraGraph n) hconn 3
    (bellaterraGraph_deg_le n) u₀ D
  have hcard : Fintype.card (WordVec n) = 2 ^ n := by simp [WordVec_def]
  rw [hall_ball, hcard] at hball
  have hgeom : ∑ j ∈ Finset.range D, (3 - 1) ^ j = 2 ^ D - 1 := by
    simp only [Nat.reduceSubDiff]
    have := Nat.geomSum_eq (by norm_num : 2 ≤ 2) D
    simpa using this
  rw [hgeom] at hball
  have hpow_nat : 2 ^ n + 2 ≤ 3 * 2 ^ D := by
    have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    omega
  have hpow_real : ((2 : ℝ) ^ n + 2) / 3 ≤ (2 : ℝ) ^ (D : ℝ) := by
    rw [Real.rpow_natCast]
    have hcast : ((2 : ℝ) ^ n + 2) ≤ 3 * (2 : ℝ) ^ D := by exact_mod_cast hpow_nat
    linarith
  have hpos_arg : 0 < ((2 : ℝ) ^ n + 2) / 3 := by
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos_arg]
  exact hpow_real

/-- Corollary `\ref{cor:diameterorder}` (`\eqref{eq:aleshinlower}`):
under `BellaterraRamanujanBound`, for every $n \ge 1$,
$\log_5\!\left(\frac{2^{n+1} + 1}{3}\right) \le \mathrm{diam}(A_n) \le 2n + 2$. -/
theorem aleshinGraph_diam_lower_bound (hBell : BellaterraRamanujanBound) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 5 (((2 : ℝ) ^ (n + 1) + 1) / 3) ≤ ((aleshinGraph n).diam : ℝ) ∧
      (aleshinGraph n).diam ≤ 2 * n + 2 := by
  classical
  refine ⟨?_, aleshinGraph_diam_le hBell hn⟩
  obtain ⟨_, _, _, hconn, _, _⟩ := aleshin_spectral_expansion hBell hn
  have hediam_ne : (aleshinGraph n).ediam ≠ ⊤ := by
    have hle : (aleshinGraph n).ediam ≤
        ((Finset.univ.sup fun p : WordVec n × WordVec n ↦
          (aleshinGraph n).dist p.1 p.2 : ℕ) : ℕ∞) := by
      refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
      rw [← (hconn u v).coe_dist_eq_edist]
      exact WithTop.coe_le_coe.mpr (Finset.le_sup
        (f := fun p : WordVec n × WordVec n ↦ (aleshinGraph n).dist p.1 p.2)
        (Finset.mem_univ (u, v)))
    exact ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top _))
  let u₀ : WordVec n := List.Vector.replicate n 0
  let D : ℕ := (aleshinGraph n).diam
  have hall_ball : (Finset.univ.filter fun v ↦ (aleshinGraph n).dist u₀ v ≤ D).card =
      Fintype.card (WordVec n) := by
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact SimpleGraph.dist_le_diam hediam_ne
  have hball := card_ball_le_of_deg_le (aleshinGraph n) hconn 6
    (aleshinGraph_deg_le n) u₀ D
  have hcard : Fintype.card (WordVec n) = 2 ^ n := by simp [WordVec_def]
  rw [hall_ball, hcard] at hball
  simp only [Nat.reduceSubDiff] at hball
  have hgeom_mul : 4 * ∑ j ∈ Finset.range D, 5 ^ j + 1 = 5 ^ D := by
    induction D with
    | zero => simp
    | succ d ihd =>
      rw [Finset.sum_range_succ, mul_add, pow_succ']
      omega
  have h4 := Nat.mul_le_mul_left 4 hball
  have hpow_nat : 2 ^ (n + 1) + 1 ≤ 3 * 5 ^ D := by
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
    omega
  have hpow_real : ((2 : ℝ) ^ (n + 1) + 1) / 3 ≤ (5 : ℝ) ^ (D : ℝ) := by
    rw [Real.rpow_natCast]
    have hcast : ((2 : ℝ) ^ (n + 1) + 1) ≤ 3 * (5 : ℝ) ^ D := by exact_mod_cast hpow_nat
    linarith
  have hpos_arg : 0 < ((2 : ℝ) ^ (n + 1) + 1) / 3 := by
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n + 1)]
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 5) hpos_arg]
  exact hpow_real

/-- Directed ball-size upper bound `≤ ∑ k ∈ range (D + 1), 3 ^ k` in the directed Aleshin graph. -/
private theorem card_directed_ball_le (n : ℕ) (u₀ : WordVec n) (D : ℕ)
    [DecidablePred fun v : WordVec n ↦ ∃ k ≤ D, aleshinDirReachIn n k u₀ v] :
    (Finset.univ.filter fun v : WordVec n ↦ ∃ k ≤ D, aleshinDirReachIn n k u₀ v).card ≤
      ∑ k ∈ Finset.range (D + 1), 3 ^ k := by
  classical
  let R : ℕ → Finset (WordVec n) :=
    fun k ↦ Finset.univ.filter fun v ↦ aleshinDirReachIn n k u₀ v
  have hRk : ∀ k : ℕ, (R k).card ≤ 3 ^ k := by
    intro k
    induction k with
    | zero =>
      have hsub : R 0 ⊆ {u₀} := by
        intro v hv
        dsimp [R] at hv
        rw [Finset.mem_filter] at hv
        rw [Finset.mem_singleton]
        exact hv.2.symm
      exact le_trans (Finset.card_le_card hsub) (by simp)
    | succ k ihk =>
      have hsub : R (k + 1) ⊆
          (R k).biUnion fun w ↦
            {aleshinLevelPerm n .a w, aleshinLevelPerm n .b w, aleshinLevelPerm n .c w} := by
        intro v hv
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hex : ∀ (m : ℕ) (a b : WordVec n),
            aleshinDirReachIn n (m + 1) a b →
              ∃ w : WordVec n, aleshinDirReachIn n m a w ∧ aleshinDirStep n w b := by
          intro m
          induction m with
          | zero =>
            rintro a b ⟨w, hw1, hw2⟩
            rw [aleshinDirReachIn] at hw2
            subst hw2
            exact ⟨a, rfl, hw1⟩
          | succ m ihm =>
            rintro a b ⟨x, hax, hxb⟩
            obtain ⟨w, hxw, hwb⟩ := ihm x b hxb
            exact ⟨w, ⟨x, hax, hxw⟩, hwb⟩
        obtain ⟨w, hwk, s, rfl⟩ := hex k u₀ v hv
        refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwk⟩, ?_⟩
        cases s <;> simp
      calc
        (R (k + 1)).card ≤ ∑ w ∈ R k,
            ({aleshinLevelPerm n .a w, aleshinLevelPerm n .b w,
              aleshinLevelPerm n .c w} : Finset (WordVec n)).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ R k, 3 := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
          refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
          simp
        _ = 3 * (R k).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 ihk
        _ = 3 ^ (k + 1) := by rw [pow_succ']
  have hsub : (Finset.univ.filter fun v : WordVec n ↦ ∃ k ≤ D, aleshinDirReachIn n k u₀ v) ⊆
      (Finset.range (D + 1)).biUnion R := by
    intro v hv
    obtain ⟨k, hk, hreach⟩ := (Finset.mem_filter.mp hv).2
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩⟩
  calc
    (Finset.univ.filter fun v : WordVec n ↦ ∃ k ≤ D, aleshinDirReachIn n k u₀ v).card
        ≤ ∑ k ∈ Finset.range (D + 1), (R k).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (D + 1), 3 ^ k := Finset.sum_le_sum fun k _ ↦ hRk k

/-- Corollary `\ref{cor:diameterorder}` (`\eqref{eq:directedlower}`):
under `BellaterraRamanujanBound`, for every $n \ge 1$,
$\log_3(2^{n+1} + 1) - 1 \le \mathrm{diam}_{\mathrm{dir}}(A_n) \le 12n$. -/
theorem aleshinDirDiam_lower_bound (hBell : BellaterraRamanujanBound) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 3 ((2 : ℝ) ^ (n + 1) + 1) - 1 ≤ (aleshinDirDiam n : ℝ) ∧
      aleshinDirDiam n ≤ 12 * n := by
  classical
  refine ⟨?_, aleshinDirDiam_le hBell hn⟩
  let u₀ : WordVec n := List.Vector.replicate n 0
  let D : ℕ := aleshinDirDiam n
  have hex_all : ∀ v : WordVec n, ∃ k ≤ D, aleshinDirReachIn n k u₀ v := by
    intro v
    have hdist_le : aleshinDirDist n u₀ v ≤ D :=
      Finset.le_sup (f := fun p : WordVec n × WordVec n ↦ aleshinDirDist n p.1 p.2)
        (Finset.mem_univ (u₀, v))
    have hnonempty : { k : ℕ | aleshinDirReachIn n k u₀ v }.Nonempty :=
      ⟨12 * n, aleshinDirReachIn_twelve_mul hBell hn u₀ v⟩
    exact ⟨aleshinDirDist n u₀ v, hdist_le, Nat.sInf_mem hnonempty⟩
  have hall_ball :
      (Finset.univ.filter fun v : WordVec n ↦ ∃ k ≤ D, aleshinDirReachIn n k u₀ v).card =
        Fintype.card (WordVec n) := by
    congr 1; ext v; simp [hex_all v]
  have hball := card_directed_ball_le n u₀ D
  have hcard : Fintype.card (WordVec n) = 2 ^ n := by simp [WordVec_def]
  rw [hall_ball, hcard] at hball
  have hgeom_mul : 2 * ∑ k ∈ Finset.range (D + 1), 3 ^ k + 1 = 3 ^ (D + 1) := by
    induction (D + 1) with
    | zero => simp
    | succ d ihd =>
      rw [Finset.sum_range_succ, mul_add, pow_succ']
      omega
  have h2 := Nat.mul_le_mul_left 2 hball
  have hpow_nat : 2 ^ (n + 1) + 1 ≤ 3 ^ (D + 1) := by
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
    omega
  have hpow_real : (2 : ℝ) ^ (n + 1) + 1 ≤ (3 : ℝ) ^ (((D + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow_nat
  have hpos_arg : 0 < (2 : ℝ) ^ (n + 1) + 1 := by
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n + 1)]
  have hlog : Real.logb 3 ((2 : ℝ) ^ (n + 1) + 1) ≤ (D : ℝ) + 1 := by
    have h1 := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 3) hpos_arg).mpr hpow_real
    push_cast at h1
    exact h1
  linarith

/-- Corollary `\ref{cor:diameterorder}` ($\Theta(n)$ asymptotic growth, line 938):
under `BellaterraRamanujanBound`, the diameter sequences $\mathrm{diam}(B_n)$,
$\mathrm{diam}(A_n)$, and $\mathrm{diam}_{\mathrm{dir}}(A_n)$ each grow linearly in $n$
(bounded above and below by positive constant multiples of $n$ for all $n \ge 4$). -/
theorem diameters_theta_n (hBell : BellaterraRamanujanBound) :
    ∃ (cB cA cD : ℝ), 0 < cB ∧ 0 < cA ∧ 0 < cD ∧
      ∀ n : ℕ, 4 ≤ n →
        (cB * n ≤ ((bellaterraGraph n).diam : ℝ) ∧ ((bellaterraGraph n).diam : ℝ) ≤ 3 * n) ∧
        (cA * n ≤ ((aleshinGraph n).diam : ℝ) ∧ ((aleshinGraph n).diam : ℝ) ≤ 3 * n) ∧
        (cD * n ≤ (aleshinDirDiam n : ℝ) ∧ (aleshinDirDiam n : ℝ) ≤ 12 * n) := by
  refine ⟨1 / 3, 1 / 7, 1 / 4, by norm_num, by norm_num, by norm_num, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hupper_n : (2 * n + 2 : ℝ) ≤ 3 * (n : ℝ) := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨hlow, _⟩ := bellaterraGraph_diam_lower_bound hBell hn1
    have hpow : (2 : ℝ) ^ ((n - 2 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ n + 2) / 3 := by
      rw [Real.rpow_natCast]
      have h2n : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
        calc
          (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2 + 2) := by rw [Nat.sub_add_cancel hn2]
          _ = 4 * (2 : ℝ) ^ (n - 2) := by rw [pow_add]; ring
      have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (n - 2) := by positivity
      linarith
    have hpos_arg : 0 < ((2 : ℝ) ^ n + 2) / 3 := by
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
    have hlog : ((n - 2 : ℕ) : ℝ) ≤ Real.logb 2 (((2 : ℝ) ^ n + 2) / 3) :=
      (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos_arg).mpr hpow
    have hlin : (1 / 3 : ℝ) * (n : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn2]
      norm_num
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith
  · have hup := bellaterraGraph_diam_le hBell hn1
    have hup_r : ((bellaterraGraph n).diam : ℝ) ≤ 2 * (n : ℝ) + 2 := by exact_mod_cast hup
    linarith
  · obtain ⟨hlow, _⟩ := aleshinGraph_diam_lower_bound hBell hn1
    let m : ℕ := n / 4
    have hm_mul : 3 * m + 2 ≤ n + 1 := by omega
    have hm_upper : n ≤ 7 * m := by omega
    have h58 : (5 : ℕ) ^ m ≤ 8 ^ m := Nat.pow_le_pow_left (by norm_num) m
    have h82 : 8 ^ m = 2 ^ (3 * m) := by
      calc
        8 ^ m = (2 ^ 3) ^ m := by norm_num
        _ = 2 ^ (3 * m) := by rw [← pow_mul]
    have h2n : 2 ^ (3 * m + 2) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) hm_mul
    have hpow : (5 : ℝ) ^ (m : ℝ) ≤ ((2 : ℝ) ^ (n + 1) + 1) / 3 := by
      rw [Real.rpow_natCast]
      have hcast : 4 * (5 : ℝ) ^ m ≤ (2 : ℝ) ^ (n + 1) := by
        have hnat : 4 * 5 ^ m ≤ 2 ^ (n + 1) := by
          calc
            4 * 5 ^ m ≤ 4 * 8 ^ m := Nat.mul_le_mul_left 4 h58
            _ = 2 ^ (3 * m + 2) := by rw [h82, pow_add]; ring
            _ ≤ 2 ^ (n + 1) := h2n
        exact_mod_cast hnat
      have hnonneg : (0 : ℝ) ≤ (5 : ℝ) ^ m := by positivity
      linarith
    have hpos_arg : 0 < ((2 : ℝ) ^ (n + 1) + 1) / 3 := by
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n + 1)]
    have hlog : (m : ℝ) ≤ Real.logb 5 (((2 : ℝ) ^ (n + 1) + 1) / 3) :=
      (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 5) hpos_arg).mpr hpow
    have hlin : (1 / 7 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
      have : (n : ℝ) ≤ 7 * (m : ℝ) := by exact_mod_cast hm_upper
      linarith
    linarith
  · have hup := aleshinGraph_diam_le hBell hn1
    have hup_r : ((aleshinGraph n).diam : ℝ) ≤ 2 * (n : ℝ) + 2 := by exact_mod_cast hup
    linarith
  · obtain ⟨hlow, _⟩ := aleshinDirDiam_lower_bound hBell hn1
    let k : ℕ := (n + 1) / 2
    have hk_mul : 2 * k ≤ n + 1 := Nat.mul_div_le (n + 1) 2
    have hk_upper : n + 4 ≤ 4 * k := by omega
    have h34 : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have h42 : 4 ^ k = 2 ^ (2 * k) := by
      calc
        4 ^ k = (2 ^ 2) ^ k := by norm_num
        _ = 2 ^ (2 * k) := by rw [← pow_mul]
    have h2n : 2 ^ (2 * k) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) hk_mul
    have hpow : (3 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ (n + 1) + 1 := by
      rw [Real.rpow_natCast]
      have hcast : (3 : ℝ) ^ k ≤ (2 : ℝ) ^ (n + 1) := by
        exact_mod_cast le_trans h34 (h42 ▸ h2n)
      linarith
    have hpos_arg : 0 < (2 : ℝ) ^ (n + 1) + 1 := by
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) (n + 1)]
    have hlog : (k : ℝ) ≤ Real.logb 3 ((2 : ℝ) ^ (n + 1) + 1) :=
      (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 3) hpos_arg).mpr hpow
    have hlin : (1 / 4 : ℝ) * (n : ℝ) ≤ (k : ℝ) - 1 := by
      have : (n : ℝ) + 4 ≤ 4 * (k : ℝ) := by exact_mod_cast hk_upper
      linarith
    linarith
  · have hup := aleshinDirDiam_le hBell hn1
    exact_mod_cast hup

end DiameterLowerBounds

end Papers.arxiv_2610_30662
