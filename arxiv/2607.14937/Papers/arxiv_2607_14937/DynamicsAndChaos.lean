module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Jürgen Hemmer, Florian Plaswig,
   Daniel Durstewitz, "A Minimal Interpretable Architecture for Zero-Shot Reconstruction of
   Dynamical Systems", arXiv:2607.14937 (v1), https://arxiv.org/abs/2607.14937. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14937.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Long-Term Dynamics, Boundedness, Chaos, and Continuous-Time Limit

Formalizes the dynamical analysis of the one-parameter self-consistent DynaBase map $f_\alpha$
from `arXiv:2607.14937v1` under standard Lean axioms:

- **Context-parroting regime ($\alpha = 0$, Theorem 3)**: Every trajectory enters the finite
  successor context set $\{\bm{c}_2, \dots, \bm{c}_{T_C}\}$ after one step, acts as a shift
  on injective contexts, settles onto a periodic cycle in at most $T_C - 1$ steps, has zero
  Fréchet derivative on strict Voronoi interiors, and has maximal Jacobian-norm Lyapunov exponent
  $\lambda_{\max} = -\infty < 0$.
- **Boundedness & chaotic regime (Theorem 4)**: Sharp sufficient conditions for non-increasing
  context distance and boundedness for $\alpha \in [0, 1]$ (requiring the terminal point
  $\bm{c}_{T_C}$ to lie in the prefix lookup set $\{\bm{c}_1, \dots, \bm{c}_{T_C - 1}\}$),
  unconditional orbit boundedness for $\alpha \in [0, 1)$ without endpoint assumptions,
  compiling counterexamples at $\alpha = 1$ and $\alpha = 1/2$ when $\bm{c}_{T_C}$ is omitted
  from the prefix lookup set, and bounded chaotic dynamics at $\alpha = 2 > 1$ for
  $\bm{C} = (-1, 1, -1)$ conjugate to the circle doubling map with Lyapunov exponent $\log 2 > 0$.
- **Exact continuous-time ODE analogue**: Piece-wise affine ODE flow matching $f_\alpha$ at
  discrete step $h > 0$ for all $\alpha > 0$, continuous extension
  $\log \alpha / (1 - \alpha) \to -1$ as $\alpha \to 1$, and non-existence of real exponential rates
  for $\alpha \le 0$.

## Main declarations

- `Papers.«arxiv-2607.14937».strictVoronoiInterior`,
  `Papers.«arxiv-2607.14937».hasFDerivAt_selfConsistentDynaBase_zero`,
  `Papers.«arxiv-2607.14937».thm_chaos_terminal_cycle`,
  `Papers.«arxiv-2607.14937».thm_chaos_lyapunov_neg`.
- `Papers.«arxiv-2607.14937».contextDist`,
  `Papers.«arxiv-2607.14937».thm_boundedness_dist_step`,
  `Papers.«arxiv-2607.14937».thm_boundedness_sufficient`,
  `Papers.«arxiv-2607.14937».thm_boundedness_strict_lt_one`.
- `Papers.«arxiv-2607.14937».erratum_thm4_unbounded_at_one`,
  `Papers.«arxiv-2607.14937».erratum_thm4_dist_increase_lt_one`.
- `Papers.«arxiv-2607.14937».sawtoothContext`,
  `Papers.«arxiv-2607.14937».sawtooth_orbit_bounded`,
  `Papers.«arxiv-2607.14937».sawtooth_conjugate_doubling`,
  `Papers.«arxiv-2607.14937».sawtooth_lyapunov_eq_log_two`.
- `Papers.«arxiv-2607.14937».continuousTimeFlow`,
  `Papers.«arxiv-2607.14937».thm_continuousTime_hasDerivAt`,
  `Papers.«arxiv-2607.14937».thm_continuousTime_steps_discrete`,
  `Papers.«arxiv-2607.14937».thm_continuousTime_limit_at_one`,
  `Papers.«arxiv-2607.14937».thm_continuousTime_nonexistence_nonpos`.
-/

public section

namespace Papers.arxiv_2607_14937

open scoped BigOperators

private theorem selfConsistentDynaBase_apply {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    selfConsistentDynaBase C hT α z =
      α • (z - C (ctxIdx0 hT (nnIndex C hT z))) + C (ctxIdx1 hT (nnIndex C hT z)) := by
  have h1 := selfConsistentDynaBase_eq_dynaBase C hT α z
  have h2 := dynaBase_reparam C hT α (-α) z
  have h3 : selfConsistentDynaBase C hT α z - C (ctxIdx1 hT (nnIndex C hT z)) =
      α • (z - C (ctxIdx1 hT (nnIndex C hT z))) +
        (-α) • (C (ctxIdx0 hT (nnIndex C hT z)) - C (ctxIdx1 hT (nnIndex C hT z))) := by
    rw [h1, h2]
  calc
    selfConsistentDynaBase C hT α z
        = (selfConsistentDynaBase C hT α z - C (ctxIdx1 hT (nnIndex C hT z))) +
            C (ctxIdx1 hT (nnIndex C hT z)) := by abel
    _ = α • (z - C (ctxIdx1 hT (nnIndex C hT z))) +
          (-α) • (C (ctxIdx0 hT (nnIndex C hT z)) - C (ctxIdx1 hT (nnIndex C hT z))) +
          C (ctxIdx1 hT (nnIndex C hT z)) := by rw [h3]
    _ = α • (z - C (ctxIdx0 hT (nnIndex C hT z))) + C (ctxIdx1 hT (nnIndex C hT z)) := by
          module

/-! ### Theorem 3: Long-Term Dynamics for $\alpha = 0$ -/

/-- At $\alpha = 0$, every output of $f_0$ lies in the successor context range
$\{\bm{c}_2, \dots, \bm{c}_{T_C}\}$. -/
theorem selfConsistentDynaBase_zero_mem_range {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z : EuclideanSpace ℝ (Fin N)) :
    selfConsistentDynaBase C hT 0 z ∈
      Set.range (fun s : Fin (T_C - 1) ↦ C (ctxIdx1 hT s)) :=
  ⟨nnIndex C hT z, (selfConsistentDynaBase_zero C hT z).symm⟩

/-- On injective context sequences, $f_0$ shifts each prefix context point $\bm{c}_s$
($s < T_C - 1$) to its successor $\bm{c}_{s+1}$. -/
theorem selfConsistentDynaBase_zero_context_shift {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (hC : Function.Injective C) (s : Fin (T_C - 1)) :
    selfConsistentDynaBase C hT 0 (C (ctxIdx0 hT s)) = C (ctxIdx1 hT s) := by
  refine selfConsistentDynaBase_context C hT 0 s fun r hr h ↦ ?_
  have hidx : ctxIdx0 hT r = ctxIdx0 hT s := hC h
  have hval : r.1 = s.1 := congrArg (fun idx : Fin T_C ↦ idx.1) hidx
  exact hr.ne (Fin.ext hval)

/-- Every orbit of $f_0$ enters a periodic cycle contained in the context sequence after at most
$T_C - 1$ steps. -/
theorem thm_chaos_terminal_cycle {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ t₀ ≤ T_C - 1, ∃ p, 1 ≤ p ∧ p ≤ T_C - 1 ∧
      ∀ t ≥ t₀,
        dynaBaseOrbit (selfConsistentDynaBase C hT 0) z₀ (t + p) =
          dynaBaseOrbit (selfConsistentDynaBase C hT 0) z₀ t ∧
        ∃ i : Fin T_C, dynaBaseOrbit (selfConsistentDynaBase C hT 0) z₀ t = C i := by
  let f₀ := selfConsistentDynaBase C hT 0
  let sSeq : Fin T_C → Fin (T_C - 1) :=
    fun m ↦ nnIndex C hT (dynaBaseOrbit f₀ z₀ m.1)
  have hcard : Fintype.card (Fin (T_C - 1)) < Fintype.card (Fin T_C) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨a, b, hab, hsab⟩ := Fintype.exists_ne_map_eq_of_card_lt sSeq hcard
  have hcol : ∀ u v : Fin T_C, u < v → sSeq u = sSeq v →
      ∃ t₀ ≤ T_C - 1, ∃ p, 1 ≤ p ∧ p ≤ T_C - 1 ∧
        ∀ t ≥ t₀,
          dynaBaseOrbit f₀ z₀ (t + p) = dynaBaseOrbit f₀ z₀ t ∧
          ∃ i : Fin T_C, dynaBaseOrbit f₀ z₀ t = C i := by
    intro u v huv hsuv
    refine ⟨u.1 + 1, by omega, v.1 - u.1, by omega, by omega, ?_⟩
    have hmatch : dynaBaseOrbit f₀ z₀ (u.1 + 1 + (v.1 - u.1)) =
        dynaBaseOrbit f₀ z₀ (u.1 + 1) := by
      have hidx : u.1 + 1 + (v.1 - u.1) = v.1 + 1 := by omega
      rw [hidx, dynaBaseOrbit_succ, dynaBaseOrbit_succ]
      dsimp only [f₀]
      rw [selfConsistentDynaBase_zero, selfConsistentDynaBase_zero]
      exact congrArg (fun r ↦ C (ctxIdx1 hT r)) hsuv.symm
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    refine ⟨?_, ?_⟩
    · induction k with
      | zero => simpa using hmatch
      | succ k ih =>
        have h1 : u.1 + 1 + (k + 1) + (v.1 - u.1) =
            (u.1 + 1 + k + (v.1 - u.1)) + 1 := by omega
        have h2 : u.1 + 1 + (k + 1) = (u.1 + 1 + k) + 1 := by omega
        rw [h1, h2, dynaBaseOrbit_succ, dynaBaseOrbit_succ, ih]
    · rw [show u.1 + 1 + k = (u.1 + k) + 1 by omega, dynaBaseOrbit_succ]
      dsimp only [f₀]
      rw [selfConsistentDynaBase_zero]
      exact ⟨ctxIdx1 hT (nnIndex C hT (dynaBaseOrbit f₀ z₀ (u.1 + k))), rfl⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hcol a b hlt hsab
  · exact hcol b a hgt hsab.symm

/-- Strict interior of Voronoi cell $s$: points strictly closer to $\bm{c}_s$ than to any other
prefix context point $\bm{c}_r$ ($r \neq s$). -/
def strictVoronoiInterior {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (s : Fin (T_C - 1)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {z | ∀ r : Fin (T_C - 1), r ≠ s →
    ‖C (ctxIdx0 hT s) - z‖ < ‖C (ctxIdx0 hT r) - z‖}

/-- Every strict Voronoi interior is open in $\mathbb{R}^N$. -/
theorem isOpen_strictVoronoiInterior {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C) (s : Fin (T_C - 1)) :
    IsOpen (strictVoronoiInterior C hT s) := by
  have heq : strictVoronoiInterior C hT s =
      ⋂ (r : Fin (T_C - 1)) (_ : r ≠ s),
        {z | ‖C (ctxIdx0 hT s) - z‖ < ‖C (ctxIdx0 hT r) - z‖} := by
    ext z
    simp [strictVoronoiInterior]
  rw [heq]
  refine isOpen_iInter_of_finite fun r ↦ isOpen_iInter_of_finite fun _ ↦ ?_
  exact isOpen_lt (continuous_const.sub continuous_id).norm
    (continuous_const.sub continuous_id).norm

/-- Every strict Voronoi interior is contained in the corresponding Voronoi cell. -/
theorem strictVoronoiInterior_subset_voronoiCell {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C) (s : Fin (T_C - 1)) :
    strictVoronoiInterior C hT s ⊆ voronoiCell C hT s := by
  intro z hz
  rw [mem_voronoiCell_iff, nnIndex_eq_iff]
  refine ⟨fun r ↦ ?_, fun r hr ↦ ?_⟩
  · by_cases hrs : r = s
    · subst hrs; exact le_rfl
    · exact (hz r hrs).le
  · by_contra hlt
    exact (hz r (ne_of_lt (not_le.mp hlt))).ne hr.symm

/-- On the strict interior of Voronoi cell $s$, $f_\alpha$ is locally affine
$\bm{z} \mapsto \alpha(\bm{z} - \bm{c}_s) + \bm{c}_{s+1}$ and hence has Fréchet derivative
$\alpha\,\mathrm{id}$ (Section 4.3). -/
theorem hasFDerivAt_selfConsistentDynaBase {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C) (α : ℝ) (s : Fin (T_C - 1))
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ strictVoronoiInterior C hT s) :
    HasFDerivAt (selfConsistentDynaBase C hT α)
      (α • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) z := by
  have hev : selfConsistentDynaBase C hT α =ᶠ[nhds z]
      fun y ↦ α • y + (C (ctxIdx1 hT s) - α • C (ctxIdx0 hT s)) := by
    filter_upwards [(isOpen_strictVoronoiInterior C hT s).mem_nhds hz] with y hy
    have hcell : nnIndex C hT y = s :=
      (mem_voronoiCell_iff C hT s y).mp (strictVoronoiInterior_subset_voronoiCell C hT s hy)
    rw [selfConsistentDynaBase_def, hcell, smul_sub]
    abel
  have hdf : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) ↦
        α • y + (C (ctxIdx1 hT s) - α • C (ctxIdx0 hT s)))
      (α • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) z :=
    ((hasFDerivAt_id z).const_smul α).add_const _
  exact hdf.congr_of_eventuallyEq hev

/-- On the strict interior of Voronoi cell $s$, $f_0$ is locally constant equal to $\bm{c}_{s+1}$
and hence has Fréchet derivative $0$. -/
theorem hasFDerivAt_selfConsistentDynaBase_zero {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C) (s : Fin (T_C - 1))
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ strictVoronoiInterior C hT s) :
    HasFDerivAt (selfConsistentDynaBase C hT 0)
      (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) z := by
  simpa using hasFDerivAt_selfConsistentDynaBase C hT 0 s hz

/-- Logarithmic operator norm $\log \|L\| \in \mathrm{WithBot}\,\mathbb{R}$, taking the value
$\bot = -\infty$ when $L = 0$. -/
noncomputable def logOperatorNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) : WithBot ℝ :=
  if ‖L‖ = 0 then ⊥ else (Real.log ‖L‖ : WithBot ℝ)

/-- Finite-time Jacobian-norm Lyapunov average
$\frac{1}{T} \sum_{k=0}^{T-1} \log \|Df(\bm{z}_k)\| \in \mathrm{WithBot}\,\mathbb{R}$ along
an orbit initialized at $\bm{z}_0$. -/
noncomputable def finiteTimeLyapunov {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (z₀ : EuclideanSpace ℝ (Fin N)) (T : ℕ) : WithBot ℝ :=
  if T = 0 then 0
  else WithBot.map (fun x : ℝ ↦ (T : ℝ)⁻¹ * x)
    (∑ k ∈ Finset.range T, logOperatorNorm (fderiv ℝ f (dynaBaseOrbit f z₀ k)))

private theorem finset_sum_bot (T : ℕ) (hT : 1 ≤ T) :
    ∑ _k ∈ Finset.range T, (⊥ : WithBot ℝ) = ⊥ := by
  obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  clear hT
  induction T' with
  | zero => simp
  | succ T' ih =>
    rw [Finset.sum_range_succ, ih]
    rfl

/-- For $\alpha = 0$, on every orbit staying in the union of strict Voronoi interiors, the
finite-time and asymptotic maximal Jacobian-norm Lyapunov exponents equal $\bot = -\infty < 0$. -/
theorem thm_chaos_lyapunov_neg {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (z₀ : EuclideanSpace ℝ (Fin N))
    (hint : ∀ k : ℕ, ∃ s : Fin (T_C - 1),
      dynaBaseOrbit (selfConsistentDynaBase C hT 0) z₀ k ∈ strictVoronoiInterior C hT s) :
    (∀ T : ℕ, 1 ≤ T →
      finiteTimeLyapunov (selfConsistentDynaBase C hT 0) z₀ T = ⊥) ∧
    (⊥ : WithBot ℝ) < (0 : WithBot ℝ) := by
  refine ⟨fun T hT1 ↦ ?_, WithBot.bot_lt_coe 0⟩
  simp only [finiteTimeLyapunov, Nat.ne_of_gt hT1, ↓reduceIte]
  have hterm : ∀ k ∈ Finset.range T,
      logOperatorNorm (fderiv ℝ (selfConsistentDynaBase C hT 0)
        (dynaBaseOrbit (selfConsistentDynaBase C hT 0) z₀ k)) = ⊥ := by
    intro k _
    obtain ⟨s, hs⟩ := hint k
    have hdf := (hasFDerivAt_selfConsistentDynaBase_zero C hT s hs).fderiv
    simp [logOperatorNorm, hdf]
  rw [Finset.sum_congr rfl hterm, finset_sum_bot T hT1]
  rfl

/-! ### Theorem 4: Boundedness, Sharp Sufficiency, and Chaotic Regime -/

/-- Minimum Euclidean distance $d_{\bm{C}}(\bm{z}) = \min_{0 \le i < T_C} \|\bm{c}_i - \bm{z}\|_2$
from a state $\bm{z} \in \mathbb{R}^N$ to the full context sequence $\bm{C}_{0:T_C-1}$. -/
noncomputable def contextDist {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  let _ : Nonempty (Fin T_C) := ⟨⟨0, by omega⟩⟩
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin T_C ↦ ‖C i - z‖)

private theorem contextDist_le {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (z : EuclideanSpace ℝ (Fin N)) (i : Fin T_C) :
    contextDist C hT z ≤ ‖C i - z‖ := by
  let _ : Nonempty (Fin T_C) := ⟨⟨0, by omega⟩⟩
  exact Finset.inf'_le (fun j : Fin T_C ↦ ‖C j - z‖) (Finset.mem_univ i)

private theorem le_contextDist {N T_C : ℕ} (C : Fin T_C → EuclideanSpace ℝ (Fin N))
    (hT : 2 ≤ T_C) (z : EuclideanSpace ℝ (Fin N)) {r : ℝ}
    (hr : ∀ i : Fin T_C, r ≤ ‖C i - z‖) :
    r ≤ contextDist C hT z := by
  let _ : Nonempty (Fin T_C) := ⟨⟨0, by omega⟩⟩
  exact Finset.le_inf' Finset.univ_nonempty (fun j : Fin T_C ↦ ‖C j - z‖) fun j _ ↦ hr j

/-- Sharp one-step distance inequality: whenever the terminal context point $\bm{c}_{T_C - 1}$
also appears among the prefix lookup points $\{\bm{c}_0, \dots, \bm{c}_{T_C - 2}\}$,
$d_{\bm{C}}(\bm{z}) = \|\bm{z} - \bm{c}_{\tau(\bm{z})}\|_2$ and
$d_{\bm{C}}(f_\alpha(\bm{z})) \le |\alpha|\, d_{\bm{C}}(\bm{z})$. -/
theorem thm_boundedness_dist_step {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (hend : ∃ s₀ : Fin (T_C - 1), C (ctxIdx0 hT s₀) = C ⟨T_C - 1, by omega⟩) :
    (∀ z, contextDist C hT z = ‖z - C (ctxIdx0 hT (nnIndex C hT z))‖) ∧
    (∀ α z, contextDist C hT (selfConsistentDynaBase C hT α z) ≤ |α| * contextDist C hT z) := by
  have hdist : ∀ z, contextDist C hT z = ‖z - C (ctxIdx0 hT (nnIndex C hT z))‖ := by
    intro z
    apply le_antisymm
    · rw [norm_sub_rev]
      exact contextDist_le C hT z (ctxIdx0 hT (nnIndex C hT z))
    · refine le_contextDist C hT z fun i ↦ ?_
      rw [norm_sub_rev]
      by_cases hi : i.1 < T_C - 1
      · have hi0 : ctxIdx0 hT ⟨i.1, hi⟩ = i := Fin.ext rfl
        rw [← hi0]
        exact nnIndex_le C hT z ⟨i.1, hi⟩
      · obtain ⟨s₀, hs₀⟩ := hend
        have hilast : i = ⟨T_C - 1, by omega⟩ :=
          Fin.ext (show i.1 = T_C - 1 by have := i.2; omega)
        rw [hilast, ← hs₀]
        exact nnIndex_le C hT z s₀
  refine ⟨hdist, fun α z ↦ ?_⟩
  let s := nnIndex C hT z
  calc
    contextDist C hT (selfConsistentDynaBase C hT α z)
        ≤ ‖C (ctxIdx1 hT s) - selfConsistentDynaBase C hT α z‖ :=
          contextDist_le C hT _ (ctxIdx1 hT s)
    _ = ‖-(α • (z - C (ctxIdx0 hT s)))‖ := by
          congr 1
          rw [selfConsistentDynaBase_apply]
          abel
    _ = |α| * ‖z - C (ctxIdx0 hT s)‖ := by
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
    _ = |α| * contextDist C hT z := by
          rw [hdist z]

/-- Sharp repaired sufficiency theorem for $\alpha \in [0, 1]$: when $\bm{c}_{T_C - 1}$ appears
among $\{\bm{c}_0, \dots, \bm{c}_{T_C - 2}\}$, context distances are non-increasing and every
orbit satisfies $\|\bm{z}_t\|_2 \le \max_{s < T_C - 1} \|\bm{c}_s\|_2 + d_{\bm{C}}(\bm{z}_0)$. -/
theorem thm_boundedness_sufficient {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (hend : ∃ s₀ : Fin (T_C - 1), C (ctxIdx0 hT s₀) = C ⟨T_C - 1, by omega⟩)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∀ z₀ t,
      contextDist C hT (dynaBaseOrbit (selfConsistentDynaBase C hT α) z₀ (t + 1)) ≤
        contextDist C hT (dynaBaseOrbit (selfConsistentDynaBase C hT α) z₀ t)) ∧
    (∀ z₀ t,
      let _ : Nonempty (Fin (T_C - 1)) := ⟨⟨0, by omega⟩⟩
      ‖dynaBaseOrbit (selfConsistentDynaBase C hT α) z₀ t‖ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun s : Fin (T_C - 1) ↦ ‖C (ctxIdx0 hT s)‖) +
          contextDist C hT z₀) := by
  obtain ⟨hdist, hstep⟩ := thm_boundedness_dist_step C hT hend
  have habs : |α| ≤ 1 := abs_le.mpr ⟨by linarith [hα.1], hα.2⟩
  have hnonneg : ∀ z, 0 ≤ contextDist C hT z := fun z ↦ by
    rw [hdist z]
    exact norm_nonneg _
  have hmono : ∀ z₀ t,
      contextDist C hT (dynaBaseOrbit (selfConsistentDynaBase C hT α) z₀ (t + 1)) ≤
        contextDist C hT (dynaBaseOrbit (selfConsistentDynaBase C hT α) z₀ t) := by
    intro z₀ t
    rw [dynaBaseOrbit_succ]
    calc
      contextDist C hT (selfConsistentDynaBase C hT α (dynaBaseOrbit _ z₀ t))
          ≤ |α| * contextDist C hT (dynaBaseOrbit _ z₀ t) := hstep α _
      _ ≤ 1 * contextDist C hT (dynaBaseOrbit _ z₀ t) :=
          mul_le_mul_of_nonneg_right habs (hnonneg _)
      _ = contextDist C hT (dynaBaseOrbit _ z₀ t) := one_mul _
  refine ⟨hmono, fun z₀ t ↦ ?_⟩
  let _ : Nonempty (Fin (T_C - 1)) := ⟨⟨0, by omega⟩⟩
  have hdle : contextDist C hT (dynaBaseOrbit (selfConsistentDynaBase C hT α) z₀ t) ≤
      contextDist C hT z₀ := by
    induction t with
    | zero => simp
    | succ t ih => exact (hmono z₀ t).trans ih
  let zt := dynaBaseOrbit (selfConsistentDynaBase C hT α) z₀ t
  let s := nnIndex C hT zt
  calc
    ‖zt‖ = ‖C (ctxIdx0 hT s) + (zt - C (ctxIdx0 hT s))‖ := by
      congr 1; abel
    _ ≤ ‖C (ctxIdx0 hT s)‖ + ‖zt - C (ctxIdx0 hT s)‖ := norm_add_le _ _
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (T_C - 1) ↦ ‖C (ctxIdx0 hT r)‖) +
          contextDist C hT z₀ := by
      refine add_le_add ?_ ?_
      · exact Finset.le_sup' (fun r : Fin (T_C - 1) ↦ ‖C (ctxIdx0 hT r)‖) (Finset.mem_univ s)
      · rw [← hdist zt]
        exact hdle

/-- Unconditional orbit boundedness for $\alpha \in [0, 1)$: even without any assumption on the
terminal context point $\bm{c}_{T_C - 1}$, every orbit of $f_\alpha$ remains bounded. -/
theorem thm_boundedness_strict_lt_one {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (z₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ B, ∀ t, ‖dynaBaseOrbit (selfConsistentDynaBase C hT α) z₀ t‖ ≤ B := by
  let _ : Nonempty (Fin (T_C - 1)) := ⟨⟨0, by omega⟩⟩
  let M₀ := Finset.univ.sup' Finset.univ_nonempty (fun s : Fin (T_C - 1) ↦ ‖C (ctxIdx0 hT s)‖)
  let M₁ := Finset.univ.sup' Finset.univ_nonempty (fun s : Fin (T_C - 1) ↦ ‖C (ctxIdx1 hT s)‖)
  let K := α * M₀ + M₁
  let B := max ‖z₀‖ (K / (1 - α))
  refine ⟨B, fun t ↦ ?_⟩
  induction t with
  | zero =>
    rw [dynaBaseOrbit_zero]
    exact le_max_left _ _
  | succ t ih =>
    rw [dynaBaseOrbit_succ]
    let zt := dynaBaseOrbit (selfConsistentDynaBase C hT α) z₀ t
    let s := nnIndex C hT zt
    have h0 : ‖C (ctxIdx0 hT s)‖ ≤ M₀ :=
      Finset.le_sup' (fun r : Fin (T_C - 1) ↦ ‖C (ctxIdx0 hT r)‖) (Finset.mem_univ s)
    have h1 : ‖C (ctxIdx1 hT s)‖ ≤ M₁ :=
      Finset.le_sup' (fun r : Fin (T_C - 1) ↦ ‖C (ctxIdx1 hT r)‖) (Finset.mem_univ s)
    have h1sub : 0 < 1 - α := sub_pos.mpr hα.2
    have hKB : K ≤ (1 - α) * B := by
      calc
        K = (1 - α) * (K / (1 - α)) := (mul_div_cancel₀ K h1sub.ne').symm
        _ ≤ (1 - α) * B := mul_le_mul_of_nonneg_left (le_max_right _ _) h1sub.le
    calc
      ‖selfConsistentDynaBase C hT α zt‖
          = ‖α • zt - α • C (ctxIdx0 hT s) + C (ctxIdx1 hT s)‖ := by
            congr 1
            rw [selfConsistentDynaBase_apply, smul_sub]
      _ ≤ ‖α • zt - α • C (ctxIdx0 hT s)‖ + ‖C (ctxIdx1 hT s)‖ := norm_add_le _ _
      _ ≤ ‖α • zt‖ + ‖α • C (ctxIdx0 hT s)‖ + ‖C (ctxIdx1 hT s)‖ := by
            gcongr
            exact norm_sub_le _ _
      _ = α * ‖zt‖ + α * ‖C (ctxIdx0 hT s)‖ + ‖C (ctxIdx1 hT s)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα.1]
      _ ≤ α * B + K := by
            dsimp [K]
            nlinarith [hα.1]
      _ ≤ B := by linarith

/-! ### Counterexamples When the Terminal Context Point Is Omitted from Lookup -/

private theorem toLp2_apply (f : Fin 1 → ℝ) (i : Fin 1) :
    (WithLp.toLp 2 f) i = f i :=
  rfl

private theorem norm_lp1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Finset.sum_singleton, sq_abs]
    simp [sq]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private theorem lp1_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

private theorem fin2_nnIndex_zero (C : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 1)) :
    nnIndex C (by decide) z = ⟨0, by decide⟩ := by
  have hlt := (nnIndex C (by decide) z).2
  exact Fin.ext (by omega)

private theorem fin2_contextDist_eq (C : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 1)) :
    contextDist C (by decide) z = min ‖C 0 - z‖ ‖C 1 - z‖ := by
  apply le_antisymm
  · exact le_min (contextDist_le C (by decide) z 0) (contextDist_le C (by decide) z 1)
  · refine le_contextDist C (by decide) z fun i ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Counterexample to Theorem 4 at $\alpha = 1$: for $\bm{C} = (0, 1) \in \mathbb{R}^{1 \times 2}$
and $\bm{z}_0 = 1$, $f_1(\bm{z}) = \bm{z} + 1$ diverges linearly ($\bm{z}_t = t + 1$) and
$d_{\bm{C}}(f_1(\bm{z}_0)) = 1 > 0 = d_{\bm{C}}(\bm{z}_0)$. -/
theorem erratum_thm4_unbounded_at_one :
    let C : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ ↦ (1 : ℝ))]
    let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    (∀ t : ℕ,
      dynaBaseOrbit (selfConsistentDynaBase C (by decide) 1) z₀ t =
        WithLp.toLp 2 (fun _ ↦ (t : ℝ) + 1)) ∧
    contextDist C (by decide) z₀ <
      contextDist C (by decide) (selfConsistentDynaBase C (by decide) 1 z₀) := by
  dsimp only
  let C : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ ↦ (1 : ℝ))]
  let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hstep : ∀ z : EuclideanSpace ℝ (Fin 1),
      selfConsistentDynaBase C (by decide) 1 z = WithLp.toLp 2 (fun _ ↦ z 0 + 1) := by
    intro z
    apply lp1_ext
    have h0 : ctxIdx0 (by decide) ⟨0, by decide⟩ = (0 : Fin 2) := Fin.ext (by simp)
    have h1 : ctxIdx1 (by decide) ⟨0, by decide⟩ = (1 : Fin 2) := Fin.ext (by simp)
    rw [selfConsistentDynaBase_apply, fin2_nnIndex_zero, h0, h1]
    simp [C]
  have horb : ∀ t : ℕ,
      dynaBaseOrbit (selfConsistentDynaBase C (by decide) 1) z₀ t =
        WithLp.toLp 2 (fun _ ↦ (t : ℝ) + 1) := by
    intro t
    induction t with
    | zero => apply lp1_ext; simp [z₀]
    | succ t ih =>
      rw [dynaBaseOrbit_succ, hstep, ih]
      apply lp1_ext; simp [Nat.cast_add]
  refine ⟨horb, ?_⟩
  have hd0 : contextDist C (by decide) z₀ = 0 := by
    rw [fin2_contextDist_eq, norm_lp1_eq_abs, norm_lp1_eq_abs]; simp [C, z₀]
  have hd1 : contextDist C (by decide) (selfConsistentDynaBase C (by decide) 1 z₀) = 1 := by
    rw [hstep, fin2_contextDist_eq, norm_lp1_eq_abs, norm_lp1_eq_abs]
    simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]; norm_num
  linarith

/-- Counterexample to the distance-monotonicity claim of Theorem 4 for $\alpha = 1/2 \in [0, 1]$:
for $\bm{C} = (0, 2) \in \mathbb{R}^{1 \times 2}$ and $\bm{z}_0 = 2$,
$d_{\bm{C}}(f_{1/2}(\bm{z}_0)) = 1 > 0 = d_{\bm{C}}(\bm{z}_0)$. -/
theorem erratum_thm4_dist_increase_lt_one :
    let C : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ ↦ (2 : ℝ))]
    let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    contextDist C (by decide) z₀ <
      contextDist C (by decide) (selfConsistentDynaBase C (by decide) (1 / 2) z₀) := by
  dsimp only
  let C : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ ↦ (2 : ℝ))]
  let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
  have hf : selfConsistentDynaBase C (by decide) (1 / 2) z₀ =
      WithLp.toLp 2 (fun _ ↦ (3 : ℝ)) := by
    apply lp1_ext
    have h0 : ctxIdx0 (by decide) ⟨0, by decide⟩ = (0 : Fin 2) := Fin.ext (by simp)
    have h1 : ctxIdx1 (by decide) ⟨0, by decide⟩ = (1 : Fin 2) := Fin.ext (by simp)
    rw [selfConsistentDynaBase_apply, fin2_nnIndex_zero, h0, h1]
    simp [C, z₀]; norm_num
  have hd0 : contextDist C (by decide) z₀ = 0 := by
    rw [fin2_contextDist_eq, norm_lp1_eq_abs, norm_lp1_eq_abs]; simp [C, z₀]
  have hd1 : contextDist C (by decide) (selfConsistentDynaBase C (by decide) (1 / 2) z₀) = 1 := by
    rw [hf, fin2_contextDist_eq, norm_lp1_eq_abs, norm_lp1_eq_abs]
    simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]; norm_num
  linarith

/-! ### Non-Necessity and Chaos at $\alpha = 2 > 1$ for $\bm{C} = (-1, 1, -1)$ -/

/-- One-dimensional context sequence $\bm{C} = (-1, 1, -1) \in \mathbb{R}^{1 \times 3}$ yielding a
bounded chaotic sawtooth map at $\alpha = 2$. -/
def sawtoothContext : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
  ![WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)),
    WithLp.toLp 2 (fun _ ↦ (1 : ℝ)),
    WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))]

private theorem sawtooth_c0 :
    sawtoothContext (ctxIdx0 (by decide) ⟨0, by decide⟩) 0 = -1 :=
  rfl

private theorem sawtooth_c1 :
    sawtoothContext (ctxIdx0 (by decide) ⟨1, by decide⟩) 0 = 1 :=
  rfl

/-- For $\bm{C} = (-1, 1, -1)$, $\tau(z) = 0$ whenever $z \le 0$ (including tie-breaking at
$z = 0$). -/
theorem sawtooth_nnIndex_le_zero (z : EuclideanSpace ℝ (Fin 1)) (hz : z 0 ≤ 0) :
    nnIndex sawtoothContext (by decide) z = ⟨0, by decide⟩ := by
  rw [nnIndex_eq_iff]
  refine ⟨fun s ↦ ?_, fun s _ ↦ Fin.zero_le s⟩
  fin_cases s
  · exact le_rfl
  · rw [norm_lp1_eq_abs, norm_lp1_eq_abs, PiLp.sub_apply, PiLp.sub_apply,
      sawtooth_c0, sawtooth_c1]
    have hsq : |(-1 : ℝ) - z 0| ^ 2 ≤ |(1 : ℝ) - z 0| ^ 2 := by
      rw [sq_abs, sq_abs]
      nlinarith
    nlinarith [abs_nonneg ((-1 : ℝ) - z 0), abs_nonneg ((1 : ℝ) - z 0)]

/-- For $\bm{C} = (-1, 1, -1)$, $\tau(z) = 1$ whenever $z > 0$. -/
theorem sawtooth_nnIndex_gt_zero (z : EuclideanSpace ℝ (Fin 1)) (hz : 0 < z 0) :
    nnIndex sawtoothContext (by decide) z = ⟨1, by decide⟩ := by
  rw [nnIndex_eq_iff]
  have hlt : ‖sawtoothContext (ctxIdx0 (by decide) ⟨1, by decide⟩) - z‖ <
      ‖sawtoothContext (ctxIdx0 (by decide) ⟨0, by decide⟩) - z‖ := by
    rw [norm_lp1_eq_abs, norm_lp1_eq_abs, PiLp.sub_apply, PiLp.sub_apply,
      sawtooth_c0, sawtooth_c1]
    have hsq : |(1 : ℝ) - z 0| ^ 2 < |(-1 : ℝ) - z 0| ^ 2 := by
      rw [sq_abs, sq_abs]
      nlinarith
    nlinarith [abs_nonneg ((1 : ℝ) - z 0), abs_nonneg ((-1 : ℝ) - z 0)]
  refine ⟨fun s ↦ ?_, fun s hs ↦ ?_⟩
  · fin_cases s
    · exact hlt.le
    · exact le_rfl
  · fin_cases s
    · exact absurd hs hlt.ne'
    · exact le_rfl

/-- Explicit piecewise-affine formula $f_2(z) = 2z + 3$ for $z \le 0$ and $2z - 3$ for $z > 0$. -/
theorem sawtooth_dynaBase_two_eq (z : EuclideanSpace ℝ (Fin 1)) :
    (selfConsistentDynaBase sawtoothContext (by decide) 2 z) 0 =
      if z 0 ≤ 0 then 2 * z 0 + 3 else 2 * z 0 - 3 := by
  split_ifs with hz
  · have h0 : ctxIdx0 (by decide) ⟨0, by decide⟩ = (0 : Fin 3) := Fin.ext (by simp)
    have h1 : ctxIdx1 (by decide) ⟨0, by decide⟩ = (1 : Fin 3) := Fin.ext (by simp)
    rw [selfConsistentDynaBase_apply, sawtooth_nnIndex_le_zero z hz, h0, h1]
    simp [sawtoothContext]; ring
  · have h0 : ctxIdx0 (by decide) ⟨1, by decide⟩ = (1 : Fin 3) := Fin.ext (by simp)
    have h1 : ctxIdx1 (by decide) ⟨1, by decide⟩ = (2 : Fin 3) := Fin.ext (by simp)
    rw [selfConsistentDynaBase_apply, sawtooth_nnIndex_gt_zero z (not_le.mp hz), h0, h1]
    simp [sawtoothContext]; ring

/-- Invariance and boundedness on $[-3, 3]$ for $f_2$ with $\bm{C} = (-1, 1, -1)$ and
$\alpha = 2 > 1$. -/
theorem sawtooth_orbit_bounded (z₀ : EuclideanSpace ℝ (Fin 1))
    (hz₀ : z₀ 0 ∈ Set.Icc (-3 : ℝ) 3) (t : ℕ) :
    (dynaBaseOrbit (selfConsistentDynaBase sawtoothContext (by decide) 2) z₀ t) 0 ∈
      Set.Icc (-3 : ℝ) 3 ∧
    ‖dynaBaseOrbit (selfConsistentDynaBase sawtoothContext (by decide) 2) z₀ t‖ ≤ 3 := by
  have hmem : ∀ k : ℕ,
      (dynaBaseOrbit (selfConsistentDynaBase sawtoothContext (by decide) 2) z₀ k) 0 ∈
        Set.Icc (-3 : ℝ) 3 := by
    intro k
    induction k with
    | zero => simpa using hz₀
    | succ k ih =>
      rw [dynaBaseOrbit_succ, sawtooth_dynaBase_two_eq]
      split_ifs with hle <;> constructor <;> linarith [ih.1, ih.2]
  refine ⟨hmem t, ?_⟩
  rw [norm_lp1_eq_abs, abs_le]
  exact hmem t

/-- Affine conjugacy $\varphi(u) = (u + 3)/6$ between $f_2$ on $[-3, 3]$ and the circle doubling
map $x \mapsto \mathrm{fract}(2x)$ on $[0, 1) \setminus \{1/2\}$. -/
theorem sawtooth_conjugate_doubling {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hx2 : x ≠ 1 / 2) :
    ((selfConsistentDynaBase sawtoothContext (by decide) 2
        (WithLp.toLp 2 (fun _ ↦ 6 * x - 3))) 0 + 3) / 6 =
      Int.fract (2 * x) := by
  rw [sawtooth_dynaBase_two_eq, toLp2_apply]
  rcases lt_or_gt_of_ne hx2 with hlt | hgt
  · have hle : 6 * x - 3 ≤ 0 := by linarith
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    have hfrac : Int.fract (2 * x) = 2 * x :=
      Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith⟩
    rw [hfrac]
    ring
  · have hnle : ¬ (6 * x - 3 ≤ 0) := by linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnle)]
    have hfloor : ⌊2 * x⌋ = 1 := by
      rw [Int.floor_eq_iff]
      norm_num
      constructor <;> linarith [hx.2]
    rw [Int.fract, hfloor]
    norm_num
    ring

private theorem sawtooth_fderiv_of_ne_zero {z : EuclideanSpace ℝ (Fin 1)} (hz : z 0 ≠ 0) :
    fderiv ℝ (selfConsistentDynaBase sawtoothContext (by decide) 2) z =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  have hev : selfConsistentDynaBase sawtoothContext (by decide) 2 =ᶠ[nhds z]
      fun w : EuclideanSpace ℝ (Fin 1) ↦
        (2 : ℝ) • w +
          if z 0 ≤ 0 then WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
          else WithLp.toLp 2 (fun _ ↦ (-3 : ℝ)) := by
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 1) | w 0 < 0} :=
        isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with w hw
      apply lp1_ext
      rw [sawtooth_dynaBase_two_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hw.le h)]
      simp [ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)]
    · have hopen : IsOpen {w : EuclideanSpace ℝ (Fin 1) | 0 < w 0} :=
        isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous)
      filter_upwards [hopen.mem_nhds hgt] with w hw
      apply lp1_ext
      rw [sawtooth_dynaBase_two_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hw))]
      simp [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt)), sub_eq_add_neg]
  have hdf : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 1) ↦
        (2 : ℝ) • w +
          if z 0 ≤ 0 then WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
          else WithLp.toLp 2 (fun _ ↦ (-3 : ℝ)))
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) z :=
    ((hasFDerivAt_id z).const_smul (2 : ℝ)).add_const _
  exact (hdf.congr_of_eventuallyEq hev).fderiv

/-- Positive Lyapunov exponent $\lambda_{\max} = \log 2 > 0$ for $f_2$ with $\bm{C} = (-1, 1, -1)$
along every orbit avoiding the discontinuity $z = 0$. -/
theorem sawtooth_lyapunov_eq_log_two (z₀ : EuclideanSpace ℝ (Fin 1))
    (havoid : ∀ k : ℕ,
      dynaBaseOrbit (selfConsistentDynaBase sawtoothContext (by decide) 2) z₀ k 0 ≠ 0) :
    (∀ T : ℕ, 1 ≤ T →
      finiteTimeLyapunov (selfConsistentDynaBase sawtoothContext (by decide) 2) z₀ T =
        (Real.log 2 : WithBot ℝ)) ∧
    0 < Real.log 2 := by
  have hnorm : ‖(2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), ContinuousLinearMap.norm_id, mul_one]
  refine ⟨fun T hT1 ↦ ?_, Real.log_pos one_lt_two⟩
  simp only [finiteTimeLyapunov, Nat.ne_of_gt hT1, ↓reduceIte]
  have hterm : ∀ k ∈ Finset.range T,
      logOperatorNorm (fderiv ℝ (selfConsistentDynaBase sawtoothContext (by decide) 2)
        (dynaBaseOrbit (selfConsistentDynaBase sawtoothContext (by decide) 2) z₀ k)) =
        (Real.log 2 : WithBot ℝ) := by
    intro k _
    rw [sawtooth_fderiv_of_ne_zero (havoid k), logOperatorNorm, hnorm]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
  have hsum : (T • (Real.log 2 : WithBot ℝ)) = (((T : ℝ) * Real.log 2 : ℝ) : WithBot ℝ) := by
    rw [← WithBot.coe_nsmul, nsmul_eq_mul]
  rw [hsum, WithBot.map_coe]
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT1)
  congr 1
  field_simp [hTne]

/-! ### Continuous-Time ODE Analogue -/

/-- Exact continuous-time piecewise-affine flow $\bm{\zeta}(t)$ for $\alpha > 0$ and step $h > 0$
on Voronoi cell $s$, initialized at $\bm{\zeta}(t_0) = \bm{z}_0$, splitting $\alpha \neq 1$ and
the continuous extension at $\alpha = 1$. -/
noncomputable def continuousTimeFlow {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    (α h : ℝ) (s : Fin (T_C - 1)) (t₀ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  if α = 1 then
    z₀ + ((t - t₀) / h) • (C (ctxIdx1 hT s) - C (ctxIdx0 hT s))
  else
    let zStar := (1 - α)⁻¹ • (C (ctxIdx1 hT s) - α • C (ctxIdx0 hT s))
    Real.exp ((Real.log α / h) * (t - t₀)) • (z₀ - zStar) + zStar

/-- `continuousTimeFlow` satisfies the affine ODE
$\frac{d\bm{\zeta}}{dt} = \mu_\alpha \bm{\zeta}(t) + \bm{b}_{\alpha, s}$ with
$\mu_\alpha = \frac{\log \alpha}{h}$ and
$\bm{b}_{\alpha, s} = -\frac{1}{h} \left.\frac{\log \alpha}{1 - \alpha}\right|_{\mathrm{ext}}
(\bm{c}_{s+1} - \alpha \bm{c}_s)$. -/
theorem thm_continuousTime_hasDerivAt {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (s : Fin (T_C - 1))
    (t₀ : ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    let μ : ℝ := Real.log α / h
    let κ : ℝ := if α = 1 then -1 else Real.log α / (1 - α)
    let b : EuclideanSpace ℝ (Fin N) :=
      (-(κ / h)) • (C (ctxIdx1 hT s) - α • C (ctxIdx0 hT s))
    HasDerivAt (continuousTimeFlow C hT α h s t₀ z₀)
      (μ • continuousTimeFlow C hT α h s t₀ z₀ t + b) t := by
  dsimp only
  by_cases hα1 : α = 1
  · subst hα1
    have hfun : continuousTimeFlow C hT 1 h s t₀ z₀ =
        fun τ : ℝ ↦ z₀ + ((τ - t₀) / h) • (C (ctxIdx1 hT s) - C (ctxIdx0 hT s)) := by
      ext τ; simp [continuousTimeFlow]
    rw [hfun]
    have hd1 : HasDerivAt (fun τ : ℝ ↦ (τ - t₀) / h) h⁻¹ t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).div_const h
    have hd2 := (hd1.smul_const (C (ctxIdx1 hT s) - C (ctxIdx0 hT s))).const_add z₀
    convert hd2 using 1
    simp only [Real.log_one, zero_div, zero_smul, zero_add, ↓reduceIte, one_smul]
    congr 1; field_simp [hh.ne']
  · have hfun : continuousTimeFlow C hT α h s t₀ z₀ =
        fun τ : ℝ ↦
          let zStar := (1 - α)⁻¹ • (C (ctxIdx1 hT s) - α • C (ctxIdx0 hT s))
          Real.exp ((Real.log α / h) * (τ - t₀)) • (z₀ - zStar) + zStar := by
      ext τ; simp [continuousTimeFlow, hα1]
    rw [hfun]; dsimp only
    let zStar := (1 - α)⁻¹ • (C (ctxIdx1 hT s) - α • C (ctxIdx0 hT s))
    have hdarg : HasDerivAt (fun τ : ℝ ↦ (Real.log α / h) * (τ - t₀)) (Real.log α / h) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (Real.log α / h)
    have hdexp : HasDerivAt (fun τ : ℝ ↦ Real.exp ((Real.log α / h) * (τ - t₀)))
        (Real.exp ((Real.log α / h) * (t - t₀)) * (Real.log α / h)) t :=
      Real.hasDerivAt_exp _ |>.comp t hdarg
    have hd := (hdexp.smul_const (z₀ - zStar)).add_const zStar
    convert hd using 1
    have h1sub : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
    simp only [hα1, ↓reduceIte, zStar]
    rw [smul_add, smul_smul, mul_comm (Real.log α / h), add_assoc, smul_smul, ← add_smul]
    have hzero : (Real.log α / h) * (1 - α)⁻¹ + -(Real.log α / (1 - α) / h) = 0 := by
      field_simp [hh.ne', h1sub]; ring
    rw [hzero, zero_smul, add_zero]

/-- Exact discrete-time interpolation: evaluating `continuousTimeFlow` at $t_0 + h$ reproduces the
one-step self-consistent DynaBase affine update $\alpha(\bm{z}_0 - \bm{c}_s) + \bm{c}_{s+1}$. -/
theorem thm_continuousTime_steps_discrete {N T_C : ℕ}
    (C : Fin T_C → EuclideanSpace ℝ (Fin N)) (hT : 2 ≤ T_C)
    {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (s : Fin (T_C - 1))
    (t₀ : ℝ) (z₀ : EuclideanSpace ℝ (Fin N)) :
    continuousTimeFlow C hT α h s t₀ z₀ (t₀ + h) =
      α • (z₀ - C (ctxIdx0 hT s)) + C (ctxIdx1 hT s) := by
  by_cases hα1 : α = 1
  · subst hα1
    simp only [continuousTimeFlow, ↓reduceIte, add_sub_cancel_left, div_self hh.ne', one_smul]
    abel
  · simp only [continuousTimeFlow, hα1, ↓reduceIte, add_sub_cancel_left]
    have hdiv : (Real.log α / h) * h = Real.log α := div_mul_cancel₀ _ hh.ne'
    rw [hdiv, Real.exp_log hα]
    have h1sub : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
    rw [smul_sub, smul_smul, sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul]
    have hcoeff : -(α * (1 - α)⁻¹) + (1 - α)⁻¹ = 1 := by
      field_simp [h1sub]; ring
    rw [hcoeff, one_smul, smul_sub]; abel

/-- Continuous extension at $\alpha = 1$:
$\lim_{\alpha \to 1} \frac{\log \alpha}{1 - \alpha} = -1$. -/
theorem thm_continuousTime_limit_at_one :
    Filter.Tendsto (fun α : ℝ ↦ Real.log α / (1 - α)) (nhdsWithin 1 {1}ᶜ) (nhds (-1)) := by
  have hd : HasDerivAt Real.log (1 : ℝ) 1 := by
    simpa using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
  have hsl : Filter.Tendsto (slope Real.log 1) (nhdsWithin 1 {1}ᶜ) (nhds 1) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have heq : (fun α : ℝ ↦ Real.log α / (1 - α)) = fun α : ℝ ↦ -(slope Real.log 1 α) := by
    ext α
    rw [slope_def_field, Real.log_one, sub_zero, ← div_neg, neg_sub]
  rw [heq]
  exact hsl.neg

/-- Non-existence of real exponential rates for $\alpha \le 0$: for any $\alpha \le 0$ and
$h > 0$, there is no $\mu \in \mathbb{R}$ satisfying $e^{\mu h} = \alpha$. -/
theorem thm_continuousTime_nonexistence_nonpos {α h : ℝ} (hα : α ≤ 0) (_hh : 0 < h) :
    ¬ ∃ μ : ℝ, Real.exp (μ * h) = α := by
  rintro ⟨μ, hμ⟩
  linarith [Real.exp_pos (μ * h)]

end Papers.arxiv_2607_14937
