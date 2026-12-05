module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Kraizberg, "Dynamic Averaging on
   Regular Graphs", arXiv:2607.00966, https://arxiv.org/abs/2607.00966. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00966.Model
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.ElectricalNetwork.VoltageBounds
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Second-Moment Lower Bound via Cyclic Invariance and Discrete Lyapunov Energy

Unconditional proof under standard Lean axioms of the Alistarh-Nadiradze-Sabour second-moment
lower bound on `SimpleGraph.cycleGraph n` (`3 ≤ n`) for the dynamic averaging process, covering:

1. **Second-moment quadratic functional**: `secondMomentQuad G w t θ = E[⟨θ, X(t)⟩²]` with its
   basic nonnegativity and initial-value identities.
2. **Cyclic invariance and vanishing mean on `cycleGraph n`**: lifting the cyclic shift
   `Equiv.addRight 1` to `edgeShiftEquiv` on `(cycleGraph n).edgeSet`, invariance of
   `processMeasure (cycleGraph n)`, equivariance of `loadVec` and `centeredLoadVec`, and vanishing
   coordinate means `E[X_i(t)] = 0`.
3. **Second-moment recursion, monotonicity, and arrival comparison**: exact one-step recurrence
   `secondMomentQuad_cycleGraph_succ`, time monotonicity `secondMomentQuad_cycleGraph_mono_time`
   for unit arrivals, and lower-bound comparison `secondMomentQuad_cycleGraph_ge_sq_mul_unit` for
   arrivals bounded below by `δ ≥ 0`.
4. **Trace lower bound and discrete Lyapunov energy argument**: unit-arrival energy `unitEnergy`,
   resistance energy `unitResEnergy`, Lyapunov energy `lyapunovEnergy`, exact step recurrences with
   cancellation of the Dirichlet energy term, Fourier spectral bound `unitResEnergy ≤ (n²/16) *
   unitEnergy`, trace bound `tr(L⁺) - (n - 1)/(2n) ≥ n²/40`, the cubic-time lower bound
   `unitEnergy n t ≥ n²/80` for `n³ ≤ t`, and existence of a vertex pair `(u, v)` with
   `E[(X_u(t) - X_v(t))²] ≥ δ² * n / 40`.

## Main declarations

- `Papers.arxiv_2607_00966.secondMomentQuad`,
  `Papers.arxiv_2607_00966.secondMomentQuad_def`,
  `Papers.arxiv_2607_00966.secondMomentQuad_nonneg`,
  `Papers.arxiv_2607_00966.secondMomentQuad_zero`.
- `Papers.arxiv_2607_00966.edgeShiftEquiv`,
  `Papers.arxiv_2607_00966.edgeShiftEquiv_def`,
  `Papers.arxiv_2607_00966.edgeShiftEquiv_apply`,
  `Papers.arxiv_2607_00966.processMeasure_map_edgeShiftEquiv`,
  `Papers.arxiv_2607_00966.loadVec_cycleGraph_shift`,
  `Papers.arxiv_2607_00966.centeredLoadVec_cycleGraph_shift`,
  `Papers.arxiv_2607_00966.integral_centeredLoadVec_cycleGraph_eq_zero`.
- `Papers.arxiv_2607_00966.secondMomentQuad_cycleGraph_succ`,
  `Papers.arxiv_2607_00966.secondMomentQuad_cycleGraph_mono_time`,
  `Papers.arxiv_2607_00966.secondMomentQuad_cycleGraph_ge_sq_mul_unit`.
- `Papers.arxiv_2607_00966.unitEnergy`, `Papers.arxiv_2607_00966.unitResEnergy`,
  `Papers.arxiv_2607_00966.lyapunovEnergy`, `Papers.arxiv_2607_00966.card_edgeSet_cycleGraph`,
  `Papers.arxiv_2607_00966.unitEnergy_succ`, `Papers.arxiv_2607_00966.unitResEnergy_succ`,
  `Papers.arxiv_2607_00966.lyapunovEnergy_succ`, `Papers.arxiv_2607_00966.unitResEnergy_le`,
  `Papers.arxiv_2607_00966.trace_laplacianPseudoInverse_cycleGraph_sub_ge`,
  `Papers.arxiv_2607_00966.unitEnergy_ge_of_ge_cube`,
  `Papers.arxiv_2607_00966.exists_pair_cycleGraph_second_moment_ge`.

## Source correspondence

Corresponds to `mainReg.tex`, Section `\label{sec:LBoundCycle}`
(lines 1326--1476, supporting `\label{thm:cycle-lower}`), proving the Alistarh-Nadiradze-Sabour
second-moment lower bound directly from the graph-Laplacian dynamics on `SimpleGraph.cycleGraph n`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph ElectricalNetwork
open scoped BigOperators Matrix Papers.arxiv_2607_00966

namespace Papers.arxiv_2607_00966

/-! ### 1. Second-Moment Quadratic Functional -/

section SecondMomentQuad

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Second-moment quadratic functional `F_t^(w)(θ) = E[⟨θ, X(t)⟩²]`. -/
noncomputable def secondMomentQuad (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (θ : V → ℝ) : ℝ :=
  ∫ ω, (θ ⬝ᵥ centeredLoadVec G w t ω) ^ 2 ∂processMeasure G

theorem secondMomentQuad_def (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (θ : V → ℝ) :
    secondMomentQuad G w t θ = ∫ ω, (θ ⬝ᵥ centeredLoadVec G w t ω) ^ 2 ∂processMeasure G := by
  rfl

/-- Evaluation of `secondMomentQuad` at `t = 0`: `F_0^(w)(θ) = 0`. -/
@[simp, grind =]
theorem secondMomentQuad_zero (G : SimpleGraph V) (w : ℕ → ℝ) (θ : V → ℝ) :
    secondMomentQuad G w 0 θ = 0 := by
  simp [secondMomentQuad_def]

/-- `secondMomentQuad G w t θ` is always nonnegative. -/
theorem secondMomentQuad_nonneg (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (θ : V → ℝ) :
    0 ≤ secondMomentQuad G w t θ :=
  integral_nonneg fun _ ↦ sq_nonneg _

end SecondMomentQuad

/-! ### 2. Cyclic Invariance and Vanishing Mean on `cycleGraph n` -/

section CyclicInvariance

private lemma cycleGraph_adj_addRight {n : ℕ} [NeZero n] (a u v : Fin n) :
    (cycleGraph n).Adj (u + a) (v + a) ↔ (cycleGraph n).Adj u v := by
  simp only [SimpleGraph.cycleGraph_adj', add_sub_add_right_eq_sub]

private lemma sym2_map_addRight_mem_edgeSet {n : ℕ} [NeZero n] (a : Fin n) {e : Sym2 (Fin n)} :
    Sym2.map (Equiv.addRight a) e ∈ (cycleGraph n).edgeSet ↔ e ∈ (cycleGraph n).edgeSet := by
  induction e using Sym2.ind with
  | _ u v => simp [SimpleGraph.mem_edgeSet, cycleGraph_adj_addRight]

/-- Cyclic edge-shift bijection on `(cycleGraph n).edgeSet` induced by `Equiv.addRight 1`. -/
def edgeShiftEquiv (n : ℕ) [NeZero n] : (cycleGraph n).edgeSet ≃ (cycleGraph n).edgeSet where
  toFun e := ⟨Sym2.map (Equiv.addRight (1 : Fin n)) e.1,
    (sym2_map_addRight_mem_edgeSet (1 : Fin n)).mpr e.2⟩
  invFun e := ⟨Sym2.map (Equiv.addRight (-1 : Fin n)) e.1,
    (sym2_map_addRight_mem_edgeSet (-1 : Fin n)).mpr e.2⟩
  left_inv e := by
    rcases e with ⟨e, _⟩
    refine Subtype.ext ?_
    induction e using Sym2.ind with
    | _ u v => simp [Sym2.map_mk, add_assoc]
  right_inv e := by
    rcases e with ⟨e, _⟩
    refine Subtype.ext ?_
    induction e using Sym2.ind with
    | _ u v => simp [Sym2.map_mk, add_assoc]

theorem edgeShiftEquiv_def (n : ℕ) [NeZero n] (e : (cycleGraph n).edgeSet) :
    (edgeShiftEquiv n e).1 = Sym2.map (Equiv.addRight (1 : Fin n)) e.1 := by rfl

@[simp, grind =]
theorem edgeShiftEquiv_apply (n : ℕ) [NeZero n] (e : (cycleGraph n).edgeSet) :
    (edgeShiftEquiv n e).1 = Sym2.map (Equiv.addRight (1 : Fin n)) e.1 := by rfl

private lemma cycleGraph_connected_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

/-- `processMeasure (cycleGraph n)` is invariant under coordinatewise cyclic edge shifts. -/
theorem processMeasure_map_edgeShiftEquiv {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (processMeasure (cycleGraph n)).map (fun ω t ↦ edgeShiftEquiv n (ω t)) =
      processMeasure (cycleGraph n) := by
  have hconn := cycleGraph_connected_of_three_le hn
  have h2 : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  have hprob : IsProbabilityMeasure (uniformEdgeMeasure (cycleGraph n)) :=
    isProbabilityMeasure_uniformEdgeMeasure hconn h2
  have hmeas : Measurable (edgeShiftEquiv n) := measurable_of_finite _
  rw [processMeasure_def, Measure.infinitePi_map_pi _ (fun _ ↦ hmeas),
    uniformEdgeMeasure_def, Equiv.map_uniformOn_univ (edgeShiftEquiv n)]

private lemma averagingMatrix_map_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (σ : V ≃ V) (u v : V) {x y : V → ℝ} (hxy : ∀ j, y (σ j) = x j) (i : V) :
    (averagingMatrix s(σ u, σ v) *ᵥ y) (σ i) = (averagingMatrix s(u, v) *ᵥ x) i := by
  rw [averagingMatrix_mulVec_sub_self, averagingMatrix_mulVec_sub_self]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hxy, unitDemand_def, σ.injective.eq_iff]
  by_cases hiu : i = u <;> by_cases hiv : i = v <;> simp [hiu, hiv]

private lemma edgeMidVec_map {V : Type*} [DecidableEq V] (σ : V ≃ V) (e : Sym2 V) (i : V) :
    edgeMidVec (Sym2.map σ e) (σ i) = edgeMidVec e i := by
  induction e using Sym2.ind with
  | _ u v => simp [Sym2.map_mk, edgeMidVec_mk_apply, σ.injective.eq_iff]

/-- Cyclic shift equivariance of `loadVec` on `cycleGraph n`. -/
theorem loadVec_cycleGraph_shift (n : ℕ) [NeZero n] (w : ℕ → ℝ) (t : ℕ)
    (ω : ℕ → (cycleGraph n).edgeSet) (i : Fin n) :
    loadVec (cycleGraph n) w t (fun s ↦ edgeShiftEquiv n (ω s)) (Equiv.addRight 1 i) =
      loadVec (cycleGraph n) w t ω i := by
  let σ : Fin n ≃ Fin n := Equiv.addRight (1 : Fin n)
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [loadVec_succ, loadVec_succ, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, edgeShiftEquiv_apply]
    have havg : (averagingMatrix (Sym2.map σ (ω t).1) *ᵥ
          loadVec (cycleGraph n) w t (fun s ↦ edgeShiftEquiv n (ω s))) (σ i) =
        (averagingMatrix (ω t).1 *ᵥ loadVec (cycleGraph n) w t ω) i := by
      have hex : ∃ u v : Fin n, (ω t).1 = s(u, v) := Sym2.ind (fun u v ↦ ⟨u, v, rfl⟩) (ω t).1
      obtain ⟨u, v, huv⟩ := hex
      rw [huv, Sym2.map_mk]
      exact averagingMatrix_map_mulVec σ u v ih i
    rw [havg, edgeMidVec_map σ (ω t).1 i]

/-- Cyclic shift equivariance of `centeredLoadVec` on `cycleGraph n`. -/
theorem centeredLoadVec_cycleGraph_shift (n : ℕ) [NeZero n] (w : ℕ → ℝ) (t : ℕ)
    (ω : ℕ → (cycleGraph n).edgeSet) (i : Fin n) :
    centeredLoadVec (cycleGraph n) w t (fun s ↦ edgeShiftEquiv n (ω s)) (Equiv.addRight 1 i) =
      centeredLoadVec (cycleGraph n) w t ω i := by
  rw [centeredLoadVec_apply, centeredLoadVec_apply, loadVec_cycleGraph_shift, Fintype.card_fin]

/-- Every coordinate of `centeredLoadVec (cycleGraph n) w t` has zero expectation (`3 ≤ n`). -/
theorem integral_centeredLoadVec_cycleGraph_eq_zero {n : ℕ} (hn : 3 ≤ n) (w : ℕ → ℝ) (t : ℕ)
    (i : Fin n) :
    ∫ ω, centeredLoadVec (cycleGraph n) w t ω i ∂processMeasure (cycleGraph n) = 0 := by
  have : NeZero n := ⟨by omega⟩
  let shiftSeq : (ℕ → (cycleGraph n).edgeSet) → (ℕ → (cycleGraph n).edgeSet) :=
    fun ω s ↦ edgeShiftEquiv n (ω s)
  have hmeasShift : Measurable shiftSeq :=
    Measurable.of_eval fun s ↦ (measurable_of_finite _).comp (measurable_pi_apply s)
  let m : Fin n → ℝ := fun j ↦
    ∫ ω, centeredLoadVec (cycleGraph n) w t ω j ∂processMeasure (cycleGraph n)
  have hshift : ∀ j : Fin n, m (j + 1) = m j := fun j ↦ by
    dsimp only [m]
    conv_lhs => rw [← processMeasure_map_edgeShiftEquiv hn]
    rw [integral_map hmeasShift.aemeasurable
      (measurable_centeredLoadVec_apply (cycleGraph n) w t (j + 1)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    exact centeredLoadVec_cycleGraph_shift n w t ω j
  have hconst : ∀ k : ℕ, (hk : k < n) → m ⟨k, hk⟩ = m 0 := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < n := by omega
      have h1 : (1 : Fin n).val = 1 := by
        change 1 % n = 1
        exact Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨k + 1, hk⟩ : Fin n) = ⟨k, hk'⟩ + 1 := Fin.ext (by
        rw [Fin.val_add, h1]
        exact (Nat.mod_eq_of_lt hk).symm)
      rw [hfin, hshift, ih hk']
  have hm_eq : ∀ j : Fin n, m j = m 0 := fun ⟨k, hk⟩ ↦ hconst k hk
  have hconn := cycleGraph_connected_of_three_le hn
  have h2 : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  have hint : ∀ j : Fin n,
      Integrable (fun ω ↦ centeredLoadVec (cycleGraph n) w t ω j)
        (processMeasure (cycleGraph n)) := fun j ↦
    integrable_comp_centeredLoadVec hconn h2 w t (fun x ↦ x j)
  have hsum_zero : ∑ j : Fin n, m j = 0 := by
    dsimp only [m]
    rw [← integral_finsetSum _ fun j _ ↦ hint j]
    have hpt : ∀ ω, ∑ j : Fin n, centeredLoadVec (cycleGraph n) w t ω j = 0 :=
      sum_centeredLoadVec (cycleGraph n) w t
    simp_rw [hpt]
    rw [integral_zero]
  have hsum_const : ∑ j : Fin n, m j = (n : ℝ) * m 0 := by
    simp_rw [hm_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : m 0 = 0 := (mul_eq_zero.mp (hsum_const.symm.trans hsum_zero)).resolve_left hn_ne
  exact (hm_eq i).trans hm0

private lemma integral_dotProduct_centeredLoadVec_cycleGraph_eq_zero {n : ℕ} (hn : 3 ≤ n)
    (w : ℕ → ℝ) (t : ℕ) (θ : Fin n → ℝ) :
    ∫ ω, θ ⬝ᵥ centeredLoadVec (cycleGraph n) w t ω ∂processMeasure (cycleGraph n) = 0 := by
  have hconn := cycleGraph_connected_of_three_le hn
  have h2 : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  have hint : ∀ i : Fin n,
      Integrable (fun ω ↦ θ i * centeredLoadVec (cycleGraph n) w t ω i)
        (processMeasure (cycleGraph n)) := fun i ↦
    (integrable_comp_centeredLoadVec hconn h2 w t (fun x ↦ x i)).const_mul (θ i)
  simp_rw [dotProduct]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, integral_centeredLoadVec_cycleGraph_eq_zero hn w t i, mul_zero]

end CyclicInvariance

/-! ### 3. Second-Moment Recursion, Monotonicity, and Arrival Comparison -/

section SecondMomentRecursion

private lemma dotProduct_averagingMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (e : Sym2 V) (θ x : V → ℝ) :
    θ ⬝ᵥ (averagingMatrix e *ᵥ x) = (averagingMatrix e *ᵥ θ) ⬝ᵥ x := by
  have hsym : (averagingMatrix e)ᵀ = averagingMatrix e := by
    have hH := isHermitian_averagingMatrix e
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]

/-- One-step recursion for the second-moment quadratic functional on `cycleGraph n` (`3 ≤ n`). -/
theorem secondMomentQuad_cycleGraph_succ {n : ℕ} (hn : 3 ≤ n) (w : ℕ → ℝ) (t : ℕ)
    (θ : Fin n → ℝ) :
    secondMomentQuad (cycleGraph n) w (t + 1) θ =
      (Fintype.card (cycleGraph n).edgeSet : ℝ)⁻¹ *
        ∑ e : (cycleGraph n).edgeSet,
          secondMomentQuad (cycleGraph n) w t (averagingMatrix e.1 *ᵥ θ) +
      (w t ^ 2) * ((Fintype.card (cycleGraph n).edgeSet : ℝ)⁻¹ *
        ∑ e : (cycleGraph n).edgeSet, (θ ⬝ᵥ edgeCenteredVec e.1) ^ 2) := by
  have hconn := cycleGraph_connected_of_three_le hn
  have h2 : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  have hprob : IsProbabilityMeasure (processMeasure (cycleGraph n)) :=
    isProbabilityMeasure_processMeasure hconn h2
  rw [secondMomentQuad_def,
    integral_step_centeredLoadVec hconn h2 w t (fun x ↦ (θ ⬝ᵥ x) ^ 2)]
  have hterm : ∀ e : (cycleGraph n).edgeSet,
      (∫ ω, (θ ⬝ᵥ (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) w t ω +
          w t • edgeCenteredVec e.1)) ^ 2 ∂processMeasure (cycleGraph n)) =
        secondMomentQuad (cycleGraph n) w t (averagingMatrix e.1 *ᵥ θ) +
          w t ^ 2 * (θ ⬝ᵥ edgeCenteredVec e.1) ^ 2 := fun e ↦ by
    let ψ : Fin n → ℝ := averagingMatrix e.1 *ᵥ θ
    let a : ℝ := w t * (θ ⬝ᵥ edgeCenteredVec e.1)
    have hexp : ∀ ω : ℕ → (cycleGraph n).edgeSet,
        (θ ⬝ᵥ (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) w t ω +
          w t • edgeCenteredVec e.1)) ^ 2 =
          (ψ ⬝ᵥ centeredLoadVec (cycleGraph n) w t ω) ^ 2 +
            (2 * a) * (ψ ⬝ᵥ centeredLoadVec (cycleGraph n) w t ω) + a ^ 2 := fun ω ↦ by
      rw [dotProduct_add, dotProduct_averagingMatrix_mulVec, dotProduct_smul, smul_eq_mul]
      change (ψ ⬝ᵥ centeredLoadVec (cycleGraph n) w t ω + a) ^ 2 = _
      ring
    have h1 : Integrable (fun ω ↦ (ψ ⬝ᵥ centeredLoadVec (cycleGraph n) w t ω) ^ 2)
        (processMeasure (cycleGraph n)) :=
      integrable_comp_centeredLoadVec hconn h2 w t (fun x ↦ (ψ ⬝ᵥ x) ^ 2)
    have h2' : Integrable (fun ω ↦ (2 * a) * (ψ ⬝ᵥ centeredLoadVec (cycleGraph n) w t ω))
        (processMeasure (cycleGraph n)) :=
      integrable_comp_centeredLoadVec hconn h2 w t (fun x ↦ (2 * a) * (ψ ⬝ᵥ x))
    have h12 : Integrable
        (fun ω ↦ (ψ ⬝ᵥ centeredLoadVec (cycleGraph n) w t ω) ^ 2 +
          (2 * a) * (ψ ⬝ᵥ centeredLoadVec (cycleGraph n) w t ω))
        (processMeasure (cycleGraph n)) := h1.add h2'
    have h3 : Integrable (fun _ : ℕ → (cycleGraph n).edgeSet ↦ a ^ 2)
        (processMeasure (cycleGraph n)) := integrable_const (a ^ 2)
    simp_rw [hexp]
    rw [integral_add h12 h3, integral_add h1 h2', integral_const_mul,
      integral_dotProduct_centeredLoadVec_cycleGraph_eq_zero hn w t ψ, mul_zero, add_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul, ← secondMomentQuad_def]
    dsimp only [a]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
  ring

/-- Monotonicity in time of `secondMomentQuad` for constant unit arrivals on `cycleGraph n`. -/
theorem secondMomentQuad_cycleGraph_mono_time {n : ℕ} (hn : 3 ≤ n) (t : ℕ) (θ : Fin n → ℝ) :
    secondMomentQuad (cycleGraph n) (fun _ ↦ 1) t θ ≤
      secondMomentQuad (cycleGraph n) (fun _ ↦ 1) (t + 1) θ := by
  induction t generalizing θ with
  | zero =>
    rw [secondMomentQuad_zero]
    exact secondMomentQuad_nonneg (cycleGraph n) (fun _ ↦ 1) 1 θ
  | succ t ih =>
    rw [secondMomentQuad_cycleGraph_succ hn (fun _ ↦ 1) (t + 1) θ,
      secondMomentQuad_cycleGraph_succ hn (fun _ ↦ 1) t θ]
    refine add_le_add ?_ (le_of_eq (by ring))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum fun e _ ↦ ih (averagingMatrix e.1 *ᵥ θ)

/-- Monotonicity in time `s ≤ t` of `secondMomentQuad` for unit arrivals on `cycleGraph n`. -/
theorem secondMomentQuad_cycleGraph_mono_le {n : ℕ} (hn : 3 ≤ n) {s t : ℕ} (hst : s ≤ t)
    (θ : Fin n → ℝ) :
    secondMomentQuad (cycleGraph n) (fun _ ↦ 1) s θ ≤
      secondMomentQuad (cycleGraph n) (fun _ ↦ 1) t θ :=
  monotone_nat_of_le_succ (fun k ↦ secondMomentQuad_cycleGraph_mono_time hn k θ) hst

/-- Arrival-lower-bound comparison for `secondMomentQuad` on `cycleGraph n`: if `0 ≤ δ ≤ w s`
for all `s`, then `δ ^ 2 * F_t^(1)(θ) ≤ F_t^(w)(θ)`. -/
theorem secondMomentQuad_cycleGraph_ge_sq_mul_unit {n : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    {w : ℕ → ℝ} (hw : ∀ s, δ ≤ w s) (t : ℕ) (θ : Fin n → ℝ) :
    δ ^ 2 * secondMomentQuad (cycleGraph n) (fun _ ↦ 1) t θ ≤
      secondMomentQuad (cycleGraph n) w t θ := by
  induction t generalizing θ with
  | zero => simp
  | succ t ih =>
    rw [secondMomentQuad_cycleGraph_succ hn (fun _ ↦ 1) t θ,
      secondMomentQuad_cycleGraph_succ hn w t θ, mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (by positivity)
      exact ih (averagingMatrix e.1 *ᵥ θ)
    · rw [one_pow, one_mul]
      have hnonneg : 0 ≤ (Fintype.card (cycleGraph n).edgeSet : ℝ)⁻¹ *
          ∑ e : (cycleGraph n).edgeSet, (θ ⬝ᵥ edgeCenteredVec e.1) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsq : δ ^ 2 ≤ w t ^ 2 := by nlinarith [hw t]
      exact mul_le_mul_of_nonneg_right hsq hnonneg

end SecondMomentRecursion

/-! ### 4. Trace Lower Bound and Discrete Lyapunov Argument -/

section LyapunovLowerBound

/-- Total expected squared Euclidean norm `E[‖X^(1)(t)‖₂²]` for unit arrivals on `cycleGraph n`. -/
noncomputable def unitEnergy (n t : ℕ) : ℝ :=
  ∑ i : Fin n, secondMomentQuad (cycleGraph n) (fun _ ↦ 1) t (Pi.single i 1)

theorem unitEnergy_def (n t : ℕ) :
    unitEnergy n t =
      ∑ i : Fin n, secondMomentQuad (cycleGraph n) (fun _ ↦ 1) t (Pi.single i 1) := by rfl

@[simp, grind =]
theorem unitEnergy_zero (n : ℕ) : unitEnergy n 0 = 0 := by
  simp [unitEnergy_def]

theorem unitEnergy_nonneg (n t : ℕ) : 0 ≤ unitEnergy n t :=
  Finset.sum_nonneg fun i _ ↦ secondMomentQuad_nonneg (cycleGraph n) (fun _ ↦ 1) t (Pi.single i 1)

theorem unitEnergy_mono_le {n : ℕ} (hn : 3 ≤ n) {s t : ℕ} (hst : s ≤ t) :
    unitEnergy n s ≤ unitEnergy n t :=
  Finset.sum_le_sum fun i _ ↦ secondMomentQuad_cycleGraph_mono_le hn hst (Pi.single i 1)

/-- Expected resistance quadratic form `E[⟨X^(1)(t), L⁺ X^(1)(t)⟩]` on `cycleGraph n`. -/
noncomputable def unitResEnergy (n t : ℕ) : ℝ :=
  ∫ ω, centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
      ((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec
        (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω)
    ∂processMeasure (cycleGraph n)

theorem unitResEnergy_def (n t : ℕ) :
    unitResEnergy n t =
      ∫ ω, centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
          ((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec
            (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω)
        ∂processMeasure (cycleGraph n) := by rfl

@[simp, grind =]
theorem unitResEnergy_zero (n : ℕ) : unitResEnergy n 0 = 0 := by
  simp [unitResEnergy_def]

theorem unitResEnergy_nonneg (n t : ℕ) : 0 ≤ unitResEnergy n t := by
  rw [unitResEnergy_def]
  refine integral_nonneg fun ω ↦ show (0 : ℝ) ≤ _ from ?_
  have hpsd := Matrix.posSemidef_hermitianPseudoInverse
    ((cycleGraph n).resistorNetwork 1).posSemidef_laplacianMatrix
  simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg _

/-- Discrete Lyapunov energy `Ψ_t = U_t + ((n - 1) / (2n)) * S_t` on `cycleGraph n`. -/
noncomputable def lyapunovEnergy (n t : ℕ) : ℝ :=
  unitResEnergy n t + ((n : ℝ) - 1) / (2 * (n : ℝ)) * unitEnergy n t

theorem lyapunovEnergy_def (n t : ℕ) :
    lyapunovEnergy n t =
      unitResEnergy n t + ((n : ℝ) - 1) / (2 * (n : ℝ)) * unitEnergy n t := by rfl

@[simp, grind =]
theorem lyapunovEnergy_zero (n : ℕ) : lyapunovEnergy n 0 = 0 := by
  simp [lyapunovEnergy_def]

private lemma dotProduct_single_one {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) (x : V → ℝ) : (Pi.single i (1 : ℝ) : V → ℝ) ⬝ᵥ x = x i := by
  simp [dotProduct, Pi.single_apply]

private noncomputable def cycleEdgeEquiv {n : ℕ} (hn : 3 ≤ n) :
    Fin n ≃ (cycleGraph n).edgeSet :=
  have : NeZero n := ⟨by omega⟩
  Equiv.ofBijective (fun i : Fin n ↦ ⟨s(i, i + 1), TauCeti.cycleGraph_adj_add_one hn i⟩) (by
    refine ⟨fun i j hij ↦ ?_, fun e ↦ ?_⟩
    · have hs := congrArg Subtype.val hij
      dsimp only at hs
      rcases Sym2.eq_iff.mp hs with ⟨hi, _⟩ | ⟨hi, hj⟩
      · exact hi
      · exfalso
        have hadd : (1 : Fin n) + 1 = 0 := by
          calc (1 : Fin n) + 1 = (j + 1 + 1) - j := by abel
            _ = j - j := by rw [← hi, hj]
            _ = 0 := sub_self j
        have h1 : (1 : Fin n).val = 1 := by
          change 1 % n = 1
          exact Nat.mod_eq_of_lt (by omega)
        have hv : ((1 : Fin n) + 1).val = 2 := by
          rw [Fin.val_add, h1]
          change 2 % n = 2
          exact Nat.mod_eq_of_lt (by omega)
        rw [hadd, Fin.val_zero] at hv
        exact absurd hv (by norm_num)
    · rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : (cycleGraph n).Adj u v := he
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
        · exact ⟨u, rfl⟩
        · exact ⟨v, Subtype.ext Sym2.eq_swap⟩)

private lemma cycleEdgeEquiv_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (cycleEdgeEquiv hn i).1 = s(i, i + 1) := rfl

/-- The cycle graph `cycleGraph n` (`3 ≤ n`) has `n` undirected edges. -/
theorem card_edgeSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (cycleGraph n).edgeSet = n := by
  simpa only [Fintype.card_fin] using (Fintype.card_congr (cycleEdgeEquiv hn)).symm

private lemma unitEnergy_eq_integral_dotProduct {n : ℕ} (hn : 3 ≤ n) (t : ℕ) :
    unitEnergy n t =
      ∫ ω, centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
          centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω
        ∂processMeasure (cycleGraph n) := by
  have hconn := cycleGraph_connected_of_three_le hn
  have h2 : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  rw [unitEnergy_def]
  have hsingle : ∀ i : Fin n,
      secondMomentQuad (cycleGraph n) (fun _ ↦ 1) t (Pi.single i 1) =
        ∫ ω, (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω i) ^ 2
          ∂processMeasure (cycleGraph n) := fun i ↦ by
    rw [secondMomentQuad_def]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [dotProduct_single_one]
  simp_rw [hsingle]
  rw [← integral_finsetSum _ fun i _ ↦
    integrable_comp_centeredLoadVec hconn h2 (fun _ ↦ 1) t (fun x ↦ x i ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [dotProduct, sq]

private lemma laplacianMatrix_eq_sum_edgeSet_rankOnePair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    (G.resistorNetwork 1).laplacianMatrix = ∑ e : G.edgeSet, rankOnePairSym2 e.1 := by
  classical
  rw [ResistorNetwork.laplacianMatrix_eq_sum_sym2]
  have hterm : ∀ e : Sym2 V,
      (G.resistorNetwork 1).conductanceSym2 e • rankOnePairSym2 e =
        if e ∈ G.edgeFinset then rankOnePairSym2 e else 0 := fun e ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [ResistorNetwork.conductanceSym2_mk]
      by_cases huv : G.Adj u v
      · have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
        simp [hmem, SimpleGraph.resistorNetwork_conductance_of_adj one_pos huv]
      · have hmem : s(u, v) ∉ G.edgeFinset := by
          simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using huv
        simp [hmem, SimpleGraph.resistorNetwork_conductance_of_not_adj 1 huv]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_coe_sort G.edgeFinset]
  let eqv : G.edgeSet ≃ G.edgeFinset :=
    { toFun := fun e ↦ ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩
      invFun := fun e ↦ ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.sum_equiv eqv _ _ fun _ ↦ rfl).symm

private lemma dotProduct_rankOnePair_mulVec_right {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (x y : V → ℝ) :
    x ⬝ᵥ (rankOnePair u v).mulVec y = (x u - x v) * (y u - y v) := by
  rw [rankOnePair_eq_vecMulVec_unitDemand]
  have hy : ∑ j : V, unitDemand u v j * y j = y u - y v := by
    simpa [mul_comm] using sum_mul_unitDemand y u v
  have hmul : (Matrix.vecMulVec (unitDemand u v) (unitDemand u v)).mulVec y =
      (y u - y v) • unitDemand u v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : V, unitDemand u v i * unitDemand u v j * y j
        = unitDemand u v i * ∑ j : V, unitDemand u v j * y j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = (y u - y v) * unitDemand u v i := by rw [hy, mul_comm]
  rw [hmul, dotProduct_smul, smul_eq_mul]
  have hx : x ⬝ᵥ unitDemand u v = x u - x v := by
    simpa [dotProduct] using sum_mul_unitDemand x u v
  rw [hx, mul_comm]

private lemma dotProduct_laplacianMatrix_mulVec_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (x y : V → ℝ) :
    x ⬝ᵥ (G.resistorNetwork 1).laplacianMatrix.mulVec y =
      ∑ e : G.edgeSet, x ⬝ᵥ (rankOnePairSym2 e.1).mulVec y := by
  rw [laplacianMatrix_eq_sum_edgeSet_rankOnePair G, Matrix.sum_mulVec, dotProduct_sum]

private lemma norm_sq_edgeCenteredVec_of_mem_edgeSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {e : G.edgeSet} :
    ∑ i : V, (edgeCenteredVec e.1 i) ^ 2 = 1 / 2 - (Fintype.card V : ℝ)⁻¹ := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (he : G.Adj u v).ne
    have hneV : (Fintype.card V : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨u⟩).ne'
    have hmid_sq : ∑ i : V, (edgeMidVec s(u, v) i) ^ 2 = 1 / 2 := by
      have hv_mem : v ∈ Finset.univ.erase u :=
        Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ hv_mem]
      have h0 : ∑ i ∈ (Finset.univ.erase u).erase v, (edgeMidVec s(u, v) i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
          have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [edgeMidVec_mk_apply, hiu, hiv]
      rw [h0, edgeMidVec_mk_apply, edgeMidVec_mk_apply]
      simp [huv, Ne.symm huv]
      norm_num
    have hexp : ∀ i : V, (edgeCenteredVec s(u, v) i) ^ 2 =
        (edgeMidVec s(u, v) i) ^ 2 - 2 * (Fintype.card V : ℝ)⁻¹ * edgeMidVec s(u, v) i +
          ((Fintype.card V : ℝ)⁻¹) ^ 2 := fun i ↦ by
      rw [edgeCenteredVec_apply]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_edgeMidVec, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hmid_sq]
    field_simp [hneV]
    ring

/-- One-step recurrence for `unitEnergy n t` (`3 ≤ n`). -/
theorem unitEnergy_succ {n : ℕ} (hn : 3 ≤ n) (t : ℕ) :
    unitEnergy n (t + 1) - unitEnergy n t =
      ((n : ℝ) - 2) / (2 * (n : ℝ)) -
        (2 * (n : ℝ))⁻¹ *
          ∫ ω, centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
              ((cycleGraph n).resistorNetwork 1).laplacianMatrix.mulVec
                (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω)
            ∂processMeasure (cycleGraph n) := by
  have hconn := cycleGraph_connected_of_three_le hn
  have h2 : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  have hcardE : (Fintype.card (cycleGraph n).edgeSet : ℝ) = (n : ℝ) := by
    exact_mod_cast card_edgeSet_cycleGraph hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsingle_sum : ∀ i : Fin n,
      (Fintype.card (cycleGraph n).edgeSet : ℝ)⁻¹ *
          ∑ e : (cycleGraph n).edgeSet,
            (Pi.single i (1 : ℝ) ⬝ᵥ edgeCenteredVec e.1) ^ 2 =
        (n : ℝ)⁻¹ * ∑ e : (cycleGraph n).edgeSet, (edgeCenteredVec e.1 i) ^ 2 := fun i ↦ by
    rw [hcardE]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [dotProduct_single_one]
  have hsum_ce : ∑ i : Fin n,
      ((Fintype.card (cycleGraph n).edgeSet : ℝ)⁻¹ *
        ∑ e : (cycleGraph n).edgeSet, (Pi.single i (1 : ℝ) ⬝ᵥ edgeCenteredVec e.1) ^ 2) =
      ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
    simp_rw [hsingle_sum, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ)
      (t := (Finset.univ : Finset (cycleGraph n).edgeSet))]
    have hnorm : ∀ e : (cycleGraph n).edgeSet,
        ∑ i : Fin n, (edgeCenteredVec e.1 i) ^ 2 = ((n : ℝ) - 2) / (2 * (n : ℝ)) := fun e ↦ by
      rw [norm_sq_edgeCenteredVec_of_mem_edgeSet (G := cycleGraph n) (e := e), Fintype.card_fin]
      field_simp [hn_ne]
    simp_rw [hnorm, Finset.sum_const, Finset.card_univ, card_edgeSet_cycleGraph hn, nsmul_eq_mul]
    field_simp [hn_ne]
  have havg_sum : ∀ e : (cycleGraph n).edgeSet,
      (∑ i : Fin n,
          secondMomentQuad (cycleGraph n) (fun _ ↦ 1) t (averagingMatrix e.1 *ᵥ Pi.single i 1)) =
        ∫ ω, ∑ i : Fin n,
            (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) i ^ 2
          ∂processMeasure (cycleGraph n) := fun e ↦ by
    have hpt : ∀ i : Fin n,
        secondMomentQuad (cycleGraph n) (fun _ ↦ 1) t (averagingMatrix e.1 *ᵥ Pi.single i 1) =
          ∫ ω, (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) i ^ 2
            ∂processMeasure (cycleGraph n) := fun i ↦ by
      rw [secondMomentQuad_def]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [← dotProduct_averagingMatrix_mulVec, dotProduct_single_one]
    simp_rw [hpt]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_comp_centeredLoadVec hconn h2
      (fun _ ↦ 1) t (fun x ↦ (averagingMatrix e.1 *ᵥ x) i ^ 2)]
  have havg_x : ∀ x : Fin n → ℝ,
      (n : ℝ)⁻¹ * ∑ e : (cycleGraph n).edgeSet, ∑ i : Fin n, (averagingMatrix e.1 *ᵥ x) i ^ 2 =
        (∑ i : Fin n, x i ^ 2) -
          (2 * (n : ℝ))⁻¹ * (x ⬝ᵥ ((cycleGraph n).resistorNetwork 1).laplacianMatrix.mulVec x) :=
    fun x ↦ by
      have hedg : ∀ e : (cycleGraph n).edgeSet,
          ∑ i : Fin n, (averagingMatrix e.1 *ᵥ x) i ^ 2 =
            ∑ i : Fin n, x i ^ 2 - (1 / 2 : ℝ) * (x ⬝ᵥ (rankOnePairSym2 e.1).mulVec x) :=
        fun e ↦ by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v =>
            have hdrop := norm_sq_averagingMatrix_mulVec_sub u v x
            have hrank : x ⬝ᵥ (rankOnePairSym2 s(u, v)).mulVec x = (x u - x v) ^ 2 := by
              rw [rankOnePairSym2_mk, dotProduct_rankOnePair_mulVec]
            linarith
      simp_rw [hedg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        card_edgeSet_cycleGraph hn, nsmul_eq_mul, ← Finset.mul_sum,
        ← dotProduct_laplacianMatrix_mulVec_right (cycleGraph n) x x]
      field_simp [hn_ne]
  have hint_x :
      Integrable (fun ω ↦ ∑ i : Fin n, centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω i ^ 2)
        (processMeasure (cycleGraph n)) :=
    integrable_comp_centeredLoadVec hconn h2 (fun _ ↦ 1) t (fun x ↦ ∑ i : Fin n, x i ^ 2)
  have hint_L :
      Integrable
        (fun ω ↦ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
          ((cycleGraph n).resistorNetwork 1).laplacianMatrix.mulVec
            (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω))
        (processMeasure (cycleGraph n)) :=
    integrable_comp_centeredLoadVec hconn h2 (fun _ ↦ 1) t
      (fun x ↦ x ⬝ᵥ ((cycleGraph n).resistorNetwork 1).laplacianMatrix.mulVec x)
  rw [unitEnergy_def]
  simp_rw [secondMomentQuad_cycleGraph_succ hn (fun _ ↦ 1) t]
  have h1sq : ((fun _ : ℕ ↦ (1 : ℝ)) t) ^ 2 = 1 := by norm_num
  simp_rw [h1sq, one_mul, Finset.sum_add_distrib, hsum_ce, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [havg_sum, hcardE]
  rw [← integral_finsetSum _ fun e _ ↦
      integrable_comp_centeredLoadVec hconn h2 (fun _ ↦ 1) t
        (fun x ↦ ∑ i : Fin n, (averagingMatrix e.1 *ᵥ x) i ^ 2),
    ← integral_const_mul]
  simp_rw [havg_x]
  rw [integral_sub hint_x (hint_L.const_mul _), integral_const_mul]
  have heq : (∫ ω, ∑ i : Fin n, centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω i ^ 2
      ∂processMeasure (cycleGraph n)) = unitEnergy n t := by
    rw [unitEnergy_eq_integral_dotProduct hn t]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [dotProduct, sq]
  rw [heq]
  ring

private lemma isEdgeTransitive_cycleGraph_local {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsEdgeTransitive := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  let shiftIso : Fin (k + 2) → cycleGraph (k + 2) ≃g cycleGraph (k + 2) := fun a ↦
    { toEquiv := Equiv.addRight a
      map_rel_iff' := by
        intro u v
        simp only [Equiv.coe_addRight, SimpleGraph.cycleGraph_adj, add_sub_add_right_eq_sub] }
  intro u₁ v₁ u₂ v₂ h₁ h₂
  rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h₁ h₂
  have hpair : ∃ c : Fin (k + 2),
      (u₁ + c = u₂ ∧ v₁ + c = v₂) ∨ (u₁ + c = v₂ ∧ v₁ + c = u₂) := by
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact ⟨v₂ - v₁, Or.inl ⟨by abel, by abel⟩⟩
    · exact ⟨u₂ - v₁, Or.inr ⟨by abel, by abel⟩⟩
    · exact ⟨v₂ - u₁, Or.inr ⟨by abel, by abel⟩⟩
    · exact ⟨u₂ - u₁, Or.inl ⟨by abel, by abel⟩⟩
  obtain ⟨c, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := hpair
  · refine ⟨shiftIso c, ?_⟩
    change s(u₁ + c, v₁ + c) = s(u₂, v₂)
    rw [hu, hv]
  · refine ⟨shiftIso c, ?_⟩
    change s(u₁ + c, v₁ + c) = s(u₂, v₂)
    rw [hu, hv, Sym2.eq_swap]

private lemma mpEffectiveResistance_cycleGraph_adj {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (huv : (cycleGraph n).Adj u v) :
    ((cycleGraph n).resistorNetwork 1).mpEffectiveResistance u v = ((n : ℝ) - 1) / (n : ℝ) := by
  have hconn := cycleGraph_connected_of_three_le hn
  have hNconn : ((cycleGraph n).resistorNetwork 1).Connected :=
    ((cycleGraph n).resistorNetwork_connected_iff_of_pos one_pos).mpr hconn
  have het := isEdgeTransitive_cycleGraph_local hn
  have hreg := SimpleGraph.isRegularOfDegree_cycleGraph hn
  rw [ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected hNconn,
    ← SimpleGraph.effectiveResistance_def,
    het.effectiveResistance_eq_of_isRegularOfDegree hconn hreg one_pos huv,
    Fintype.card_fin]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hn_ne]

private lemma hermitianPseudoInverse_mulVec_const_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (c : ℝ) :
    N.laplacianMatrix.hermitianPseudoInverse.mulVec (fun _ ↦ c) = 0 := by
  funext i
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    have h0 : (N.laplacianMatrix.hermitianPseudoInverse * allOnesMatrix V) i v₀ = 0 := by
      rw [N.hermitianPseudoInverse_laplacianMatrix_mul_allOnes]
      rfl
    simp only [Matrix.mul_apply, allOnesMatrix_apply, mul_one] at h0
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, ← Finset.sum_mul, h0, zero_mul]
  · rw [not_nonempty_iff] at hV
    exact hV.false i |>.elim

private lemma dotProduct_pinv_mulVec_comm {V : Type*} [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (x y : V → ℝ) :
    x ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec y =
      N.laplacianMatrix.hermitianPseudoInverse.mulVec x ⬝ᵥ y := by
  have hsym : N.laplacianMatrix.hermitianPseudoInverseᵀ =
      N.laplacianMatrix.hermitianPseudoInverse := by
    have hH := Matrix.isHermitian_hermitianPseudoInverse N.laplacianMatrix
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]

private lemma laplacianMatrix_mulVec_pinv_of_sum_zero {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : ∑ i : Fin n, x i = 0) :
    ((cycleGraph n).resistorNetwork 1).laplacianMatrix.mulVec
        (((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec x) =
      x := by
  let N := (cycleGraph n).resistorNetwork 1
  have hNconn : N.Connected :=
    ((cycleGraph n).resistorNetwork_connected_iff_of_pos one_pos).mpr
      (cycleGraph_connected_of_three_le hn)
  have hres := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.mulVec x)
    (ResistorNetwork.hermitianRangeProj_laplacianMatrix_add_allOnes hNconn)
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.hermitianRangeProj_def]
    at hres
  simp_rw [← Matrix.mulVec_mulVec] at hres
  have hJx : (allOnesMatrix (Fin n)).mulVec x = 0 := funext fun i ↦ by
    rw [allOnesMatrix_mulVec, hx]
    rfl
  rw [hJx, smul_zero, add_zero] at hres
  exact hres

private lemma sum_edgeSet_edgeCenteredVec_pinv {n : ℕ} (hn : 3 ≤ n) :
    ∑ e : (cycleGraph n).edgeSet,
        edgeCenteredVec e.1 ⬝ᵥ
          ((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec
            (edgeCenteredVec e.1) =
      ((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.trace -
        ((n : ℝ) - 1) / 4 := by
  let N := (cycleGraph n).resistorNetwork 1
  let P := N.laplacianMatrix.hermitianPseudoInverse
  have hP_symm : ∀ a b : Fin n, P a b = P b a := fun a b ↦ by
    have hH := Matrix.isHermitian_hermitianPseudoInverse N.laplacianMatrix
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq a) b).symm
  have hedge : ∀ u v : Fin n, (cycleGraph n).Adj u v →
      edgeCenteredVec s(u, v) ⬝ᵥ P.mulVec (edgeCenteredVec s(u, v)) =
        (1 / 2 : ℝ) * (P u u + P v v) - (1 / 4 : ℝ) * N.mpEffectiveResistance u v :=
    fun u v _ ↦ by
      have hc : edgeCenteredVec s(u, v) =
          edgeMidVec s(u, v) - fun _ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ :=
        funext (edgeCenteredVec_apply s(u, v))
      have hP0 : P.mulVec (fun _ ↦ (Fintype.card (Fin n) : ℝ)⁻¹) = 0 :=
        hermitianPseudoInverse_mulVec_const_eq_zero N _
      have hdot0 : (fun _ ↦ (Fintype.card (Fin n) : ℝ)⁻¹) ⬝ᵥ P.mulVec (edgeMidVec s(u, v)) = 0 := by
        rw [dotProduct_pinv_mulVec_comm N, hP0, zero_dotProduct]
      rw [hc, Matrix.mulVec_sub, hP0, sub_zero, sub_dotProduct, hdot0, sub_zero]
      rw [edgeMidVec_mk, Matrix.mulVec_smul, Matrix.mulVec_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, add_dotProduct, dotProduct_add, dotProduct_add]
      have hsingle : ∀ a b : Fin n,
          (Pi.single a (1 : ℝ) : Fin n → ℝ) ⬝ᵥ P.mulVec (Pi.single b (1 : ℝ)) = P a b :=
        fun a b ↦ by
          rw [dotProduct_single_one]
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hsingle u u, hsingle u v, hsingle v u, hsingle v v, hP_symm v u,
        ResistorNetwork.mpEffectiveResistance_eq_entry N u v]
      ring
  have : NeZero n := ⟨by omega⟩
  rw [Fintype.sum_equiv (cycleEdgeEquiv hn).symm _
    (fun i : Fin n ↦ edgeCenteredVec s(i, i + 1) ⬝ᵥ P.mulVec (edgeCenteredVec s(i, i + 1)))
    (fun e ↦ by rw [← cycleEdgeEquiv_apply hn, (cycleEdgeEquiv hn).apply_symm_apply])]
  have hterm : ∀ i : Fin n,
      edgeCenteredVec s(i, i + 1) ⬝ᵥ P.mulVec (edgeCenteredVec s(i, i + 1)) =
        (1 / 2 : ℝ) * (P i i + P (i + 1) (i + 1)) -
          (1 / 4 : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) := fun i ↦ by
    have hadj := TauCeti.cycleGraph_adj_add_one hn i
    rw [hedge i (i + 1) hadj, mpEffectiveResistance_cycleGraph_adj hn hadj]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hshift : ∑ i : Fin n, P (i + 1) (i + 1) = ∑ i : Fin n, P i i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ (fun _ ↦ rfl)
  have htr : ∑ i : Fin n, P i i = P.trace := rfl
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hshift, htr]
  field_simp [hn_ne]
  ring

private lemma sum_edgeSet_averagingMatrix_pinv {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : ∑ i : Fin n, x i = 0) :
    ∑ e : (cycleGraph n).edgeSet,
        (averagingMatrix e.1 *ᵥ x) ⬝ᵥ
          ((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec
            (averagingMatrix e.1 *ᵥ x) =
      (n : ℝ) *
          (x ⬝ᵥ
            ((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec x) -
        (x ⬝ᵥ x) +
        ((n : ℝ) - 1) / (4 * (n : ℝ)) *
          (x ⬝ᵥ ((cycleGraph n).resistorNetwork 1).laplacianMatrix.mulVec x) := by
  set N := (cycleGraph n).resistorNetwork 1
  set P := N.laplacianMatrix.hermitianPseudoInverse
  have hterm : ∀ e : (cycleGraph n).edgeSet,
      (averagingMatrix e.1 *ᵥ x) ⬝ᵥ P.mulVec (averagingMatrix e.1 *ᵥ x) =
        (x ⬝ᵥ P.mulVec x) - x ⬝ᵥ (rankOnePairSym2 e.1).mulVec (P.mulVec x) +
          ((n : ℝ) - 1) / (4 * (n : ℝ)) * (x ⬝ᵥ (rankOnePairSym2 e.1).mulVec x) := fun e ↦ by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      let α : ℝ := (x u - x v) / 2
      have hadj : (cycleGraph n).Adj u v := he
      have havg : averagingMatrix s(u, v) *ᵥ x = x - α • unitDemand u v :=
        averagingMatrix_mulVec_sub_self u v x
      have hcomm : unitDemand u v ⬝ᵥ P.mulVec x = x ⬝ᵥ P.mulVec (unitDemand u v) := by
        rw [dotProduct_pinv_mulVec_comm N, dotProduct_comm]
      have hmid : 2 * α * (unitDemand u v ⬝ᵥ P.mulVec x) =
          x ⬝ᵥ (rankOnePairSym2 s(u, v)).mulVec (P.mulVec x) := by
        have hdu : unitDemand u v ⬝ᵥ P.mulVec x = (P.mulVec x) u - (P.mulVec x) v := by
          rw [dotProduct_comm]
          simpa [dotProduct] using sum_mul_unitDemand (P.mulVec x) u v
        rw [rankOnePairSym2_mk, dotProduct_rankOnePair_mulVec_right, hdu]
        dsimp only [α]
        ring
      have hreff : α ^ 2 * (unitDemand u v ⬝ᵥ P.mulVec (unitDemand u v)) =
          ((n : ℝ) - 1) / (4 * (n : ℝ)) * (x ⬝ᵥ (rankOnePairSym2 s(u, v)).mulVec x) := by
        change α ^ 2 * N.mpEffectiveResistance u v = _
        rw [mpEffectiveResistance_cycleGraph_adj hn hadj, rankOnePairSym2_mk,
          dotProduct_rankOnePair_mulVec]
        dsimp only [α]
        ring
      rw [havg, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, ← hcomm, ← hmid, ← hreff]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, card_edgeSet_cycleGraph hn, nsmul_eq_mul, ← Finset.mul_sum]
  dsimp only [P, N]
  rw [← dotProduct_laplacianMatrix_mulVec_right (cycleGraph n) x _,
    ← dotProduct_laplacianMatrix_mulVec_right (cycleGraph n) x x,
    laplacianMatrix_mulVec_pinv_of_sum_zero hn hx]

/-- One-step recurrence for `unitResEnergy n t` (`3 ≤ n`). -/
theorem unitResEnergy_succ {n : ℕ} (hn : 3 ≤ n) (t : ℕ) :
    unitResEnergy n (t + 1) - unitResEnergy n t =
      -((n : ℝ))⁻¹ * unitEnergy n t +
        ((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.trace / (n : ℝ) -
        ((n : ℝ) - 1) / (4 * (n : ℝ)) +
        ((n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) *
          ∫ ω, centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
              ((cycleGraph n).resistorNetwork 1).laplacianMatrix.mulVec
                (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω)
            ∂processMeasure (cycleGraph n) := by
  have : NeZero n := ⟨by omega⟩
  have hconn := cycleGraph_connected_of_three_le hn
  have h2 : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  have hprob : IsProbabilityMeasure (processMeasure (cycleGraph n)) :=
    isProbabilityMeasure_processMeasure hconn h2
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let N := (cycleGraph n).resistorNetwork 1
  let L := N.laplacianMatrix
  let P := L.hermitianPseudoInverse
  rw [unitResEnergy_def,
    integral_step_centeredLoadVec hconn h2 (fun _ ↦ 1) t (fun x ↦ x ⬝ᵥ P.mulVec x)]
  have hcardE : (Fintype.card (cycleGraph n).edgeSet : ℝ) = (n : ℝ) := by
    exact_mod_cast card_edgeSet_cycleGraph hn
  have hterm : ∀ e : (cycleGraph n).edgeSet,
      (∫ ω, (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω +
          (1 : ℝ) • edgeCenteredVec e.1) ⬝ᵥ
          P.mulVec (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω +
            (1 : ℝ) • edgeCenteredVec e.1)
          ∂processMeasure (cycleGraph n)) =
        (∫ ω, (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) ⬝ᵥ
            P.mulVec (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω)
            ∂processMeasure (cycleGraph n)) +
          (edgeCenteredVec e.1 ⬝ᵥ P.mulVec (edgeCenteredVec e.1)) := fun e ↦ by
    let ψ : Fin n → ℝ := averagingMatrix e.1 *ᵥ (P.mulVec (edgeCenteredVec e.1))
    let c : ℝ := edgeCenteredVec e.1 ⬝ᵥ P.mulVec (edgeCenteredVec e.1)
    have hexp : ∀ ω : ℕ → (cycleGraph n).edgeSet,
        (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω +
            (1 : ℝ) • edgeCenteredVec e.1) ⬝ᵥ
            P.mulVec (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω +
              (1 : ℝ) • edgeCenteredVec e.1) =
          (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) ⬝ᵥ
            P.mulVec (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) +
            2 * (ψ ⬝ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) + c := fun ω ↦ by
      have hcross : (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) ⬝ᵥ
            P.mulVec (edgeCenteredVec e.1) =
          ψ ⬝ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω := by
        rw [dotProduct_comm, dotProduct_averagingMatrix_mulVec]
      have hcomm : edgeCenteredVec e.1 ⬝ᵥ
            P.mulVec (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) =
          ψ ⬝ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω := by
        rw [dotProduct_pinv_mulVec_comm N, ← hcross, dotProduct_comm]
      rw [one_smul, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross,
        hcomm]
      dsimp only [c]
      ring
    have hint1 :
        Integrable
          (fun ω ↦ (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) ⬝ᵥ
            P.mulVec (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω))
          (processMeasure (cycleGraph n)) :=
      integrable_comp_centeredLoadVec hconn h2 (fun _ ↦ 1) t
        (fun x ↦ (averagingMatrix e.1 *ᵥ x) ⬝ᵥ P.mulVec (averagingMatrix e.1 *ᵥ x))
    have hint2 :
        Integrable (fun ω ↦ 2 * (ψ ⬝ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω))
          (processMeasure (cycleGraph n)) :=
      integrable_comp_centeredLoadVec hconn h2 (fun _ ↦ 1) t (fun x ↦ 2 * (ψ ⬝ᵥ x))
    have hint12 :
        Integrable
          (fun ω ↦
            (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) ⬝ᵥ
              P.mulVec (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) +
            2 * (ψ ⬝ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω))
          (processMeasure (cycleGraph n)) := hint1.add hint2
    have hint3 : Integrable (fun _ : ℕ → (cycleGraph n).edgeSet ↦ c)
        (processMeasure (cycleGraph n)) := integrable_const c
    simp_rw [hexp]
    rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const_mul,
      integral_dotProduct_centeredLoadVec_cycleGraph_eq_zero hn (fun _ ↦ 1) t ψ, mul_zero,
      add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  dsimp only [P, L, N]
  rw [sum_edgeSet_edgeCenteredVec_pinv hn]
  rw [← integral_finsetSum _ fun e _ ↦
    integrable_comp_centeredLoadVec hconn h2 (fun _ ↦ 1) t
      (fun x ↦ (averagingMatrix e.1 *ᵥ x) ⬝ᵥ
        ((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec
          (averagingMatrix e.1 *ᵥ x))]
  have hpt : ∀ ω : ℕ → (cycleGraph n).edgeSet,
      (∑ e : (cycleGraph n).edgeSet,
          (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) ⬝ᵥ
            P.mulVec (averagingMatrix e.1 *ᵥ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω)) =
        (n : ℝ) * (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
            P.mulVec (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω)) -
          (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
            centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω) +
          ((n : ℝ) - 1) / (4 * (n : ℝ)) *
            (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
              L.mulVec (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω)) := fun ω ↦
    sum_edgeSet_averagingMatrix_pinv hn (sum_centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω)
  dsimp only [P, L, N] at hpt
  have hintU :
      Integrable
        (fun ω ↦ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
          P.mulVec (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω))
        (processMeasure (cycleGraph n)) :=
    integrable_comp_centeredLoadVec hconn h2 (fun _ ↦ 1) t (fun x ↦ x ⬝ᵥ P.mulVec x)
  have hintS :
      Integrable
        (fun ω ↦ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
          centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω)
        (processMeasure (cycleGraph n)) :=
    integrable_comp_centeredLoadVec hconn h2 (fun _ ↦ 1) t (fun x ↦ x ⬝ᵥ x)
  have hintUS :
      Integrable
        (fun ω ↦ (n : ℝ) * (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
            P.mulVec (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω)) -
          (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
            centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω))
        (processMeasure (cycleGraph n)) := (hintU.const_mul (n : ℝ)).sub hintS
  have hintL :
      Integrable
        (fun ω ↦ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
          L.mulVec (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω))
        (processMeasure (cycleGraph n)) :=
    integrable_comp_centeredLoadVec hconn h2 (fun _ ↦ 1) t (fun x ↦ x ⬝ᵥ L.mulVec x)
  simp_rw [hpt]
  rw [integral_add hintUS (hintL.const_mul _),
    integral_sub (hintU.const_mul (n : ℝ)) hintS, integral_const_mul, integral_const_mul,
    ← unitResEnergy_def, ← unitEnergy_eq_integral_dotProduct hn t, hcardE]
  change (n : ℝ)⁻¹ * ((n : ℝ) * unitResEnergy n t - unitEnergy n t +
      ((n : ℝ) - 1) / (4 * (n : ℝ)) * _ + (P.trace - ((n : ℝ) - 1) / 4)) -
    unitResEnergy n t = _
  field_simp [hn_ne]
  ring

/-- Exact step recurrence for `lyapunovEnergy n t`: the Dirichlet energy term cancels
identically. -/
theorem lyapunovEnergy_succ {n : ℕ} (hn : 3 ≤ n) (t : ℕ) :
    lyapunovEnergy n (t + 1) - lyapunovEnergy n t =
      (n : ℝ)⁻¹ *
        (((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.trace -
          ((n : ℝ) - 1) / (2 * (n : ℝ)) - unitEnergy n t) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := unitResEnergy_succ hn t
  have h2 := unitEnergy_succ hn t
  rw [lyapunovEnergy_def, lyapunovEnergy_def]
  have hcomb :
      (unitResEnergy n (t + 1) + ((n : ℝ) - 1) / (2 * (n : ℝ)) * unitEnergy n (t + 1)) -
        (unitResEnergy n t + ((n : ℝ) - 1) / (2 * (n : ℝ)) * unitEnergy n t) =
      (unitResEnergy n (t + 1) - unitResEnergy n t) +
        ((n : ℝ) - 1) / (2 * (n : ℝ)) * (unitEnergy n (t + 1) - unitEnergy n t) := by ring
  rw [hcomb, h1, h2]
  field_simp [hn_ne]
  ring

private noncomputable def cycleEigenvalue (n : ℕ) (k : Fin n) : ℝ :=
  2 - 2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq n k : ℝ) / (n : ℝ))

private lemma cycleEigenvalue_eq_sin_sq (n : ℕ) (k : Fin n) :
    cycleEigenvalue n k =
      4 * (Real.sin (Real.pi * (SimpleGraph.cycleFourierFreq n k : ℝ) / (n : ℝ))) ^ 2 := by
  have hmul : 2 * (Real.pi * (SimpleGraph.cycleFourierFreq n k : ℝ) / (n : ℝ)) =
      2 * Real.pi * (SimpleGraph.cycleFourierFreq n k : ℝ) / (n : ℝ) := by ring
  rw [cycleEigenvalue, Real.sin_sq_eq_half_sub, hmul]
  ring

private lemma cycleEigenvalue_nonneg (n : ℕ) (k : Fin n) : 0 ≤ cycleEigenvalue n k := by
  rw [cycleEigenvalue_eq_sin_sq]
  positivity

private lemma resistorNetwork_laplacianMatrix_mulVec_cycleFourierBasis {n : ℕ} (hn : 3 ≤ n)
    (k : Fin n) :
    ((cycleGraph n).resistorNetwork 1).laplacianMatrix *ᵥ ⇑(SimpleGraph.cycleFourierBasis n k) =
      cycleEigenvalue n k • ⇑(SimpleGraph.cycleFourierBasis n k) := by
  let sc : ℝ :=
    if k.val = 0 ∨ 2 * k.val = n then 1 / Real.sqrt (n : ℝ) else Real.sqrt (2 / (n : ℝ))
  have hcoe : (⇑(SimpleGraph.cycleFourierBasis n k) : Fin n → ℝ) =
      sc • ⇑(SimpleGraph.cycleFourierVec n k) := by
    ext v
    rw [SimpleGraph.cycleFourierBasis_apply]
    rfl
  have hadj : (cycleGraph n).adjMatrix ℝ *ᵥ ⇑(SimpleGraph.cycleFourierBasis n k) =
      (2 * Real.cos (2 * Real.pi * (SimpleGraph.cycleFourierFreq n k : ℝ) / (n : ℝ))) •
        ⇑(SimpleGraph.cycleFourierBasis n k) := by
    rw [hcoe, Matrix.mulVec_smul, SimpleGraph.adjMatrix_mulVec_cycleFourierVec hn k, smul_comm]
  rw [resistorNetwork_one_laplacianMatrix_eq, SimpleGraph.lapMatrix, Matrix.sub_mulVec,
    (SimpleGraph.isRegularOfDegree_cycleGraph hn).degMatrix_eq ℝ, Matrix.natCast_mulVec, hadj]
  ext v
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cycleEigenvalue, Nat.cast_ofNat]
  ring

private lemma cycleFourierFreq_eq_zero_iff {n : ℕ} [NeZero n] (k : Fin n) :
    SimpleGraph.cycleFourierFreq n k = 0 ↔ k = 0 := by
  rw [SimpleGraph.cycleFourierFreq_apply]
  have hklt := k.isLt
  by_cases hk : 2 * k.val ≤ n
  · simp only [hk, ↓reduceIte]
    exact ⟨fun h ↦ Fin.ext h, fun h ↦ by simp [h]⟩
  · simp only [hk, ↓reduceIte, Fin.ext_iff, Fin.val_zero]
    omega

private lemma dotProduct_cycleFourierBasis_zero_of_sum_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {x : Fin n → ℝ} (hx : ∑ i : Fin n, x i = 0) :
    x ⬝ᵥ ⇑(SimpleGraph.cycleFourierBasis n 0) = 0 := by
  have hn_pos : 0 < n := by omega
  have h0 : (0 : Fin n) = ⟨0, hn_pos⟩ := rfl
  have hconst : ∀ i : Fin n,
      SimpleGraph.cycleFourierBasis n 0 i = 1 / Real.sqrt (n : ℝ) := fun i ↦ by
    rw [SimpleGraph.cycleFourierBasis_apply]
    simp only [true_or, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, h0,
      SimpleGraph.cycleFourierVec_zero hn_pos, mul_one]
  simp_rw [dotProduct, hconst, ← Finset.sum_mul, hx, zero_mul]

private lemma inv_cycleEigenvalue_le_of_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) {k : Fin n}
    (hk : k ≠ 0) :
    (cycleEigenvalue n k)⁻¹ ≤ (n : ℝ) ^ 2 / 16 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hf_ne : SimpleGraph.cycleFourierFreq n k ≠ 0 := fun h ↦
    hk ((cycleFourierFreq_eq_zero_iff k).mp h)
  have hf1 : (1 : ℝ) ≤ (SimpleGraph.cycleFourierFreq n k : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hf_ne
  have hf2 : 2 * (SimpleGraph.cycleFourierFreq n k : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast SimpleGraph.two_mul_cycleFourierFreq_le k
  let f : ℝ := (SimpleGraph.cycleFourierFreq n k : ℝ)
  have hx0 : 0 ≤ Real.pi * f / (n : ℝ) := by positivity
  have hxpi : Real.pi * f / (n : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hn_pos zero_lt_two]
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin hx0 hxpi
  have hlin : 2 / Real.pi * (Real.pi * f / (n : ℝ)) = 2 * f / (n : ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [hlin] at hsin
  have hsq : (2 * f / (n : ℝ)) ^ 2 ≤ (Real.sin (Real.pi * f / (n : ℝ))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  have hlam : 16 / (n : ℝ) ^ 2 ≤ cycleEigenvalue n k := by
    rw [cycleEigenvalue_eq_sin_sq]
    change 16 / (n : ℝ) ^ 2 ≤ 4 * (Real.sin (Real.pi * f / (n : ℝ))) ^ 2
    have hf1_sq : (1 : ℝ) ≤ f ^ 2 := by nlinarith
    calc 16 / (n : ℝ) ^ 2 ≤ 16 * f ^ 2 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = 4 * (2 * f / (n : ℝ)) ^ 2 := by ring
      _ ≤ 4 * (Real.sin (Real.pi * f / (n : ℝ))) ^ 2 := by linarith
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 16 / (n : ℝ) ^ 2) hlam
  simpa [one_div_div] using hinv

private lemma sum_sq_dotProduct_cycleFourierBasis {n : ℕ} (x : Fin n → ℝ) :
    ∑ k : Fin n, (x ⬝ᵥ ⇑(SimpleGraph.cycleFourierBasis n k)) ^ 2 = x ⬝ᵥ x := by
  have hparseval :=
    (SimpleGraph.cycleFourierBasis n).sum_sq_norm_inner_right (WithLp.toLp 2 x)
  have hnorm_sq : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hterm : ∀ k : Fin n,
      ‖inner ℝ (SimpleGraph.cycleFourierBasis n k) (WithLp.toLp 2 x)‖ ^ 2 =
        (x ⬝ᵥ ⇑(SimpleGraph.cycleFourierBasis n k)) ^ 2 := fun k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm] at hparseval
  exact hparseval.trans hnorm_sq

/-- Spectral upper bound `unitResEnergy n t ≤ (n² / 16) * unitEnergy n t` (`3 ≤ n`). -/
theorem unitResEnergy_le {n : ℕ} (hn : 3 ≤ n) (t : ℕ) :
    unitResEnergy n t ≤ ((n : ℝ) ^ 2 / 16) * unitEnergy n t := by
  have : NeZero n := ⟨by omega⟩
  let N := (cycleGraph n).resistorNetwork 1
  have hpt : ∀ x : Fin n → ℝ, ∑ i : Fin n, x i = 0 →
      x ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec x ≤
        ((n : ℝ) ^ 2 / 16) * (x ⬝ᵥ x) := fun x hx ↦ by
    rw [Matrix.IsHermitian.dotProduct_hermitianPseudoInverse_mulVec_eq_of_orthonormalBasis
      N.isHermitian_laplacianMatrix (SimpleGraph.cycleFourierBasis n) (cycleEigenvalue n)
      (resistorNetwork_laplacianMatrix_mulVec_cycleFourierBasis hn)]
    have hle : ∀ k : Fin n,
        (cycleEigenvalue n k)⁻¹ * (x ⬝ᵥ ⇑(SimpleGraph.cycleFourierBasis n k)) ^ 2 ≤
          ((n : ℝ) ^ 2 / 16) * (x ⬝ᵥ ⇑(SimpleGraph.cycleFourierBasis n k)) ^ 2 := fun k ↦ by
      by_cases hk : k = 0
      · subst hk
        rw [dotProduct_cycleFourierBasis_zero_of_sum_zero hn hx]
        simp
      · exact mul_le_mul_of_nonneg_right (inv_cycleEigenvalue_le_of_ne_zero hn hk) (sq_nonneg _)
    calc ∑ k : Fin n, (cycleEigenvalue n k)⁻¹ * (x ⬝ᵥ ⇑(SimpleGraph.cycleFourierBasis n k)) ^ 2
        ≤ ∑ k : Fin n, ((n : ℝ) ^ 2 / 16) * (x ⬝ᵥ ⇑(SimpleGraph.cycleFourierBasis n k)) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hle k
      _ = ((n : ℝ) ^ 2 / 16) * ∑ k : Fin n, (x ⬝ᵥ ⇑(SimpleGraph.cycleFourierBasis n k)) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = ((n : ℝ) ^ 2 / 16) * (x ⬝ᵥ x) := by rw [sum_sq_dotProduct_cycleFourierBasis x]
  have hconn := cycleGraph_connected_of_three_le hn
  have h2 : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
  have hintL : Integrable
      (fun ω ↦ centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
        N.laplacianMatrix.hermitianPseudoInverse.mulVec
          (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω))
      (processMeasure (cycleGraph n)) :=
    integrable_comp_centeredLoadVec hconn h2 (fun _ ↦ 1) t
      (fun x ↦ x ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec x)
  have hintR : Integrable
      (fun ω ↦ ((n : ℝ) ^ 2 / 16) *
        (centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω ⬝ᵥ
          centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω))
      (processMeasure (cycleGraph n)) :=
    (integrable_comp_centeredLoadVec hconn h2 (fun _ ↦ 1) t (fun x ↦ x ⬝ᵥ x)).const_mul _
  rw [unitResEnergy_def, unitEnergy_eq_integral_dotProduct hn t, ← integral_const_mul]
  exact integral_mono hintL hintR fun ω ↦
    hpt _ (sum_centeredLoadVec (cycleGraph n) (fun _ ↦ 1) t ω)

private lemma trace_laplacianPseudoInverse_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.trace =
      ∑ k : Fin n, (cycleEigenvalue n k)⁻¹ := by
  let N := (cycleGraph n).resistorNetwork 1
  rw [Matrix.IsHermitian.hermitianPseudoInverse_eq_of_orthonormalBasis
    N.isHermitian_laplacianMatrix (SimpleGraph.cycleFourierBasis n) (cycleEigenvalue n)
    (resistorNetwork_laplacianMatrix_mulVec_cycleFourierBasis hn),
    Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  have hnorm : (Matrix.vecMulVec ⇑(SimpleGraph.cycleFourierBasis n k)
      ⇑(SimpleGraph.cycleFourierBasis n k)).trace = 1 := by
    have hinner : inner ℝ (SimpleGraph.cycleFourierBasis n k)
        (SimpleGraph.cycleFourierBasis n k) = 1 := by
      rw [real_inner_self_eq_norm_sq, (SimpleGraph.cycleFourierBasis n).orthonormal.1 k, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hinner
    simpa [Matrix.trace, Matrix.vecMulVec_apply, dotProduct] using hinner
  rw [hnorm, mul_one]

/-- Trace lower bound on `cycleGraph n` (`3 ≤ n`): `tr(L⁺) - (n - 1) / (2n) ≥ n² / 40`. -/
theorem trace_laplacianPseudoInverse_cycleGraph_sub_ge {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ 2 / 40 ≤
      ((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.trace -
        ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
  rw [trace_laplacianPseudoInverse_cycleGraph hn]
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have h0 : cycleEigenvalue 3 0 = 0 := by simp [cycleEigenvalue]
    have h1 : cycleEigenvalue 3 1 = 3 := by
      have hf : SimpleGraph.cycleFourierFreq 3 1 = 1 := by simp [SimpleGraph.cycleFourierFreq_apply]
      rw [cycleEigenvalue, hf]
      have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
        push_cast; ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have h2 : cycleEigenvalue 3 2 = 3 := by
      have hf : SimpleGraph.cycleFourierFreq 3 2 = 1 := by simp [SimpleGraph.cycleFourierFreq_apply]
      rw [cycleEigenvalue, hf]
      have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
        push_cast; ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    rw [Fin.sum_univ_three, h0, h1, h2]
    norm_num
  · have hn4' : 4 ≤ n := hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let k₁ : Fin n := ⟨1, by omega⟩
    let k₂ : Fin n := ⟨n - 1, by omega⟩
    have hne : k₁ ≠ k₂ := by
      intro h
      have := congrArg Fin.val h
      dsimp only [k₁, k₂] at this
      omega
    have hf1 : SimpleGraph.cycleFourierFreq n k₁ = 1 := by
      simp [SimpleGraph.cycleFourierFreq_apply, k₁, show 2 * 1 ≤ n by omega]
    have hf2 : SimpleGraph.cycleFourierFreq n k₂ = 1 := by
      have hnot : ¬ 2 * (n - 1) ≤ n := by omega
      simp [SimpleGraph.cycleFourierFreq_apply, k₂, hnot]
      omega
    have hmode : ∀ k : Fin n, SimpleGraph.cycleFourierFreq n k = 1 →
        (n : ℝ) ^ 2 / (4 * Real.pi ^ 2) ≤ (cycleEigenvalue n k)⁻¹ := fun k hf ↦ by
      rw [cycleEigenvalue_eq_sin_sq, hf, Nat.cast_one, mul_one]
      have harg_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
      have harg_lt : Real.pi / (n : ℝ) < Real.pi :=
        div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
      have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
      have hlam_pos : 0 < 4 * (Real.sin (Real.pi / (n : ℝ))) ^ 2 := by positivity
      have habs : |Real.sin (Real.pi / (n : ℝ))| ≤ |Real.pi / (n : ℝ)| := Real.abs_sin_le_abs
      have hsin_le : (Real.sin (Real.pi / (n : ℝ))) ^ 2 ≤ (Real.pi / (n : ℝ)) ^ 2 :=
        sq_le_sq.mpr habs
      have hlam_le : 4 * (Real.sin (Real.pi / (n : ℝ))) ^ 2 ≤ 4 * Real.pi ^ 2 / (n : ℝ) ^ 2 := by
        calc 4 * (Real.sin (Real.pi / (n : ℝ))) ^ 2 ≤ 4 * (Real.pi / (n : ℝ)) ^ 2 := by linarith
          _ = 4 * Real.pi ^ 2 / (n : ℝ) ^ 2 := by ring
      have hinv := inv_anti₀ hlam_pos hlam_le
      simpa [one_div_div] using hinv
    have hsub : ({k₁, k₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_ge : (n : ℝ) ^ 2 / (2 * Real.pi ^ 2) ≤ ∑ k : Fin n, (cycleEigenvalue n k)⁻¹ := by
      calc (n : ℝ) ^ 2 / (2 * Real.pi ^ 2)
          = (n : ℝ) ^ 2 / (4 * Real.pi ^ 2) + (n : ℝ) ^ 2 / (4 * Real.pi ^ 2) := by ring
        _ ≤ (cycleEigenvalue n k₁)⁻¹ + (cycleEigenvalue n k₂)⁻¹ :=
            add_le_add (hmode k₁ hf1) (hmode k₂ hf2)
        _ = ∑ k ∈ ({k₁, k₂} : Finset (Fin n)), (cycleEigenvalue n k)⁻¹ := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ k : Fin n, (cycleEigenvalue n k)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
              inv_nonneg.mpr (cycleEigenvalue_nonneg n k)
    have hpi : 2 * Real.pi ^ 2 ≤ 20 := by
      have hlt : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    have htrace_20 : (n : ℝ) ^ 2 / 20 ≤ ∑ k : Fin n, (cycleEigenvalue n k)⁻¹ := by
      have hdiv : (n : ℝ) ^ 2 / 20 ≤ (n : ℝ) ^ 2 / (2 * Real.pi ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hpi
      exact hdiv.trans hsum_ge
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4'
    have hpoly : (n : ℝ) ^ 2 / 40 + ((n : ℝ) - 1) / (2 * (n : ℝ)) ≤ (n : ℝ) ^ 2 / 20 := by
      rw [← sub_nonneg]
      have hid : (n : ℝ) ^ 2 / 20 - ((n : ℝ) ^ 2 / 40 + ((n : ℝ) - 1) / (2 * (n : ℝ))) =
          ((n : ℝ) ^ 3 - 20 * (n : ℝ) + 20) / (40 * (n : ℝ)) := by
        field_simp [hn_pos.ne']
        ring
      rw [hid]
      refine div_nonneg ?_ (by positivity)
      rcases eq_or_lt_of_le hn4' with rfl | hn5
      · norm_num
      · have hn_ge5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
        nlinarith
    linarith

/-- For `3 ≤ n` and `t ≥ n ^ 3`, `unitEnergy n t ≥ n ^ 2 / 80`. -/
theorem unitEnergy_ge_of_ge_cube {n : ℕ} (hn : 3 ≤ n) {t : ℕ} (ht : n ^ 3 ≤ t) :
    (n : ℝ) ^ 2 / 80 ≤ unitEnergy n t := by
  by_contra hlt
  push Not at hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hstep : ∀ s < t, (n : ℝ) / 80 ≤ lyapunovEnergy n (s + 1) - lyapunovEnergy n s :=
    fun s hs ↦ by
      have hmono : unitEnergy n s ≤ unitEnergy n t := unitEnergy_mono_le hn hs.le
      have htrace := trace_laplacianPseudoInverse_cycleGraph_sub_ge hn
      have hdiff : (n : ℝ) ^ 2 / 80 ≤
          ((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.trace -
            ((n : ℝ) - 1) / (2 * (n : ℝ)) - unitEnergy n s := by linarith
      rw [lyapunovEnergy_succ hn s]
      calc (n : ℝ) / 80 = (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 / 80) := by field_simp [hn_pos.ne']
        _ ≤ (n : ℝ)⁻¹ *
            (((cycleGraph n).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.trace -
              ((n : ℝ) - 1) / (2 * (n : ℝ)) - unitEnergy n s) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
  have hlin : ∀ s : ℕ, s ≤ t → (s : ℝ) * ((n : ℝ) / 80) ≤ lyapunovEnergy n s := fun s hs ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      have hs' : s ≤ t := by omega
      have h1 := ih hs'
      have h2 := hstep s (by omega)
      push_cast
      linarith
  have hlower : (t : ℝ) * ((n : ℝ) / 80) ≤ lyapunovEnergy n t := hlin t le_rfl
  have hupper : lyapunovEnergy n t < ((n : ℝ) ^ 2 / 16 + 1) * ((n : ℝ) ^ 2 / 80) := by
    have hcoeff : ((n : ℝ) - 1) / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc lyapunovEnergy n t
        = unitResEnergy n t + ((n : ℝ) - 1) / (2 * (n : ℝ)) * unitEnergy n t :=
          lyapunovEnergy_def n t
      _ ≤ ((n : ℝ) ^ 2 / 16) * unitEnergy n t + 1 * unitEnergy n t :=
          add_le_add (unitResEnergy_le hn t)
            (mul_le_mul_of_nonneg_right hcoeff (unitEnergy_nonneg n t))
      _ = ((n : ℝ) ^ 2 / 16 + 1) * unitEnergy n t := by ring
      _ < ((n : ℝ) ^ 2 / 16 + 1) * ((n : ℝ) ^ 2 / 80) :=
          mul_lt_mul_of_pos_left hlt (by positivity)
  have htcube : (n : ℝ) ^ 3 ≤ (t : ℝ) := by exact_mod_cast ht
  have hcube : (n : ℝ) ^ 3 * ((n : ℝ) / 80) ≤ (t : ℝ) * ((n : ℝ) / 80) :=
    mul_le_mul_of_nonneg_right htcube (by positivity)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- **Second-moment lower bound on the cycle graph `cycleGraph n` (`3 ≤ n`)**: for any `δ ≥ 0`,
any arrival sequence satisfying `δ ≤ w s` for all `s`, and any `t ≥ n ^ 3`, there exists a pair of
distinct vertices `u ≠ v` with `E[(X_u(t) - X_v(t))²] ≥ δ² * n / 40`. -/
theorem exists_pair_cycleGraph_second_moment_ge {n : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    {w : ℕ → ℝ} (hw : ∀ s, δ ≤ w s) {t : ℕ} (ht : n ^ 3 ≤ t) :
    ∃ u v : Fin n, u ≠ v ∧
      δ ^ 2 * (n : ℝ) / 40 ≤
        ∫ ω, (centeredLoadVec (cycleGraph n) w t ω u - centeredLoadVec (cycleGraph n) w t ω v) ^ 2
          ∂processMeasure (cycleGraph n) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_⟩
    · intro h
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
    · simp only [zero_pow two_ne_zero, zero_mul, zero_div]
      exact integral_nonneg fun _ ↦ sq_nonneg _
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hconn := cycleGraph_connected_of_three_le hn
    have h2 : 2 ≤ Fintype.card (Fin n) := by simpa using (by omega : 2 ≤ n)
    have hw_energy : δ ^ 2 * ((n : ℝ) ^ 2 / 80) ≤
        ∫ ω, ∑ i : Fin n, centeredLoadVec (cycleGraph n) w t ω i ^ 2
          ∂processMeasure (cycleGraph n) := by
      have hsum_cmp : δ ^ 2 * unitEnergy n t ≤
          ∑ i : Fin n, secondMomentQuad (cycleGraph n) w t (Pi.single i 1) := by
        rw [unitEnergy_def, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦
          secondMomentQuad_cycleGraph_ge_sq_mul_unit hn hδ hw t (Pi.single i 1)
      have hsingle : ∀ i : Fin n,
          secondMomentQuad (cycleGraph n) w t (Pi.single i 1) =
            ∫ ω, centeredLoadVec (cycleGraph n) w t ω i ^ 2 ∂processMeasure (cycleGraph n) :=
        fun i ↦ by
          rw [secondMomentQuad_def]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          rw [dotProduct_single_one]
      simp_rw [hsingle] at hsum_cmp
      rw [← integral_finsetSum _ fun i _ ↦
        integrable_comp_centeredLoadVec hconn h2 w t (fun x ↦ x i ^ 2)] at hsum_cmp
      have hlb : δ ^ 2 * ((n : ℝ) ^ 2 / 80) ≤ δ ^ 2 * unitEnergy n t :=
        mul_le_mul_of_nonneg_left (unitEnergy_ge_of_ge_cube hn ht) (sq_nonneg δ)
      exact hlb.trans hsum_cmp
    have hid : ∀ x : Fin n → ℝ, ∑ i : Fin n, x i = 0 →
        ∑ u : Fin n, ∑ v : Fin n, (x u - x v) ^ 2 = 2 * (n : ℝ) * ∑ i : Fin n, x i ^ 2 :=
      fun x hx ↦ by
        have hexp : ∀ u v : Fin n, (x u - x v) ^ 2 = x u ^ 2 - 2 * (x u * x v) + x v ^ 2 :=
          fun _ _ ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
          hx, zero_mul, mul_zero, sub_zero]
        ring
    have hint_pair : ∀ u v : Fin n,
        Integrable
          (fun ω ↦ (centeredLoadVec (cycleGraph n) w t ω u -
            centeredLoadVec (cycleGraph n) w t ω v) ^ 2)
          (processMeasure (cycleGraph n)) := fun u v ↦
      integrable_comp_centeredLoadVec hconn h2 w t (fun x ↦ (x u - x v) ^ 2)
    have htotal : δ ^ 2 * (n : ℝ) ^ 3 / 40 ≤
        ∑ u : Fin n, ∑ v : Fin n,
          ∫ ω, (centeredLoadVec (cycleGraph n) w t ω u - centeredLoadVec (cycleGraph n) w t ω v) ^ 2
            ∂processMeasure (cycleGraph n) := by
      have hsum_int :
          (∑ u : Fin n, ∑ v : Fin n,
              ∫ ω, (centeredLoadVec (cycleGraph n) w t ω u -
                  centeredLoadVec (cycleGraph n) w t ω v) ^ 2
                ∂processMeasure (cycleGraph n)) =
            2 * (n : ℝ) * ∫ ω, ∑ i : Fin n, centeredLoadVec (cycleGraph n) w t ω i ^ 2
              ∂processMeasure (cycleGraph n) := by
        have hinner : ∀ u : Fin n,
            (∑ v : Fin n,
                ∫ ω, (centeredLoadVec (cycleGraph n) w t ω u -
                    centeredLoadVec (cycleGraph n) w t ω v) ^ 2
                  ∂processMeasure (cycleGraph n)) =
              ∫ ω, ∑ v : Fin n,
                  (centeredLoadVec (cycleGraph n) w t ω u -
                    centeredLoadVec (cycleGraph n) w t ω v) ^ 2
                ∂processMeasure (cycleGraph n) := fun u ↦
          (integral_finsetSum _ fun v _ ↦ hint_pair u v).symm
        simp_rw [hinner]
        rw [← integral_finsetSum _ fun u _ ↦
            integrable_comp_centeredLoadVec hconn h2 w t
              (fun x ↦ ∑ v : Fin n, (x u - x v) ^ 2),
          ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        exact hid _ (sum_centeredLoadVec (cycleGraph n) w t ω)
      rw [hsum_int]
      have hn_nonneg : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
      calc δ ^ 2 * (n : ℝ) ^ 3 / 40
          = 2 * (n : ℝ) * (δ ^ 2 * ((n : ℝ) ^ 2 / 80)) := by ring
        _ ≤ 2 * (n : ℝ) *
            ∫ ω, ∑ i : Fin n, centeredLoadVec (cycleGraph n) w t ω i ^ 2
              ∂processMeasure (cycleGraph n) := mul_le_mul_of_nonneg_left hw_energy hn_nonneg
    by_contra hno
    push Not at hno
    have hall : ∀ u v : Fin n,
        ∫ ω, (centeredLoadVec (cycleGraph n) w t ω u - centeredLoadVec (cycleGraph n) w t ω v) ^ 2
          ∂processMeasure (cycleGraph n) < δ ^ 2 * (n : ℝ) / 40 := fun u v ↦ by
      by_cases huv : u = v
      · subst huv
        simp only [sub_self, zero_pow two_ne_zero, integral_zero]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        positivity
      · exact hno u v huv
    have hlt_sum :
        (∑ u : Fin n, ∑ v : Fin n,
            ∫ ω, (centeredLoadVec (cycleGraph n) w t ω u -
                centeredLoadVec (cycleGraph n) w t ω v) ^ 2
              ∂processMeasure (cycleGraph n)) <
          δ ^ 2 * (n : ℝ) ^ 3 / 40 := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hinner_lt : ∀ u : Fin n,
          (∑ v : Fin n,
              ∫ ω, (centeredLoadVec (cycleGraph n) w t ω u -
                  centeredLoadVec (cycleGraph n) w t ω v) ^ 2
                ∂processMeasure (cycleGraph n)) <
            (n : ℝ) * (δ ^ 2 * (n : ℝ) / 40) := fun u ↦ by
        calc (∑ v : Fin n,
                ∫ ω, (centeredLoadVec (cycleGraph n) w t ω u -
                    centeredLoadVec (cycleGraph n) w t ω v) ^ 2
                  ∂processMeasure (cycleGraph n))
            < ∑ _v : Fin n, (δ ^ 2 * (n : ℝ) / 40) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ hall u v
          _ = (n : ℝ) * (δ ^ 2 * (n : ℝ) / 40) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (∑ u : Fin n, ∑ v : Fin n,
              ∫ ω, (centeredLoadVec (cycleGraph n) w t ω u -
                  centeredLoadVec (cycleGraph n) w t ω v) ^ 2
                ∂processMeasure (cycleGraph n))
          < ∑ _u : Fin n, ((n : ℝ) * (δ ^ 2 * (n : ℝ) / 40)) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦ hinner_lt u
        _ = δ ^ 2 * (n : ℝ) ^ 3 / 40 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    linarith

end LyapunovLowerBound

end Papers.arxiv_2607_00966

end
