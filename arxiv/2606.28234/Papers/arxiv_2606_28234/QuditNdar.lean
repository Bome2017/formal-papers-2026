module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, Filip B. Maciejewski,
   Davide Venturelli, "Noise-Directed Adaptive Remapping for Integer Optimization: from qubits
   to (encoded) qudits", arXiv:2606.28234, https://arxiv.org/abs/2606.28234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_28234.BitflipAndNdar
public import Papers.arxiv_2606_28234.Defs
public import Papers.arxiv_2606_28234.QuditOperators

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NDAR for Logical Qudits and Graph $k$-Coloring (Section 3.3)

Formalizes Section 3.3 (`sec:quditkcol`) of `arXiv:2606.28234`:

- Multi-qudit shift gauges `V(r)` (Eq. (14) `eq:quditshiftgauge`), clock operators `Z_v^m`, and
  Weyl-Heisenberg Pauli strings `W(a, b)`.
- Max-$k$-colorable subgraph qudit cost Hamiltonian (Eq. (12) `eq:costHamqudits`), projector
  decomposition via character orthogonality, shift-gauge transformation `V(r)† H V(r)`, and
  attractor alignment `⟨0| V(r)† H V(r) |0⟩ = c(r)`.
- Qudit transverse-shift mixer `B = ∑_v (X_v + X_v†)` (Eq. (13) `eq:quditMixer`), uniform
  initial state invariance, and exact Weyl-Heisenberg locality (2-local cost, 1-local mixer;
  Table 1 Qudit column).

## Main definitions

- `Papers.arxiv_2606_28234.multiQuditX`, `multiQuditZ`, `quditShiftGauge`,
  `quditEdgeProjector`, `quditMaxKColorHam`, `quditMixer`, `quditUniformState`.
- `Papers.arxiv_2606_28234.quditPauliString`, `quditPauliCoeff`, `quditPauliWeight`,
  `IsLocalQuditOp`, `HasExactQuditLocality`.

## Main results

- `Papers.arxiv_2606_28234.quditMaxKColorHam_eq_costHamiltonian`,
  `Papers.arxiv_2606_28234.gaugeTransform_quditShiftGauge_quditMaxKColorHam`,
  `Papers.arxiv_2606_28234.hasExactQuditLocality_quditMaxKColorHam`,
  `Papers.arxiv_2606_28234.hasExactQuditLocality_quditMixer`.
-/

public section

namespace Papers.arxiv_2606_28234

open Cslib.Quantum Matrix

/-! ### Multi-Qudit Operators, Weyl-Heisenberg Locality & Max-$k$-Coloring (Sec. 3.3) -/

section MultiQuditMaxKColor

/-- Multi-qudit shift gauge `V(r) = ⊗_v X_v^{r_v}` acting by `|x⟩ ↦ |x + r⟩`
(Sec. 3.3, Eq. (14) `eq:quditshiftgauge`, lines 901–903). -/
noncomputable def quditShiftGauge {V : Type*} [Fintype V] (d : ℕ) (r : V → ZMod d) :
    Matrix (V → ZMod d) (V → ZMod d) ℂ :=
  permMatrix (Equiv.addRight r)

/-- Single-site multi-qudit shift `X_v^r`. -/
noncomputable def multiQuditX {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ)
    (v : V) (r : ZMod d) : Matrix (V → ZMod d) (V → ZMod d) ℂ :=
  quditShiftGauge d fun u ↦ if u = v then r else 0

/-- Multi-qudit clock string `Z(b) = ⊗_v Z_v^{b_v}`. -/
noncomputable def multiQuditZVec {V : Type*} [Fintype V] (d : ℕ) (b : V → ZMod d) :
    Matrix (V → ZMod d) (V → ZMod d) ℂ :=
  Matrix.diagonal fun x : V → ZMod d ↦ quditOmegaPow d (∑ v : V, b v * x v)

/-- Single-site multi-qudit clock power `Z_v^m`. -/
noncomputable def multiQuditZ {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ)
    (v : V) (m : ZMod d) : Matrix (V → ZMod d) (V → ZMod d) ℂ :=
  multiQuditZVec d fun u ↦ if u = v then m else 0

/-- Action of `Z_v^m` on computational basis vector `|x⟩` (Sec. 3.3, line 838). -/
theorem multiQuditZ_apply {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ)
    (v : V) (m : ZMod d) (x y : V → ZMod d) :
    multiQuditZ d v m x y = if x = y then quditOmegaPow d (m * x v) else 0 := by
  simp [multiQuditZ, multiQuditZVec, Matrix.diagonal_apply]

/-- Product of two `multiQuditZ` operators on edges: `(Z_u^m Z_v^{-m}) |x⟩ = ω^{m (x_u - x_v)} |x⟩`
(Sec. 3.3, line 838). -/
theorem multiQuditZ_mul_inv_apply {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (u v : V) (m : ZMod d) (x y : V → ZMod d) :
    (multiQuditZ d u m * multiQuditZ d v (-m)) x y =
      if x = y then quditOmegaPow d (m * (x u - x v)) else 0 := by
  rw [multiQuditZ, multiQuditZ, multiQuditZVec, multiQuditZVec, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  split_ifs with h
  · rw [← quditOmegaPow_add]
    congr 1
    ring
  · rfl

/-- Conjugate transpose of an edge Pauli term pairs `m` with `-m`:
`(Z_u^m Z_v^{-m})† = Z_u^{-m} Z_v^m` (Sec. 3.3, line 847). -/
theorem multiQuditZ_edge_conjTranspose {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (u v : V) (m : ZMod d) :
    (multiQuditZ d u m * multiQuditZ d v (-m))ᴴ =
      multiQuditZ d u (-m) * multiQuditZ d v m := by
  ext x y
  rw [Matrix.conjTranspose_apply, multiQuditZ_mul_inv_apply,
    show multiQuditZ d v m = multiQuditZ d v (-(-m)) by simp, multiQuditZ_mul_inv_apply]
  by_cases h : x = y
  · subst h
    simp only [↓reduceIte, star_quditOmegaPow]
    congr 1
    ring
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

/-- Two-qudit same-color projector primitive `Π_{u, v} = ∑_{j=0}^{d-1} |jj⟩⟨jj|_{uv}`
(Sec. 3.3, line 821). -/
noncomputable def quditEdgeProjector {V : Type*} [Fintype V] (d : ℕ)
    (u v : V) : Matrix (V → ZMod d) (V → ZMod d) ℂ :=
  Matrix.diagonal fun x : V → ZMod d ↦ if x u = x v then 1 else 0

/-- Generalized Pauli expansion of the projector primitive (Sec. 3.3, line 840):
`Π_{u, v} = (1 / d) ∑_{m ∈ ℤ_d} Z_u^m Z_v^{-m}`. -/
theorem quditEdgeProjector_eq_sum_Z {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (u v : V) :
    quditEdgeProjector d u v =
      ((d : ℂ)⁻¹) • ∑ m : ZMod d, multiQuditZ d u m * multiQuditZ d v (-m) := by
  ext x y
  simp only [quditEdgeProjector, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sum_apply,
    multiQuditZ_mul_inv_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    exact (qudit_char_orthogonality d (x u) (x v)).symm
  · simp [hxy]

/-- Edge generalized-Pauli interaction sum `∑_{m ≠ 0} Z_u^m Z_v^{-m}` lifted to unordered edges
`Sym2 V` (symmetric in `u, v` via `m ↦ -m`). -/
noncomputable def quditEdgeInteraction {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d] :
    Sym2 V → Matrix (V → ZMod d) (V → ZMod d) ℂ :=
  Sym2.lift
    ⟨fun u v ↦ ∑ m ∈ Finset.univ.erase (0 : ZMod d), multiQuditZ d u m * multiQuditZ d v (-m),
     fun u v ↦ by
       refine Finset.sum_bij (fun m _ ↦ -m) ?_ ?_ ?_ ?_
       · intro m hm
         simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm ⊢
         exact neg_ne_zero.mpr hm
       · intro m₁ _ m₂ _ h
         exact neg_injective h
       · intro m hm
         refine ⟨-m, ?_, neg_neg m⟩
         simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm ⊢
         exact neg_ne_zero.mpr hm
       · intro m _
         ext x y
         rw [multiQuditZ_mul_inv_apply, multiQuditZ_mul_inv_apply]
         split_ifs with h
         · congr 1; ring
         · rfl⟩

/-- Evaluation of `quditEdgeInteraction` on `s(u, v)`. -/
theorem quditEdgeInteraction_mk {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (u v : V) :
    quditEdgeInteraction d s(u, v) =
      ∑ m ∈ Finset.univ.erase (0 : ZMod d), multiQuditZ d u m * multiQuditZ d v (-m) := by
  simp [quditEdgeInteraction]

/-- Generalized Pauli cost Hamiltonian for Max-$k$-colorable subgraph (Sec. 3.3, Eq. (12)
`eq:costHamqudits`, line 845):
`H = (1 - 1/d) |E| I - (1/d) ∑_{(u,v) ∈ E} ∑_{m=1}^{d-1} Z_u^m Z_v^{-m}`. -/
noncomputable def quditMaxKColorHam {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V → ZMod d) (V → ZMod d) ℂ :=
  ((1 - (d : ℂ)⁻¹) * (G.edgeFinset.card : ℂ)) • 1 -
    ((d : ℂ)⁻¹) • ∑ e ∈ G.edgeFinset, quditEdgeInteraction d e

/-- Exact equivalence between the generalized-Pauli qudit cost Hamiltonian (Eq. (12)) and the
diagonal Max-$k$-colorable subgraph cost Hamiltonian `costHamiltonian (maxKColorCost G)`. -/
theorem quditMaxKColorHam_eq_costHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) [NeZero d] (G : SimpleGraph V) [DecidableRel G.Adj] :
    quditMaxKColorHam d G = costHamiltonian (maxKColorCost G) := by
  ext x y
  rw [quditMaxKColorHam, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.one_apply, costHamiltonian_apply, smul_eq_mul, smul_eq_mul]
  have hedge : ∀ e : Sym2 V,
      ((d : ℂ)⁻¹) * quditEdgeInteraction d e x y =
        if x = y then
          (if edgeColorNe x e = false then (1 : ℂ) else 0) - (d : ℂ)⁻¹
        else 0 := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [quditEdgeInteraction_mk, Matrix.sum_apply]
      have hfull := congrArg (fun M : Matrix (V → ZMod d) (V → ZMod d) ℂ ↦ M x y)
        (quditEdgeProjector_eq_sum_Z d u v)
      simp only [quditEdgeProjector, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul] at hfull
      have hsplit :
          (∑ m : ZMod d, (multiQuditZ d u m * multiQuditZ d v (-m)) x y) =
            (multiQuditZ d u 0 * multiQuditZ d v (-0)) x y +
              ∑ m ∈ Finset.univ.erase (0 : ZMod d),
                (multiQuditZ d u m * multiQuditZ d v (-m)) x y :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod d))).symm
      rw [hsplit] at hfull
      by_cases hxy : x = y
      · subst hxy
        have h0term : (multiQuditZ d u 0 * multiQuditZ d v (-0)) x x = 1 := by
          rw [multiQuditZ_mul_inv_apply]
          simp
        simp only [↓reduceIte, h0term, edgeColorNe_mk, decide_eq_false_iff_not, not_not] at hfull ⊢
        linear_combination -hfull
      · have h0term : (multiQuditZ d u 0 * multiQuditZ d v (-0)) x y = 0 := by
          rw [multiQuditZ_mul_inv_apply]
          simp [hxy]
        simp only [hxy, ↓reduceIte, h0term, zero_add] at hfull ⊢
        exact hfull.symm
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun e _ ↦ by simpa using hedge e, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, maxKColorCost_eq_card_sub_eq]
    push_cast
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    ring
  · simp only [hxy, ↓reduceIte, mul_zero, zero_sub, neg_eq_zero, Finset.mul_sum]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    simpa [hxy] using hedge e

/-- `quditMaxKColorHam d G` is Hermitian (Sec. 3.3, line 847). -/
theorem quditMaxKColorHam_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) [NeZero d] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (quditMaxKColorHam d G).IsHermitian := by
  rw [quditMaxKColorHam_eq_costHamiltonian]
  exact costHamiltonian_isHermitian _

/-- Shift-gauge transformation of an edge Pauli term `Z_u^m Z_v^{-m}`:
`V(r)† (Z_u^m Z_v^{-m}) V(r) = ω_d^{m (r_u - r_v)} Z_u^m Z_v^{-m}` (Sec. 3.3, lines 909–916). -/
theorem gaugeTransform_quditShiftGauge_edgeZ {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) [NeZero d] (r : V → ZMod d) (u v : V) (m : ZMod d) :
    gaugeTransform (quditShiftGauge d r) (multiQuditZ d u m * multiQuditZ d v (-m)) =
      quditOmegaPow d (m * (r u - r v)) • (multiQuditZ d u m * multiQuditZ d v (-m)) := by
  ext x y
  rw [quditShiftGauge, gaugeTransform_permMatrix_apply]
  change (multiQuditZ d u m * multiQuditZ d v (-m)) (x + r) (y + r) = _
  rw [multiQuditZ_mul_inv_apply, Matrix.smul_apply, multiQuditZ_mul_inv_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Pi.add_apply, ← quditOmegaPow_add]
    congr 1
    ring
  · have hne : x + r ≠ y + r := fun h ↦ hxy (add_right_cancel h)
    simp [hxy, hne]

/-- Remapped edge interaction under `V(r)` lifted to unordered edges `Sym2 V`. -/
noncomputable def quditRemappedEdgeInteraction {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) [NeZero d] (r : V → ZMod d) :
    Sym2 V → Matrix (V → ZMod d) (V → ZMod d) ℂ :=
  Sym2.lift
    ⟨fun u v ↦ ∑ m ∈ Finset.univ.erase (0 : ZMod d),
        quditOmegaPow d (m * (r u - r v)) • (multiQuditZ d u m * multiQuditZ d v (-m)),
     fun u v ↦ by
       refine Finset.sum_bij (fun m _ ↦ -m) ?_ ?_ ?_ ?_
       · intro m hm
         simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm ⊢
         exact neg_ne_zero.mpr hm
       · intro m₁ _ m₂ _ h; exact neg_injective h
       · intro m hm
         refine ⟨-m, ?_, neg_neg m⟩
         simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm ⊢
         exact neg_ne_zero.mpr hm
       · intro m _
         ext x y
         simp only [Matrix.smul_apply, multiQuditZ_mul_inv_apply, smul_eq_mul]
         split_ifs with h
         · congr 1 <;> congr 1 <;> ring
         · simp⟩

/-- Exact shift-gauge transformation of the Max-$k$-colorable subgraph qudit cost Hamiltonian
(Sec. 3.3, lines 909–917):
`V(r)† H V(r) = (1 - 1/d)|E| I - (1/d) ∑_{e∈E} ∑_{m≠0} ω^{m(r_u - r_v)} Z_u^m Z_v^{-m}`. -/
theorem gaugeTransform_quditShiftGauge_quditMaxKColorHam {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) [NeZero d] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ZMod d) :
    gaugeTransform (quditShiftGauge d r) (quditMaxKColorHam d G) =
      ((1 - (d : ℂ)⁻¹) * (G.edgeFinset.card : ℂ)) • 1 -
        ((d : ℂ)⁻¹) • ∑ e ∈ G.edgeFinset, quditRemappedEdgeInteraction d r e := by
  have hU : quditShiftGauge d r ∈ unitaryGroup (V → ZMod d) ℂ := by
    rw [quditShiftGauge]
    exact permMatrix_mem_unitaryGroup _
  rw [quditMaxKColorHam, gaugeTransform_sub, gaugeTransform_smul, gaugeTransform_smul,
    gaugeTransform_one_of_mem_unitaryGroup hU, gaugeTransform_sum]
  congr 2
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [quditEdgeInteraction_mk, gaugeTransform_sum]
    simp only [quditRemappedEdgeInteraction, Sym2.lift_mk]
    refine Finset.sum_congr rfl fun m _ ↦ gaugeTransform_quditShiftGauge_edgeZ d r u v m

/-- Shift gauge aligns the attractor `|00…0⟩` with the cost of coloring `r` (Sec. 3.2 line 754,
Sec. 3.3 lines 905–917). -/
theorem ketExpectation_gaugeTransform_quditShiftGauge_quditMaxKColorHam
    {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → ZMod d) :
    ketExpectation (gaugeTransform (quditShiftGauge d r) (quditMaxKColorHam d G)) 0 =
      (maxKColorCost G r : ℂ) := by
  rw [quditMaxKColorHam_eq_costHamiltonian, quditShiftGauge]
  simp

/-- Qudit transverse-shift mixer `B = ∑_{v ∈ V} (X_v + X_v†)` (Sec. 3.3, Eq. (13)
`eq:quditMixer`, line 857). -/
noncomputable def quditMixer (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    Matrix (V → ZMod d) (V → ZMod d) ℂ :=
  ∑ v : V, (multiQuditX d v 1 + (multiQuditX d v 1)ᴴ)

/-- `quditMixer` is Hermitian. -/
theorem quditMixer_isHermitian (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) :
    (quditMixer V d).IsHermitian := by
  rw [quditMixer, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-- `quditShiftGauge` commutes with every `multiQuditX`, leaving the qudit mixer `B` invariant
(Sec. 3.3). -/
theorem gaugeTransform_quditShiftGauge_quditMixer {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) [NeZero d] (r : V → ZMod d) :
    gaugeTransform (quditShiftGauge d r) (quditMixer V d) = quditMixer V d := by
  have hcomm_perm : ∀ s : V → ZMod d,
      gaugeTransform (quditShiftGauge d r) (quditShiftGauge d s) = quditShiftGauge d s := by
    intro s
    rw [gaugeTransform_eq, quditShiftGauge, quditShiftGauge, permMatrix_conjTranspose,
      ← permMatrix_mul, ← permMatrix_mul]
    congr 1
    ext x v
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.coe_addRight, Equiv.addRight_symm,
      Pi.add_apply, Pi.neg_apply]
    ring
  rw [quditMixer, gaugeTransform_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [gaugeTransform_add, multiQuditX, hcomm_perm]
  congr 1
  have hdag : (quditShiftGauge d fun u ↦ if u = v then (1 : ZMod d) else 0)ᴴ =
      quditShiftGauge d fun u ↦ if u = v then (-1 : ZMod d) else 0 := by
    rw [quditShiftGauge, quditShiftGauge, permMatrix_conjTranspose]
    congr 1
    ext x u
    by_cases hu : u = v <;> simp [hu]
  rw [hdag, hcomm_perm]

/-- Equal-superposition logical qudit initial state `((1 / √d) ∑_j |j⟩)^{⊗ n}`
(Sec. 2.3, Eq. (4), line 576). -/
noncomputable def quditUniformState (V : Type*) [Fintype V] (d : ℕ) :
    EuclideanSpace ℂ (V → ZMod d) :=
  WithLp.toLp 2 fun _ : V → ZMod d ↦ ((Real.sqrt ((d : ℝ) ^ Fintype.card V) : ℂ)⁻¹)

/-- `quditUniformState V d` has unit norm. -/
theorem norm_quditUniformState (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d] :
    ‖quditUniformState V d‖ = 1 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hpos : (0 : ℝ) < (d : ℝ) ^ Fintype.card V := pow_pos hdpos _
  have hsq : ‖quditUniformState V d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [quditUniformState, WithLp.ofLp_toLp, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp [hpos.ne']
  nlinarith [norm_nonneg (quditUniformState V d)]

/-- Every permutation gauge (in particular `quditShiftGauge r`) leaves the uniform qudit initial
state invariant. -/
theorem permMatrix_mulVec_quditUniformState {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) [NeZero d] (σ : Equiv.Perm (V → ZMod d)) :
    permMatrix σ *ᵥ (quditUniformState V d).ofLp = (quditUniformState V d).ofLp := by
  ext x
  simp only [Matrix.mulVec, dotProduct, permMatrix_apply, quditUniformState, WithLp.ofLp_toLp]
  have hpt : ∀ y : V → ZMod d,
      (if x = σ y then (1 : ℂ) else 0) * ((Real.sqrt ((d : ℝ) ^ Fintype.card V) : ℂ)⁻¹) =
        if y = σ⁻¹ x then ((Real.sqrt ((d : ℝ) ^ Fintype.card V) : ℂ)⁻¹) else 0 := by
    intro y
    have hiff : x = σ y ↔ y = σ⁻¹ x := by
      constructor <;> intro h
      · rw [h]; exact (σ.symm_apply_apply y).symm
      · rw [h]; exact (σ.apply_symm_apply x).symm
    split_ifs with h1 h2 h3
    · simp
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h3) h1
    · simp
  rw [Finset.sum_congr rfl fun y _ ↦ hpt y]
  simp

/-- Generalized Weyl-Heisenberg Pauli string `W(a, b) = V(a) Z(b)` on `V` qudits. -/
noncomputable def quditPauliString {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (a b : V → ZMod d) : Matrix (V → ZMod d) (V → ZMod d) ℂ :=
  quditShiftGauge d a * multiQuditZVec d b

/-- Site weight (locality) of a qudit Weyl-Heisenberg Pauli string `W(a, b)`. -/
def quditPauliWeight {V : Type*} [Fintype V] (d : ℕ) (a b : V → ZMod d) : ℕ :=
  (Finset.univ.filter fun v : V ↦ a v ≠ 0 ∨ b v ≠ 0).card

/-- Canonical Hilbert-Schmidt Weyl-Heisenberg Pauli coefficient of a multi-qudit operator `H`. -/
noncomputable def quditPauliCoeff {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (H : Matrix (V → ZMod d) (V → ZMod d) ℂ) (a b : V → ZMod d) : ℂ :=
  ((d : ℂ) ^ Fintype.card V)⁻¹ * ((quditPauliString d a b)ᴴ * H).trace

/-- Intrinsic `r`-locality predicate for a multi-qudit operator `H` (Table 1, Qudit column). -/
def IsLocalQuditOp {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d] (r : ℕ)
    (H : Matrix (V → ZMod d) (V → ZMod d) ℂ) : Prop :=
  ∀ a b : V → ZMod d, quditPauliCoeff d H a b ≠ 0 → quditPauliWeight d a b ≤ r

/-- Exact `r`-locality predicate for a multi-qudit operator `H`: every nonzero Weyl-Heisenberg
Pauli term acts on at most `r` qudits, and at least one nonzero term acts on exactly `r` qudits. -/
def HasExactQuditLocality {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d] (r : ℕ)
    (H : Matrix (V → ZMod d) (V → ZMod d) ℂ) : Prop :=
  IsLocalQuditOp d r H ∧
    ∃ a b : V → ZMod d, quditPauliCoeff d H a b ≠ 0 ∧ quditPauliWeight d a b = r

/-- Orthogonality of `quditPauliString`: `quditPauliCoeff (W(a, b)) a' b' = δ_{a', a} δ_{b', b}`. -/
theorem quditPauliCoeff_quditPauliString {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) [NeZero d] (a b a' b' : V → ZMod d) :
    quditPauliCoeff d (quditPauliString d a b) a' b' =
      if a' = a ∧ b' = b then 1 else 0 := by
  have htr : ((quditPauliString d a' b')ᴴ * quditPauliString d a b).trace =
      if a' = a ∧ b' = b then (d : ℂ) ^ Fintype.card V else 0 := by
    have hmul : (quditPauliString d a' b')ᴴ * quditPauliString d a b =
        (multiQuditZVec d b')ᴴ * quditShiftGauge d (a - a') * multiQuditZVec d b := by
      rw [quditPauliString, quditPauliString, Matrix.conjTranspose_mul, quditShiftGauge,
        quditShiftGauge, quditShiftGauge, permMatrix_conjTranspose]
      calc
        (multiQuditZVec d b')ᴴ * permMatrix (Equiv.addRight a')⁻¹ *
            (permMatrix (Equiv.addRight a) * multiQuditZVec d b)
            = (multiQuditZVec d b')ᴴ *
                (permMatrix (Equiv.addRight a')⁻¹ * permMatrix (Equiv.addRight a)) *
                multiQuditZVec d b := by simp [Matrix.mul_assoc]
        _ = (multiQuditZVec d b')ᴴ * permMatrix (Equiv.addRight (a - a')) * multiQuditZVec d b := by
              rw [← permMatrix_mul]
              congr 2
              ext x v
              simp [Equiv.Perm.mul_apply, sub_eq_add_neg, add_assoc, add_comm]
    rw [hmul, Matrix.trace_mul_cycle]
    have hZprod : multiQuditZVec d b * (multiQuditZVec d b')ᴴ = multiQuditZVec d (b - b') := by
      ext x y
      simp only [multiQuditZVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, ite_mul, zero_mul]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ, ← quditOmegaPow_sub]
        congr 1
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ by simp [sub_mul]
      · simp only [hxy, ↓reduceIte]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hxz : x = z
        · subst hxz; simp [Ne.symm hxy]
        · simp [hxz]
    rw [hZprod]
    by_cases ha : a' = a
    · subst ha
      have h0 : a' - a' = 0 := sub_self a'
      have h1 : quditShiftGauge d (0 : V → ZMod d) = 1 := by
        rw [quditShiftGauge]
        have he : Equiv.addRight (0 : V → ZMod d) = 1 := by ext x; simp
        rw [he, permMatrix_one]
      rw [h0, h1, Matrix.mul_one]
      have hdiag : (multiQuditZVec d (b - b')).trace =
          ∏ v : V, ∑ c : ZMod d, quditOmegaPow d (c * (b v - b' v)) := by
        simp only [Matrix.trace, Matrix.diag_apply, multiQuditZVec, Matrix.diagonal_apply,
          ↓reduceIte, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hprod : ∀ s : Finset V,
            quditOmegaPow d (∑ v ∈ s, (b - b') v * x v) =
              ∏ v ∈ s, quditOmegaPow d (x v * (b v - b' v)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert u t hu ih =>
            rw [Finset.sum_insert hu, Finset.prod_insert hu, quditOmegaPow_add, ih]
            congr 1
            simp [mul_comm]
        exact hprod Finset.univ
      rw [hdiag]
      simp_rw [sum_quditOmegaPow_zmod]
      by_cases hb : b' = b
      · subst hb; simp
      · simp only [hb, and_false, ↓reduceIte]
        have hex : ∃ v : V, b v - b' v ≠ 0 := by
          by_contra hall; push Not at hall
          exact hb (funext fun v ↦ (sub_eq_zero.mp (hall v)).symm)
        rcases hex with ⟨v₀, hv₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])
    · simp only [ha, false_and, ↓reduceIte]
      have hne : a - a' ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, multiQuditZVec,
        Matrix.diagonal_apply, quditShiftGauge, permMatrix_apply, Equiv.coe_addRight]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hxy : x = y
      · subst hxy
        have hne' : x ≠ x + (a - a') := fun h ↦ hne (by
          have h1 := congrArg (fun v ↦ v - x) h.symm
          simpa using h1)
        simp [hne']
      · simp [hxy]
  rw [quditPauliCoeff, htr]
  have hd : (d : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  split_ifs
  · field_simp [hd]
  · simp

/-- `quditPauliCoeff` is linear (add, sub, smul, sum). -/
theorem quditPauliCoeff_add {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (H₁ H₂ : Matrix (V → ZMod d) (V → ZMod d) ℂ) (a b : V → ZMod d) :
    quditPauliCoeff d (H₁ + H₂) a b = quditPauliCoeff d H₁ a b + quditPauliCoeff d H₂ a b := by
  simp [quditPauliCoeff, Matrix.trace_add, mul_add]

theorem quditPauliCoeff_sub {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (H₁ H₂ : Matrix (V → ZMod d) (V → ZMod d) ℂ) (a b : V → ZMod d) :
    quditPauliCoeff d (H₁ - H₂) a b = quditPauliCoeff d H₁ a b - quditPauliCoeff d H₂ a b := by
  simp [quditPauliCoeff, Matrix.trace_sub, mul_sub]

theorem quditPauliCoeff_smul {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (c : ℂ) (H : Matrix (V → ZMod d) (V → ZMod d) ℂ) (a b : V → ZMod d) :
    quditPauliCoeff d (c • H) a b = c * quditPauliCoeff d H a b := by
  simp [quditPauliCoeff, Matrix.trace_smul, smul_eq_mul]
  ring

theorem quditPauliCoeff_sum {V α : Type*} [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d]
    (s : Finset α) (f : α → Matrix (V → ZMod d) (V → ZMod d) ℂ) (a b : V → ZMod d) :
    quditPauliCoeff d (∑ x ∈ s, f x) a b = ∑ x ∈ s, quditPauliCoeff d (f x) a b := by
  simp [quditPauliCoeff, Matrix.trace_sum, Finset.mul_sum]

/-- `quditMaxKColorHam d G` is 2-local in the Weyl-Heisenberg Pauli basis (Table 1, Qudit
column). -/
theorem isLocalQuditOp_quditMaxKColorHam {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) [NeZero d] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLocalQuditOp d 2 (quditMaxKColorHam d G) := by
  have h1 : (1 : Matrix (V → ZMod d) (V → ZMod d) ℂ) = quditPauliString d 0 0 := by
    rw [quditPauliString, quditShiftGauge, multiQuditZVec]
    have h0 : Equiv.addRight (0 : V → ZMod d) = 1 := by ext x; simp
    rw [h0, permMatrix_one, Matrix.one_mul]
    ext x y
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hedgeZ : ∀ u v : V, ∀ m : ZMod d,
      multiQuditZ d u m * multiQuditZ d v (-m) =
        quditPauliString d 0 (fun w ↦ (if w = u then m else 0) + (if w = v then -m else 0)) := by
    intro u v m
    rw [quditPauliString, quditShiftGauge]
    have h0 : Equiv.addRight (0 : V → ZMod d) = 1 := by ext x; simp
    rw [h0, permMatrix_one, Matrix.one_mul]
    ext x y
    rw [multiQuditZ_mul_inv_apply, multiQuditZVec, Matrix.diagonal_apply]
    split_ifs with h
    · congr 1
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    · rfl
  intro a b hne
  rw [quditMaxKColorHam, quditPauliCoeff_sub, quditPauliCoeff_smul, quditPauliCoeff_smul,
    quditPauliCoeff_sum, h1, quditPauliCoeff_quditPauliString] at hne
  by_cases h0 : a = 0 ∧ b = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [quditPauliWeight]
  · simp only [h0, ↓reduceIte, mul_zero, zero_sub, neg_ne_zero] at hne
    have hsum_ne : (∑ e ∈ G.edgeFinset, quditPauliCoeff d (quditEdgeInteraction d e) a b) ≠ 0 :=
      right_ne_zero_of_mul hne
    obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    induction e using Sym2.ind with
    | _ u v =>
      rw [quditEdgeInteraction_mk, quditPauliCoeff_sum] at he
      obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [hedgeZ u v m, quditPauliCoeff_quditPauliString] at hm
      have hab : a = 0 ∧ b = fun w ↦ (if w = u then m else 0) + (if w = v then -m else 0) := by
        by_contra hc
        exact hm (by simp [hc])
      rcases hab with ⟨rfl, rfl⟩
      have hsub :
          (Finset.univ.filter fun w : V ↦
            (0 : V → ZMod d) w ≠ 0 ∨
              ((if w = u then m else 0) + (if w = v then -m else 0)) ≠ 0) ⊆ {u, v} := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq,
          not_true_eq_false, false_or, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        by_contra hnot
        push Not at hnot
        simp [hnot.1, hnot.2] at hw
      exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- `quditMixer V d` is 1-local in the Weyl-Heisenberg Pauli basis (Table 1, Qudit column). -/
theorem isLocalQuditOp_quditMixer (V : Type*) [Fintype V] [DecidableEq V] (d : ℕ) [NeZero d] :
    IsLocalQuditOp d 1 (quditMixer V d) := by
  have hX : ∀ v : V, ∀ r : ZMod d,
      multiQuditX d v r = quditPauliString d (fun u ↦ if u = v then r else 0) 0 := by
    intro v r
    rw [multiQuditX, quditPauliString]
    have hZ0 : multiQuditZVec d (0 : V → ZMod d) = 1 := by
      ext x y
      simp [multiQuditZVec, Matrix.diagonal_apply, Matrix.one_apply]
    rw [hZ0, Matrix.mul_one]
  intro a b hne
  rw [quditMixer, quditPauliCoeff_sum] at hne
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hdag : (multiQuditX d v 1)ᴴ = multiQuditX d v (-1) := by
    rw [multiQuditX, multiQuditX, quditShiftGauge, quditShiftGauge, permMatrix_conjTranspose]
    congr 1
    ext x u
    by_cases hu : u = v <;> simp [hu]
  rw [hdag, quditPauliCoeff_add, hX v 1, hX v (-1), quditPauliCoeff_quditPauliString,
    quditPauliCoeff_quditPauliString] at hv
  have hcase : (a = (fun u ↦ if u = v then (1 : ZMod d) else 0) ∧ b = 0) ∨
      (a = (fun u ↦ if u = v then (-1 : ZMod d) else 0) ∧ b = 0) := by
    by_contra hc
    push Not at hc
    have h1' : ¬ (a = (fun u ↦ if u = v then (1 : ZMod d) else 0) ∧ b = 0) :=
      fun h ↦ hc.1 h.1 h.2
    have h2' : ¬ (a = (fun u ↦ if u = v then (-1 : ZMod d) else 0) ∧ b = 0) :=
      fun h ↦ hc.2 h.1 h.2
    simp [h1', h2'] at hv
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hsub : (Finset.univ.filter fun u : V ↦
        (if u = v then (1 : ZMod d) else 0) ≠ 0 ∨ (0 : V → ZMod d) u ≠ 0) ⊆ {v} := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq,
        not_true_eq_false, or_false, Finset.mem_singleton] at hu ⊢
      by_contra hne'; simp [hne'] at hu
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : (Finset.univ.filter fun u : V ↦
        (if u = v then (-1 : ZMod d) else 0) ≠ 0 ∨ (0 : V → ZMod d) u ≠ 0) ⊆ {v} := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq,
        not_true_eq_false, or_false, Finset.mem_singleton] at hu ⊢
      by_contra hne'; simp [hne'] at hu
    exact (Finset.card_le_card hsub).trans (by simp)

/-- `quditMaxKColorHam d G` has exact locality `2` whenever `G` has at least one edge and `2 ≤ d`
(Table 1, Qudit column). -/
theorem hasExactQuditLocality_quditMaxKColorHam {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) :
    HasExactQuditLocality d 2 (quditMaxKColorHam d G) := by
  refine ⟨isLocalQuditOp_quditMaxKColorHam d G, ?_⟩
  have h1ne0 : (1 : ZMod d) ≠ 0 := by
    intro h
    have hv : ((1 : ℕ) : ZMod d).val = 0 := by
      have : ((1 : ℕ) : ZMod d) = 0 := by simpa using h
      rw [this, ZMod.val_zero]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  obtain ⟨e₀, he₀⟩ := hE
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : u₀ ≠ v₀ := G.ne_of_adj (G.mem_edgeFinset.mp he₀)
    let b₀ : V → ZMod d := fun w ↦ (if w = u₀ then (1 : ZMod d) else 0) +
      (if w = v₀ then (-1 : ZMod d) else 0)
    refine ⟨0, b₀, ?_, ?_⟩
    · have h1 : (1 : Matrix (V → ZMod d) (V → ZMod d) ℂ) = quditPauliString d 0 0 := by
        rw [quditPauliString, quditShiftGauge, multiQuditZVec]
        have h0 : Equiv.addRight (0 : V → ZMod d) = 1 := by ext x; simp
        rw [h0, permMatrix_one, Matrix.one_mul]
        ext x y; simp [Matrix.diagonal_apply, Matrix.one_apply]
      have hedgeZ : ∀ u v : V, ∀ m : ZMod d,
          multiQuditZ d u m * multiQuditZ d v (-m) =
            quditPauliString d 0
              (fun w ↦ (if w = u then m else 0) + (if w = v then -m else 0)) := by
        intro u v m
        rw [quditPauliString, quditShiftGauge]
        have h0 : Equiv.addRight (0 : V → ZMod d) = 1 := by ext x; simp
        rw [h0, permMatrix_one, Matrix.one_mul]
        ext x y
        rw [multiQuditZ_mul_inv_apply, multiQuditZVec, Matrix.diagonal_apply]
        split_ifs with h
        · congr 1
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          ring
        · rfl
      have hb0_ne : b₀ ≠ 0 := fun h ↦ h1ne0 (by have := congrFun h u₀; simpa [b₀, huv₀] using this)
      have heval : ∀ e ∈ G.edgeFinset,
          quditPauliCoeff d (quditEdgeInteraction d e) 0 b₀ = if e = s(u₀, v₀) then 1 else 0 := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
          rw [quditEdgeInteraction_mk, quditPauliCoeff_sum]
          by_cases hse : s(u, v) = s(u₀, v₀)
          · simp only [hse, ↓reduceIte]
            rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [Finset.sum_eq_single (1 : ZMod d)]
              · rw [hedgeZ u v 1, quditPauliCoeff_quditPauliString]; simp [b₀]
              · intro m _ hm
                rw [hedgeZ u v m, quditPauliCoeff_quditPauliString]
                have hne : b₀ ≠ fun w ↦ (if w = u then m else 0) + (if w = v then -m else 0) :=
                  fun h ↦ hm (by have := congrFun h u; simpa [b₀, huv] using this.symm)
                simp [hne]
              · intro h; simp [h1ne0] at h
            · rw [Finset.sum_eq_single (-1 : ZMod d)]
              · rw [hedgeZ u v (-1), quditPauliCoeff_quditPauliString]
                have hbeq : b₀ = fun w ↦ (if w = u then (-1 : ZMod d) else 0) +
                    (if w = v then -(-1 : ZMod d) else 0) := by
                  ext w; simp [b₀, add_comm]
                simp [hbeq]
              · intro m _ hm
                rw [hedgeZ u v m, quditPauliCoeff_quditPauliString]
                have hne : b₀ ≠ fun w ↦ (if w = u then m else 0) + (if w = v then -m else 0) :=
                  fun h ↦ hm (by
                    have := congrFun h u
                    simpa [b₀, huv] using this.symm)
                simp [hne]
              · intro h; simp [neg_ne_zero.mpr h1ne0] at h
          · simp only [hse, ↓reduceIte]
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
            rw [hedgeZ u v m, quditPauliCoeff_quditPauliString]
            have hne : b₀ ≠ fun w ↦ (if w = u then m else 0) + (if w = v then -m else 0) := by
              intro h
              have hu_mem : u = u₀ ∨ u = v₀ := by
                by_contra hc; push Not at hc
                have := congrFun h u
                simp [b₀, hc.1, hc.2, huv] at this
                exact hm0 this.symm
              have hv_mem : v = u₀ ∨ v = v₀ := by
                by_contra hc; push Not at hc
                have hzero : m = 0 := by
                  have hfun := congrFun h v
                  simpa [b₀, hc.1, hc.2, huv.symm] using hfun
                exact hm0 hzero
              apply hse
              rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
              · exact absurd rfl huv
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl huv
            simp [hne]
      rw [quditMaxKColorHam, quditPauliCoeff_sub, quditPauliCoeff_smul, quditPauliCoeff_smul,
        quditPauliCoeff_sum, h1, quditPauliCoeff_quditPauliString,
        Finset.sum_congr rfl heval, Finset.sum_ite_eq']
      simp only [hb0_ne, he₀, and_false, ↓reduceIte, mul_zero, zero_sub, mul_one, neg_ne_zero]
      exact inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d))
    · have hf : (Finset.univ.filter fun w : V ↦ (0 : V → ZMod d) w ≠ 0 ∨ b₀ w ≠ 0) = {u₀, v₀} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq,
          not_true_eq_false, false_or, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h; by_contra hc; push Not at hc; simp [b₀, hc.1, hc.2] at h
        · rintro (rfl | rfl)
          · simpa [b₀, huv₀] using h1ne0
          · simpa [b₀, huv₀.symm] using neg_ne_zero.mpr h1ne0
      rw [quditPauliWeight, hf, Finset.card_pair huv₀]

/-- `quditMixer V d` has exact locality `1` for nonempty `V` and `2 ≤ d`
(Table 1, Qudit column). -/
theorem hasExactQuditLocality_quditMixer (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    HasExactQuditLocality d 1 (quditMixer V d) := by
  refine ⟨isLocalQuditOp_quditMixer V d, ?_⟩
  have h1ne0 : (1 : ZMod d) ≠ 0 := by
    intro h
    have hv : ((1 : ℕ) : ZMod d).val = 0 := by
      have : ((1 : ℕ) : ZMod d) = 0 := by simpa using h
      rw [this, ZMod.val_zero]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let a₀ : V → ZMod d := fun u ↦ if u = v₀ then 1 else 0
  refine ⟨a₀, 0, ?_, ?_⟩
  · have hX : ∀ v : V, ∀ r : ZMod d,
        multiQuditX d v r = quditPauliString d (fun u ↦ if u = v then r else 0) 0 := by
      intro v r
      rw [multiQuditX, quditPauliString]
      have hZ0 : multiQuditZVec d (0 : V → ZMod d) = 1 := by
        ext x y; simp [multiQuditZVec, Matrix.diagonal_apply, Matrix.one_apply]
      rw [hZ0, Matrix.mul_one]
    have hpt : ∀ v : V, quditPauliCoeff d (multiQuditX d v 1 + (multiQuditX d v 1)ᴴ) a₀ 0 =
        if v = v₀ then 1 + (if (1 : ZMod d) = -1 then (1 : ℂ) else 0) else 0 := by
      intro v
      have hdag : (multiQuditX d v 1)ᴴ = multiQuditX d v (-1) := by
        rw [multiQuditX, multiQuditX, quditShiftGauge, quditShiftGauge, permMatrix_conjTranspose]
        congr 1; ext x u; by_cases hu : u = v <;> simp [hu]
      rw [hdag, quditPauliCoeff_add, hX v 1, hX v (-1), quditPauliCoeff_quditPauliString,
        quditPauliCoeff_quditPauliString]
      by_cases hv : v = v₀
      · subst hv
        simp only [↓reduceIte, a₀, and_true]
        congr 1
        by_cases h2 : (1 : ZMod d) = -1
        · have heq : (fun u : V ↦ if u = v then (1 : ZMod d) else 0) =
              fun u : V ↦ if u = v then (-1 : ZMod d) else 0 := by
            ext u
            split_ifs
            · exact h2
            · rfl
          rw [heq]
          simp only [↓reduceIte]
          split_ifs
          rfl
        · have hne : (fun u : V ↦ if u = v then (1 : ZMod d) else 0) ≠
              fun u : V ↦ if u = v then (-1 : ZMod d) else 0 := fun h ↦
            h2 (by have := congrFun h v; simpa using this)
          simp only [h2, hne, ↓reduceIte]
      · simp only [hv, ↓reduceIte]
        have hne1 : a₀ ≠ fun u : V ↦ if u = v then (1 : ZMod d) else 0 := fun h ↦
          h1ne0 (by have := congrFun h v₀; simpa [a₀, Ne.symm hv] using this)
        have hne2 : a₀ ≠ fun u : V ↦ if u = v then (-1 : ZMod d) else 0 := fun h ↦
          h1ne0 (by have := congrFun h v₀; simpa [a₀, Ne.symm hv] using this)
        simp [hne1, hne2]
    rw [quditMixer, quditPauliCoeff_sum, Finset.sum_congr rfl fun v _ ↦ hpt v]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> norm_num
  · have hf : (Finset.univ.filter fun u : V ↦ a₀ u ≠ 0 ∨ (0 : V → ZMod d) u ≠ 0) = {v₀} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply, ne_eq,
        not_true_eq_false, or_false, Finset.mem_singleton, a₀]
      by_cases hu : u = v₀ <;> simp [hu, h1ne0]
    rw [quditPauliWeight, hf, Finset.card_singleton]

/-- Unconditional non-degenerate intended-domain witness for Sections 2.3, 3.2, and 3.3:
3-coloring of the triangle graph `K_3` on 3 qutrits (`d = 3`), verifying `quditMaxKColorHam`,
shift-gauge attractor alignment to optimal cost `3`, Weyl commutation, QFT identity, and
compatible gauge multiplicity `((3 - 1)!)^3 = 8`. -/
theorem qudit_k3_coloring_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let r : Fin 3 → ZMod 3 := fun v ↦ (v.val : ZMod 3)
    quditZ 3 * quditX 3 = quditOmega 3 • (quditX 3 * quditZ 3) ∧
    quditQFT 3 * quditX 3 * (quditQFT 3)ᴴ = quditZ 3 ∧
    Fintype.card { π : Fin 3 → Equiv.Perm (ZMod 3) // ∀ v, π v 0 = r v } = 8 ∧
    ketExpectation (gaugeTransform (quditShiftGauge 3 r) (quditMaxKColorHam 3 G)) 0 = 3 ∧
    HasExactQuditLocality 3 2 (quditMaxKColorHam 3 G) ∧
    HasExactQuditLocality 3 1 (quditMixer (Fin 3) 3) := by
  dsimp only
  refine ⟨quditZ_mul_quditX 3, quditQFT_conj_quditX 3, ?_, ?_,
    hasExactQuditLocality_quditMaxKColorHam (by norm_num) ⊤ ⟨s(0, 1), by decide⟩,
    hasExactQuditLocality_quditMixer (Fin 3) (by norm_num)⟩
  · calc
      Fintype.card { π : Fin 3 → Equiv.Perm (ZMod 3) // ∀ v, π v 0 = (v.val : ZMod 3) }
          = (3 - 1).factorial ^ Fintype.card (Fin 3) := by
            convert card_compatibleQuditGauges (Fin 3) 3 (fun v : Fin 3 ↦ (v.val : ZMod 3))
      _ = 8 := by decide
  · rw [ketExpectation_gaugeTransform_quditShiftGauge_quditMaxKColorHam]
    have hproper : maxKColorCost (⊤ : SimpleGraph (Fin 3)) (fun v : Fin 3 ↦ (v.val : ZMod 3)) =
        ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) := by
      rw [maxKColorCost_eq_edgeCount_iff]
      intro u v huv heq
      apply huv
      have hval : u.val = v.val := by
        have := congrArg ZMod.val heq
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt] using this
      exact Fin.ext hval
    rw [hproper]
    have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    rw [hcard]
    norm_num

end MultiQuditMaxKColor

end Papers.arxiv_2606_28234
