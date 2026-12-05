module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Splitting schemes
   for problems with memory", arXiv:2606.28883, https://arxiv.org/abs/2606.28883v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28883.ExtendedSystem

/-!
# Derivative-Memory Evolution Problems, Splitting Schemes, and Errata Witnesses

This module formalizes Section 5 of P. N. Vabishchevich, *Splitting schemes for problems with
memory* (`arXiv:2606.28883`), together with genuine-carrier counterexamples for the three
verified source discrepancies and a joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`:

1. **Derivative-memory problem and local extended system** (Section 5.1, eqs. (5.1)--(5.10)):
   introducing auxiliary functions `u_i(t) = ∫_0^t exp(-b_i (t - s)) (du/ds)(s) ds` (eq. (5.3))
   transforms the integro-differential equation
   `du/dt + A u + ∫_0^t k(t - s) B (du/ds)(s) ds = 0` (eq. (5.1)) into the local coupled system
   `du/dt + A u + ∑_i a_i B u_i = 0`, `du_i/dt + b_i u_i - du/dt = 0`, `u(0) = u₀`, `u_i(0) = 0`
   (eqs. (5.4)--(5.5)), and into the vector evolution equation `B_vec d(u_vec)/dt + A_vec u_vec = 0`
   with coupled mass operator `B_vec = derivMemMassOp B a b` and block-diagonal operator
   `A_vec = derivMemMainOp A B a b` (eq. (5.6)). We establish the exact quadratic-form identity
   `⟪B_vec x, x⟫ = ‖x_0‖^2 + ∑_i (a_i / b_i) ‖x_0 - x_i‖_B^2`, deduce `IsStrictlyPositive B_vec`
   for `B = B^* > 0, a_i > 0, b_i > 0`, and prove both the positive-operator energy estimate
   (eq. (5.8)) and the sharp accretive-operator estimate (repairing eq. (5.10)).
2. **Crank--Nicolson and component-wise splitting schemes** (Section 5.2, eqs. (5.11)--(5.14),
   Theorems 4 and 5): unconditional stability of the symmetric two-level scheme (eq. (5.11)) and
   the additive component-wise splitting scheme (eq. (5.14)) for `A = ∑_{α=0}^{p-1} A_α` with
   `A_α ≥ 0` and `B = B^* > 0`, proving the sharp bound
   `‖y^{n+1}‖^2 ≤ ‖u₀‖^2 + ∑_i (a_i / b_i) ‖u₀‖_B^2` (repairing eq. (5.12)).
3. **Counterexamples to source discrepancies and non-vacuity witness**: concrete Hilbert-space
witnesses
   on `EuclideanSpace ℝ (Fin 2)` refuting the omitted initial auxiliary energy term in eqs. (5.10)
   and (5.12) (Theorem 4), the algebraic elimination discrepancy in eq. (4.12), and the missing
   `‖v‖_D ≤ ‖u‖_D` hypothesis in Lemma 1, alongside a joint non-vacuity witness
   for all standing hypotheses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_28883.IsDerivMemorySol`,
  `Papers.arxiv_2606_28883.IsDerivMemExtendedLocalSol`,
  `Papers.arxiv_2606_28883.derivMemory_iff_extendedLocal`: eqs. (5.1), (5.3)--(5.5).
* `Papers.arxiv_2606_28883.derivMemMainOp`, `Papers.arxiv_2606_28883.derivMemMassOp`,
  `Papers.arxiv_2606_28883.derivMemMassOp_inner_self_energyNorm`,
  `Papers.arxiv_2606_28883.derivMemMassOp_isStrictlyPositive`: eqs. (5.6), (5.7), (5.9).
* `Papers.arxiv_2606_28883.derivMem_energy_estimate_positive`,
  `Papers.arxiv_2606_28883.derivMem_energy_estimate_accretive`: continuous estimates (eq. (5.8)
  and sharp repair of eq. (5.10)).
* `Papers.arxiv_2606_28883.IsDerivMemCrankNicolson`,
  `Papers.arxiv_2606_28883.derivMem_crankNicolson_stability`,
 * `Papers.arxiv_2606_28883.derivMemSplitOp`,
  `Papers.arxiv_2606_28883.IsDerivMemSplittingScheme`,
  `Papers.arxiv_2606_28883.derivMem_splitting_stability`: Theorems 4 and 5.
* `Papers.arxiv_2606_28883.erratum1_theorem4_counterexample`,
  `Papers.arxiv_2606_28883.erratum2_elimination_counterexample`,
  `Papers.arxiv_2606_28883.erratum3_lemma1_counterexample`,
  `Papers.arxiv_2606_28883.nonvacuity_witness_extSystem`: counterexamples and joint non-vacuity.

## Source correspondence

* `split-mem.tex` (`arXiv:2606.28883`):
  - Section 5.1, eqs. (5.1)--(5.10): `IsDerivMemorySol`, `IsDerivMemExtendedLocalSol`,
    `derivMemory_iff_extendedLocal`, `derivMemMainOp`, `derivMemMassOp`,
    `derivMemMainOp_isAccretive`, `derivMemMainOp_isStrictlyPositive`,
    `derivMemMassOp_isSymmetric`, `derivMemMassOp_inner_self`,
    `derivMemMassOp_inner_self_energyNorm`, `derivMemMassOp_isAccretive`,
    `derivMemMassOp_isStrictlyPositive`, `derivMemMassOp_inner_init`,
    `derivMem_energy_estimate_positive`, `derivMem_energy_estimate_accretive`.
  - Section 5.2, eqs. (5.11)--(5.14), Theorems 4 and 5:
    `IsDerivMemCrankNicolson`, `derivMem_crankNicolson_stability`, `derivMemSplitOp`,
    `IsDerivMemSplittingScheme`, `derivMem_splitting_stability`.

## Formalization Notes

* **Erratum 1** (Section 5.1, eq. (5.10), line 764; Section 5.2, Theorem 4 `\label{t-4}` and
  Theorem 5 `\label{t-5}`, eq. (5.12), line 795): `(B_vec u^0, u^0)` equals
  `‖u₀‖^2 + ∑_{i=1}^m (a_i / b_i) ‖u₀‖_B^2` rather than `‖u₀‖^2` when `u₀ ∉ ker B`. Formalized
  sharply in `derivMem_energy_estimate_accretive`, `derivMem_crankNicolson_stability`, and
  `derivMem_splitting_stability`, and refuted as stated in `erratum1_theorem4_counterexample`.
* **Erratum 2** (Section 4.1, eq. (4.12), lines 495--500): substituting eq. (4.11) into eq. (4.9)
  yields `(I + σ τ A + σ^2 τ^2 μ B) y^{n+σ} = y^n - σ τ ∑_i a_i B χ_i^n`, whereas eq. (4.12)
  writes `(I + σ τ A + σ τ μ B) y^{n+σ} = 2 y^n - ∑_i a_i B χ_i^n`; refuted in
  `erratum2_elimination_counterexample`.
* **Erratum 3** (Section 4.1, Lemma 1 `\label{l-1}`, line 442): the inequality
  `⟪D (u - v), w⟫ ≥ (‖u‖_D - ‖v‖_D) ‖w‖_D` requires `‖v‖_D ≤ ‖u‖_D`; refuted without that
  assumption in `erratum3_lemma1_counterexample`.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_28883

/-! ### Section 5.1: Derivative-memory Cauchy problem and local extended system -/

section DerivativeMemorySystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Homogeneous integro-differential Cauchy problem with memory of the time derivative
(eqs. (2.2), (3.1), (5.1)):
`du/dt + A u + ∫_0^t k(t - s) B (du/ds)(s) ds = 0` on `0 ≤ t ≤ T` with `u(0) = u₀`. -/
def IsDerivMemorySol {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) (u₀ : H) (T : ℝ)
    (u du : ℝ → H) : Prop :=
  u 0 = u₀ ∧ Continuous du ∧
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    HasDerivAt u (du t) t ∧
    du t + A (u t) + ∫ s in (0 : ℝ)..t, expSumKernel a b (t - s) • B (du s) = 0

/-- Local extended first-order ODE system (eqs. (3.4), (3.6), (5.4)) for derivative memory:
`du/dt + A u + ∑_i a_i B u_i = 0`, `du_i/dt + b_i u_i - du/dt = 0`, `u(0) = u₀`, `u_i(0) = 0`. -/
def IsDerivMemExtendedLocalSol {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) (u₀ : H) (T : ℝ)
    (u : ℝ → H) (v : Fin m → ℝ → H) : Prop :=
  u 0 = u₀ ∧
  (∀ i : Fin m, v i 0 = 0) ∧
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    HasDerivAt u (-A (u t) - ∑ i : Fin m, a i • B (v i t)) t ∧
    ∀ i : Fin m,
      HasDerivAt (v i) ((-A (u t) - ∑ j : Fin m, a j • B (v j t)) - b i • v i t) t

/-- Equivalence between the nonlocal derivative-memory equation (eq. (5.1)) and the local
extended system (eqs. (3.4), (5.4)) via `u_i(t) = ∫_0^t exp(-b_i (t - s)) (du/ds)(s) ds`
(eq. (5.3)). -/
theorem derivMemory_iff_extendedLocal [CompleteSpace H] {m : ℕ} (A B : H →L[ℝ] H)
    (a b : Fin m → ℝ) (u₀ : H) (T : ℝ) {u du : ℝ → H} (hdu : Continuous du)
    (hud : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt u (du t) t) :
    IsDerivMemorySol A B a b u₀ T u du ↔
      IsDerivMemExtendedLocalSol A B a b u₀ T u (auxMemState b du) := by
  constructor
  · intro hmem
    refine ⟨hmem.1, fun i ↦ auxMemState_zero b du i, fun t ht ↦ ?_⟩
    have heq0 := (hmem.2.2 t ht).2
    rw [volterraIntegral_eq_sum_auxMemState B a b hdu t] at heq0
    have hdu_eq : du t = -A (u t) - ∑ i : Fin m, a i • B (auxMemState b du i t) := by
      calc du t = (du t + A (u t) + ∑ i : Fin m, a i • B (auxMemState b du i t)) -
            (A (u t) + ∑ i : Fin m, a i • B (auxMemState b du i t)) := by abel
        _ = -A (u t) - ∑ i : Fin m, a i • B (auxMemState b du i t) := by rw [heq0]; abel
    refine ⟨by rw [← hdu_eq]; exact hud t ht, fun i ↦ ?_⟩
    rw [← hdu_eq]
    exact hasDerivAt_auxMemState b hdu i t
  · intro hext
    refine ⟨hext.1, hdu, fun t ht ↦ ⟨hud t ht, ?_⟩⟩
    have hd1 := (hext.2.2 t ht).1
    have hdu_eq : du t = -A (u t) - ∑ i : Fin m, a i • B (auxMemState b du i t) :=
      (hud t ht).unique hd1
    rw [volterraIntegral_eq_sum_auxMemState B a b hdu t, hdu_eq]
    abel

/-- Block-diagonal main operator `A_vec = diag(A, a_1 B, ..., a_m B)` (eq. (5.6)). -/
@[expose]
def derivMemMainOp {m : ℕ} (A B : H →L[ℝ] H) (a _b : Fin m → ℝ) :
    ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  extDiagOp A (fun i ↦ a i • B)

theorem derivMemMainOp_fst {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) (x : ExtHilbert H m) :
    (derivMemMainOp A B a b x).ofLp.1 = A x.ofLp.1 :=
  rfl

@[simp]
theorem withLp_fst_derivMemMainOp {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ)
    (x : ExtHilbert H m) :
    WithLp.fst (derivMemMainOp A B a b x) = A x.ofLp.1 :=
  rfl

theorem derivMemMainOp_snd {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ)
    (x : ExtHilbert H m) (i : Fin m) :
    (derivMemMainOp A B a b x).ofLp.2.ofLp i = a i • B (x.ofLp.2.ofLp i) :=
  rfl

@[simp]
theorem withLp_snd_derivMemMainOp {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ)
    (x : ExtHilbert H m) (i : Fin m) :
    (WithLp.snd (derivMemMainOp A B a b x)).ofLp i = a i • B (x.ofLp.2.ofLp i) :=
  rfl

/-- Accretivity `A_vec ≥ 0` (eq. (5.9)) for `A ≥ 0`, `B ≥ 0`, and `a_i ≥ 0`. -/
theorem derivMemMainOp_isAccretive {m : ℕ} {A B : H →L[ℝ] H}
    (hA : IsAccretive A) (hB : IsAccretive B) {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i)
    (b : Fin m → ℝ) :
    IsAccretive (derivMemMainOp A B a b) :=
  extDiagOp_isAccretive hA fun i ↦ hB.smul (ha i)

/-- Strict positivity `A_vec = A_vec^* > 0` (eq. (5.7)) for `A = A^* > 0`, `B = B^* > 0`,
and `a_i > 0`. -/
theorem derivMemMainOp_isStrictlyPositive {m : ℕ} {A B : H →L[ℝ] H}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) {a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    (b : Fin m → ℝ) :
    IsStrictlyPositive (derivMemMainOp A B a b) :=
  extDiagOp_isStrictlyPositive hA fun i ↦ hB.smul (ha i)

/-- Coupled mass operator `B_vec` in eq. (5.6):
`(x_0, (x_i)) ↦ (x_0 + ∑_i (a_i / b_i) B (x_0 - x_i), ((a_i / b_i) B (x_i - x_0))_i)`. -/
@[expose]
def derivMemMassOp {m : ℕ} (B : H →L[ℝ] H) (a b : Fin m → ℝ) :
    ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  mkExtOp
    (extFstCLM H m +
      ∑ i : Fin m, ((a i / b i) • B).comp (extFstCLM H m - extSndCLM H m i))
    (fun i ↦ ((a i / b i) • B).comp (extSndCLM H m i - extFstCLM H m))

theorem derivMemMassOp_fst {m : ℕ} (B : H →L[ℝ] H) (a b : Fin m → ℝ) (x : ExtHilbert H m) :
    (derivMemMassOp B a b x).ofLp.1 =
      x.ofLp.1 + ∑ i : Fin m, (a i / b i) • B (x.ofLp.1 - x.ofLp.2.ofLp i) := by
  rw [derivMemMassOp, mkExtOp_fst, add_apply, sum_apply]
  rfl

@[simp]
theorem withLp_fst_derivMemMassOp {m : ℕ} (B : H →L[ℝ] H) (a b : Fin m → ℝ)
    (x : ExtHilbert H m) :
    WithLp.fst (derivMemMassOp B a b x) =
      x.ofLp.1 + ∑ i : Fin m, (a i / b i) • B (x.ofLp.1 - x.ofLp.2.ofLp i) :=
  derivMemMassOp_fst B a b x

theorem derivMemMassOp_snd {m : ℕ} (B : H →L[ℝ] H) (a b : Fin m → ℝ)
    (x : ExtHilbert H m) (i : Fin m) :
    (derivMemMassOp B a b x).ofLp.2.ofLp i =
      (a i / b i) • B (x.ofLp.2.ofLp i - x.ofLp.1) :=
  rfl

@[simp]
theorem withLp_snd_derivMemMassOp {m : ℕ} (B : H →L[ℝ] H) (a b : Fin m → ℝ)
    (x : ExtHilbert H m) (i : Fin m) :
    (WithLp.snd (derivMemMassOp B a b x)).ofLp i =
      (a i / b i) • B (x.ofLp.2.ofLp i - x.ofLp.1) :=
  rfl

/-- Symmetry `B_vec = B_vec^*` (eqs. (5.7), (5.9)) when `B` is symmetric. -/
theorem derivMemMassOp_isSymmetric {m : ℕ} {B : H →L[ℝ] H} (hBSym : B.IsSymmetric)
    (a b : Fin m → ℝ) :
    (derivMemMassOp B a b).IsSymmetric := by
  intro x y
  change ⟪derivMemMassOp B a b x, y⟫ = ⟪x, derivMemMassOp B a b y⟫
  simp only [extHilbert_inner, derivMemMassOp_fst, derivMemMassOp_snd, inner_add_left,
    inner_add_right, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [add_assoc, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg_x : B (x.ofLp.2.ofLp i - x.ofLp.1) = -B (x.ofLp.1 - x.ofLp.2.ofLp i) := by
    rw [← map_neg, neg_sub]
  have hneg_y : B (y.ofLp.2.ofLp i - y.ofLp.1) = -B (y.ofLp.1 - y.ofLp.2.ofLp i) := by
    rw [← map_neg, neg_sub]
  rw [hneg_x, hneg_y, inner_neg_left, inner_neg_right, ← mul_add, ← mul_add,
    ← sub_eq_add_neg, ← sub_eq_add_neg, ← inner_sub_right, ← inner_sub_left]
  congr 1
  exact hBSym _ _

/-- Exact quadratic-form identity for `derivMemMassOp B a b`:
`⟪B_vec x, x⟫ = ‖x_0‖^2 + ∑_i (a_i / b_i) ⟪B (x_0 - x_i), x_0 - x_i⟫`. -/
theorem derivMemMassOp_inner_self {m : ℕ} (B : H →L[ℝ] H) (a b : Fin m → ℝ)
    (x : ExtHilbert H m) :
    ⟪derivMemMassOp B a b x, x⟫ =
      ‖x.ofLp.1‖ ^ 2 +
        ∑ i : Fin m, (a i / b i) *
          ⟪B (x.ofLp.1 - x.ofLp.2.ofLp i), x.ofLp.1 - x.ofLp.2.ofLp i⟫ := by
  simp only [extHilbert_inner, derivMemMassOp_fst, derivMemMassOp_snd, inner_add_left,
    sum_inner, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : B (x.ofLp.2.ofLp i - x.ofLp.1) = -B (x.ofLp.1 - x.ofLp.2.ofLp i) := by
    rw [← map_neg, neg_sub]
  rw [hneg, inner_neg_left, ← mul_add, ← sub_eq_add_neg, ← inner_sub_right]

/-- Exact quadratic-form identity in the `B`-energy norm when `hB : IsStrictlyPositive B`:
`⟪B_vec x, x⟫ = ‖x_0‖^2 + ∑_i (a_i / b_i) ‖x_0 - x_i‖_B^2`. -/
theorem derivMemMassOp_inner_self_energyNorm {m : ℕ} {B : H →L[ℝ] H}
    (hB : IsStrictlyPositive B) (a b : Fin m → ℝ) (x : ExtHilbert H m) :
    ⟪derivMemMassOp B a b x, x⟫ =
      ‖x.ofLp.1‖ ^ 2 +
        ∑ i : Fin m, (a i / b i) * B.energyNorm (x.ofLp.1 - x.ofLp.2.ofLp i) ^ 2 := by
  rw [derivMemMassOp_inner_self]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [B.energyNorm_sq hB.nonneg, ContinuousLinearMap.energyNormSq_def, RCLike.re_to_real]
  have hsym : ⟪B (x.ofLp.1 - x.ofLp.2.ofLp i), x.ofLp.1 - x.ofLp.2.ofLp i⟫ =
      ⟪x.ofLp.1 - x.ofLp.2.ofLp i, B (x.ofLp.1 - x.ofLp.2.ofLp i)⟫ := hB.isSymmetric _ _
  rw [hsym]

/-- Accretivity `B_vec ≥ 0` (eqs. (5.7), (5.9)) for `B ≥ 0`, `a_i ≥ 0`, and `b_i > 0`. -/
theorem derivMemMassOp_isAccretive {m : ℕ} {B : H →L[ℝ] H} (hB : IsAccretive B)
    {a b : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) :
    IsAccretive (derivMemMassOp B a b) := by
  rw [isAccretive_def]
  intro x
  rw [derivMemMassOp_inner_self]
  refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (div_nonneg (ha i) (le_of_lt (hb i))) (isAccretive_def.mp hB _)

/-- Strict positivity `B_vec = B_vec^* > 0` for `B = B^* > 0`, `a_i > 0`, and `b_i > 0`:
if `⟪B_vec x, x⟫ = 0`, then `x_0 = 0` and `x_0 - x_i = 0` by injectivity of `B`. -/
theorem derivMemMassOp_isStrictlyPositive {m : ℕ} {B : H →L[ℝ] H} (hB : IsStrictlyPositive B)
    {a b : Fin m → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IsStrictlyPositive (derivMemMassOp B a b) := by
  rw [isStrictlyPositive_def]
  refine ⟨derivMemMassOp_isSymmetric hB.isSymmetric a b, fun x hx ↦ ?_⟩
  rw [derivMemMassOp_inner_self]
  have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ (a i / b i) * ⟪B (x.ofLp.1 - x.ofLp.2.ofLp i), x.ofLp.1 - x.ofLp.2.ofLp i⟫ := by
    intro i _
    exact mul_nonneg (div_nonneg (le_of_lt (ha i)) (le_of_lt (hb i)))
      (isAccretive_def.mp hB.isAccretive _)
  have hsum_nonneg : 0 ≤ ∑ i : Fin m,
      (a i / b i) * ⟪B (x.ofLp.1 - x.ofLp.2.ofLp i), x.ofLp.1 - x.ofLp.2.ofLp i⟫ :=
    Finset.sum_nonneg hterm_nonneg
  by_cases hx1 : x.ofLp.1 = 0
  · have hex : ∃ i : Fin m, x.ofLp.2.ofLp i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (extHilbert_ext hx1 hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hdiff_ne : x.ofLp.1 - x.ofLp.2.ofLp i₀ ≠ 0 := by
      rw [hx1, zero_sub]
      exact neg_ne_zero.mpr hi₀
    have hsum_pos : 0 < ∑ i : Fin m,
        (a i / b i) * ⟪B (x.ofLp.1 - x.ofLp.2.ofLp i), x.ofLp.1 - x.ofLp.2.ofLp i⟫ := by
      refine Finset.sum_pos' hterm_nonneg ⟨i₀, Finset.mem_univ i₀, ?_⟩
      exact mul_pos (div_pos (ha i₀) (hb i₀)) (hB.inner_pos hdiff_ne)
    have hnorm0 : ‖x.ofLp.1‖ ^ 2 = 0 := by
      rw [hx1]
      simp
    linarith
  · have hx1_pos : 0 < ‖x.ofLp.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx1)
    linarith

/-- Initial quadratic form `⟪B_vec (initVecState u₀), initVecState u₀⟫` for eq. (5.6):
equals `‖u₀‖^2 + ∑_i (a_i / b_i) ‖u₀‖_B^2` (identifying the missing term in eqs. (5.10), (5.12)). -/
theorem derivMemMassOp_inner_init {m : ℕ} {B : H →L[ℝ] H}
    (hB : IsStrictlyPositive B) (a b : Fin m → ℝ) (u₀ : H) :
    ⟪derivMemMassOp B a b (initVecState u₀), initVecState u₀⟫ =
      ‖u₀‖ ^ 2 + ∑ i : Fin m, (a i / b i) * B.energyNorm u₀ ^ 2 := by
  rw [derivMemMassOp_inner_self_energyNorm hB]
  simp only [initVecState_fst, initVecState_snd, sub_zero]

/-- Initial `B_vec`-energy norm squared
`(derivMemMassOp B a b).energyNorm (initVecState u₀) ^ 2`. -/
theorem derivMemMassOp_energyNorm_init_sq {m : ℕ} {B : H →L[ℝ] H}
    (hB : IsStrictlyPositive B) {a b : Fin m → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (u₀ : H) :
    (derivMemMassOp B a b).energyNorm (initVecState u₀) ^ 2 =
      ‖u₀‖ ^ 2 + ∑ i : Fin m, (a i / b i) * B.energyNorm u₀ ^ 2 := by
  have hBvec := derivMemMassOp_isStrictlyPositive hB ha hb
  have hsym : ⟪derivMemMassOp B a b (initVecState u₀), initVecState u₀⟫ =
      ⟪initVecState u₀, derivMemMassOp B a b (initVecState u₀)⟫ := hBvec.isSymmetric _ _
  rw [(derivMemMassOp B a b).energyNorm_sq hBvec.nonneg, ContinuousLinearMap.energyNormSq_def,
    RCLike.re_to_real, ← hsym, derivMemMassOp_inner_init hB]

/-- Continuous energy estimate (eq. (5.8)) for `A = A^* > 0`, `B = B^* > 0`, `a_i > 0`, `b_i > 0`:
`‖u(t)‖_A^2 + ∑_{i=1}^m a_i ‖u_i(t)‖_B^2 ≤ ‖u₀‖_A^2`. -/
theorem derivMem_energy_estimate_positive {m : ℕ} {A B : H →L[ℝ] H}
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {u₀ : H} {T : ℝ}
    {u : ℝ → H} {v : Fin m → ℝ → H}
    (hsol : IsDerivMemExtendedLocalSol A B a b u₀ T u v)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    A.energyNorm (u t) ^ 2 + ∑ i : Fin m, a i * B.energyNorm (v i t) ^ 2 ≤
      A.energyNorm u₀ ^ 2 := by
  let E (r : ℝ) : ℝ := ⟪A (u r), u r⟫ + ∑ i : Fin m, a i * ⟪B (v i r), v i r⟫
  have hE_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∃ d : ℝ, HasDerivAt E d s ∧ d ≤ 0 := by
    intro s hs
    set du_s := -A (u s) - ∑ i : Fin m, a i • B (v i s)
    have hAu : HasDerivAt (fun r ↦ A (u r)) (A du_s) s :=
      A.hasFDerivAt.comp_hasDerivAt s (hsol.2.2 s hs).1
    have hpair_u := hAu.inner ℝ (hsol.2.2 s hs).1
    have hsym_u : ⟪A (u s), du_s⟫ = ⟪A du_s, u s⟫ := by
      have h1 : ⟪A (u s), du_s⟫ = ⟪u s, A du_s⟫ := hA.isSymmetric _ _
      rw [h1, real_inner_comm]
    have hdu : HasDerivAt (fun r ↦ ⟪A (u r), u r⟫) (2 * ⟪A (u s), du_s⟫) s := by
      convert hpair_u using 1
      linarith
    have hdv : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun r ↦ a i * ⟪B (v i r), v i r⟫)
          (a i * (2 * ⟪B (v i s), du_s - b i • v i s⟫)) s := by
      intro i _
      have hdvi := (hsol.2.2 s hs).2 i
      have hBvi : HasDerivAt (fun r ↦ B (v i r)) (B (du_s - b i • v i s)) s :=
        B.hasFDerivAt.comp_hasDerivAt s hdvi
      have hpair := hBvi.inner ℝ hdvi
      have hsym_v : ⟪B (v i s), du_s - b i • v i s⟫ = ⟪B (du_s - b i • v i s), v i s⟫ := by
        have h1 : ⟪B (v i s), du_s - b i • v i s⟫ = ⟪v i s, B (du_s - b i • v i s)⟫ :=
          hB.isSymmetric _ _
        rw [h1, real_inner_comm]
      have hpair' : HasDerivAt (fun r ↦ ⟪B (v i r), v i r⟫)
          (2 * ⟪B (v i s), du_s - b i • v i s⟫) s := by
        convert hpair using 1
        linarith
      exact hpair'.const_mul (a i)
    refine ⟨2 * ⟪A (u s), du_s⟫ + ∑ i : Fin m, a i * (2 * ⟪B (v i s), du_s - b i • v i s⟫),
      hdu.add (HasDerivAt.fun_sum hdv), ?_⟩
    have hsum_v :
        (∑ i : Fin m, a i * (2 * ⟪B (v i s), du_s - b i • v i s⟫)) =
          2 * ∑ i : Fin m, a i * ⟪B (v i s), du_s⟫ -
            2 * ∑ i : Fin m, a i * b i * ⟪B (v i s), v i s⟫ := by
      have hterm (i : Fin m) :
          a i * (2 * ⟪B (v i s), du_s - b i • v i s⟫) =
            2 * (a i * ⟪B (v i s), du_s⟫) - 2 * (a i * b i * ⟪B (v i s), v i s⟫) := by
        rw [inner_sub_right, real_inner_smul_right]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcomb :
        2 * ⟪A (u s), du_s⟫ + 2 * ∑ i : Fin m, a i * ⟪B (v i s), du_s⟫ =
          -2 * ⟪du_s, du_s⟫ := by
      have h1 : ⟪A (u s), du_s⟫ + ∑ i : Fin m, a i * ⟪B (v i s), du_s⟫ = -⟪du_s, du_s⟫ := by
        have hsum_inner :
            ∑ i : Fin m, a i * ⟪B (v i s), du_s⟫ =
              ⟪∑ i : Fin m, a i • B (v i s), du_s⟫ := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_left, RCLike.conj_to_real]
        rw [hsum_inner, ← inner_add_left]
        have hneg_du : A (u s) + ∑ i : Fin m, a i • B (v i s) = -du_s := by
          simp only [du_s]
          abel
        rw [hneg_du, inner_neg_left]
      linarith
    have hdu_nonneg : 0 ≤ ⟪du_s, du_s⟫ := real_inner_self_nonneg
    have hB_nonneg : 0 ≤ ∑ i : Fin m, a i * b i * ⟪B (v i s), v i s⟫ := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      exact mul_nonneg (mul_nonneg (le_of_lt (ha i)) (le_of_lt (hb i)))
        (hB.isPositive.inner_nonneg_left (v i s))
    linarith
  have hanti : AntitoneOn E (Set.Icc (0 : ℝ) T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs ↦ by
        rcases hE_deriv s hs with ⟨d, hd, _⟩
        exact hd.continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rcases hE_deriv s (interior_subset hs) with ⟨d, hd, _⟩
        exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rcases hE_deriv s (interior_subset hs) with ⟨d, hd, hd0⟩
        rwa [hd.deriv])
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hle : E t ≤ E 0 := hanti h0 ht ht.1
  have hE0 : E 0 = A.energyNorm u₀ ^ 2 := by
    simp only [E, hsol.1, hsol.2.1, map_zero, inner_zero_left, mul_zero, Finset.sum_const_zero,
      add_zero, A.energyNorm_sq hA.nonneg, ContinuousLinearMap.energyNormSq_def, RCLike.re_to_real]
    exact hA.isSymmetric u₀ u₀
  have hEt : E t = A.energyNorm (u t) ^ 2 + ∑ i : Fin m, a i * B.energyNorm (v i t) ^ 2 := by
    simp only [E, A.energyNorm_sq hA.nonneg, ContinuousLinearMap.energyNormSq_def,
      RCLike.re_to_real]
    congr 1
    · exact hA.isSymmetric (u t) (u t)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [B.energyNorm_sq hB.nonneg, ContinuousLinearMap.energyNormSq_def, RCLike.re_to_real]
      have hsym : ⟪B (v i t), v i t⟫ = ⟪v i t, B (v i t)⟫ := hB.isSymmetric _ _
      rw [hsym]
  linarith

/-- Sharp continuous energy estimate for accretive `A ≥ 0` and `B = B^* > 0` (repairing eq. (5.10)):
`‖u(t)‖^2 ≤ ‖u₀‖^2 + ∑_{i=1}^m (a_i / b_i) ‖u₀‖_B^2` for `0 ≤ t ≤ T`. -/
theorem derivMem_energy_estimate_accretive {m : ℕ} {A B : H →L[ℝ] H}
    (hA : IsAccretive A) (hB : IsStrictlyPositive B) {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {u₀ : H} {T : ℝ}
    {u : ℝ → H} {v : Fin m → ℝ → H}
    (hsol : IsDerivMemExtendedLocalSol A B a b u₀ T u v)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ∑ i : Fin m, (a i / b i) * B.energyNorm u₀ ^ 2 := by
  let E (r : ℝ) : ℝ :=
    ⟪u r, u r⟫ + ∑ i : Fin m, (a i / b i) * ⟪B (u r - v i r), u r - v i r⟫
  have hE_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∃ d : ℝ, HasDerivAt E d s ∧ d ≤ 0 := by
    intro s hs
    set du_s := -A (u s) - ∑ i : Fin m, a i • B (v i s)
    have hdu_pair := (hsol.2.2 s hs).1.inner ℝ (hsol.2.2 s hs).1
    have hdu : HasDerivAt (fun r ↦ ⟪u r, u r⟫) (2 * ⟪du_s, u s⟫) s := by
      convert hdu_pair using 1
      rw [real_inner_comm]
      ring
    have hdv : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun r ↦ (a i / b i) * ⟪B (u r - v i r), u r - v i r⟫)
          ((a i / b i) * (2 * ⟪B (u s - v i s), b i • v i s⟫)) s := by
      intro i _
      have hdiff_deriv : HasDerivAt (fun r ↦ u r - v i r) (b i • v i s) s := by
        convert (hsol.2.2 s hs).1.sub ((hsol.2.2 s hs).2 i) using 1
        abel
      have hBdiff : HasDerivAt (fun r ↦ B (u r - v i r)) (B (b i • v i s)) s :=
        B.hasFDerivAt.comp_hasDerivAt s hdiff_deriv
      have hpair := hBdiff.inner ℝ hdiff_deriv
      have hsym : ⟪B (u s - v i s), b i • v i s⟫ = ⟪B (b i • v i s), u s - v i s⟫ := by
        have h1 : ⟪B (u s - v i s), b i • v i s⟫ = ⟪u s - v i s, B (b i • v i s)⟫ :=
          hB.isSymmetric _ _
        rw [h1, real_inner_comm]
      have hpair' : HasDerivAt (fun r ↦ ⟪B (u r - v i r), u r - v i r⟫)
          (2 * ⟪B (u s - v i s), b i • v i s⟫) s := by
        convert hpair using 1
        linarith
      exact hpair'.const_mul (a i / b i)
    refine ⟨2 * ⟪du_s, u s⟫ +
        ∑ i : Fin m, (a i / b i) * (2 * ⟪B (u s - v i s), b i • v i s⟫),
      hdu.add (HasDerivAt.fun_sum hdv), ?_⟩
    have hexpand_u :
        2 * ⟪du_s, u s⟫ =
          -2 * ⟪A (u s), u s⟫ - 2 * ∑ i : Fin m, a i * ⟪B (v i s), u s⟫ := by
      simp only [du_s, sub_eq_add_neg, inner_add_left, inner_neg_left, sum_inner,
        inner_smul_left, RCLike.conj_to_real]
      ring
    have hexpand_v :
        (∑ i : Fin m, (a i / b i) * (2 * ⟪B (u s - v i s), b i • v i s⟫)) =
          2 * ∑ i : Fin m, a i * ⟪B (v i s), u s⟫ -
            2 * ∑ i : Fin m, a i * ⟪B (v i s), v i s⟫ := by
      have hterm (i : Fin m) :
          (a i / b i) * (2 * ⟪B (u s - v i s), b i • v i s⟫) =
            2 * (a i * ⟪B (v i s), u s⟫) - 2 * (a i * ⟪B (v i s), v i s⟫) := by
        rw [map_sub, inner_sub_left, real_inner_smul_right, real_inner_smul_right]
        have hsym : ⟪B (u s), v i s⟫ = ⟪B (v i s), u s⟫ := by
          have h1 : ⟪B (u s), v i s⟫ = ⟪u s, B (v i s)⟫ := hB.isSymmetric _ _
          rw [h1, real_inner_comm]
        rw [hsym]
        have hcancel : (a i / b i) * b i = a i := div_mul_cancel₀ _ (ne_of_gt (hb i))
        calc (a i / b i) * (2 * (b i * ⟪B (v i s), u s⟫ - b i * ⟪B (v i s), v i s⟫))
            = 2 * (((a i / b i) * b i) * ⟪B (v i s), u s⟫) -
                2 * (((a i / b i) * b i) * ⟪B (v i s), v i s⟫) := by ring
          _ = 2 * (a i * ⟪B (v i s), u s⟫) - 2 * (a i * ⟪B (v i s), v i s⟫) := by
              rw [hcancel]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hA_nonneg : 0 ≤ ⟪A (u s), u s⟫ := isAccretive_def.mp hA (u s)
    have hB_nonneg : 0 ≤ ∑ i : Fin m, a i * ⟪B (v i s), v i s⟫ := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      exact mul_nonneg (le_of_lt (ha i)) (hB.isPositive.inner_nonneg_left (v i s))
    linarith
  have hanti : AntitoneOn E (Set.Icc (0 : ℝ) T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs ↦ by
        rcases hE_deriv s hs with ⟨d, hd, _⟩
        exact hd.continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rcases hE_deriv s (interior_subset hs) with ⟨d, hd, _⟩
        exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rcases hE_deriv s (interior_subset hs) with ⟨d, hd, hd0⟩
        rwa [hd.deriv])
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hle : E t ≤ E 0 := hanti h0 ht ht.1
  have hE0 : E 0 = ‖u₀‖ ^ 2 + ∑ i : Fin m, (a i / b i) * B.energyNorm u₀ ^ 2 := by
    simp only [E, hsol.1, hsol.2.1, sub_zero, real_inner_self_eq_norm_sq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [B.energyNorm_sq hB.nonneg, ContinuousLinearMap.energyNormSq_def, RCLike.re_to_real]
    have hsym : ⟪B u₀, u₀⟫ = ⟪u₀, B u₀⟫ := hB.isSymmetric u₀ u₀
    rw [hsym]
  have hEt : E t = ‖u t‖ ^ 2 +
      ∑ i : Fin m, (a i / b i) * B.energyNorm (u t - v i t) ^ 2 := by
    simp only [E, real_inner_self_eq_norm_sq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [B.energyNorm_sq hB.nonneg, ContinuousLinearMap.energyNormSq_def, RCLike.re_to_real]
    have hsym : ⟪B (u t - v i t), u t - v i t⟫ =
        ⟪u t - v i t, B (u t - v i t)⟫ := hB.isSymmetric _ _
    rw [hsym]
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, (a i / b i) * B.energyNorm (u t - v i t) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (le_of_lt (ha i)) (le_of_lt (hb i))) (sq_nonneg _)
  linarith

end DerivativeMemorySystem

/-! ### Section 5.2: Crank--Nicolson and component-wise splitting schemes (Theorems 4 and 5) -/

section DerivativeMemorySchemes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single-step energy contraction for the symmetric two-level scheme
`B_vec ((1 / τ) • (y₁ - y₀)) + A_vec ((1 / 2) • (y₁ + y₀)) = 0` when `B_vec = B_vec^* > 0`,
`A_vec ≥ 0`, and `τ > 0`. -/
private theorem crankNicolson_step_energyNorm_le [CompleteSpace H] {m : ℕ}
    {Bvec Avec : ExtHilbert H m →L[ℝ] ExtHilbert H m}
    (hB : IsStrictlyPositive Bvec) (hA : IsAccretive Avec) {τ : ℝ} (hτ : 0 < τ)
    {y₀ y₁ : ExtHilbert H m}
    (heq : Bvec ((1 / τ : ℝ) • (y₁ - y₀)) + Avec ((1 / 2 : ℝ) • (y₁ + y₀)) = 0) :
    Bvec.energyNorm y₁ ≤ Bvec.energyNorm y₀ := by
  have hw_eq : (1 / 2 : ℝ) • (y₁ + y₀) = (1 / 2 : ℝ) • y₁ + (1 - (1 / 2 : ℝ)) • y₀ := by
    rw [smul_add]
    congr 1
    norm_num
  set w := (1 / 2 : ℝ) • y₁ + (1 - (1 / 2 : ℝ)) • y₀
  have hinner_eq : (1 / τ : ℝ) * ⟪Bvec (y₁ - y₀), w⟫ + ⟪Avec w, w⟫ = 0 := by
    have h := congrArg (fun z : ExtHilbert H m ↦ ⟪z, w⟫) heq
    rw [hw_eq] at h
    simpa [inner_add_left, map_smul, inner_smul_left, RCLike.conj_to_real] using h
  have hAw : 0 ≤ ⟪Avec w, w⟫ := isAccretive_def.mp hA w
  have hinv_pos : (0 : ℝ) < 1 / τ := one_div_pos.mpr hτ
  have hBinner : ⟪Bvec (y₁ - y₀), w⟫ ≤ 0 := by nlinarith
  exact energyNorm_le_of_weighted_inner_nonpos hB le_rfl hBinner

/-- Symmetric Crank--Nicolson two-level scheme (eq. (5.11)) for the derivative-memory vector
system (eq. (5.6)): `B_vec ((y^{n+1} - y^n) / τ) + A_vec ((y^{n+1} + y^n) / 2) = 0` with
`y^0 = {u₀, 0, ..., 0}`. -/
def IsDerivMemCrankNicolson {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) (u₀ : H) (τ : ℝ)
    (y : ℕ → ExtHilbert H m) : Prop :=
  y 0 = initVecState u₀ ∧
  ∀ n : ℕ,
    derivMemMassOp B a b ((τ⁻¹) • (y (n + 1) - y n)) +
      derivMemMainOp A B a b ((1 / 2 : ℝ) • (y (n + 1) + y n)) = 0

/-- **Theorem 4** (`\label{t-4}`, Section 5.2, sharp repair of eq. (5.12)): for `A ≥ 0`,
`B = B^* > 0`, `a_i > 0`, `b_i > 0`, and `τ > 0`, the Crank--Nicolson scheme (eq. (5.11)) is
unconditionally stable and satisfies
`‖y^{n+1}‖^2 ≤ ‖u₀‖^2 + ∑_{i=1}^m (a_i / b_i) ‖u₀‖_B^2` for all `n : ℕ`. -/
theorem derivMem_crankNicolson_stability [CompleteSpace H] {m : ℕ} {A B : H →L[ℝ] H}
    (hA : IsAccretive A) (hB : IsStrictlyPositive B) {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {u₀ : H} {τ : ℝ} (hτ : 0 < τ)
    {y : ℕ → ExtHilbert H m} (hy : IsDerivMemCrankNicolson A B a b u₀ τ y) (n : ℕ) :
    ‖(y (n + 1)).ofLp.1‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ∑ i : Fin m, (a i / b i) * B.energyNorm u₀ ^ 2 := by
  have hBvec := derivMemMassOp_isStrictlyPositive hB ha hb
  have hAvec := derivMemMainOp_isAccretive hA hB.isAccretive (fun i ↦ le_of_lt (ha i)) b
  have hstep : ∀ k : ℕ,
      (derivMemMassOp B a b).energyNorm (y (k + 1)) ≤
        (derivMemMassOp B a b).energyNorm (y k) := by
    intro k
    have heq := hy.2 k
    rw [inv_eq_one_div] at heq
    exact crankNicolson_step_energyNorm_le hBvec hAvec hτ heq
  have hle : (derivMemMassOp B a b).energyNorm (y (n + 1)) ≤
      (derivMemMassOp B a b).energyNorm (initVecState u₀) := by
    induction n with
    | zero => rw [← hy.1]; exact hstep 0
    | succ k ih => exact le_trans (hstep (k + 1)) ih
  have hsq : (derivMemMassOp B a b).energyNorm (y (n + 1)) ^ 2 ≤
      (derivMemMassOp B a b).energyNorm (initVecState u₀) ^ 2 :=
    pow_le_pow_left₀ (ContinuousLinearMap.energyNorm_nonneg _ _) hle 2
  have hsym : ⟪derivMemMassOp B a b (y (n + 1)), y (n + 1)⟫ =
      ⟪y (n + 1), derivMemMassOp B a b (y (n + 1))⟫ := hBvec.isSymmetric _ _
  rw [derivMemMassOp_energyNorm_init_sq hB ha hb u₀,
    (derivMemMassOp B a b).energyNorm_sq hBvec.nonneg, ContinuousLinearMap.energyNormSq_def,
    RCLike.re_to_real, ← hsym, derivMemMassOp_inner_self_energyNorm hB] at hsq
  have hsum_nonneg : 0 ≤ ∑ i : Fin m,
      (a i / b i) * B.energyNorm ((y (n + 1)).ofLp.1 - (y (n + 1)).ofLp.2.ofLp i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (le_of_lt (ha i)) (le_of_lt (hb i))) (sq_nonneg _)
  linarith

/-- Component-wise split operators `A_α = diag(A_α, a_1 B, ..., a_m B)` (eq. (5.13))
associated with an additive decomposition `A = ∑_{α=0}^{p-1} A_α`. -/
@[expose]
def derivMemSplitOp {p m : ℕ} (A : Fin p → H →L[ℝ] H) (B : H →L[ℝ] H) (a : Fin m → ℝ)
    (α : Fin p) : ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  extDiagOp (A α) (fun i ↦ a i • B)

theorem derivMemSplitOp_fst {p m : ℕ} (A : Fin p → H →L[ℝ] H) (B : H →L[ℝ] H) (a : Fin m → ℝ)
    (α : Fin p) (x : ExtHilbert H m) :
    (derivMemSplitOp A B a α x).ofLp.1 = A α x.ofLp.1 :=
  rfl

@[simp]
theorem withLp_fst_derivMemSplitOp {p m : ℕ} (A : Fin p → H →L[ℝ] H) (B : H →L[ℝ] H)
    (a : Fin m → ℝ) (α : Fin p) (x : ExtHilbert H m) :
    WithLp.fst (derivMemSplitOp A B a α x) = A α x.ofLp.1 :=
  rfl

theorem derivMemSplitOp_snd {p m : ℕ} (A : Fin p → H →L[ℝ] H) (B : H →L[ℝ] H) (a : Fin m → ℝ)
    (α : Fin p) (x : ExtHilbert H m) (i : Fin m) :
    (derivMemSplitOp A B a α x).ofLp.2.ofLp i = a i • B (x.ofLp.2.ofLp i) :=
  rfl

@[simp]
theorem withLp_snd_derivMemSplitOp {p m : ℕ} (A : Fin p → H →L[ℝ] H) (B : H →L[ℝ] H)
    (a : Fin m → ℝ) (α : Fin p) (x : ExtHilbert H m) (i : Fin m) :
    (WithLp.snd (derivMemSplitOp A B a α x)).ofLp i = a i • B (x.ofLp.2.ofLp i) :=
  rfl

/-- Component-wise splitting scheme (eq. (5.14)) for the derivative-memory problem:
`B_vec ((y^{n+α/p} - y^{n+(α-1)/p}) / τ) + A_α ((y^{n+α/p} + y^{n+(α-1)/p}) / 2) = 0`. -/
def IsDerivMemSplittingScheme {p m : ℕ} (A : Fin p → H →L[ℝ] H) (B : H →L[ℝ] H)
    (a b : Fin m → ℝ) (u₀ : H) (τ : ℝ) (y : ℕ → Fin (p + 1) → ExtHilbert H m) : Prop :=
  y 0 0 = initVecState u₀ ∧
  (∀ n : ℕ, y (n + 1) 0 = y n (Fin.last p)) ∧
  ∀ (n : ℕ) (α : Fin p),
    derivMemMassOp B a b ((τ⁻¹) • (y n α.succ - y n α.castSucc)) +
      derivMemSplitOp A B a α ((1 / 2 : ℝ) • (y n α.succ + y n α.castSucc)) = 0

/-- **Theorem 5** (`\label{t-5}`, Section 5.2, sharp repair of eq. (5.12)): for `A_α ≥ 0`,
`B = B^* > 0`, `a_i > 0`, `b_i > 0`, and `τ > 0`, the component-wise splitting scheme
(eq. (5.14)) is unconditionally stable and satisfies
`‖y^{n+1}‖^2 ≤ ‖u₀‖^2 + ∑_{i=1}^m (a_i / b_i) ‖u₀‖_B^2` for all `n : ℕ`. -/
theorem derivMem_splitting_stability [CompleteSpace H] {p m : ℕ} {A : Fin p → H →L[ℝ] H}
    (hA : ∀ α : Fin p, IsAccretive (A α)) {B : H →L[ℝ] H} (hB : IsStrictlyPositive B)
    {a b : Fin m → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {u₀ : H} {τ : ℝ} (hτ : 0 < τ)
    {y : ℕ → Fin (p + 1) → ExtHilbert H m}
    (hy : IsDerivMemSplittingScheme A B a b u₀ τ y) (n : ℕ) :
    ‖(y (n + 1) 0).ofLp.1‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ∑ i : Fin m, (a i / b i) * B.energyNorm u₀ ^ 2 := by
  have hBvec := derivMemMassOp_isStrictlyPositive hB ha hb
  have hsub : ∀ (k : ℕ) (α : Fin p),
      (derivMemMassOp B a b).energyNorm (y k α.succ) ≤
        (derivMemMassOp B a b).energyNorm (y k α.castSucc) := by
    intro k α
    have hAα : IsAccretive (derivMemSplitOp A B a α) :=
      extDiagOp_isAccretive (hA α) fun i ↦ hB.isAccretive.smul (le_of_lt (ha i))
    have heq := hy.2.2 k α
    rw [inv_eq_one_div] at heq
    exact crankNicolson_step_energyNorm_le hBvec hAα hτ heq
  have hlevel : ∀ k : ℕ,
      (derivMemMassOp B a b).energyNorm (y k (Fin.last p)) ≤
        (derivMemMassOp B a b).energyNorm (y k 0) := by
    intro k
    have hchain : ∀ (j : ℕ) (hj : j ≤ p),
        (derivMemMassOp B a b).energyNorm (y k ⟨j, Nat.lt_succ_of_le hj⟩) ≤
          (derivMemMassOp B a b).energyNorm (y k 0) := by
      intro j
      induction j with
      | zero => intro _; exact le_rfl
      | succ j ih =>
        intro hj
        have hj' : j < p := Nat.lt_of_succ_le hj
        exact le_trans (hsub k ⟨j, hj'⟩) (ih (Nat.le_of_lt hj'))
    exact hchain p le_rfl
  have hstep : ∀ k : ℕ,
      (derivMemMassOp B a b).energyNorm (y (k + 1) 0) ≤
        (derivMemMassOp B a b).energyNorm (y k 0) := by
    intro k
    rw [hy.2.1 k]
    exact hlevel k
  have hle : (derivMemMassOp B a b).energyNorm (y (n + 1) 0) ≤
      (derivMemMassOp B a b).energyNorm (initVecState u₀) := by
    induction n with
    | zero => rw [← hy.1]; exact hstep 0
    | succ k ih => exact le_trans (hstep (k + 1)) ih
  have hsq : (derivMemMassOp B a b).energyNorm (y (n + 1) 0) ^ 2 ≤
      (derivMemMassOp B a b).energyNorm (initVecState u₀) ^ 2 :=
    pow_le_pow_left₀ (ContinuousLinearMap.energyNorm_nonneg _ _) hle 2
  have hsym : ⟪derivMemMassOp B a b (y (n + 1) 0), y (n + 1) 0⟫ =
      ⟪y (n + 1) 0, derivMemMassOp B a b (y (n + 1) 0)⟫ := hBvec.isSymmetric _ _
  rw [derivMemMassOp_energyNorm_init_sq hB ha hb u₀,
    (derivMemMassOp B a b).energyNorm_sq hBvec.nonneg, ContinuousLinearMap.energyNormSq_def,
    RCLike.re_to_real, ← hsym, derivMemMassOp_inner_self_energyNorm hB] at hsq
  have hsum_nonneg : 0 ≤ ∑ i : Fin m,
      (a i / b i) * B.energyNorm ((y (n + 1) 0).ofLp.1 - (y (n + 1) 0).ofLp.2.ofLp i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (le_of_lt (ha i)) (le_of_lt (hb i))) (sq_nonneg _)
  linarith

end DerivativeMemorySchemes

/-! ### Genuine-carrier counterexamples to source discrepancies and joint non-vacuity witness -/

section CounterexamplesAndNonVacuity

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private def vec2 (x y : ℝ) : Vec2 :=
  WithLp.toLp 2 ![x, y]

@[simp]
private lemma vec2_apply_zero (x y : ℝ) : (vec2 x y).ofLp 0 = x := rfl

@[simp]
private lemma vec2_apply_one (x y : ℝ) : (vec2 x y).ofLp 1 = y := rfl

private lemma vec2_inner (u v : Vec2) :
    ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma vec2_norm_sq (u : Vec2) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec2_inner]
  ring

private def skewOp2 : Vec2 →L[ℝ] Vec2 :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then -(ContinuousLinearMap.proj (1 : Fin 2))
      else ContinuousLinearMap.proj (0 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap)

@[simp]
private lemma skewOp2_apply_zero (x : Vec2) : (skewOp2 x).ofLp 0 = -x.ofLp 1 := rfl

@[simp]
private lemma skewOp2_apply_one (x : Vec2) : (skewOp2 x).ofLp 1 = x.ofLp 0 := rfl

private lemma skewOp2_isAccretive : IsAccretive skewOp2 := by
  rw [isAccretive_def]
  intro x
  rw [vec2_inner, skewOp2_apply_zero, skewOp2_apply_one]
  linarith

private def diagPosOp2 : Vec2 →L[ℝ] Vec2 :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then ContinuousLinearMap.proj (0 : Fin 2)
      else (100 : ℝ) • ContinuousLinearMap.proj (1 : Fin 2)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap)

@[simp]
private lemma diagPosOp2_apply_zero (x : Vec2) : (diagPosOp2 x).ofLp 0 = x.ofLp 0 := rfl

@[simp]
private lemma diagPosOp2_apply_one (x : Vec2) : (diagPosOp2 x).ofLp 1 = 100 * x.ofLp 1 := rfl

private lemma diagPosOp2_isStrictlyPositive : IsStrictlyPositive diagPosOp2 := by
  rw [isStrictlyPositive_def]
  refine ⟨fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · change ⟪diagPosOp2 x, y⟫ = ⟪x, diagPosOp2 y⟫
    simp only [vec2_inner, diagPosOp2_apply_zero, diagPosOp2_apply_one]
    ring
  · simp only [vec2_inner, diagPosOp2_apply_zero, diagPosOp2_apply_one]
    by_cases h0 : x.ofLp 0 = 0
    · have h1 : x.ofLp 1 ≠ 0 := by
        intro h1
        apply hx
        apply WithLp.ofLp_injective
        ext i
        fin_cases i <;> assumption
      have hsq : 0 < x.ofLp 1 ^ 2 := by positivity
      nlinarith
    · have hsq : 0 < x.ofLp 0 ^ 2 := by positivity
      nlinarith [sq_nonneg (x.ofLp 1)]

@[simp]
private lemma withLp_fst_mkVecState {m : ℕ} (u : Vec2) (w : Fin m → Vec2) :
    WithLp.fst (mkVecState u w) = u :=
  rfl

@[simp]
private lemma withLp_snd_mkVecState {m : ℕ} (u : Vec2) (w : Fin m → Vec2) :
    WithLp.snd (mkVecState u w) = WithLp.toLp 2 w :=
  rfl

private def cnCounterStep (s : ExtHilbert Vec2 1) : ExtHilbert Vec2 1 :=
  let w0 := s.ofLp.1.ofLp 0
  let w1 := s.ofLp.1.ofLp 1
  let z0 := (s.ofLp.2.ofLp 0).ofLp 0
  let z1 := (s.ofLp.2.ofLp 0).ofLp 1
  let r0 := w1 - (20 / 21 : ℝ) * z0
  let r1 := -w0 - (2000 / 21 : ℝ) * z1
  let dw0 := (101640 / 1065241 : ℝ) * r0 + (882 / 1065241 : ℝ) * r1
  let dw1 := (-882 / 1065241 : ℝ) * r0 + (18480 / 1065241 : ℝ) * r1
  let dz0 := (20 / 21 : ℝ) * dw0 - (2 / 21 : ℝ) * z0
  let dz1 := (20 / 21 : ℝ) * dw1 - (2 / 21 : ℝ) * z1
  mkVecState (vec2 (w0 + dw0) (w1 + dw1)) (fun _ ↦ vec2 (z0 + dz0) (z1 + dz1))

private lemma cnCounterStep_eq (s : ExtHilbert Vec2 1) :
    derivMemMassOp diagPosOp2 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
        (((1 / 10 : ℝ)⁻¹) • (cnCounterStep s - s)) +
      derivMemMainOp skewOp2 diagPosOp2 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
        ((1 / 2 : ℝ) • (cnCounterStep s + s)) = 0 := by
  apply extHilbert_ext
  · apply WithLp.ofLp_injective
    ext j
    fin_cases j <;>
    · rw [WithLp.ofLp_add, Prod.fst_add, WithLp.ofLp_add, Pi.add_apply,
        derivMemMassOp_fst, derivMemMainOp_fst]
      simp [cnCounterStep]
      ring
  · intro i
    fin_cases i
    apply WithLp.ofLp_injective
    ext j
    fin_cases j <;>
    · rw [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_add, Pi.add_apply,
        WithLp.ofLp_add, Pi.add_apply, derivMemMassOp_snd, derivMemMainOp_snd]
      simp [cnCounterStep]
      ring

/-- **Erratum 1 counterexample**: on `H = EuclideanSpace ℝ (Fin 2)` with `m = 1`, `a_0 = 1`,
`b_0 = 1`, skew-symmetric accretive `A(x_0, x_1) = (-x_1, x_0)`, symmetric positive
`B(x_0, x_1) = (x_0, 100 x_1)`, `u₀ = (1, 1)`, and `τ = 1/10`, the Crank--Nicolson iterate
`y : ℕ → ExtHilbert H 1` solving eq. (5.11) satisfies `‖u₀‖^2 < ‖(y 1).ofLp.1‖^2`, refuting
the omitted initial auxiliary energy term in eqs. (5.10) and (5.12) (Theorem 4 `\label{t-4}`). -/
theorem erratum1_theorem4_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (A B : H →L[ℝ] H) (a b : Fin 1 → ℝ) (u₀ : H) (τ : ℝ) (y : ℕ → ExtHilbert H 1),
      IsAccretive A ∧ IsStrictlyPositive B ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ 0 < τ ∧
      IsDerivMemCrankNicolson A B a b u₀ τ y ∧
      ‖u₀‖ ^ 2 < ‖(y 1).ofLp.1‖ ^ 2 := by
  let u₀ : Vec2 := vec2 1 1
  let y : ℕ → ExtHilbert Vec2 1 := fun n ↦ cnCounterStep^[n] (initVecState u₀)
  refine ⟨Vec2, inferInstance, inferInstance, inferInstance, skewOp2, diagPosOp2,
    fun _ ↦ 1, fun _ ↦ 1, u₀, 1 / 10, y, skewOp2_isAccretive, diagPosOp2_isStrictlyPositive,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, by norm_num, ⟨rfl, fun n ↦ ?_⟩, ?_⟩
  · simpa only [y, Function.iterate_succ_apply'] using cnCounterStep_eq (y n)
  · simp only [y, Function.iterate_one, cnCounterStep, initVecState_fst, initVecState_snd,
      mkVecState_fst, vec2_norm_sq, vec2_apply_zero, vec2_apply_one, u₀]
    norm_num

/-- **Erratum 2 counterexample**: on `H = EuclideanSpace ℝ (Fin 2)` with `m = 1`, `a_0 = 1`,
`b_0 = 1`, `A = 0`, `B = I`, `σ = 1`, `τ = 1`, `y^0 = (1, 0)`, `y_0^0 = 0`, the exact weighted
scheme eqs. (4.5)--(4.6) yields `y^{0+σ} = y^1 = (2/3, 0)`, whereas the paper's eq. (4.12)
`(I + σ τ A + σ τ μ B) z = y^0 + χ^0` with `μ = 1/2` and `χ^0 = y^0` yields `z = (4/3, 0)`,
so `z ≠ y^{0+σ}`. -/
theorem erratum2_elimination_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (A B : H →L[ℝ] H) (a b : Fin 1 → ℝ) (σ τ : ℝ) (y0 y1 yAux0 yAux1 z : H),
      IsAccretive A ∧ IsStrictlyPositive B ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      (1 / 2 : ℝ) ≤ σ ∧ 0 < τ ∧
      (1 / τ) • (y1 - y0) + A (σ • y1 + (1 - σ) • y0) +
        ∑ i : Fin 1, a i • B (σ • yAux1 + (1 - σ) • yAux0) = 0 ∧
      (1 / τ) • (yAux1 - yAux0) + b 0 • (σ • yAux1 + (1 - σ) • yAux0) -
        (σ • y1 + (1 - σ) • y0) = 0 ∧
      let r : Fin 1 → ℝ := fun i ↦ 1 / (1 + σ * b i * τ)
      let μ : ℝ := ∑ i : Fin 1, a i * r i
      let χAux : Fin 1 → H := fun i ↦ r i • yAux0
      let χ : H := y0 - ∑ i : Fin 1, a i • B (χAux i)
      z + (σ * τ) • A z + (σ * τ * μ) • B z = y0 + χ ∧
      z ≠ σ • y1 + (1 - σ) • y0 := by
  let y0 : Vec2 := vec2 1 0
  let y1 : Vec2 := vec2 (2 / 3) 0
  let yAux1 : Vec2 := vec2 (1 / 3) 0
  let z : Vec2 := vec2 (4 / 3) 0
  refine ⟨Vec2, inferInstance, inferInstance, 0, ContinuousLinearMap.id ℝ Vec2,
    fun _ ↦ 1, fun _ ↦ 1, 1, 1, y0, y1, 0, yAux1, z,
    isAccretive_zero, isStrictlyPositive_id, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one,
    by norm_num, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · apply WithLp.ofLp_injective
    ext j
    fin_cases j <;> simp [y0, y1, yAux1]; norm_num
  · apply WithLp.ofLp_injective
    ext j
    fin_cases j <;> simp [y0, y1, yAux1]; norm_num
  · dsimp only
    apply WithLp.ofLp_injective
    ext j
    fin_cases j <;> simp [y0, z]; norm_num
  · intro heq
    have h0 := congrArg (fun v : Vec2 ↦ v.ofLp 0) heq
    simp [y0, y1, z] at h0

/-- **Erratum 3 counterexample**: on `H = EuclideanSpace ℝ (Fin 2)` with `D = I`, `σ = 1/2`,
`u = (1, 0)`, `v = (0, 2)`, and `w = (1/2) • u + (1/2) • v = (1/2, 1)`, we have
`⟪D (u - v), w⟫ = -3/2 < -√5 / 2 = (‖u‖_D - ‖v‖_D) * ‖w‖_D`, refuting Lemma 1
without the hypothesis `‖v‖_D ≤ ‖u‖_D`. -/
theorem erratum3_lemma1_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (D : H →L[ℝ] H) (σ : ℝ) (u v : H),
      IsStrictlyPositive D ∧ (1 / 2 : ℝ) ≤ σ ∧
      ⟪D (u - v), σ • u + (1 - σ) • v⟫ <
        (D.energyNorm u - D.energyNorm v) * D.energyNorm (σ • u + (1 - σ) • v) := by
  let D : Vec2 →L[ℝ] Vec2 := ContinuousLinearMap.id ℝ Vec2
  let u : Vec2 := vec2 1 0
  let v : Vec2 := vec2 0 2
  refine ⟨Vec2, inferInstance, inferInstance, inferInstance, D, 1 / 2, u, v,
    isStrictlyPositive_id, le_rfl, ?_⟩
  have hnorm_id (x : Vec2) : D.energyNorm x = ‖x‖ := by
    rw [ContinuousLinearMap.energyNorm_def, ContinuousLinearMap.energyNormSq_def]
    simp [D, RCLike.re_to_real, Real.sqrt_sq (norm_nonneg x)]
  rw [hnorm_id u, hnorm_id v, hnorm_id ((1 / 2 : ℝ) • u + (1 - (1 / 2 : ℝ)) • v)]
  have hinner : ⟪D (u - v), (1 / 2 : ℝ) • u + (1 - (1 / 2 : ℝ)) • v⟫ = -3 / 2 := by
    simp only [D, ContinuousLinearMap.id_apply, vec2_inner, WithLp.ofLp_sub, Pi.sub_apply,
      WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      vec2_apply_zero, vec2_apply_one, u, v]
    norm_num
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 ^ 2 := by
      rw [vec2_norm_sq]
      simp [u, vec2_apply_zero, vec2_apply_one]
    nlinarith [norm_nonneg u]
  have hv_norm : ‖v‖ = 2 := by
    have hsq : ‖v‖ ^ 2 = 2 ^ 2 := by
      rw [vec2_norm_sq]
      simp [v, vec2_apply_zero, vec2_apply_one]
    nlinarith [norm_nonneg v]
  have hw_sq : ‖(1 / 2 : ℝ) • u + (1 - (1 / 2 : ℝ)) • v‖ ^ 2 = 5 / 4 := by
    rw [vec2_norm_sq]
    simp [u, v, vec2_apply_zero, vec2_apply_one]
    norm_num
  have hw_lt : ‖(1 / 2 : ℝ) • u + (1 - (1 / 2 : ℝ)) • v‖ < 3 / 2 := by
    nlinarith [norm_nonneg ((1 / 2 : ℝ) • u + (1 - (1 / 2 : ℝ)) • v)]
  rw [hinner, hu_norm, hv_norm]
  linarith

/-- **Joint non-vacuity witness**: on `H = EuclideanSpace ℝ (Fin 2)` with `m = 1`, `a_0 = 1`,
`b_0 = 1`, `A = I`, and `B = I`, all operator positivity/accretivity hypotheses of Sections 3--5
hold simultaneously and the initial state `initVecState (1, 0)` has strictly positive energy norm
for both `extMassOp B a` and `derivMemMassOp B a b`. -/
theorem nonvacuity_witness_extSystem :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (A B : H →L[ℝ] H) (a b : Fin 1 → ℝ) (u₀ : H),
      IsAccretive A ∧ IsStrictlyPositive B ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      IsStrictlyPositive (extMassOp B a) ∧ IsAccretive (extMainOp A B a b) ∧
      IsStrictlyPositive (derivMemMassOp B a b) ∧ IsAccretive (derivMemMainOp A B a b) ∧
      0 < (extMassOp B a).energyNorm (initVecState u₀) ∧
      0 < (derivMemMassOp B a b).energyNorm (initVecState u₀) := by
  let Id2 : Vec2 →L[ℝ] Vec2 := ContinuousLinearMap.id ℝ Vec2
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let u₀ : Vec2 := vec2 1 0
  have ha : ∀ i, 0 < a i := fun _ ↦ zero_lt_one
  have hb : ∀ i, 0 < b i := fun _ ↦ zero_lt_one
  have hB : IsStrictlyPositive Id2 := isStrictlyPositive_id
  have hinit_ne : (initVecState (m := 1) u₀) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : ExtHilbert Vec2 1 ↦ (x.ofLp.1).ofLp 0) h0
    change (1 : ℝ) = 0 at h1
    exact one_ne_zero h1
  refine ⟨Vec2, inferInstance, inferInstance, inferInstance, Id2, Id2, a, b, u₀,
    isAccretive_id, hB, ha, hb,
    extMassOp_isStrictlyPositive hB ha,
    extMainOp_isAccretive isAccretive_id hB.isSymmetric hB.isAccretive
      (fun i ↦ le_of_lt (ha i)) (fun i ↦ le_of_lt (hb i)),
    derivMemMassOp_isStrictlyPositive hB ha hb,
    derivMemMainOp_isAccretive isAccretive_id isAccretive_id (fun i ↦ le_of_lt (ha i)) b,
    energyNorm_pos (extMassOp_isStrictlyPositive hB ha) hinit_ne,
    energyNorm_pos (derivMemMassOp_isStrictlyPositive hB ha hb) hinit_ne⟩

end CounterexamplesAndNonVacuity

end Papers.arxiv_2606_28883
