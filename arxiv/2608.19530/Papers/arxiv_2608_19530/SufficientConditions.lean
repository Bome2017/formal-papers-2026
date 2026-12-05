module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Kanghui He, Bart De
   Schutter, "On the Value Function of Infinite-Horizon Optimal Control of Piecewise Affine
   Systems", arXiv:2608.19530, https://arxiv.org/abs/2608.19530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19530.ParametricLp

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Sufficient Conditions for Piecewise Affine Value Functions: Local Deadbeat & Two-Step Collapse

Formalizes Section 4.1 and Section 4.2, Part 1 (`\label{sec:suff}`, lines 292–425) of
`arXiv:2608.19530v1`: Assumptions 3–4 (`\label{assum:interior}`, `\label{assum:M}`), Lemma 1
(`\label{lemma1}`) on local one-step deadbeat optimality and piecewise-affine value structure on
a small $p$-norm ball $\Omega_r$, the boundary mode-consistency condition (`ModeConsistentOnBall`)
together with a 2-mode 1D counterexample showing why rank-deficient $R$ can violate mode
consistency on $\Omega_r$ without it, and Proposition 2, Part 1 (`\label{prop:PWA}`, lines
397–425) establishing two-step DP collapse $J_k = J_2 = J^\star_\infty$ on $\Omega_r$ (see
`Papers.«arxiv-2608.19530».GlobalValuePwa` for Proposition 2, Part 2).

## Main definitions

* `Papers.«arxiv-2608.19530».CitocProblem.Assumption3`: Assumption 3 (`\label{assum:interior}`).
* `Papers.«arxiv-2608.19530».CitocProblem.Assumption4`: Assumption 4 (`\label{assum:M}`).
* `Papers.«arxiv-2608.19530».CitocProblem.deadbeatValue`: local one-step deadbeat value function
  on mode $j$.
* `Papers.«arxiv-2608.19530».CitocProblem.ModeConsistentOnBall`: mode-consistency hypothesis on
  $\Omega_r$ ensuring $f_{\mathrm{PWA}}(x, u) = A_j x + B_j u$ for feasible $(x, u) \in \mathcal{D}$
  with $x \in \Omega_r$.

## Main results

* `Papers.«arxiv-2608.19530».CitocProblem.lemma1_deadbeat_optimal` and
  `Papers.«arxiv-2608.19530».CitocProblem.lemma1_pwa_deadbeat_selector`: Lemma 1 (`\label{lemma1}`).
* `Papers.«arxiv-2608.19530».prop2_rank_deficient_R_counterexample`: 1D multi-mode counterexample
  with $R = 0$ satisfying Assumptions 1, 3, and 4 where another mode triggers on $\Omega_r$.
* `Papers.«arxiv-2608.19530».CitocProblem.prop2_part1_two_step_collapse`: Proposition 2, Part 1
  (`J_k = J_2 = J^\star_\infty` and PWA property on $\Omega_r$).

## Source correspondence

* `root.tex`:
  - Section 4.1 (`\label{sec:suff}`, lines 295–365): Assumptions 3–4 (`\label{assum:interior}`,
    `\label{assum:M}`) and Lemma 1 (`\label{lemma1}`).
  - Section 4.2 (`\label{prop:PWA}`, lines 387–425): Proposition 2, Part 1.

## Formalization notes

* In Assumption 4 (`root.tex`, line 308), $M$ is written in $\mathbb{R}^{n \times m}$ for
  $R = M^\top Q B_j$, whereas $Q \in \mathbb{R}^{n_Q \times n}$, $B_j \in \mathbb{R}^{n \times m}$,
  and $R \in \mathbb{R}^{m_R \times m}$ require $M \in \mathbb{R}^{n_Q \times m_R}$.
* In Proposition 2, Part 1 (`root.tex`, lines 407–424), the proof substitutes
  $f_{\mathrm{PWA}}(x, u) = A_j x + B_j u$ for every feasible $(x, u) \in \mathcal{D}$ with
  $x \in \Omega_r$ without ruling out mode transitions at large $u \in \ker R$; formalized via
  `ModeConsistentOnBall` and illustrated by `prop2_rank_deficient_R_counterexample`.
-/

@[expose] public section

open Set Matrix Filter

namespace Papers.arxiv_2608_19530

/-! ### Polyhedral Helpers, Norm Balls, and Linear Epigraphs for `stageNorm` -/

private theorem linear_eq_dotProduct {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (c : ℝ) x, f (c • x) = c * f x)
    (z : Fin d → ℝ) :
    f z = (fun col : Fin d ↦ f (Pi.single col 1)) ⬝ᵥ z := by
  have hz : z = ∑ col : Fin d, z col • Pi.single col (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  have hsum : ∀ (s : Finset (Fin d)) (g : Fin d → (Fin d → ℝ)),
      f (∑ col ∈ s, g col) = ∑ col ∈ s, f (g col) := by
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      have h0 : f 0 = 0 := by
        have := hsmul 0 0
        simpa using this
      simp [h0]
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  conv_lhs => rw [hz]
  rw [hsum]
  simp only [dotProduct, hsmul]
  refine Finset.sum_congr rfl fun col _ ↦ mul_comm _ _

private theorem isMixedPolyhedron_of_dotProduct_le {d : ℕ} {ι : Type*} [Finite ι]
    (a : ι → (Fin d → ℝ)) (b : ι → ℝ) :
    IsMixedPolyhedron {z : Fin d → ℝ | ∀ i, a i ⬝ᵥ z ≤ b i} := by
  let A : Matrix ι (Fin d) ℝ := Matrix.of a
  have heq : {z : Fin d → ℝ | ∀ i, a i ⬝ᵥ z ≤ b i} =
      {z : Fin d → ℝ | (∀ i, (A *ᵥ z) i ≤ b i) ∧
        (∀ j : Fin 0, (0 *ᵥ z) j < (0 : Fin 0 → ℝ) j)} := by
    ext z
    simp [A, mulVec]
  rw [heq]
  exact isMixedPolyhedron_of_finite A b (0 : Matrix (Fin 0) (Fin d) ℝ) 0

private theorem isMixedPolyhedron_of_dotProduct_lt {d : ℕ} {ι : Type*} [Finite ι]
    (a : ι → (Fin d → ℝ)) (b : ι → ℝ) :
    IsMixedPolyhedron {z : Fin d → ℝ | ∀ i, a i ⬝ᵥ z < b i} := by
  let A' : Matrix ι (Fin d) ℝ := Matrix.of a
  have heq : {z : Fin d → ℝ | ∀ i, a i ⬝ᵥ z < b i} =
      {z : Fin d → ℝ | (∀ i : Fin 0, (0 *ᵥ z) i ≤ (0 : Fin 0 → ℝ) i) ∧
        (∀ j, (A' *ᵥ z) j < b j)} := by
    ext z
    simp [A', mulVec]
  rw [heq]
  exact isMixedPolyhedron_of_finite (0 : Matrix (Fin 0) (Fin d) ℝ) 0 A' b

private theorem isMixedPolyhedron_of_linear_le {d : ℕ} {ι : Type*} [Finite ι]
    (f : ι → (Fin d → ℝ) → ℝ) (b : ι → ℝ)
    (hadd : ∀ i x y, f i (x + y) = f i x + f i y)
    (hsmul : ∀ i (c : ℝ) x, f i (c • x) = c * f i x) :
    IsMixedPolyhedron {z : Fin d → ℝ | ∀ i, f i z ≤ b i} := by
  have heq : {z : Fin d → ℝ | ∀ i, f i z ≤ b i} =
      {z : Fin d → ℝ | ∀ i, (fun col ↦ f i (Pi.single col 1)) ⬝ᵥ z ≤ b i} := by
    ext z
    exact forall_congr' fun i ↦ by rw [linear_eq_dotProduct (f i) (hadd i) (hsmul i) z]
  rw [heq]
  exact isMixedPolyhedron_of_dotProduct_le _ b

/-- Every $p$-norm ball $\Omega_r = \{x \in \mathbb{R}^n : \|x\|_p \le r\}$ ($p \in \{1, \infty\}$)
is a mixed polyhedron. -/
theorem isMixedPolyhedron_normBall {n : ℕ} (p : StageNormType) (r : ℝ) :
    IsMixedPolyhedron (normBall (n := n) p r) := by
  cases p with
  | l1 =>
    have heq : normBall (n := n) .l1 r =
        {x : Fin n → ℝ | ∀ s : Fin n → Bool,
          (fun i ↦ if s i then (1 : ℝ) else -1) ⬝ᵥ x ≤ r} := by
      ext x
      simp only [mem_normBall_iff, mem_ofPred_eq, stageNorm_l1_eq, dotProduct]
      constructor
      · intro hx s
        calc
          ∑ i : Fin n, (if s i then (1 : ℝ) else -1) * x i
              ≤ |∑ i : Fin n, (if s i then (1 : ℝ) else -1) * x i| := le_abs_self _
          _ ≤ ∑ i : Fin n, |(if s i then (1 : ℝ) else -1) * x i| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin n, |x i| := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                split_ifs <;> simp
          _ ≤ r := hx
      · intro hx
        let s : Fin n → Bool := fun i ↦ decide (0 ≤ x i)
        calc
          ∑ i : Fin n, |x i| = ∑ i : Fin n, (if s i then (1 : ℝ) else -1) * x i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp [s]
            by_cases hxi : 0 ≤ x i
            · simp [hxi, abs_of_nonneg hxi]
            · push Not at hxi
              simp [not_le.mpr hxi, abs_of_neg hxi]
          _ ≤ r := hx s
    rw [heq]
    exact isMixedPolyhedron_of_dotProduct_le _ _
  | linf =>
    let a : (Fin n ⊕ Fin n) ⊕ Unit → (Fin n → ℝ) := fun idx ↦
      match idx with
      | Sum.inl (Sum.inl i) => Pi.single i 1
      | Sum.inl (Sum.inr i) => Pi.single i (-1)
      | Sum.inr () => 0
    have heq : normBall (n := n) .linf r = {x : Fin n → ℝ | ∀ idx, a idx ⬝ᵥ x ≤ r} := by
      ext x
      simp only [mem_normBall_iff, mem_ofPred_eq, Sum.forall, a, dotProduct, Pi.single_apply,
        ite_mul, one_mul, neg_mul, zero_mul, Pi.zero_apply, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Finset.sum_const_zero]
      constructor
      · intro hx
        have hr : 0 ≤ r := le_trans (stageNorm_nonneg .linf x) hx
        rw [stageNorm_linf_le_iff hr] at hx
        refine ⟨⟨fun i ↦ (abs_le.mp (hx i)).2, fun i ↦ ?_⟩, fun _ ↦ hr⟩
        linarith [(abs_le.mp (hx i)).1]
      · rintro ⟨⟨h1, h2⟩, hr⟩
        rw [stageNorm_linf_le_iff (hr ())]
        intro i
        exact abs_le.mpr ⟨by linarith [h2 i], h1 i⟩
    rw [heq]
    exact isMixedPolyhedron_of_dotProduct_le a _

/-- Every nonempty $p$-norm ball $\Omega_r$ ($r \ge 0$) is a polyhedral set. -/
theorem isPolyhedralSet_normBall {n : ℕ} (p : StageNormType) {r : ℝ} (hr : 0 ≤ r) :
    IsPolyhedralSet (normBall (n := n) p r) :=
  isPolyhedralSet_of_isMixedPolyhedron (isMixedPolyhedron_normBall p r)
    ⟨0, by simp [hr]⟩

/-- Every neighborhood of $0 \in \mathbb{R}^n$ contains a $p$-norm ball $\Omega_r$ ($r > 0$). -/
theorem normBall_subset_of_zero_mem_interior {n : ℕ} (p : StageNormType)
    {U : Set (Fin n → ℝ)} (hU : (0 : Fin n → ℝ) ∈ interior U) :
    ∃ r : ℝ, 0 < r ∧ normBall p r ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hU)
  refine ⟨ε / 2, half_pos hε, fun x hx ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
  intro i
  rw [Real.norm_eq_abs]
  calc
    |x i| ≤ stageNorm p x := abs_apply_le_stageNorm p x i
    _ ≤ ε / 2 := hx
    _ < ε := half_lt_self hε

/-- Number of auxiliary slack variables needed to represent `stageNorm p y` linearly. -/
def stageNormSlackDim (p : StageNormType) (k : ℕ) : ℕ :=
  match p with
  | .l1 => k
  | .linf => 1

private theorem exists_l1_lp_gadget (k : ℕ) :
    ∃ (m : ℕ) (Hy : Matrix (Fin m) (Fin k) ℝ) (Hz : Matrix (Fin m) (Fin k) ℝ) (c : Fin k → ℝ),
      (∀ (y z : Fin k → ℝ), (∀ r, (Hy *ᵥ y + Hz *ᵥ z) r ≤ 0) → stageNorm .l1 y ≤ c ⬝ᵥ z) ∧
      (∀ y : Fin k → ℝ, ∃ z : Fin k → ℝ,
        (∀ r, (Hy *ᵥ y + Hz *ᵥ z) r ≤ 0) ∧ c ⬝ᵥ z = stageNorm .l1 y) := by
  let Hy : Matrix (Fin (k + k)) (Fin k) ℝ :=
    Matrix.of fun r j ↦
      Fin.addCases (m := k) (n := k)
        (fun i ↦ if i = j then 1 else 0)
        (fun i ↦ if i = j then -1 else 0) r
  let Hz : Matrix (Fin (k + k)) (Fin k) ℝ :=
    Matrix.of fun r j ↦
      Fin.addCases (m := k) (n := k)
        (fun i ↦ if i = j then -1 else 0)
        (fun i ↦ if i = j then -1 else 0) r
  refine ⟨k + k, Hy, Hz, fun _ ↦ 1, ?_, ?_⟩
  · intro y z hz
    simp only [stageNorm_l1_eq, dotProduct, one_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := hz (Fin.castAdd k i)
    have h2 := hz (Fin.natAdd k i)
    simp [Hy, Hz, mulVec, dotProduct, Fin.addCases] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro y
    refine ⟨fun i ↦ |y i|, fun r ↦ ?_, ?_⟩
    · refine Fin.addCases (m := k) (n := k) (fun i ↦ ?_) (fun i ↦ ?_) r
      · simp [Hy, Hz, mulVec, dotProduct, Fin.addCases]
        linarith [le_abs_self (y i)]
      · simp [Hy, Hz, mulVec, dotProduct, Fin.addCases]
        linarith [neg_le_abs (y i)]
    · simp [stageNorm_l1_eq, dotProduct]

private theorem exists_linf_lp_gadget (k : ℕ) :
    ∃ (m : ℕ) (Hy : Matrix (Fin m) (Fin k) ℝ) (Hz : Matrix (Fin m) (Fin 1) ℝ) (c : Fin 1 → ℝ),
      (∀ (y : Fin k → ℝ) (z : Fin 1 → ℝ),
        (∀ r, (Hy *ᵥ y + Hz *ᵥ z) r ≤ 0) → stageNorm .linf y ≤ c ⬝ᵥ z) ∧
      (∀ y : Fin k → ℝ, ∃ z : Fin 1 → ℝ,
        (∀ r, (Hy *ᵥ y + Hz *ᵥ z) r ≤ 0) ∧ c ⬝ᵥ z = stageNorm .linf y) := by
  let Hy : Matrix (Fin ((k + k) + 1)) (Fin k) ℝ :=
    Matrix.of fun r j ↦
      Fin.lastCases 0
        (fun r' ↦ Fin.addCases (m := k) (n := k)
          (fun i ↦ if i = j then 1 else 0)
          (fun i ↦ if i = j then -1 else 0) r') r
  let Hz : Matrix (Fin ((k + k) + 1)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  refine ⟨(k + k) + 1, Hy, Hz, fun _ ↦ 1, ?_, ?_⟩
  · intro y z hz
    have hz0 : 0 ≤ z 0 := by
      simpa [Hy, Hz, mulVec, dotProduct, Fin.lastCases_last] using hz (Fin.last (k + k))
    simp only [dotProduct]
    rw [Fin.sum_univ_one]
    simp only [one_mul]
    rw [stageNorm_linf_le_iff hz0]
    intro i
    have h1 := hz (Fin.castSucc (Fin.castAdd k i))
    have h2 := hz (Fin.castSucc (Fin.natAdd k i))
    simp [Hy, Hz, mulVec, dotProduct, Fin.lastCases_castSucc, Fin.addCases] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro y
    refine ⟨fun _ ↦ stageNorm .linf y, fun r ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simp [Hy, Hz, mulVec, dotProduct, Fin.lastCases_last, stageNorm_nonneg]
      · refine Fin.addCases (m := k) (n := k) (fun i ↦ ?_) (fun i ↦ ?_) r'
        · simp [Hy, Hz, mulVec, dotProduct, Fin.lastCases_castSucc, Fin.addCases]
          linarith [(abs_le.mp (abs_apply_le_stageNorm .linf y i)).2]
        · simp [Hy, Hz, mulVec, dotProduct, Fin.lastCases_castSucc, Fin.addCases]
          linarith [(abs_le.mp (abs_apply_le_stageNorm .linf y i)).1]
    · simp only [dotProduct]
      rw [Fin.sum_univ_one]
      simp

/-- Linear epigraph representation of `stageNorm p y` for $p \in \{1, \infty\}$ using
`stageNormSlackDim p k` nonnegative slack variables. -/
theorem exists_stageNorm_lp_gadget (p : StageNormType) (k : ℕ) :
    ∃ (m : ℕ) (Hy : Matrix (Fin m) (Fin k) ℝ)
      (Hz : Matrix (Fin m) (Fin (stageNormSlackDim p k)) ℝ)
      (c : Fin (stageNormSlackDim p k) → ℝ),
      (∀ (y : Fin k → ℝ) (z : Fin (stageNormSlackDim p k) → ℝ),
        (∀ r, (Hy *ᵥ y + Hz *ᵥ z) r ≤ 0) → stageNorm p y ≤ c ⬝ᵥ z) ∧
      (∀ y : Fin k → ℝ, ∃ z : Fin (stageNormSlackDim p k) → ℝ,
        (∀ r, (Hy *ᵥ y + Hz *ᵥ z) r ≤ 0) ∧ c ⬝ᵥ z = stageNorm p y) := by
  cases p with
  | l1 => exact exists_l1_lp_gadget k
  | linf => exact exists_linf_lp_gadget k

/-- For every matrix $E$, the map $x \mapsto \|Ex\|_p$ ($p \in \{1, \infty\}$) is piecewise affine
on every nonempty polyhedral set $S$. -/
theorem isPiecewiseAffineOn_stageNorm_mulVec {n k : ℕ} (p : StageNormType)
    (E : Matrix (Fin k) (Fin n) ℝ) {S : Set (Fin n → ℝ)}
    (hS : IsPolyhedralSet S) (hSne : S.Nonempty) :
    IsPiecewiseAffineOn (fun x ↦ ![stageNorm p (E *ᵥ x)]) S := by
  obtain ⟨kM, Hy, Hz, cSlack, hge, hatt⟩ := exists_stageNorm_lp_gadget p k
  let f (i : Fin kM) (w : Fin (n + stageNormSlackDim p k) → ℝ) : ℝ :=
    ((Hy * E) *ᵥ (fun a ↦ w (Fin.castAdd _ a)) +
      Hz *ᵥ (fun b ↦ w (Fin.natAdd n b))) i
  have hP : IsMixedPolyhedron {w | ∀ i : Fin kM, f i w ≤ 0} :=
    isMixedPolyhedron_of_linear_le f 0
      (fun i w₁ w₂ ↦ by
        change ((Hy * E) *ᵥ ((fun a ↦ w₁ (Fin.castAdd _ a)) + (fun a ↦ w₂ (Fin.castAdd _ a))) +
          Hz *ᵥ ((fun b ↦ w₁ (Fin.natAdd n b)) + (fun b ↦ w₂ (Fin.natAdd n b)))) i = _
        rw [mulVec_add (Hy * E), mulVec_add Hz]
        simp only [f, Pi.add_apply]; ring)
      (fun i c w ↦ by
        change ((Hy * E) *ᵥ (c • fun a ↦ w (Fin.castAdd _ a)) +
          Hz *ᵥ (c • fun b ↦ w (Fin.natAdd n b))) i = _
        rw [mulVec_smul (Hy * E), mulVec_smul Hz]
        simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  exact parametricLp_isPiecewiseAffineOn hP hS hSne
    (0 : Fin n → ℝ) cSlack (fun x ↦ stageNorm p (E *ᵥ x))
    (fun x _ ↦ by
      obtain ⟨z, hz_le, hz_eq⟩ := hatt (E *ᵥ x)
      refine ⟨z, fun i ↦ ?_, by simp [hz_eq]⟩
      have hcast : (fun a : Fin n ↦ stackStateInput x z (Fin.castAdd _ a)) = x := by
        ext a; exact stackStateInput_castAdd x z a
      have hnat : (fun b : Fin (stageNormSlackDim p k) ↦
          stackStateInput x z (Fin.natAdd n b)) = z := by
        ext b; exact stackStateInput_natAdd x z b
      simpa [f, hcast, hnat, mulVec_mulVec] using hz_le i)
    (fun x _ z hz ↦ by
      simp only [zero_dotProduct, zero_add]
      refine hge (E *ᵥ x) z fun i ↦ ?_
      have hi := hz i
      have hcast : (fun a : Fin n ↦ stackStateInput x z (Fin.castAdd _ a)) = x := by
        ext a; exact stackStateInput_castAdd x z a
      have hnat : (fun b : Fin (stageNormSlackDim p k) ↦
          stackStateInput x z (Fin.natAdd n b)) = z := by
        ext b; exact stackStateInput_natAdd x z b
      simpa [f, hcast, hnat, mulVec_mulVec] using hi)

/-- Pointwise sum of two scalar PWA functions on a polyhedral set `S` is PWA on `S`. -/
theorem isPiecewiseAffineOn_add_scalar {n : ℕ}
    {f g : (Fin n → ℝ) → (Fin 1 → ℝ)} {S : Set (Fin n → ℝ)}
    (hf : IsPiecewiseAffineOn f S) (hg : IsPiecewiseAffineOn g S) :
    IsPiecewiseAffineOn (fun x ↦ ![f x 0 + g x 0]) S := by
  obtain ⟨N, P, Ef, df, hP, heqf⟩ := isPiecewiseAffineOn_iff.mp hf
  obtain ⟨M, Q, Eg, dg, hQ, heqg⟩ := isPiecewiseAffineOn_iff.mp hg
  let idx := {p : Fin N × Fin M // (P p.1 ∩ Q p.2).Nonempty}
  have hfin : Finite idx := Subtype.finite
  obtain ⟨K, ⟨e⟩⟩ := Finite.exists_equiv_fin idx
  have hKpos : 0 < K := by
    obtain ⟨x₀, hx₀P⟩ := hP.2.2.1 ⟨0, hP.1⟩
    have hx₀S : x₀ ∈ S := by
      rw [hP.2.2.2.2]
      exact mem_iUnion.mpr ⟨⟨0, hP.1⟩, hx₀P⟩
    rw [hQ.2.2.2.2, mem_iUnion] at hx₀S
    obtain ⟨q₀, hq₀⟩ := hx₀S
    exact Fin.pos (e ⟨(⟨0, hP.1⟩, q₀), ⟨x₀, hx₀P, hq₀⟩⟩)
  refine isPiecewiseAffineOn_iff.mpr ⟨K,
    fun k ↦ P (e.symm k).1.1 ∩ Q (e.symm k).1.2,
    fun k ↦ Ef (e.symm k).1.1 + Eg (e.symm k).1.2,
    fun k ↦ df (e.symm k).1.1 + dg (e.symm k).1.2, ?_, ?_⟩
  · refine isPolyhedralPartition_iff.mpr ⟨hKpos,
      fun k ↦ isMixedPolyhedron_inter (hP.2.1 _) (hQ.2.1 _),
      fun k ↦ (e.symm k).2, fun k₁ k₂ hk ↦ ?_, ?_⟩
    · rw [disjoint_left]
      intro x hx₁ hx₂
      have hne : e.symm k₁ ≠ e.symm k₂ := fun h ↦ hk (e.symm.injective h)
      have hp : (e.symm k₁).1 ≠ (e.symm k₂).1 := fun h ↦ hne (Subtype.ext h)
      by_cases h1 : (e.symm k₁).1.1 = (e.symm k₂).1.1
      · have h2 : (e.symm k₁).1.2 ≠ (e.symm k₂).1.2 := fun h ↦ hp (Prod.ext h1 h)
        exact disjoint_left.mp (hQ.2.2.2.1 _ _ h2) hx₁.2 hx₂.2
      · exact disjoint_left.mp (hP.2.2.2.1 _ _ h1) hx₁.1 hx₂.1
    · ext x
      simp only [mem_iUnion, mem_inter_iff]
      constructor
      · intro hxS
        have hxP : x ∈ ⋃ a, P a := by rwa [← hP.2.2.2.2]
        have hxQ : x ∈ ⋃ b, Q b := by rwa [← hQ.2.2.2.2]
        obtain ⟨a, ha⟩ := mem_iUnion.mp hxP
        obtain ⟨b, hb⟩ := mem_iUnion.mp hxQ
        refine ⟨e ⟨(a, b), ⟨x, ha, hb⟩⟩, ?_⟩
        simpa using And.intro ha hb
      · rintro ⟨k, hxP, _⟩
        rw [hP.2.2.2.2]
        exact mem_iUnion.mpr ⟨(e.symm k).1.1, hxP⟩
  · intro k x ⟨hxP, hxQ⟩
    ext r
    fin_cases r
    have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [h0]
    simp only [Matrix.cons_val_fin_one, congr_fun (heqf _ x hxP) 0, congr_fun (heqg _ x hxQ) 0,
      add_mulVec, Pi.add_apply]
    ring

/-! ### Assumptions 3–4 and Lemma 1
(`\label{assum:interior}`, `\label{assum:M}`, `\label{lemma1}`) -/

/-- Assumption 3 (`\label{assum:interior}`, lines 299–305): there exists a mode $j$ such that
$(0_n, 0_m) \in \mathrm{int}(\mathcal{D}_j)$, $f_j = 0_n$, and a neighborhood $\mathcal{E}$ of $0_n$
from every point of which some control in $\mathcal{D}_j$ steers the mode-$j$ state to $0_n$. -/
structure CitocProblem.Assumption3 {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR) : Type where
  /-- Index $j$ of the interior origin region $\mathcal{D}_j$. -/
  modeIdx : Fin prob.sys.numRegions
  /-- Interior origin membership $(0_n, 0_m) \in \mathrm{int}(\mathcal{D}_j)$. -/
  zero_mem_interior :
    stackStateInput (0 : Fin n → ℝ) (0 : Fin m → ℝ) ∈ interior (prob.sys.jointRegions modeIdx)
  /-- Zero affine offset $f_j = 0_n$. -/
  offset_zero : prob.sys.offset modeIdx = 0
  /-- Neighborhood $\mathcal{E} \subseteq \mathbb{R}^n$ of $0_n$ with deadbeat controllability. -/
  nbhd : Set (Fin n → ℝ)
  /-- Interior origin membership $0_n \in \mathrm{int}(\mathcal{E})$. -/
  zero_mem_interior_nbhd : (0 : Fin n → ℝ) ∈ interior nbhd
  /-- Local one-step deadbeat controllability on $\mathcal{E}$ within $\mathcal{D}_j$. -/
  deadbeat : ∀ x ∈ nbhd, ∃ u : Fin m → ℝ,
    stackStateInput x u ∈ prob.sys.jointRegions modeIdx ∧
    prob.sys.stateMat modeIdx *ᵥ x + prob.sys.inputMat modeIdx *ᵥ u = 0

/-- Assumption 4 (`\label{assum:M}`, line 308): there exists $M \in \mathbb{R}^{n_Q \times m_R}$
(written $\mathbb{R}^{n \times m}$ in `root.tex`, line 308) with $R = M^\top Q B_j$ and
$\|M\|_q \le 1$. -/
structure CitocProblem.Assumption4 {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (j : Fin prob.sys.numRegions) : Type where
  /-- Factor matrix $M \in \mathbb{R}^{n_Q \times m_R}$. -/
  M : Matrix (Fin nQ) (Fin mR) ℝ
  /-- Factorization identity $R = M^\top Q B_j$. -/
  r_eq : prob.R = Mᵀ * prob.Q * prob.sys.inputMat j
  /-- Dual induced norm bound $\|M\|_q \le 1$. -/
  m_norm_le_one : matrixDualNormOp prob.normType M ≤ 1

/-- Subgradient / Hölder optimality core of Lemma 1 (`root.tex`, lines 350–364): under Assumption 4,
any deadbeat control $\bar u$ satisfying $A_j x + B_j \bar u = 0$ minimizes
$\|Ru\|_p + \|Q(A_j x + B_j u)\|_p$ over all $u \in \mathbb{R}^m$. -/
theorem CitocProblem.lemma1_deadbeat_optimal {n m nQ mR : ℕ}
    (prob : CitocProblem n m nQ mR) {j : Fin prob.sys.numRegions}
    (a4 : prob.Assumption4 j) (x : Fin n → ℝ) {uBar : Fin m → ℝ}
    (hdb : prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ uBar = 0)
    (u : Fin m → ℝ) :
    stageNorm prob.normType (prob.R *ᵥ uBar) +
        stageNorm prob.normType
          (prob.Q *ᵥ (prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ uBar)) ≤
      stageNorm prob.normType (prob.R *ᵥ u) +
        stageNorm prob.normType
          (prob.Q *ᵥ (prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ u)) := by
  obtain ⟨s, hs_norm, hs_dot⟩ :=
    exists_dualNorm_le_one_dotProduct_eq prob.normType (prob.R *ᵥ uBar)
  let v : Fin nQ → ℝ := -(a4.M *ᵥ s)
  have hv_norm : stageNorm prob.normType.dual v ≤ 1 := by
    have hneg : stageNorm prob.normType.dual v =
        stageNorm prob.normType.dual (a4.M *ᵥ s) := by
      have hvec : v = (-1 : ℝ) • (a4.M *ᵥ s) := by
        ext i; simp [v]
      rw [hvec, stageNorm_smul]; norm_num
    rw [hneg]
    calc
      stageNorm prob.normType.dual (a4.M *ᵥ s)
          ≤ matrixDualNormOp prob.normType a4.M * stageNorm prob.normType.dual s :=
            stageNorm_dual_mulVec_le prob.normType a4.M s
      _ ≤ 1 * 1 := mul_le_mul a4.m_norm_le_one hs_norm (stageNorm_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1
  let w : Fin nQ → ℝ := prob.Q *ᵥ (prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ u)
  have hw_eq : w = prob.Q *ᵥ (prob.sys.inputMat j *ᵥ (u - uBar)) := by
    dsimp [w]; congr 1; rw [mulVec_sub]
    calc
      prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ u
          = (prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ u) -
              (prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ uBar) := by rw [hdb, sub_zero]
      _ = prob.sys.inputMat j *ᵥ u - prob.sys.inputMat j *ᵥ uBar := by abel
  have hrel : s ⬝ᵥ (prob.R *ᵥ uBar) = s ⬝ᵥ (prob.R *ᵥ u) + v ⬝ᵥ w := by
    have h1 : s ⬝ᵥ (prob.R *ᵥ (u - uBar)) = s ⬝ᵥ (a4.Mᵀ *ᵥ w) := by
      congr 1; rw [a4.r_eq, hw_eq, mulVec_mulVec, mulVec_mulVec]
    have h2 : s ⬝ᵥ (a4.Mᵀ *ᵥ w) = (a4.M *ᵥ s) ⬝ᵥ w := by rw [dotProduct_mulVec, vecMul_transpose]
    have h3 : v ⬝ᵥ w = -((a4.M *ᵥ s) ⬝ᵥ w) := by simp [v, dotProduct]
    have hsub : s ⬝ᵥ (prob.R *ᵥ (u - uBar)) = s ⬝ᵥ (prob.R *ᵥ u) - s ⬝ᵥ (prob.R *ᵥ uBar) := by
      simp [mulVec_sub, dotProduct_sub]
    linarith
  have hdb_zero :
      stageNorm prob.normType
        (prob.Q *ᵥ (prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ uBar)) = 0 := by
    rw [hdb, mulVec_zero, stageNorm_zero]
  rw [hdb_zero, add_zero, ← hs_dot, hrel]
  calc
    s ⬝ᵥ (prob.R *ᵥ u) + v ⬝ᵥ w ≤ |s ⬝ᵥ (prob.R *ᵥ u)| + |v ⬝ᵥ w| :=
      add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ stageNorm prob.normType.dual s * stageNorm prob.normType (prob.R *ᵥ u) +
          stageNorm prob.normType.dual v * stageNorm prob.normType w :=
      add_le_add (abs_dotProduct_le_stageNorm prob.normType s (prob.R *ᵥ u))
        (abs_dotProduct_le_stageNorm prob.normType v w)
    _ ≤ 1 * stageNorm prob.normType (prob.R *ᵥ u) + 1 * stageNorm prob.normType w :=
      add_le_add
        (mul_le_mul_of_nonneg_right hs_norm (stageNorm_nonneg _ _))
        (mul_le_mul_of_nonneg_right hv_norm (stageNorm_nonneg _ _))
    _ = stageNorm prob.normType (prob.R *ᵥ u) + stageNorm prob.normType w := by ring

/-- Under Assumption 4, the deadbeat input cost $\|R \bar u\|_p$ depends only on $x$ via
$\|-M^\top Q A_j x\|_p$. -/
theorem CitocProblem.lemma1_deadbeat_cost_eq {n m nQ mR : ℕ}
    (prob : CitocProblem n m nQ mR) {j : Fin prob.sys.numRegions}
    (a4 : prob.Assumption4 j) (x : Fin n → ℝ) {uBar : Fin m → ℝ}
    (hdb : prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ uBar = 0) :
    stageNorm prob.normType (prob.R *ᵥ uBar) =
      stageNorm prob.normType (-((a4.Mᵀ * prob.Q * prob.sys.stateMat j) *ᵥ x)) := by
  congr 1
  have hbu : prob.sys.inputMat j *ᵥ uBar = -(prob.sys.stateMat j *ᵥ x) :=
    eq_neg_of_add_eq_zero_right hdb
  rw [a4.r_eq, ← mulVec_mulVec, ← mulVec_mulVec, hbu, mulVec_neg, mulVec_neg, mulVec_mulVec,
    mulVec_mulVec]

/-- Local one-step deadbeat value function on mode $j$:
$V_{\mathrm{db}}(x) = \inf \{ \|Ru\|_p : (x, u) \in \mathcal{D}_j,\; A_j x + B_j u = 0_n \}$. -/
noncomputable def CitocProblem.deadbeatValue {n m nQ mR : ℕ}
    (prob : CitocProblem n m nQ mR) (j : Fin prob.sys.numRegions) (x : Fin n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u : Fin m → ℝ,
    stackStateInput x u ∈ prob.sys.jointRegions j ∧
    prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ u = 0 ∧
    r = stageNorm prob.normType (prob.R *ᵥ u)}

/-- Lemma 1 (`\label{lemma1}`, lines 314–365): under Assumptions 3 and 4, there exists $r > 0$
such that on $\Omega_r$, $(x, 0_m) \in \mathcal{D}_j$, $(A_j x, 0_m) \in \mathcal{D}_j$, there
exists a deadbeat control $\bar u$ attaining `prob.deadbeatValue j x` and the local parametric
objective `\eqref{eq:parametric_optimization}`, and $V_{\mathrm{db}}$ is PWA on $\Omega_r$. -/
theorem CitocProblem.lemma1_pwa_deadbeat_selector {n m nQ mR : ℕ}
    (prob : CitocProblem n m nQ mR) (a3 : prob.Assumption3)
    (a4 : prob.Assumption4 a3.modeIdx) :
    ∃ r : ℝ, 0 < r ∧
      normBall prob.normType r ⊆ a3.nbhd ∧
      (∀ x ∈ normBall prob.normType r,
        stackStateInput x 0 ∈ prob.sys.jointRegions a3.modeIdx ∧
        stackStateInput (prob.sys.stateMat a3.modeIdx *ᵥ x) 0 ∈ prob.sys.jointRegions a3.modeIdx) ∧
      (∀ x ∈ normBall prob.normType r, ∃ uBar : Fin m → ℝ,
        stackStateInput x uBar ∈ prob.sys.jointRegions a3.modeIdx ∧
        prob.sys.stateMat a3.modeIdx *ᵥ x + prob.sys.inputMat a3.modeIdx *ᵥ uBar = 0 ∧
        prob.deadbeatValue a3.modeIdx x = stageNorm prob.normType (prob.R *ᵥ uBar) ∧
        ∀ u : Fin m → ℝ, stackStateInput x u ∈ prob.sys.jointRegions a3.modeIdx →
          prob.deadbeatValue a3.modeIdx x ≤
            stageNorm prob.normType (prob.R *ᵥ u) +
              stageNorm prob.normType
                (prob.Q *ᵥ (prob.sys.stateMat a3.modeIdx *ᵥ x +
                  prob.sys.inputMat a3.modeIdx *ᵥ u))) ∧
      IsPiecewiseAffineOn (fun x ↦ ![prob.deadbeatValue a3.modeIdx x])
        (normBall prob.normType r) := by
  let j := a3.modeIdx
  let phi1 : (Fin n → ℝ) → (Fin (n + m) → ℝ) := fun x ↦ stackStateInput x 0
  let phi2 : (Fin n → ℝ) → (Fin (n + m) → ℝ) :=
    fun x ↦ stackStateInput (prob.sys.stateMat j *ᵥ x) 0
  have hphi1_cont : Continuous phi1 := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.addCases (m := n) (n := m) (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa [phi1] using continuous_apply a
    · simp [phi1, continuous_const]
  have hphi2_cont : Continuous phi2 := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.addCases (m := n) (n := m) (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp only [phi2, stackStateInput_castAdd, mulVec, dotProduct]; fun_prop
    · simp [phi2, continuous_const]
  have h0_phi1 : phi1 0 = stackStateInput (0 : Fin n → ℝ) (0 : Fin m → ℝ) := rfl
  have h0_phi2 : phi2 0 = stackStateInput (0 : Fin n → ℝ) (0 : Fin m → ℝ) := by
    ext i; refine Fin.addCases (m := n) (n := m) (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp [phi2]
  have hnhds : a3.nbhd ∩ (phi1 ⁻¹' prob.sys.jointRegions j) ∩
      (phi2 ⁻¹' prob.sys.jointRegions j) ∈ nhds (0 : Fin n → ℝ) := by
    refine Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_
    · exact mem_interior_iff_mem_nhds.mp a3.zero_mem_interior_nbhd
    · exact hphi1_cont.continuousAt (h0_phi1 ▸ mem_interior_iff_mem_nhds.mp a3.zero_mem_interior)
    · exact hphi2_cont.continuousAt (h0_phi2 ▸ mem_interior_iff_mem_nhds.mp a3.zero_mem_interior)
  obtain ⟨r, hr, hsub⟩ :=
    normBall_subset_of_zero_mem_interior prob.normType (mem_interior_iff_mem_nhds.mpr hnhds)
  have hdb_eq : ∀ x ∈ normBall prob.normType r,
      prob.deadbeatValue j x =
        stageNorm prob.normType (-((a4.Mᵀ * prob.Q * prob.sys.stateMat j) *ᵥ x)) := by
    intro x hx
    obtain ⟨uBar, huBar_mem, huBar_db⟩ := a3.deadbeat x (hsub hx).1.1
    apply le_antisymm
    · rw [← prob.lemma1_deadbeat_cost_eq a4 x huBar_db]
      refine csInf_le ⟨0, ?_⟩ ⟨uBar, huBar_mem, huBar_db, rfl⟩
      rintro c ⟨u, _, _, rfl⟩; exact stageNorm_nonneg _ _
    · refine le_csInf ⟨stageNorm prob.normType (prob.R *ᵥ uBar),
          ⟨uBar, huBar_mem, huBar_db, rfl⟩⟩ ?_
      rintro c ⟨u, _, hu_db, rfl⟩; rw [prob.lemma1_deadbeat_cost_eq a4 x hu_db]
  refine ⟨r, hr, fun x hx ↦ (hsub hx).1.1,
    fun x hx ↦ ⟨(hsub hx).1.2, (hsub hx).2⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨uBar, huBar_mem, huBar_db⟩ := a3.deadbeat x (hsub hx).1.1
    have hval : prob.deadbeatValue j x = stageNorm prob.normType (prob.R *ᵥ uBar) := by
      rw [hdb_eq x hx, prob.lemma1_deadbeat_cost_eq a4 x huBar_db]
    refine ⟨uBar, huBar_mem, huBar_db, hval, fun u _ ↦ ?_⟩
    rw [hval]
    have hopt := prob.lemma1_deadbeat_optimal a4 x huBar_db u
    have h0 :
        stageNorm prob.normType
          (prob.Q *ᵥ (prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ uBar)) = 0 := by
      rw [huBar_db, mulVec_zero, stageNorm_zero]
    linarith
  · have hpwa := isPiecewiseAffineOn_stageNorm_mulVec prob.normType
      (-(a4.Mᵀ * prob.Q * prob.sys.stateMat j))
      (isPolyhedralSet_normBall prob.normType hr.le)
      ⟨0, by simp [hr.le]⟩
    exact hpwa.congr fun x hx ↦ by
      ext idx; fin_cases idx; dsimp [j]; rw [hdb_eq x hx, neg_mulVec]

/-! ### Mode Consistency on $\Omega_r$, Rank-Deficient $R$ Example, and Proposition 2 Part 1 -/

/-- Mode-consistency condition on $\Omega_r$ (`root.tex`, line 411): for every $x \in \Omega_r$
and feasible $(x, u) \in \mathcal{D}$, the PWA dynamics coincide with mode $j$:
$f_{\mathrm{PWA}}(x, u) = A_j x + B_j u$. -/
def CitocProblem.ModeConsistentOnBall {n m nQ mR : ℕ}
    (prob : CitocProblem n m nQ mR) (j : Fin prob.sys.numRegions) (r : ℝ) : Prop :=
  ∀ x ∈ normBall prob.normType r, ∀ u : Fin m → ℝ,
    stackStateInput x u ∈ prob.sys.domain →
    prob.sys.eval x u = prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ u

/-- Single-mode systems with $f_0 = 0$ satisfy `ModeConsistentOnBall` for every radius $r$. -/
theorem CitocProblem.modeConsistentOnBall_of_numRegions_eq_one {n m nQ mR : ℕ}
    (prob : CitocProblem n m nQ mR) (h1 : prob.sys.numRegions = 1)
    (j : Fin prob.sys.numRegions) (hoff : prob.sys.offset j = 0) (r : ℝ) :
    prob.ModeConsistentOnBall j r := by
  intro x _ u hxu
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxu
  have hij : i = j := Fin.ext (by omega)
  rw [prob.sys.eval_eq_of_mem (hij ▸ hi), hoff, add_zero]

/-- Multi-mode 1D counterexample with rank-deficient $R = [0]$: Assumptions 1, 3, and 4 all hold
for mode $0$ ($\mathcal{D}_0 = \mathbb{R} \times (-1, 1)$, $A_0 = B_0 = [1]$, $f_0 = [0]$), while
two outer modes on $|u| \ge 1$ have $f_{\mathrm{PWA}}(x, u) = 0 \ne A_0 x + B_0 u$ for arbitrarily
small $x \in \Omega_r$, falsifying the unstated mode-consistency step in `root.tex`, line 411. -/
theorem prop2_rank_deficient_R_counterexample :
    ∃ (prob : CitocProblem 1 1 1 1) (a3 : prob.Assumption3),
      Nonempty (prob.Assumption4 a3.modeIdx) ∧
      prob.OriginEquilibrium ∧ ∀ r : ℝ, 0 < r → ¬ prob.ModeConsistentOnBall a3.modeIdx r := by
  let reg : Fin 3 → Set (Fin 2 → ℝ) := fun i ↦
    match i with
    | ⟨0, _⟩ => {z | z 1 < 1 ∧ -z 1 < 1}
    | ⟨1, _⟩ => {z | z 1 ≤ -1}
    | ⟨2, _⟩ => {z | -z 1 ≤ -1}
  have hpart : IsPolyhedralPartition reg (⋃ i, reg i) := by
    refine ⟨by norm_num, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, rfl⟩
    · fin_cases i
      · let a : Fin 2 → (Fin 2 → ℝ) := fun r ↦ if r = 0 then Pi.single 1 1 else Pi.single 1 (-1)
        have heq : reg 0 = {z : Fin 2 → ℝ | ∀ r, a r ⬝ᵥ z < 1} := by
          ext z
          simp only [reg, mem_ofPred_eq, Fin.forall_fin_two, a, dotProduct, Pi.single_apply,
            ite_mul, one_mul, zero_mul, ↓reduceIte]
          norm_num
        rw [heq]
        exact isMixedPolyhedron_of_dotProduct_lt a (fun _ ↦ 1)
      · have heq : reg 1 = {z : Fin 2 → ℝ | ∀ _ : Unit, Pi.single 1 (1 : ℝ) ⬝ᵥ z ≤ -1} := by
          ext z; simp [reg, dotProduct]
        rw [heq]
        exact isMixedPolyhedron_of_dotProduct_le _ _
      · have heq : reg 2 = {z : Fin 2 → ℝ | ∀ _ : Unit, Pi.single 1 (-1 : ℝ) ⬝ᵥ z ≤ -1} := by
          ext z; simp [reg, dotProduct]
        rw [heq]
        exact isMixedPolyhedron_of_dotProduct_le _ _
    · fin_cases i
      · exact ⟨0, by norm_num [reg]⟩
      · exact ⟨fun _ ↦ -1, by norm_num [reg]⟩
      · exact ⟨fun _ ↦ 1, by norm_num [reg]⟩
    · rw [disjoint_left]
      intro z hzi hzj
      fin_cases i <;> fin_cases j <;> simp_all [reg] <;> linarith
  let sys : PwaSystem 1 1 :=
    { numRegions := 3
      jointRegions := reg
      stateMat := fun i ↦ if i = 0 then 1 else 0
      inputMat := fun i ↦ if i = 0 then 1 else 0
      offset := fun _ ↦ 0
      partition_valid := hpart }
  let prob : CitocProblem 1 1 1 1 :=
    { sys := sys, normType := .l1, Q := 1, R := 0 }
  have hopen0 : IsOpen (reg 0) := by
    have heq : reg 0 = (fun z : Fin 2 → ℝ ↦ z 1) ⁻¹' Ioo (-1) 1 := by
      ext z
      simp only [reg, mem_ofPred_eq, mem_preimage, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [heq]
    exact isOpen_Ioo.preimage (continuous_apply 1)
  have h0_mem0 : stackStateInput (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) ∈ reg 0 := by
    change stackStateInput (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) (Fin.natAdd 1 0) < 1 ∧
      -(stackStateInput (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) (Fin.natAdd 1 0)) < 1
    rw [stackStateInput_natAdd (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) 0]
    norm_num
  let a3 : prob.Assumption3 :=
    { modeIdx := 0
      zero_mem_interior := by
        change stackStateInput (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) ∈ interior (reg 0)
        rw [hopen0.interior_eq]; exact h0_mem0
      offset_zero := rfl
      nbhd := {x : Fin 1 → ℝ | x 0 ∈ Ioo (-1) 1}
      zero_mem_interior_nbhd := by
        have hopenE : IsOpen {x : Fin 1 → ℝ | x 0 ∈ Ioo (-1) 1} :=
          isOpen_Ioo.preimage (continuous_apply 0)
        rw [hopenE.interior_eq]; simp
      deadbeat := fun x hx ↦ by
        refine ⟨-x, ?_, ?_⟩
        · change stackStateInput x (-x) (Fin.natAdd 1 0) < 1 ∧
            -(stackStateInput x (-x) (Fin.natAdd 1 0)) < 1
          rw [stackStateInput_natAdd x (-x) 0]
          simp only [mem_ofPred_eq, mem_Ioo] at hx
          exact ⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩
        · ext i; fin_cases i
          change ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x +
            (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (-x)) 0 = 0
          simp }
  let a4 : prob.Assumption4 a3.modeIdx :=
    { M := 0
      r_eq := by simp [prob]
      m_norm_le_one := by
        rw [matrixDualNormOp_def]
        have hne : {r : ℝ | ∃ s : Fin 1 → ℝ, stageNorm prob.normType.dual s ≤ 1 ∧
            r = stageNorm prob.normType.dual ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ s)}.Nonempty :=
          ⟨0, (0 : Fin 1 → ℝ), by simp [prob], by simp [prob]⟩
        apply csSup_le hne
        rintro r ⟨s, _, rfl⟩; simp [prob] }
  refine ⟨prob, a3, ⟨a4⟩, ?_, ?_⟩
  · refine ⟨mem_iUnion.mpr ⟨0, h0_mem0⟩, ?_⟩
    rw [prob.sys.eval_eq_of_mem (i := 0) h0_mem0]; simp [prob, sys]
  · intro r hr hmode
    let x : Fin 1 → ℝ := fun _ ↦ min r (1 / 2)
    let u : Fin 1 → ℝ := fun _ ↦ 1
    have hx_ball : x ∈ normBall prob.normType r := by
      change stageNorm prob.normType x ≤ r
      simp only [prob, stageNorm_l1_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, x]
      rw [abs_of_pos (lt_min hr (by norm_num))]
      exact min_le_left _ _
    have hxu_reg2 : stackStateInput x u ∈ prob.sys.jointRegions 2 := by
      change -(stackStateInput x u (Fin.natAdd 1 0)) ≤ -1
      rw [stackStateInput_natAdd x u 0]
    have heval := hmode x hx_ball u (mem_iUnion.mpr ⟨2, hxu_reg2⟩)
    rw [prob.sys.eval_eq_of_mem hxu_reg2] at heval
    have h0 := congr_fun heval 0
    change ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x +
        (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u + (0 : Fin 1 → ℝ)) 0 =
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x +
        (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u) 0 at h0
    simp only [zero_mulVec, add_zero, Pi.zero_apply, one_mulVec, Pi.add_apply, x, u] at h0
    have hmin_pos : 0 < min r (1 / 2) := lt_min hr (by norm_num)
    linarith

private theorem dpValue_nonneg {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (k : ℕ) (x : Fin n → ℝ) : 0 ≤ prob.dpValue k x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [CitocProblem.dpValue_succ]
    apply Real.sInf_nonneg
    rintro r ⟨u, _, _, rfl⟩
    exact add_nonneg (stageCost_nonneg _ _ _ _ _) (ih _)

private theorem zero_mem_dpFeasibleSet {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (horig : prob.OriginEquilibrium) (k : ℕ) :
    (0 : Fin n → ℝ) ∈ prob.dpFeasibleSet k := by
  induction k with
  | zero => exact ⟨0, horig.1⟩
  | succ k ih => exact ⟨0, horig.1, by rwa [horig.2]⟩

private theorem dpValue_zero_eq_zero {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (horig : prob.OriginEquilibrium) (k : ℕ) :
    prob.dpValue k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply le_antisymm _ (dpValue_nonneg prob (k + 1) 0)
    rw [CitocProblem.dpValue_succ]
    refine csInf_le ⟨0, ?_⟩ ⟨0, horig.1, ?_, ?_⟩
    · rintro r ⟨u, _, _, rfl⟩
      exact add_nonneg (stageCost_nonneg _ _ _ _ _) (dpValue_nonneg prob k _)
    · rw [horig.2]; exact zero_mem_dpFeasibleSet prob horig k
    · simp [stageCost_def, horig.2, ih]

private theorem dpValue_succ_ge_stageNorm {n m nQ mR : ℕ} (prob : CitocProblem n m nQ mR)
    (k : ℕ) {x : Fin n → ℝ} (hx : x ∈ prob.dpFeasibleSet (k + 1)) :
    stageNorm prob.normType (prob.Q *ᵥ x) ≤ prob.dpValue (k + 1) x := by
  obtain ⟨u₀, hxu₀, heval₀⟩ := hx
  rw [CitocProblem.dpValue_succ]
  refine le_csInf ⟨stageCost prob.normType prob.Q prob.R x u₀ +
      prob.dpValue k (prob.sys.eval x u₀), ⟨u₀, hxu₀, heval₀, rfl⟩⟩ ?_
  rintro r ⟨u, _, _, rfl⟩
  calc
    stageNorm prob.normType (prob.Q *ᵥ x)
        ≤ stageCost prob.normType prob.Q prob.R x u :=
          le_add_of_nonneg_right (stageNorm_nonneg _ _)
    _ ≤ stageCost prob.normType prob.Q prob.R x u + prob.dpValue k (prob.sys.eval x u) :=
          le_add_of_nonneg_right (dpValue_nonneg prob k _)

private theorem dpValue2_le_trajCost_of_ball {n m nQ mR : ℕ}
    (prob : CitocProblem n m nQ mR) (a3 : prob.Assumption3)
    (a4 : prob.Assumption4 a3.modeIdx) {r : ℝ}
    (hsel : ∀ x ∈ normBall prob.normType r, ∃ uBar : Fin m → ℝ,
      stackStateInput x uBar ∈ prob.sys.jointRegions a3.modeIdx ∧
      prob.sys.stateMat a3.modeIdx *ᵥ x + prob.sys.inputMat a3.modeIdx *ᵥ uBar = 0 ∧
      prob.deadbeatValue a3.modeIdx x = stageNorm prob.normType (prob.R *ᵥ uBar))
    (hmode : prob.ModeConsistentOnBall a3.modeIdx r)
    {x : Fin n → ℝ} (hx : x ∈ normBall prob.normType r)
    (hJ2 : prob.dpValue 2 x =
      stageNorm prob.normType (prob.Q *ᵥ x) + prob.deadbeatValue a3.modeIdx x)
    (uSeq : ℕ → (Fin m → ℝ)) (hfeas : prob.IsFeasible x uSeq)
    (hsum : Summable fun t ↦
      stageCost prob.normType prob.Q prob.R (prob.sys.traj x uSeq t) (uSeq t)) :
    prob.dpValue 2 x ≤ prob.trajCost x uSeq := by
  obtain ⟨uBar, _, huBar_db, hdb_val⟩ := hsel x hx
  rw [CitocProblem.trajCost_def, hsum.tsum_eq_zero_add]
  have hterm1 : stageCost prob.normType prob.Q prob.R
      (prob.sys.traj x uSeq 1) (uSeq 1) ≤
      ∑' t : ℕ, stageCost prob.normType prob.Q prob.R
        (prob.sys.traj x uSeq (t + 1)) (uSeq (t + 1)) :=
    (hsum.comp_injective (add_left_injective 1)).le_tsum 0 fun t _ ↦
      stageCost_nonneg _ _ _ _ _
  have hev0 := hmode x hx (uSeq 0) (hfeas 0)
  have hopt := prob.lemma1_deadbeat_optimal a4 x huBar_db (uSeq 0)
  have h0 :
      stageNorm prob.normType
        (prob.Q *ᵥ (prob.sys.stateMat a3.modeIdx *ᵥ x +
          prob.sys.inputMat a3.modeIdx *ᵥ uBar)) = 0 := by
    rw [huBar_db, mulVec_zero, stageNorm_zero]
  rw [hJ2, hdb_val]
  have htraj1 : prob.sys.traj x uSeq 1 =
      prob.sys.stateMat a3.modeIdx *ᵥ x + prob.sys.inputMat a3.modeIdx *ᵥ uSeq 0 := by
    simpa using hev0
  have hq1 : stageNorm prob.normType
      (prob.Q *ᵥ (prob.sys.stateMat a3.modeIdx *ᵥ x +
        prob.sys.inputMat a3.modeIdx *ᵥ uSeq 0)) ≤
      stageCost prob.normType prob.Q prob.R (prob.sys.traj x uSeq 1) (uSeq 1) := by
    rw [htraj1]; exact le_add_of_nonneg_right (stageNorm_nonneg _ _)
  simp only [stageCost_def] at hterm1 hq1 ⊢
  simp only [PwaSystem.traj_zero]
  linarith

/-- Proposition 2, Part 1 (`\label{prop:PWA}`, lines 397–425): on $\Omega_r$ (with $r > 0$ from
Lemma 1 and mode consistency `ModeConsistentOnBall`), the DP iterates satisfy
$J_1(x) = \|Qx\|_p$, $J_2(x) = \|Qx\|_p + V_{\mathrm{db}}(x)$, $J_k(x) = J_2(x)$ for all
$k \ge 2$, and whenever $\Omega_r \subseteq \mathcal{X}_\infty$ we have
$J^\star_\infty(x) = J_2(x)$ and $J^\star_\infty$ is piecewise affine on $\Omega_r$. -/
theorem CitocProblem.prop2_part1_two_step_collapse {n m nQ mR : ℕ}
    (prob : CitocProblem n m nQ mR) (horig : prob.OriginEquilibrium)
    (a3 : prob.Assumption3) (a4 : prob.Assumption4 a3.modeIdx)
    {r : ℝ} (hr : 0 < r)
    (hzero : ∀ x ∈ normBall prob.normType r,
      stackStateInput x 0 ∈ prob.sys.jointRegions a3.modeIdx ∧
      stackStateInput (prob.sys.stateMat a3.modeIdx *ᵥ x) 0 ∈ prob.sys.jointRegions a3.modeIdx)
    (hsel : ∀ x ∈ normBall prob.normType r, ∃ uBar : Fin m → ℝ,
      stackStateInput x uBar ∈ prob.sys.jointRegions a3.modeIdx ∧
      prob.sys.stateMat a3.modeIdx *ᵥ x + prob.sys.inputMat a3.modeIdx *ᵥ uBar = 0 ∧
      prob.deadbeatValue a3.modeIdx x = stageNorm prob.normType (prob.R *ᵥ uBar))
    (hpwa_db : IsPiecewiseAffineOn (fun x ↦ ![prob.deadbeatValue a3.modeIdx x])
      (normBall prob.normType r))
    (hmode : prob.ModeConsistentOnBall a3.modeIdx r) :
    (∀ x ∈ normBall prob.normType r,
      prob.dpValue 1 x = stageNorm prob.normType (prob.Q *ᵥ x)) ∧
    (∀ x ∈ normBall prob.normType r,
      prob.dpValue 2 x =
        stageNorm prob.normType (prob.Q *ᵥ x) + prob.deadbeatValue a3.modeIdx x) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ x ∈ normBall prob.normType r,
      prob.dpValue k x = prob.dpValue 2 x) ∧
    (∀ (wp : prob.WellPosed), normBall prob.normType r ⊆ wp.feasibleSet →
      (∀ x ∈ normBall prob.normType r, wp.optValue x = prob.dpValue 2 x) ∧
      IsPiecewiseAffineOn (fun x ↦ ![wp.optValue x]) (normBall prob.normType r)) := by
  let j := a3.modeIdx
  have hJ1 : ∀ x ∈ normBall prob.normType r,
      prob.dpValue 1 x = stageNorm prob.normType (prob.Q *ᵥ x) := by
    intro x hx
    have h0_mem : stackStateInput x 0 ∈ prob.sys.domain := mem_iUnion.mpr ⟨j, (hzero x hx).1⟩
    have heval0 : prob.sys.eval x 0 = prob.sys.stateMat j *ᵥ x := by
      rw [prob.sys.eval_eq_of_mem (hzero x hx).1, mulVec_zero, add_zero, a3.offset_zero, add_zero]
    have hfeas0 : prob.sys.eval x 0 ∈ prob.dpFeasibleSet 0 := by
      rw [heval0]; exact ⟨0, mem_iUnion.mpr ⟨j, (hzero x hx).2⟩⟩
    apply le_antisymm
    · rw [CitocProblem.dpValue_succ]
      refine csInf_le ⟨0, ?_⟩ ⟨0, h0_mem, hfeas0, ?_⟩
      · rintro c ⟨u, _, _, rfl⟩
        exact add_nonneg (stageCost_nonneg _ _ _ _ _) (dpValue_nonneg prob 0 _)
      · simp [stageCost_def]
    · exact dpValue_succ_ge_stageNorm prob 0 ⟨0, h0_mem, hfeas0⟩
  have hJ2 : ∀ x ∈ normBall prob.normType r,
      prob.dpValue 2 x =
        stageNorm prob.normType (prob.Q *ᵥ x) + prob.deadbeatValue j x := by
    intro x hx
    obtain ⟨uBar, huBar_reg, huBar_db, hdb_val⟩ := hsel x hx
    have huBar_dom : stackStateInput x uBar ∈ prob.sys.domain := mem_iUnion.mpr ⟨j, huBar_reg⟩
    have heval_bar : prob.sys.eval x uBar = 0 := by
      rw [prob.sys.eval_eq_of_mem huBar_reg, huBar_db, a3.offset_zero, add_zero]
    have hfeas_bar : prob.sys.eval x uBar ∈ prob.dpFeasibleSet 1 := by
      rw [heval_bar]; exact zero_mem_dpFeasibleSet prob horig 1
    apply le_antisymm
    · rw [CitocProblem.dpValue_succ]
      refine csInf_le ⟨0, ?_⟩ ⟨uBar, huBar_dom, hfeas_bar, ?_⟩
      · rintro c ⟨u, _, _, rfl⟩
        exact add_nonneg (stageCost_nonneg _ _ _ _ _) (dpValue_nonneg prob 1 _)
      · rw [heval_bar, dpValue_zero_eq_zero prob horig 1, add_zero, stageCost_def, hdb_val]
    · refine le_csInf ⟨stageCost prob.normType prob.Q prob.R x uBar +
          prob.dpValue 1 (prob.sys.eval x uBar), ⟨uBar, huBar_dom, hfeas_bar, rfl⟩⟩ ?_
      rintro c ⟨u, hxu, hev_feas, rfl⟩
      have hev_eq := hmode x hx u hxu
      have h1 := dpValue_succ_ge_stageNorm prob 0 hev_feas
      have hopt := prob.lemma1_deadbeat_optimal a4 x huBar_db u
      have h0 :
          stageNorm prob.normType
            (prob.Q *ᵥ (prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ uBar)) = 0 := by
        rw [huBar_db, mulVec_zero, stageNorm_zero]
      dsimp [j] at h0 ⊢; rw [hdb_val, stageCost_def]; rw [hev_eq] at h1 ⊢; linarith
  have hJk : ∀ k : ℕ, 2 ≤ k → ∀ x ∈ normBall prob.normType r,
      prob.dpValue k x = prob.dpValue 2 x := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => intro x _; rfl
    | succ d _ =>
      intro x hx
      obtain ⟨uBar, huBar_reg, huBar_db, hdb_val⟩ := hsel x hx
      have huBar_dom : stackStateInput x uBar ∈ prob.sys.domain := mem_iUnion.mpr ⟨j, huBar_reg⟩
      have heval_bar : prob.sys.eval x uBar = 0 := by
        rw [prob.sys.eval_eq_of_mem huBar_reg, huBar_db, a3.offset_zero, add_zero]
      have hfeas_bar : prob.sys.eval x uBar ∈ prob.dpFeasibleSet (2 + d) := by
        rw [heval_bar]; exact zero_mem_dpFeasibleSet prob horig (2 + d)
      apply le_antisymm
      · refine csInf_le ⟨0, ?_⟩ ⟨uBar, huBar_dom, hfeas_bar, ?_⟩
        · rintro c ⟨u, _, _, rfl⟩
          exact add_nonneg (stageCost_nonneg _ _ _ _ _) (dpValue_nonneg prob (2 + d) _)
        · symm; rw [heval_bar]
          erw [dpValue_zero_eq_zero prob horig (2 + d)]
          rw [add_zero, hJ2 x hx, hdb_val]; rfl
      · refine le_csInf ⟨stageCost prob.normType prob.Q prob.R x uBar +
            prob.dpValue (2 + d) (prob.sys.eval x uBar), ⟨uBar, huBar_dom, hfeas_bar, rfl⟩⟩ ?_
        rintro c ⟨u, hxu, hev_feas, rfl⟩
        have hev_eq := hmode x hx u hxu
        have hstep : 2 + d = (1 + d) + 1 := by omega
        have h1 : stageNorm prob.normType (prob.Q *ᵥ prob.sys.eval x u) ≤
            prob.dpValue (2 + d) (prob.sys.eval x u) := by
          rw [hstep]; exact dpValue_succ_ge_stageNorm prob (1 + d) (hstep ▸ hev_feas)
        have hopt := prob.lemma1_deadbeat_optimal a4 x huBar_db u
        have h0 :
            stageNorm prob.normType
              (prob.Q *ᵥ (prob.sys.stateMat j *ᵥ x + prob.sys.inputMat j *ᵥ uBar)) = 0 := by
          rw [huBar_db, mulVec_zero, stageNorm_zero]
        dsimp [j] at h0 ⊢
        rw [hJ2 x hx, hdb_val, stageCost_def]; rw [hev_eq] at h1 ⊢; linarith
  refine ⟨hJ1, hJ2, hJk, fun wp hsub_wp ↦ ?_⟩
  have hopt_eq : ∀ x ∈ normBall prob.normType r, wp.optValue x = prob.dpValue 2 x := by
    intro x hx
    obtain ⟨uBar, huBar_reg, huBar_db, hdb_val⟩ := hsel x hx
    have heval_bar : prob.sys.eval x uBar = 0 := by
      rw [prob.sys.eval_eq_of_mem huBar_reg, huBar_db, a3.offset_zero, add_zero]
    apply le_antisymm
    · let uSeq : ℕ → (Fin m → ℝ) := fun t ↦ if t = 0 then uBar else 0
      have htraj_pos : ∀ t : ℕ, 1 ≤ t → prob.sys.traj x uSeq t = 0 := by
        intro t ht
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
        induction k with
        | zero => simp [uSeq, heval_bar]
        | succ k ih =>
          have hnat : 1 + (k + 1) = (1 + k) + 1 := by omega
          rw [hnat, PwaSystem.traj_succ, ih (by omega)]; simp [uSeq, horig.2]
      have hfeas : prob.IsFeasible x uSeq := by
        intro t
        cases t with
        | zero => simpa [uSeq] using mem_iUnion.mpr ⟨j, huBar_reg⟩
        | succ t => rw [htraj_pos (t + 1) (by omega)]; simpa [uSeq] using horig.1
      have hterm0 : ∀ t : ℕ, t ∉ ({0} : Finset ℕ) →
          stageCost prob.normType prob.Q prob.R (prob.sys.traj x uSeq t) (uSeq t) = 0 := by
        intro t ht
        rw [Finset.mem_singleton] at ht
        rw [htraj_pos t (Nat.one_le_iff_ne_zero.mpr ht)]
        simp [stageCost_def, uSeq, ht]
      have hsum : Summable fun t ↦
          stageCost prob.normType prob.Q prob.R (prob.sys.traj x uSeq t) (uSeq t) :=
        summable_of_ne_finset_zero hterm0
      have hcost : prob.trajCost x uSeq = prob.dpValue 2 x := by
        rw [CitocProblem.trajCost_def, tsum_eq_sum hterm0, Finset.sum_singleton, hJ2 x hx, hdb_val]
        simp [stageCost_def, uSeq]
      rw [← hcost]
      exact wp.opt_le x (hsub_wp hx) uSeq hfeas hsum
    · rw [wp.opt_value_eq x (hsub_wp hx)]
      exact dpValue2_le_trajCost_of_ball prob a3 a4 hsel hmode hx (hJ2 x hx)
        (wp.optInput x) (wp.opt_feasible x (hsub_wp hx)) (wp.opt_summable x (hsub_wp hx))
  refine ⟨hopt_eq, ?_⟩
  have hq_pwa := isPiecewiseAffineOn_stageNorm_mulVec prob.normType prob.Q
    (isPolyhedralSet_normBall prob.normType hr.le) ⟨0, by simp [hr.le]⟩
  exact (isPiecewiseAffineOn_add_scalar hq_pwa hpwa_db).congr fun x hx ↦ by
    ext idx; fin_cases idx; simp [j, hopt_eq x hx, hJ2 x hx]

end Papers.arxiv_2608_19530
