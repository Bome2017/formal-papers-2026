module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Michael W. Mahoney, Sen Na, "An
   Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control",
   arXiv:2609.33206, https://arxiv.org/abs/2609.33206. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33206.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Overlapping Temporal Decomposition, Local/Global KKT Systems, and Residuals

Sections 2.2 and 3.2--3.4 of Luke Bhan, Michael W. Mahoney, and Sen Na, *An Adaptive, Parallel,
and Inexact Newton Method for Large-scale Nonlinear Optimal Control* (`arXiv:2609.33206`):

1. **Horizon partition and clipped overlapping windows** (`HorizonPartition`, `effOverlapL`,
   `effOverlapR`, `windowStart`, `windowEnd`, `windowLen`, `coreMem`, `owner`).
2. **Decomposition $\mathcal{D}_i$, composition $\mathcal{C}$, and core restriction $\bm{r}_i$**
   (`decomposeSubproblem`, `composeDirections`, `restrictCoreResidual`) with partition-of-unity
   norm identities.
3. **Block-diagonal modified Hessians, global and local KKT systems, and residuals**
   (`StageHessianBlocks`, `blockDiagHessian`, `globalKKT`, `exactNewtonDir`, `globalResidual`,
   `localStageHessianBlocks`, `localModifiedHessian`, `dynamicsJacobian`, `localConstraintJac`,
   `localKKT`, `localQPRhs`, `localResidual`).

## Main declarations

- `HorizonPartition`, `HorizonPartition.effOverlapL`, `HorizonPartition.effOverlapR`,
  `HorizonPartition.windowStart`, `HorizonPartition.windowEnd`, `HorizonPartition.windowLen`,
  `HorizonPartition.coreMem`, `HorizonPartition.owner`
- `decomposeSubproblem`, `composeDirections`, `restrictCoreResidual`
- `StageHessianBlocks`, `blockDiagHessian`, `globalKKT`, `exactNewtonDir`, `globalResidual`
- `localStageHessianBlocks`, `localModifiedHessian`, `dynamicsJacobian`, `localConstraintJac`,
  `localKKT`, `localQPRhs`, `localResidual`
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator BigOperators

namespace Papers.arxiv_2609_33206

/-! ### 1. Horizon Partition and Overlapping Windows -/

/-- Strictly increasing partition $0 = n_0 < n_1 < \dots < n_M = N$ of the horizon $[0, N]$ into
`M` temporal subproblems (Section 2.2). -/
@[ext]
structure HorizonPartition (N M : ℕ) where
  /-- Partition knots $n_0, n_1, \dots, n_M$. -/
  knots : Fin (M + 1) → ℕ
  /-- Left endpoint $n_0 = 0$. -/
  knot_zero : knots 0 = 0
  /-- Right endpoint $n_M = N$. -/
  knot_last : knots (Fin.last M) = N
  /-- Strict monotonicity $n_0 < n_1 < \dots < n_M$. -/
  strictMono : StrictMono knots

namespace HorizonPartition

variable {N M : ℕ} (P : HorizonPartition N M)

theorem knot_le (i : Fin (M + 1)) : P.knots i ≤ N :=
  le_of_le_of_eq (P.strictMono.monotone (Fin.le_last i)) P.knot_last

theorem knot_lt_succ (i : Fin M) : P.knots i.castSucc < P.knots i.succ :=
  P.strictMono (Fin.castSucc_lt_succ (i := i))

/-- Effective left overlap $b_i^L = \min\{b_i, n_i\}$ from \eqref{eq:effective-overlaps}. -/
def effOverlapL (i : Fin M) (b : ℕ) : ℕ :=
  min b (P.knots i.castSucc)

/-- Effective right overlap $b_i^R = \min\{b_i, N - n_{i+1}\}$ from
\eqref{eq:effective-overlaps}. -/
def effOverlapR (i : Fin M) (b : ℕ) : ℕ :=
  min b (N - P.knots i.succ)

/-- Extended left endpoint $m_1^i = \max\{n_i - b_i, 0\} = n_i - b_i^L$ from
\eqref{eq:extended-intervals}. -/
def windowStart (i : Fin M) (b : ℕ) : ℕ :=
  P.knots i.castSucc - P.effOverlapL i b

/-- Extended right endpoint $m_2^i = \min\{n_{i+1} + b_i, N\} = n_{i+1} + b_i^R$ from
\eqref{eq:extended-intervals}. -/
def windowEnd (i : Fin M) (b : ℕ) : ℕ :=
  P.knots i.succ + P.effOverlapR i b

/-- Length $L_i = m_2^i - m_1^i$ of the extended local window $[m_1^i, m_2^i]$. -/
def windowLen (i : Fin M) (b : ℕ) : ℕ :=
  P.windowEnd i b - P.windowStart i b

theorem windowStart_le_knot (i : Fin M) (b : ℕ) :
    P.windowStart i b ≤ P.knots i.castSucc :=
  Nat.sub_le _ _

theorem knot_le_windowEnd (i : Fin M) (b : ℕ) :
    P.knots i.succ ≤ P.windowEnd i b :=
  Nat.le_add_right _ _

theorem windowEnd_le (i : Fin M) (b : ℕ) : P.windowEnd i b ≤ N := by
  have hk := P.knot_le i.succ
  dsimp [windowEnd, effOverlapR]
  omega

theorem windowStart_lt_windowEnd (i : Fin M) (b : ℕ) :
    P.windowStart i b < P.windowEnd i b :=
  lt_of_le_of_lt (P.windowStart_le_knot i b)
    (lt_of_lt_of_le (P.knot_lt_succ i) (P.knot_le_windowEnd i b))

theorem windowLen_pos (i : Fin M) (b : ℕ) : 0 < P.windowLen i b :=
  Nat.sub_pos_of_lt (P.windowStart_lt_windowEnd i b)

theorem windowStart_add_windowLen (i : Fin M) (b : ℕ) :
    P.windowStart i b + P.windowLen i b = P.windowEnd i b :=
  Nat.add_sub_of_le (le_of_lt (P.windowStart_lt_windowEnd i b))

/-- Disjoint core membership $k \in \mathcal{K}_i$: $[n_i, n_{i+1})$ for $i < M - 1$, and
$[n_{M-1}, N]$ for $i = M - 1$. -/
def coreMem (i : Fin M) (k : ℕ) : Prop :=
  P.knots i.castSucc ≤ k ∧ (if i.val + 1 < M then k < P.knots i.succ else k ≤ N)

theorem coreMem_iff (i : Fin M) (k : ℕ) :
    P.coreMem i k ↔
      P.knots i.castSucc ≤ k ∧ (if i.val + 1 < M then k < P.knots i.succ else k ≤ N) := by
  rfl

instance instDecidableCoreMem (i : Fin M) (k : ℕ) : Decidable (P.coreMem i k) :=
  decidable_of_iff' _ (P.coreMem_iff i k)

theorem coreMem_ge_windowStart {i : Fin M} {k : ℕ} (hk : P.coreMem i k) (b : ℕ) :
    P.windowStart i b ≤ k :=
  le_trans (P.windowStart_le_knot i b) hk.1

theorem coreMem_le_windowEnd {i : Fin M} {k : ℕ} (hk : P.coreMem i k) (b : ℕ) :
    k ≤ P.windowEnd i b := by
  rcases hk with ⟨_, hhi⟩
  by_cases hM : i.val + 1 < M
  · simp only [hM, ↓reduceIte] at hhi
    exact le_trans (le_of_lt hhi) (P.knot_le_windowEnd i b)
  · simp only [hM, ↓reduceIte] at hhi
    have hi_last : i.succ = Fin.last M := by ext; simp; omega
    have hkn : P.knots i.succ = N := by rw [hi_last, P.knot_last]
    have hwe : P.windowEnd i b = N := by
      dsimp [windowEnd, effOverlapR]; omega
    omega

theorem coreMem_lt_windowEnd_of_lt {i : Fin M} {k : ℕ} (hk : P.coreMem i k) (hkN : k < N)
    (b : ℕ) : k < P.windowEnd i b := by
  rcases hk with ⟨_, hhi⟩
  by_cases hM : i.val + 1 < M
  · simp only [hM, ↓reduceIte] at hhi
    exact lt_of_lt_of_le hhi (P.knot_le_windowEnd i b)
  · have hi_last : i.succ = Fin.last M := by ext; simp; omega
    have hkn : P.knots i.succ = N := by rw [hi_last, P.knot_last]
    have hwe : P.windowEnd i b = N := by
      dsimp [windowEnd, effOverlapR]; omega
    omega

theorem coreMem_dist_left {i : Fin M} {k : ℕ} (hk : P.coreMem i k) {b : ℕ}
    (hpos : 0 < P.windowStart i b) :
    b ≤ k - P.windowStart i b := by
  have hk1 := hk.1
  dsimp [windowStart, effOverlapL] at hpos ⊢
  omega

theorem coreMem_dist_right {i : Fin M} {k : ℕ} (hk : P.coreMem i k) {b : ℕ}
    (hlt : P.windowEnd i b < N) :
    b ≤ P.windowEnd i b - k := by
  have hM : i.val + 1 < M := by
    by_contra hnot
    have hi_last : i.succ = Fin.last M := by ext; simp; omega
    have hkn : P.knots i.succ = N := by rw [hi_last, P.knot_last]
    have hwe : P.windowEnd i b = N := by dsimp [windowEnd, effOverlapR]; omega
    omega
  have hk2 : k < P.knots i.succ := by
    have := hk.2; simpa only [hM, ↓reduceIte] using this
  have hle := P.knot_le i.succ
  dsimp [windowEnd, effOverlapR] at hlt ⊢
  omega

/-- Every stage `k ≤ N` belongs to a unique core $\mathcal{K}_i$ when `0 < M`. -/
theorem existsUnique_coreMem (hM : 0 < M) {k : ℕ} (hk : k ≤ N) :
    ∃! i : Fin M, P.coreMem i k := by
  have hex : ∃ i : Fin M, P.coreMem i k := by
    let S : Finset (Fin M) := Finset.univ.filter fun i ↦ P.knots i.castSucc ≤ k
    have h0 : (⟨0, hM⟩ : Fin M) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0eq : (⟨0, hM⟩ : Fin M).castSucc = 0 := rfl
      rw [h0eq, P.knot_zero]
      exact Nat.zero_le k
    let i := S.max' ⟨⟨0, hM⟩, h0⟩
    have hiS : i ∈ S := Finset.max'_mem S ⟨⟨0, hM⟩, h0⟩
    have hi_le : P.knots i.castSucc ≤ k := (Finset.mem_filter.mp hiS).2
    refine ⟨i, hi_le, ?_⟩
    by_cases hlt : i.val + 1 < M
    · simp only [hlt, ↓reduceIte]
      by_contra hge
      push Not at hge
      let j : Fin M := ⟨i.val + 1, hlt⟩
      have hj_cast : j.castSucc = i.succ := by ext; rfl
      have hjS : j ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hj_cast]
        exact hge
      have hj_le : j ≤ i := Finset.le_max' S j hjS
      have : i.val + 1 ≤ i.val := hj_le
      omega
    · simp only [hlt, ↓reduceIte]; exact hk
  rcases hex with ⟨i, hi⟩
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hjlti : j.val < i.val := hlt
    have hltM : j.val + 1 < M := by omega
    have hj_hi : k < P.knots j.succ := by
      have := hj.2; simpa only [hltM, ↓reduceIte] using this
    have hjs_le : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val; omega
    have hkn : P.knots j.succ ≤ P.knots i.castSucc := P.strictMono.monotone hjs_le
    have hi_lo := hi.1
    omega
  · have hiltj : i.val < j.val := hgt
    have hltM : i.val + 1 < M := by omega
    have hi_hi : k < P.knots i.succ := by
      have := hi.2; simpa only [hltM, ↓reduceIte] using this
    have his_le : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val; omega
    have hkn : P.knots i.succ ≤ P.knots j.castSucc := P.strictMono.monotone his_le
    have hj_lo := hj.1
    omega

/-- The unique subproblem `i : Fin M` whose core $\mathcal{K}_i$ contains stage `k ≤ N`. -/
noncomputable def owner (hM : 0 < M) (k : ℕ) (hk : k ≤ N) : Fin M :=
  (P.existsUnique_coreMem hM hk).choose

theorem coreMem_owner (hM : 0 < M) {k : ℕ} (hk : k ≤ N) :
    P.coreMem (P.owner hM k hk) k :=
  (P.existsUnique_coreMem hM hk).choose_spec.1

theorem owner_eq_of_coreMem (hM : 0 < M) {i : Fin M} {k : ℕ} (hk : k ≤ N) (h : P.coreMem i k) :
    P.owner hM k hk = i :=
  ((P.existsUnique_coreMem hM hk).choose_spec.2 i h).symm

end HorizonPartition

/-! ### 2. Decomposition $\mathcal{D}$, Composition $\mathcal{C}$, and Core Residuals -/

section DecomposeCompose

variable {N M n_x n_u : ℕ}

/-- Local window decomposition operator $\mathcal{D}_i(\bm{z}, \bm{\lambda})$ restricting a
full-horizon primal--dual vector to the extended window $[m_1^i, m_2^i]$ of length
$L_i = m_2^i - m_1^i$ (Section 2.2). -/
def decomposeSubproblem (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u) :=
  let m₁ := P.windowStart i b
  have hle : m₁ + P.windowLen i b ≤ N := by
    rw [P.windowStart_add_windowLen]; exact P.windowEnd_le i b
  WithLp.toLp 2 fun
    | Sum.inl (Sum.inl (k, j)) =>
        w.ofLp (Sum.inl (Sum.inl (⟨m₁ + k.val, by omega⟩, j)))
    | Sum.inl (Sum.inr (k, j)) =>
        w.ofLp (Sum.inl (Sum.inr (⟨m₁ + k.val, by omega⟩, j)))
    | Sum.inr (k, j) =>
        w.ofLp (Sum.inr (⟨m₁ + k.val, by omega⟩, j))

@[simp]
theorem decomposeSubproblem_state (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (k : Fin (P.windowLen i b + 1)) (j : Fin n_x) :
    (decomposeSubproblem P i b w).ofLp (Sum.inl (Sum.inl (k, j))) =
      w.ofLp (Sum.inl (Sum.inl (⟨P.windowStart i b + k.val, by
        have := P.windowStart_add_windowLen i b; have := P.windowEnd_le i b; omega⟩, j))) := by
  rfl

@[simp]
theorem decomposeSubproblem_ctrl (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (k : Fin (P.windowLen i b)) (j : Fin n_u) :
    (decomposeSubproblem P i b w).ofLp (Sum.inl (Sum.inr (k, j))) =
      w.ofLp (Sum.inl (Sum.inr (⟨P.windowStart i b + k.val, by
        have := P.windowStart_add_windowLen i b; have := P.windowEnd_le i b; omega⟩, j))) := by
  rfl

@[simp]
theorem decomposeSubproblem_dual (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (k : Fin (P.windowLen i b + 1)) (j : Fin n_x) :
    (decomposeSubproblem P i b w).ofLp (Sum.inr (k, j)) =
      w.ofLp (Sum.inr (⟨P.windowStart i b + k.val, by
        have := P.windowStart_add_windowLen i b; have := P.windowEnd_le i b; omega⟩, j)) := by
  rfl

/-- The local restriction $\mathcal{D}_i$ is non-expansive:
$\|\mathcal{D}_i(\bm{w})\| \le \|\bm{w}\|$. -/
theorem norm_decomposeSubproblem_le (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ‖decomposeSubproblem P i b w‖ ≤ ‖w‖ := by
  have hle : P.windowStart i b + P.windowLen i b ≤ N := by
    rw [P.windowStart_add_windowLen]; exact P.windowEnd_le i b
  let emb : KKTIdx (P.windowLen i b) n_x n_u ↪ KKTIdx N n_x n_u :=
    { toFun := fun
        | Sum.inl (Sum.inl (k, j)) => Sum.inl (Sum.inl (⟨P.windowStart i b + k.val, by omega⟩, j))
        | Sum.inl (Sum.inr (k, j)) => Sum.inl (Sum.inr (⟨P.windowStart i b + k.val, by omega⟩, j))
        | Sum.inr (k, j) => Sum.inr (⟨P.windowStart i b + k.val, by omega⟩, j)
      inj' := by
        intro a c h
        rcases a with (⟨ka, ja⟩ | ⟨ka, ja⟩) | ⟨ka, ja⟩ <;>
        rcases c with (⟨kc, jc⟩ | ⟨kc, jc⟩) | ⟨kc, jc⟩ <;>
        simp_all only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq,
          Nat.add_left_cancel_iff, reduceCtorEq]
        · exact ⟨Fin.ext h.1, trivial⟩
        · exact ⟨Fin.ext h.1, trivial⟩
        · exact ⟨Fin.ext h.1, trivial⟩ }
  have hsq : ‖decomposeSubproblem P i b w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    have hmap : ∀ a : KKTIdx (P.windowLen i b) n_x n_u,
        ‖(decomposeSubproblem P i b w).ofLp a‖ ^ 2 = ‖w.ofLp (emb a)‖ ^ 2 := by
      intro a; rcases a with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩ <;> rfl
    simp_rw [hmap]
    rw [← Finset.sum_map Finset.univ emb (fun idx ↦ ‖w.ofLp idx‖ ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun idx ↦ sq_nonneg _
  nlinarith [norm_nonneg (decomposeSubproblem P i b w), norm_nonneg w]

/-- Composition operator
$\mathcal{C}(\{(\Delta\tilde{\bm{\omega}}_i, \Delta\tilde{\bm{\zeta}}_i)\}_i)$
assembling full-horizon primal--dual directions by taking each stage `k` from the unique
subproblem `i` with $k \in \mathcal{K}_i$ (Section 2.2). -/
noncomputable def composeDirections (P : HorizonPartition N M) (hM : 0 < M)
    (b : Fin M → ℕ)
    (loc : ∀ i : Fin M, EuclideanSpace ℝ (KKTIdx (P.windowLen i (b i)) n_x n_u)) :
    EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
  WithLp.toLp 2 fun
    | Sum.inl (Sum.inl (k, j)) =>
        have hkN : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
        have hcore := P.coreMem_owner hM hkN
        have h1 := P.coreMem_ge_windowStart hcore (b (P.owner hM k.val hkN))
        have h2 := P.coreMem_le_windowEnd hcore (b (P.owner hM k.val hkN))
        have hlen := P.windowStart_add_windowLen (P.owner hM k.val hkN)
          (b (P.owner hM k.val hkN))
        (loc (P.owner hM k.val hkN)).ofLp (Sum.inl (Sum.inl
          (⟨k.val - P.windowStart (P.owner hM k.val hkN) (b (P.owner hM k.val hkN)),
            by omega⟩, j)))
    | Sum.inl (Sum.inr (k, j)) =>
        have hkN : k.val ≤ N := le_of_lt k.isLt
        have hcore := P.coreMem_owner hM hkN
        have h1 := P.coreMem_ge_windowStart hcore (b (P.owner hM k.val hkN))
        have h2 := P.coreMem_lt_windowEnd_of_lt hcore k.isLt (b (P.owner hM k.val hkN))
        have hlen := P.windowStart_add_windowLen (P.owner hM k.val hkN)
          (b (P.owner hM k.val hkN))
        (loc (P.owner hM k.val hkN)).ofLp (Sum.inl (Sum.inr
          (⟨k.val - P.windowStart (P.owner hM k.val hkN) (b (P.owner hM k.val hkN)),
            by omega⟩, j)))
    | Sum.inr (k, j) =>
        have hkN : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
        have hcore := P.coreMem_owner hM hkN
        have h1 := P.coreMem_ge_windowStart hcore (b (P.owner hM k.val hkN))
        have h2 := P.coreMem_le_windowEnd hcore (b (P.owner hM k.val hkN))
        have hlen := P.windowStart_add_windowLen (P.owner hM k.val hkN)
          (b (P.owner hM k.val hkN))
        (loc (P.owner hM k.val hkN)).ofLp (Sum.inr
          (⟨k.val - P.windowStart (P.owner hM k.val hkN) (b (P.owner hM k.val hkN)),
            by omega⟩, j))

/-- Core restriction $\bm{r}_i$ of a full-horizon KKT vector $\bm{r}$ to the core $\mathcal{K}_i$:
retains entries whose stage lies in $\mathcal{K}_i$ and zeroes all other stages. -/
def restrictCoreResidual (P : HorizonPartition N M) (i : Fin M)
    (r : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
  WithLp.toLp 2 fun idx ↦ if P.coreMem i (kktStage idx) then r.ofLp idx else 0

@[simp]
theorem restrictCoreResidual_ofLp (P : HorizonPartition N M) (i : Fin M)
    (r : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (idx : KKTIdx N n_x n_u) :
    (restrictCoreResidual P i r).ofLp idx =
      if P.coreMem i (kktStage idx) then r.ofLp idx else 0 := by
  rfl

/-- Partition-of-unity norm identity $\sum_{i=0}^{M-1} \|\bm{r}_i\|^2 = \|\bm{r}\|^2$. -/
theorem sum_norm_sq_restrictCoreResidual (P : HorizonPartition N M) (hM : 0 < M)
    (r : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ∑ i : Fin M, ‖restrictCoreResidual P i r‖ ^ 2 = ‖r‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, restrictCoreResidual_ofLp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have huniq := P.existsUnique_coreMem hM (kktStage_le idx)
  rcases huniq with ⟨i₀, hi₀, hunique⟩
  rw [Finset.sum_eq_single i₀]
  · simp [hi₀]
  · intro i _ hne
    have hnot : ¬ P.coreMem i (kktStage idx) := fun h ↦ hne (hunique i h)
    simp [hnot]
  · intro habs; exact (habs (Finset.mem_univ i₀)).elim

theorem norm_restrictCoreResidual_le (P : HorizonPartition N M) (hM : 0 < M) (i : Fin M)
    (r : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    ‖restrictCoreResidual P i r‖ ≤ ‖r‖ := by
  have hsq : ‖restrictCoreResidual P i r‖ ^ 2 ≤ ‖r‖ ^ 2 := by
    rw [← sum_norm_sq_restrictCoreResidual P hM r]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖restrictCoreResidual P j r‖)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (restrictCoreResidual P i r), norm_nonneg r]

/-- Composing the decompositions of a full-horizon vector recovers the vector identically:
$\mathcal{C}(\mathcal{D}(\bm{w})) = \bm{w}$. -/
@[simp]
theorem composeDirections_decomposeSubproblem (P : HorizonPartition N M) (hM : 0 < M)
    (b : Fin M → ℕ) (w : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    composeDirections P hM b (fun i ↦ decomposeSubproblem P i (b i) w) = w := by
  ext idx
  rcases idx with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩
  · dsimp [composeDirections, decomposeSubproblem]
    have h1 := P.coreMem_ge_windowStart (P.coreMem_owner hM (Nat.lt_succ_iff.mp k.isLt))
      (b (P.owner hM k.val (Nat.lt_succ_iff.mp k.isLt)))
    exact congrArg (fun x ↦ w.ofLp (Sum.inl (Sum.inl (x, j)))) (Fin.ext (Nat.add_sub_of_le h1))
  · dsimp [composeDirections, decomposeSubproblem]
    have h1 := P.coreMem_ge_windowStart (P.coreMem_owner hM (le_of_lt k.isLt))
      (b (P.owner hM k.val (le_of_lt k.isLt)))
    exact congrArg (fun x ↦ w.ofLp (Sum.inl (Sum.inr (x, j)))) (Fin.ext (Nat.add_sub_of_le h1))
  · dsimp [composeDirections, decomposeSubproblem]
    have h1 := P.coreMem_ge_windowStart (P.coreMem_owner hM (Nat.lt_succ_iff.mp k.isLt))
      (b (P.owner hM k.val (Nat.lt_succ_iff.mp k.isLt)))
    exact congrArg (fun x ↦ w.ofLp (Sum.inr (x, j))) (Fin.ext (Nat.add_sub_of_le h1))

/-- Composition is additive in the family of local directions. -/
theorem composeDirections_sub (P : HorizonPartition N M) (hM : 0 < M) (b : Fin M → ℕ)
    (loc₁ loc₂ : ∀ i : Fin M, EuclideanSpace ℝ (KKTIdx (P.windowLen i (b i)) n_x n_u)) :
    composeDirections P hM b (fun i ↦ loc₁ i - loc₂ i) =
      composeDirections P hM b loc₁ - composeDirections P hM b loc₂ := by
  ext idx
  rcases idx with (⟨k, j⟩ | ⟨k, j⟩) | ⟨k, j⟩ <;> rfl

private lemma loc_state_cast {P : HorizonPartition N M} {b : Fin M → ℕ}
    (loc : ∀ i : Fin M, EuclideanSpace ℝ (KKTIdx (P.windowLen i (b i)) n_x n_u))
    {i₁ i₂ : Fin M} (hi : i₁ = i₂)
    {s₁ : Fin (P.windowLen i₁ (b i₁) + 1)} {s₂ : Fin (P.windowLen i₂ (b i₂) + 1)}
    (hs : s₁.val = s₂.val) (j : Fin n_x) :
    (loc i₁).ofLp (Sum.inl (Sum.inl (s₁, j))) =
      (loc i₂).ofLp (Sum.inl (Sum.inl (s₂, j))) := by
  subst hi
  have : s₁ = s₂ := Fin.ext hs
  subst this
  rfl

private lemma loc_ctrl_cast {P : HorizonPartition N M} {b : Fin M → ℕ}
    (loc : ∀ i : Fin M, EuclideanSpace ℝ (KKTIdx (P.windowLen i (b i)) n_x n_u))
    {i₁ i₂ : Fin M} (hi : i₁ = i₂)
    {s₁ : Fin (P.windowLen i₁ (b i₁))} {s₂ : Fin (P.windowLen i₂ (b i₂))}
    (hs : s₁.val = s₂.val) (j : Fin n_u) :
    (loc i₁).ofLp (Sum.inl (Sum.inr (s₁, j))) =
      (loc i₂).ofLp (Sum.inl (Sum.inr (s₂, j))) := by
  subst hi
  have : s₁ = s₂ := Fin.ext hs
  subst this
  rfl

private lemma loc_dual_cast {P : HorizonPartition N M} {b : Fin M → ℕ}
    (loc : ∀ i : Fin M, EuclideanSpace ℝ (KKTIdx (P.windowLen i (b i)) n_x n_u))
    {i₁ i₂ : Fin M} (hi : i₁ = i₂)
    {s₁ : Fin (P.windowLen i₁ (b i₁) + 1)} {s₂ : Fin (P.windowLen i₂ (b i₂) + 1)}
    (hs : s₁.val = s₂.val) (j : Fin n_x) :
    (loc i₁).ofLp (Sum.inr (s₁, j)) =
      (loc i₂).ofLp (Sum.inr (s₂, j)) := by
  subst hi
  have : s₁ = s₂ := Fin.ext hs
  subst this
  rfl

/-- Squared norm of a composed direction equals the sum over subproblems of the core-stage
squared norms of the local directions (equation \eqref{eq:lemma-1-core-decomposition}). -/
theorem norm_sq_composeDirections (P : HorizonPartition N M) (hM : 0 < M) (b : Fin M → ℕ)
    (loc : ∀ i : Fin M, EuclideanSpace ℝ (KKTIdx (P.windowLen i (b i)) n_x n_u)) :
    ‖composeDirections P hM b loc‖ ^ 2 =
      ∑ i : Fin M, ∑ k ∈ Finset.Icc (P.windowStart i (b i)) (P.windowEnd i (b i)),
        if P.coreMem i k then
          ‖Matrix.stageProj kktStage (k - P.windowStart i (b i)) (loc i)‖ ^ 2
        else 0 := by
  have hcomp_eq : ∀ i : Fin M,
      ‖restrictCoreResidual P i (composeDirections P hM b loc)‖ ^ 2 =
        ∑ k ∈ Finset.Icc (P.windowStart i (b i)) (P.windowEnd i (b i)),
          if P.coreMem i k then
            ‖Matrix.stageProj kktStage (k - P.windowStart i (b i)) (loc i)‖ ^ 2
          else 0 := by
    intro i
    have hsplit : ‖restrictCoreResidual P i (composeDirections P hM b loc)‖ ^ 2 =
        ∑ k ∈ Finset.Icc (P.windowStart i (b i)) (P.windowEnd i (b i)),
          ‖Matrix.stageProj kktStage k
            (restrictCoreResidual P i (composeDirections P hM b loc))‖ ^ 2 := by
      have hfull := Matrix.sum_norm_sq_stageProj_eq (stage := kktStage) (Finset.Icc 0 N)
        (fun idx ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, kktStage_le idx⟩)
        (restrictCoreResidual P i (composeDirections P hM b loc))
      rw [← hfull]
      symm
      refine Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hnot ↦ ?_)
      · rw [Finset.mem_Icc] at hk ⊢
        exact ⟨Nat.zero_le _, le_trans hk.2 (P.windowEnd_le i (b i))⟩
      · have hzero : Matrix.stageProj kktStage k
            (restrictCoreResidual P i (composeDirections P hM b loc)) = 0 := by
          ext idx
          rw [Matrix.stageProj_apply_ofLp, restrictCoreResidual_ofLp]
          by_cases hst : kktStage idx = k
          · simp only [hst, ↓reduceIte]
            have hnotcore : ¬ P.coreMem i k := by
              intro hc
              exact hnot (Finset.mem_Icc.mpr ⟨P.coreMem_ge_windowStart hc (b i),
                P.coreMem_le_windowEnd hc (b i)⟩)
            simp only [hnotcore, ↓reduceIte]; rfl
          · simp only [hst, ↓reduceIte]; rfl
        rw [hzero, norm_zero, sq, mul_zero]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    by_cases hc : P.coreMem i k
    · simp only [hc, ↓reduceIte]
      have hkN : k ≤ N := le_trans hk.2 (P.windowEnd_le i (b i))
      have hown : P.owner hM k hkN = i := P.owner_eq_of_coreMem hM hkN hc
      have hlen := P.windowStart_add_windowLen i (b i)
      simp only [EuclideanSpace.norm_sq_eq, Matrix.stageProj_apply_ofLp,
        restrictCoreResidual_ofLp, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hstate :
          (∑ k' : Fin (N + 1), ∑ j : Fin n_x,
            ‖if k'.val = k then
              if P.coreMem i k'.val then
                (composeDirections P hM b loc).ofLp (Sum.inl (Sum.inl (k', j)))
              else 0 else 0‖ ^ 2) =
          ∑ k' : Fin (P.windowLen i (b i) + 1), ∑ j : Fin n_x,
            ‖if k'.val = k - P.windowStart i (b i) then
              (loc i).ofLp (Sum.inl (Sum.inl (k', j))) else 0‖ ^ 2 := by
        rw [Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le hkN⟩ : Fin (N + 1)),
          Finset.sum_eq_single (⟨k - P.windowStart i (b i), by omega⟩ :
            Fin (P.windowLen i (b i) + 1))]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [↓reduceIte, hc, composeDirections]
          congr 2
          exact loc_state_cast loc hown (by simp [hown]) j
        · intro k' _ hne; simp [Fin.ext_iff] at hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro k' _ hne; simp [Fin.ext_iff] at hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hdual :
          (∑ k' : Fin (N + 1), ∑ j : Fin n_x,
            ‖if k'.val = k then
              if P.coreMem i k'.val then
                (composeDirections P hM b loc).ofLp (Sum.inr (k', j))
              else 0 else 0‖ ^ 2) =
          ∑ k' : Fin (P.windowLen i (b i) + 1), ∑ j : Fin n_x,
            ‖if k'.val = k - P.windowStart i (b i) then
              (loc i).ofLp (Sum.inr (k', j)) else 0‖ ^ 2 := by
        rw [Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le hkN⟩ : Fin (N + 1)),
          Finset.sum_eq_single (⟨k - P.windowStart i (b i), by omega⟩ :
            Fin (P.windowLen i (b i) + 1))]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [↓reduceIte, hc, composeDirections]
          congr 2
          exact loc_dual_cast loc hown (by simp [hown]) j
        · intro k' _ hne; simp [Fin.ext_iff] at hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro k' _ hne; simp [Fin.ext_iff] at hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hctrl :
          (∑ k' : Fin N, ∑ j : Fin n_u,
            ‖if k'.val = k then
              if P.coreMem i k'.val then
                (composeDirections P hM b loc).ofLp (Sum.inl (Sum.inr (k', j)))
              else 0 else 0‖ ^ 2) =
          ∑ k' : Fin (P.windowLen i (b i)), ∑ j : Fin n_u,
            ‖if k'.val = k - P.windowStart i (b i) then
              (loc i).ofLp (Sum.inl (Sum.inr (k', j))) else 0‖ ^ 2 := by
        by_cases hklt : k < N
        · have hklt_w := P.coreMem_lt_windowEnd_of_lt hc hklt (b i)
          rw [Finset.sum_eq_single (⟨k, hklt⟩ : Fin N),
            Finset.sum_eq_single (⟨k - P.windowStart i (b i), by omega⟩ :
              Fin (P.windowLen i (b i)))]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [↓reduceIte, hc, composeDirections]
            congr 2
            exact loc_ctrl_cast loc hown (by simp [hown]) j
          · intro k' _ hne; simp [Fin.ext_iff] at hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro k' _ hne; simp [Fin.ext_iff] at hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · have hk_eq : k = N := by omega
          have hwe_eq : P.windowEnd i (b i) = N := by
            have := P.windowEnd_le i (b i); omega
          have hL : ∀ k' : Fin N, k'.val ≠ k := fun k' ↦ by omega
          have hR : ∀ k' : Fin (P.windowLen i (b i)), k'.val ≠ k - P.windowStart i (b i) :=
            fun k' ↦ by omega
          simp [hL, hR]
      simp only [kktStage_state, kktStage_ctrl, kktStage_dual]
      linarith [hstate, hctrl, hdual]
    · simp only [hc, ↓reduceIte]
      have hzero : Matrix.stageProj kktStage k
          (restrictCoreResidual P i (composeDirections P hM b loc)) = 0 := by
        ext idx
        rw [Matrix.stageProj_apply_ofLp, restrictCoreResidual_ofLp]
        by_cases hst : kktStage idx = k
        · simp only [hst, hc, ↓reduceIte]; rfl
        · simp only [hst, ↓reduceIte]; rfl
      rw [hzero, norm_zero, sq, mul_zero]
  rw [← sum_norm_sq_restrictCoreResidual P hM (composeDirections P hM b loc)]
  exact Finset.sum_congr rfl fun i _ ↦ hcomp_eq i

/-- Upper bound
$\|\mathcal{C}(\{\Delta\tilde{\bm{w}}_i\})\|^2 \le \sum_i \|\Delta\tilde{\bm{w}}_i\|^2$
(equation \eqref{eq:lemma-1-first-term-bound}). -/
theorem norm_sq_composeDirections_le_sum (P : HorizonPartition N M) (hM : 0 < M) (b : Fin M → ℕ)
    (loc : ∀ i : Fin M, EuclideanSpace ℝ (KKTIdx (P.windowLen i (b i)) n_x n_u)) :
    ‖composeDirections P hM b loc‖ ^ 2 ≤ ∑ i : Fin M, ‖loc i‖ ^ 2 := by
  rw [norm_sq_composeDirections P hM b loc]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    (∑ k ∈ Finset.Icc (P.windowStart i (b i)) (P.windowEnd i (b i)),
        if P.coreMem i k then
          ‖Matrix.stageProj kktStage (k - P.windowStart i (b i)) (loc i)‖ ^ 2
        else 0)
      ≤ ∑ k ∈ Finset.Icc (P.windowStart i (b i)) (P.windowEnd i (b i)),
          ‖Matrix.stageProj kktStage (k - P.windowStart i (b i)) (loc i)‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _
    _ = ∑ j ∈ Finset.Icc 0 (P.windowLen i (b i)),
          ‖Matrix.stageProj kktStage j (loc i)‖ ^ 2 := by
        have hlen := P.windowStart_add_windowLen i (b i)
        refine Finset.sum_nbij (fun k ↦ k - P.windowStart i (b i)) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
          dsimp at heq
          omega
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_Icc] at hj
          refine ⟨P.windowStart i (b i) + j,
            Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), ?_⟩
          dsimp
          omega
        · intro _ _; rfl
    _ = ‖loc i‖ ^ 2 :=
        Matrix.sum_norm_sq_stageProj_eq kktStage (Finset.Icc 0 (P.windowLen i (b i)))
          (fun idx ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, kktStage_le idx⟩) (loc i)

end DecomposeCompose

/-! ### 3. Block-Diagonal Modified Hessians, Local & Global KKT Systems, and Residuals -/

section KKTSystems

variable {N M n_x n_u : ℕ}

/-- Stagewise block-diagonal Hessian specification
$\hat{H} = \mathrm{diag}(\hat{H}_0, \dots, \hat{H}_{N-1}, \hat{H}_N)$, with symmetric stage
blocks $\hat{H}_k \in \mathbb{R}^{(n_x+n_u)\times(n_x+n_u)}$ ($k < N$) and terminal block
$\hat{H}_N \in \mathbb{R}^{n_x \times n_x}$ (Section 2.1). -/
@[ext]
structure StageHessianBlocks (N n_x n_u : ℕ) where
  /-- Stage blocks
  $\hat{H}_k = \begin{pmatrix} \hat{Q}_k & \hat{S}_k^T \\ \hat{S}_k & \hat{R}_k \end{pmatrix}$. -/
  stage : Fin N → Matrix (Fin n_x ⊕ Fin n_u) (Fin n_x ⊕ Fin n_u) ℝ
  /-- Terminal block $\hat{H}_N = \hat{Q}_N$. -/
  term : Matrix (Fin n_x) (Fin n_x) ℝ
  /-- Symmetry of each stage block. -/
  stage_symm : ∀ k, (stage k).IsSymm
  /-- Symmetry of the terminal block. -/
  term_symm : term.IsSymm

/-- Assemble the global block-diagonal modified Hessian
$\hat{H} \in \mathbb{R}^{n_z \times n_z}$ from its stage blocks. -/
def blockDiagHessian (B : StageHessianBlocks N n_x n_u) :
    Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (kr, jr), Sum.inl (kc, jc) =>
        if _h : kr = kc then
          if hlt : kr.val < N then
            B.stage ⟨kr.val, hlt⟩ (Sum.inl jr) (Sum.inl jc)
          else B.term jr jc
        else 0
    | Sum.inl (kr, jr), Sum.inr (kc, jc) =>
        if kr.val = kc.val then
          B.stage kc (Sum.inl jr) (Sum.inr jc)
        else 0
    | Sum.inr (kr, jr), Sum.inl (kc, jc) =>
        if kr.val = kc.val then
          B.stage kr (Sum.inr jr) (Sum.inl jc)
        else 0
    | Sum.inr (kr, jr), Sum.inr (kc, jc) =>
        if kr = kc then
          B.stage kr (Sum.inr jr) (Sum.inr jc)
        else 0

@[simp]
theorem blockDiagHessian_apply_inl_inl (B : StageHessianBlocks N n_x n_u)
    (kr kc : Fin (N + 1)) (jr jc : Fin n_x) :
    blockDiagHessian B (Sum.inl (kr, jr)) (Sum.inl (kc, jc)) =
      if kr = kc then
        if hlt : kr.val < N then B.stage ⟨kr.val, hlt⟩ (Sum.inl jr) (Sum.inl jc)
        else B.term jr jc
      else 0 := by
  rfl

@[simp]
theorem blockDiagHessian_apply_inl_inr (B : StageHessianBlocks N n_x n_u)
    (kr : Fin (N + 1)) (jr : Fin n_x) (kc : Fin N) (jc : Fin n_u) :
    blockDiagHessian B (Sum.inl (kr, jr)) (Sum.inr (kc, jc)) =
      if kr.val = kc.val then B.stage kc (Sum.inl jr) (Sum.inr jc) else 0 := by
  rfl

@[simp]
theorem blockDiagHessian_apply_inr_inl (B : StageHessianBlocks N n_x n_u)
    (kr : Fin N) (jr : Fin n_u) (kc : Fin (N + 1)) (jc : Fin n_x) :
    blockDiagHessian B (Sum.inr (kr, jr)) (Sum.inl (kc, jc)) =
      if kr.val = kc.val then B.stage kr (Sum.inr jr) (Sum.inl jc) else 0 := by
  rfl

@[simp]
theorem blockDiagHessian_apply_inr_inr (B : StageHessianBlocks N n_x n_u)
    (kr kc : Fin N) (jr jc : Fin n_u) :
    blockDiagHessian B (Sum.inr (kr, jr)) (Sum.inr (kc, jc)) =
      if kr = kc then B.stage kr (Sum.inr jr) (Sum.inr jc) else 0 := by
  rfl

/-- The assembled block-diagonal Hessian is symmetric. -/
theorem isSymm_blockDiagHessian (B : StageHessianBlocks N n_x n_u) :
    (blockDiagHessian B).IsSymm := by
  ext r c
  rcases r with ⟨kr, jr⟩ | ⟨kr, jr⟩ <;> rcases c with ⟨kc, jc⟩ | ⟨kc, jc⟩ <;>
    simp only [Matrix.transpose_apply, blockDiagHessian, Matrix.of_apply]
  · by_cases h : kc = kr
    · subst h
      by_cases hlt : kc.val < N
      · simp only [↓reduceDIte, hlt]
        have hs := congrFun (congrFun (B.stage_symm ⟨kc.val, hlt⟩).eq (Sum.inl jr)) (Sum.inl jc)
        simpa [Matrix.transpose_apply] using hs
      · simp only [↓reduceDIte, hlt]
        have hs := congrFun (congrFun B.term_symm.eq jr) jc
        simpa [Matrix.transpose_apply] using hs
    · have h' : kr ≠ kc := Ne.symm h
      simp [h, h']
  · by_cases h : kc.val = kr.val
    · simp only [h, ↓reduceIte]
      have hs := congrFun (congrFun (B.stage_symm kc).eq (Sum.inl jr)) (Sum.inr jc)
      simpa [Matrix.transpose_apply] using hs
    · have h' : kr.val ≠ kc.val := Ne.symm h
      simp [h, h']
  · by_cases h : kc.val = kr.val
    · simp only [h, ↓reduceIte]
      have hs := congrFun (congrFun (B.stage_symm kr).eq (Sum.inr jr)) (Sum.inl jc)
      simpa [Matrix.transpose_apply] using hs
    · have h' : kr.val ≠ kc.val := Ne.symm h
      simp [h, h']
  · by_cases h : kc = kr
    · subst h
      simp only [↓reduceIte]
      have hs := congrFun (congrFun (B.stage_symm kc).eq (Sum.inr jr)) (Sum.inr jc)
      simpa [Matrix.transpose_apply] using hs
    · have h' : kr ≠ kc := Ne.symm h
      simp [h, h']

/-- Global saddle-point KKT matrix $\Gamma = \begin{pmatrix} \hat{H} & G^T \\ G & 0 \end{pmatrix}$
from \eqref{eq:newtonSystem}. -/
def globalKKT (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    Matrix (KKTIdx N n_x n_u) (KKTIdx N n_x n_u) ℝ :=
  Matrix.fromBlocks Hhat G.transpose G (0 : Matrix (DualIdx N n_x) (DualIdx N n_x) ℝ)

theorem globalKKT_def (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ) :
    globalKKT Hhat G = Matrix.fromBlocks Hhat G.transpose G 0 := by
  rfl

/-- Exact global Newton direction $(\Delta\bm{z}, \Delta\bm{\lambda}) =
-\Gamma^{-1}\nabla\mathcal{L}$ solving \eqref{eq:newtonSystem}. -/
noncomputable def exactNewtonDir (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (gL : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
  -((globalKKT Hhat G)⁻¹.toEuclideanLin gL)

theorem exactNewtonDir_def (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (gL : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    exactNewtonDir Hhat G gL = -((globalKKT Hhat G)⁻¹.toEuclideanLin gL) := by
  rfl

/-- Global KKT residual $\bm{r}(\Delta\tilde{\bm{z}}, \Delta\tilde{\bm{\lambda}}) =
\Gamma \begin{pmatrix}\Delta\tilde{\bm{z}}\\\Delta\tilde{\bm{\lambda}}\end{pmatrix}
+ \nabla\mathcal{L}$ from Section 3.4.2. -/
noncomputable def globalResidual (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (gL d : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (KKTIdx N n_x n_u) :=
  (globalKKT Hhat G).toEuclideanLin d + gL

theorem globalResidual_def (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    (gL d : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    globalResidual Hhat G gL d = (globalKKT Hhat G).toEuclideanLin d + gL := by
  rfl

/-- Stage-block specification for the local modified Hessian $\hat{H}_i^\tau$ on window
$[m_1^i, m_2^i]$ with terminal regularization $\hat{Q}_{m_2} + \mu I$ when $m_2 < N$ and
$\hat{Q}_N$ when $m_2 = N$ (Section 3.2). -/
def localStageHessianBlocks (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) :
    StageHessianBlocks (P.windowLen i b) n_x n_u where
  stage k :=
    have h1 := P.windowStart_add_windowLen i b
    have h2 := P.windowEnd_le i b
    B.stage ⟨P.windowStart i b + k.val, by omega⟩
  term :=
    if hlt : P.windowEnd i b < N then
      Matrix.of (fun r c ↦ B.stage ⟨P.windowEnd i b, hlt⟩ (Sum.inl r) (Sum.inl c)) +
        μ • (1 : Matrix (Fin n_x) (Fin n_x) ℝ)
    else B.term
  stage_symm k := B.stage_symm _
  term_symm := by
    by_cases hlt : P.windowEnd i b < N
    · simp only [hlt, ↓reduceDIte]
      refine Matrix.IsSymm.add ?_ (Matrix.isSymm_one.smul μ)
      ext r c
      have hs := congrFun (congrFun (B.stage_symm ⟨P.windowEnd i b, hlt⟩).eq (Sum.inl r))
        (Sum.inl c)
      simpa [Matrix.transpose_apply] using hs
    · simp only [hlt, ↓reduceDIte]
      exact B.term_symm

@[simp]
theorem localStageHessianBlocks_stage (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) (k : Fin (P.windowLen i b)) :
    (localStageHessianBlocks P i b μ B).stage k =
      B.stage ⟨P.windowStart i b + k.val, by
        have := P.windowStart_add_windowLen i b; have := P.windowEnd_le i b; omega⟩ := by
  rfl

theorem localStageHessianBlocks_term (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) :
    (localStageHessianBlocks P i b μ B).term =
      if hlt : P.windowEnd i b < N then
        Matrix.of (fun r c ↦ B.stage ⟨P.windowEnd i b, hlt⟩ (Sum.inl r) (Sum.inl c)) +
          μ • (1 : Matrix (Fin n_x) (Fin n_x) ℝ)
      else B.term := by
  rfl

/-- Local modified Hessian $\hat{H}_i^\tau$ on the extended window $[m_1^i, m_2^i]$. -/
def localModifiedHessian (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) :
    Matrix (PrimalIdx (P.windowLen i b) n_x n_u) (PrimalIdx (P.windowLen i b) n_x n_u) ℝ :=
  blockDiagHessian (localStageHessianBlocks P i b μ B)

theorem localModifiedHessian_def (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u) :
    localModifiedHessian P i b μ B = blockDiagHessian (localStageHessianBlocks P i b μ B) := by
  rfl

/-- Block-bidiagonal constraint Jacobian $G$ built directly from stage matrices
$(A_k, B_k)_{k=0}^{L-1}$: identity on row $0$ ($x_0$) and $(-A_k, -B_k, I)$ on row $k+1$. -/
def dynamicsJacobian {L : ℕ}
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ) :
    Matrix (DualIdx L n_x) (PrimalIdx L n_x n_u) ℝ :=
  Matrix.of fun (kr, jr) c ↦
    match c with
    | Sum.inl (kc, jc) =>
        if kr = kc then
          if jr = jc then 1 else 0
        else if _h : kc.val + 1 = kr.val then
          -(A ⟨kc.val, by omega⟩ jr jc)
        else 0
    | Sum.inr (kc, jc) =>
        if kc.val + 1 = kr.val then
          -(B kc jr jc)
        else 0

@[simp]
theorem dynamicsJacobian_apply_inl {L : ℕ}
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    (kr kc : Fin (L + 1)) (jr jc : Fin n_x) :
    dynamicsJacobian A B (kr, jr) (Sum.inl (kc, jc)) =
      if kr = kc then if jr = jc then 1 else 0
      else if _h : kc.val + 1 = kr.val then -(A ⟨kc.val, by omega⟩ jr jc)
      else 0 := by
  rfl

@[simp]
theorem dynamicsJacobian_apply_inr {L : ℕ}
    (A : Fin L → Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Fin L → Matrix (Fin n_x) (Fin n_u) ℝ)
    (kr : Fin (L + 1)) (jr : Fin n_x) (kc : Fin L) (jc : Fin n_u) :
    dynamicsJacobian A B (kr, jr) (Sum.inr (kc, jc)) =
      if kc.val + 1 = kr.val then -(B kc jr jc) else 0 := by
  rfl

/-- Local constraint Jacobian $G_i^\tau$ on the extended window $[m_1^i, m_2^i]$ (Section 3.2). -/
noncomputable def localConstraintJac (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    Matrix (DualIdx (P.windowLen i b) n_x) (PrimalIdx (P.windowLen i b) n_x n_u) ℝ :=
  have h1 := P.windowStart_add_windowLen i b
  have h2 := P.windowEnd_le i b
  dynamicsJacobian
    (fun k ↦
      let gk : Fin N := ⟨P.windowStart i b + k.val, by omega⟩
      ocp.stageA gk (primalState z gk.castSucc) (primalCtrl z gk))
    (fun k ↦
      let gk : Fin N := ⟨P.windowStart i b + k.val, by omega⟩
      ocp.stageB gk (primalState z gk.castSucc) (primalCtrl z gk))

theorem localConstraintJac_def (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    localConstraintJac ocp P i b z =
      dynamicsJacobian
        (fun k ↦
          let gk : Fin N := ⟨P.windowStart i b + k.val, by
            have := P.windowStart_add_windowLen i b; have := P.windowEnd_le i b; omega⟩
          ocp.stageA gk (primalState z gk.castSucc) (primalCtrl z gk))
        (fun k ↦
          let gk : Fin N := ⟨P.windowStart i b + k.val, by
            have := P.windowStart_add_windowLen i b; have := P.windowEnd_le i b; omega⟩
          ocp.stageB gk (primalState z gk.castSucc) (primalCtrl z gk)) := by
  rfl

/-- Local saddle-point KKT matrix $\Gamma_i^\tau$ from \eqref{eq:newton}. -/
noncomputable def localKKT (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u)
    (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    Matrix (KKTIdx (P.windowLen i b) n_x n_u) (KKTIdx (P.windowLen i b) n_x n_u) ℝ :=
  globalKKT (localModifiedHessian P i b μ B) (localConstraintJac ocp P i b z)

theorem localKKT_def (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u)
    (z : EuclideanSpace ℝ (PrimalIdx N n_x n_u)) :
    localKKT ocp P i b μ B z =
      globalKKT (localModifiedHessian P i b μ B) (localConstraintJac ocp P i b z) := by
  rfl

/-- Fixed local KKT right-hand side $\nabla\mathcal{L}_{\mathrm{QP}}^{(i),\tau}$ of
\eqref{eq:newton} evaluated at $(\Delta\tilde{\bm{\omega}}, \Delta\tilde{\bm{\zeta}}) = (0, 0)$
with boundary input $\bm{d}_i = (0; 0; 0; 0)$ (and $\bm{d}_{i,1} = \bar{\bm{x}}_0 - \bm{x}_0^\tau$
when $m_1^i = 0$): equals the window restriction of $\nabla\mathcal{L}^\tau$ with the
initial-stage dual entry zeroed when $m_1^i > 0$. -/
def localQPRhs (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (gL : EuclideanSpace ℝ (KKTIdx N n_x n_u)) :
    EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u) :=
  let loc := decomposeSubproblem P i b gL
  WithLp.toLp 2 fun
    | Sum.inr (k, j) =>
        if k.val = 0 ∧ 0 < P.windowStart i b then 0 else loc.ofLp (Sum.inr (k, j))
    | Sum.inl p => loc.ofLp (Sum.inl p)

@[simp]
theorem localQPRhs_primal (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (gL : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (p : PrimalIdx (P.windowLen i b) n_x n_u) :
    (localQPRhs P i b gL).ofLp (Sum.inl p) = (decomposeSubproblem P i b gL).ofLp (Sum.inl p) := by
  rfl

@[simp]
theorem localQPRhs_dual (P : HorizonPartition N M) (i : Fin M) (b : ℕ)
    (gL : EuclideanSpace ℝ (KKTIdx N n_x n_u)) (k : Fin (P.windowLen i b + 1)) (j : Fin n_x) :
    (localQPRhs P i b gL).ofLp (Sum.inr (k, j)) =
      if k.val = 0 ∧ 0 < P.windowStart i b then 0
      else (decomposeSubproblem P i b gL).ofLp (Sum.inr (k, j)) := by
  rfl

/-- Local KKT residual $\tilde{\bm{r}}_i(\Delta\tilde{\bm{\omega}}_i, \Delta\tilde{\bm{\zeta}}_i)
= \Gamma_i^\tau (\Delta\tilde{\bm{\omega}}_i; \Delta\tilde{\bm{\zeta}}_i) +
\nabla\mathcal{L}_{\mathrm{QP}}^{(i),\tau}$ from \eqref{eq:local-residual-def}. -/
noncomputable def localResidual (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (d : EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u)) :
    EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u) :=
  (localKKT ocp P i b μ B (kktPrimal w)).toEuclideanLin d + localQPRhs P i b (ocp.gradL w)

theorem localResidual_def (ocp : NonlinearOCP N n_x n_u)
    (P : HorizonPartition N M) (i : Fin M) (b : ℕ) (μ : ℝ)
    (B : StageHessianBlocks N n_x n_u)
    (w : EuclideanSpace ℝ (KKTIdx N n_x n_u))
    (d : EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u)) :
    localResidual ocp P i b μ B w d =
      (localKKT ocp P i b μ B (kktPrimal w)).toEuclideanLin d +
        localQPRhs P i b (ocp.gradL w) := by
  rfl

end KKTSystems

end Papers.arxiv_2609_33206
