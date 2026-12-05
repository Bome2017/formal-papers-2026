module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski, Piotr Krasoń,
"Compatible Bases and Actuator Scheduling", arXiv:2610.03353 (v2),
https://arxiv.org/abs/2610.03353. Original paper copyright (c) 2026 Dawid E. Kędzierski,
Piotr Krasoń, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Papers.arxiv_2610_03353.TailRankProfile

/-!
# Single-Use Actuator Scheduling and Compatible Representative Bases

This module formalizes Sections 4 and 9 of Dawid E. Kędzierski and Piotr Krasoń,
*"Compatible Bases and Actuator Scheduling"* (`arXiv:2610.03353v2`).

Given a discrete-time linear system $x_{t+1} = A x_t + G u_t$ over a horizon $N$ with $A, G \in
M_d(L)$ over a field $L$, each control slot $j \in \{1, \ldots, N\}$ contributes the
reachability block $B_j = A^{N-j} G$. The tail column spaces $W_k$ of the block sequence
$B = (B_1, \ldots, B_N)$ match the finite-horizon Kalman reachable subspaces
$\mathscr{R}_{N - k + 1}(A, G)$ (`Matrix.reachableSubmoduleUpTo`).

A single-use actuator schedule $\tau : \mathrm{Fin}\,d \to \mathrm{Fin}\,N$ activates each
actuator $i$ in a single control slot $\tau(i)$ with scalar amplitude $\alpha_i$, generating the
terminal state $x_N = \sum_i \alpha_i A^{N - 1 - \tau(i)} g_i$. We formalize:
- **Reachability slot blocks and Kalman bridge**: `Matrix.reachabilitySlotBlock`, matching
  `Matrix.tailColSpace` to `Matrix.reachableSubmoduleUpTo`, and matching full block rank to full
  finite-horizon reachability.
- **Single-use schedules and terminal controllability**: `Matrix.singleUseInput`,
  `Matrix.scheduleDirections`, `Matrix.scheduleMatrix`, and `Matrix.IsTerminallyControllable`,
  together with the exact terminal-state formula `Matrix.controlTrajectory_zero_singleUseInput` and
  steering characterization.
- **Reachability-profile preservation and compatible bases**:
  `Matrix.IsReachabilityProfilePreserving`, its strict strength over terminal controllability in the
  two-actuator example (`Example 4.1`), the canonical bijection
  `Matrix.profilePreservingScheduleEquivCompatibleBasis` with compatible bases of representatives
  (`Theorem 4.1`), and the block-quota characterization (`Corollary 4.2`).
- **Three-dimensional example (Section 9)**: `Matrix.threeDimExampleA`, `Matrix.threeDimExampleG`,
  explicit slot blocks $B_1, B_2, B_3$, tail rank profile $(3, 3, 2)$, block quotas $(0, 1, 2)$,
  the profile-preserving schedule $(3, 2, 3)$, and the terminally controllable but
  non-profile-preserving schedule $(1, 2, 3)$.

## Main declarations

- `Matrix.reachabilitySlotBlock`,
  `Matrix.tailColSpace_reachabilitySlotBlock_eq_reachableSubmoduleUpTo`,
  `Matrix.rank_blockConcat_reachabilitySlotBlock_eq_finrank`,
  `Matrix.rank_blockConcat_reachabilitySlotBlock_eq_dim_iff`.
- `Matrix.singleUseInput`, `Matrix.singleUseInput_slot_eq_sum`,
  `Matrix.controlTrajectory_zero_singleUseInput`, `Matrix.scheduleDirections`,
  `Matrix.scheduleMatrix`.
- `Matrix.IsTerminallyControllable`, `Matrix.IsReachabilityProfilePreserving`,
  `Matrix.isTerminallyControllable_of_isReachabilityProfilePreserving`.
- `Matrix.exTwoActuatorA`, `Matrix.exTwoActuatorG`,
  `Matrix.isTerminallyControllable_exTwoActuator_early`,
  `Matrix.not_isReachabilityProfilePreserving_exTwoActuator_early`,
  `Matrix.isReachabilityProfilePreserving_exTwoActuator_late`.
- `Matrix.isReachabilityProfilePreserving_iff_isCompatibleRepBasis`,
  `Matrix.profilePreservingScheduleEquivCompatibleBasis`,
  `Matrix.isReachabilityProfilePreserving_iff_terminallyControllable_and_quota`.
- `Matrix.threeDimExampleA`, `Matrix.threeDimExampleG`, `Matrix.threeDimScheduleGood`,
  `Matrix.threeDimScheduleBad`, `Matrix.tailRankProfile_threeDimExample`,
  `Matrix.blockQuota_threeDimExample`, `Matrix.trimLevel_threeDimExample`,
  `Matrix.isReachabilityProfilePreserving_threeDimScheduleGood`,
  `Matrix.isTerminallyControllable_threeDimScheduleBad`,
  `Matrix.not_isReachabilityProfilePreserving_threeDimScheduleBad`.

## Source correspondence

- Section 4 (`\label{sec:control}`, lines 672–1006):
  - Control slot blocks (`\label{eq:controlblocks}`, line 716) and finite-horizon reachability
    bridge (lines 695–739): `Matrix.reachabilitySlotBlock`,
    `Matrix.tailColSpace_reachabilitySlotBlock_eq_reachableSubmoduleUpTo`,
    `Matrix.rank_blockConcat_reachabilitySlotBlock_eq_finrank`,
    `Matrix.rank_blockConcat_reachabilitySlotBlock_eq_dim_iff`.
  - Definition 4.1 (single-use actuator schedule, lines 749–788, `\label{eq:schedule-directions}`):
    `Matrix.singleUseInput`, `Matrix.singleUseInput_slot_eq_sum`,
    `Matrix.controlTrajectory_zero_singleUseInput`, `Matrix.scheduleDirections`,
    `Matrix.scheduleMatrix`, `Matrix.range_controlTrajectory_singleUseInput`.
  - Definition 4.2 (terminal controllability, lines 790–799): `Matrix.IsTerminallyControllable`,
    `Matrix.isTerminallyControllable_iff_span_eq_top`,
    `Matrix.isTerminallyControllable_iff_linearIndependent`,
    `Matrix.isTerminallyControllable_iff_isRepBasis`,
    `Matrix.isTerminallyControllable_iff_forall_exists_amplitudes`.
  - Definition 4.3 (`\label{eq:profilepreserving}`, lines 817–834):
    `Matrix.IsReachabilityProfilePreserving`,
    `Matrix.isTerminallyControllable_of_isReachabilityProfilePreserving`.
  - Example 4.1 (`\label{ex:two-actuators}`, lines 837–916): `Matrix.exTwoActuatorA`,
    `Matrix.exTwoActuatorG`, `Matrix.reachabilitySlotBlock_exTwoActuator_zero`,
    `Matrix.reachabilitySlotBlock_exTwoActuator_one`,
    `Matrix.reachabilitySlotBlock_exTwoActuator_two`,
    `Matrix.rank_blockConcat_exTwoActuator`,
    `Matrix.isTerminallyControllable_exTwoActuator_early`,
    `Matrix.not_isReachabilityProfilePreserving_exTwoActuator_early`,
    `Matrix.isReachabilityProfilePreserving_exTwoActuator_late`.
  - Theorem 4.1 (`\label{thm:equivalence}`, lines 942–971):
    `Matrix.isReachabilityProfilePreserving_iff_isCompatibleRepBasis`,
    `Matrix.profilePreservingScheduleEquivCompatibleBasis`.
  - Corollary 4.2 (`\label{cor:schedule-characterization}`, lines 974–1000):
    `Matrix.isReachabilityProfilePreserving_iff_terminallyControllable_and_quota`,
    `Matrix.isReachabilityProfilePreserving_of_terminallyControllable_and_quota`.
- Section 9 (lines 1465–1539):
  - Three-dimensional example system: `Matrix.threeDimExampleA`, `Matrix.threeDimExampleG`,
    `Matrix.threeDimExampleA_mul_threeDimExampleG`,
    `Matrix.threeDimExampleA_sq_mul_threeDimExampleG`,
    `Matrix.tailRankProfile_threeDimExample`, `Matrix.rank_blockConcat_threeDimExample`,
    `Matrix.blockQuota_threeDimExample`, `Matrix.trimLevel_threeDimExample`,
    `Matrix.threeDimScheduleGood`, `Matrix.isReachabilityProfilePreserving_threeDimScheduleGood`,
    `Matrix.threeDimScheduleBad`, `Matrix.isTerminallyControllable_threeDimScheduleBad`,
    `Matrix.selectedTailRankProfile_threeDimScheduleBad`,
    `Matrix.blockCount_threeDimScheduleBad`,
    `Matrix.not_isReachabilityProfilePreserving_threeDimScheduleBad`.

-/

@[expose] public section

namespace Papers.arxiv_2610_03353

open Matrix

/-! ### Finite-horizon reachability slot blocks -/

section ReachabilityBlocks

variable {L : Type*} [Field L] {d : ℕ}

/-- Reachability block $B_j = A^{N - 1 - j} G$ associated with control slot `j : Fin N`
(0-based, so `j = 0` corresponds to the first slot $A^{N-1} G$ and `j = N - 1` to $G$). -/
def reachabilitySlotBlock (A G : Matrix (Fin d) (Fin d) L) (N : ℕ) (j : Fin N) :
    Matrix (Fin d) (Fin d) L :=
  A ^ (N - 1 - j.val) * G

/-- Definitional characterization of `Matrix.reachabilitySlotBlock`. -/
theorem reachabilitySlotBlock_def (A G : Matrix (Fin d) (Fin d) L) (N : ℕ) (j : Fin N) :
    reachabilitySlotBlock A G N j = A ^ (N - 1 - j.val) * G :=
  rfl

/-- Entrywise evaluation of `Matrix.reachabilitySlotBlock`. -/
@[simp, grind =]
theorem reachabilitySlotBlock_apply (A G : Matrix (Fin d) (Fin d) L) (N : ℕ) (j : Fin N)
    (r i : Fin d) :
    reachabilitySlotBlock A G N j r i = (A ^ (N - 1 - j.val) * G) r i :=
  rfl

/-- Column `i` of `Matrix.reachabilitySlotBlock A G N j` equals
$(A^{N - 1 - j}) *ᵥ G.\mathrm{col}\,i$. -/
@[simp, grind =]
theorem col_reachabilitySlotBlock (A G : Matrix (Fin d) (Fin d) L) (N : ℕ) (j : Fin N)
    (i : Fin d) :
    (reachabilitySlotBlock A G N j).col i = (A ^ (N - 1 - j.val)) *ᵥ G.col i := by
  ext r
  simp [reachabilitySlotBlock_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- In the final control slot `Fin.last n` on horizon `n + 1`, the reachability slot block
reduces to the actuator matrix `G`. -/
@[simp, grind =]
theorem reachabilitySlotBlock_last (A G : Matrix (Fin d) (Fin d) L) (n : ℕ) :
    reachabilitySlotBlock A G (n + 1) (Fin.last n) = G := by
  simp [reachabilitySlotBlock_def]

/-- For every level `k : Fin (N + 1)`, the tail column space `tailColSpace` of the reachability
slot blocks coincides with the finite-horizon Kalman reachable submodule
`reachableSubmoduleUpTo A G (N - k.val)`. -/
theorem tailColSpace_reachabilitySlotBlock_eq_reachableSubmoduleUpTo
    (A G : Matrix (Fin d) (Fin d) L) (N : ℕ) (k : Fin (N + 1)) :
    tailColSpace (reachabilitySlotBlock A G N) k = reachableSubmoduleUpTo A G (N - k.val) := by
  rw [tailColSpace_def, reachableSubmoduleUpTo_def]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro v ⟨j, i, hj, rfl⟩
    have hjlt : N - 1 - j.val < N - k.val := by omega
    have hmem : ((A ^ (N - 1 - j.val) * G) *ᵥ Pi.single i (1 : L)) ∈
        ⨆ t ∈ Finset.range (N - k.val), LinearMap.range (A ^ t * G).mulVecLin :=
      Submodule.mem_iSup_of_mem (N - 1 - j.val)
        (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr hjlt) ⟨Pi.single i 1, rfl⟩)
    simpa [reachabilitySlotBlock_def, Matrix.mulVec_single_one] using hmem
  · refine iSup₂_le fun t ht ↦ ?_
    have htlt : t < N - k.val := Finset.mem_range.mp ht
    rintro v ⟨u, rfl⟩
    have hsum : (A ^ t * G) *ᵥ u = ∑ i : Fin d, u i • (reachabilitySlotBlock A G N
        ⟨N - 1 - t, by omega⟩).col i := by
      rw [← Matrix.mulVec_mulVec]
      conv_lhs => rhs; rw [show u = ∑ i : Fin d, u i • Pi.single i (1 : L) from by
        ext r; simp [Pi.single_apply]]
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, col_reachabilitySlotBlock]
      congr 1
      have hexp : N - 1 - (N - 1 - t) = t := by omega
      rw [hexp, Matrix.mulVec_single_one]
    change (A ^ t * G) *ᵥ u ∈ _
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (u i) ?_
    exact Submodule.subset_span ⟨⟨N - 1 - t, by omega⟩, i, by dsimp; omega, rfl⟩

/-- The rank of the full reachability block matrix `[A^{N-1} G | ... | G]` equals the vector-space
dimension of `reachableSubmoduleUpTo A G N`. -/
theorem rank_blockConcat_reachabilitySlotBlock_eq_finrank
    (A G : Matrix (Fin d) (Fin d) L) (N : ℕ) :
    (blockConcat (reachabilitySlotBlock A G N)).rank =
      Module.finrank L (reachableSubmoduleUpTo A G N) := by
  rw [← tailRankExt_zero, tailRankExt_def,
    tailColSpace_reachabilitySlotBlock_eq_reachableSubmoduleUpTo]
  rfl

/-- The full reachability block matrix has row rank `d` if and only if the `N`-step reachable
submodule `reachableSubmoduleUpTo A G N` is the whole state space `⊤`. -/
theorem rank_blockConcat_reachabilitySlotBlock_eq_dim_iff
    (A G : Matrix (Fin d) (Fin d) L) (N : ℕ) :
    (blockConcat (reachabilitySlotBlock A G N)).rank = d ↔ reachableSubmoduleUpTo A G N = ⊤ := by
  rw [rank_blockConcat_reachabilitySlotBlock_eq_finrank]
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [h, Module.finrank_fin_fun]
  · intro h
    rw [h, finrank_top, Module.finrank_fin_fun]

end ReachabilityBlocks

/-! ### Single-use actuator schedules, terminal controllability, and profile preservation -/

section SingleUseSchedules

variable {L : Type*} [Field L] {d N : ℕ}

/-- Input sequence $u : \mathbb{N} \to L^d$ associated with a single-use actuator schedule
`τ : Fin d → Fin N` and amplitude vector `α : Fin d → L`: actuator `i` receives input `α i`
at time `t = (τ i).val` and `0` at all other times. -/
def singleUseInput (τ : Fin d → Fin N) (α : Fin d → L) (t : ℕ) : Fin d → L :=
  fun i ↦ if (τ i).val = t then α i else 0

/-- Definitional characterization of `Matrix.singleUseInput`. -/
theorem singleUseInput_def (τ : Fin d → Fin N) (α : Fin d → L) (t : ℕ) :
    singleUseInput τ α t = fun i ↦ if (τ i).val = t then α i else 0 :=
  rfl

/-- Pointwise evaluation of `Matrix.singleUseInput`. -/
@[simp, grind =]
theorem singleUseInput_apply (τ : Fin d → Fin N) (α : Fin d → L) (t : ℕ) (i : Fin d) :
    singleUseInput τ α t i = if (τ i).val = t then α i else 0 :=
  rfl

/-- Standard-basis expansion of `Matrix.singleUseInput` at control slot `j : Fin N`:
$u_j = \sum_{\tau(i) = j} \alpha_i e_i$. -/
theorem singleUseInput_slot_eq_sum (τ : Fin d → Fin N) (α : Fin d → L) (j : Fin N) :
    singleUseInput τ α j.val =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ τ i = j), α i • Pi.single i (1 : L) := by
  ext r
  simp only [singleUseInput_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_filter]
  by_cases hr : τ r = j
  · have hval : (τ r).val = j.val := congrArg Fin.val hr
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hval h]
    rw [Finset.sum_eq_single r]
    · simp [hr]
    · intro i _ hir
      simp [Ne.symm hir]
    · intro hnot
      exact (hnot (Finset.mem_univ r)).elim
  · have hval : (τ r).val ≠ j.val := fun h ↦ hr (Fin.ext h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hval, Finset.sum_eq_zero]
    intro i _
    by_cases hir : r = i
    · subst hir; simp [hr]
    · simp [hir]

/-- Terminal-state formula for a single-use actuator schedule starting from zero initial state:
$x_N = \sum_{i=1}^d \alpha_i A^{N - 1 - \tau(i)} g_i$. -/
theorem controlTrajectory_zero_singleUseInput (A G : Matrix (Fin d) (Fin d) L)
    (τ : Fin d → Fin N) (α : Fin d → L) :
    controlTrajectory A G 0 (singleUseInput τ α) N =
      ∑ i : Fin d, α i • ((A ^ (N - 1 - (τ i).val)) *ᵥ G.col i) := by
  rw [controlTrajectory_eq_pow_add_sum, mulVec_zero, zero_add]
  have hterm : ∀ k ∈ Finset.range N,
      (A ^ (N - 1 - k) * G) *ᵥ singleUseInput τ α k =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ (τ i).val = k),
          α i • ((A ^ (N - 1 - (τ i).val)) *ᵥ G.col i) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    let j : Fin N := ⟨k, hkN⟩
    have hslot := singleUseInput_slot_eq_sum τ α j
    have hj : j.val = k := rfl
    rw [← hj, hslot]
    change (A ^ (N - 1 - j.val) * G).mulVecLin _ = _
    rw [map_sum]
    have hfilt : (Finset.univ.filter fun i : Fin d ↦ τ i = j) =
        Finset.univ.filter (fun i : Fin d ↦ (τ i).val = k) := by
      ext i
      simp [j, Fin.ext_iff]
    rw [hfilt]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : (τ i).val = k := (Finset.mem_filter.mp hi).2
    rw [map_smul]
    change α i • ((A ^ (N - 1 - j.val) * G) *ᵥ Pi.single i (1 : L)) = _
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, hj, hik]
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range N)
    (g := fun i : Fin d ↦ (τ i).val) (fun i _ ↦ Finset.mem_range.mpr (τ i).isLt)]

/-- Terminal state directions
$\mathcal{B}(\tau) = (A^{N - 1 - \tau(i)} g_i)_{i \in \mathrm{Fin}\,d}$
selected by a single-use actuator schedule `τ : Fin d → Fin N`. -/
def scheduleDirections (A G : Matrix (Fin d) (Fin d) L) (τ : Fin d → Fin N) (i : Fin d) :
    Fin d → L :=
  (A ^ (N - 1 - (τ i).val)) *ᵥ G.col i

/-- Definitional characterization of `Matrix.scheduleDirections`. -/
theorem scheduleDirections_def (A G : Matrix (Fin d) (Fin d) L) (τ : Fin d → Fin N) (i : Fin d) :
    scheduleDirections A G τ i = (A ^ (N - 1 - (τ i).val)) *ᵥ G.col i :=
  rfl

/-- Pointwise evaluation of `Matrix.scheduleDirections`. -/
@[simp, grind =]
theorem scheduleDirections_apply (A G : Matrix (Fin d) (Fin d) L) (τ : Fin d → Fin N)
    (i r : Fin d) :
    scheduleDirections A G τ i r = ((A ^ (N - 1 - (τ i).val)) *ᵥ G.col i) r :=
  rfl

/-- `Matrix.scheduleDirections A G τ` is identical to
`Matrix.repCol (reachabilitySlotBlock A G N) τ`. -/
@[simp, grind =]
theorem scheduleDirections_eq_repCol (A G : Matrix (Fin d) (Fin d) L) (τ : Fin d → Fin N) :
    scheduleDirections A G τ = repCol (reachabilitySlotBlock A G N) τ := by
  ext i r
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Square $d \times d$ matrix whose $i$-th column is the terminal direction
`scheduleDirections A G τ i` selected by `τ`. -/
def scheduleMatrix (A G : Matrix (Fin d) (Fin d) L) (τ : Fin d → Fin N) :
    Matrix (Fin d) (Fin d) L :=
  repMatrix (reachabilitySlotBlock A G N) τ

/-- Definitional characterization of `Matrix.scheduleMatrix`. -/
theorem scheduleMatrix_def (A G : Matrix (Fin d) (Fin d) L) (τ : Fin d → Fin N) :
    scheduleMatrix A G τ = repMatrix (reachabilitySlotBlock A G N) τ :=
  rfl

/-- Entrywise evaluation of `Matrix.scheduleMatrix`. -/
@[simp, grind =]
theorem scheduleMatrix_apply (A G : Matrix (Fin d) (Fin d) L) (τ : Fin d → Fin N)
    (r i : Fin d) :
    scheduleMatrix A G τ r i = scheduleDirections A G τ i r := by
  rw [scheduleMatrix_def, repMatrix_apply, ← repCol_apply (B := reachabilitySlotBlock A G N),
    ← scheduleDirections_eq_repCol]

/-- Column `i` of `Matrix.scheduleMatrix A G τ` is `Matrix.scheduleDirections A G τ i`. -/
@[simp, grind =]
theorem col_scheduleMatrix (A G : Matrix (Fin d) (Fin d) L) (τ : Fin d → Fin N) (i : Fin d) :
    (scheduleMatrix A G τ).col i = scheduleDirections A G τ i := by
  ext r
  simp

/-- The set of terminal states reachable from `0` using single-use schedule `τ` across all scalar
amplitude vectors `α : Fin d → L` equals the linear span of `scheduleDirections A G τ`. -/
theorem range_controlTrajectory_singleUseInput (A G : Matrix (Fin d) (Fin d) L)
    (τ : Fin d → Fin N) :
    { x : Fin d → L | ∃ α : Fin d → L, controlTrajectory A G 0 (singleUseInput τ α) N = x } =
      (Submodule.span L (Set.range (scheduleDirections A G τ)) : Set (Fin d → L)) := by
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, controlTrajectory_zero_singleUseInput]
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨α, rfl⟩
  · rintro ⟨α, rfl⟩
    exact ⟨α, rfl⟩

/-- A single-use actuator schedule `τ : Fin d → Fin N` is terminally controllable if its selected
terminal-direction matrix `scheduleMatrix A G τ` has full rank `d`. -/
def IsTerminallyControllable (A G : Matrix (Fin d) (Fin d) L) (τ : Fin d → Fin N) : Prop :=
  (scheduleMatrix A G τ).rank = d

/-- Definitional characterization of `Matrix.IsTerminallyControllable`. -/
theorem isTerminallyControllable_def (A G : Matrix (Fin d) (Fin d) L) (τ : Fin d → Fin N) :
    IsTerminallyControllable A G τ = ((scheduleMatrix A G τ).rank = d) :=
  rfl

/-- Equivalence unfolding `Matrix.IsTerminallyControllable`. -/
@[simp, grind =]
theorem isTerminallyControllable_iff {A G : Matrix (Fin d) (Fin d) L} {τ : Fin d → Fin N} :
    IsTerminallyControllable A G τ ↔ (scheduleMatrix A G τ).rank = d :=
  Iff.rfl

/-- A single-use schedule `τ` is terminally controllable if and only if it defines a basis of
representatives for `reachabilitySlotBlock A G N`. -/
theorem isTerminallyControllable_iff_isRepBasis {A G : Matrix (Fin d) (Fin d) L}
    {τ : Fin d → Fin N} :
    IsTerminallyControllable A G τ ↔ IsRepBasis (reachabilitySlotBlock A G N) τ := by
  rw [isTerminallyControllable_iff, scheduleMatrix_def, isRepBasis_iff_rank_repMatrix_eq_dim]

/-- A single-use schedule `τ` is terminally controllable if and only if its selected directions
span $L^d$. -/
theorem isTerminallyControllable_iff_span_eq_top {A G : Matrix (Fin d) (Fin d) L}
    {τ : Fin d → Fin N} :
    IsTerminallyControllable A G τ ↔
      Submodule.span L (Set.range (scheduleDirections A G τ)) = ⊤ := by
  rw [isTerminallyControllable_iff_isRepBasis, isRepBasis_iff_span_eq_top,
    scheduleDirections_eq_repCol]

/-- A single-use schedule `τ` is terminally controllable if and only if its selected directions
are linearly independent. -/
theorem isTerminallyControllable_iff_linearIndependent {A G : Matrix (Fin d) (Fin d) L}
    {τ : Fin d → Fin N} :
    IsTerminallyControllable A G τ ↔ LinearIndependent L (scheduleDirections A G τ) := by
  rw [isTerminallyControllable_iff_isRepBasis, isRepBasis_iff_linearIndependent,
    scheduleDirections_eq_repCol]

/-- Steering characterization of terminal controllability: `τ` is terminally controllable if and
only if every target terminal state `x` can be steered from `0` by `singleUseInput τ α` for
some choice of amplitudes `α : Fin d → L`. -/
theorem isTerminallyControllable_iff_forall_exists_amplitudes {A G : Matrix (Fin d) (Fin d) L}
    {τ : Fin d → Fin N} :
    IsTerminallyControllable A G τ ↔
      ∀ x : Fin d → L, ∃ α : Fin d → L, controlTrajectory A G 0 (singleUseInput τ α) N = x := by
  rw [isTerminallyControllable_iff_span_eq_top, Submodule.eq_top_iff']
  constructor
  · intro h x
    have hx : x ∈ (Submodule.span L (Set.range (scheduleDirections A G τ)) : Set (Fin d → L)) :=
      h x
    rw [← range_controlTrajectory_singleUseInput] at hx
    exact hx
  · intro h x
    have hx : x ∈ { y : Fin d → L |
        ∃ α : Fin d → L, controlTrajectory A G 0 (singleUseInput τ α) N = y } := h x
    rw [range_controlTrajectory_singleUseInput] at hx
    exact hx

/-- A single-use actuator schedule `τ : Fin d → Fin N` is reachability-profile preserving if at
every control slot `k : Fin N`, the directions selected from slots `≥ k` span the unrestricted
tail reachability space `tailColSpace (reachabilitySlotBlock A G N) k.castSucc`. -/
def IsReachabilityProfilePreserving (A G : Matrix (Fin d) (Fin d) L) (τ : Fin d → Fin N) :
    Prop :=
  ∀ k : Fin N,
    Submodule.span L (scheduleDirections A G τ '' { i : Fin d | k ≤ τ i }) =
      tailColSpace (reachabilitySlotBlock A G N) k.castSucc

/-- Definitional characterization of `Matrix.IsReachabilityProfilePreserving`. -/
theorem isReachabilityProfilePreserving_def (A G : Matrix (Fin d) (Fin d) L)
    (τ : Fin d → Fin N) :
    IsReachabilityProfilePreserving A G τ =
      ∀ k : Fin N,
        Submodule.span L (scheduleDirections A G τ '' { i : Fin d | k ≤ τ i }) =
          tailColSpace (reachabilitySlotBlock A G N) k.castSucc :=
  rfl

/-- Equivalence unfolding `Matrix.IsReachabilityProfilePreserving`. -/
@[simp, grind =]
theorem isReachabilityProfilePreserving_iff {A G : Matrix (Fin d) (Fin d) L}
    {τ : Fin d → Fin N} :
    IsReachabilityProfilePreserving A G τ ↔
      ∀ k : Fin N,
        Submodule.span L (scheduleDirections A G τ '' { i : Fin d | k ≤ τ i }) =
          tailColSpace (reachabilitySlotBlock A G N) k.castSucc :=
  Iff.rfl

/-- Under finite-horizon reachability `(blockConcat (reachabilitySlotBlock A G N)).rank = d`,
every reachability-profile preserving schedule is terminally controllable. -/
theorem isTerminallyControllable_of_isReachabilityProfilePreserving
    {A G : Matrix (Fin d) (Fin d) L} {τ : Fin d → Fin N}
    (hreach : (blockConcat (reachabilitySlotBlock A G N)).rank = d)
    (h : IsReachabilityProfilePreserving A G τ) :
    IsTerminallyControllable A G τ := by
  cases N with
  | zero =>
    have hd : d = 0 := by
      simpa using hreach.symm
    subst hd
    rw [isTerminallyControllable_iff_span_eq_top]
    exact Subsingleton.elim _ _
  | succ n =>
    rw [isTerminallyControllable_iff_span_eq_top]
    have h0 := h 0
    have hset : { i : Fin d | (0 : Fin (n + 1)) ≤ τ i } = Set.univ := by
      ext i; simp
    rw [hset, Set.image_univ] at h0
    rw [h0]
    refine (tailRankProfile_eq_dim_iff_tailColSpace_eq_top (reachabilitySlotBlock A G (n + 1)) 0).mp
      ?_
    rw [tailRankProfile_zero, hreach]

end SingleUseSchedules

/-! ### Equivalence with compatible bases and schedule characterization -/

section Equivalence

variable {L : Type*} [Field L] {d N : ℕ}

/-- A single-use actuator schedule `τ` is reachability-profile preserving if and only if it defines
a compatible basis of representatives for `reachabilitySlotBlock A G N` (assuming full
finite-horizon reachability). -/
theorem isReachabilityProfilePreserving_iff_isCompatibleRepBasis
    {A G : Matrix (Fin d) (Fin d) L}
    (hreach : (blockConcat (reachabilitySlotBlock A G N)).rank = d)
    (τ : Fin d → Fin N) :
    IsReachabilityProfilePreserving A G τ ↔
      IsCompatibleRepBasis (reachabilitySlotBlock A G N) τ := by
  constructor
  · intro h
    refine ⟨isTerminallyControllable_iff_isRepBasis.mp
      (isTerminallyControllable_of_isReachabilityProfilePreserving hreach h), fun k ↦ ?_⟩
    rw [repTailSet_def, ← scheduleDirections_eq_repCol]
    exact h k
  · intro h k
    rw [scheduleDirections_eq_repCol, ← repTailSet_def]
    exact h.span_repTailSet k

/-- Canonical bijection between reachability-profile preserving single-use actuator schedules and
compatible bases of representatives for `reachabilitySlotBlock A G N` (assuming full
finite-horizon reachability). -/
def profilePreservingScheduleEquivCompatibleBasis
    {A G : Matrix (Fin d) (Fin d) L}
    (hreach : (blockConcat (reachabilitySlotBlock A G N)).rank = d) :
    { τ : Fin d → Fin N // IsReachabilityProfilePreserving A G τ } ≃
      { j : Fin d → Fin N // IsCompatibleRepBasis (reachabilitySlotBlock A G N) j } where
  toFun x := ⟨x.1, (isReachabilityProfilePreserving_iff_isCompatibleRepBasis hreach x.1).mp x.2⟩
  invFun y := ⟨y.1, (isReachabilityProfilePreserving_iff_isCompatibleRepBasis hreach y.1).mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `Matrix.profilePreservingScheduleEquivCompatibleBasis` on the
underlying schedule map. -/
@[simp, grind =]
theorem profilePreservingScheduleEquivCompatibleBasis_apply_coe
    {A G : Matrix (Fin d) (Fin d) L}
    (hreach : (blockConcat (reachabilitySlotBlock A G N)).rank = d)
    (x : { τ : Fin d → Fin N // IsReachabilityProfilePreserving A G τ }) :
    (profilePreservingScheduleEquivCompatibleBasis hreach x : Fin d → Fin N) = x.1 :=
  rfl

/-- Inverse evaluation of `Matrix.profilePreservingScheduleEquivCompatibleBasis` on the
underlying block-index map. -/
@[simp, grind =]
theorem profilePreservingScheduleEquivCompatibleBasis_symm_apply_coe
    {A G : Matrix (Fin d) (Fin d) L}
    (hreach : (blockConcat (reachabilitySlotBlock A G N)).rank = d)
    (y : { j : Fin d → Fin N // IsCompatibleRepBasis (reachabilitySlotBlock A G N) j }) :
    ((profilePreservingScheduleEquivCompatibleBasis hreach).symm y : Fin d → Fin N) = y.1 :=
  rfl

/-- Selected representative columns under `Matrix.profilePreservingScheduleEquivCompatibleBasis`
coincide with `Matrix.scheduleDirections`. -/
@[simp, grind =]
theorem repCol_profilePreservingScheduleEquivCompatibleBasis
    {A G : Matrix (Fin d) (Fin d) L}
    (hreach : (blockConcat (reachabilitySlotBlock A G N)).rank = d)
    (x : { τ : Fin d → Fin N // IsReachabilityProfilePreserving A G τ }) :
    repCol (reachabilitySlotBlock A G N)
      (profilePreservingScheduleEquivCompatibleBasis hreach x).1 =
        scheduleDirections A G x.1 := by
  simp [scheduleDirections_eq_repCol]

/-- Standalone sufficiency direction of the schedule characterization: any terminally controllable
schedule meeting the exact block quotas `blockQuota (reachabilitySlotBlock A G N) k` is
reachability-profile preserving (without needing a separate full-reachability hypothesis). -/
theorem isReachabilityProfilePreserving_of_terminallyControllable_and_quota
    {A G : Matrix (Fin d) (Fin d) L} {τ : Fin d → Fin N}
    (htc : IsTerminallyControllable A G τ)
    (hq : ∀ k : Fin N,
      (Finset.univ.filter fun i : Fin d ↦ τ i = k).card =
        blockQuota (reachabilitySlotBlock A G N) k) :
    IsReachabilityProfilePreserving A G τ := by
  have hcomp : IsCompatibleRepBasis (reachabilitySlotBlock A G N) τ :=
    (isCompatibleRepBasis_iff_card_eq_blockQuota
      (isTerminallyControllable_iff_isRepBasis.mp htc)).mpr hq
  intro k
  rw [scheduleDirections_eq_repCol, ← repTailSet_def]
  exact hcomp.span_repTailSet k

/-- Schedule characterization: under full finite-horizon reachability, a single-use schedule `τ`
is reachability-profile preserving if and only if it is terminally controllable and assigns
`blockQuota (reachabilitySlotBlock A G N) k` actuators to every control slot `k : Fin N`. -/
theorem isReachabilityProfilePreserving_iff_terminallyControllable_and_quota
    {A G : Matrix (Fin d) (Fin d) L}
    (hreach : (blockConcat (reachabilitySlotBlock A G N)).rank = d)
    (τ : Fin d → Fin N) :
    IsReachabilityProfilePreserving A G τ ↔
      IsTerminallyControllable A G τ ∧
        ∀ k : Fin N,
          (Finset.univ.filter fun i : Fin d ↦ τ i = k).card =
            blockQuota (reachabilitySlotBlock A G N) k := by
  rw [isReachabilityProfilePreserving_iff_isCompatibleRepBasis hreach,
    isCompatibleRepBasis_iff_isRepBasis_and_card_eq_blockQuota,
    ← isTerminallyControllable_iff_isRepBasis]

end Equivalence

/-! ### Two-actuator example (Section 4) -/

section TwoActuatorExample

/-- State transition matrix $A = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$ for the
two-actuator scheduling example. -/
def exTwoActuatorA (L : Type*) [Field L] : Matrix (Fin 2) (Fin 2) L :=
  Matrix.of ![![1, 0], ![1, 1]]

/-- Actuator matrix $G = I_2$ for the two-actuator scheduling example. -/
def exTwoActuatorG (L : Type*) [Field L] : Matrix (Fin 2) (Fin 2) L :=
  1

/-- Definitional characterization of `Matrix.exTwoActuatorA`. -/
theorem exTwoActuatorA_def (L : Type*) [Field L] :
    exTwoActuatorA L = Matrix.of ![![1, 0], ![1, 1]] :=
  rfl

/-- Definitional characterization of `Matrix.exTwoActuatorG`. -/
theorem exTwoActuatorG_def (L : Type*) [Field L] :
    exTwoActuatorG L = (1 : Matrix (Fin 2) (Fin 2) L) :=
  rfl

/-- Entrywise evaluation of `Matrix.exTwoActuatorA`. -/
@[simp, grind =]
theorem exTwoActuatorA_apply (L : Type*) [Field L] (r c : Fin 2) :
    exTwoActuatorA L r c = (![![1, 0], ![1, 1]] : Fin 2 → Fin 2 → L) r c :=
  rfl

/-- Entrywise evaluation of `Matrix.exTwoActuatorG`. -/
@[simp, grind =]
theorem exTwoActuatorG_apply (L : Type*) [Field L] (r c : Fin 2) :
    exTwoActuatorG L r c = if r = c then 1 else 0 :=
  Matrix.one_apply

/-- First control-slot block $B_1 = A^2 G = \begin{bmatrix} 1 & 0 \\ 2 & 1 \end{bmatrix}$ for the
two-actuator example over horizon $N = 3$. -/
theorem reachabilitySlotBlock_exTwoActuator_zero (L : Type*) [Field L] :
    reachabilitySlotBlock (exTwoActuatorA L) (exTwoActuatorG L) 3 0 =
      Matrix.of ![![1, 0], ![2, 1]] := by
  ext r c
  fin_cases r <;> fin_cases c
  · simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, exTwoActuatorG_def]
  · simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, exTwoActuatorG_def]
  · simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, exTwoActuatorG_def]
    ring
  · simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, exTwoActuatorG_def]

/-- Second control-slot block $B_2 = A G = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$ for the
two-actuator example over horizon $N = 3$. -/
theorem reachabilitySlotBlock_exTwoActuator_one (L : Type*) [Field L] :
    reachabilitySlotBlock (exTwoActuatorA L) (exTwoActuatorG L) 3 1 =
      Matrix.of ![![1, 0], ![1, 1]] := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [exTwoActuatorG_def]

/-- Third control-slot block $B_3 = G = I_2$ for the two-actuator example over horizon $N = 3$. -/
theorem reachabilitySlotBlock_exTwoActuator_two (L : Type*) [Field L] :
    reachabilitySlotBlock (exTwoActuatorA L) (exTwoActuatorG L) 3 2 = 1 := by
  exact reachabilitySlotBlock_last (exTwoActuatorA L) (exTwoActuatorG L) 2

/-- The two-actuator example is fully reachable over horizon $N = 3$. -/
theorem rank_blockConcat_exTwoActuator (L : Type*) [Field L] :
    (blockConcat (reachabilitySlotBlock (exTwoActuatorA L) (exTwoActuatorG L) 3)).rank = 2 := by
  apply le_antisymm (rank_blockConcat_le _)
  have hcol : tailColSpace (reachabilitySlotBlock (exTwoActuatorA L) (exTwoActuatorG L) 3) 0 =
      ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • (reachabilitySlotBlock (exTwoActuatorA L) (exTwoActuatorG L) 3 2).col 0 +
        v 1 • (reachabilitySlotBlock (exTwoActuatorA L) (exTwoActuatorG L) 3 2).col 1 := by
      ext r
      fin_cases r <;> simp [reachabilitySlotBlock_exTwoActuator_two]
    rw [hv]
    exact add_mem
      (Submodule.smul_mem _ _ (col_mem_tailColSpace (j := 2) (i := 0) (by decide)))
      (Submodule.smul_mem _ _ (col_mem_tailColSpace (j := 2) (i := 1) (by decide)))
  rw [← tailRankExt_zero, tailRankExt_def, hcol, finrank_top, Module.finrank_fin_fun]

/-- The early schedule `![0, 2]` (1-based `(1, 3)`) is terminally controllable for the
two-actuator example. -/
theorem isTerminallyControllable_exTwoActuator_early (L : Type*) [Field L] :
    IsTerminallyControllable (exTwoActuatorA L) (exTwoActuatorG L) (![0, 2] : Fin 2 → Fin 3) := by
  rw [isTerminallyControllable_iff_isRepBasis, isRepBasis_iff_det_repMatrix_ne_zero]
  have hdet : (repMatrix (reachabilitySlotBlock (exTwoActuatorA L) (exTwoActuatorG L) 3)
      (![0, 2] : Fin 2 → Fin 3)).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [repMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      reachabilitySlotBlock_exTwoActuator_zero, reachabilitySlotBlock_exTwoActuator_two,
      Matrix.of_apply, Matrix.one_apply]
    norm_num
  rw [hdet]
  exact one_ne_zero

/-- The early schedule `![0, 2]` (1-based `(1, 3)`) is not reachability-profile preserving for the
two-actuator example: at slot index `1` (1-based slot `2`), only actuator `1` remains available,
spanning only the second coordinate axis rather than all of $L^2$. -/
theorem not_isReachabilityProfilePreserving_exTwoActuator_early (L : Type*) [Field L] :
    ¬ IsReachabilityProfilePreserving (exTwoActuatorA L) (exTwoActuatorG L)
      (![0, 2] : Fin 2 → Fin 3) := by
  intro h
  have h1 := h 1
  have hsub : { i : Fin 2 | (1 : Fin 3) ≤ (![0, 2] : Fin 2 → Fin 3) i } = ({1} : Set (Fin 2)) := by
    ext i
    fin_cases i <;> simp
  rw [hsub, Set.image_singleton] at h1
  have hv : (![1, 0] : Fin 2 → L) ∈
      L ∙ scheduleDirections (exTwoActuatorA L) (exTwoActuatorG L)
        (![0, 2] : Fin 2 → Fin 3) 1 := by
    rw [h1]
    have heq : (![1, 0] : Fin 2 → L) =
        (reachabilitySlotBlock (exTwoActuatorA L) (exTwoActuatorG L) 3 2).col 0 := by
      ext r
      fin_cases r <;> simp [reachabilitySlotBlock_exTwoActuator_two]
    rw [heq]
    exact col_mem_tailColSpace_castSucc (k := 1) (j := 2) (by decide)
  rw [Submodule.mem_span_singleton] at hv
  rcases hv with ⟨c, hc⟩
  have hdir : scheduleDirections (exTwoActuatorA L) (exTwoActuatorG L)
      (![0, 2] : Fin 2 → Fin 3) 1 = (![0, 1] : Fin 2 → L) := by
    ext r
    fin_cases r <;> simp
  rw [hdir] at hc
  have h0 := congrFun hc 0
  simp at h0

/-- The late schedule `![2, 2]` (1-based `(3, 3)`) is reachability-profile preserving for the
two-actuator example. -/
theorem isReachabilityProfilePreserving_exTwoActuator_late (L : Type*) [Field L] :
    IsReachabilityProfilePreserving (exTwoActuatorA L) (exTwoActuatorG L)
      (![2, 2] : Fin 2 → Fin 3) := by
  intro k
  have hsub : { i : Fin 2 | k ≤ (![2, 2] : Fin 2 → Fin 3) i } = (Set.univ : Set (Fin 2)) := by
    ext i
    fin_cases i <;> fin_cases k <;> simp
  rw [hsub, Set.image_univ]
  have hspan : Submodule.span L
      (Set.range (scheduleDirections (exTwoActuatorA L) (exTwoActuatorG L)
        (![2, 2] : Fin 2 → Fin 3))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have h0 : scheduleDirections (exTwoActuatorA L) (exTwoActuatorG L)
        (![2, 2] : Fin 2 → Fin 3) 0 = (![1, 0] : Fin 2 → L) := by
      ext r
      fin_cases r <;> simp
    have h1 : scheduleDirections (exTwoActuatorA L) (exTwoActuatorG L)
        (![2, 2] : Fin 2 → Fin 3) 1 = (![0, 1] : Fin 2 → L) := by
      ext r
      fin_cases r <;> simp
    have hv : v = v 0 • scheduleDirections (exTwoActuatorA L) (exTwoActuatorG L)
          (![2, 2] : Fin 2 → Fin 3) 0 +
        v 1 • scheduleDirections (exTwoActuatorA L) (exTwoActuatorG L)
          (![2, 2] : Fin 2 → Fin 3) 1 := by
      rw [h0, h1]
      ext r
      fin_cases r <;> simp
    rw [hv]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [hspan]
  refine (le_antisymm le_top ?_).symm
  rw [← hspan, scheduleDirections_eq_repCol]
  exact (Submodule.span_mono (by
    rintro v ⟨i, rfl⟩
    exact ⟨i, by fin_cases i <;> fin_cases k <;> decide, rfl⟩)).trans
      (span_repTailSet_le_tailColSpace (reachabilitySlotBlock (exTwoActuatorA L)
        (exTwoActuatorG L) 3) (![2, 2] : Fin 2 → Fin 3) k)

end TwoActuatorExample

/-! ### Three-dimensional example (Section 9) -/

section ThreeDimExample

/-- State transition matrix $A_0$ for the three-dimensional example. -/
def threeDimExampleA (L : Type*) [Field L] : Matrix (Fin 3) (Fin 3) L :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![-1, 1, 0]]

/-- Actuator matrix $G_0 = [g_1, g_2, g_3]$ for the three-dimensional example. -/
def threeDimExampleG (L : Type*) [Field L] : Matrix (Fin 3) (Fin 3) L :=
  Matrix.of ![![1, 0, 1], ![0, 1, 1], ![0, 0, 0]]

/-- Definitional characterization of `Matrix.threeDimExampleA`. -/
theorem threeDimExampleA_def (L : Type*) [Field L] :
    threeDimExampleA L = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![-1, 1, 0]] :=
  rfl

/-- Definitional characterization of `Matrix.threeDimExampleG`. -/
theorem threeDimExampleG_def (L : Type*) [Field L] :
    threeDimExampleG L = Matrix.of ![![1, 0, 1], ![0, 1, 1], ![0, 0, 0]] :=
  rfl

/-- Entrywise evaluation of `Matrix.threeDimExampleA`. -/
@[simp, grind =]
theorem threeDimExampleA_apply (L : Type*) [Field L] (r c : Fin 3) :
    threeDimExampleA L r c = (![![0, 1, 0], ![0, 0, 1], ![-1, 1, 0]] : Fin 3 → Fin 3 → L) r c :=
  rfl

/-- Entrywise evaluation of `Matrix.threeDimExampleG`. -/
@[simp, grind =]
theorem threeDimExampleG_apply (L : Type*) [Field L] (r c : Fin 3) :
    threeDimExampleG L r c = (![![1, 0, 1], ![0, 1, 1], ![0, 0, 0]] : Fin 3 → Fin 3 → L) r c :=
  rfl

/-- First actuator column $g_1 = (1, 0, 0)^T$ of `Matrix.threeDimExampleG`. -/
@[simp, grind =]
theorem col_threeDimExampleG_zero (L : Type*) [Field L] :
    (threeDimExampleG L).col 0 = ![1, 0, 0] := by
  ext r; fin_cases r <;> simp

/-- Second actuator column $g_2 = (0, 1, 0)^T$ of `Matrix.threeDimExampleG`. -/
@[simp, grind =]
theorem col_threeDimExampleG_one (L : Type*) [Field L] :
    (threeDimExampleG L).col 1 = ![0, 1, 0] := by
  ext r; fin_cases r <;> simp

/-- Third actuator column $g_3 = (1, 1, 0)^T$ of `Matrix.threeDimExampleG`. -/
@[simp, grind =]
theorem col_threeDimExampleG_two (L : Type*) [Field L] :
    (threeDimExampleG L).col 2 = ![1, 1, 0] := by
  ext r; fin_cases r <;> simp

/-- Explicit matrix formula for $B_2 = A_0 G_0$ in the three-dimensional example. -/
theorem threeDimExampleA_mul_threeDimExampleG (L : Type*) [Field L] :
    threeDimExampleA L * threeDimExampleG L = Matrix.of ![![0, 1, 1], ![0, 0, 0], ![-1, 1, 0]] := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- First column $A_0 g_1 = (0, 0, -1)^T$ of $A_0 G_0$. -/
@[simp, grind =]
theorem col_threeDimExampleA_mul_G_zero (L : Type*) [Field L] :
    (threeDimExampleA L * threeDimExampleG L).col 0 = ![0, 0, -1] := by
  rw [threeDimExampleA_mul_threeDimExampleG]
  ext r; fin_cases r <;> simp

/-- Second column $A_0 g_2 = (1, 0, 1)^T$ of $A_0 G_0$. -/
@[simp, grind =]
theorem col_threeDimExampleA_mul_G_one (L : Type*) [Field L] :
    (threeDimExampleA L * threeDimExampleG L).col 1 = ![1, 0, 1] := by
  rw [threeDimExampleA_mul_threeDimExampleG]
  ext r; fin_cases r <;> simp

/-- Third column $A_0 g_3 = (1, 0, 0)^T$ of $A_0 G_0$. -/
@[simp, grind =]
theorem col_threeDimExampleA_mul_G_two (L : Type*) [Field L] :
    (threeDimExampleA L * threeDimExampleG L).col 2 = ![1, 0, 0] := by
  rw [threeDimExampleA_mul_threeDimExampleG]
  ext r; fin_cases r <;> simp

/-- Explicit matrix formula for $B_1 = A_0^2 G_0$ in the three-dimensional example. -/
theorem threeDimExampleA_sq_mul_threeDimExampleG (L : Type*) [Field L] :
    threeDimExampleA L ^ 2 * threeDimExampleG L =
      Matrix.of ![![0, 0, 0], ![-1, 1, 0], ![0, -1, -1]] := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]

/-- First column $A_0^2 g_1 = (0, -1, 0)^T$ of $A_0^2 G_0$. -/
@[simp, grind =]
theorem col_threeDimExampleA_sq_mul_G_zero (L : Type*) [Field L] :
    (threeDimExampleA L ^ 2 * threeDimExampleG L).col 0 = ![0, -1, 0] := by
  rw [threeDimExampleA_sq_mul_threeDimExampleG]
  ext r; fin_cases r <;> simp

/-- Second column $A_0^2 g_2 = (0, 1, -1)^T$ of $A_0^2 G_0$. -/
@[simp, grind =]
theorem col_threeDimExampleA_sq_mul_G_one (L : Type*) [Field L] :
    (threeDimExampleA L ^ 2 * threeDimExampleG L).col 1 = ![0, 1, -1] := by
  rw [threeDimExampleA_sq_mul_threeDimExampleG]
  ext r; fin_cases r <;> simp

/-- Third column $A_0^2 g_3 = (0, 0, -1)^T$ of $A_0^2 G_0$. -/
@[simp, grind =]
theorem col_threeDimExampleA_sq_mul_G_two (L : Type*) [Field L] :
    (threeDimExampleA L ^ 2 * threeDimExampleG L).col 2 = ![0, 0, -1] := by
  rw [threeDimExampleA_sq_mul_threeDimExampleG]
  ext r; fin_cases r <;> simp

/-- Action of `Matrix.threeDimExampleA` on a vector `v : Fin 3 → L`. -/
@[simp, grind =]
theorem threeDimExampleA_mulVec (L : Type*) [Field L] (v : Fin 3 → L) :
    threeDimExampleA L *ᵥ v = ![v 1, v 2, -v 0 + v 1] := by
  ext r
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_comm]

/-- Action of `Matrix.threeDimExampleG` on a vector `v : Fin 3 → L`. -/
@[simp, grind =]
theorem threeDimExampleG_mulVec (L : Type*) [Field L] (v : Fin 3 → L) :
    threeDimExampleG L *ᵥ v = ![v 0 + v 2, v 1 + v 2, 0] := by
  ext r
  fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Slot `0` reachability block $B_1 = A_0^2 G_0$ for the three-dimensional example. -/
@[simp, grind =]
theorem reachabilitySlotBlock_threeDimExample_zero (L : Type*) [Field L] :
    reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3 0 =
      Matrix.of ![![0, 0, 0], ![-1, 1, 0], ![0, -1, -1]] := by
  rw [reachabilitySlotBlock_def]
  exact threeDimExampleA_sq_mul_threeDimExampleG L

/-- Slot `1` reachability block $B_2 = A_0 G_0$ for the three-dimensional example. -/
@[simp, grind =]
theorem reachabilitySlotBlock_threeDimExample_one (L : Type*) [Field L] :
    reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3 1 =
      Matrix.of ![![0, 1, 1], ![0, 0, 0], ![-1, 1, 0]] := by
  rw [reachabilitySlotBlock_def]
  simpa using threeDimExampleA_mul_threeDimExampleG L

/-- Slot `2` reachability block $B_3 = G_0$ for the three-dimensional example. -/
@[simp, grind =]
theorem reachabilitySlotBlock_threeDimExample_two (L : Type*) [Field L] :
    reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3 2 = threeDimExampleG L :=
  reachabilitySlotBlock_last (threeDimExampleA L) (threeDimExampleG L) 2

private lemma tailColSpace_threeDimExample_one_eq_top (L : Type*) [Field L] :
    tailColSpace (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3) 1 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = v 0 • (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3 2).col 0 +
      v 1 • (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3 2).col 1 +
      (-v 2) • (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3 1).col 0 := by
    ext r
    fin_cases r <;> simp
  rw [hv]
  exact add_mem
    (add_mem
      (Submodule.smul_mem _ _ (col_mem_tailColSpace (j := 2) (i := 0) (by decide)))
      (Submodule.smul_mem _ _ (col_mem_tailColSpace (j := 2) (i := 1) (by decide))))
    (Submodule.smul_mem _ _ (col_mem_tailColSpace (j := 1) (i := 0) (by decide)))

private lemma tailColSpace_threeDimExample_two_eq (L : Type*) [Field L] :
    tailColSpace (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3) 2 =
      Submodule.span L {![1, 0, 0], ![0, 1, 0]} := by
  refine le_antisymm ?_ ?_
  · rw [tailColSpace_def, Submodule.span_le]
    rintro v ⟨j, i, hj, rfl⟩
    have hj2 : j = 2 := by fin_cases j <;> simp_all
    subst hj2
    fin_cases i
    · simpa using Submodule.subset_span (Set.mem_insert _ _)
    · simpa using Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · have h2 : (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3 2).col
          ((fun i : Fin 3 ↦ i) ⟨2, by decide⟩) =
          (![1, 0, 0] : Fin 3 → L) + ![0, 1, 0] := by
        ext r; fin_cases r <;> simp
      rw [h2]
      exact add_mem (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · simpa using
        col_mem_tailColSpace
          (B := reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3)
          (k := 2) (j := 2) (i := 0) (by decide)
    · simpa using
        col_mem_tailColSpace
          (B := reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3)
          (k := 2) (j := 2) (i := 1) (by decide)

/-- Tail rank profile $(w_1, w_2, w_3) = (3, 3, 2)$ for the three-dimensional example over
horizon $N = 3$. -/
@[simp, grind =]
theorem tailRankProfile_threeDimExample (L : Type*) [Field L] :
    tailRankProfile (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3) =
      ![3, 3, 2] := by
  ext k
  have hk1 : tailRankProfile (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3) 1 =
      3 := by
    rw [tailRankProfile_eq_finrank_tailColSpace]
    have hc1 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
    rw [hc1, tailColSpace_threeDimExample_one_eq_top, finrank_top, Module.finrank_fin_fun]
  have hk0 : tailRankProfile (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3) 0 =
      3 := by
    apply le_antisymm (tailRankProfile_le_dim _ 0)
    calc 3
        = tailRankProfile (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3) 1 :=
            hk1.symm
      _ ≤ tailRankProfile (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3) 0 :=
            tailRankProfile_antitone _ (by decide)
  have hk2 : tailRankProfile (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3) 2 =
      2 := by
    rw [tailRankProfile_eq_finrank_tailColSpace]
    have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
    rw [hc2, tailColSpace_threeDimExample_two_eq]
    have hli : LinearIndependent L (![(![1, 0, 0] : Fin 3 → L), ![0, 1, 0]]) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg 0
      have h1 := congrFun hg 1
      fin_cases i <;> simp_all
    have hrange : Set.range (![(![1, 0, 0] : Fin 3 → L), ![0, 1, 0]]) =
        {![1, 0, 0], ![0, 1, 0]} := by
      ext v
      simp [or_comm]
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  fin_cases k
  · exact hk0
  · exact hk1
  · exact hk2

/-- The three-dimensional example is fully reachable over horizon $N = 3$. -/
@[simp, grind =]
theorem rank_blockConcat_threeDimExample (L : Type*) [Field L] :
    (blockConcat (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3)).rank = 3 := by
  rw [← tailRankProfile_zero, tailRankProfile_threeDimExample]
  rfl

/-- Block-quota profile $(r_1, r_2, r_3) = (0, 1, 2)$ for the three-dimensional example over
horizon $N = 3$. -/
@[simp, grind =]
theorem blockQuota_threeDimExample (L : Type*) [Field L] :
    blockQuota (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3) =
      ![0, 1, 2] := by
  ext k
  rw [blockQuota_def]
  fin_cases k
  · have hs0 : (0 : Fin 3).succ = (1 : Fin 3).castSucc := rfl
    change tailRankExt (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3)
        (0 : Fin 3).castSucc -
      tailRankExt (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3)
        (0 : Fin 3).succ = 0
    rw [hs0, tailRankExt_castSucc, tailRankExt_castSucc, tailRankProfile_threeDimExample]
    simp
  · have hs1 : (1 : Fin 3).succ = (2 : Fin 3).castSucc := rfl
    change tailRankExt (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3)
        (1 : Fin 3).castSucc -
      tailRankExt (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3)
        (1 : Fin 3).succ = 1
    rw [hs1, tailRankExt_castSucc, tailRankExt_castSucc, tailRankProfile_threeDimExample]
    simp
  · change tailRankExt (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3)
        (Fin.last 2).castSucc -
      tailRankExt (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3)
        (Fin.last 2).succ = 2
    rw [Fin.succ_last, tailRankExt_last, tailRankExt_castSucc, tailRankProfile_threeDimExample]
    simp

/-- Trimming level $k_0 = 1$ (1-based $k_0 = 2$) for the three-dimensional example over
horizon $N = 3$. -/
@[simp, grind =]
theorem trimLevel_threeDimExample (L : Type*) [Field L] :
    trimLevel (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3) = 1 := by
  apply le_antisymm
  · by_contra hgt
    have hge : (2 : Fin 3) ≤ trimLevel
        (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3) := by
      have hlt : 1 < (trimLevel
          (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3)).val :=
        lt_of_not_ge hgt
      exact hlt
    have hprof := le_trimLevel_iff_tailRankProfile_eq_rank.mp hge
    rw [tailRankProfile_threeDimExample, rank_blockConcat_threeDimExample] at hprof
    simp at hprof
  · rw [le_trimLevel_iff_tailRankProfile_eq_rank, tailRankProfile_threeDimExample,
      rank_blockConcat_threeDimExample]
    simp

/-- Good single-use schedule $\tau_{\mathrm{good}} = (3, 2, 3)$ (0-based `![2, 1, 2]`) for the
three-dimensional example. -/
def threeDimScheduleGood : Fin 3 → Fin 3 :=
  ![2, 1, 2]

/-- Definitional characterization of `Matrix.threeDimScheduleGood`. -/
theorem threeDimScheduleGood_def :
    threeDimScheduleGood = ![2, 1, 2] :=
  rfl

/-- Pointwise evaluation of `Matrix.threeDimScheduleGood`. -/
@[simp, grind =]
theorem threeDimScheduleGood_apply (i : Fin 3) :
    threeDimScheduleGood i = (![2, 1, 2] : Fin 3 → Fin 3) i :=
  rfl

/-- Bad single-use schedule $\tau_{\mathrm{bad}} = (1, 2, 3)$ (0-based `![0, 1, 2]`) for the
three-dimensional example. -/
def threeDimScheduleBad : Fin 3 → Fin 3 :=
  ![0, 1, 2]

/-- Definitional characterization of `Matrix.threeDimScheduleBad`. -/
theorem threeDimScheduleBad_def :
    threeDimScheduleBad = ![0, 1, 2] :=
  rfl

/-- Pointwise evaluation of `Matrix.threeDimScheduleBad`. -/
@[simp, grind =]
theorem threeDimScheduleBad_apply (i : Fin 3) :
    threeDimScheduleBad i = (![0, 1, 2] : Fin 3 → Fin 3) i :=
  rfl

/-- The schedule `Matrix.threeDimScheduleGood` is terminally controllable for the three-dimensional
example. -/
theorem isTerminallyControllable_threeDimScheduleGood (L : Type*) [Field L] :
    IsTerminallyControllable (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleGood := by
  rw [isTerminallyControllable_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : scheduleDirections (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleGood 0 =
      ![1, 0, 0] := by
    ext r; fin_cases r <;> simp
  have h1 : scheduleDirections (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleGood 1 =
      ![1, 0, 1] := by
    ext r; fin_cases r <;> simp
  have h2 : scheduleDirections (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleGood 2 =
      ![1, 1, 0] := by
    ext r; fin_cases r <;> simp
  rw [Fin.sum_univ_three, h0, h1, h2] at hc
  have e0 : c 0 + c 1 + c 2 = 0 := by simpa using congrFun hc 0
  have e1 : c 2 = 0 := by simpa using congrFun hc 1
  have e2 : c 1 = 0 := by simpa using congrFun hc 2
  have hc0 : c 0 = 0 := by
    rw [e2, e1, add_zero, add_zero] at e0
    exact e0
  fin_cases i
  · exact hc0
  · exact e2
  · exact e1

/-- The schedule `Matrix.threeDimScheduleGood` is reachability-profile preserving for the
three-dimensional example. -/
theorem isReachabilityProfilePreserving_threeDimScheduleGood (L : Type*) [Field L] :
    IsReachabilityProfilePreserving (threeDimExampleA L) (threeDimExampleG L)
      threeDimScheduleGood := by
  refine isReachabilityProfilePreserving_of_terminallyControllable_and_quota
    (isTerminallyControllable_threeDimScheduleGood L) fun k ↦ ?_
  rw [blockQuota_threeDimExample]
  fin_cases k <;> decide

/-- The schedule `Matrix.threeDimScheduleBad` is terminally controllable for the three-dimensional
example. -/
theorem isTerminallyControllable_threeDimScheduleBad (L : Type*) [Field L] :
    IsTerminallyControllable (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleBad := by
  rw [isTerminallyControllable_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : scheduleDirections (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleBad 0 =
      ![0, -1, 0] := by
    rw [scheduleDirections_eq_repCol, repCol_def, threeDimScheduleBad_def]
    ext r; fin_cases r <;> simp
  have h1 : scheduleDirections (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleBad 1 =
      ![1, 0, 1] := by
    ext r; fin_cases r <;> simp
  have h2 : scheduleDirections (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleBad 2 =
      ![1, 1, 0] := by
    ext r; fin_cases r <;> simp
  rw [Fin.sum_univ_three, h0, h1, h2] at hc
  have e0 : c 1 + c 2 = 0 := by simpa using congrFun hc 0
  have e1 : -c 0 + c 2 = 0 := by simpa using congrFun hc 1
  have e2 : c 1 = 0 := by simpa using congrFun hc 2
  have hc2 : c 2 = 0 := by
    rw [e2, zero_add] at e0
    exact e0
  have hc0 : c 0 = 0 := by
    rw [hc2, add_zero, neg_eq_zero] at e1
    exact e1
  fin_cases i
  · exact hc0
  · exact e2
  · exact hc2

/-- The selected tail-rank profile of `Matrix.threeDimScheduleBad` is `(3, 2, 1)` rather than
`(3, 3, 2)`. -/
theorem selectedTailRankProfile_threeDimScheduleBad (L : Type*) [Field L] :
    (fun k : Fin 3 ↦
      Module.finrank L (Submodule.span L
        (scheduleDirections (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleBad ''
          { i : Fin 3 | k ≤ threeDimScheduleBad i }))) = ![3, 2, 1] := by
  have hrep : IsRepBasis (reachabilitySlotBlock (threeDimExampleA L) (threeDimExampleG L) 3)
      threeDimScheduleBad :=
    isTerminallyControllable_iff_isRepBasis.mp (isTerminallyControllable_threeDimScheduleBad L)
  ext k
  have hfin : Module.finrank L (Submodule.span L
      (scheduleDirections (threeDimExampleA L) (threeDimExampleG L) threeDimScheduleBad ''
        { i : Fin 3 | k ≤ threeDimScheduleBad i })) =
      (Finset.univ.filter fun i : Fin 3 ↦ k ≤ threeDimScheduleBad i).card := by
    rw [scheduleDirections_eq_repCol, ← repTailSet_def,
      finrank_span_repTailSet_of_isRepBasis hrep k]
  rw [hfin]
  fin_cases k <;> decide

/-- The block-count vector of `Matrix.threeDimScheduleBad` is `(1, 1, 1)` rather than
`(0, 1, 2)`. -/
theorem blockCount_threeDimScheduleBad :
    (fun k : Fin 3 ↦ (Finset.univ.filter fun i : Fin 3 ↦ threeDimScheduleBad i = k).card) =
      ![1, 1, 1] := by
  ext k
  fin_cases k <;> decide

/-- The schedule `Matrix.threeDimScheduleBad` is not reachability-profile preserving for the
three-dimensional example. -/
theorem not_isReachabilityProfilePreserving_threeDimScheduleBad (L : Type*) [Field L] :
    ¬ IsReachabilityProfilePreserving (threeDimExampleA L) (threeDimExampleG L)
      threeDimScheduleBad := by
  intro h
  have hq := (isReachabilityProfilePreserving_iff_terminallyControllable_and_quota
    (rank_blockConcat_threeDimExample L) threeDimScheduleBad).mp h |>.2 0
  have hc : (Finset.univ.filter fun i : Fin 3 ↦ threeDimScheduleBad i = 0).card = 1 :=
    congrFun blockCount_threeDimScheduleBad 0
  rw [blockQuota_threeDimExample, hc] at hq
  simp at hq

end ThreeDimExample

end Papers.arxiv_2610_03353
