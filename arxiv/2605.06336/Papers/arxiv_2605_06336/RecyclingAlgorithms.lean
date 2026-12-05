module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toluwani Okunola, Mirjeta Pasha, Misha E.
   Kilmer, James G. Nagy, Eric de Sturler, "Nonlinear RMM-GKS for Large-Scale Dynamic and
   Streaming Inverse Problems with Uncertain Forward Operators", arXiv:2605.06336,
   https://arxiv.org/abs/2605.06336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06336.KrylovRecycling

/-!
# Concrete Enlarge, Recycled MM-GKS (RMM-GKS), and Streaming `s-RMM-GKS` Algorithms

Concrete recursive trajectories, cycle-level monotone objective descent guarantees, prefix
congruence properties, and non-degenerate `Fin 3` witnesses for the `Enlarge`, `RMM-GKS`, and
streaming `s-RMM-GKS` algorithms from Okunola, Pasha, Kilmer, Nagy, and de Sturler, *Nonlinear
RMM-GKS for Large-Scale Dynamic and Streaming Inverse Problems with Uncertain Forward Operators*
(`arXiv:2605.06336`, Sections 3.3, 3.4, and Appendix B).

## Main declarations

- `Papers.«arxiv-2605.06336».enlargeRun` (`enlargeRun_zero`, `enlargeRun_succ`,
  `enlargeRun_mem_colSubspace`, `colSubspace_enlargeRun_mono`, `isOrthonormalCols_enlargeRun`),
  `Papers.«arxiv-2605.06336».isEnlargeTrajectory_enlargeRun`, and
  `Papers.«arxiv-2605.06336».enlargeRun_monotone_antitone`.
- `Papers.«arxiv-2605.06336».rmmgksCycle`,
  `Papers.«arxiv-2605.06336».rmmgksRunSeq` (`rmmgksRunSeq_zero`, `rmmgksRunSeq_succ`,
  `rmmgksRunSeq_mem_colSubspace`),
  `Papers.«arxiv-2605.06336».rmmgksRunSeq_congr`,
  `Papers.«arxiv-2605.06336».rmmgksRunSeq_isEnlargeTrajectory`,
  `Papers.«arxiv-2605.06336».rmmgksRun` (`rmmgksRun_def`, `rmmgksRun_zero`, `rmmgksRun_succ`), and
  `Papers.«arxiv-2605.06336».rmmgks_monotone`.
- `Papers.«arxiv-2605.06336».rmmgksCompressedOut` (`rmmgksCompressedOut_zero`,
  `rmmgksCompressedOut_succ`, `rmmgksCompressedOut_fst`, `rmmgksCompressedOut_mem_colSubspace`),
  `Papers.«arxiv-2605.06336».sRmmgksRunAux`,
  `Papers.«arxiv-2605.06336».sRmmgksRun` (`sRmmgksRun_zero`, `sRmmgksRun_succ`),
  `Papers.«arxiv-2605.06336».sRmmgksBlockCycle`
  (`sRmmgksBlockCycle_zero`, `sRmmgksBlockCycle_last`),
  `Papers.«arxiv-2605.06336».sRmmgksRun_congr`, and
  `Papers.«arxiv-2605.06336».sRmmgks_block_monotone`.
- `Papers.«arxiv-2605.06336».finThreeKrylovRecycling_witness` and
  `Papers.«arxiv-2605.06336».finThreeEnlargeAndRmmgks_witness`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2605.06336`):
- Appendix B (`\label{sec:supp_mmgks}`, `\label{alg:enlarge}`): `enlargeRun`,
  `isEnlargeTrajectory_enlargeRun`, `enlargeRun_monotone_antitone`.
- Section 3.3 (`\label{sec:rmmgks}`, `\label{alg:rmmgks}`): `rmmgksCycle`, `rmmgksRunSeq`,
  `rmmgksRunSeq_congr`, `rmmgksRunSeq_isEnlargeTrajectory`, `rmmgksRun`, `rmmgks_monotone`.
- Section 3.4 (`\label{sec:srmmgks}`, `\label{alg:s_rmmgks}`): `rmmgksCompressedOut`,
  `sRmmgksRunAux`, `sRmmgksRun`, `sRmmgksBlockCycle`, `sRmmgksRun_congr`,
  `sRmmgks_block_monotone`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_06336

section AlgorithmicMonotonicity
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

private lemma toEuclideanLin_mul_apply {m n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

section EnlargeRunSection
variable {m n d l : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m))

section ExplicitParams
variable (eps lam : ℝ) (V₀ : Matrix (Fin n) (Fin l) ℝ) (u₀ : EuclideanSpace ℝ (Fin n))

/-- Concrete $k$-step `Enlarge` recursion (`alg:enlarge`) producing iterate $u_k$ and expanded
basis $V_k \in \mathbb{R}^{n \times (l + k)}$. -/
noncomputable def enlargeRun :
    (k : ℕ) → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin (l + k)) ℝ
  | 0 => (u₀, V₀)
  | k + 1 =>
    let st := enlargeRun k
    (enlargeStepIterate H Ψ b eps lam st.1 st.2, enlargeStepBasis H Ψ b eps lam st.1 st.2)
@[simp, grind =] theorem enlargeRun_zero : enlargeRun H Ψ b eps lam V₀ u₀ 0 = (u₀, V₀) := rfl
theorem enlargeRun_succ (k : ℕ) :
    enlargeRun H Ψ b eps lam V₀ u₀ (k + 1) =
      let st := enlargeRun H Ψ b eps lam V₀ u₀ k
      (enlargeStepIterate H Ψ b eps lam st.1 st.2, enlargeStepBasis H Ψ b eps lam st.1 st.2) := rfl

/-- Every iterate of `enlargeRun` lies in the column subspace of its paired basis. -/
theorem enlargeRun_mem_colSubspace (hu₀ : u₀ ∈ colSubspace V₀) (k : ℕ) :
    (enlargeRun H Ψ b eps lam V₀ u₀ k).1 ∈ colSubspace (enlargeRun H Ψ b eps lam V₀ u₀ k).2 := by
  cases k with
  | zero => exact hu₀
  | succ _ => exact enlargeStepIterate_mem_colSubspace_enlargeStepBasis H Ψ b eps lam _ _

/-- The column subspaces of `enlargeRun` are nested (monotone in step count). -/
theorem colSubspace_enlargeRun_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    colSubspace (enlargeRun H Ψ b eps lam V₀ u₀ k₁).2 ≤
      colSubspace (enlargeRun H Ψ b eps lam V₀ u₀ k₂).2 :=
  monotone_nat_of_le_succ
    (fun k ↦ colSubspace_le_expandBasisWithResidual (enlargeRun H Ψ b eps lam V₀ u₀ k).2 _) hk

/-- Orthonormality preservation across `s` steps of `enlargeRun` when each orthogonalized residual
is nonzero. -/
theorem isOrthonormalCols_enlargeRun (s : ℕ) (hV₀ : V₀.IsOrthonormalCols)
    (hres : ∀ j < s, orthResidual (enlargeRun H Ψ b eps lam V₀ u₀ j).2
      (enlargeStepResidual H Ψ b eps lam (enlargeRun H Ψ b eps lam V₀ u₀ j).1
        (enlargeRun H Ψ b eps lam V₀ u₀ j).2) ≠ 0) :
    (enlargeRun H Ψ b eps lam V₀ u₀ s).2.IsOrthonormalCols := by
  induction s with
  | zero => exact hV₀
  | succ k ih =>
    exact isOrthonormalCols_expandBasisWithResidual
      (ih fun j hj ↦ hres j (Nat.lt_succ_of_lt hj)) (hres k (Nat.lt_succ_self k))
end ExplicitParams

/-- Every concrete `enlargeRun` produces an `IsEnlargeTrajectory`. -/
theorem isEnlargeTrajectory_enlargeRun (eps : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (V₀ : Matrix (Fin n) (Fin l) ℝ) (u₀ : EuclideanSpace ℝ (Fin n)) (hu₀ : u₀ ∈ colSubspace V₀)
    (s : ℕ) :
    IsEnlargeTrajectory H Ψ b eps lam (colSubspace V₀) s u₀
      (enlargeRun H Ψ b eps lam V₀ u₀ s).1 :=
  ⟨hu₀, fun j ↦ (enlargeRun H Ψ b eps lam V₀ u₀ j.1).1,
    fun k ↦ colSubspace (enlargeRun H Ψ b eps lam V₀ u₀ k.1).2, rfl, rfl, fun _ ↦ le_rfl,
    fun k ↦ isMmGksSubspaceStep_enlargeStepIterate H Ψ b eps hlam
      (enlargeRun_mem_colSubspace H Ψ b eps lam V₀ u₀ hu₀ k.1)⟩

/-- Monotone objective decrease along a concrete `enlargeRun`. -/
theorem enlargeRun_monotone_antitone {eps lam : ℝ} (heps : eps ≠ 0) (hlam : 0 ≤ lam)
    (V₀ : Matrix (Fin n) (Fin l) ℝ) (u₀ : EuclideanSpace ℝ (Fin n)) (hu₀ : u₀ ∈ colSubspace V₀) :
    Antitone (fun k ↦ linearObjective H Ψ b eps lam (enlargeRun H Ψ b eps lam V₀ u₀ k).1) :=
  mmgks_monotone_antitone H Ψ b heps hlam
    (fun k ↦ colSubspace (enlargeRun H Ψ b eps lam V₀ u₀ k).2)
    (fun k ↦ (enlargeRun H Ψ b eps lam V₀ u₀ k).1)
    (fun k ↦ isMmGksSubspaceStep_enlargeStepIterate H Ψ b eps hlam
      (enlargeRun_mem_colSubspace H Ψ b eps lam V₀ u₀ hu₀ k))
end EnlargeRunSection

section RmmgksConcrete
variable {m n d r : ℕ}

/-- Single concrete RMM-GKS cycle (`alg:rmmgks`): $s$-step `enlargeRun`, truncated-SVD compression
to $r + 1$ columns via `rightSingularCols` and `compressStep`, and residual basis expansion to
$r + 2$ columns. Returns `(u_next, V_kmin, V_next)`. -/
noncomputable def rmmgksCycle (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ) (s : ℕ) (u : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin (r + 2)) ℝ) :
    EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin (r + 1)) ℝ × Matrix (Fin n) (Fin (r + 2)) ℝ :=
  let en := enlargeRun H Ψ b eps lam V u s
  let W := rightSingularCols (by omega : r ≤ r + 2 + s)
    (enlargeSubproblemMatrix H Ψ eps lam en.1 en.2)
  let V_kmin := compressStep en.2 W en.1
  let rNext := linearObjectiveGrad H Ψ b eps lam en.1
  (en.1, V_kmin, expandBasisWithResidual V_kmin rNext)
theorem rmmgksCycle_def (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ) (s : ℕ) (u : EuclideanSpace ℝ (Fin n))
    (V : Matrix (Fin n) (Fin (r + 2)) ℝ) :
    rmmgksCycle H Ψ b eps lam s u V =
      let en := enlargeRun H Ψ b eps lam V u s
      let W := rightSingularCols (by omega : r ≤ r + 2 + s)
        (enlargeSubproblemMatrix H Ψ eps lam en.1 en.2)
      let V_kmin := compressStep en.2 W en.1
      let rNext := linearObjectiveGrad H Ψ b eps lam en.1
      (en.1, V_kmin, expandBasisWithResidual V_kmin rNext) := rfl

section RmmgksSeq
variable (H_seq : ℕ → Matrix (Fin m) (Fin n) ℝ) (Ψ_seq : ℕ → Matrix (Fin d) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ) (s : ℕ → ℕ)
  (u₀ : EuclideanSpace ℝ (Fin n)) (V₀ : Matrix (Fin n) (Fin (r + 2)) ℝ)

/-- Concrete RMM-GKS outer cycle sequence with cycle-varying operators `(H_seq i, Ψ_seq i)`. -/
noncomputable def rmmgksRunSeq :
    ℕ → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin (r + 2)) ℝ
  | 0 => (u₀, V₀)
  | i + 1 =>
    let st := rmmgksRunSeq i
    let cyc := rmmgksCycle (H_seq i) (Ψ_seq i) b eps lam (s i) st.1 st.2
    (cyc.1, cyc.2.2)
@[simp, grind =] theorem rmmgksRunSeq_zero :
    rmmgksRunSeq H_seq Ψ_seq b eps lam s u₀ V₀ 0 = (u₀, V₀) := rfl
theorem rmmgksRunSeq_succ (i : ℕ) :
    rmmgksRunSeq H_seq Ψ_seq b eps lam s u₀ V₀ (i + 1) =
      let st := rmmgksRunSeq H_seq Ψ_seq b eps lam s u₀ V₀ i
      let cyc := rmmgksCycle (H_seq i) (Ψ_seq i) b eps lam (s i) st.1 st.2
      (cyc.1, cyc.2.2) := rfl

/-- Basis membership invariant of `rmmgksRunSeq`. -/
theorem rmmgksRunSeq_mem_colSubspace (hu₀ : u₀ ∈ colSubspace V₀) (i : ℕ) :
    (rmmgksRunSeq H_seq Ψ_seq b eps lam s u₀ V₀ i).1 ∈
      colSubspace (rmmgksRunSeq H_seq Ψ_seq b eps lam s u₀ V₀ i).2 := by
  cases i with
  | zero => exact hu₀
  | succ _ =>
    exact colSubspace_le_expandBasisWithResidual _ _ (compressStep_mem_colSubspace _ _ _).2
end RmmgksSeq

/-- Prefix congruence for `rmmgksRunSeq`: agreeing operators on cycles `j < i` yield identical
states at cycle `i`. -/
theorem rmmgksRunSeq_congr {H_seq₁ H_seq₂ : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {Ψ_seq₁ Ψ_seq₂ : ℕ → Matrix (Fin d) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ)
    (s : ℕ → ℕ) (u₀ : EuclideanSpace ℝ (Fin n)) (V₀ : Matrix (Fin n) (Fin (r + 2)) ℝ) {i : ℕ}
    (hH : ∀ j < i, H_seq₁ j = H_seq₂ j) (hΨ : ∀ j < i, Ψ_seq₁ j = Ψ_seq₂ j) :
    rmmgksRunSeq H_seq₁ Ψ_seq₁ b eps lam s u₀ V₀ i =
      rmmgksRunSeq H_seq₂ Ψ_seq₂ b eps lam s u₀ V₀ i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    simp only [rmmgksRunSeq_succ]
    rw [ih (fun j hj ↦ hH j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hΨ j (Nat.lt_succ_of_lt hj)),
      hH k (Nat.lt_succ_self k), hΨ k (Nat.lt_succ_self k)]

/-- Every cycle of `rmmgksRunSeq` produces an `IsEnlargeTrajectory` for `(H_seq i, Ψ_seq i)`. -/
theorem rmmgksRunSeq_isEnlargeTrajectory (H_seq : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (Ψ_seq : ℕ → Matrix (Fin d) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (eps : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (s : ℕ → ℕ) (u₀ : EuclideanSpace ℝ (Fin n))
    (V₀ : Matrix (Fin n) (Fin (r + 2)) ℝ) (hu₀ : u₀ ∈ colSubspace V₀) (i : ℕ) :
    IsEnlargeTrajectory (H_seq i) (Ψ_seq i) b eps lam
      (colSubspace (rmmgksRunSeq H_seq Ψ_seq b eps lam s u₀ V₀ i).2) (s i)
      (rmmgksRunSeq H_seq Ψ_seq b eps lam s u₀ V₀ i).1
      (rmmgksRunSeq H_seq Ψ_seq b eps lam s u₀ V₀ (i + 1)).1 :=
  isEnlargeTrajectory_enlargeRun (H_seq i) (Ψ_seq i) b eps hlam _ _
    (rmmgksRunSeq_mem_colSubspace H_seq Ψ_seq b eps lam s u₀ V₀ hu₀ i) (s i)

section RmmgksStationary
variable (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ) (s : ℕ → ℕ)
  (u₀ : EuclideanSpace ℝ (Fin n)) (V₀ : Matrix (Fin n) (Fin (r + 2)) ℝ)

/-- Concrete stationary RMM-GKS trajectory (`alg:rmmgks`) with constant operators `(H, Ψ)`. -/
noncomputable def rmmgksRun : ℕ → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin (r + 2)) ℝ :=
  rmmgksRunSeq (fun _ ↦ H) (fun _ ↦ Ψ) b eps lam s u₀ V₀
theorem rmmgksRun_def :
    rmmgksRun H Ψ b eps lam s u₀ V₀ = rmmgksRunSeq (fun _ ↦ H) (fun _ ↦ Ψ) b eps lam s u₀ V₀ := rfl
@[simp, grind =] theorem rmmgksRun_zero : rmmgksRun H Ψ b eps lam s u₀ V₀ 0 = (u₀, V₀) := rfl
theorem rmmgksRun_succ (i : ℕ) :
    rmmgksRun H Ψ b eps lam s u₀ V₀ (i + 1) =
      let st := rmmgksRun H Ψ b eps lam s u₀ V₀ i
      let cyc := rmmgksCycle H Ψ b eps lam (s i) st.1 st.2
      (cyc.1, cyc.2.2) := rfl
end RmmgksStationary

/-- **Monotone objective decrease of RMM-GKS across enlarge–compress cycles.** -/
theorem rmmgks_monotone
    (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {eps lam : ℝ} (heps : eps ≠ 0) (hlam : 0 ≤ lam)
    (s : ℕ → ℕ) (u₀ : EuclideanSpace ℝ (Fin n)) (V₀ : Matrix (Fin n) (Fin (r + 2)) ℝ)
    (hu₀ : u₀ ∈ colSubspace V₀) :
    let traj := rmmgksRun H Ψ b eps lam s u₀ V₀
    (∀ i, (traj i).1 ∈ colSubspace (traj i).2) ∧
      (∀ i, IsEnlargeTrajectory H Ψ b eps lam (colSubspace (traj i).2) (s i)
        (traj i).1 (traj (i + 1)).1) ∧
      Antitone (fun i ↦ linearObjective H Ψ b eps lam (traj i).1) := by
  intro traj
  have hmem : ∀ i, (traj i).1 ∈ colSubspace (traj i).2 :=
    rmmgksRunSeq_mem_colSubspace (fun _ ↦ H) (fun _ ↦ Ψ) b eps lam s u₀ V₀ hu₀
  have henl : ∀ i, IsEnlargeTrajectory H Ψ b eps lam (colSubspace (traj i).2) (s i)
      (traj i).1 (traj (i + 1)).1 :=
    rmmgksRunSeq_isEnlargeTrajectory (fun _ ↦ H) (fun _ ↦ Ψ) b eps hlam s u₀ V₀ hu₀
  exact ⟨hmem, henl, antitone_nat_of_succ_le fun i ↦
    linearObjective_le_of_isEnlargeTrajectory heps hlam (henl i)⟩

section CompressedOut
variable (H : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m)) (eps lam : ℝ) (s : ℕ → ℕ)
  (u₀ : EuclideanSpace ℝ (Fin n)) (V₀ : Matrix (Fin n) (Fin (r + 1)) ℝ)

/-- Compressed $(r + 1)$-column output `(u_out, V_kmin)` after `c` RMM-GKS cycles on a single
streaming block starting from `(u₀, V₀)` with `V₀ ∈ ℝ^{n × (r + 1)}`. -/
noncomputable def rmmgksCompressedOut :
    ℕ → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin (r + 1)) ℝ
  | 0 => (u₀, V₀)
  | k + 1 =>
    let Vinit := expandBasisWithResidual V₀ (linearObjectiveGrad H Ψ b eps lam u₀)
    let st := rmmgksRun H Ψ b eps lam s u₀ Vinit k
    let cyc := rmmgksCycle H Ψ b eps lam (s k) st.1 st.2
    (cyc.1, cyc.2.1)
@[simp, grind =] theorem rmmgksCompressedOut_zero :
    rmmgksCompressedOut H Ψ b eps lam s u₀ V₀ 0 = (u₀, V₀) := rfl
theorem rmmgksCompressedOut_succ (k : ℕ) :
    rmmgksCompressedOut H Ψ b eps lam s u₀ V₀ (k + 1) =
      let Vinit := expandBasisWithResidual V₀ (linearObjectiveGrad H Ψ b eps lam u₀)
      let st := rmmgksRun H Ψ b eps lam s u₀ Vinit k
      let cyc := rmmgksCycle H Ψ b eps lam (s k) st.1 st.2
      (cyc.1, cyc.2.1) := rfl
theorem rmmgksCompressedOut_fst (c : ℕ) :
    (rmmgksCompressedOut H Ψ b eps lam s u₀ V₀ c).1 =
      (rmmgksRun H Ψ b eps lam s u₀
        (expandBasisWithResidual V₀ (linearObjectiveGrad H Ψ b eps lam u₀)) c).1 := by
  cases c <;> rfl
theorem rmmgksCompressedOut_mem_colSubspace (hu₀ : u₀ ∈ colSubspace V₀) (c : ℕ) :
    (rmmgksCompressedOut H Ψ b eps lam s u₀ V₀ c).1 ∈
      colSubspace (rmmgksCompressedOut H Ψ b eps lam s u₀ V₀ c).2 := by
  cases c with
  | zero => exact hu₀
  | succ _ => exact (compressStep_mem_colSubspace _ _ _).2
end CompressedOut
end RmmgksConcrete

section SRmmgksConcrete
variable {N n d r : ℕ} {m : Fin N → ℕ}

section SRmmgksRunDefs
variable (H_block : (j : Fin N) → Matrix (Fin (m j)) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
  (b_block : (j : Fin N) → EuclideanSpace ℝ (Fin (m j))) (eps : ℝ) (lam : Fin N → ℝ)
  (c : Fin N → ℕ) (sCycle : Fin N → ℕ → ℕ) (u₀ : EuclideanSpace ℝ (Fin n))
  (V₀ : Matrix (Fin n) (Fin (r + 1)) ℝ)

/-- Auxiliary recursion for streaming `s-RMM-GKS` (`alg:s_rmmgks`) across blocks `0, ..., N - 1`. -/
noncomputable def sRmmgksRunAux :
    (k : ℕ) → k ≤ N → EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin (r + 1)) ℝ
  | 0, _ => (u₀, V₀)
  | k + 1, hk =>
    let st := sRmmgksRunAux k (Nat.le_of_succ_le hk)
    let j : Fin N := ⟨k, hk⟩
    rmmgksCompressedOut (H_block j) Ψ (b_block j) eps (lam j) (sCycle j) st.1 st.2 (c j)

/-- Concrete streaming `s-RMM-GKS` (`alg:s_rmmgks`) block-boundary trajectory `(u_j, V_j)` for
`j : Fin (N + 1)`, carrying the compressed `(r + 1)`-column basis between blocks. -/
noncomputable def sRmmgksRun (j : Fin (N + 1)) :
    EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin (r + 1)) ℝ :=
  sRmmgksRunAux H_block Ψ b_block eps lam c sCycle u₀ V₀ j.1 (Nat.lt_succ_iff.mp j.isLt)
@[simp, grind =] theorem sRmmgksRun_zero :
    sRmmgksRun H_block Ψ b_block eps lam c sCycle u₀ V₀ 0 = (u₀, V₀) := rfl
theorem sRmmgksRun_succ (j : Fin N) :
    sRmmgksRun H_block Ψ b_block eps lam c sCycle u₀ V₀ (Fin.succ j) =
      let st := sRmmgksRun H_block Ψ b_block eps lam c sCycle u₀ V₀ (Fin.castSucc j)
      rmmgksCompressedOut (H_block j) Ψ (b_block j) eps (lam j) (sCycle j) st.1 st.2 (c j) := rfl

/-- Inner RMM-GKS cycle trajectory on streaming block `j` for `i : Fin (c j + 1)`. -/
noncomputable def sRmmgksBlockCycle (j : Fin N) (i : Fin (c j + 1)) :
    EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin (r + 2)) ℝ :=
  let st := sRmmgksRun H_block Ψ b_block eps lam c sCycle u₀ V₀ (Fin.castSucc j)
  let Vinit :=
    expandBasisWithResidual st.2 (linearObjectiveGrad (H_block j) Ψ (b_block j) eps (lam j) st.1)
  rmmgksRun (H_block j) Ψ (b_block j) eps (lam j) (sCycle j) st.1 Vinit i.1
@[simp, grind =] theorem sRmmgksBlockCycle_zero (j : Fin N) :
    (sRmmgksBlockCycle H_block Ψ b_block eps lam c sCycle u₀ V₀ j 0).1 =
      (sRmmgksRun H_block Ψ b_block eps lam c sCycle u₀ V₀ (Fin.castSucc j)).1 := rfl
@[simp, grind =] theorem sRmmgksBlockCycle_last (j : Fin N) :
    (sRmmgksBlockCycle H_block Ψ b_block eps lam c sCycle u₀ V₀ j (Fin.last (c j))).1 =
      (sRmmgksRun H_block Ψ b_block eps lam c sCycle u₀ V₀ (Fin.succ j)).1 :=
  (rmmgksCompressedOut_fst _ _ _ _ _ _ _ _ _).symm
end SRmmgksRunDefs

/-- Prefix congruence for `sRmmgksRun`: agreeing block operators on `i < j` yield identical
streaming states at block boundary `j`. -/
theorem sRmmgksRun_congr {H_block₁ H_block₂ : (j : Fin N) → Matrix (Fin (m j)) (Fin n) ℝ}
    (Ψ : Matrix (Fin d) (Fin n) ℝ) (b_block : (j : Fin N) → EuclideanSpace ℝ (Fin (m j)))
    (eps : ℝ) (lam : Fin N → ℝ) (c : Fin N → ℕ) (sCycle : Fin N → ℕ → ℕ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (V₀ : Matrix (Fin n) (Fin (r + 1)) ℝ) {j : Fin (N + 1)}
    (hH : ∀ i : Fin N, i.1 < j.1 → H_block₁ i = H_block₂ i) :
    sRmmgksRun H_block₁ Ψ b_block eps lam c sCycle u₀ V₀ j =
      sRmmgksRun H_block₂ Ψ b_block eps lam c sCycle u₀ V₀ j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ k ih =>
    simp only [sRmmgksRun_succ]
    rw [ih (fun i hi ↦ hH i (Nat.lt_succ_of_lt hi)), hH k (Nat.lt_succ_self k.1)]

/-- **Blockwise monotone objective decrease and basis carry-over in streaming `s-RMM-GKS`.** -/
theorem sRmmgks_block_monotone
    (H_block : (j : Fin N) → Matrix (Fin (m j)) (Fin n) ℝ) (Ψ : Matrix (Fin d) (Fin n) ℝ)
    (b_block : (j : Fin N) → EuclideanSpace ℝ (Fin (m j))) {eps : ℝ} (heps : eps ≠ 0)
    {lam : Fin N → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (c : Fin N → ℕ) (sCycle : Fin N → ℕ → ℕ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (V₀ : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (hu₀ : u₀ ∈ colSubspace V₀) :
    let stream := sRmmgksRun H_block Ψ b_block eps lam c sCycle u₀ V₀
    let cycle := sRmmgksBlockCycle H_block Ψ b_block eps lam c sCycle u₀ V₀
    (∀ j : Fin (N + 1), (stream j).1 ∈ colSubspace (stream j).2) ∧
      ∀ j : Fin N,
        (∀ i : Fin (c j),
          IsEnlargeTrajectory (H_block j) Ψ (b_block j) eps (lam j)
            (colSubspace (cycle j (Fin.castSucc i)).2) (sCycle j i.1)
            (cycle j (Fin.castSucc i)).1 (cycle j (Fin.succ i)).1) ∧
        Antitone (fun i : Fin (c j + 1) ↦
          linearObjective (H_block j) Ψ (b_block j) eps (lam j) (cycle j i).1) ∧
        linearObjective (H_block j) Ψ (b_block j) eps (lam j) (stream (Fin.succ j)).1 ≤
          linearObjective (H_block j) Ψ (b_block j) eps (lam j) (stream (Fin.castSucc j)).1 := by
  intro stream cycle
  have hmem : ∀ j : Fin (N + 1), (stream j).1 ∈ colSubspace (stream j).2 := fun j ↦
    Fin.induction hu₀ (fun k ih ↦
      rmmgksCompressedOut_mem_colSubspace _ _ _ _ _ _ _ _ ih (c k)) j
  refine ⟨hmem, fun j ↦ ?_⟩
  let st := stream (Fin.castSucc j)
  let Vinit :=
    expandBasisWithResidual st.2 (linearObjectiveGrad (H_block j) Ψ (b_block j) eps (lam j) st.1)
  have hu_init : st.1 ∈ colSubspace Vinit :=
    colSubspace_le_expandBasisWithResidual _ _ (hmem (Fin.castSucc j))
  have hrmm := rmmgks_monotone (H_block j) Ψ (b_block j) heps (hlam j) (sCycle j) st.1 Vinit hu_init
  have hanti : Antitone (fun i : Fin (c j + 1) ↦
      linearObjective (H_block j) Ψ (b_block j) eps (lam j) (cycle j i).1) :=
    fun _ _ hle ↦ hrmm.2.2 hle
  refine ⟨fun i ↦ hrmm.2.1 i.1, hanti, ?_⟩
  rw [← sRmmgksBlockCycle_zero H_block Ψ b_block eps lam c sCycle u₀ V₀ j,
    ← sRmmgksBlockCycle_last H_block Ψ b_block eps lam c sCycle u₀ V₀ j]
  exact hanti (Fin.zero_le (Fin.last (c j)))
end SRmmgksConcrete
end AlgorithmicMonotonicity

/-! ### 6. Concrete Non-Degenerate `Fin 3` Krylov Projection and Recycling Witness -/

section FinThreeWitness
open scoped Matrix InnerProductSpace RealInnerProductSpace

/-- **Concrete `Fin 3` non-degenerate witness** for QR-reduced stacked least-squares projection,
residual re-orthogonalization and basis expansion, truncated-SVD compression, and strict objective
decrease on $\mathbb{R}^3$. -/
theorem finThreeKrylovRecycling_witness :
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 3 else if i = 1 ∧ j = 1 then 1
      else if i = 2 ∧ j = 0 then 4 else if i = 2 ∧ j = 2 then 1 else 0
    let Ψ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else if j = 1 then -1 else 0) else (if j = 2 then 1 else 0)
    let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let Q_A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 3 / 5 else if i = 1 ∧ j = 1 then 1
      else if i = 2 ∧ j = 0 then 4 / 5 else 0
    let R_A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 5 else if i = 1 ∧ j = 1 then 1 else 0
    let Q_Psi : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R_Psi : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -1) else 0
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 1, 7]
    let u_k : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 0]
    let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let uNext : EuclideanSpace ℝ (Fin 3) := V.toEuclideanLin zStar
    let rNext : EuclideanSpace ℝ (Fin 3) := linearObjectiveGrad H Ψ b 1 4 uNext
    V.IsOrthonormalCols ∧ Q_A.IsOrthonormalCols ∧ Q_Psi.IsOrthonormalCols ∧ W.IsOrthonormalCols ∧
      H * V = Q_A * R_A ∧ majorantWeights Ψ 1 u_k * Ψ * V = Q_Psi * R_Psi ∧
      (reducedStackedMatrix R_A R_Psi 4).IsLeastSquaresSol (reducedStackedRhs Q_A b) zStar ∧
      IsMinOn (fun z ↦ quadraticMajorant H Ψ b 1 4 u_k (V.toEuclideanLin z)) Set.univ zStar ∧
      IsMmGksSubspaceStep H Ψ b 1 4 (colSubspace V) u_k uNext ∧
      orthResidual V rNext ≠ 0 ∧ (expandBasisWithResidual V rNext).IsOrthonormalCols ∧
      rNext ∈ colSubspace (expandBasisWithResidual V rNext) ∧
      orthResidual (compressRetainBasis V W) uNext ≠ 0 ∧
      (compressStep V W uNext).IsOrthonormalCols ∧ uNext ∈ colSubspace (compressStep V W uNext) ∧
      linearObjective H Ψ b 1 4 uNext < linearObjective H Ψ b 1 4 u_k := by
  intro H Ψ V Q_A R_A Q_Psi R_Psi W b u_k zStar uNext rNext
  have hH_mul : ∀ x : Fin 3 → ℝ, H *ᵥ x = ![3 * x 0, x 1, 4 * x 0 + x 2] := fun x ↦ by
    ext i; fin_cases i <;> simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hHt_mul : ∀ y : Fin 3 → ℝ, Hᵀ *ᵥ y = ![3 * y 0 + 4 * y 2, y 1, y 2] := fun y ↦ by
    ext i; fin_cases i <;> simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hV_mul : ∀ x : Fin 2 → ℝ, V *ᵥ x = ![x 0, x 1, 0] := fun x ↦ by
    ext i; fin_cases i <;> simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hVt_mul : ∀ y : Fin 3 → ℝ, Vᵀ *ᵥ y = ![y 0, y 1] := fun y ↦ by
    ext i; fin_cases i <;> simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hV : V.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
  have hQ_A : Q_A.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q_A, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hQ_Psi : Q_Psi.IsOrthonormalCols := Matrix.isOrthonormalCols_one
  have hW : W.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr <| by
    ext i j; fin_cases i; fin_cases j; simp [W, Matrix.mul_apply]
  have hQR_A : H * V = Q_A * R_A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, V, Q_A, R_A, Matrix.mul_apply, Fin.sum_univ_three]
  have hPsi_uk : Ψ *ᵥ u_k.ofLp = 0 := by
    ext i; fin_cases i <;> simp [Ψ, u_k, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hP_uk : majorantWeights Ψ 1 u_k = 1 := by
    rw [majorantWeights_def, hPsi_uk]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hQR_Psi : majorantWeights Ψ 1 u_k * Ψ * V = Q_Psi * R_Psi := by
    rw [hP_uk, Matrix.one_mul, Matrix.one_mul]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Ψ, V, R_Psi, Matrix.mul_apply, Fin.sum_univ_three]
  have hls :
      (reducedStackedMatrix R_A R_Psi 4).IsLeastSquaresSol (reducedStackedRhs Q_A b) zStar := by
    rw [isLeastSquaresSol_reducedStacked_iff_normal_eq Q_A R_A R_Psi b (by norm_num) zStar]; ext i
    fin_cases i <;> simp [R_A, R_Psi, Q_A, b, zStar, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_two]; norm_num
  have hmin := (isMinOn_quadraticMajorant_subspace_iff_isLeastSquaresSol b 1 u_k
    hQ_A hQR_A hQ_Psi hQR_Psi (by norm_num) zStar).mpr hls
  have huk_mem : u_k ∈ colSubspace V := ⟨WithLp.toLp 2 ![2, 2], by
    ext i; rw [Matrix.toLpLin_apply]; dsimp; rw [hV_mul]; fin_cases i <;> simp [u_k]⟩
  have hstep :=
    isMmGksSubspaceStep_of_isLeastSquaresSol b 1 huk_mem hQ_A hQR_A hQ_Psi hQR_Psi (by norm_num) hls
  have huNext_eq : uNext = WithLp.toLp 2 ![1, 1, 0] := by
    ext i; change (V *ᵥ zStar.ofLp) i = (![1, 1, 0] : Fin 3 → ℝ) i
    rw [hV_mul]; fin_cases i <;> simp [zStar]
  have hPsi_uNext : Ψ *ᵥ uNext.ofLp = 0 := by
    rw [huNext_eq]; ext i; fin_cases i <;> simp [Ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrNext_eq : rNext = WithLp.toLp 2 ![0, 0, -3] := by
    ext i; dsimp [rNext]; rw [linearObjectiveGrad_def, hPsi_uNext, Matrix.mulVec_zero,
      Matrix.mulVec_zero, smul_zero, add_zero, huNext_eq]
    change (Hᵀ *ᵥ (H *ᵥ ![1, 1, 0] - b.ofLp)) i = (![0, 0, -3] : Fin 3 → ℝ) i
    rw [hH_mul, hHt_mul]; fin_cases i <;> simp [b] <;> norm_num
  have horth_rNext : orthResidual V rNext ≠ 0 := fun h0 ↦ by
    have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
    rw [orthResidual_def, hrNext_eq] at h2
    simp only [PiLp.sub_apply, Matrix.toLpLin_apply, PiLp.zero_apply] at h2
    change (![0, 0, -3] : Fin 3 → ℝ) 2 - (V *ᵥ (Vᵀ *ᵥ ![0, 0, -3])) 2 = 0 at h2
    rw [hVt_mul, hV_mul] at h2; norm_num at h2
  have horth_uNext : orthResidual (compressRetainBasis V W) uNext ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
    rw [orthResidual_def, compressRetainBasis_def, huNext_eq] at h1
    simp [V, W, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] at h1
  have hcomp := isOrthonormalCols_compressStep hV hW horth_uNext
  have hJuNext : linearObjective H Ψ b 1 4 uNext = 41 / 2 := by
    rw [linearObjective_def, hPsi_uNext, smoothedL1Penalty_def, huNext_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toLpLin_apply, hH_mul, PiLp.sub_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      smoothedAbs_def, Pi.zero_apply]; norm_num [b]
  have hJuk : linearObjective H Ψ b 1 4 u_k = 67 / 2 := by
    rw [linearObjective_def, hPsi_uk, smoothedL1Penalty_def, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toLpLin_apply, u_k, hH_mul, PiLp.sub_apply, Fin.sum_univ_three,
      Fin.sum_univ_two, smoothedAbs_def, Pi.zero_apply]; norm_num [b]
  exact ⟨hV, hQ_A, hQ_Psi, hW, hQR_A, hQR_Psi, hls, hmin, hstep, horth_rNext,
    isOrthonormalCols_expandBasisWithResidual hV horth_rNext,
    mem_colSubspace_expandBasisWithResidual V rNext, horth_uNext, hcomp.1, hcomp.2, by linarith⟩

/-- **Concrete `Fin 3` non-degenerate witness** for `enlargeRun`, `rmmgksRun`, and `sRmmgksRun`,
establishing `IsEnlargeTrajectory` production, basis carry-over, and strict objective descent. -/
theorem finThreeEnlargeAndRmmgks_witness :
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 3 else if i = 1 ∧ j = 1 then 1
      else if i = 2 ∧ j = 0 then 4 else if i = 2 ∧ j = 2 then 1 else 0
    let Ψ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else if j = 1 then -1 else 0) else (if j = 2 then 1 else 0)
    let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 1, 7]
    let u_k : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 0]
    let uNext : EuclideanSpace ℝ (Fin 3) := V.toEuclideanLin (WithLp.toLp 2 ![1, 1])
    let rNext : EuclideanSpace ℝ (Fin 3) := linearObjectiveGrad H Ψ b 1 4 uNext
    let enl := enlargeRun H Ψ b 1 4 V u_k
    let rmm := rmmgksRun H Ψ b 1 4 (fun _ ↦ 1) u_k (expandBasisWithResidual V rNext)
    let strm := sRmmgksRun (fun _ : Fin 2 ↦ H) Ψ (fun _ : Fin 2 ↦ b) 1 (fun _ ↦ 4)
      (fun _ ↦ 1) (fun _ _ ↦ 1) u_k V
    let blk := sRmmgksBlockCycle (fun _ : Fin 2 ↦ H) Ψ (fun _ : Fin 2 ↦ b) 1 (fun _ ↦ 4)
      (fun _ ↦ 1) (fun _ _ ↦ 1) u_k V
    (enl 1).1 = uNext ∧
      IsEnlargeTrajectory H Ψ b 1 4 (colSubspace V) 2 u_k (enl 2).1 ∧
      linearObjective H Ψ b 1 4 (enl 2).1 < linearObjective H Ψ b 1 4 u_k ∧
      IsEnlargeTrajectory H Ψ b 1 4 (colSubspace (rmm 0).2) 1 (rmm 0).1 (rmm 1).1 ∧
      (∀ i, (rmm i).1 ∈ colSubspace (rmm i).2) ∧
      linearObjective H Ψ b 1 4 (rmm 1).1 < linearObjective H Ψ b 1 4 u_k ∧
      IsEnlargeTrajectory H Ψ b 1 4 (colSubspace (blk 0 0).2) 1 (blk 0 0).1 (blk 0 1).1 ∧
      (∀ j : Fin 3, (strm j).1 ∈ colSubspace (strm j).2) ∧
      linearObjective H Ψ b 1 4 (strm 1).1 < linearObjective H Ψ b 1 4 u_k := by
  intro H Ψ V b u_k uNext rNext enl rmm strm blk
  have hH_mul : ∀ x : Fin 3 → ℝ, H *ᵥ x = ![3 * x 0, x 1, 4 * x 0 + x 2] := fun x ↦ by
    ext i; fin_cases i <;> simp [H, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hV_mul : ∀ x : Fin 2 → ℝ, V *ᵥ x = ![x 0, x 1, 0] := fun x ↦ by
    ext i; fin_cases i <;> simp [V, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have huk_mem : u_k ∈ colSubspace V := ⟨WithLp.toLp 2 ![2, 2], by
    ext i; rw [Matrix.toLpLin_apply]; dsimp; rw [hV_mul]; fin_cases i <;> simp [u_k]⟩
  have huNext_eq : uNext = WithLp.toLp 2 ![1, 1, 0] := by
    ext i; change (V *ᵥ (![1, 1] : Fin 2 → ℝ)) i = (![1, 1, 0] : Fin 3 → ℝ) i
    rw [hV_mul]; fin_cases i <;> simp
  have hPsi_uk : Ψ *ᵥ u_k.ofLp = 0 := by
    ext i; fin_cases i <;> simp [Ψ, u_k, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hPsi_uNext : Ψ *ᵥ uNext.ofLp = 0 := by
    rw [huNext_eq]; ext i; fin_cases i <;> simp [Ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hP_uk : majorantWeights Ψ 1 u_k = 1 := by
    rw [majorantWeights_def, hPsi_uk]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hG : IsUnit ((H * V)ᵀ * (H * V) +
      (4 : ℝ) • ((majorantWeights Ψ 1 u_k * Ψ * V)ᵀ * (majorantWeights Ψ 1 u_k * Ψ * V))) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two, hP_uk, Matrix.one_mul]
    simp [H, Ψ, V, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hls_full : (enlargeSubproblemMatrix H Ψ 1 4 u_k V).IsLeastSquaresSol
      (enlargeSubproblemRhs (d := 2) b) (WithLp.toLp 2 ![1, 1]) := by
    rw [enlargeSubproblemMatrix_def, enlargeSubproblemRhs_def,
      isLeastSquaresSol_reducedStacked_iff_normal_eq _ _ _ b (by norm_num), hP_uk, Matrix.one_mul]
    ext i; fin_cases i <;> simp [H, Ψ, V, b, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_two]; norm_num
  have hcoeff : enlargeProjectedCoeff H Ψ b 1 4 u_k V = WithLp.toLp 2 ![1, 1] := by
    apply WithLp.ofLp_injective 2
    rw [enlargeProjectedCoeff_eq_qr_inv_of_isUnit b 1 u_k Matrix.isOrthonormalCols_one
      (Matrix.one_mul _).symm Matrix.isOrthonormalCols_one (Matrix.one_mul _).symm
      (by norm_num) hG]
    exact ((isLeastSquaresSol_reducedStacked_eq_inv_of_isUnit (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (H * V) (majorantWeights Ψ 1 u_k * Ψ * V) b (by norm_num) hG _).mp hls_full).symm
  have henl1 : (enl 1).1 = uNext := by
    change enlargeStepIterate H Ψ b 1 4 u_k V = uNext
    rw [enlargeStepIterate_def, hcoeff]
  have hq_lt : quadraticMajorant H Ψ b 1 4 u_k uNext < linearObjective H Ψ b 1 4 u_k := by
    have hq0 := quadraticMajorant_self H Ψ b (by norm_num : (1 : ℝ) ≠ 0) 4 u_k
    have hz1 : (majorantWeights Ψ 1 u_k * Ψ).toEuclideanLin uNext = 0 := by
      rw [toEuclideanLin_mul_apply]; change (majorantWeights Ψ 1 u_k).toEuclideanLin
        (WithLp.toLp 2 (Ψ *ᵥ uNext.ofLp)) = 0; rw [hPsi_uNext]; simp
    have hz2 : (majorantWeights Ψ 1 u_k * Ψ).toEuclideanLin u_k = 0 := by
      rw [toEuclideanLin_mul_apply]; change (majorantWeights Ψ 1 u_k).toEuclideanLin
        (WithLp.toLp 2 (Ψ *ᵥ u_k.ofLp)) = 0; rw [hPsi_uk]; simp
    have hsub : quadraticMajorant H Ψ b 1 4 u_k uNext - quadraticMajorant H Ψ b 1 4 u_k u_k =
        (1 / 2 : ℝ) * ‖H.toEuclideanLin uNext - b‖ ^ 2 -
          (1 / 2 : ℝ) * ‖H.toEuclideanLin u_k - b‖ ^ 2 := by
      rw [quadraticMajorant_def, quadraticMajorant_def, hz1, hz2]; ring
    have hn1 : ‖H.toEuclideanLin uNext - b‖ ^ 2 = 25 := by
      rw [huNext_eq, EuclideanSpace.norm_sq_eq]
      simp only [Matrix.toLpLin_apply, hH_mul, PiLp.sub_apply, Fin.sum_univ_three]; norm_num [b]
    have hn2 : ‖H.toEuclideanLin u_k - b‖ ^ 2 = 51 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Matrix.toLpLin_apply, u_k, hH_mul, PiLp.sub_apply, Fin.sum_univ_three]
      norm_num [b]
    linarith
  have hdesc : ∀ {l : ℕ} (V' : Matrix (Fin 3) (Fin l) ℝ), uNext ∈ colSubspace V' →
      linearObjective H Ψ b 1 4 (enlargeStepIterate H Ψ b 1 4 u_k V') <
        linearObjective H Ψ b 1 4 u_k := fun V' hm ↦
    lt_of_le_of_lt
      ((linearObjective_le_quadraticMajorant H Ψ b (by norm_num) (by norm_num) u_k _).trans
        (isMinOn_quadraticMajorant_enlargeStepIterate H Ψ b 1 (by norm_num) u_k V' hm)) hq_lt
  have hrmm := rmmgks_monotone H Ψ b (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (0 : ℝ) ≤ 4)
    (fun _ ↦ 1) u_k (expandBasisWithResidual V rNext)
    (colSubspace_le_expandBasisWithResidual V rNext huk_mem)
  have hstrm := sRmmgks_block_monotone (fun _ : Fin 2 ↦ H) Ψ (fun _ : Fin 2 ↦ b)
    (by norm_num : (1 : ℝ) ≠ 0) (fun _ ↦ (by norm_num : (0 : ℝ) ≤ 4))
    (fun _ ↦ 1) (fun _ _ ↦ 1) u_k V huk_mem
  have huNext_V : uNext ∈ colSubspace V := toEuclideanLin_mem_colSubspace V _
  refine ⟨henl1, isEnlargeTrajectory_enlargeRun H Ψ b 1 (by norm_num) V u_k huk_mem 2,
    lt_of_le_of_lt (enlargeRun_monotone_antitone H Ψ b (by norm_num : (1 : ℝ) ≠ 0)
      (by norm_num : (0 : ℝ) ≤ 4) V u_k huk_mem (by decide : 1 ≤ 2)) (hdesc V huNext_V),
    hrmm.2.1 0, hrmm.1,
    hdesc (expandBasisWithResidual V rNext) (colSubspace_le_expandBasisWithResidual _ _ huNext_V),
    (hstrm.2 0).1 0, hstrm.1,
    hdesc (expandBasisWithResidual V (linearObjectiveGrad H Ψ b 1 4 u_k))
      (colSubspace_le_expandBasisWithResidual _ _ huNext_V)⟩
end FinThreeWitness

end Papers.arxiv_2605_06336
end
