module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Regenauer-Lieb, Francois Nicot, Amir
   Saker, "Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations
   Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling",
   arXiv:2607.18995 (v1), https://arxiv.org/abs/2607.18995. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2607_18995.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Reversible Coupling Graphs, Cocycle Filter, and $\mathfrak{so}(3)$ Spin Reformulation

Graph-theoretic, spectral, and Lie-algebraic structure of the 1-D granular VMC triad and channel
chains in `arXiv:2607.18995v1`: reversible coupling graphs and first Betti number, real discrete
Hodge-Helmholtz decomposition and 1-D cocycle filter, topological minimality of the $N = 3$ Gateway,
$\mathfrak{so}(3)$ spin representation and handedness sign analysis, axial boundary-work
non-orthogonality, and steady-state Lyapunov relaxation in the damped linear regime.

## Main declarations

* `Papers.«arxiv-2607.18995».couplingGraph`, `Papers.«arxiv-2607.18995».cyclomaticNumber_pathGraph`,
  `Papers.«arxiv-2607.18995».finrank_cycleSpace_pathGraph`,
  `Papers.«arxiv-2607.18995».betti_vmcContactMatrix_vs_chord`
* `Papers.«arxiv-2607.18995».realCycleSpace`, `Papers.«arxiv-2607.18995».realCocycleSpace`,
  `Papers.«arxiv-2607.18995».isCompl_realCocycleSpace_realCycleSpace`,
  `Papers.«arxiv-2607.18995».chainIncidence`,
  `Papers.«arxiv-2607.18995».realCocycleSpace_chainIncidence`
* `Papers.«arxiv-2607.18995».eq_zero_of_skew_fin_one`,
  `Papers.«arxiv-2607.18995».det_pos_and_ker_eq_bot_of_skew_fin_two`,
  `Papers.«arxiv-2607.18995».charpoly_vmcContactMatrix_complex`,
  `Papers.«arxiv-2607.18995».ker_vmcContactMatrix_eq_span`
* `Papers.«arxiv-2607.18995».so3Hat_mem_skewAdjoint`, `Papers.«arxiv-2607.18995».lie_so3Hat`,
  `Papers.«arxiv-2607.18995».so3Hat_mulVec`,
  `Papers.«arxiv-2607.18995».vmcContactMatrix_eq_neg_so3Hat`,
  `Papers.«arxiv-2607.18995».dotProduct_vmcNullVec_axialForcing_ne_zero_iff`,
  `Papers.«arxiv-2607.18995».dampedSteadyState`,
  `Papers.«arxiv-2607.18995».hasDerivAt_dampedLyapunovEnergy`

## Source correspondence

* `Paper2_Analytical1D.tex` (`arXiv:2607.18995v1`): `\label{eq:betti_def}`,
  `\label{eq:hodge_helmholtz_intro}`, `\label{fig:graph_primer}`, `\label{eq:beta1_chain}`,
  `\label{sec:VMC_minimal}`, `\label{eq:L3contact}`, `\label{eq:null_vector}`, `\label{sec:spin}`,
  `\label{eq:Lso3}`, `\label{eq:omega_so3}`, `\label{eq:coupling_vector}`,
  `\label{eq:cross_product}`, `\label{eq:omega_squared}`, `\label{eq:ker_cross}`,
  `\label{eq:nullvec_as_axis}`, `\label{eq:boundary_forcing}`, `\label{eq:boundary_coupling_proof}`,
  `\label{prop:nonorth}`, `\label{eq:secular_drift_along_axis}`, and §5.6 (damped linear regime).
* `Paper2_Analytical_Supplement.tex` (`arXiv:2607.18995v1`): `\label{sec:S1}`, `\label{sec:S2}`,
  `\label{sec:S3}`, `\label{rem:LVC_robustness}`, `\label{sec:S4}`, `\label{rem:cocycle_filter}`,
  and `\label{sec:S6}`.

## Formalization notes

In `Paper2_Analytical1D.tex` (`arXiv:2607.18995v1`), matching `\label{eq:Lso3}` with
`\label{eq:omega_so3}` gives $(-L_{Ms}, 0, -L_{VM})^T$. Choosing $\boldsymbol\omega =
(L_{Ms}, 0, L_{VM})^T$ in `\label{eq:coupling_vector}` reverses the sign in
`\label{eq:cross_product}` (`vmcContactMatrix_mulVec_ne_crossProduct_example`), giving
$\mathsf{L}\mathbf{q} = -(\boldsymbol\omega \times \mathbf{q}) = \mathbf{q} \times
\boldsymbol\omega$ (`vmcContactMatrix_mulVec_eq_neg_crossProduct`) while preserving the axis span,
unit null vector, Frobenius norm, and boundary-work rate. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_18995

open Matrix SimpleGraph
open scoped Matrix Matrix.Norms.Frobenius

private lemma skew_entry {n : Type*} {L : Matrix n n ℝ} (hL : Lᵀ = -L) (i j : n) :
    L j i = -L i j := by
  simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hL i) j

/-! ### 1. Reversible Coupling Network, Betti Number, and Cocycle Filter -/

/-- Undirected reversible coupling graph of a channel matrix $\mathsf{L}$. -/
def couplingGraph {V : Type*} (L : Matrix V V ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (L u v ≠ 0 ∨ L v u ≠ 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
theorem couplingGraph_def {V : Type*} (L : Matrix V V ℝ) :
    couplingGraph L = { Adj := fun u v ↦ u ≠ v ∧ (L u v ≠ 0 ∨ L v u ≠ 0)
                        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
                        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl
@[simp] theorem couplingGraph_adj {V : Type*} (L : Matrix V V ℝ) (u v : V) :
    (couplingGraph L).Adj u v ↔ u ≠ v ∧ (L u v ≠ 0 ∨ L v u ≠ 0) := by rfl

/-- Classical decidability of adjacency in `couplingGraph L`. -/
noncomputable instance instDecidableRelCouplingGraphAdj {V : Type*} (L : Matrix V V ℝ) :
    DecidableRel (couplingGraph L).Adj :=
  Classical.decRel _

/-- For skew-symmetric $\mathsf{L}$, adjacency in `couplingGraph L` is $L_{uv} \neq 0$. -/
theorem couplingGraph_adj_iff_of_skew {V : Type*} {L : Matrix V V ℝ} (hL : Lᵀ = -L) (u v : V) :
    (couplingGraph L).Adj u v ↔ L u v ≠ 0 := by
  rw [couplingGraph_adj, skew_entry hL u v, neg_ne_zero, or_self]
  exact ⟨fun h ↦ h.2, fun hne ↦ ⟨fun h ↦ hne (h ▸ by linarith [skew_entry hL u u]), hne⟩⟩

/-- First Betti number $\beta_1(G) = |\mathcal{E}| - |\mathcal{V}| + 1$ (`\label{eq:betti_def}`). -/
theorem betti_eq_edges_sub_verts_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) :
    G.cyclomaticNumber + Fintype.card V = G.edgeFinset.card + 1 ∧
      (G.cyclomaticNumber : ℤ) = (G.edgeFinset.card : ℤ) - Fintype.card V + 1 :=
  ⟨hG.cyclomaticNumber_add_card_verts, by have := hG.cyclomaticNumber_add_card_verts; omega⟩

/-- Every finite 1-D path graph $P_N$ satisfies $\beta_1(P_N) = 0$ (`\label{eq:beta1_chain}`). -/
theorem cyclomaticNumber_pathGraph (N : ℕ) : (SimpleGraph.pathGraph N).cyclomaticNumber = 0 :=
  SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr (SimpleGraph.isAcyclic_pathGraph N)

/-- Every finite 1-D path graph $P_N$ has trivial binary cycle space (`\label{eq:beta1_chain}`). -/
theorem finrank_cycleSpace_pathGraph (N : ℕ) :
    Module.finrank (ZMod 2) (SimpleGraph.pathGraph N).cycleSpace = 0 := by
  rw [SimpleGraph.finrank_cycleSpace, cyclomaticNumber_pathGraph]

/-- Acyclicity of `skewChain N γ` propagates to every Hasse node $\sigma \in \mathcal{H}_N$. -/
theorem cyclomaticNumber_couplingGraph_subOp_skewChain (N : ℕ) (γ : ℕ → ℝ) (σ : HasseNode N) :
    (couplingGraph (subOp (skewChain N γ) σ)).cyclomaticNumber = 0 := by
  have hskew : (subOp (skewChain N γ) σ)ᵀ = -subOp (skewChain N γ) σ := by
    ext a b; simpa only [Matrix.transpose_apply, Matrix.neg_apply, subOp_apply] using
      skew_entry (transpose_skewChain N γ) a.1 b.1
  refine SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr <|
    ((SimpleGraph.isAcyclic_pathGraph N).induce (σ.1 : Set (Fin N))).anti fun i j hij ↦ ?_
  have hne : skewChain N γ i.1 j.1 ≠ 0 := by
    simpa only [subOp_apply] using (couplingGraph_adj_iff_of_skew hskew i j).mp hij
  rw [skewChain_apply] at hne; change (SimpleGraph.pathGraph N).Adj i.1 j.1
  rw [SimpleGraph.pathGraph_adj]; split_ifs at hne with h1 h2 h3 <;>
    first | exact absurd rfl hne | exact Or.inl h2 | exact Or.inr h3.symm

/-- Chord-removal contrast (`\label{fig:graph_primer}`): $L_{VC} = 0$ yields $P_3$ ($\beta_1 = 0$),
whereas $L_{VC} \neq 0$ restores the triangle $K_3$ ($\beta_1 = 1$). -/
theorem betti_vmcContactMatrix_vs_chord {lVM lMC lVC : ℝ}
    (hlVM : lVM ≠ 0) (hlMC : lMC ≠ 0) (hlVC : lVC ≠ 0) :
    couplingGraph (vmcContactMatrix lVM lMC) = SimpleGraph.pathGraph 3 ∧
      (couplingGraph (vmcContactMatrix lVM lMC)).cyclomaticNumber = 0 ∧
      couplingGraph (vmcSkewFull lVM lMC lVC) = SimpleGraph.completeGraph (Fin 3) ∧
      (couplingGraph (vmcSkewFull lVM lMC lVC)).cyclomaticNumber = 1 := by
  have hP3 : couplingGraph (vmcContactMatrix lVM lMC) = SimpleGraph.pathGraph 3 := by
    ext u v; rw [couplingGraph_adj_iff_of_skew (transpose_vmcContactMatrix lVM lMC),
      vmcContactMatrix_def, vmcSkewFull_def, SimpleGraph.pathGraph_adj]
    fin_cases u <;> fin_cases v <;> simp [hlVM, hlMC]
  have hK3 : couplingGraph (vmcSkewFull lVM lMC lVC) = SimpleGraph.completeGraph (Fin 3) := by
    ext u v; rw [couplingGraph_adj_iff_of_skew (transpose_vmcSkewFull lVM lMC lVC), vmcSkewFull_def]
    fin_cases u <;> fin_cases v <;> simp [hlVM, hlMC, hlVC]
  let eP3 : couplingGraph (vmcContactMatrix lVM lMC) ≃g SimpleGraph.pathGraph 3 :=
    { Equiv.refl _ with map_rel_iff' := by simp [hP3] }
  let eK3 : couplingGraph (vmcSkewFull lVM lMC lVC) ≃g SimpleGraph.completeGraph (Fin 3) :=
    { Equiv.refl _ with map_rel_iff' := by simp [hK3] }
  exact ⟨hP3, eP3.cyclomaticNumber_eq.trans (cyclomaticNumber_pathGraph 3), hK3,
    eK3.cyclomaticNumber_eq.trans SimpleGraph.cyclomaticNumber_completeGraph_fin_three⟩

/-- Real cycle subspace $\mathcal{Z}(\mathsf{B}) = \ker \mathsf{B}$ (`\label{sec:S1}`). -/
noncomputable def realCycleSpace {V E : Type*} [Fintype E] [DecidableEq E]
    (B : Matrix V E ℝ) : Submodule ℝ (EuclideanSpace ℝ E) := LinearMap.ker B.toEuclideanLin
theorem realCycleSpace_def {V E : Type*} [Fintype E] [DecidableEq E] (B : Matrix V E ℝ) :
    realCycleSpace B = LinearMap.ker B.toEuclideanLin := by rfl
@[simp] theorem mem_realCycleSpace_iff {V E : Type*} [Fintype E] [DecidableEq E]
    (B : Matrix V E ℝ) (u : EuclideanSpace ℝ E) :
    u ∈ realCycleSpace B ↔ B.toEuclideanLin u = 0 := LinearMap.mem_ker

/-- Real cocycle subspace $\mathcal{B}^*(\mathsf{B}) = \mathrm{range}(\mathsf{B}^T)$
(`\label{eq:hodge_helmholtz_intro}`, `\label{sec:S1}`). -/
noncomputable def realCocycleSpace {V E : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V E ℝ) : Submodule ℝ (EuclideanSpace ℝ E) := LinearMap.range Bᵀ.toEuclideanLin
theorem realCocycleSpace_def {V E : Type*} [Fintype V] [DecidableEq V] (B : Matrix V E ℝ) :
    realCocycleSpace B = LinearMap.range Bᵀ.toEuclideanLin := by rfl
@[simp] theorem mem_realCocycleSpace_iff {V E : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V E ℝ) (u : EuclideanSpace ℝ E) :
    u ∈ realCocycleSpace B ↔ ∃ φ, Bᵀ.toEuclideanLin φ = u := LinearMap.mem_range

section HodgeHelmholtz
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private lemma inner_toEuclideanLin_transpose (B : Matrix V E ℝ)
    (φ : EuclideanSpace ℝ V) (u : EuclideanSpace ℝ E) :
    inner ℝ (Bᵀ.toEuclideanLin φ) u = inner ℝ φ (B.toEuclideanLin u) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change dotProduct u.ofLp (Bᵀ *ᵥ φ.ofLp) = dotProduct (B *ᵥ u.ofLp) φ.ofLp
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- Orthogonal complement $(\mathcal{B}^*(\mathsf{B}))^\perp = \mathcal{Z}(\mathsf{B})$
(`\label{sec:S1}`). -/
theorem orthogonal_realCocycleSpace (B : Matrix V E ℝ) :
    (realCocycleSpace B)ᗮ = realCycleSpace B := by
  ext u; rw [Submodule.mem_orthogonal, mem_realCycleSpace_iff]
  refine ⟨fun horth ↦ (inner_self_eq_zero (𝕜 := ℝ)).mp ?_, fun hker w hw ↦ ?_⟩
  · rw [← inner_toEuclideanLin_transpose]; exact horth _ (LinearMap.mem_range_self _ _)
  · obtain ⟨φ, rfl⟩ := (mem_realCocycleSpace_iff B w).mp hw
    rw [inner_toEuclideanLin_transpose, hker, inner_zero_right]

/-- Discrete Hodge-Helmholtz complementary decomposition (`\label{eq:hodge_helmholtz_intro}`). -/
theorem isCompl_realCocycleSpace_realCycleSpace (B : Matrix V E ℝ) :
    IsCompl (realCocycleSpace B) (realCycleSpace B) :=
  orthogonal_realCocycleSpace B ▸ (realCocycleSpace B).isCompl_orthogonal

/-- Unique orthogonal Hodge-Helmholtz decomposition $\mathbf{u} = \mathbf{u}_{\mathcal{B}^*} +
\mathbf{u}_{\mathcal{Z}}$ (`\label{eq:hodge_helmholtz_intro}`, `\label{sec:S1}`). -/
theorem existsUnique_hodgeHelmholtz_decomp (B : Matrix V E ℝ) (u : EuclideanSpace ℝ E) :
    ∃! p : EuclideanSpace ℝ E × EuclideanSpace ℝ E,
      p.1 ∈ realCocycleSpace B ∧ p.2 ∈ realCycleSpace B ∧ p.1 + p.2 = u ∧
        inner ℝ p.1 p.2 = 0 := by
  let uB := (realCocycleSpace B).starProjection u
  have huB : uB ∈ realCocycleSpace B := Submodule.starProjection_apply_mem _ u
  have huZ_orth : u - uB ∈ (realCocycleSpace B)ᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have huZ : u - uB ∈ realCycleSpace B := orthogonal_realCocycleSpace B ▸ huZ_orth
  refine ⟨(uB, u - uB), ⟨huB, huZ, add_sub_cancel uB u,
    Submodule.inner_right_of_mem_orthogonal huB huZ_orth⟩, fun ⟨p1, p2⟩ ⟨hp1, hp2, hsum, _⟩ ↦ ?_⟩
  have hZ : p1 - uB ∈ (realCocycleSpace B)ᗮ := by
    rw [show p1 - uB = (u - uB) - p2 by rw [← hsum, add_sub_right_comm, add_sub_cancel_right],
      orthogonal_realCocycleSpace B]; exact Submodule.sub_mem _ huZ hp2
  have hp1_eq : p1 = uB := sub_eq_zero.mp <| (inner_self_eq_zero (𝕜 := ℝ)).mp
    (Submodule.inner_right_of_mem_orthogonal (Submodule.sub_mem _ hp1 huB) hZ)
  exact Prod.ext hp1_eq (by rw [← hsum, hp1_eq, add_sub_cancel_left])
end HodgeHelmholtz

/-- Oriented incidence matrix $\mathsf{B}_N \in \mathbb{R}^{(N+1) \times N}$ of the 1-D chain. -/
def chainIncidence (N : ℕ) : Matrix (Fin (N + 1)) (Fin N) ℝ :=
  Matrix.of fun i k ↦ if (i : ℕ) = k + 1 then 1 else if (i : ℕ) = k then -1 else 0
theorem chainIncidence_def (N : ℕ) : chainIncidence N = of fun (i : Fin (N + 1)) (k : Fin N) ↦
    if (i : ℕ) = k + 1 then (1 : ℝ) else if (i : ℕ) = k then -1 else 0 := by rfl
@[simp] theorem chainIncidence_apply (N : ℕ) (i : Fin (N + 1)) (k : Fin N) : chainIncidence N i k =
    if (i : ℕ) = k + 1 then 1 else if (i : ℕ) = k then -1 else 0 := by rfl

private lemma chainIncidence_transpose_mulVec (N : ℕ) (φ : Fin (N + 1) → ℝ) (k : Fin N) :
    ((chainIncidence N)ᵀ *ᵥ φ) k = φ k.succ - φ k.castSucc := by
  simp only [mulVec, dotProduct, transpose_apply, chainIncidence_apply]
  have hne : k.succ ≠ k.castSucc := fun h ↦ by simpa using congrArg Fin.val h
  rw [Finset.sum_eq_add k.succ k.castSucc hne (fun i _ ⟨h1, h2⟩ ↦ by
    have hs : (i : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ h1 (Fin.ext (h.trans (Fin.val_succ k).symm))
    have hc : (i : ℕ) ≠ (k : ℕ) := fun h ↦ h2 (Fin.ext (h.trans (Fin.val_castSucc k).symm))
    simp [hs, hc]) (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [Fin.val_succ, Fin.val_castSucc, sub_eq_add_neg]

/-- Cocycle filter $\mathcal{B}^*(\mathsf{B}_N) = \top$ (`\label{rem:cocycle_filter}`). -/
theorem realCocycleSpace_chainIncidence (N : ℕ) : realCocycleSpace (chainIncidence N) = ⊤ := by
  rw [eq_top_iff]; intro u _; rw [mem_realCocycleSpace_iff]
  refine ⟨WithLp.toLp 2 fun i ↦ ∑ j : Fin N, if (j : ℕ) < i then u.ofLp j else 0, ?_⟩
  ext k; change ((chainIncidence N)ᵀ *ᵥ fun i ↦ ∑ j : Fin N, if (j : ℕ) < i then u.ofLp j else 0) k
    = u.ofLp k
  rw [chainIncidence_transpose_mulVec]; dsimp only; rw [← Finset.sum_sub_distrib]
  have hterm (j : Fin N) : (if (j : ℕ) < (k.succ : ℕ) then u.ofLp j else 0) -
      (if (j : ℕ) < (k.castSucc : ℕ) then u.ofLp j else 0) = if j = k then u.ofLp j else 0 := by
    by_cases hjk : j = k
    · subst hjk; simp [Fin.val_succ, Fin.val_castSucc]
    · by_cases hlt : (j : ℕ) < (k : ℕ) <;>
        simp [Fin.val_succ, Fin.val_castSucc, hjk, hlt,
          show ((j : ℕ) < (k : ℕ) + 1) ↔ (j : ℕ) < (k : ℕ) by have := Fin.val_ne_of_ne hjk; omega]
  simp_rw [hterm]; rw [Finset.sum_ite_eq']; simp

/-- Cocycle filter $\mathcal{Z}(\mathsf{B}_N) = \bot$ (`\label{rem:cocycle_filter}`). -/
theorem realCycleSpace_chainIncidence (N : ℕ) : realCycleSpace (chainIncidence N) = ⊥ := by
  rw [← orthogonal_realCocycleSpace, realCocycleSpace_chainIncidence,
    Submodule.top_orthogonal_eq_bot]

/-! ### 2. Topological Minimality of the $N = 3$ VMC Triad -/

/-- For $N = 1$, every real skew-symmetric matrix equals `0` (`\label{sec:VMC_minimal}`). -/
theorem eq_zero_of_skew_fin_one {L : Matrix (Fin 1) (Fin 1) ℝ} (hL : Lᵀ = -L) : L = 0 := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp; linarith [skew_entry hL 0 0]

/-- For $N = 2$, every nonzero real skew-symmetric matrix has $\det \mathsf{L} = L_{01}^2 > 0$ and
trivial kernel $\ker \mathsf{L} = \bot$ (`\label{sec:VMC_minimal}`). -/
theorem det_pos_and_ker_eq_bot_of_skew_fin_two {L : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : Lᵀ = -L) (hL0 : L ≠ 0) :
    L.det = L 0 1 ^ 2 ∧ 0 < L.det ∧ LinearMap.ker L.mulVecLin = ⊥ := by
  have h00 : L 0 0 = 0 := by linarith [skew_entry hL 0 0]
  have h11 : L 1 1 = 0 := by linarith [skew_entry hL 1 1]
  have hdet_eq : L.det = L 0 1 ^ 2 := by rw [Matrix.det_fin_two, h00, h11, skew_entry hL 0 1]; ring
  have h01_ne : L 0 1 ≠ 0 := fun h0 ↦ hL0 <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, skew_entry hL 0 1, h0]
  have hdet : 0 < L.det := hdet_eq ▸ sq_pos_of_ne_zero h01_ne
  have hu : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr (Ne.isUnit hdet.ne')
  exact ⟨hdet_eq, hdet, LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr hu)⟩

/-- Legendre kernel invariance $\ker \mathsf{L}^T = \ker \mathsf{L}$ (`\label{sec:S2}`). -/
theorem ker_transpose_mulVecLin_eq_of_skew {n : Type*} [Fintype n] {L : Matrix n n ℝ}
    (hL : Lᵀ = -L) : LinearMap.ker Lᵀ.mulVecLin = LinearMap.ker L.mulVecLin := by
  ext v; simp [LinearMap.mem_ker, hL]

private theorem det_vmcSkewFull_aux (lVM lMC lVC : ℝ) : (vmcSkewFull lVM lMC lVC).det = 0 := by
  rw [vmcSkewFull_def, Matrix.det_fin_three]
  simp only [of_apply, cons_val_zero, cons_val_one, cons_val]; ring

/-- `vmcContactMatrix lVM lMC` has zero determinant (`\label{eq:L3contact}`). -/
@[simp] theorem det_vmcContactMatrix (lVM lMC : ℝ) : (vmcContactMatrix lVM lMC).det = 0 := by
  rw [vmcContactMatrix_def, det_vmcSkewFull_aux]

/-- Complex characteristic polynomial $X(X^2 + L_{VM}^2 + L_{MC}^2)$ (`\label{eq:L3contact}`). -/
theorem charpoly_vmcContactMatrix_complex (lVM lMC : ℝ) :
    ((vmcContactMatrix lVM lMC).map (algebraMap ℝ ℂ)).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C ((lVM ^ 2 + lMC ^ 2 : ℝ) : ℂ)) := by
  have hreal : (vmcContactMatrix lVM lMC).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 + Polynomial.C (lVM ^ 2 + lMC ^ 2)) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, vmcContactMatrix_def, vmcSkewFull_def, diagonal_apply_eq,
      diagonal_apply_ne, ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true, Fin.reduceEq,
      one_ne_zero, of_apply, cons_val_zero, cons_val_one, cons_val, map_zero, map_neg, map_add,
      map_pow, sub_zero, zero_sub, sub_neg_eq_add]; ring
  rw [Matrix.charpoly_map, hreal]; simp [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow]

/-- Complex eigenvalue roots $\{0, \pm i\sqrt{L_{VM}^2 + L_{MC}^2}\}$ (`\label{eq:L3contact}`). -/
theorem isRoot_charpoly_vmcContactMatrix_complex_iff (lVM lMC : ℝ) (z : ℂ) :
    ((vmcContactMatrix lVM lMC).map (algebraMap ℝ ℂ)).charpoly.IsRoot z ↔
      z = 0 ∨ z = Complex.I * (Real.sqrt (lVM ^ 2 + lMC ^ 2) : ℂ) ∨
        z = -(Complex.I * (Real.sqrt (lVM ^ 2 + lMC ^ 2) : ℂ)) := by
  simp only [Polynomial.IsRoot.def, charpoly_vmcContactMatrix_complex, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero]
  have hsq : ((Real.sqrt (lVM ^ 2 + lMC ^ 2) : ℝ) : ℂ) ^ 2 = ((lVM ^ 2 + lMC ^ 2 : ℝ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt (by positivity)
  have hfac : z ^ 2 + ((lVM ^ 2 + lMC ^ 2 : ℝ) : ℂ) =
      (z - Complex.I * (Real.sqrt (lVM ^ 2 + lMC ^ 2) : ℂ)) *
        (z + Complex.I * (Real.sqrt (lVM ^ 2 + lMC ^ 2) : ℂ)) := by
    rw [← hsq]; ring_nf; rw [Complex.I_sq]; ring
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private lemma sum_sq_pos_of_or_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < a ^ 2 + b ^ 2 :=
  h.elim (fun h1 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg b))
    (fun h2 ↦ add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero h2))

/-- Unit Euclidean norm of `vmcNullVec lVM lMC` (`\label{eq:null_vector}`). -/
theorem dotProduct_vmcNullVec_self {lVM lMC : ℝ} (h : lVM ≠ 0 ∨ lMC ≠ 0) :
    dotProduct (vmcNullVec lVM lMC) (vmcNullVec lVM lMC) = 1 := by
  have hpos := sum_sq_pos_of_or_ne_zero h; rw [vmcNullVec_def, Matrix.vec3_dotProduct]
  simp only [cons_val_zero, cons_val_one, cons_val, div_mul_div_comm, Real.mul_self_sqrt hpos.le]
  rw [mul_zero, add_zero, ← add_div, add_comm (lMC * lMC), ← sq, ← sq, div_self hpos.ne']

/-- Right null-vector identity for `vmcNullVec lVM lMC` (`\label{eq:null_vector}`). -/
@[simp] theorem vmcContactMatrix_mulVec_vmcNullVec (lVM lMC : ℝ) :
    vmcContactMatrix lVM lMC *ᵥ vmcNullVec lVM lMC = 0 := by
  rw [vmcContactMatrix_def, vmcSkewFull_def, vmcNullVec_def]; ext i; fin_cases i <;>
    · simp only [mulVec, Matrix.vec3_dotProduct, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, of_apply, cons_val_zero, cons_val_one, cons_val, Pi.zero_apply]; ring

/-- Left (transpose) null-vector identity for `vmcNullVec lVM lMC`. -/
theorem transpose_vmcContactMatrix_mulVec_vmcNullVec (lVM lMC : ℝ) :
    (vmcContactMatrix lVM lMC)ᵀ *ᵥ vmcNullVec lVM lMC = 0 := by
  rw [transpose_vmcContactMatrix, neg_mulVec, vmcContactMatrix_mulVec_vmcNullVec, neg_zero]

/-- For $(L_{VM}, L_{MC}) \neq (0, 0)$, $\ker(\mathsf{L}^{\mathrm{contact}}_{3 \times 3})$ is the
1-D Gateway line spanned by `vmcNullVec lVM lMC` in the $M = 0$ plane (`\label{eq:null_vector}`). -/
theorem ker_vmcContactMatrix_eq_span {lVM lMC : ℝ} (h : lVM ≠ 0 ∨ lMC ≠ 0) :
    LinearMap.ker (vmcContactMatrix lVM lMC).mulVecLin = Submodule.span ℝ {vmcNullVec lVM lMC} := by
  have hpos := sum_sq_pos_of_or_ne_zero h
  refine le_antisymm (fun v hv ↦ ?_) (by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, mulVecLin_apply,
      vmcContactMatrix_mulVec_vmcNullVec])
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv
  have hv0 := congr_fun hv 0; have hv1 := congr_fun hv 1; have hv2 := congr_fun hv 2
  rw [vmcContactMatrix_def, vmcSkewFull_def] at hv0 hv1 hv2
  simp only [mulVec, Matrix.vec3_dotProduct, of_apply, cons_val_zero, cons_val_one, cons_val,
    Pi.zero_apply] at hv0 hv1 hv2
  have hm0 : v 1 = 0 := h.elim
    (fun h1 ↦ (mul_eq_zero.mp (by linarith : lVM * v 1 = 0)).resolve_left h1)
    (fun h2 ↦ (mul_eq_zero.mp (by linarith : lMC * v 1 = 0)).resolve_left h2)
  have hrel : lVM * v 0 = lMC * v 2 := by linarith
  refine Submodule.mem_span_singleton.mpr ⟨(lMC * v 0 + lVM * v 2) / Real.sqrt (lVM ^ 2 + lMC ^ 2),
    by ext i; fin_cases i
       · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, vmcNullVec_zero,
           div_mul_div_comm, Real.mul_self_sqrt hpos.le, div_eq_iff hpos.ne']
         rw [show (lMC * v 0 + lVM * v 2) * lMC = lMC ^ 2 * v 0 + lVM * (lMC * v 2) by ring,
           ← hrel]; ring
       · simp [hm0]
       · simp only [Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, Fin.isValue, vmcNullVec_two,
           div_mul_div_comm, Real.mul_self_sqrt hpos.le, div_eq_iff hpos.ne']
         rw [show (lMC * v 0 + lVM * v 2) * lVM = lMC * (lVM * v 0) + lVM ^ 2 * v 2 by ring,
           hrel]; ring⟩

/-! ### 3. Lie-Algebraic $\mathfrak{so}(3)$ Spin Reformulation and Handedness Analysis -/

/-- Membership of `so3Hat ω` in $\mathfrak{so}(3)$ (`\label{eq:omega_so3}`). -/
theorem so3Hat_mem_skewAdjoint (ω : Fin 3 → ℝ) :
    so3Hat ω ∈ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]; simp [transpose_so3Hat]

/-- Membership of `vmcContactMatrix lVM lMs` in $\mathfrak{so}(3)$ (`\label{eq:Lso3}`). -/
theorem vmcContactMatrix_mem_skewAdjoint (lVM lMs : ℝ) :
    vmcContactMatrix lVM lMs ∈ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]; simp [transpose_vmcContactMatrix]

/-- Lie-bracket $[\mathsf{L}(\mathbf{u}), \mathsf{L}(\mathbf{v})] =
\mathsf{L}(\mathbf{u} \times \mathbf{v})$. -/
theorem lie_so3Hat (u v : Fin 3 → ℝ) : ⁅so3Hat u, so3Hat v⁆ = so3Hat (u ⨯₃ v) := by
  change so3Hat u * so3Hat v - so3Hat v * so3Hat u = so3Hat (u ⨯₃ v)
  rw [so3Hat_def, so3Hat_def, so3Hat_def, cross_apply]; ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_three, of_apply, cons_val_zero, cons_val_one, cons_val]; ring

/-- Cross-product action $\mathsf{L}(\boldsymbol\omega)\mathbf{q} = \boldsymbol\omega \times
\mathbf{q}$ (`\label{eq:omega_so3}`). -/
theorem so3Hat_mulVec (ω q : Fin 3 → ℝ) : so3Hat ω *ᵥ q = ω ⨯₃ q := by
  rw [so3Hat_def, cross_apply]; ext i; fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, mulVec,
        Matrix.vec3_dotProduct, of_apply, cons_val_zero, cons_val_one, cons_val]; ring

/-- Frobenius norm $\|\mathsf{L}(\boldsymbol\omega)\|_F^2 = 2|\boldsymbol\omega|^2$
(`\label{eq:omega_squared}`). -/
theorem norm_so3Hat_sq (ω : Fin 3 → ℝ) : ‖so3Hat ω‖ ^ 2 = 2 * dotProduct ω ω := by
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ‖so3Hat ω i j‖ ^ (2 : ℝ) = 2 * dotProduct ω ω := by
    rw [so3Hat_def, Matrix.vec3_dotProduct]
    simp only [Fin.sum_univ_three, Fin.isValue, of_apply, cons_val_zero, cons_val_one, cons_val,
      Real.rpow_two, Real.norm_eq_abs, sq_abs]; ring
  rw [Matrix.frobenius_norm_def, hsum, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  rw [Matrix.vec3_dotProduct]; nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)]

/-- Rotation-axis kernel (`\label{eq:ker_cross}`): for $\boldsymbol\omega \neq \mathbf{0}$,
$\mathsf{L}(\boldsymbol\omega)\mathbf{q} = \mathbf{0} \iff \exists c, \mathbf{q} =
c\boldsymbol\omega$. -/
theorem so3Hat_mulVec_eq_zero_iff {ω : Fin 3 → ℝ} (hω : ω ≠ 0) (q : Fin 3 → ℝ) :
    so3Hat ω *ᵥ q = 0 ↔ ∃ c : ℝ, q = c • ω := by
  rw [so3Hat_mulVec]
  refine ⟨fun hcross ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [hc, map_smul, cross_self, smul_zero]⟩
  have hdot_pos : 0 < dotProduct ω ω := by
    rw [Matrix.vec3_dotProduct]; by_contra hle; push Not at hle
    exact hω (by ext i; fin_cases i <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] <;>
        nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1), sq_nonneg (ω 2)])
  have hlag := cross_cross_eq_smul_sub_smul' ω ω q
  rw [hcross, map_zero, eq_comm, sub_eq_zero] at hlag
  exact ⟨dotProduct ω q / dotProduct ω ω,
    by rw [div_eq_inv_mul, mul_smul, hlag, inv_smul_smul₀ hdot_pos.ne']⟩

/-- Rotation-axis formula (`\label{eq:nullvec_as_axis}`). -/
theorem vmcNullVec_eq_inv_sqrt_smul_couplingVec (lVM lMs : ℝ) :
    vmcNullVec lVM lMs = (Real.sqrt (lVM ^ 2 + lMs ^ 2))⁻¹ • vmcCouplingVec lVM lMs := by
  ext i; fin_cases i <;> simp [div_eq_inv_mul]

/-- Concrete witness of the handedness sign note between `\label{eq:coupling_vector}` and
`\label{eq:cross_product}` at $L_{VM} = L_{Ms} = 1$, $\mathbf{q} = (0, 1, 0)^T$. -/
theorem vmcContactMatrix_mulVec_ne_crossProduct_example :
    vmcContactMatrix 1 1 *ᵥ ![0, 1, 0] ≠ vmcCouplingVec 1 1 ⨯₃ ![0, 1, 0] := by
  intro h; have h0 := congr_fun h 0
  rw [vmcContactMatrix_def, vmcSkewFull_def, vmcCouplingVec_def, cross_apply] at h0
  simp only [mulVec, Matrix.vec3_dotProduct, of_apply, cons_val_zero, cons_val_one, cons_val] at h0
  norm_num at h0

/-- Exact handedness relation `vmcContactMatrix lVM lMs = -so3Hat (vmcCouplingVec lVM lMs)`. -/
theorem vmcContactMatrix_eq_neg_so3Hat (lVM lMs : ℝ) :
    vmcContactMatrix lVM lMs = -so3Hat (vmcCouplingVec lVM lMs) ∧
      vmcContactMatrix lVM lMs = so3Hat (-vmcCouplingVec lVM lMs) := by
  rw [vmcContactMatrix_def, vmcSkewFull_def, so3Hat_def, so3Hat_def]
  exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Frobenius norm $\|\mathsf{L}\|_F^2 = 2(L_{VM}^2 + L_{Ms}^2)$ (`\label{eq:omega_squared}`). -/
theorem norm_vmcContactMatrix_sq (lVM lMs : ℝ) :
    ‖vmcContactMatrix lVM lMs‖ ^ 2 = 2 * (lVM ^ 2 + lMs ^ 2) ∧
      dotProduct (vmcCouplingVec lVM lMs) (vmcCouplingVec lVM lMs) = lVM ^ 2 + lMs ^ 2 := by
  have hdot : dotProduct (vmcCouplingVec lVM lMs) (vmcCouplingVec lVM lMs) = lVM ^ 2 + lMs ^ 2 := by
    rw [vmcCouplingVec_def, Matrix.vec3_dotProduct]
    simp only [cons_val_zero, cons_val_one, cons_val]; ring
  exact ⟨by rw [(vmcContactMatrix_eq_neg_so3Hat lVM lMs).1, norm_neg, norm_so3Hat_sq, hdot], hdot⟩

/-- Exact cross-product action $\mathsf{L}\mathbf{q} = -(\boldsymbol\omega \times \mathbf{q}) =
\mathbf{q} \times \boldsymbol\omega$ (`\label{eq:cross_product}` with handedness sign repaired). -/
theorem vmcContactMatrix_mulVec_eq_neg_crossProduct (lVM lMs : ℝ) (q : Fin 3 → ℝ) :
    vmcContactMatrix lVM lMs *ᵥ q = -(vmcCouplingVec lVM lMs ⨯₃ q) ∧
      vmcContactMatrix lVM lMs *ᵥ q = q ⨯₃ vmcCouplingVec lVM lMs := by
  rw [(vmcContactMatrix_eq_neg_so3Hat lVM lMs).1, neg_mulVec, so3Hat_mulVec]
  exact ⟨rfl, cross_anticomm (vmcCouplingVec lVM lMs) q⟩

/-! ### 4. Boundary-Work Non-Orthogonality, Secular Drift, and Damped Linear Regime -/

/-- Boundary-work pairing (`\label{eq:boundary_coupling_proof}`). -/
theorem dotProduct_vmcNullVec_axialForcing (lVM lMs f₀ : ℝ) :
    dotProduct (vmcNullVec lVM lMs) (axialForcing 3 f₀) = boundaryWorkRate lVM lMs f₀ := by
  rw [vmcNullVec_def, boundaryWorkRate_def, Matrix.vec3_dotProduct]
  simp only [cons_val_zero, cons_val_one, cons_val, axialForcing_apply, Fin.val_zero, ↓reduceIte,
    Fin.val_one, one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero]; ring

/-- Non-orthogonality (`\label{prop:nonorth}`): for $f_0 \neq 0$,
$\mathbf{v}_0^T \mathbf{f}_0 \neq 0 \iff L_{Ms} \neq 0$. -/
theorem dotProduct_vmcNullVec_axialForcing_ne_zero_iff {lVM lMs f₀ : ℝ} (hf₀ : f₀ ≠ 0) :
    dotProduct (vmcNullVec lVM lMs) (axialForcing 3 f₀) ≠ 0 ↔ lMs ≠ 0 := by
  rw [dotProduct_vmcNullVec_axialForcing, boundaryWorkRate_def]
  exact ⟨fun hne hlMs ↦ hne (by simp [hlMs]), fun hlMs ↦ div_ne_zero (mul_ne_zero hlMs hf₀)
    (Real.sqrt_pos.mpr (sum_sq_pos_of_or_ne_zero (Or.inr hlMs))).ne'⟩

/-- Secular drift rate (`\label{eq:secular_drift_along_axis}`). -/
theorem hasDerivAt_nullMode_proj_of_forced {lVM lMs f₀ : ℝ} {q : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hq : HasDerivAt q (vmcContactMatrix lVM lMs *ᵥ q t + axialForcing 3 f₀) t) :
    HasDerivAt (fun s ↦ dotProduct (vmcNullVec lVM lMs) (q s)) (boundaryWorkRate lVM lMs f₀) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasDerivAt_pi.mp hq i).const_mul (vmcNullVec lVM lMs i)
  have hrhs : (∑ i : Fin 3, vmcNullVec lVM lMs i *
      (vmcContactMatrix lVM lMs *ᵥ q t + axialForcing 3 f₀) i) = boundaryWorkRate lVM lMs f₀ := by
    change dotProduct (vmcNullVec lVM lMs) (vmcContactMatrix lVM lMs *ᵥ q t + axialForcing 3 f₀) = _
    rw [dotProduct_add, dotProduct_mulVec, ← mulVec_transpose,
      transpose_vmcContactMatrix_mulVec_vmcNullVec, zero_dotProduct, zero_add,
      dotProduct_vmcNullVec_axialForcing]
  simpa only [dotProduct, hrhs] using hsum

section BoundaryWorkAndDamping
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Nonsingularity `IsUnit (D - L)` for $\mathsf{D} \succ 0$ and $\mathsf{L}^T = -\mathsf{L}$. -/
theorem isUnit_sub_of_posDef_of_skew {D L : Matrix n n ℝ} (hD : D.PosDef) (hL : Lᵀ = -L) :
    IsUnit (D - L) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv; by_contra hne
  have hzero : dotProduct (u - v) ((D - L) *ᵥ (u - v)) = 0 := by
    rw [mulVec_sub, huv, sub_self, dotProduct_zero]
  rw [sub_mulVec, dotProduct_sub, dotProduct_mulVec_self_eq_zero_of_skew hL, sub_zero] at hzero
  linarith [show 0 < dotProduct (u - v) (D *ᵥ (u - v)) by
    simpa using hD.re_dotProduct_pos (sub_ne_zero.mpr hne)]

/-- Steady-state offset $\mathbf{q}^* = (\mathsf{D} - \mathsf{L})^{-1}\mathbf{f}_0$. -/
noncomputable def dampedSteadyState (D L : Matrix n n ℝ) (f₀ : n → ℝ) : n → ℝ := (D - L)⁻¹ *ᵥ f₀
theorem dampedSteadyState_def (D L : Matrix n n ℝ) (f₀ : n → ℝ) :
    dampedSteadyState D L f₀ = (D - L)⁻¹ *ᵥ f₀ := by rfl
@[simp] theorem dampedSteadyState_apply (D L : Matrix n n ℝ) (f₀ : n → ℝ) (i : n) :
    dampedSteadyState D L f₀ i = ((D - L)⁻¹ *ᵥ f₀) i := by rfl

/-- Unique steady-state characterization $(\mathsf{L} - \mathsf{D})\mathbf{q} + \mathbf{f}_0 =
\mathbf{0} \iff \mathbf{q} = (\mathsf{D} - \mathsf{L})^{-1}\mathbf{f}_0$. -/
theorem damped_equilibrium_iff {D L : Matrix n n ℝ} (hD : D.PosDef) (hL : Lᵀ = -L) (f₀ q : n → ℝ) :
    (L - D) *ᵥ q + f₀ = 0 ↔ q = dampedSteadyState D L f₀ := by
  have hdet : IsUnit (D - L).det :=
    (Matrix.isUnit_iff_isUnit_det (D - L)).mp (isUnit_sub_of_posDef_of_skew hD hL)
  rw [← neg_sub D L, neg_mulVec, neg_add_eq_zero, dampedSteadyState_def]
  exact ⟨fun h ↦ by rw [← h, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec],
    fun h ↦ by rw [h, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]⟩

/-- Quadratic Lyapunov energy $\frac{1}{2}\|\mathbf{q} - \mathbf{q}^*\|_2^2$. -/
noncomputable def dampedLyapunovEnergy (D L : Matrix n n ℝ) (f₀ q : n → ℝ) : ℝ :=
  (2⁻¹ : ℝ) * dotProduct (q - dampedSteadyState D L f₀) (q - dampedSteadyState D L f₀)
theorem dampedLyapunovEnergy_def (D L : Matrix n n ℝ) (f₀ q : n → ℝ) :
    dampedLyapunovEnergy D L f₀ q = (2⁻¹ : ℝ) *
      dotProduct (q - dampedSteadyState D L f₀) (q - dampedSteadyState D L f₀) := by rfl
@[simp] theorem dampedLyapunovEnergy_apply (D L : Matrix n n ℝ) (f₀ q : n → ℝ) :
    dampedLyapunovEnergy D L f₀ q = (2⁻¹ : ℝ) *
      dotProduct (q - dampedSteadyState D L f₀) (q - dampedSteadyState D L f₀) := by rfl

/-- Strict Lyapunov decay of $\mathbf{q}(t) - \mathbf{q}^*$ along $\dot{\mathbf{q}} =
(\mathsf{L} - \mathsf{D})\mathbf{q} + \mathbf{f}_0$ (`\label{sec:S6}`). -/
theorem hasDerivAt_dampedLyapunovEnergy {D L : Matrix n n ℝ} (hD : D.PosDef) (hL : Lᵀ = -L)
    {f₀ : n → ℝ} {q : ℝ → n → ℝ} {t : ℝ} (hq : HasDerivAt q ((L - D) *ᵥ q t + f₀) t) :
    HasDerivAt (fun s ↦ dampedLyapunovEnergy D L f₀ (q s))
      (-dotProduct (q t - dampedSteadyState D L f₀) (D *ᵥ (q t - dampedSteadyState D L f₀))) t ∧
      (q t ≠ dampedSteadyState D L f₀ → -dotProduct (q t - dampedSteadyState D L f₀)
        (D *ᵥ (q t - dampedSteadyState D L f₀)) < 0) := by
  let qStar := dampedSteadyState D L f₀
  have heq0 : (L - D) *ᵥ qStar + f₀ = 0 := (damped_equilibrium_iff hD hL f₀ qStar).mpr rfl
  have hrhs_err : (L - D) *ᵥ q t + f₀ = (L - D) *ᵥ (q t - qStar) := by
    rw [mulVec_sub, show f₀ = -((L - D) *ᵥ qStar) from eq_neg_of_add_eq_zero_right heq0]; abel
  have hcoord := hasDerivAt_pi.mp (show HasDerivAt (fun s ↦ q s - qStar)
    ((L - D) *ᵥ (q t - qStar)) t by simpa [hrhs_err] using hq.sub_const qStar)
  have hdot := HasDerivAt.const_mul (2⁻¹ : ℝ)
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hcoord i).fun_mul (hcoord i))
  have hsimp : (2⁻¹ : ℝ) * (∑ i : n, (((L - D) *ᵥ (q t - qStar)) i * (q t - qStar) i +
      (q t - qStar) i * ((L - D) *ᵥ (q t - qStar)) i)) =
      -dotProduct (q t - qStar) (D *ᵥ (q t - qStar)) := by
    have htwo : (∑ i : n, (((L - D) *ᵥ (q t - qStar)) i * (q t - qStar) i +
        (q t - qStar) i * ((L - D) *ᵥ (q t - qStar)) i)) =
        2 * dotProduct (q t - qStar) ((L - D) *ᵥ (q t - qStar)) := by
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [htwo, sub_mulVec, dotProduct_sub, dotProduct_mulVec_self_eq_zero_of_skew hL]; ring
  refine ⟨by simpa only [dampedLyapunovEnergy_def, dotProduct, qStar, hsimp] using hdot,
    fun hne ↦ ?_⟩
  linarith [show 0 < dotProduct (q t - qStar) (D *ᵥ (q t - qStar)) by
    simpa using hD.re_dotProduct_pos (sub_ne_zero.mpr hne)]
end BoundaryWorkAndDamping

end Papers.arxiv_2607_18995
