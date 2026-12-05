module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import PaperLib.Combinatorics.MixedGraph.HermitianSpectrum
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Tushar Parab, Tarkeshwar Singh,
   Mukesh Kumar Nagar, "On Spectra of $\mathbb{T}$-Gain Digraphs", arXiv:2608.23655,
   https://arxiv.org/abs/2608.23655. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Basic Definitions, Switching, and Cycle Balance for $\mathbb{T}$-Gain Digraphs

This module formalizes the Section 2 foundations from
*"On Spectra of $\mathbb{T}$-Gain Digraphs"* (`arXiv:2608.23655`):

- `TGainDigraph V`: loopless underlying digraph $D = (V, \mathcal{A})$ equipped with a gain
  function $\varphi : \mathcal{A} \to \mathbb{T}$ (canonically normalized to `1` off arcs).
- `gainAdjMatrix` (Definition 2.1): $A(\Phi)_{ij} = \varphi(v_i, v_j)$ if
  $(v_i, v_j) \in \mathcal{A}$ and $0$ otherwise.
- `IsSymmetricGain` (Section 2) and its equivalence with `IsHermitian (gainAdjMatrix Φ)`.
- `exRunning` (Example 2.2): the 3-vertex non-Hermitian running example.
- Walk and cycle gains (`listGain`, `arrowWalkGain`, `cycleGain`), cycle balance
  (`IsCycleBalanced`), cycle antibalance (`IsCycleAntibalanced`), and negation `-Φ`.
- Switching `switch`, switching equivalence `IsSwitchingEquiv`, potentials `IsPotential`,
  diagonal unitary matrix `switchMatrix`, and conjugation
  $A(\Phi^{\sigma}) = S\,A(\Phi)\,S^{-1}$ (Definition 2.3 and Section 2), together with the
  counterexample `switch_inv_potential_counterexample` documenting line 160's $\overline{\psi}$
  vs $\psi$ convention.
- Cospectrality `AreCospectral` / `AreCospectralHet` and spectral radius `specRadius`.
-/

@[expose] public section

open Finset Function Complex
open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2608_23655

section GainDigraph

/-- A $\mathbb{T}$-gain digraph $\Phi = (D, \varphi)$ consists of a loopless underlying digraph
$D$ together with a gain map $\varphi : \mathcal{A}(D) \to \mathbb{T}$, canonically represented on
`V × V` with `1` outside the arc set. -/
@[ext]
structure TGainDigraph (V : Type*) where
  /-- The underlying digraph `D`. -/
  digraph : Digraph V
  /-- Standing assumption from Section 1: all digraphs are loopless. -/
  loopless : digraph.IsLoopless
  /-- Gain assignment `φ u v ∈ ℂ` with `‖φ u v‖ = 1` on pairs `(u, v)`. -/
  gain : V → V → Circle
  /-- Canonical normalization to `1` on non-arcs so structure equality matches arc gains. -/
  gain_of_not_adj : ∀ ⦃u v : V⦄, ¬ digraph.Adj u v → gain u v = 1

variable {V : Type*}

/-- Arc-only extensionality for `TGainDigraph V`. -/
theorem TGainDigraph.ext_on_adj {Φ₁ Φ₂ : TGainDigraph V} (hd : Φ₁.digraph = Φ₂.digraph)
    (hg : ∀ ⦃u v : V⦄, Φ₁.digraph.Adj u v → Φ₁.gain u v = Φ₂.gain u v) : Φ₁ = Φ₂ := by
  refine TGainDigraph.ext hd (funext fun u ↦ funext fun v ↦ ?_)
  by_cases hadj : Φ₁.digraph.Adj u v
  · exact hg hadj
  · have hadj₂ : ¬ Φ₂.digraph.Adj u v := hd ▸ hadj
    rw [Φ₁.gain_of_not_adj hadj, Φ₂.gain_of_not_adj hadj₂]

/-- Construct a `TGainDigraph` from a loopless digraph and any function `V → V → Circle`,
normalizing off-arcs to `1`. -/
noncomputable def TGainDigraph.ofFun (D : Digraph V) (hD : D.IsLoopless) (φ : V → V → Circle) :
    TGainDigraph V where
  digraph := D
  loopless := hD
  gain u v := by classical exact if D.Adj u v then φ u v else 1
  gain_of_not_adj u v h := by classical simp [h]

@[simp]
theorem TGainDigraph.ofFun_digraph (D : Digraph V) (hD : D.IsLoopless) (φ : V → V → Circle) :
    (TGainDigraph.ofFun D hD φ).digraph = D := rfl

@[simp]
theorem TGainDigraph.ofFun_gain_of_adj {D : Digraph V} (hD : D.IsLoopless) (φ : V → V → Circle)
    {u v : V} (h : D.Adj u v) : (TGainDigraph.ofFun D hD φ).gain u v = φ u v := by
  classical simp [TGainDigraph.ofFun, h]

theorem TGainDigraph.ofFun_gain_apply (D : Digraph V) (hD : D.IsLoopless) (φ : V → V → Circle)
    [DecidableRel D.Adj] (u v : V) :
    (TGainDigraph.ofFun D hD φ).gain u v = if D.Adj u v then φ u v else 1 := by
  classical
  simp only [TGainDigraph.ofFun]
  split_ifs <;> rfl

/-- The all-ones $\mathbb{T}$-gain digraph $(D, \mathbf{1})$ attached to a loopless digraph `D`. -/
noncomputable def TGainDigraph.trivial (D : Digraph V) (hD : D.IsLoopless) : TGainDigraph V where
  digraph := D
  loopless := hD
  gain := fun _ _ ↦ 1
  gain_of_not_adj _ _ _ := rfl

@[simp]
theorem TGainDigraph.trivial_digraph (D : Digraph V) (hD : D.IsLoopless) :
    (TGainDigraph.trivial D hD).digraph = D := rfl

@[simp]
theorem TGainDigraph.trivial_gain (D : Digraph V) (hD : D.IsLoopless) (u v : V) :
    (TGainDigraph.trivial D hD).gain u v = 1 := rfl

/-- Constant-gain $\mathbb{T}$-gain digraph $(D, \mu \cdot \mathbf{1})$. -/
noncomputable def TGainDigraph.const (D : Digraph V) (hD : D.IsLoopless) (μ : Circle) :
    TGainDigraph V :=
  TGainDigraph.ofFun D hD (fun _ _ ↦ μ)

@[simp]
theorem TGainDigraph.const_digraph (D : Digraph V) (hD : D.IsLoopless) (μ : Circle) :
    (TGainDigraph.const D hD μ).digraph = D := rfl

@[simp]
theorem TGainDigraph.const_gain_of_adj {D : Digraph V} (hD : D.IsLoopless) (μ : Circle)
    {u v : V} (h : D.Adj u v) : (TGainDigraph.const D hD μ).gain u v = μ :=
  TGainDigraph.ofFun_gain_of_adj hD (fun _ _ ↦ μ) h

@[simp]
theorem const_one_eq_trivial (D : Digraph V) (hD : D.IsLoopless) :
    TGainDigraph.const D hD 1 = TGainDigraph.trivial D hD := by
  refine TGainDigraph.ext_on_adj rfl fun u v h ↦ ?_
  have h' : D.Adj u v := h
  rw [TGainDigraph.const_gain_of_adj hD 1 h', TGainDigraph.trivial_gain]

/-- Negating every arc gain of $\Phi = (D, \varphi)$ produces $-\Phi = (D, -\varphi)$. -/
noncomputable instance : Neg (TGainDigraph V) where
  neg Φ := TGainDigraph.ofFun Φ.digraph Φ.loopless (fun u v ↦ -Φ.gain u v)

@[simp]
theorem neg_digraph (Φ : TGainDigraph V) : (-Φ).digraph = Φ.digraph := rfl

@[simp]
theorem neg_gain_of_adj {Φ : TGainDigraph V} {u v : V} (h : Φ.digraph.Adj u v) :
    (-Φ).gain u v = -Φ.gain u v :=
  TGainDigraph.ofFun_gain_of_adj Φ.loopless (fun a b ↦ -Φ.gain a b) h

@[simp]
theorem neg_neg_gainDigraph (Φ : TGainDigraph V) : -(-Φ) = Φ := by
  refine TGainDigraph.ext_on_adj rfl fun u v h ↦ ?_
  have h1 : Φ.digraph.Adj u v := h
  have h2 : (-Φ).digraph.Adj u v := h1
  rw [@neg_gain_of_adj _ (-Φ) u v h2, @neg_gain_of_adj _ Φ u v h1, neg_neg]

/-- Definition 2.1 (`def:gainmatrix`): the gain adjacency matrix $A(\Phi) \in M_n(\mathbb{C})$ with
`A(Φ) i j = φ(v_i, v_j)` when `(v_i, v_j) ∈ A` and `0` otherwise. -/
noncomputable def gainAdjMatrix (Φ : TGainDigraph V) : Matrix V V ℂ := by
  classical exact Matrix.of fun i j ↦ if Φ.digraph.Adj i j then (Φ.gain i j : ℂ) else 0

theorem gainAdjMatrix_def (Φ : TGainDigraph V) :
    gainAdjMatrix Φ = by
      classical exact Matrix.of fun i j ↦ if Φ.digraph.Adj i j then (Φ.gain i j : ℂ) else 0 :=
  rfl

@[simp]
theorem gainAdjMatrix_apply (Φ : TGainDigraph V) [DecidableRel Φ.digraph.Adj] (i j : V) :
    gainAdjMatrix Φ i j = if Φ.digraph.Adj i j then (Φ.gain i j : ℂ) else 0 := by
  classical
  simp only [gainAdjMatrix, Matrix.of_apply]
  split_ifs <;> rfl

theorem gainAdjMatrix_apply_of_adj {Φ : TGainDigraph V} {i j : V} (h : Φ.digraph.Adj i j) :
    gainAdjMatrix Φ i j = (Φ.gain i j : ℂ) := by
  classical simp [h]

theorem gainAdjMatrix_apply_of_not_adj {Φ : TGainDigraph V} {i j : V} (h : ¬ Φ.digraph.Adj i j) :
    gainAdjMatrix Φ i j = 0 := by
  classical simp [h]

@[simp]
theorem gainAdjMatrix_diag (Φ : TGainDigraph V) (i : V) : gainAdjMatrix Φ i i = 0 :=
  gainAdjMatrix_apply_of_not_adj (Φ.loopless i)

@[simp]
theorem gainAdjMatrix_trivial (D : Digraph V) (hD : D.IsLoopless) :
    gainAdjMatrix (TGainDigraph.trivial D hD) = D.adjMatrix ℂ := by
  classical
  ext i j
  rw [D.adjMatrix_apply]
  by_cases h : D.Adj i j
  · rw [gainAdjMatrix_apply_of_adj h, TGainDigraph.trivial_gain, Circle.coe_one,
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  · rw [gainAdjMatrix_apply_of_not_adj h, ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]

@[simp]
theorem gainAdjMatrix_const (D : Digraph V) (hD : D.IsLoopless) (μ : Circle) :
    gainAdjMatrix (TGainDigraph.const D hD μ) = (μ : ℂ) • D.adjMatrix ℂ := by
  classical
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, D.adjMatrix_apply]
  by_cases h : D.Adj i j
  · rw [gainAdjMatrix_apply_of_adj h, TGainDigraph.const_gain_of_adj hD μ h,
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), mul_one]
  · rw [gainAdjMatrix_apply_of_not_adj h, ite_eq_right_iff.mpr (fun hn ↦ absurd hn h), mul_zero]

@[simp]
theorem gainAdjMatrix_neg (Φ : TGainDigraph V) :
    gainAdjMatrix (-Φ) = -gainAdjMatrix Φ := by
  classical
  ext i j
  rw [Matrix.neg_apply]
  by_cases h : Φ.digraph.Adj i j
  · have h' : (-Φ).digraph.Adj i j := h
    rw [gainAdjMatrix_apply_of_adj h', gainAdjMatrix_apply_of_adj h, neg_gain_of_adj h,
      Circle.coe_neg]
  · have h' : ¬ (-Φ).digraph.Adj i j := h
    rw [gainAdjMatrix_apply_of_not_adj h', gainAdjMatrix_apply_of_not_adj h, neg_zero]

/-- Every entry of `gainAdjMatrix Φ` has modulus `1` on arcs and `0` on non-arcs, so
`‖gainAdjMatrix Φ i j‖ = Φ.digraph.adjMatrix ℝ i j`. -/
@[simp]
theorem norm_gainAdjMatrix_apply (Φ : TGainDigraph V) (i j : V) :
    ‖gainAdjMatrix Φ i j‖ = Φ.digraph.adjMatrix ℝ i j := by
  classical
  rw [gainAdjMatrix_apply, Φ.digraph.adjMatrix_apply]
  split_ifs with h <;> simp

/-- Spectral radius $\rho(M) = \max \{|\lambda| : \lambda \in \mathrm{spec}(M)\}$ of a finite
complex matrix, packaged as a nonnegative real number. -/
noncomputable def specRadius [Fintype V] (M : Matrix V V ℂ) : ℝ :=
  (spectralRadius ℂ M).toReal

theorem specRadius_def [Fintype V] (M : Matrix V V ℂ) :
    specRadius M = (spectralRadius ℂ M).toReal := rfl

theorem specRadius_nonneg [Fintype V] (M : Matrix V V ℂ) :
    0 ≤ specRadius M :=
  ENNReal.toReal_nonneg

/-- Two matrices $M, N \in M_n(\mathbb{C})$ are cospectral when they have the same characteristic
polynomial (equivalently, the same multiset of complex eigenvalues counted with algebraic
multiplicity). -/
def AreCospectral [Fintype V] [DecidableEq V] (M N : Matrix V V ℂ) : Prop :=
  M.charpoly = N.charpoly

theorem areCospectral_def [Fintype V] [DecidableEq V] (M N : Matrix V V ℂ) :
    AreCospectral M N ↔ M.charpoly = N.charpoly := Iff.rfl

@[simp]
theorem areCospectral_iff [Fintype V] [DecidableEq V] (M N : Matrix V V ℂ) :
    AreCospectral M N ↔ M.charpoly = N.charpoly := Iff.rfl

theorem areCospectral_iff_roots_eq [Fintype V] [DecidableEq V] (M N : Matrix V V ℂ) :
    AreCospectral M N ↔ M.charpoly.roots = N.charpoly.roots := by
  refine ⟨fun h ↦ by rw [areCospectral_iff] at h; rw [h], fun h ↦ ?_⟩
  have hsplitM := IsAlgClosed.splits M.charpoly
  have hsplitN := IsAlgClosed.splits N.charpoly
  rw [areCospectral_iff, hsplitM.eq_prod_roots_of_monic M.charpoly_monic,
    hsplitN.eq_prod_roots_of_monic N.charpoly_monic, h]

/-- Heterogeneous cospectrality comparing characteristic polynomials over `ℂ` across possibly
different finite vertex types (used e.g. in Corollary 4.5). -/
def AreCospectralHet {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : Matrix V V ℂ) (N : Matrix W W ℂ) : Prop :=
  M.charpoly = N.charpoly

theorem areCospectralHet_def {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : Matrix V V ℂ) (N : Matrix W W ℂ) :
    AreCospectralHet M N ↔ M.charpoly = N.charpoly := Iff.rfl

@[simp]
theorem areCospectralHet_iff {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (M : Matrix V V ℂ) (N : Matrix W W ℂ) :
    AreCospectralHet M N ↔ M.charpoly = N.charpoly := Iff.rfl

theorem areCospectralHet_self_iff [Fintype V] [DecidableEq V] (M N : Matrix V V ℂ) :
    AreCospectralHet M N ↔ AreCospectral M N := Iff.rfl

/-- A $\mathbb{T}$-gain digraph $\Phi$ is *symmetric* if whenever $(u, v) \in \mathcal{A}$,
$(v, u) \in \mathcal{A}$ and $\varphi(v, u) = \overline{\varphi(u, v)} = \varphi(u, v)^{-1}$. -/
def IsSymmetricGain (Φ : TGainDigraph V) : Prop :=
  ∀ ⦃u v : V⦄, Φ.digraph.Adj u v → Φ.digraph.Adj v u ∧ Φ.gain v u = (Φ.gain u v)⁻¹

theorem isSymmetricGain_def (Φ : TGainDigraph V) :
    IsSymmetricGain Φ ↔
      ∀ ⦃u v : V⦄, Φ.digraph.Adj u v → Φ.digraph.Adj v u ∧ Φ.gain v u = (Φ.gain u v)⁻¹ :=
  Iff.rfl

theorem IsSymmetricGain.isSymmetric {Φ : TGainDigraph V} (h : IsSymmetricGain Φ) :
    Φ.digraph.IsSymmetric := fun _ _ huv ↦ (h huv).1

theorem isSymmetricGain_iff_isHermitian (Φ : TGainDigraph V) :
    IsSymmetricGain Φ ↔ (gainAdjMatrix Φ).IsHermitian := by
  classical
  constructor
  · intro h
    ext u v
    rw [Matrix.conjTranspose_apply]
    by_cases huv : Φ.digraph.Adj u v
    · obtain ⟨hvu, hgain⟩ := h huv
      rw [gainAdjMatrix_apply_of_adj hvu, gainAdjMatrix_apply_of_adj huv, hgain,
        Circle.coe_inv_eq_conj, starRingEnd_apply, star_star]
    · have hvu : ¬ Φ.digraph.Adj v u := fun hba ↦ huv (h hba).1
      rw [gainAdjMatrix_apply_of_not_adj hvu, gainAdjMatrix_apply_of_not_adj huv, star_zero]
  · intro h u v huv
    have hij := congrFun (congrFun h v) u
    rw [Matrix.conjTranspose_apply] at hij
    by_cases hvu : Φ.digraph.Adj v u
    · refine ⟨hvu, Circle.ext ?_⟩
      rw [gainAdjMatrix_apply_of_adj huv, gainAdjMatrix_apply_of_adj hvu] at hij
      rw [Circle.coe_inv_eq_conj, starRingEnd_apply]
      exact hij.symm
    · rw [gainAdjMatrix_apply_of_adj huv, gainAdjMatrix_apply_of_not_adj hvu] at hij
      have hzero : (Φ.gain u v : ℂ) = 0 := star_eq_zero.mp hij
      exact absurd hzero (Φ.gain u v).coe_ne_zero

end GainDigraph

section Example22

/-- Underlying digraph of Example 2.2 (`ex:running`): vertices `Fin 3` (`v₁ = 0`, `v₂ = 1`,
`v₃ = 2`) and arcs `0 → 1`, `1 → 2`, `2 → 0`, `1 → 0`. -/
def exRunningDigraph : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 0)

theorem exRunningDigraph_loopless : exRunningDigraph.IsLoopless := by
  intro v hv
  fin_cases v <;> simp [exRunningDigraph] at hv

/-- Imaginary unit `i = exp (π/2)` as a member of `Circle`. -/
noncomputable def circleI : Circle := Circle.exp (Real.pi / 2)

@[simp]
theorem circleI_coe : (circleI : ℂ) = Complex.I := by
  rw [circleI, Circle.coe_exp, Complex.exp_mul_I]
  simp

/-- Primitive cube root of unity `ω = exp (2πi / 3)` in `Circle`. -/
noncomputable def omegaThree : Circle := Circle.exp (2 * Real.pi / 3)

theorem omegaThree_sq_eq_inv : omegaThree ^ 2 = omegaThree⁻¹ := by
  apply Circle.ext
  rw [Circle.coe_pow, Circle.coe_inv_eq_conj, omegaThree, Circle.coe_exp]
  rw [← Complex.exp_nat_mul]
  have harg : ((2 : ℕ) : ℂ) * ((↑(2 * Real.pi / 3) : ℂ) * Complex.I) =
      (2 * Real.pi * Complex.I) - (↑(2 * Real.pi / 3) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div]
  rw [← Circle.coe_exp, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

/-- Arc gain assignment for Example 2.2 (`ex:running`). -/
noncomputable def exRunningGain (i j : Fin 3) : Circle :=
  if i = 0 ∧ j = 1 then circleI
  else if i = 1 ∧ j = 2 then omegaThree
  else if i = 1 ∧ j = 0 then omegaThree ^ 2
  else 1

/-- Example 2.2 (`ex:running`): a non-Hermitian $\mathbb{T}$-gain digraph on `Fin 3` with
$\varphi(v_1, v_2) = \mathrm{i}$, $\varphi(v_2, v_3) = \omega$, $\varphi(v_3, v_1) = 1$, and
$\varphi(v_2, v_1) = \omega^2$. -/
noncomputable def exRunning : TGainDigraph (Fin 3) :=
  TGainDigraph.ofFun exRunningDigraph exRunningDigraph_loopless exRunningGain

theorem exRunning_not_isHermitian : ¬ (gainAdjMatrix exRunning).IsHermitian := by
  intro h
  have h12 := congrFun (congrFun h 2) 1
  rw [Matrix.conjTranspose_apply] at h12
  have hadj12 : exRunning.digraph.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hnot21 : ¬ exRunning.digraph.Adj 2 1 := by simp [exRunning, exRunningDigraph]
  rw [gainAdjMatrix_apply_of_adj hadj12, gainAdjMatrix_apply_of_not_adj hnot21] at h12
  have hzero : (exRunning.gain 1 2 : ℂ) = 0 := star_eq_zero.mp h12
  exact (exRunning.gain 1 2).coe_ne_zero hzero

theorem exRunning_entry_checks :
    gainAdjMatrix exRunning 0 1 = Complex.I ∧
    gainAdjMatrix exRunning 1 2 = (omegaThree : ℂ) ∧
    gainAdjMatrix exRunning 2 0 = 1 ∧
    gainAdjMatrix exRunning 1 0 = (omegaThree : ℂ) ^ 2 := by
  have h01 : exRunningDigraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : exRunningDigraph.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h20 : exRunningDigraph.Adj 2 0 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h10 : exRunningDigraph.Adj 1 0 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gainAdjMatrix_apply_of_adj h01, exRunning, TGainDigraph.ofFun_gain_of_adj _ _ h01]
    simp [exRunningGain]
  · rw [gainAdjMatrix_apply_of_adj h12, exRunning, TGainDigraph.ofFun_gain_of_adj _ _ h12]
    simp [exRunningGain]
  · rw [gainAdjMatrix_apply_of_adj h20, exRunning, TGainDigraph.ofFun_gain_of_adj _ _ h20]
    simp [exRunningGain]
  · rw [gainAdjMatrix_apply_of_adj h10, exRunning, TGainDigraph.ofFun_gain_of_adj _ _ h10]
    simp [exRunningGain]

end Example22

section WalksCyclesAndSwitching

variable {V : Type*}

/-- Gain $\varphi(W) = \prod_{s=0}^{k-1} \varphi(v_{i_s}, v_{i_{s+1}}) \in \mathbb{T}$ along a
vertex list `W` (representing a walk $v_{i_0} \to \cdots \to v_{i_k}$). -/
noncomputable def listGain (φ : V → V → Circle) : List V → Circle
  | [] => 1
  | [_] => 1
  | u :: v :: rest => φ u v * listGain φ (v :: rest)

@[simp]
theorem listGain_nil (φ : V → V → Circle) : listGain φ [] = 1 := rfl

@[simp]
theorem listGain_singleton (φ : V → V → Circle) (v : V) : listGain φ [v] = 1 := rfl

@[simp]
theorem listGain_cons_cons (φ : V → V → Circle) (u v : V) (rest : List V) :
    listGain φ (u :: v :: rest) = φ u v * listGain φ (v :: rest) := rfl

theorem listGain_append_cons (φ : V → V → Circle) (L₁ L₂ : List V) (v : V) :
    listGain φ (L₁ ++ v :: L₂) = listGain φ (L₁ ++ [v]) * listGain φ (v :: L₂) := by
  induction L₁ with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      change listGain φ (a :: b :: (t' ++ v :: L₂)) =
        listGain φ (a :: b :: (t' ++ [v])) * listGain φ (v :: L₂)
      rw [listGain_cons_cons, listGain_cons_cons]
      have ih' : listGain φ (b :: (t' ++ v :: L₂)) =
          listGain φ (b :: (t' ++ [v])) * listGain φ (v :: L₂) := ih
      rw [ih', mul_assoc]

theorem listGain_congr {φ ψ : V → V → Circle} {D : Digraph V} :
    ∀ {L : List V}, L.IsChain D.Adj →
      (∀ ⦃u v : V⦄, D.Adj u v → φ u v = ψ u v) → listGain φ L = listGain ψ L
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | u :: v :: rest, hch, hfg => by
    obtain ⟨huv, hrest⟩ := List.isChain_cons_cons.mp hch
    rw [listGain_cons_cons, listGain_cons_cons, hfg huv, listGain_congr hrest hfg]

/-- Multiplicativity along an `ArrowWalk` in `Φ.digraph`. -/
noncomputable def arrowWalkGain (Φ : TGainDigraph V) {u v : V}
    (p : TauCeti.ArrowWalk Φ.digraph.AdjHom u v) : Circle :=
  @Quiver.Path.rec V ⟨Φ.digraph.AdjHom⟩ u (fun _ _ ↦ Circle) 1
    (fun {b c} _ _ ih ↦ ih * Φ.gain b c) v p

@[simp]
theorem arrowWalkGain_nil (Φ : TGainDigraph V) (u : V) :
    arrowWalkGain Φ (TauCeti.ArrowWalk.nil u) = 1 := rfl

@[simp]
theorem arrowWalkGain_cons (Φ : TGainDigraph V) {a b c : V}
    (p : TauCeti.ArrowWalk Φ.digraph.AdjHom a b) (e : Φ.digraph.AdjHom b c) :
    arrowWalkGain Φ (p.cons e) = arrowWalkGain Φ p * Φ.gain b c := rfl

theorem arrowWalkGain_comp (Φ : TGainDigraph V) {a b c : V}
    (p : TauCeti.ArrowWalk Φ.digraph.AdjHom a b)
    (q : TauCeti.ArrowWalk Φ.digraph.AdjHom b c) :
    arrowWalkGain Φ (p.comp q) = arrowWalkGain Φ p * arrowWalkGain Φ q := by
  induction q with
  | nil => simp
  | @cons _ _ q' e ih =>
    change arrowWalkGain Φ ((p.comp q').cons e) = _
    rw [arrowWalkGain_cons, arrowWalkGain_cons, ih, mul_assoc]

theorem listGain_vertices_eq_arrowWalkGain (Φ : TGainDigraph V) :
    ∀ {a b : V} (p : TauCeti.ArrowWalk Φ.digraph.AdjHom a b),
      listGain Φ.gain p.vertices = arrowWalkGain Φ p := by
  intro a b p
  let _ : Quiver V := ⟨Φ.digraph.AdjHom⟩
  induction p with
  | nil => rw [TauCeti.ArrowWalk.vertices_nil, listGain_singleton, arrowWalkGain_nil]
  | @cons u v q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, arrowWalkGain_cons, ← ih]
    clear ih e
    induction q with
    | nil =>
      rw [TauCeti.ArrowWalk.vertices_nil, List.singleton_append, listGain_cons_cons,
        listGain_singleton, listGain_singleton, one_mul, mul_one]
    | @cons x y q' e' _ =>
      have hcat : (q'.cons e').vertices ++ [v] = q'.vertices ++ y :: [v] := by
        rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.append_assoc]
        rfl
      have hverts : q'.vertices ++ [y] = (q'.cons e').vertices := by
        rw [Quiver.Path.vertices_cons, List.concat_eq_append]
      rw [hcat, listGain_append_cons, hverts]
      simp

/-- Gain $\varphi(C)$ around a directed cycle `C : List V` (with closing arc from `C.getLast` back
to `C.head`): equals $\prod_{s=0}^{k-1} \varphi(v_s, v_{s+1})$ around `C ++ [C.head]`. -/
noncomputable def cycleGain (Φ : TGainDigraph V) (C : List V) : Circle :=
  match C with
  | [] => 1
  | v :: _ => listGain Φ.gain (C ++ [v])

@[simp]
theorem cycleGain_nil (Φ : TGainDigraph V) : cycleGain Φ [] = 1 := rfl

@[simp]
theorem cycleGain_cons (Φ : TGainDigraph V) (v : V) (rest : List V) :
    cycleGain Φ (v :: rest) = listGain Φ.gain ((v :: rest) ++ [v]) := rfl

theorem cycleGain_singleton (Φ : TGainDigraph V) (v : V) :
    cycleGain Φ [v] = Φ.gain v v := by
  simp [cycleGain_cons]

theorem cycleGain_rotate_one (Φ : TGainDigraph V) (u : V) (rest : List V) :
    cycleGain Φ (rest ++ [u]) = cycleGain Φ (u :: rest) := by
  cases rest with
  | nil => simp
  | cons v t =>
    simp only [cycleGain_cons, List.cons_append]
    have h1 : listGain Φ.gain (u :: v :: (t ++ [u])) =
        Φ.gain u v * listGain Φ.gain (v :: (t ++ [u])) := by
      rw [listGain_cons_cons]
    have h2 : listGain Φ.gain (v :: (t ++ [u] ++ [v])) =
        listGain Φ.gain (v :: (t ++ [u])) * Φ.gain u v := by
      have h := listGain_append_cons Φ.gain (v :: t) [v] u
      change listGain Φ.gain (v :: (t ++ u :: [v])) =
        listGain Φ.gain (v :: (t ++ [u])) * listGain Φ.gain (u :: [v]) at h
      simp only [listGain_cons_cons, listGain_singleton, mul_one] at h
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
    rw [h2, h1, mul_comm]

private theorem cycleGain_rotate (Φ : TGainDigraph V) (k : ℕ) :
    ∀ C : List V, cycleGain Φ (C.rotate k) = cycleGain Φ C := by
  induction k with
  | zero => intro C; simp
  | succ k ih =>
    intro C
    cases C with
    | nil => simp
    | cons a l =>
      rw [List.rotate_cons_succ, ih (l ++ [a]), cycleGain_rotate_one]

theorem cycleGain_isRotated (Φ : TGainDigraph V) {C₁ C₂ : List V} (h : C₁ ~r C₂) :
    cycleGain Φ C₁ = cycleGain Φ C₂ := by
  obtain ⟨k, _, hrot⟩ := List.isRotated_iff_mod.mp h
  rw [← hrot, cycleGain_rotate]

/-- Definition in Section 2: a $\mathbb{T}$-gain digraph $\Phi$ is *cycle balanced* if every
directed cycle of $D$ has gain $1$. -/
def IsCycleBalanced (Φ : TGainDigraph V) : Prop :=
  ∀ C : List V, Φ.digraph.IsDirectedCycle C → cycleGain Φ C = 1

theorem isCycleBalanced_def (Φ : TGainDigraph V) :
    IsCycleBalanced Φ ↔ ∀ C : List V, Φ.digraph.IsDirectedCycle C → cycleGain Φ C = 1 :=
  Iff.rfl

@[simp]
theorem isCycleBalanced_iff (Φ : TGainDigraph V) :
    IsCycleBalanced Φ ↔ ∀ C : List V, Φ.digraph.IsDirectedCycle C → cycleGain Φ C = 1 :=
  Iff.rfl

/-- Definition in Section 2: a $\mathbb{T}$-gain digraph $\Phi$ is *cycle antibalanced* if every
directed cycle $C$ of $D$ has gain $(-1)^{\ell(C)}$. -/
def IsCycleAntibalanced (Φ : TGainDigraph V) : Prop :=
  ∀ C : List V, Φ.digraph.IsDirectedCycle C → cycleGain Φ C = (-1 : Circle) ^ C.length

theorem isCycleAntibalanced_def (Φ : TGainDigraph V) :
    IsCycleAntibalanced Φ ↔
      ∀ C : List V, Φ.digraph.IsDirectedCycle C → cycleGain Φ C = (-1 : Circle) ^ C.length :=
  Iff.rfl

@[simp]
theorem isCycleAntibalanced_iff (Φ : TGainDigraph V) :
    IsCycleAntibalanced Φ ↔
      ∀ C : List V, Φ.digraph.IsDirectedCycle C → cycleGain Φ C = (-1 : Circle) ^ C.length :=
  Iff.rfl

/-- Helper: if `C` is a directed cycle in `D`, then `C ++ [C.head]` is chained by `D.Adj`. -/
theorem isChain_append_head_of_isDirectedCycle {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) :
    (C ++ [C.head hC.ne_nil]).IsChain D.Adj := by
  rw [List.isChain_append]
  refine ⟨hC.isChain, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
  have hx' : x = C.getLast hC.ne_nil := by
    rw [List.getLast?_eq_some_getLast hC.ne_nil] at hx
    exact (Option.some.inj hx).symm
  have hy' : y = C.head hC.ne_nil := by simpa using hy.symm
  rw [hx', hy']
  exact hC.adj_getLast_head

theorem cycleGain_neg_of_isDirectedCycle (Φ : TGainDigraph V) {C : List V}
    (hC : Φ.digraph.IsDirectedCycle C) :
    cycleGain (-Φ) C = (-1 : Circle) ^ C.length * cycleGain Φ C := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons v rest =>
    simp only [cycleGain_cons, List.length_cons]
    have hch : ((v :: rest) ++ [v]).IsChain Φ.digraph.Adj :=
      isChain_append_head_of_isDirectedCycle hC
    have heq : listGain (-Φ).gain ((v :: rest) ++ [v]) =
        listGain (fun a b ↦ -Φ.gain a b) ((v :: rest) ++ [v]) :=
      listGain_congr hch (fun _ _ h ↦ neg_gain_of_adj h)
    rw [heq]
    suffices ∀ (a : V) (L : List V),
        listGain (fun x y ↦ -Φ.gain x y) (a :: L) =
          (-1 : Circle) ^ L.length * listGain Φ.gain (a :: L) by
      simpa [List.cons_append] using this v (rest ++ [v])
    intro a L
    induction L generalizing a with
    | nil => simp
    | cons b t ih =>
      simp only [List.length_cons]
      have h1 : listGain (fun x y ↦ -Φ.gain x y) (a :: b :: t) =
          (-Φ.gain a b) * listGain (fun x y ↦ -Φ.gain x y) (b :: t) := rfl
      rw [h1, ih b, ← neg_one_mul (Φ.gain a b), listGain_cons_cons, pow_succ]
      ac_rfl

theorem isCycleAntibalanced_iff_neg_isCycleBalanced (Φ : TGainDigraph V) :
    IsCycleAntibalanced Φ ↔ IsCycleBalanced (-Φ) := by
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · rw [cycleGain_neg_of_isDirectedCycle Φ hC, h C hC, ← mul_pow, mul_neg_one, neg_neg, one_pow]
  · have h1 := h C hC
    rw [cycleGain_neg_of_isDirectedCycle Φ hC] at h1
    have hinv : ((-1 : Circle) ^ C.length)⁻¹ = (-1 : Circle) ^ C.length := by
      rw [← inv_pow]; congr 1; apply Circle.ext; simp
    calc cycleGain Φ C
        = ((-1 : Circle) ^ C.length)⁻¹ * (((-1 : Circle) ^ C.length) * cycleGain Φ C) := by
            rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ = (-1 : Circle) ^ C.length * 1 := by rw [hinv, h1]
      _ = (-1 : Circle) ^ C.length := mul_one _

/-- Definition 2.3 (`def:switching`): switching $\Phi$ by $\sigma : V \to \mathbb{T}$ replaces
$\varphi(v_i, v_j)$ on every arc by $\sigma(v_i)\,\varphi(v_i, v_j)\,\overline{\sigma(v_j)}$. -/
noncomputable def switch (Φ : TGainDigraph V) (σ : V → Circle) : TGainDigraph V :=
  TGainDigraph.ofFun Φ.digraph Φ.loopless (fun u v ↦ σ u * Φ.gain u v * (σ v)⁻¹)

theorem switch_def (Φ : TGainDigraph V) (σ : V → Circle) :
    switch Φ σ = TGainDigraph.ofFun Φ.digraph Φ.loopless (fun u v ↦ σ u * Φ.gain u v * (σ v)⁻¹) :=
  rfl

@[simp]
theorem switch_digraph (Φ : TGainDigraph V) (σ : V → Circle) :
    (switch Φ σ).digraph = Φ.digraph := rfl

@[simp]
theorem switch_gain_of_adj {Φ : TGainDigraph V} (σ : V → Circle) {u v : V}
    (h : Φ.digraph.Adj u v) : (switch Φ σ).gain u v = σ u * Φ.gain u v * (σ v)⁻¹ :=
  TGainDigraph.ofFun_gain_of_adj Φ.loopless (fun a b ↦ σ a * Φ.gain a b * (σ b)⁻¹) h

theorem switch_one (Φ : TGainDigraph V) : switch Φ (fun _ ↦ 1) = Φ := by
  refine TGainDigraph.ext_on_adj rfl fun u v h ↦ ?_
  have h' : Φ.digraph.Adj u v := h
  rw [@switch_gain_of_adj _ Φ (fun _ ↦ 1) u v h']
  simp

theorem switch_switch (Φ : TGainDigraph V) (σ τ : V → Circle) :
    switch (switch Φ σ) τ = switch Φ (fun v ↦ τ v * σ v) := by
  refine TGainDigraph.ext_on_adj rfl fun u v h ↦ ?_
  have h1 : Φ.digraph.Adj u v := h
  have h2 : (switch Φ σ).digraph.Adj u v := h1
  rw [@switch_gain_of_adj _ (switch Φ σ) τ u v h2,
    @switch_gain_of_adj _ Φ σ u v h1,
    @switch_gain_of_adj _ Φ (fun v ↦ τ v * σ v) u v h1]
  simp only [mul_inv]
  ac_rfl

/-- Two $\mathbb{T}$-gain digraphs $\Phi, \Phi'$ on the same underlying digraph are switching
equivalent ($\Phi \sim \Phi'$) if $\Phi' = \Phi^\sigma$ for some $\sigma : V \to \mathbb{T}$. -/
def IsSwitchingEquiv (Φ Φ' : TGainDigraph V) : Prop :=
  ∃ σ : V → Circle, Φ' = switch Φ σ

theorem isSwitchingEquiv_def (Φ Φ' : TGainDigraph V) :
    IsSwitchingEquiv Φ Φ' ↔ ∃ σ : V → Circle, Φ' = switch Φ σ := Iff.rfl

@[simp]
theorem isSwitchingEquiv_iff (Φ Φ' : TGainDigraph V) :
    IsSwitchingEquiv Φ Φ' ↔ ∃ σ : V → Circle, Φ' = switch Φ σ := Iff.rfl

theorem isSwitchingEquiv_refl (Φ : TGainDigraph V) : IsSwitchingEquiv Φ Φ :=
  ⟨fun _ ↦ 1, (switch_one Φ).symm⟩

theorem isSwitchingEquiv_symm {Φ Φ' : TGainDigraph V} (h : IsSwitchingEquiv Φ Φ') :
    IsSwitchingEquiv Φ' Φ := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨fun v ↦ (σ v)⁻¹, ?_⟩
  rw [switch_switch]
  have h1 : (fun v ↦ (σ v)⁻¹ * σ v) = fun _ ↦ 1 := by ext v; simp
  rw [h1, switch_one]

theorem isSwitchingEquiv_trans {Φ₁ Φ₂ Φ₃ : TGainDigraph V}
    (h₁₂ : IsSwitchingEquiv Φ₁ Φ₂) (h₂₃ : IsSwitchingEquiv Φ₂ Φ₃) :
    IsSwitchingEquiv Φ₁ Φ₃ := by
  obtain ⟨σ, rfl⟩ := h₁₂
  obtain ⟨τ, rfl⟩ := h₂₃
  exact ⟨fun v ↦ τ v * σ v, switch_switch Φ₁ σ τ⟩

/-- Diagonal unitary matrix $S = \mathrm{diag}(\sigma(v_1), \dots, \sigma(v_n))$ attached to
a switching function $\sigma : V \to \mathbb{T}$. -/
noncomputable def switchMatrix [DecidableEq V] (σ : V → Circle) : Matrix V V ℂ :=
  Matrix.diagonal (fun v ↦ (σ v : ℂ))

theorem switchMatrix_def [DecidableEq V] (σ : V → Circle) :
    switchMatrix σ = Matrix.diagonal (fun v ↦ (σ v : ℂ)) := rfl

@[simp]
theorem switchMatrix_apply [DecidableEq V] (σ : V → Circle) (i j : V) :
    switchMatrix σ i j = if i = j then (σ i : ℂ) else 0 :=
  Matrix.diagonal_apply _ i j

theorem switchMatrix_isUnit [Fintype V] [DecidableEq V] (σ : V → Circle) :
    switchMatrix σ * (switchMatrix σ)ᴴ = 1 :=
  Matrix.diagonal_mul_conjTranspose_diagonal (fun v ↦ (σ v).norm_coe)

theorem switchMatrix_conjTranspose_mul [Fintype V] [DecidableEq V] (σ : V → Circle) :
    (switchMatrix σ)ᴴ * switchMatrix σ = 1 :=
  Matrix.conjTranspose_diagonal_mul_diagonal (fun v ↦ (σ v).norm_coe)

theorem switchMatrix_inv_eq_conjTranspose [Fintype V] [DecidableEq V] (σ : V → Circle) :
    (switchMatrix σ)⁻¹ = (switchMatrix σ)ᴴ :=
  Matrix.inv_eq_right_inv (switchMatrix_isUnit σ)

/-- Switching conjugation identity (Section 2):
$A(\Phi^{\sigma}) = S\, A(\Phi)\, S^{-1} = S\, A(\Phi)\, S^*$. -/
theorem gainAdjMatrix_switch [Fintype V] [DecidableEq V] (Φ : TGainDigraph V) (σ : V → Circle) :
    gainAdjMatrix (switch Φ σ) = switchMatrix σ * gainAdjMatrix Φ * (switchMatrix σ)⁻¹ := by
  rw [switchMatrix_inv_eq_conjTranspose]
  classical
  ext i j
  rw [switchMatrix, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [gainAdjMatrix_apply, gainAdjMatrix_apply, switch_digraph]
  split_ifs with h
  · rw [switch_gain_of_adj σ h]
    simp only [Pi.star_apply, starRingEnd_apply, Circle.coe_mul, Circle.coe_inv_eq_conj]
  · simp

theorem charpoly_gainAdjMatrix_switch [Fintype V] [DecidableEq V]
    (Φ : TGainDigraph V) (σ : V → Circle) :
    (gainAdjMatrix (switch Φ σ)).charpoly = (gainAdjMatrix Φ).charpoly := by
  rw [gainAdjMatrix_switch, switchMatrix_inv_eq_conjTranspose]
  have h1 : switchMatrix σ = (switchMatrix (fun v ↦ (σ v)⁻¹))ᴴ := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    by_cases hij : i = j
    · subst hij
      rw [switchMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        switchMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Circle.coe_inv_eq_conj, starRingEnd_apply, star_star]
    · rw [switchMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        switchMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hij)), star_zero]
  have hunit : ∀ v : V, ‖((σ v)⁻¹ : ℂ)‖ = 1 := fun v ↦ ((σ v)⁻¹).norm_coe
  have hinv_inv : (switchMatrix σ)ᴴ = switchMatrix (fun v ↦ (σ v)⁻¹) := by
    rw [h1, Matrix.conjTranspose_conjTranspose]
  rw [hinv_inv]
  conv_lhs => rw [h1]
  exact Matrix.charpoly_conjTranspose_diagonal_mul_mul_diagonal hunit (gainAdjMatrix Φ)

/-- Switching transformation of a walk gain along an arbitrary list with unweighted `φ`. -/
private theorem listGain_switch_fn (φ : V → V → Circle) (σ : V → Circle) :
    ∀ (a : V) (L : List V),
      listGain (fun u v ↦ σ u * φ u v * (σ v)⁻¹) (a :: L) =
        σ a * listGain φ (a :: L) * (σ ((a :: L).getLast (List.cons_ne_nil a L)))⁻¹
  | a, [] => by simp
  | a, b :: t => by
    have ih := listGain_switch_fn φ σ b t
    rw [listGain_cons_cons, listGain_cons_cons, ih]
    have hlast : (a :: b :: t).getLast (List.cons_ne_nil a (b :: t)) =
        (b :: t).getLast (List.cons_ne_nil b t) := rfl
    rw [hlast]
    calc (σ a * φ a b * (σ b)⁻¹) *
          (σ b * listGain φ (b :: t) * (σ ((b :: t).getLast (List.cons_ne_nil b t)))⁻¹)
        = σ a * (φ a b * listGain φ (b :: t)) * ((σ b)⁻¹ * σ b) *
            (σ ((b :: t).getLast (List.cons_ne_nil b t)))⁻¹ := by group
      _ = _ := by simp [mul_assoc]

/-- Switching preserves the gain of every directed cycle. -/
theorem cycleGain_switch_of_isDirectedCycle (Φ : TGainDigraph V) (σ : V → Circle) {C : List V}
    (hC : Φ.digraph.IsDirectedCycle C) :
    cycleGain (switch Φ σ) C = cycleGain Φ C := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons a rest =>
    simp only [cycleGain_cons]
    have hch : ((a :: rest) ++ [a]).IsChain Φ.digraph.Adj :=
      isChain_append_head_of_isDirectedCycle hC
    have heq : listGain (switch Φ σ).gain ((a :: rest) ++ [a]) =
        listGain (fun u v ↦ σ u * Φ.gain u v * (σ v)⁻¹) ((a :: rest) ++ [a]) :=
      listGain_congr hch (fun _ _ h ↦ switch_gain_of_adj σ h)
    rw [heq]
    have hfn := listGain_switch_fn Φ.gain σ a (rest ++ [a])
    have hlast : (a :: (rest ++ [a])).getLast (List.cons_ne_nil a (rest ++ [a])) = a := by
      simp
    change listGain (fun u v ↦ σ u * Φ.gain u v * (σ v)⁻¹) (a :: (rest ++ [a])) =
      listGain Φ.gain (a :: (rest ++ [a]))
    rw [hfn, hlast]
    calc σ a * listGain Φ.gain (a :: (rest ++ [a])) * (σ a)⁻¹
        = (σ a * (σ a)⁻¹) * listGain Φ.gain (a :: (rest ++ [a])) := by ac_rfl
      _ = listGain Φ.gain (a :: (rest ++ [a])) := by simp

/-- Switching preserves cycle balance. -/
theorem isCycleBalanced_switch_iff (Φ : TGainDigraph V) (σ : V → Circle) :
    IsCycleBalanced (switch Φ σ) ↔ IsCycleBalanced Φ := by
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · rw [← cycleGain_switch_of_isDirectedCycle Φ σ hC]
    exact h C (by simpa using hC)
  · rw [cycleGain_switch_of_isDirectedCycle Φ σ hC]
    exact h C (by simpa using hC)

/-- Switching preserves cycle antibalance. -/
theorem isCycleAntibalanced_switch_iff (Φ : TGainDigraph V) (σ : V → Circle) :
    IsCycleAntibalanced (switch Φ σ) ↔ IsCycleAntibalanced Φ := by
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · rw [← cycleGain_switch_of_isDirectedCycle Φ σ hC]
    exact h C (by simpa using hC)
  · rw [cycleGain_switch_of_isDirectedCycle Φ σ hC]
    exact h C (by simpa using hC)

/-- Switching preserves `μ`-balance (Section 3, Definition 3.3 / Lemma 3.4). -/
def IsMuBalanced (Φ : TGainDigraph V) (μ : Circle) : Prop :=
  ∀ C : List V, Φ.digraph.IsDirectedCycle C → cycleGain Φ C = μ ^ C.length

theorem isMuBalanced_def (Φ : TGainDigraph V) (μ : Circle) :
    IsMuBalanced Φ μ ↔
      ∀ C : List V, Φ.digraph.IsDirectedCycle C → cycleGain Φ C = μ ^ C.length :=
  Iff.rfl

@[simp]
theorem isMuBalanced_iff (Φ : TGainDigraph V) (μ : Circle) :
    IsMuBalanced Φ μ ↔
      ∀ C : List V, Φ.digraph.IsDirectedCycle C → cycleGain Φ C = μ ^ C.length :=
  Iff.rfl

theorem isCycleBalanced_iff_isMuBalanced_one (Φ : TGainDigraph V) :
    IsCycleBalanced Φ ↔ IsMuBalanced Φ 1 := by
  simp [IsCycleBalanced, IsMuBalanced]

theorem isCycleAntibalanced_iff_isMuBalanced_neg_one (Φ : TGainDigraph V) :
    IsCycleAntibalanced Φ ↔ IsMuBalanced Φ (-1) := Iff.rfl

theorem isMuBalanced_switch_iff (Φ : TGainDigraph V) (σ : V → Circle) (μ : Circle) :
    IsMuBalanced (switch Φ σ) μ ↔ IsMuBalanced Φ μ := by
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · rw [← cycleGain_switch_of_isDirectedCycle Φ σ hC]
    exact h C (by simpa using hC)
  · rw [cycleGain_switch_of_isDirectedCycle Φ σ hC]
    exact h C (by simpa using hC)

/-- A *potential function* for $\Phi = (D, \varphi)$ is a map $\psi : V \to \mathbb{T}$ with
$\varphi(v_i, v_j) = \overline{\psi(v_i)}\,\psi(v_j)$ for every arc $(v_i, v_j) \in \mathcal{A}$. -/
def IsPotential (Φ : TGainDigraph V) (ψ : V → Circle) : Prop :=
  ∀ ⦃u v : V⦄, Φ.digraph.Adj u v → Φ.gain u v = (ψ u)⁻¹ * ψ v

theorem isPotential_def (Φ : TGainDigraph V) (ψ : V → Circle) :
    IsPotential Φ ψ ↔ ∀ ⦃u v : V⦄, Φ.digraph.Adj u v → Φ.gain u v = (ψ u)⁻¹ * ψ v :=
  Iff.rfl

@[simp]
theorem isPotential_iff (Φ : TGainDigraph V) (ψ : V → Circle) :
    IsPotential Φ ψ ↔ ∀ ⦃u v : V⦄, Φ.digraph.Adj u v → Φ.gain u v = (ψ u)⁻¹ * ψ v :=
  Iff.rfl

/-- Equivalence between admitting a potential function $\psi$
($\varphi(u,v) = \overline{\psi(u)}\psi(v)$) and switching $\Phi$ to $(D, \mathbf{1})$ via
$\sigma = \psi$. (Note: in Section 2 of the source, line 160 writes $\sigma = \overline{\psi}$
rather than $\sigma = \psi$.) -/
theorem isPotential_iff_switch_eq_trivial (Φ : TGainDigraph V) (ψ : V → Circle) :
    IsPotential Φ ψ ↔ switch Φ ψ = TGainDigraph.trivial Φ.digraph Φ.loopless := by
  constructor
  · intro hψ
    refine TGainDigraph.ext_on_adj rfl fun u v h ↦ ?_
    have h' : Φ.digraph.Adj u v := h
    rw [@switch_gain_of_adj _ Φ ψ u v h', TGainDigraph.trivial_gain, hψ h']
    group
  · intro h u v hadj
    have hg := congrFun (congrFun (congrArg TGainDigraph.gain h) u) v
    rw [switch_gain_of_adj _ hadj, TGainDigraph.trivial_gain] at hg
    calc Φ.gain u v
        = (ψ u)⁻¹ * (ψ u * Φ.gain u v * (ψ v)⁻¹) * ψ v := by group
      _ = (ψ u)⁻¹ * 1 * ψ v := by rw [hg]
      _ = (ψ u)⁻¹ * ψ v := by simp

/-- Counterexample showing that taking $\sigma = \overline{\psi}$ as written in `main-5.tex`
line 160 fails in general to produce $\varphi^{\sigma} \equiv 1$ when
$\varphi(u,v) = \overline{\psi(u)}\psi(v)$, whereas $\sigma = \psi$ does. -/
theorem switch_inv_potential_counterexample :
    let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    have hD : D.IsLoopless := by intro v h; fin_cases v <;> simp [D] at h
    let ψ : Fin 2 → Circle := fun i ↦ if i = 0 then 1 else circleI
    let Φ : TGainDigraph (Fin 2) := TGainDigraph.ofFun D hD (fun u v ↦ (ψ u)⁻¹ * ψ v)
    IsPotential Φ ψ ∧
      switch Φ ψ = TGainDigraph.trivial D hD ∧
      switch Φ (fun v ↦ (ψ v)⁻¹) ≠ TGainDigraph.trivial D hD := by
  intro D hD ψ Φ
  have hpot : IsPotential Φ ψ := by
    intro u v huv
    exact TGainDigraph.ofFun_gain_of_adj hD (fun u v ↦ (ψ u)⁻¹ * ψ v) huv
  refine ⟨hpot, (isPotential_iff_switch_eq_trivial Φ ψ).mp hpot, fun h ↦ ?_⟩
  have h01 : D.Adj 0 1 := ⟨rfl, rfl⟩
  have hg := congrFun (congrFun (congrArg TGainDigraph.gain h) 0) 1
  rw [switch_gain_of_adj _ h01, hpot h01, TGainDigraph.trivial_gain] at hg
  have hψ0 : ψ 0 = 1 := rfl
  have hψ1 : ψ 1 = circleI := rfl
  rw [hψ0, hψ1] at hg
  have hsq : (circleI : ℂ) ^ 2 = 1 := by
    have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) hg
    simp only [Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_one, inv_inv] at hcoe
    calc (circleI : ℂ) ^ 2 = (1 : ℂ) * (1 * (circleI : ℂ)) * (circleI : ℂ) := by ring
      _ = 1 := by simpa using hcoe
  have hI : (Complex.I : ℂ) ^ 2 = 1 := by simpa using hsq
  rw [Complex.I_sq] at hI
  norm_num at hI

/-- Existence of a potential function for $\Phi$ is equivalent to switching equivalence
$\Phi \sim (D, \mathbf{1})$. -/
theorem exists_isPotential_iff_isSwitchingEquiv_trivial (Φ : TGainDigraph V) :
    (∃ ψ : V → Circle, IsPotential Φ ψ) ↔
      IsSwitchingEquiv Φ (TGainDigraph.trivial Φ.digraph Φ.loopless) := by
  constructor
  · rintro ⟨ψ, hψ⟩
    exact ⟨ψ, ((isPotential_iff_switch_eq_trivial Φ ψ).mp hψ).symm⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (isPotential_iff_switch_eq_trivial Φ σ).mpr hσ.symm⟩

end WalksCyclesAndSwitching

end Papers.arxiv_2608_23655
