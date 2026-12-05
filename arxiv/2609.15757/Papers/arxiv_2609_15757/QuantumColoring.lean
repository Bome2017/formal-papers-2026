module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.QuantumColoring.Basic
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2609_15757.BalancedSourceCoding

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Quantum Graph Coloring, Projector Normal Form, and Quantum Hoffman Bound

This module formalizes the quantum coloring results (`\label{sec:quantum}`,
`\label{thm:quantum-coloring}`, `\label{rem:odd-coloring-literature}`, `\label{lem:hoffman}`,
`\label{fig:coloring-game}`) and projector normal form (`\label{app:normal}`,
`\label{lem:normal}`, `\label{eq:projectors}`, `\label{eq:trace-zero}`,
`\label{eq:zero-amplitudes}`, `\label{eq:intertwining}`) from Julius A. Zeiss, *"Optimal
entanglement-assisted source coding under a balanced-difference promise"* (`arXiv:2609.15757v1`),
under standard Lean axioms:

1. Arbitrary mixed-state quantum coloring (`QuantumColoring`, `QuantumColoring.bornProb`,
   `QuantumColoring.toSourceProtocol`, `quantumChromaticNumber`, and
   `entAssistedChromaticNumber_le_quantumChromaticNumber`).
2. Projector normal form (`ProjectorColoring` wrapping `SimpleGraph.IsQuantumColoring`,
   `ProjectorColoring.toQuantumColoring`, `QuantumColoring.toProjectorColoring`,
   `nonempty_quantumColoring_iff_nonempty_projectorColoring`,
   `nonempty_projectorColoring_iff_isQuantumColorable`,
   `quantumChromaticNumber_eq_simpleGraph_quantumChromaticNumber`, and
   `quantumChromaticNumber_eq_two_iff_chromaticNumber_eq_two`).
3. Quantum Hoffman bound (`one_sub_div_minAdjEigenvalue_le_of_projectorColoring`,
   `one_sub_div_minAdjEigenvalue_le_of_isQuantumColoring`,
   `one_sub_div_minAdjEigenvalue_le_quantumChromaticNumber`,
   `one_sub_div_minAdjEigenvalue_le_simpleGraph_quantumChromaticNumber`) and the balanced
   Hadamard graph quantum chromatic number (`fourierProjectorColoring`, `oddBipartitionColoring`,
   `chromaticNumber_balancedHadamardGraph_of_odd`, `quantumChromaticNumber_balancedHadamardGraph`,
   `simpleGraph_quantumChromaticNumber_balancedHadamardGraph`).

## Main declarations

* `Papers.«arxiv-2609.15757».QuantumColoring`, `Papers.«arxiv-2609.15757».quantumChromaticNumber`,
  `Papers.«arxiv-2609.15757».entAssistedChromaticNumber_le_quantumChromaticNumber`,
  `Papers.«arxiv-2609.15757».ProjectorColoring`,
  `Papers.«arxiv-2609.15757».nonempty_quantumColoring_iff_nonempty_projectorColoring`,
  `Papers.«arxiv-2609.15757».nonempty_projectorColoring_iff_isQuantumColorable`,
  `Papers.«arxiv-2609.15757».nonempty_quantumColoring_iff_isQuantumColorable`,
  `Papers.«arxiv-2609.15757».quantumChromaticNumber_eq_simpleGraph_quantumChromaticNumber`,
  `Papers.«arxiv-2609.15757».quantumChromaticNumber_eq_two_iff_chromaticNumber_eq_two`.
* `Papers.«arxiv-2609.15757».one_sub_div_minAdjEigenvalue_le_of_projectorColoring`,
  `Papers.«arxiv-2609.15757».one_sub_div_minAdjEigenvalue_le_of_isQuantumColoring`,
  `Papers.«arxiv-2609.15757».one_sub_div_minAdjEigenvalue_le_quantumChromaticNumber`,
  `Papers.«arxiv-2609.15757».one_sub_div_minAdjEigenvalue_le_simpleGraph_quantumChromaticNumber`,
  `Papers.«arxiv-2609.15757».fourierProjectorColoring`,
  `Papers.«arxiv-2609.15757».oddBipartitionColoring`,
  `Papers.«arxiv-2609.15757».chromaticNumber_balancedHadamardGraph_of_odd`,
  `Papers.«arxiv-2609.15757».quantumChromaticNumber_balancedHadamardGraph`,
  `Papers.«arxiv-2609.15757».simpleGraph_quantumChromaticNumber_balancedHadamardGraph`.

## Source correspondence

* `\label{sec:quantum}`, `\label{fig:coloring-game}`: `QuantumColoring`, `quantumChromaticNumber`,
  `entAssistedChromaticNumber_le_quantumChromaticNumber`,
  `quantumChromaticNumber_eq_simpleGraph_quantumChromaticNumber`.
* `\label{app:normal}`, `\label{lem:normal}`, `\label{eq:projectors}`, `\label{eq:trace-zero}`,
  `\label{eq:zero-amplitudes}`, `\label{eq:intertwining}`: `ProjectorColoring`,
  `ProjectorColoring.toQuantumColoring`, `QuantumColoring.toProjectorColoring`,
  `nonempty_quantumColoring_iff_nonempty_projectorColoring`,
  `nonempty_projectorColoring_iff_isQuantumColorable`,
  `nonempty_quantumColoring_iff_isQuantumColorable`.
* `\label{rem:odd-coloring-literature}`: `quantumChromaticNumber_eq_two_iff_chromaticNumber_eq_two`.
* `\label{lem:hoffman}`: `one_sub_div_minAdjEigenvalue_le_of_projectorColoring`,
  `one_sub_div_minAdjEigenvalue_le_of_isQuantumColoring`,
  `one_sub_div_minAdjEigenvalue_le_quantumChromaticNumber`,
  `one_sub_div_minAdjEigenvalue_le_simpleGraph_quantumChromaticNumber`.
* `\label{thm:quantum-coloring}`: `fourierProjectorColoring`, `oddBipartitionColoring`,
  `chromaticNumber_balancedHadamardGraph_of_odd`,
  `quantumChromaticNumber_balancedHadamardGraph_of_even`,
  `quantumChromaticNumber_balancedHadamardGraph_of_odd`,
  `quantumChromaticNumber_balancedHadamardGraph`,
  `simpleGraph_quantumChromaticNumber_balancedHadamardGraph`.
-/

@[expose] public section

open scoped Finset BigOperators Matrix Kronecker ComplexOrder InnerProductSpace

namespace Papers.arxiv_2609_15757

/-! ### 1. Arbitrary Mixed-State Quantum Coloring (`sec:quantum`, `fig:coloring-game`) -/

private lemma posSemidef_sum {ι d : Type*} {s : Finset ι} {f : ι → Matrix d d ℂ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sym2_out_fst_eq_left_or_right {V : Type*} (u v : V) :
    s(u, v).out.1 = u ∨ s(u, v).out.1 = v := by
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

private lemma sum_normSq_eq_re_trace_conjTranspose_mul_self {m n : Type*} [Fintype m]
    [Fintype n] (M : Matrix m n ℂ) :
    ∑ i : m, ∑ j : n, Complex.normSq (M i j) = (Mᴴ * M).trace.re := by
  simpa using (congrArg Complex.re (trace_conjTranspose_mul_self_eq_sum_normSq M)).symm

private lemma eq_zero_of_sum_normSq_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℂ} (hsum : ∑ i : m, ∑ j : n, Complex.normSq (M i j) = 0) : M = 0 := by
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hsum
  ext i j
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Complex.normSq_nonneg _).mp (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j))

private lemma kronecker_one_one {dA dB : ℕ} :
    (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

private lemma kronecker_sum_eq_one_of_sum_eq_one {dA dB : ℕ} {α β : Type*}
    [Fintype α] [Fintype β] {A : α → Matrix (Fin dA) (Fin dA) ℂ}
    {B : β → Matrix (Fin dB) (Fin dB) ℂ} (hA : ∑ a : α, A a = 1)
    (hB : ∑ b : β, B b = 1) :
    ∑ a : α, ∑ b : β, A a ⊗ₖ B b = (1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Matrix.sum_apply, ← Matrix.sum_apply, hA, hB]
  exact congr_fun (congr_fun kronecker_one_one (i₁, i₂)) (j₁, j₂)

/-- A perfect mixed-state quantum `k`-coloring strategy for a simple graph `G : SimpleGraph V`.
Alice and Bob share a bipartite density matrix `ρ` on `Fin dA × Fin dB` and use vertex-dependent
local POVMs `{alicePOVM u a}` and `{bobPOVM v b}` such that equal vertices never produce distinct
colors and adjacent vertices never produce equal colors. -/
structure QuantumColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- Dimension of Alice's local Hilbert space. -/
  dA : ℕ
  /-- Dimension of Bob's local Hilbert space. -/
  dB : ℕ
  /-- Shared bipartite quantum density matrix on `Fin dA × Fin dB`. -/
  ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ
  /-- Proof that `ρ` is a valid density matrix. -/
  isDensity_ρ : ρ.IsDensityMatrix
  /-- Alice's measurement POVM indexed by input vertex `u : V` and color `a : Fin k`. -/
  alicePOVM : V → Fin k → Matrix (Fin dA) (Fin dA) ℂ
  /-- Proof that `alicePOVM u` is a valid POVM for every vertex `u`. -/
  alicePOVM_isPOVM : ∀ u : V, IsPOVM (alicePOVM u)
  /-- Bob's measurement POVM indexed by input vertex `v : V` and color `b : Fin k`. -/
  bobPOVM : V → Fin k → Matrix (Fin dB) (Fin dB) ℂ
  /-- Proof that `bobPOVM v` is a valid POVM for every vertex `v`. -/
  bobPOVM_isPOVM : ∀ v : V, IsPOVM (bobPOVM v)
  /-- Synchrony rule: on equal vertices `u`, distinct colors `a ≠ b` have Born probability `0`. -/
  bornProb_eq_zero_of_eq : ∀ u : V, ∀ a b : Fin k, a ≠ b →
    (ρ * (alicePOVM u a ⊗ₖ bobPOVM u b)).trace = 0
  /-- Coloring rule: on adjacent vertices `G.Adj u v`, equal colors `a` have Born probability
  `0`. -/
  bornProb_eq_zero_of_adj : ∀ u v : V, G.Adj u v → ∀ a : Fin k,
    (ρ * (alicePOVM u a ⊗ₖ bobPOVM v a)).trace = 0

namespace QuantumColoring

/-- The Born probability $p(a, b \mid u, v) = \mathrm{Re}\,\mathrm{tr}
(\rho (A_{u,a} \otimes B_{v,b}))$ of outcomes `(a, b)` on questions `(u, v)`. -/
noncomputable def bornProb {V : Type*} {G : SimpleGraph V} {k : ℕ} (Q : QuantumColoring G k)
    (u v : V) (a b : Fin k) : ℝ :=
  (Q.ρ * (Q.alicePOVM u a ⊗ₖ Q.bobPOVM v b)).trace.re

/-- Definitional expansion of `QuantumColoring.bornProb`. -/
theorem bornProb_def {V : Type*} {G : SimpleGraph V} {k : ℕ} (Q : QuantumColoring G k)
    (u v : V) (a b : Fin k) :
    Q.bornProb u v a b = (Q.ρ * (Q.alicePOVM u a ⊗ₖ Q.bobPOVM v b)).trace.re := rfl

/-- Every Born probability `Q.bornProb u v a b` is nonnegative. -/
theorem bornProb_nonneg {V : Type*} {G : SimpleGraph V} {k : ℕ} (Q : QuantumColoring G k)
    (u v : V) (a b : Fin k) : 0 ≤ Q.bornProb u v a b :=
  re_trace_mul_nonneg_of_posSemidef Q.isDensity_ρ.posSemidef
    (((Q.alicePOVM_isPOVM u).1 a).kronecker ((Q.bobPOVM_isPOVM v).1 b))

/-- For every question pair `(u, v)`, the Born probabilities `Q.bornProb u v a b` sum to `1`. -/
theorem sum_bornProb_eq_one {V : Type*} {G : SimpleGraph V} {k : ℕ} (Q : QuantumColoring G k)
    (u v : V) : ∑ a : Fin k, ∑ b : Fin k, Q.bornProb u v a b = 1 := by
  have hsum : ∑ a : Fin k, ∑ b : Fin k, (Q.ρ * (Q.alicePOVM u a ⊗ₖ Q.bobPOVM v b)).trace = 1 := by
    simp_rw [← Matrix.trace_sum, ← Finset.mul_sum]
    rw [kronecker_sum_eq_one_of_sum_eq_one (Q.alicePOVM_isPOVM u).2 (Q.bobPOVM_isPOVM v).2,
      Matrix.mul_one, Q.isDensity_ρ.trace]
  simpa [bornProb, Complex.re_sum] using congrArg Complex.re hsum

/-- Alice's Hilbert space dimension `Q.dA` is strictly positive. -/
theorem dA_pos {V : Type*} {G : SimpleGraph V} {k : ℕ} (Q : QuantumColoring G k) : 0 < Q.dA :=
  Fin.pos (Q.isDensity_ρ.nonempty.some.1)

/-- Bob's Hilbert space dimension `Q.dB` is strictly positive. -/
theorem dB_pos {V : Type*} {G : SimpleGraph V} {k : ℕ} (Q : QuantumColoring G k) : 0 < Q.dB :=
  Fin.pos (Q.isDensity_ρ.nonempty.some.2)

/-- On a nonempty vertex type, any quantum `k`-coloring uses at least `1` color. -/
theorem one_le_colors {V : Type*} [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (Q : QuantumColoring G k) : 1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨u⟩ := ‹Nonempty V›
  have h01 : (0 : Matrix (Fin Q.dA) (Fin Q.dA) ℂ) = 1 := by simpa using (Q.alicePOVM_isPOVM u).2
  have h := congr_fun (congr_fun h01 ⟨0, Q.dA_pos⟩) ⟨0, Q.dA_pos⟩
  simp at h

/-- A classical proper `k`-coloring yields an unentangled quantum `k`-coloring. -/
noncomputable def ofColoring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (C : G.Coloring (Fin k)) : QuantumColoring G k where
  dA := 1
  dB := 1
  ρ := 1
  isDensity_ρ := by rw [Matrix.isDensityMatrix_iff]; exact ⟨Matrix.PosSemidef.one, by simp⟩
  alicePOVM u a := if C u = a then 1 else 0
  alicePOVM_isPOVM u := ⟨fun a ↦ by
    dsimp only; split_ifs; exacts [Matrix.PosSemidef.one, Matrix.PosSemidef.zero], by simp⟩
  bobPOVM v b := if C v = b then 1 else 0
  bobPOVM_isPOVM v := ⟨fun b ↦ by
    dsimp only; split_ifs; exacts [Matrix.PosSemidef.one, Matrix.PosSemidef.zero], by simp⟩
  bornProb_eq_zero_of_eq u a b hab := by by_cases ha : C u = a <;> simp [ha, hab]
  bornProb_eq_zero_of_adj u v huv a := by
    by_cases ha : C u = a
    · have hv : C v ≠ a := fun hEq ↦ C.valid huv (ha.trans hEq.symm)
      simp [ha, hv]
    · simp [ha]

/-- Pullback of a quantum coloring along a graph homomorphism `f : G →g H`. -/
noncomputable def pullbackHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {k : ℕ} (Q : QuantumColoring H k) : QuantumColoring G k where
  dA := Q.dA
  dB := Q.dB
  ρ := Q.ρ
  isDensity_ρ := Q.isDensity_ρ
  alicePOVM u := Q.alicePOVM (f u)
  alicePOVM_isPOVM u := Q.alicePOVM_isPOVM (f u)
  bobPOVM v := Q.bobPOVM (f v)
  bobPOVM_isPOVM v := Q.bobPOVM_isPOVM (f v)
  bornProb_eq_zero_of_eq u := Q.bornProb_eq_zero_of_eq (f u)
  bornProb_eq_zero_of_adj _ _ huv := Q.bornProb_eq_zero_of_adj _ _ (f.map_rel huv)

/-- Any quantum `k`-coloring induces a `k`-message entanglement-assisted zero-error source
protocol: on edge `L = s(u, v)` and message `a`, Bob measures `{B_{L.out.1, a}, ∑_{b ≠ a}
B_{L.out.1, b}}`. -/
noncomputable def toSourceProtocol {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (Q : QuantumColoring G k) : EntAssistedSourceProtocol G k := by
  classical
  exact
    { dA := Q.dA, dB := Q.dB, σ := Q.ρ, isDensity_σ := Q.isDensity_ρ
      alicePOVM := Q.alicePOVM, alicePOVM_isPOVM := Q.alicePOVM_isPOVM
      bobEffect := fun L a x ↦
        if x = L.out.1 then Q.bobPOVM L.out.1 a
        else ∑ b ∈ Finset.univ.erase a, Q.bobPOVM L.out.1 b
      bobEffect_posSemidef := fun _ _ _ a ↦ by
        split_ifs
        · exact (Q.bobPOVM_isPOVM _).1 a
        · exact posSemidef_sum fun b _ ↦ (Q.bobPOVM_isPOVM _).1 b
      bobEffect_add := fun u v huv a ↦ by
        have hne : u ≠ v := G.ne_of_adj huv
        rcases sym2_out_fst_eq_left_or_right u v with h | h
        · simp only [h, ↓reduceIte, hne.symm]
          rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          exact (Q.bobPOVM_isPOVM u).2
        · simp only [h, hne, ↓reduceIte]
          rw [add_comm, Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          exact (Q.bobPOVM_isPOVM v).2
      zero_error := fun u v huv a ↦ by
        have hne : u ≠ v := G.ne_of_adj huv
        rw [Matrix.trace_mul_comm]
        rcases sym2_out_fst_eq_left_or_right u v with h | h
        · simp only [h, hne.symm, ↓reduceIte]
          have hsum : Q.alicePOVM u a ⊗ₖ (∑ b ∈ Finset.univ.erase a, Q.bobPOVM u b) =
              ∑ b ∈ Finset.univ.erase a, Q.alicePOVM u a ⊗ₖ Q.bobPOVM u b := by
            ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
            simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
          rw [hsum, Matrix.mul_sum, Matrix.trace_sum]
          exact Finset.sum_eq_zero fun b hb ↦
            Q.bornProb_eq_zero_of_eq u a b (Finset.ne_of_mem_erase hb).symm
        · simp only [h, ↓reduceIte]; exact Q.bornProb_eq_zero_of_adj u v huv a }

end QuantumColoring

/-- Every finite simple graph admits a finite-color quantum coloring. -/
theorem exists_quantumColoring {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, Nonempty (QuantumColoring G k) := by
  classical
  have := Fintype.ofFinite V
  exact ⟨Fintype.card V, ⟨QuantumColoring.ofColoring G.colorable_of_fintype.some⟩⟩

/-- The **quantum chromatic number** $\chi_q(G)$ (`\label{sec:quantum}`): the minimum number of
colors `k` admitting a perfect mixed-state quantum `k`-coloring of `G`. -/
noncomputable def quantumChromaticNumber {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_quantumColoring G)

/-- Definitional expansion of `quantumChromaticNumber`. -/
theorem quantumChromaticNumber_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    quantumChromaticNumber G = @Nat.find _ (Classical.decPred _) (exists_quantumColoring G) :=
  rfl

/-- Attainment: there exists a quantum coloring of `G` with `quantumChromaticNumber G` colors. -/
theorem nonempty_quantumColoring_quantumChromaticNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) : Nonempty (QuantumColoring G (quantumChromaticNumber G)) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_quantumColoring G)

/-- Upper bound: any quantum `k`-coloring certifies `quantumChromaticNumber G ≤ k`. -/
theorem quantumChromaticNumber_le_of_coloring {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (Q : QuantumColoring G k) : quantumChromaticNumber G ≤ k :=
  @Nat.find_min' _ (Classical.decPred _) (exists_quantumColoring G) k ⟨Q⟩

/-- On a nonempty finite graph, `1 ≤ quantumChromaticNumber G`. -/
theorem quantumChromaticNumber_pos {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ quantumChromaticNumber G :=
  (nonempty_quantumColoring_quantumChromaticNumber G).some.one_le_colors

/-- A classical `k`-coloring implies `quantumChromaticNumber G ≤ k`. -/
theorem quantumChromaticNumber_le_of_colorable {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) : quantumChromaticNumber G ≤ k :=
  quantumChromaticNumber_le_of_coloring (QuantumColoring.ofColoring hc.some)

/-- Upper bound by classical chromatic number:
`quantumChromaticNumber G ≤ G.chromaticNumber.toNat`. -/
theorem quantumChromaticNumber_le_chromaticNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    quantumChromaticNumber G ≤ G.chromaticNumber.toNat := by
  have := Fintype.ofFinite V
  exact quantumChromaticNumber_le_of_colorable G.colorable_chromaticNumber_of_fintype

/-- Comparison between entanglement-assisted source-coding and quantum chromatic numbers:
`entAssistedChromaticNumber G ≤ quantumChromaticNumber G`. -/
theorem entAssistedChromaticNumber_le_quantumChromaticNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) : entAssistedChromaticNumber G ≤ quantumChromaticNumber G :=
  entAssistedChromaticNumber_le_of_protocol
    (nonempty_quantumColoring_quantumChromaticNumber G).some.toSourceProtocol

/-- Graph homomorphism monotonicity: `G →g H` implies
`quantumChromaticNumber G ≤ quantumChromaticNumber H`. -/
theorem quantumChromaticNumber_le_of_hom {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    quantumChromaticNumber G ≤ quantumChromaticNumber H :=
  quantumChromaticNumber_le_of_coloring
    ((nonempty_quantumColoring_quantumChromaticNumber H).some.pullbackHom f)

/-- If `G` has an edge `G.Adj u v`, then `2 ≤ quantumChromaticNumber G`. -/
theorem two_le_quantumChromaticNumber_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) : 2 ≤ quantumChromaticNumber G := by
  obtain ⟨Q⟩ := nonempty_quantumColoring_quantumChromaticNumber G
  have : Nonempty V := ⟨u⟩
  have h1 : 1 ≤ quantumChromaticNumber G := Q.one_le_colors
  by_contra hlt
  have hq1 : quantumChromaticNumber G = 1 := by omega
  let Q1 : QuantumColoring G 1 := hq1 ▸ Q
  have hA : Q1.alicePOVM u 0 = 1 := by simpa using (Q1.alicePOVM_isPOVM u).2
  have hB : Q1.bobPOVM v 0 = 1 := by simpa using (Q1.bobPOVM_isPOVM v).2
  have h0 := Q1.bornProb_eq_zero_of_adj u v huv 0
  rw [hA, hB, kronecker_one_one, Matrix.mul_one, Q1.isDensity_ρ.trace] at h0
  exact one_ne_zero h0

/-! ### 2. Projector Normal Form (`app:normal`, `lem:normal`, `eq:projectors`) -/

/-- Projective normal form of a quantum `k`-coloring (`eq:projectors`), wrapping the canonical
`PaperLib` predicate `G.IsQuantumColoring h k proj`. -/
structure ProjectorColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- Dimension `h ≥ 1` of the underlying Hilbert space. -/
  h : ℕ
  /-- Measurement projector assigned to vertex `u : V` and color `a : Fin k`. -/
  proj : V → Fin k → Matrix (Fin h) (Fin h) ℂ
  /-- Canonical `PaperLib` projective quantum coloring certificate. -/
  isQuantumColoring : G.IsQuantumColoring h k proj

namespace ProjectorColoring

/-- Construct a `ProjectorColoring` from explicit Hermiticity, idempotence, completeness, and
edge-orthogonality proofs. -/
def mk' {V : Type*} {G : SimpleGraph V} {k : ℕ} (h : ℕ) (h_pos : 1 ≤ h)
    (proj : V → Fin k → Matrix (Fin h) (Fin h) ℂ)
    (isHermitian_proj : ∀ u : V, ∀ a : Fin k, (proj u a).IsHermitian)
    (idempotent_proj : ∀ u : V, ∀ a : Fin k, proj u a * proj u a = proj u a)
    (sum_proj : ∀ u : V, ∑ a : Fin k, proj u a = 1)
    (mul_eq_zero_of_adj : ∀ u v : V, G.Adj u v → ∀ a : Fin k, proj u a * proj v a = 0) :
    ProjectorColoring G k where
  h := h
  proj := proj
  isQuantumColoring := SimpleGraph.isQuantumColoring_iff.mpr
    ⟨h_pos, fun u a ↦ isStarProjection_iff'.mpr ⟨idempotent_proj u a, isHermitian_proj u a⟩,
      sum_proj, fun u v a huv ↦ mul_eq_zero_of_adj u v huv a⟩

/-- Witness that the projector dimension is at least `1`. -/
theorem h_pos {V : Type*} {G : SimpleGraph V} {k : ℕ} (P : ProjectorColoring G k) : 1 ≤ P.h :=
  (SimpleGraph.isQuantumColoring_iff.mp P.isQuantumColoring).1

/-- Every measurement matrix `P.proj u a` is Hermitian. -/
theorem isHermitian_proj {V : Type*} {G : SimpleGraph V} {k : ℕ} (P : ProjectorColoring G k)
    (u : V) (a : Fin k) : (P.proj u a).IsHermitian :=
  (isStarProjection_iff'.mp
    ((SimpleGraph.isQuantumColoring_iff.mp P.isQuantumColoring).2.1 u a)).2

/-- Every measurement matrix `P.proj u a` is idempotent. -/
theorem idempotent_proj {V : Type*} {G : SimpleGraph V} {k : ℕ} (P : ProjectorColoring G k)
    (u : V) (a : Fin k) : P.proj u a * P.proj u a = P.proj u a :=
  (isStarProjection_iff'.mp
    ((SimpleGraph.isQuantumColoring_iff.mp P.isQuantumColoring).2.1 u a)).1

/-- Completeness at each vertex: the projectors sum to the identity matrix. -/
theorem sum_proj {V : Type*} {G : SimpleGraph V} {k : ℕ} (P : ProjectorColoring G k) (u : V) :
    ∑ a : Fin k, P.proj u a = 1 :=
  (SimpleGraph.isQuantumColoring_iff.mp P.isQuantumColoring).2.2.1 u

/-- Edge orthogonality: adjacent vertices have orthogonal projectors for each color. -/
theorem mul_eq_zero_of_adj {V : Type*} {G : SimpleGraph V} {k : ℕ} (P : ProjectorColoring G k)
    (u v : V) (huv : G.Adj u v) (a : Fin k) : P.proj u a * P.proj v a = 0 :=
  (SimpleGraph.isQuantumColoring_iff.mp P.isQuantumColoring).2.2.2 u v a huv

/-- Every projector `P.proj u a` in a `ProjectorColoring` is positive semidefinite. -/
theorem posSemidef_proj {V : Type*} {G : SimpleGraph V} {k : ℕ} (P : ProjectorColoring G k)
    (u : V) (a : Fin k) : (P.proj u a).PosSemidef := by
  have hsq : (P.proj u a)ᴴ * P.proj u a = P.proj u a := by
    rw [(P.isHermitian_proj u a).eq, P.idempotent_proj u a]
  rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (P.proj u a)

/-- Orthogonality at a fixed vertex: for distinct colors `a ≠ b`,
`P.proj u a * P.proj u b = 0`. -/
theorem mul_eq_zero_of_ne {V : Type*} {G : SimpleGraph V} {k : ℕ} (P : ProjectorColoring G k)
    (u : V) {a b : Fin k} (hab : a ≠ b) : P.proj u a * P.proj u b = 0 := by
  have hzero : P.proj u a * (1 - P.proj u a) * P.proj u a = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, P.idempotent_proj u a, sub_self, Matrix.zero_mul]
  have hdecomp : P.proj u a * (1 - P.proj u a) * P.proj u a =
      ∑ c ∈ Finset.univ.erase a, (P.proj u c * P.proj u a)ᴴ * (P.proj u c * P.proj u a) := by
    have hsub : 1 - P.proj u a = ∑ c ∈ Finset.univ.erase a, P.proj u c := by
      have hsum := P.sum_proj u
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)] at hsum
      exact (eq_sub_of_add_eq' hsum).symm
    rw [hsub, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    calc P.proj u a * P.proj u c * P.proj u a
      _ = P.proj u a * (P.proj u c * P.proj u c) * P.proj u a := by rw [P.idempotent_proj u c]
      _ = (P.proj u c * P.proj u a)ᴴ * (P.proj u c * P.proj u a) := by
          rw [Matrix.conjTranspose_mul, (P.isHermitian_proj u a).eq,
            (P.isHermitian_proj u c).eq]
          simp only [Matrix.mul_assoc]
  rw [hdecomp] at hzero
  have htr : ∑ c ∈ Finset.univ.erase a,
      ∑ i : Fin P.h, ∑ j : Fin P.h, Complex.normSq ((P.proj u c * P.proj u a) i j) = 0 := by
    have htr0 : (∑ c ∈ Finset.univ.erase a,
        ((P.proj u c * P.proj u a)ᴴ * (P.proj u c * P.proj u a)).trace).re = 0 := by
      rw [← Matrix.trace_sum, hzero, Matrix.trace_zero, Complex.zero_re]
    rw [Complex.re_sum] at htr0
    exact (Finset.sum_congr rfl fun c _ ↦
      sum_normSq_eq_re_trace_conjTranspose_mul_self _).trans htr0
  have hba_zero : P.proj u b * P.proj u a = 0 := eq_zero_of_sum_normSq_eq_zero <|
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp htr
      b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  have hconj := congrArg Matrix.conjTranspose hba_zero
  rwa [Matrix.conjTranspose_mul, (P.isHermitian_proj u a).eq, (P.isHermitian_proj u b).eq,
    Matrix.conjTranspose_zero] at hconj

/-- Conversion from a projector `k`-coloring to a mixed-state quantum `k`-coloring using the
maximally entangled state `|Φ_h⟩⟨Φ_h|`, Alice's projectors `P_{u,a}`, and Bob's transposed
projectors `P_{v,b}ᵀ`. -/
noncomputable def toQuantumColoring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : ProjectorColoring G k) : QuantumColoring G k :=
  have htr0 : ∀ {u v a b}, P.proj u a * P.proj v b = 0 →
      (maxEntangledDensity P.h * (P.proj u a ⊗ₖ (P.proj v b)ᵀ)).trace = 0 := fun h ↦ by
    rw [Matrix.trace_mul_comm, trace_kronecker_mul_eq_trace_mul_condState,
      partialTraceLeft_kronecker_mul_maxEntangledDensity P.h_pos, Matrix.mul_smul,
      ← Matrix.transpose_mul, h, Matrix.transpose_zero, smul_zero, Matrix.trace_zero]
  { dA := P.h, dB := P.h, ρ := maxEntangledDensity P.h
    isDensity_ρ := isDensityMatrix_maxEntangledDensity P.h_pos
    alicePOVM := P.proj
    alicePOVM_isPOVM := fun u ↦ ⟨fun a ↦ P.posSemidef_proj u a, P.sum_proj u⟩
    bobPOVM := fun v b ↦ (P.proj v b)ᵀ
    bobPOVM_isPOVM := fun v ↦ by
      refine ⟨fun b ↦ ?_, by rw [← Matrix.transpose_sum, P.sum_proj v, Matrix.transpose_one]⟩
      have hh : ((P.proj v b)ᵀ)ᴴ = (P.proj v b)ᵀ := by
        ext i j; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
          congr_fun (congr_fun (P.isHermitian_proj v b).eq j) i
      have hsq : ((P.proj v b)ᵀ)ᴴ * (P.proj v b)ᵀ = (P.proj v b)ᵀ := by
        rw [hh, ← Matrix.transpose_mul, P.idempotent_proj v b]
      dsimp only; rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self _
    bornProb_eq_zero_of_eq := fun u a b hab ↦ htr0 (P.mul_eq_zero_of_ne u hab)
    bornProb_eq_zero_of_adj := fun u v huv a ↦ htr0 (P.mul_eq_zero_of_adj u v huv a) }

end ProjectorColoring

private lemma kronecker_mul_col_eq {dA dB : ℕ} (A : Matrix (Fin dA) (Fin dA) ℂ)
    (B : Matrix (Fin dB) (Fin dB) ℂ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (c₀ : Fin dA × Fin dB) :
    Matrix.of (fun i j ↦ ((A ⊗ₖ B) * ρ) (i, j) c₀) =
      A * Matrix.of (fun i j ↦ ρ (i, j) c₀) * Bᵀ := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma toEuclideanLin_isometric_basis_mulVec {d h : ℕ}
    {H₀ : Submodule ℂ (EuclideanSpace ℂ (Fin d))} (b : OrthonormalBasis (Fin h) ℂ H₀)
    (W : Matrix (Fin d) (Fin h) ℂ) (hW : ∀ i m, W i m = (b m : EuclideanSpace ℂ (Fin d)) i)
    (v : EuclideanSpace ℂ (Fin h)) :
    W.toEuclideanLin v = ∑ m : Fin h, v m • (b m : EuclideanSpace ℂ (Fin d)) := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hW, mul_comm]

private lemma toEuclideanLin_isometric_proj_eq {d h : ℕ}
    {H₀ : Submodule ℂ (EuclideanSpace ℂ (Fin d))} (b : OrthonormalBasis (Fin h) ℂ H₀)
    (W : Matrix (Fin d) (Fin h) ℂ) (hW : ∀ i m, W i m = (b m : EuclideanSpace ℂ (Fin d)) i)
    {x : EuclideanSpace ℂ (Fin d)} (hx : x ∈ H₀) :
    W.toEuclideanLin (Wᴴ.toEuclideanLin x) = x := by
  rw [toEuclideanLin_isometric_basis_mulVec b W hW]
  have hcoeff : ∀ m : Fin h, Wᴴ.toEuclideanLin x m = ⟪b m, (⟨x, hx⟩ : H₀)⟫_ℂ := fun m ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hW]
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, mul_comm]
  simp_rw [hcoeff]
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using
    congrArg Subtype.val (b.sum_repr' ⟨x, hx⟩)

/-- Conversion from an arbitrary mixed-state quantum `k`-coloring to a projector `k`-coloring
(`lem:normal`): extracting a nonzero column `Ψ` of `Q.ρ` yields the intertwining relation
`A_{u,a} Ψ = Ψ B_{u,a}ᵀ`, so `range Ψ.toEuclideanLin` is invariant under every `A_{u,a}`, and
restricting to `stdOrthonormalBasis ℂ` gives Hermitian projections satisfying `eq:projectors`. -/
theorem QuantumColoring.toProjectorColoring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (Q : QuantumColoring G k) : Nonempty (ProjectorColoring G k) := by
  have hρ_ne : Q.ρ ≠ 0 := fun h0 ↦ by
    have htr := Q.isDensity_ρ.trace; rw [h0, Matrix.trace_zero] at htr; exact zero_ne_one htr
  obtain ⟨r₀, c₀, hrc0⟩ : ∃ r c : Fin Q.dA × Fin Q.dB, Q.ρ r c ≠ 0 := by
    by_contra h; push Not at h; exact hρ_ne (Matrix.ext fun r c ↦ h r c)
  let Ψ : Matrix (Fin Q.dA) (Fin Q.dB) ℂ := Matrix.of fun i j ↦ Q.ρ (i, j) c₀
  have hΨ_ne : Ψ ≠ 0 := fun h0 ↦ hrc0 (by simpa [Ψ] using congr_fun (congr_fun h0 r₀.1) r₀.2)
  have hcol_zero : ∀ {A : Matrix (Fin Q.dA) (Fin Q.dA) ℂ} {B : Matrix (Fin Q.dB) (Fin Q.dB) ℂ},
      A.PosSemidef → B.PosSemidef → (Q.ρ * (A ⊗ₖ B)).trace = 0 → A * Ψ * Bᵀ = 0 := by
    intro A B hA hB htr; rw [Matrix.trace_mul_comm] at htr
    have hAB := (mul_eq_zero_of_posSemidef_of_trace_mul_eq_zero (hA.kronecker hB)
      Q.isDensity_ρ.posSemidef htr).1
    rw [← kronecker_mul_col_eq A B Q.ρ c₀]; ext i j; simp [hAB]
  have hamp_eq : ∀ u : V, ∀ {a b : Fin k}, a ≠ b →
      Q.alicePOVM u a * Ψ * (Q.bobPOVM u b)ᵀ = 0 := fun u {a b} hab ↦
    hcol_zero ((Q.alicePOVM_isPOVM u).1 a) ((Q.bobPOVM_isPOVM u).1 b)
      (Q.bornProb_eq_zero_of_eq u a b hab)
  have hamp_adj : ∀ {u v : V}, G.Adj u v → ∀ a : Fin k,
      Q.alicePOVM u a * Ψ * (Q.bobPOVM v a)ᵀ = 0 := fun {u v} huv a ↦
    hcol_zero ((Q.alicePOVM_isPOVM u).1 a) ((Q.bobPOVM_isPOVM v).1 a)
      (Q.bornProb_eq_zero_of_adj u v huv a)
  have hinter : ∀ u : V, ∀ a : Fin k,
      Q.alicePOVM u a * Ψ = Q.alicePOVM u a * Ψ * (Q.bobPOVM u a)ᵀ ∧
        Q.alicePOVM u a * Ψ = Ψ * (Q.bobPOVM u a)ᵀ := fun u a ↦ by
    have h1 : Q.alicePOVM u a * Ψ = Q.alicePOVM u a * Ψ * (Q.bobPOVM u a)ᵀ := by
      have hB : ∑ b : Fin k, (Q.bobPOVM u b)ᵀ = 1 := by
        rw [← Matrix.transpose_sum, (Q.bobPOVM_isPOVM u).2, Matrix.transpose_one]
      calc Q.alicePOVM u a * Ψ
        _ = Q.alicePOVM u a * Ψ * ∑ b : Fin k, (Q.bobPOVM u b)ᵀ := by rw [hB, Matrix.mul_one]
        _ = ∑ b : Fin k, Q.alicePOVM u a * Ψ * (Q.bobPOVM u b)ᵀ := by rw [Matrix.mul_sum]
        _ = Q.alicePOVM u a * Ψ * (Q.bobPOVM u a)ᵀ := Finset.sum_eq_single a
            (fun b _ hba ↦ hamp_eq u hba.symm) (fun ha ↦ (ha (Finset.mem_univ a)).elim)
    have h2 : Ψ * (Q.bobPOVM u a)ᵀ = Q.alicePOVM u a * Ψ * (Q.bobPOVM u a)ᵀ := by
      calc Ψ * (Q.bobPOVM u a)ᵀ
        _ = (∑ b : Fin k, Q.alicePOVM u b) * Ψ * (Q.bobPOVM u a)ᵀ := by
            rw [(Q.alicePOVM_isPOVM u).2, Matrix.one_mul]
        _ = ∑ b : Fin k, Q.alicePOVM u b * Ψ * (Q.bobPOVM u a)ᵀ := by
            rw [Matrix.sum_mul, Matrix.sum_mul]
        _ = Q.alicePOVM u a * Ψ * (Q.bobPOVM u a)ᵀ := Finset.sum_eq_single a
            (fun b _ hba ↦ hamp_eq u hba) (fun ha ↦ (ha (Finset.mem_univ a)).elim)
    exact ⟨h1, h1.trans h2.symm⟩
  have hsq_Ψ : ∀ u a, Q.alicePOVM u a * Q.alicePOVM u a * Ψ = Q.alicePOVM u a * Ψ := fun u a ↦ by
    rw [Matrix.mul_assoc]; nth_rw 1 [(hinter u a).2]; rw [← Matrix.mul_assoc, ← (hinter u a).1]
  have hadj_Ψ : ∀ {u v}, G.Adj u v → ∀ a, Q.alicePOVM u a * Q.alicePOVM v a * Ψ = 0 :=
    fun huv a ↦ by rw [Matrix.mul_assoc, (hinter _ a).2, ← Matrix.mul_assoc, hamp_adj huv a]
  let H₀ : Submodule ℂ (EuclideanSpace ℂ (Fin Q.dA)) := LinearMap.range (Matrix.toEuclideanLin Ψ)
  let h : ℕ := Module.finrank ℂ H₀
  have hh_pos : 1 ≤ h := by
    have hlin_ne : Matrix.toEuclideanLin Ψ ≠ 0 := fun h0 ↦
      hΨ_ne (Matrix.toEuclideanLin.injective (by simpa using h0))
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hlin_ne
    exact Submodule.one_le_finrank_iff.mpr fun hbot ↦ by
      have hmem : Matrix.toEuclideanLin Ψ y ∈ H₀ := LinearMap.mem_range_self _ y
      rw [hbot, Submodule.mem_bot] at hmem; exact hy hmem
  let b : OrthonormalBasis (Fin h) ℂ H₀ := stdOrthonormalBasis ℂ H₀
  let W : Matrix (Fin Q.dA) (Fin h) ℂ :=
    Matrix.of fun i m ↦ (b m : EuclideanSpace ℂ (Fin Q.dA)) i
  have hW_entry : ∀ i m, W i m = (b m : EuclideanSpace ℂ (Fin Q.dA)) i := fun _ _ ↦ rfl
  have hWW : Wᴴ * W = 1 := by
    ext m₁ m₂
    have hdot : ⟪b m₁, b m₂⟫_ℂ = ∑ i : Fin Q.dA, star (W i m₁) * W i m₂ := by
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, hW_entry]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    change ∑ i : Fin Q.dA, star (W i m₁) * W i m₂ = _
    rw [← hdot, orthonormal_iff_ite.mp b.orthonormal m₁ m₂, Matrix.one_apply]
  have hW_mem : ∀ v : EuclideanSpace ℂ (Fin h), W.toEuclideanLin v ∈ H₀ := fun v ↦ by
    rw [toEuclideanLin_isometric_basis_mulVec b W hW_entry]
    exact H₀.sum_mem fun m _ ↦ H₀.smul_mem _ (b m).2
  have hA_mem : ∀ u a, ∀ {x : EuclideanSpace ℂ (Fin Q.dA)},
      x ∈ H₀ → (Q.alicePOVM u a).toEuclideanLin x ∈ H₀ := by
    rintro u a _ ⟨y, rfl⟩
    have hcomp := congrArg (fun M : Matrix _ _ ℂ ↦ M.toEuclideanLin y) (hinter u a).2
    simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] at hcomp
    rw [hcomp]; exact LinearMap.mem_range_self _ _
  have hconj_mul : ∀ A B C : Matrix (Fin Q.dA) (Fin Q.dA) ℂ,
      (∀ {x : EuclideanSpace ℂ (Fin Q.dA)}, x ∈ H₀ → B.toEuclideanLin x ∈ H₀) →
      A * B * Ψ = C * Ψ → (Wᴴ * A * W) * (Wᴴ * B * W) = Wᴴ * C * W := by
    intro A B C hB_mem hAB_Ψ
    apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro v
    obtain ⟨y, hy⟩ := hW_mem v
    have hid := toEuclideanLin_isometric_proj_eq b W hW_entry (hB_mem (hW_mem v))
    have heq : (Wᴴ).toEuclideanLin (A.toEuclideanLin (B.toEuclideanLin (Ψ.toEuclideanLin y))) =
        (Wᴴ).toEuclideanLin (C.toEuclideanLin (Ψ.toEuclideanLin y)) := by
      have h := congrArg (fun M : Matrix _ _ ℂ ↦ (Wᴴ).toEuclideanLin (M.toEuclideanLin y)) hAB_Ψ
      simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using h
    calc ((Wᴴ * A * W) * (Wᴴ * B * W)).toEuclideanLin v
      _ = (Wᴴ).toEuclideanLin (A.toEuclideanLin (W.toEuclideanLin
            ((Wᴴ).toEuclideanLin (B.toEuclideanLin (W.toEuclideanLin v))))) := by
          simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = (Wᴴ).toEuclideanLin (C.toEuclideanLin (W.toEuclideanLin v)) := by
          rw [hid, ← hy, heq, hy]
      _ = (Wᴴ * C * W).toEuclideanLin v := by
          simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  exact ⟨ProjectorColoring.mk' h hh_pos (fun u a ↦ Wᴴ * Q.alicePOVM u a * W)
    (fun u a ↦ by
      have hh := ((Q.alicePOVM_isPOVM u).1 a).isHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hh.eq, Matrix.mul_assoc])
    (fun u a ↦
      hconj_mul (Q.alicePOVM u a) (Q.alicePOVM u a) (Q.alicePOVM u a) (hA_mem u a) (hsq_Ψ u a))
    (fun u ↦ by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, (Q.alicePOVM_isPOVM u).2, Matrix.mul_one, hWW])
    (fun u v huv a ↦ by
      simpa using hconj_mul (Q.alicePOVM u a) (Q.alicePOVM v a) 0 (hA_mem v a)
        (by simpa using hadj_Ψ huv a))⟩

/-- Projector normal form (`lem:normal`): a graph admits a mixed-state quantum `k`-coloring if and
only if it admits a projector `k`-coloring. -/
theorem nonempty_quantumColoring_iff_nonempty_projectorColoring {V : Type*} (G : SimpleGraph V)
    (k : ℕ) : Nonempty (QuantumColoring G k) ↔ Nonempty (ProjectorColoring G k) :=
  ⟨fun ⟨Q⟩ ↦ Q.toProjectorColoring, fun ⟨P⟩ ↦ ⟨P.toQuantumColoring⟩⟩

/-- Equivalence between `ProjectorColoring` and the canonical `SimpleGraph.IsQuantumColorable`
predicate. -/
theorem nonempty_projectorColoring_iff_isQuantumColorable {V : Type*} (G : SimpleGraph V)
    (k : ℕ) : Nonempty (ProjectorColoring G k) ↔ G.IsQuantumColorable k := by
  rw [SimpleGraph.isQuantumColorable_def]
  exact ⟨fun ⟨P⟩ ↦ ⟨P.h, P.proj, P.isQuantumColoring⟩, fun ⟨d, P, hP⟩ ↦ ⟨⟨d, P, hP⟩⟩⟩

/-- Equivalence between arbitrary mixed-state `QuantumColoring` and
`SimpleGraph.IsQuantumColorable`. -/
theorem nonempty_quantumColoring_iff_isQuantumColorable {V : Type*} (G : SimpleGraph V)
    (k : ℕ) : Nonempty (QuantumColoring G k) ↔ G.IsQuantumColorable k :=
  (nonempty_quantumColoring_iff_nonempty_projectorColoring G k).trans
    (nonempty_projectorColoring_iff_isQuantumColorable G k)

/-- Agreement between the mixed-state POVM quantum chromatic number `quantumChromaticNumber G` and
the canonical `SimpleGraph.quantumChromaticNumber G`. -/
theorem quantumChromaticNumber_eq_simpleGraph_quantumChromaticNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) : quantumChromaticNumber G = G.quantumChromaticNumber :=
  le_antisymm
    (quantumChromaticNumber_le_of_coloring
      ((nonempty_quantumColoring_iff_isQuantumColorable G G.quantumChromaticNumber).mpr
        (SimpleGraph.isQuantumColorable_quantumChromaticNumber G)).some)
    (SimpleGraph.quantumChromaticNumber_le_of_isQuantumColorable
      ((nonempty_quantumColoring_iff_isQuantumColorable G (quantumChromaticNumber G)).mp
        (nonempty_quantumColoring_quantumChromaticNumber G)))

private lemma colorable_two_of_projectorColoring {V : Type*} {G : SimpleGraph V}
    (P : ProjectorColoring G 2) : G.Colorable 2 := by
  classical
  have h1sub : ∀ w : V, P.proj w 1 = 1 - P.proj w 0 := fun w ↦ by
    have h := P.sum_proj w; rw [Fin.sum_univ_two] at h; exact eq_sub_of_add_eq' h
  have hadj_sum : ∀ {u v : V}, G.Adj u v → P.proj v 0 = 1 - P.proj u 0 := fun {u v} huv ↦ by
    have h1 := P.mul_eq_zero_of_adj u v huv 1
    simp only [h1sub u, h1sub v, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      P.mul_eq_zero_of_adj u v huv 0, sub_zero] at h1
    exact eq_sub_of_add_eq' (by rw [← sub_zero (1 : Matrix _ _ ℂ), ← h1]; abel)
  have hne_comp : ∀ r : V, P.proj r 0 ≠ 1 - P.proj r 0 := fun r hEq ↦ by
    have hsum : P.proj r 0 + P.proj r 0 = 1 := by nth_rw 2 [hEq]; abel
    have hmul := congrArg (fun M ↦ P.proj r 0 * M) hsum
    rw [Matrix.mul_add, P.idempotent_proj r 0, Matrix.mul_one] at hmul
    have h0 : P.proj r 0 = 0 := by rw [← sub_self (P.proj r 0)]; nth_rw 2 [← hmul]; abel
    have h10 : (0 : Matrix (Fin P.h) (Fin P.h) ℂ) = 1 := by rwa [h0, zero_add] at hsum
    have h00 := congr_fun (congr_fun h10 ⟨0, P.h_pos⟩) ⟨0, P.h_pos⟩; simp at h00
  have hwalk : ∀ {u r : V}, G.Walk u r →
      P.proj u 0 = P.proj r 0 ∨ P.proj u 0 = 1 - P.proj r 0 := fun w ↦ by
    induction w with
    | nil => exact Or.inl rfl
    | @cons u v r huv _ ih =>
      have hadj := hadj_sum huv.symm
      rcases ih with h | h
      · exact Or.inr (by rw [hadj, h])
      · exact Or.inl (by rw [hadj, h]; abel)
  let rep : V → V := fun u ↦ Quot.out (G.connectedComponentMk u)
  refine ⟨SimpleGraph.Coloring.mk (fun u ↦ if P.proj u 0 = P.proj (rep u) 0 then 0 else 1) ?_⟩
  intro u v huv hEq
  have hrep : rep u = rep v :=
    congrArg Quot.out (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv))
  have hreach : G.Reachable u (rep u) :=
    (SimpleGraph.ConnectedComponent.eq).mp (Quot.out_eq (G.connectedComponentMk u)).symm
  have hvu := hadj_sum huv
  rw [← hrep] at hEq
  rcases hreach.elim fun w ↦ hwalk w with hu | hu
  · have hv_ne : P.proj v 0 ≠ P.proj (rep u) 0 := by rw [hvu, hu]; exact (hne_comp (rep u)).symm
    simp [hu, hv_ne] at hEq
  · have hu_ne : P.proj u 0 ≠ P.proj (rep u) 0 := by rw [hu]; exact (hne_comp (rep u)).symm
    have hv_eq : P.proj v 0 = P.proj (rep u) 0 := by rw [hvu, hu]; abel
    simp [hu_ne, hv_eq] at hEq

/-- If `G` is two-colorable and has at least one edge, then `quantumChromaticNumber G = 2`. -/
theorem quantumChromaticNumber_eq_two_of_colorable_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hc : G.Colorable 2) (hedge : ∃ u v : V, G.Adj u v) : quantumChromaticNumber G = 2 :=
  le_antisymm (quantumChromaticNumber_le_of_colorable hc)
    (two_le_quantumChromaticNumber_of_adj hedge.choose_spec.choose_spec)

/-- Characterization of two-colorable graphs (`rem:odd-coloring-literature`):
`quantumChromaticNumber G = 2 ↔ G.chromaticNumber = 2`. -/
theorem quantumChromaticNumber_eq_two_iff_chromaticNumber_eq_two {V : Type*} [Finite V]
    (G : SimpleGraph V) : quantumChromaticNumber G = 2 ↔ G.chromaticNumber = 2 := by
  constructor
  · intro hq
    obtain ⟨Q⟩ := nonempty_quantumColoring_quantumChromaticNumber G
    obtain ⟨P⟩ := (hq ▸ Q).toProjectorColoring
    have hnc1 : ¬ G.Colorable 1 := fun hc1 ↦ by
      have := quantumChromaticNumber_le_of_colorable hc1; omega
    exact SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨colorable_two_of_projectorColoring P, hnc1⟩
  · intro hc
    obtain ⟨hc2, hnc1⟩ := SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp hc
    have hne_bot : G ≠ ⊥ := by rwa [SimpleGraph.colorable_one_iff] at hnc1
    exact quantumChromaticNumber_eq_two_of_colorable_two hc2
      (SimpleGraph.ne_bot_iff_exists_adj.mp hne_bot)

/-! ### 3. Quantum Hoffman Bound (`lem:hoffman`) and Theorem `thm:quantum-coloring` -/

private lemma quadForm_projectorColoring_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (P : ProjectorColoring G k) (a : Fin k) :
    ∑ i : Fin P.h, ∑ j : Fin P.h,
      (star (fun u ↦ P.proj u a i j) ⬝ᵥ (G.adjMatrix ℂ *ᵥ (fun u ↦ P.proj u a i j))).re = 0 := by
  have hC :
      (∑ i : Fin P.h, ∑ j : Fin P.h,
          star (fun u ↦ P.proj u a i j) ⬝ᵥ (G.adjMatrix ℂ *ᵥ (fun u ↦ P.proj u a i j))) =
        ∑ u : V, ∑ v : V, G.adjMatrix ℂ u v * (P.proj u a * P.proj v a).trace := by
    calc (∑ i : Fin P.h, ∑ j : Fin P.h,
            star (fun u ↦ P.proj u a i j) ⬝ᵥ (G.adjMatrix ℂ *ᵥ (fun u ↦ P.proj u a i j)))
      _ = ∑ p : Fin P.h × Fin P.h, ∑ q : V × V,
            G.adjMatrix ℂ q.1 q.2 * (P.proj q.1 a p.2 p.1 * P.proj q.2 a p.1 p.2) := by
          simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Pi.star_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          have hconj : star (P.proj u a i j) = P.proj u a j i := by
            simpa [Matrix.conjTranspose_apply] using
              congr_fun (congr_fun (P.isHermitian_proj u a).eq j) i
          rw [hconj]; ring
      _ = ∑ q : V × V, ∑ p : Fin P.h × Fin P.h,
            G.adjMatrix ℂ q.1 q.2 * (P.proj q.1 a p.2 p.1 * P.proj q.2 a p.1 p.2) :=
          Finset.sum_comm
      _ = ∑ u : V, ∑ v : V, G.adjMatrix ℂ u v * (P.proj u a * P.proj v a).trace := by
          simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
  have h0 : ∑ u : V, ∑ v : V, G.adjMatrix ℂ u v * (P.proj u a * P.proj v a).trace = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · rw [P.mul_eq_zero_of_adj u v huv a, Matrix.trace_zero, mul_zero]
    · simp [SimpleGraph.adjMatrix_apply, huv]
  rw [← Complex.zero_re, ← h0, ← hC, Complex.re_sum]; simp_rw [Complex.re_sum]

private lemma sum_normSq_projectorColoring {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : ProjectorColoring G k) :
    ∑ a : Fin k, ∑ i : Fin P.h, ∑ j : Fin P.h,
        (star (fun u ↦ P.proj u a i j) ⬝ᵥ (fun u ↦ P.proj u a i j)).re =
      (Fintype.card V : ℝ) * (P.h : ℝ) := by
  have heq : ∀ a : Fin k, (∑ i : Fin P.h, ∑ j : Fin P.h,
      (star (fun u ↦ P.proj u a i j) ⬝ᵥ (fun u ↦ P.proj u a i j)).re) =
      ∑ u : V, (P.proj u a).trace.re := fun a ↦ by
    have h1 : ∀ i j, (star (fun u ↦ P.proj u a i j) ⬝ᵥ (fun u ↦ P.proj u a i j)).re =
        ∑ u : V, Complex.normSq (P.proj u a i j) := fun i j ↦ by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.re_sum, Complex.ofReal_re]
    simp_rw [h1]
    calc ∑ i : Fin P.h, ∑ j : Fin P.h, ∑ u : V, Complex.normSq (P.proj u a i j)
      _ = ∑ i : Fin P.h, ∑ u : V, ∑ j : Fin P.h, Complex.normSq (P.proj u a i j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u : V, ∑ i : Fin P.h, ∑ j : Fin P.h, Complex.normSq (P.proj u a i j) :=
          Finset.sum_comm
      _ = ∑ u : V, (P.proj u a).trace.re := Finset.sum_congr rfl fun u _ ↦ by
          rw [sum_normSq_eq_re_trace_conjTranspose_mul_self, (P.isHermitian_proj u a).eq,
            P.idempotent_proj u a]
  simp_rw [heq]; rw [Finset.sum_comm]
  have hu : ∀ u : V, ∑ a : Fin k, (P.proj u a).trace.re = (P.h : ℝ) := fun u ↦ by
    rw [← Complex.re_sum, ← Matrix.trace_sum, P.sum_proj u, Matrix.trace_one, Complex.natCast_re,
      Fintype.card_fin]
  simp_rw [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma card_sq_mul_le_sum_normSq_sum_proj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (P : ProjectorColoring G k) :
    (Fintype.card V : ℝ) ^ 2 * (P.h : ℝ) ≤
      (k : ℝ) * ∑ a : Fin k, ∑ i : Fin P.h, ∑ j : Fin P.h,
        Complex.normSq ((∑ u : V, P.proj u a) i j) := by
  let T : Fin k → Matrix (Fin P.h) (Fin P.h) ℂ := fun a ↦ ∑ u : V, P.proj u a
  have hsum_T : ∑ a : Fin k, T a = (Fintype.card V : ℂ) • (1 : Matrix (Fin P.h) (Fin P.h) ℂ) := by
    simp only [T]; rw [Finset.sum_comm]
    simp_rw [P.sum_proj, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  have hlhs : (Fintype.card V : ℝ) ^ 2 * (P.h : ℝ) =
      ∑ p : Fin P.h × Fin P.h, Complex.normSq ((∑ a : Fin k, T a) p.1 p.2) := by
    rw [hsum_T, Fintype.sum_prod_type]
    have hdiag : ∀ i : Fin P.h,
        ∑ j : Fin P.h,
            Complex.normSq (((Fintype.card V : ℂ) • (1 : Matrix (Fin P.h) (Fin P.h) ℂ)) i j) =
          (Fintype.card V : ℝ) ^ 2 := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp [Complex.normSq_natCast, sq]
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hswap : (∑ a : Fin k, ∑ i : Fin P.h, ∑ j : Fin P.h, Complex.normSq (T a i j)) =
      ∑ p : Fin P.h × Fin P.h, ∑ a : Fin k, Complex.normSq (T a p.1 p.2) :=
    (Finset.sum_congr rfl fun a _ ↦
      (Fintype.sum_prod_type fun p ↦ Complex.normSq (T a p.1 p.2)).symm).trans Finset.sum_comm
  rw [hlhs, hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
    (f := fun a ↦ ‖T a p.1 p.2‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  simp_rw [Complex.normSq_eq_norm_sq, Matrix.sum_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs

/-- Regular-graph quantum Hoffman bound (`lem:hoffman`): if a nonempty finite `D`-regular simple
graph `G` has least adjacency eigenvalue `minAdjEigenvalue G < 0`, then every `ProjectorColoring`
with `k` colors satisfies `1 - D / minAdjEigenvalue G ≤ k`. -/
theorem one_sub_div_minAdjEigenvalue_le_of_projectorColoring {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {D k : ℕ}
    (hreg : G.IsRegularOfDegree D) (hτ : minAdjEigenvalue G < 0) (P : ProjectorColoring G k) :
    1 - (D : ℝ) / minAdjEigenvalue G ≤ (k : ℝ) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr P.toQuantumColoring.one_le_colors
  have hh_pos : (0 : ℝ) < (P.h : ℝ) := Nat.cast_pos.mpr P.h_pos
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  let f : Fin k → Fin P.h → Fin P.h → V → ℂ := fun a i j u ↦ P.proj u a i j
  let T : Fin k → Matrix (Fin P.h) (Fin P.h) ℂ := fun a ↦ ∑ u : V, P.proj u a
  have hproj_a : ∀ a : Fin k,
      ∑ i : Fin P.h, ∑ j : Fin P.h, Complex.normSq (star (normConstVec V) ⬝ᵥ f a i j) =
        (∑ i : Fin P.h, ∑ j : Fin P.h, Complex.normSq (T a i j)) / (Fintype.card V : ℝ) := by
    intro a; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdot : star (normConstVec V) ⬝ᵥ f a i j =
        (((Real.sqrt (Fintype.card V))⁻¹ : ℝ) : ℂ) * T a i j := by
      simp only [dotProduct, Pi.star_apply, normConstVec_apply, Complex.star_def,
        Complex.conj_ofReal, T, Matrix.sum_apply, Finset.mul_sum, f]
    have hsq : (Real.sqrt (Fintype.card V))⁻¹ * (Real.sqrt (Fintype.card V))⁻¹ =
        (Fintype.card V : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hN_pos.le]
    rw [hdot, Complex.normSq_mul, Complex.normSq_ofReal, hsq, div_eq_inv_mul]
  have hspec := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
        minAdjEigenvalue_add_regular_proj_le_re_quadForm hreg (f a i j)
  have hquad : ∀ a : Fin k, ∑ i : Fin P.h, ∑ j : Fin P.h,
      (star (f a i j) ⬝ᵥ (G.adjMatrix ℂ *ᵥ f a i j)).re = 0 :=
    quadForm_projectorColoring_eq_zero P
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hquad, Finset.sum_const_zero] at hspec
  rw [sum_normSq_projectorColoring P] at hspec
  have hD_sub_pos : 0 < (D : ℝ) - minAdjEigenvalue G := by
    have : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D; linarith
  have hterm2 :
      ((D : ℝ) - minAdjEigenvalue G) * ((Fintype.card V : ℝ) * (P.h : ℝ) / (k : ℝ)) ≤
        ((D : ℝ) - minAdjEigenvalue G) * ∑ a : Fin k, ∑ i : Fin P.h, ∑ j : Fin P.h,
          Complex.normSq (star (normConstVec V) ⬝ᵥ f a i j) := by
    refine mul_le_mul_of_nonneg_left ?_ hD_sub_pos.le
    simp_rw [hproj_a, ← Finset.sum_div]; rw [div_le_div_iff₀ hk_pos hN_pos]
    calc ((Fintype.card V : ℝ) * (P.h : ℝ)) * (Fintype.card V : ℝ)
      _ = (Fintype.card V : ℝ) ^ 2 * (P.h : ℝ) := by ring
      _ ≤ (k : ℝ) * ∑ a : Fin k, ∑ i : Fin P.h, ∑ j : Fin P.h, Complex.normSq (T a i j) :=
          card_sq_mul_le_sum_normSq_sum_proj P
      _ = (∑ a : Fin k, ∑ i : Fin P.h, ∑ j : Fin P.h, Complex.normSq (T a i j)) * (k : ℝ) := by
          ring
  have hcomb := (add_le_add
    (le_refl (minAdjEigenvalue G * ((Fintype.card V : ℝ) * (P.h : ℝ)))) hterm2).trans hspec
  have hfactored : ((Fintype.card V : ℝ) * (P.h : ℝ)) *
      (minAdjEigenvalue G + ((D : ℝ) - minAdjEigenvalue G) / (k : ℝ)) ≤ 0 := by
    linarith [show minAdjEigenvalue G * ((Fintype.card V : ℝ) * (P.h : ℝ)) +
        ((D : ℝ) - minAdjEigenvalue G) * ((Fintype.card V : ℝ) * (P.h : ℝ) / (k : ℝ)) =
      ((Fintype.card V : ℝ) * (P.h : ℝ)) *
        (minAdjEigenvalue G + ((D : ℝ) - minAdjEigenvalue G) / (k : ℝ)) by ring]
  have hmul_k := mul_le_mul_of_nonneg_right
    (nonpos_of_mul_nonpos_right hfactored (mul_pos hN_pos hh_pos)) hk_pos.le
  rw [zero_mul, add_mul, div_mul_cancel₀ _ hk_pos.ne'] at hmul_k
  calc 1 - (D : ℝ) / minAdjEigenvalue G
    _ = ((D : ℝ) - minAdjEigenvalue G) / (-minAdjEigenvalue G) := by field_simp [hτ.ne]; ring
    _ ≤ (k : ℝ) := (div_le_iff₀' (neg_pos.mpr hτ)).mpr (by linarith)

/-- Regular-graph quantum Hoffman bound (`lem:hoffman`) in canonical `SimpleGraph.IsQuantumColoring`
form: for any nonempty finite `D`-regular graph `G` with `minAdjEigenvalue G < 0`, every
`G.IsQuantumColoring d k P` satisfies `1 - D / minAdjEigenvalue G ≤ k`. -/
theorem one_sub_div_minAdjEigenvalue_le_of_isQuantumColoring {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {D d k : ℕ}
    (hreg : G.IsRegularOfDegree D) (hτ : minAdjEigenvalue G < 0)
    {P : V → Fin k → Matrix (Fin d) (Fin d) ℂ} (hP : G.IsQuantumColoring d k P) :
    1 - (D : ℝ) / minAdjEigenvalue G ≤ (k : ℝ) :=
  one_sub_div_minAdjEigenvalue_le_of_projectorColoring hreg hτ ⟨d, P, hP⟩

/-- Regular-graph quantum Hoffman bound (`lem:hoffman`): for any nonempty finite `D`-regular
simple graph `G` with least adjacency eigenvalue `minAdjEigenvalue G < 0`,
`1 - D / minAdjEigenvalue G ≤ quantumChromaticNumber G`. -/
theorem one_sub_div_minAdjEigenvalue_le_quantumChromaticNumber {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hτ : minAdjEigenvalue G < 0) :
    1 - (D : ℝ) / minAdjEigenvalue G ≤ (quantumChromaticNumber G : ℝ) :=
  one_sub_div_minAdjEigenvalue_le_of_projectorColoring hreg hτ
    (nonempty_quantumColoring_quantumChromaticNumber G).some.toProjectorColoring.some

/-- Regular-graph quantum Hoffman bound (`lem:hoffman`) for canonical
`SimpleGraph.quantumChromaticNumber`. -/
theorem one_sub_div_minAdjEigenvalue_le_simpleGraph_quantumChromaticNumber {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) (hτ : minAdjEigenvalue G < 0) :
    1 - (D : ℝ) / minAdjEigenvalue G ≤ (G.quantumChromaticNumber : ℝ) := by
  rw [← quantumChromaticNumber_eq_simpleGraph_quantumChromaticNumber G]
  exact one_sub_div_minAdjEigenvalue_le_quantumChromaticNumber hreg hτ

/-- Explicit Fourier rank-one projector `n`-coloring of `balancedHadamardGraph q ℓ n` using the
columns of `diag(ζ_q^{x_j}) F_n`. -/
noncomputable def fourierProjectorColoring {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) : ProjectorColoring (balancedHadamardGraph q ℓ n) n :=
  have : NeZero q := ⟨by omega⟩
  ProjectorColoring.mk' n (by nlinarith) (fourierProj q n) (fourierProj_isHermitian q n)
    (fun x a ↦ by rw [fourierProj_mul_eq_ite (by nlinarith) x a a]; simp)
    (sum_fourierProj (by nlinarith))
    (fun _ _ huv a ↦ fourierProj_mul_eq_zero_of_adj hq hℓ hn huv a)

/-- Explicit proper two-coloring of `balancedHadamardGraph q ℓ n` in the odd-parity regime
`Odd ((q - 1) * ℓ)`, given by the coordinate-sum bipartition label `oddBipartitionLabel`. -/
def oddBipartitionColoring {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ) (hodd : Odd ((q - 1) * ℓ)) :
    (balancedHadamardGraph q ℓ n).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk
    (fun x ↦ ⟨oddBipartitionLabel x, by
      rcases oddBipartitionLabel_eq_zero_or_one x with h | h <;> omega⟩)
    (fun {u v} huv hEq ↦ by
      have hval : oddBipartitionLabel u = oddBipartitionLabel v := congrArg Fin.val hEq
      have hflip := oddBipartitionLabel_eq_one_sub_of_adj hq hℓ hodd huv
      rcases oddBipartitionLabel_eq_zero_or_one u with h | h <;> omega)

private lemma exists_adj_balancedHadamardGraph {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) : ∃ u v : Fin n → ZMod q, (balancedHadamardGraph q ℓ n).Adj u v := by
  have : NeZero q := ⟨by omega⟩
  have hdeg : ((balancedHadamardGraph q ℓ n).neighborFinset 0).card = balancedDegree q ℓ n :=
    isRegularOfDegree_balancedHadamardGraph hq hℓ hn 0
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (hdeg ▸ balancedDegree_pos hn)
  exact ⟨0, v, ((balancedHadamardGraph q ℓ n).mem_neighborFinset 0 v).mp hv⟩

/-- In the odd-parity regime `Odd ((q - 1) * ℓ)`, the classical chromatic number of
`balancedHadamardGraph q ℓ n` equals `2`. -/
theorem chromaticNumber_balancedHadamardGraph_of_odd {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) (hodd : Odd ((q - 1) * ℓ)) :
    (balancedHadamardGraph q ℓ n).chromaticNumber = 2 := by
  obtain ⟨_, _, huv⟩ := exists_adj_balancedHadamardGraph hq hℓ hn
  exact le_antisymm (oddBipartitionColoring hq hℓ hodd).colorable.chromaticNumber_le
    (SimpleGraph.two_le_chromaticNumber_of_adj huv)

/-- Upper bound `quantumChromaticNumber (balancedHadamardGraph q ℓ n) ≤ n` valid in both parities
via `fourierProjectorColoring`. -/
theorem quantumChromaticNumber_balancedHadamardGraph_le {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] : quantumChromaticNumber (balancedHadamardGraph q ℓ n) ≤ n :=
  quantumChromaticNumber_le_of_coloring (fourierProjectorColoring hq hℓ hn).toQuantumColoring

/-- Even-parity quantum chromatic number (`thm:quantum-coloring`): for `2 ≤ q`, `1 ≤ ℓ`,
`n = q * ℓ`, and `Even ((q - 1) * ℓ)`,
`quantumChromaticNumber (balancedHadamardGraph q ℓ n) = n`. -/
theorem quantumChromaticNumber_balancedHadamardGraph_of_even {q ℓ n : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ) (hpar : Even ((q - 1) * ℓ)) [NeZero q] :
    quantumChromaticNumber (balancedHadamardGraph q ℓ n) = n := by
  have hle := quantumChromaticNumber_balancedHadamardGraph_le hq hℓ hn
  have hτ := minAdjEigenvalue_balancedHadamardGraph_of_even hq hℓ hn hpar
  have hn3 := three_le_of_even_balanced hq hℓ hn hpar
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by exact_mod_cast (show (0 : ℤ) < n - 1 by omega)
  have hDpos : (0 : ℝ) < (balancedDegree q ℓ n : ℝ) := Nat.cast_pos.mpr (balancedDegree_pos hn)
  have hτ_neg : minAdjEigenvalue (balancedHadamardGraph q ℓ n) < 0 := by
    rw [hτ]; exact div_neg_of_neg_of_pos (Left.neg_neg_iff.mpr hDpos) hn1_pos
  have hlow := one_sub_div_minAdjEigenvalue_le_quantumChromaticNumber
    (isRegularOfDegree_balancedHadamardGraph hq hℓ hn) hτ_neg
  have hcalc : 1 - (balancedDegree q ℓ n : ℝ) / minAdjEigenvalue (balancedHadamardGraph q ℓ n) =
      (n : ℝ) := by rw [hτ]; field_simp [hDpos.ne', hn1_pos.ne']; ring
  exact le_antisymm hle (by exact_mod_cast (hcalc ▸ hlow))

/-- Odd-parity quantum chromatic number (`thm:quantum-coloring`): for `2 ≤ q`, `1 ≤ ℓ`,
`n = q * ℓ`, and `Odd ((q - 1) * ℓ)`,
`quantumChromaticNumber (balancedHadamardGraph q ℓ n) = 2`. -/
theorem quantumChromaticNumber_balancedHadamardGraph_of_odd {q ℓ n : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ) (hodd : Odd ((q - 1) * ℓ)) [NeZero q] :
    quantumChromaticNumber (balancedHadamardGraph q ℓ n) = 2 :=
  quantumChromaticNumber_eq_two_of_colorable_two (oddBipartitionColoring hq hℓ hodd).colorable
    (exists_adj_balancedHadamardGraph hq hℓ hn)

/-- Full parity classification of the quantum chromatic number (`thm:quantum-coloring`):
for `2 ≤ q`, `1 ≤ ℓ`, and `n = q * ℓ`, `quantumChromaticNumber (balancedHadamardGraph q ℓ n)`
equals `n` when `(q - 1) * ℓ` is even, and equals `2` (matching the classical chromatic number
via an unentangled coloring) when `(q - 1) * ℓ` is odd. -/
theorem quantumChromaticNumber_balancedHadamardGraph {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] :
    (Even ((q - 1) * ℓ) → quantumChromaticNumber (balancedHadamardGraph q ℓ n) = n) ∧
    (Odd ((q - 1) * ℓ) →
      quantumChromaticNumber (balancedHadamardGraph q ℓ n) = 2 ∧
        (balancedHadamardGraph q ℓ n).chromaticNumber = 2) :=
  ⟨fun hpar ↦ quantumChromaticNumber_balancedHadamardGraph_of_even hq hℓ hn hpar,
   fun hodd ↦ ⟨quantumChromaticNumber_balancedHadamardGraph_of_odd hq hℓ hn hodd,
     chromaticNumber_balancedHadamardGraph_of_odd hq hℓ hn hodd⟩⟩

/-- Full parity classification of canonical `SimpleGraph.quantumChromaticNumber` for
`balancedHadamardGraph q ℓ n` (`thm:quantum-coloring`). -/
theorem simpleGraph_quantumChromaticNumber_balancedHadamardGraph {q ℓ n : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ) [NeZero q] :
    (Even ((q - 1) * ℓ) → (balancedHadamardGraph q ℓ n).quantumChromaticNumber = n) ∧
    (Odd ((q - 1) * ℓ) →
      (balancedHadamardGraph q ℓ n).quantumChromaticNumber = 2 ∧
        (balancedHadamardGraph q ℓ n).chromaticNumber = 2) := by
  rw [← quantumChromaticNumber_eq_simpleGraph_quantumChromaticNumber]
  exact quantumChromaticNumber_balancedHadamardGraph hq hℓ hn

end Papers.arxiv_2609_15757
