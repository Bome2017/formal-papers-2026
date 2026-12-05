module

public import Papers.arxiv_2608_23655.Determinant
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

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
# Spectral Radius Bounds and Perron–Frobenius Comparison for $\mathbb{T}$-Gain Digraphs

This module formalizes Section 3 (`main-5.tex:311-541`) of
*"On Spectra of $\mathbb{T}$-Gain Digraphs"* (`arXiv:2608.23655`) under standard Lean axioms:

- Maximum outdegree `maxOutDegree` and spectral radius bridge lemmas for `specRadius` and
  `Matrix.perronRoot`.
- **Theorem 3.1 (`a`)**: `perron_frobenius_irreducible` for nonnegative irreducible real
  matrices on nontrivial finite vertex sets ($n \ge 2$).
- **Theorem 3.2 (`b`)**: `isIrreducible_adjMatrix_iff_isStronglyConnected` for nontrivial vertex
  sets ($n \ge 2$), together with the `Fin 1` counterexample
  `adjMatrix_fin_one_stronglyConnected_not_isIrreducible` documenting the missing $n \ge 2$ /
  loop-free hypothesis on $n = 1$.
- **Lemma 3.4 (`lem:mubalance`)**: `isMuBalanced_iff_isSwitchingEquiv_const` characterizing
  $\mu$-balance via switching equivalence to $(D, \mu \cdot \mathbf{1})$ for strongly connected
  digraphs.
- **Theorem 3.5 (`thm:horn`)**: `specRadius_le_of_norm_le` ($\rho(M) \le \rho(|M|) \le \rho(N)$
  when $|M| \le N$).
- **Theorem 3.6 (`thm:wielandt`)**: `wielandt_diagonal_unitary` (Wielandt's equality theorem for
  irreducible domination), proved directly from irreducible subinvariance and circle phase
  alignment.
- **Theorem 3.7 (`thm:rho-comparison`)**: `specRadius_gainAdjMatrix_le_and_eq_iff`
  ($\rho(\Phi) \le \rho(D)$ with equality iff $\Phi$ is $\mu$-balanced for some
  $\mu \in \mathbb{T}$), handling both `Subsingleton V` and `Nontrivial V`, plus the
  conjugate-gain digon remark `mu_eq_one_or_neg_one_of_digon` ($\mu \in \{1, -1\}$).
- **Theorem 3.8 (`them:upp`)**: `specRadius_gainAdjMatrix_le_maxOutDegree`
  ($\rho(\Phi) \le \Delta^+$).
- **Corollary 3.9 (`cor:geom-bound-equality`)**: `specRadius_gainAdjMatrix_eq_maxOutDegree_iff`
  ($\rho(\Phi) = \Delta^+$ iff $D$ is $\Delta^+$-out-regular and $\Phi$ is $\mu$-balanced).
- **Theorem 3.10 (`thm:lower-digon`)**: `digonCount` and
  `sqrt_two_mul_digonCount_div_card_le_specRadius` ($\sqrt{2q/n} \le \rho(\Phi)$ when digons carry
  conjugate gains).
-/

public section

open Finset Function Complex Polynomial
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2608_23655

section MaxOutDegreeAndSpecRadius

variable {V : Type*}

/-- Maximum outdegree $\Delta^+(D) = \max_{v \in V} \deg^+(v)$ of a finite digraph `D`. -/
noncomputable def maxOutDegree [Fintype V] (D : Digraph V) : ℕ :=
  Finset.univ.sup (fun v : V ↦ D.outDegree v)

theorem maxOutDegree_def [Fintype V] (D : Digraph V) :
    maxOutDegree D = Finset.univ.sup (fun v : V ↦ D.outDegree v) := by
  rw [maxOutDegree]

theorem outDegree_le_maxOutDegree [Fintype V] (D : Digraph V) (v : V) :
    D.outDegree v ≤ maxOutDegree D := by
  rw [maxOutDegree_def]
  exact Finset.le_sup (f := fun w : V ↦ D.outDegree w) (Finset.mem_univ v)

theorem exists_outDegree_eq_maxOutDegree [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ v : V, D.outDegree v = maxOutDegree D := by
  rw [maxOutDegree_def]
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty D.outDegree
  exact ⟨v, hv.symm⟩

private theorem adjMatrix_complex_eq_map_ofReal (D : Digraph V) :
    D.adjMatrix ℂ = (D.adjMatrix ℝ).map Complex.ofReal := by
  ext u v; exact (D.ofReal_adjMatrix_apply u v).symm

/-- Spectral radius of `D.adjMatrix ℂ` equals the real Perron root of `D.adjMatrix ℝ`. -/
theorem specRadius_adjMatrix_eq_perronRoot [Fintype V] (D : Digraph V) :
    specRadius (D.adjMatrix ℂ) = Matrix.perronRoot (D.adjMatrix ℝ) := by
  rw [specRadius_def, adjMatrix_complex_eq_map_ofReal, Matrix.perronRoot_def]

/-- Characterization of `ENNReal.ofReal (specRadius M)` as `spectralRadius ℂ M`. -/
theorem ofReal_specRadius_eq_spectralRadius [Fintype V] (M : Matrix V V ℂ) :
    ENNReal.ofReal (specRadius M) = spectralRadius ℂ M := by
  classical
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  have hspec := spectrum.spectralRadius_eq_gelfandRadius M
  rw [specRadius_def, hspec, ENNReal.toReal_ofReal (gelfandRadius_nonneg M)]

/-- Every eigenvalue $\mu \in \mathrm{spec}(M)$ satisfies $\|\mu\| \le \rho(M)$. -/
theorem norm_le_specRadius_of_mem_spectrum [Fintype V] [DecidableEq V]
    {M : Matrix V V ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    ‖μ‖ ≤ specRadius M := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
    rw [spectralRadius_eq_of_unital M]
    exact le_iSup₂_of_le μ hμ le_rfl
  rw [← ofReal_specRadius_eq_spectralRadius M, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (specRadius_nonneg M)).mp hle

/-- On a nonempty finite vertex set, some complex eigenvalue of `M` attains `specRadius M`. -/
theorem exists_mem_spectrum_norm_eq_specRadius [Fintype V] [DecidableEq V] [Nonempty V]
    (M : Matrix V V ℂ) :
    ∃ μ ∈ spectrum ℂ M, ‖μ‖ = specRadius M := by
  classical
  have hsplit : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  have hcard : 0 < M.charpoly.roots.card := by
    rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
    exact Fintype.card_pos
  have hne_fin : M.charpoly.roots.toFinset.Nonempty :=
    Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp hcard)
  obtain ⟨μ, hμ_mem, hμ_max⟩ :=
    Finset.exists_max_image M.charpoly.roots.toFinset (fun z : ℂ ↦ ‖z‖) hne_fin
  have hμ_spec : μ ∈ spectrum ℂ M := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hμ_mem)
  refine ⟨μ, hμ_spec, le_antisymm (norm_le_specRadius_of_mem_spectrum hμ_spec) ?_⟩
  have hspec_le : spectralRadius ℂ M ≤ (‖μ‖₊ : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital M]
    refine iSup₂_le fun ν hν ↦ ENNReal.coe_le_coe.mpr <| hμ_max ν ?_
    exact Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots M.charpoly_monic.ne_zero).mpr <|
      Matrix.mem_spectrum_iff_isRoot_charpoly.mp hν
  rw [← ofReal_specRadius_eq_spectralRadius M, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    at hspec_le
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg μ)).mp hspec_le

/-- Equal characteristic polynomials imply equal spectral radii. -/
theorem specRadius_eq_of_charpoly_eq [Fintype V] [DecidableEq V] {M N : Matrix V V ℂ}
    (h : M.charpoly = N.charpoly) : specRadius M = specRadius N := by
  have hspec : spectrum ℂ M = spectrum ℂ N := by
    ext z; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, h]
  rw [specRadius_def, specRadius_def, spectralRadius_eq_of_unital M,
    spectralRadius_eq_of_unital N, hspec]

/-- Diagonal unitary conjugation preserves `specRadius`. -/
theorem specRadius_conjTranspose_diagonal_mul_mul_diagonal [Fintype V] [DecidableEq V]
    {s : V → ℂ} (hs : ∀ v, ‖s v‖ = 1) (B : Matrix V V ℂ) :
    specRadius ((Matrix.diagonal s)ᴴ * B * Matrix.diagonal s) = specRadius B :=
  specRadius_eq_of_charpoly_eq (Matrix.charpoly_conjTranspose_diagonal_mul_mul_diagonal hs B)

/-- Switching preserves `specRadius (gainAdjMatrix Φ)`. -/
theorem specRadius_switch [Fintype V] (Φ : TGainDigraph V) (σ : V → Circle) :
    specRadius (gainAdjMatrix (switch Φ σ)) = specRadius (gainAdjMatrix Φ) := by
  classical
  exact specRadius_eq_of_charpoly_eq (charpoly_gainAdjMatrix_switch Φ σ)

/-- Scaling by a unit complex number $\mu \in \mathbb{T}$ preserves `specRadius`. -/
theorem specRadius_smul_circle [Fintype V] (μ : Circle) (M : Matrix V V ℂ) :
    specRadius ((μ : ℂ) • M) = specRadius M := by
  classical
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  have hspec (B : Matrix V V ℂ) : specRadius B = gelfandRadius B := by
    rw [specRadius_def, spectrum.spectralRadius_eq_gelfandRadius,
      ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
  rw [hspec _, hspec _, gelfandRadius_smul, Circle.norm_coe, one_mul]

end MaxOutDegreeAndSpecRadius

section PerronFrobeniusAndConnectivity

variable {V : Type*}

private theorem charpoly_map_ofReal [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom := by
  change (M.map (Complex.ofRealHom : ℝ →+* ℂ)).charpoly = M.charpoly.map Complex.ofRealHom
  exact Matrix.charpoly_map M Complex.ofRealHom

/-- **Theorem 3.1**: Perron–Frobenius theorem for nonnegative irreducible matrices
on nontrivial finite index sets ($n \ge 2$). -/
theorem perron_frobenius_irreducible [Fintype V] [DecidableEq V] [Nontrivial V]
    {M : Matrix V V ℝ} (hM_nonneg : ∀ i j, 0 ≤ M i j) (hM_irr : M.IsIrreducible) :
    0 < Matrix.perronRoot M ∧
      (M.map Complex.ofReal).charpoly.rootMultiplicity (Matrix.perronRoot M : ℂ) = 1 ∧
      M.charpoly.rootMultiplicity (Matrix.perronRoot M) = 1 ∧
      (∃ x : V → ℝ, (∀ i, 0 < x i) ∧ M *ᵥ x = Matrix.perronRoot M • x ∧
        ∀ x' : V → ℝ, (∀ i, 0 < x' i) → M *ᵥ x' = Matrix.perronRoot M • x' →
          ∃ c : ℝ, 0 < c ∧ x' = c • x) ∧
      (∃ y : V → ℝ, (∀ i, 0 < y i) ∧ y ᵥ* M = Matrix.perronRoot M • y ∧
        ∀ y' : V → ℝ, (∀ i, 0 < y' i) → y' ᵥ* M = Matrix.perronRoot M • y' →
          ∃ c : ℝ, 0 < c ∧ y' = c • y) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
  have hirr : M.IsIrreducible := (Matrix.isIrreducible_iff_forall_hasAccess hM_nonneg).mpr
    (fun i j ↦ hM_irr.hasAccess i j)
  obtain ⟨r, hr, x, hx, hMx⟩ := hirr.exists_mulVec_eq_smul
  have hr_eq : Matrix.perronRoot M = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr.le hx hMx
  rw [hr_eq]
  have hmult_real : M.charpoly.rootMultiplicity r = 1 :=
    hirr.rootMultiplicity_charpoly_eq_one hx hMx
  have hmult_complex : (M.map Complex.ofReal).charpoly.rootMultiplicity (r : ℂ) = 1 := by
    rw [charpoly_map_ofReal]
    change (M.charpoly.map Complex.ofRealHom).rootMultiplicity (Complex.ofRealHom r) = 1
    rw [← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective r, hmult_real]
  obtain ⟨r', x', y, hr', hx', hy, hMx', hyM, _⟩ :=
    Matrix.exists_left_right_perron_eigenvectors hirr
  have hr'_eq : r' = r :=
    (Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr'.le hx' hMx').symm.trans hr_eq
  rw [hr'_eq] at hyM
  refine ⟨hr, hmult_complex, hmult_real, ⟨x, hx, hMx, fun x' hx'_pos hMx'_eq ↦ ?_⟩,
    ⟨y, hy, hyM, fun y' hy'_pos hy'M ↦ ?_⟩⟩
  · have hx'_ne : x' ≠ 0 := fun h0 ↦ (hx'_pos i₀).ne' (congrFun h0 i₀)
    exact hirr.exists_pos_eq_smul_of_mulVec_eq_smul hx hMx
      (fun i ↦ (hx'_pos i).le) hx'_ne hMx'_eq
  · have hy'_ne : y' ≠ 0 := fun h0 ↦ (hy'_pos i₀).ne' (congrFun h0 i₀)
    have hMy : Mᵀ *ᵥ y = r • y := by rwa [Matrix.mulVec_transpose]
    have hMy' : Mᵀ *ᵥ y' = r • y' := by rwa [Matrix.mulVec_transpose]
    exact hirr.transpose.exists_pos_eq_smul_of_mulVec_eq_smul hy hMy
      (fun i ↦ (hy'_pos i).le) hy'_ne hMy'

private theorem adjMatrix_nonneg (D : Digraph V) : ∀ i j : V, 0 ≤ D.adjMatrix ℝ i j := by
  classical
  intro i j; rw [D.adjMatrix_apply]; split_ifs <;> norm_num

private theorem supportDigraph_adjMatrix (D : Digraph V) :
    (D.adjMatrix ℝ).supportDigraph = D := by
  classical
  ext u v; rw [Matrix.supportDigraph_adj, D.adjMatrix_apply]; split_ifs with h <;> simp [h]

/-- **Theorem 3.2 (`\label{b}`, repaired for `n ≥ 2`)**: on a nontrivial vertex type (`n ≥ 2`),
the adjacency matrix `D.adjMatrix ℝ` is irreducible if and only if `D` is strongly connected. -/
theorem isIrreducible_adjMatrix_iff_isStronglyConnected [Nontrivial V] (D : Digraph V) :
    (D.adjMatrix ℝ).IsIrreducible ↔ D.IsStronglyConnected := by
  rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph (adjMatrix_nonneg D),
    supportDigraph_adjMatrix]

/-- **Erratum #3 witness**: on a 1-vertex set (`Fin 1`), the loopless empty digraph `⊥` is
strongly connected yet its adjacency matrix `0` is not irreducible. -/
theorem adjMatrix_fin_one_stronglyConnected_not_isIrreducible :
    let D : Digraph (Fin 1) := ⊥
    D.IsLoopless ∧ D.IsStronglyConnected ∧ ¬ (D.adjMatrix ℝ).IsIrreducible := by
  intro D
  refine ⟨Digraph.isLoopless_bot, Digraph.isStronglyConnected_of_subsingleton D, fun hirr ↦ ?_⟩
  rw [Digraph.adjMatrix_bot] at hirr
  exact Matrix.zero_fin_one_stronglyConnected_not_isIrreducible.2 hirr

end PerronFrobeniusAndConnectivity

section MuBalanceAndMatrixBounds

variable {V : Type*}

private theorem cycleGain_const_mul_of_isDirectedCycle {Φ₁ Φ₂ : TGainDigraph V} (c : Circle)
    (hg : ∀ ⦃u v : V⦄, Φ₂.digraph.Adj u v → Φ₁.gain u v = c * Φ₂.gain u v)
    {C : List V} (hC : Φ₂.digraph.IsDirectedCycle C) :
    cycleGain Φ₁ C = c ^ C.length * cycleGain Φ₂ C := by
  cases C with
  | nil => exact absurd rfl hC.ne_nil
  | cons v rest =>
    simp only [cycleGain_cons, List.length_cons]
    have hch : ((v :: rest) ++ [v]).IsChain Φ₂.digraph.Adj :=
      isChain_append_head_of_isDirectedCycle hC
    have heq : listGain Φ₁.gain ((v :: rest) ++ [v]) =
        listGain (fun a b ↦ c * Φ₂.gain a b) ((v :: rest) ++ [v]) :=
      listGain_congr hch (fun _ _ h ↦ hg h)
    rw [heq]
    suffices ∀ (a : V) (L : List V),
        listGain (fun x y ↦ c * Φ₂.gain x y) (a :: L) =
          c ^ L.length * listGain Φ₂.gain (a :: L) by
      simpa [List.cons_append] using this v (rest ++ [v])
    intro a L
    induction L generalizing a with
    | nil => simp
    | cons b t ih =>
      simp only [List.length_cons]
      have h1 : listGain (fun x y ↦ c * Φ₂.gain x y) (a :: b :: t) =
          (c * Φ₂.gain a b) * listGain (fun x y ↦ c * Φ₂.gain x y) (b :: t) := rfl
      rw [h1, ih b, listGain_cons_cons, pow_succ]
      ac_rfl

private theorem exists_dup_split {α : Type*} :
    ∀ (L : List α), ¬ L.Nodup → ∃ A B E : List α, ∃ x : α, L = A ++ x :: B ++ x :: E
  | [] => fun h ↦ (h List.nodup_nil).elim
  | a :: t => fun h ↦ by
    rw [List.nodup_cons, not_and_or] at h
    rcases h with ha | ht
    · rw [not_not] at ha
      obtain ⟨B, E, rfl⟩ := List.append_of_mem ha
      exact ⟨[], B, E, a, by simp⟩
    · obtain ⟨A, B, E, x, rfl⟩ := exists_dup_split t ht
      exact ⟨a :: A, B, E, x, by simp [List.cons_append]⟩

private theorem listGain_eq_one_of_isCycleBalanced {Ψ : TGainDigraph V}
    (hbal : IsCycleBalanced Ψ) :
    ∀ (n : ℕ) (L : List V) (u : V), L.length = n →
      (L ++ [u]).IsChain Ψ.digraph.Adj → L.head? = some u →
      listGain Ψ.gain (L ++ [u]) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L u hlen hch hh
    by_cases hnd : L.Nodup
    · have hne : L ≠ [] := by intro h0; simp [h0] at hh
      have hch_app := List.isChain_append.mp hch
      have hhead : L.head hne = u := Option.some.inj ((List.head?_eq_some_head hne).symm.trans hh)
      have hadj : Ψ.digraph.Adj (L.getLast hne) (L.head hne) :=
        hhead ▸ hch_app.2.2 _ (List.getLast?_eq_some_getLast hne) u rfl
      have hcg := hbal L ⟨hne, hnd, hch_app.1, hadj⟩
      cases L with
      | nil => exact absurd rfl hne
      | cons a rest =>
        have ha : a = u := Option.some.inj hh
        subst ha
        rwa [← cycleGain_cons]
    · obtain ⟨A, B, E, x, rfl⟩ := exists_dup_split L hnd
      have hch_mid : ((x :: B) ++ [x]).IsChain Ψ.digraph.Adj :=
        (by simpa [List.append_assoc] using hch :
          (A ++ ((x :: B ++ [x]) ++ (E ++ [u]))).IsChain Ψ.digraph.Adj)
          |>.right_of_append.left_of_append
      have hch_left : (A ++ [x]).IsChain Ψ.digraph.Adj :=
        (by simpa [List.append_assoc] using hch :
          ((A ++ [x]) ++ (B ++ x :: E ++ [u])).IsChain Ψ.digraph.Adj).left_of_append
      have hch_right : (x :: (E ++ [u])).IsChain Ψ.digraph.Adj :=
        (by simpa [List.append_assoc] using hch :
          ((A ++ x :: B) ++ (x :: (E ++ [u]))).IsChain Ψ.digraph.Adj).right_of_append
      have hch_outer : ((A ++ x :: E) ++ [u]).IsChain Ψ.digraph.Adj := by
        have h1 : (A ++ x :: (E ++ [u])).IsChain Ψ.digraph.Adj :=
          List.isChain_append.mpr ⟨(List.isChain_append.mp hch_left).1, hch_right,
            fun a ha b hb ↦ by
              have hb' : b = x := Option.some.inj (by simpa using hb.symm)
              exact hb' ▸ (List.isChain_append.mp hch_left).2.2 a ha x rfl⟩
        simpa [List.append_assoc] using h1
      have hlen_mid : (x :: B).length < n := by
        rw [← hlen]; simp only [List.length_append, List.length_cons]; omega
      have hlen_outer : (A ++ x :: E).length < n := by
        rw [← hlen]; simp only [List.length_append, List.length_cons]; omega
      have hh_outer : (A ++ x :: E).head? = some u := by
        cases A with | nil => simpa using hh | cons _ _ => simpa using hh
      have hmid := ih (x :: B).length hlen_mid (x :: B) x rfl hch_mid rfl
      have houter := ih (A ++ x :: E).length hlen_outer (A ++ x :: E) u rfl hch_outer hh_outer
      have hs1 : (A ++ x :: B ++ x :: E) ++ [u] = (A ++ x :: B) ++ x :: (E ++ [u]) := by
        simp only [List.append_assoc, List.cons_append]
      have hs2 : (A ++ x :: B) ++ [x] = A ++ x :: (B ++ [x]) := by
        simp only [List.append_assoc, List.cons_append]
      have hs3 : A ++ x :: (E ++ [u]) = (A ++ x :: E) ++ [u] := by
        simp only [List.append_assoc, List.cons_append]
      rw [hs1, listGain_append_cons, hs2, listGain_append_cons,
        show x :: (B ++ [x]) = (x :: B) ++ [x] from rfl, hmid, mul_one,
        ← listGain_append_cons, hs3, houter]

private theorem arrowWalkGain_eq_one_of_isCycleBalanced {Ψ : TGainDigraph V}
    (hbal : IsCycleBalanced Ψ) {v₀ : V} (w : TauCeti.ArrowWalk Ψ.digraph.AdjHom v₀ v₀) :
    arrowWalkGain Ψ w = 1 := by
  let _ : Quiver V := ⟨Ψ.digraph.AdjHom⟩
  cases w with
  | nil => simp
  | @cons u _ q e =>
    rw [← listGain_vertices_eq_arrowWalkGain Ψ (TauCeti.ArrowWalk.cons q e),
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    have hch : (TauCeti.ArrowWalk.vertices q ++ [v₀]).IsChain Ψ.digraph.Adj := by
      rw [← List.concat_eq_append, ← TauCeti.ArrowWalk.vertices_cons]
      exact Ψ.digraph.isChain_vertices (TauCeti.ArrowWalk.cons q e)
    have hh : (TauCeti.ArrowWalk.vertices q).head? = some v₀ :=
      @Quiver.Path.vertices_head? V ⟨Ψ.digraph.AdjHom⟩ v₀ u q
    exact listGain_eq_one_of_isCycleBalanced hbal
      (TauCeti.ArrowWalk.vertices q).length (TauCeti.ArrowWalk.vertices q) v₀ rfl hch hh

private theorem isCycleBalanced_imp_isSwitchingEquiv_trivial {Ψ : TGainDigraph V}
    (hsc : Ψ.digraph.IsStronglyConnected) (hbal : IsCycleBalanced Ψ) :
    IsSwitchingEquiv Ψ (TGainDigraph.trivial Ψ.digraph Ψ.loopless) := by
  rw [← exists_isPotential_iff_isSwitchingEquiv_trivial]
  by_cases hne : IsEmpty V
  · exact ⟨fun v ↦ isEmptyElim v, fun u ↦ isEmptyElim u⟩
  · obtain ⟨r⟩ := not_isEmpty_iff.mp hne
    classical
    have hpath (v : V) : Nonempty (TauCeti.ArrowWalk Ψ.digraph.AdjHom r v) :=
      Ψ.digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hsc r v)
    have hret (v : V) : Nonempty (TauCeti.ArrowWalk Ψ.digraph.AdjHom v r) :=
      Ψ.digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hsc v r)
    let ψ : V → Circle := fun v ↦ arrowWalkGain Ψ (hpath v).some
    have hindep : ∀ {v : V} (p₁ p₂ : TauCeti.ArrowWalk Ψ.digraph.AdjHom r v),
        arrowWalkGain Ψ p₁ = arrowWalkGain Ψ p₂ := fun {v} p₁ p₂ ↦ by
      let q := (hret v).some
      have heq (p : TauCeti.ArrowWalk Ψ.digraph.AdjHom r v) :
          arrowWalkGain Ψ p = (arrowWalkGain Ψ q)⁻¹ := by
        have h := arrowWalkGain_eq_one_of_isCycleBalanced hbal (p.comp q)
        rw [arrowWalkGain_comp] at h
        exact eq_inv_of_mul_eq_one_left h
      exact (heq p₁).trans (heq p₂).symm
    refine ⟨ψ, fun u v hadj ↦ ?_⟩
    have heq : ψ v = arrowWalkGain Ψ ((hpath u).some.cons ⟨hadj⟩) :=
      hindep (hpath v).some ((hpath u).some.cons ⟨hadj⟩)
    rw [arrowWalkGain_cons] at heq
    exact eq_inv_mul_iff_mul_eq.mpr heq.symm

/-- **Lemma 3.4**: when `Φ.digraph` is strongly connected, `Φ` is
$\mu$-balanced if and only if $\Phi \sim (D, \mu \cdot \mathbf{1})$. -/
theorem isMuBalanced_iff_isSwitchingEquiv_const {Φ : TGainDigraph V}
    (hsc : Φ.digraph.IsStronglyConnected) (μ : Circle) :
    IsMuBalanced Φ μ ↔ IsSwitchingEquiv Φ (TGainDigraph.const Φ.digraph Φ.loopless μ) := by
  classical
  let Ψ : TGainDigraph V :=
    TGainDigraph.ofFun Φ.digraph Φ.loopless (fun u v ↦ μ⁻¹ * Φ.gain u v)
  have hΨd : Ψ.digraph = Φ.digraph := rfl
  have hcycle : ∀ {C : List V}, Φ.digraph.IsDirectedCycle C →
      cycleGain Ψ C = μ⁻¹ ^ C.length * cycleGain Φ C := fun {C} hC ↦
    cycleGain_const_mul_of_isDirectedCycle μ⁻¹
      (fun u v h ↦ TGainDigraph.ofFun_gain_of_adj Φ.loopless _ h) hC
  have hbal_iff : IsMuBalanced Φ μ ↔ IsCycleBalanced Ψ := by
    rw [isMuBalanced_iff, isCycleBalanced_iff]
    refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
    · rw [hcycle (hΨd ▸ hC), h C (hΨd ▸ hC), ← mul_pow, inv_mul_cancel, one_pow]
    · have h1 := h C (hΨd ▸ hC)
      rw [hcycle hC] at h1
      rw [← one_mul (cycleGain Φ C), ← one_pow C.length, ← mul_inv_cancel μ, mul_pow,
        mul_assoc, h1, mul_one]
  have hscΨ : Ψ.digraph.IsStronglyConnected := hΨd ▸ hsc
  have hsw_bal : IsCycleBalanced Ψ ↔
      IsSwitchingEquiv Ψ (TGainDigraph.trivial Ψ.digraph Ψ.loopless) := by
    refine ⟨isCycleBalanced_imp_isSwitchingEquiv_trivial hscΨ, fun ⟨σ, hσ⟩ C hC ↦ ?_⟩
    rw [← cycleGain_switch_of_isDirectedCycle Ψ σ hC, ← hσ]
    cases C with
    | nil => rfl
    | cons v rest =>
      rw [cycleGain_cons]
      have htriv (L : List V) :
          listGain (TGainDigraph.trivial Ψ.digraph Ψ.loopless).gain L = 1 := by
        induction L with
        | nil => rfl
        | cons a t ih => cases t with | nil => rfl | cons b t' => simp [ih]
      exact htriv _
  have hsw_iff : IsSwitchingEquiv Ψ (TGainDigraph.trivial Ψ.digraph Ψ.loopless) ↔
      IsSwitchingEquiv Φ (TGainDigraph.const Φ.digraph Φ.loopless μ) := by
    simp only [isSwitchingEquiv_iff]
    refine exists_congr fun σ ↦ ⟨fun h ↦ TGainDigraph.ext_on_adj rfl fun u v huv ↦ ?_,
        fun h ↦ TGainDigraph.ext_on_adj hΨd.symm fun u v huv ↦ ?_⟩
    · have hΨ : Ψ.digraph.Adj u v := huv
      have huvΦ : Φ.digraph.Adj u v := huv
      have hg := congrFun (congrFun (congrArg TGainDigraph.gain h) u) v
      rw [TGainDigraph.trivial_gain, switch_gain_of_adj σ hΨ,
        TGainDigraph.ofFun_gain_of_adj Φ.loopless _ huvΦ] at hg
      rw [TGainDigraph.const_gain_of_adj Φ.loopless μ huvΦ, switch_gain_of_adj σ huvΦ]
      calc μ = μ * 1 := (mul_one μ).symm
        _ = μ * (σ u * (μ⁻¹ * Φ.gain u v) * (σ v)⁻¹) := by rw [← hg]
        _ = (μ * μ⁻¹) * (σ u * Φ.gain u v * (σ v)⁻¹) := by ac_rfl
        _ = σ u * Φ.gain u v * (σ v)⁻¹ := by rw [mul_inv_cancel, one_mul]
    · have huvΦ : Φ.digraph.Adj u v := huv
      have hΨ : Ψ.digraph.Adj u v := huv
      have hg := congrFun (congrFun (congrArg TGainDigraph.gain h) u) v
      rw [TGainDigraph.const_gain_of_adj Φ.loopless μ huvΦ, switch_gain_of_adj σ huvΦ] at hg
      rw [TGainDigraph.trivial_gain, switch_gain_of_adj σ hΨ,
        TGainDigraph.ofFun_gain_of_adj Φ.loopless _ huvΦ]
      calc (1 : Circle) = μ⁻¹ * μ := (inv_mul_cancel μ).symm
        _ = μ⁻¹ * (σ u * Φ.gain u v * (σ v)⁻¹) := by rw [← hg]
        _ = σ u * (μ⁻¹ * Φ.gain u v) * (σ v)⁻¹ := by ac_rfl
  exact hbal_iff.trans (hsw_bal.trans hsw_iff)

/-- **Theorem 3.5**: Horn–Johnson entrywise domination bound
$\rho(M) \le \rho(|M|) \le \rho(N)$ whenever $|M| \le N$. -/
theorem specRadius_le_of_norm_le [Fintype V] {M : Matrix V V ℂ} {N : Matrix V V ℝ}
    (hMN : ∀ i j, ‖M i j‖ ≤ N i j) :
    specRadius M ≤ specRadius (M.map fun z ↦ (‖z‖ : ℂ)) ∧
      specRadius (M.map fun z ↦ (‖z‖ : ℂ)) ≤ specRadius (N.map Complex.ofReal) := by
  let absM : Matrix V V ℝ := M.map norm
  have habs_eq : (M.map fun z ↦ (‖z‖ : ℂ)) = absM.map Complex.ofReal := by ext i j; rfl
  have habs_spec : specRadius (M.map fun z ↦ (‖z‖ : ℂ)) = Matrix.perronRoot absM := by
    rw [specRadius_def, habs_eq, Matrix.perronRoot_def]
  have hN_spec : specRadius (N.map Complex.ofReal) = Matrix.perronRoot N := by
    rw [specRadius_def, Matrix.perronRoot_def]
  refine ⟨?_, ?_⟩
  · rw [habs_spec, specRadius_def]
    exact Matrix.toReal_spectralRadius_le_perronRoot_of_norm_le fun i j ↦ le_rfl
  · rw [habs_spec, hN_spec]
    exact Matrix.perronRoot_le_of_entrywise_le (fun i j ↦ norm_nonneg (M i j)) hMN

/-- **Theorem 3.6**: Wielandt's diagonal unitary equality theorem for
irreducible domination $N \ge |M|$ with $\rho(N) = \rho(M)$ and maximum-modulus eigenvalue
$\lambda = \mu\,\rho(M) \in \mathrm{spec}(M)$. -/
theorem wielandt_diagonal_unitary [Fintype V] [DecidableEq V]
    {M : Matrix V V ℂ} {N : Matrix V V ℝ}
    (hN_irr : N.IsIrreducible)
    (hMN : ∀ i j, ‖M i j‖ ≤ N i j) {μ : Circle}
    (hlam : (μ : ℂ) * (specRadius M : ℂ) ∈ spectrum ℂ M)
    (hrho : Matrix.perronRoot N = specRadius M) :
    ∃ σ : V → Circle,
      M = (μ : ℂ) • (switchMatrix σ * N.map Complex.ofReal * (switchMatrix σ)⁻¹) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · exact ⟨fun v ↦ isEmptyElim v, by ext i; exact isEmptyElim i⟩
  · obtain ⟨r₀, hr₀, v, hv, hNv⟩ := hN_irr.exists_mulVec_eq_smul
    have hr_eq : Matrix.perronRoot N = r₀ :=
      Matrix.perronRoot_eq_of_isIrreducible_mulVec hN_irr hr₀.le hv hNv
    have hr_pos : 0 < Matrix.perronRoot N := hr_eq ▸ hr₀
    have hNv_pr : N *ᵥ v = Matrix.perronRoot N • v := hr_eq ▸ hNv
    set r : ℝ := Matrix.perronRoot N
    have hspec_eq : specRadius M = r := hrho.symm
    obtain ⟨x, hx0, hMx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
    let y : V → ℝ := fun i ↦ ‖x i‖
    have hy_nn : 0 ≤ y := fun i ↦ norm_nonneg (x i)
    have hy_ne : y ≠ 0 := fun h0 ↦ hx0 (funext fun i ↦ norm_eq_zero.mp (congrFun h0 i))
    have hlam_norm : ‖(μ : ℂ) * (specRadius M : ℂ)‖ = r := by
      rw [norm_mul, Circle.norm_coe, one_mul, hspec_eq, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le]
    have hsum_le (i : V) : r * y i ≤ ∑ j : V, ‖M i j‖ * y j := by
      have hi := congrArg norm (congrFun hMx i)
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hlam_norm] at hi
      calc r * y i = ‖∑ j : V, M i j * x j‖ := hi.symm
        _ ≤ ∑ j : V, ‖M i j * x j‖ := norm_sum_le _ _
        _ = ∑ j : V, ‖M i j‖ * y j := Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
    have hsubinv : r • y ≤ N *ᵥ y := fun i ↦ (hsum_le i).trans <|
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hMN i j) (hy_nn j)
    have hNy : N *ᵥ y = r • y := hN_irr.mulVec_eq_smul_of_smul_le_mulVec hv hNv_pr hsubinv
    have hy_pos : ∀ i : V, 0 < y i := hN_irr.pos_of_mulVec_eq_smul hy_nn hy_ne hNy
    let σ : V → Circle := fun i ↦
      ⟨x i / (y i : ℂ), mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hy_nn i),
          div_self (hy_pos i).ne']⟩
    have hσ_mul (i : V) : (σ i : ℂ) * (y i : ℂ) = x i :=
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hy_pos i).ne')
    have hnorm_eq : ∀ i j : V, ‖M i j‖ = N i j := fun i j ↦ by
      have hle : ∀ l ∈ (Finset.univ : Finset V), ‖M i l‖ * y l ≤ N i l * y l := fun l _ ↦
        mul_le_mul_of_nonneg_right (hMN i l) (hy_nn l)
      have hsum_eq : ∑ l : V, ‖M i l‖ * y l = ∑ l : V, N i l * y l := le_antisymm
        (Finset.sum_le_sum fun l _ ↦ hle l (Finset.mem_univ l))
        ((congrFun hNy i).le.trans (hsum_le i))
      exact mul_right_cancel₀ (hy_pos j).ne'
        ((Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq j (Finset.mem_univ j))
    refine ⟨σ, ?_⟩
    rw [switchMatrix_inv_eq_conjTranspose]
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, switchMatrix_def, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, Pi.star_apply,
      Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    let c : ℂ := ((μ : ℂ) * (σ i : ℂ))⁻¹
    let a : V → ℂ := fun l ↦ c * M i l * (σ l : ℂ)
    have ha_norm : ∀ l : V, ‖a l‖ = N i l := fun l ↦ by
      simp only [a, c, norm_mul, norm_inv, Circle.norm_coe, mul_one, inv_one, one_mul]
      exact hnorm_eq i l
    have ha_sum : ∑ l : V, a l * (y l : ℂ) = (r * y i : ℂ) := by
      have hMx_i := congrFun hMx i
      simp only [Pi.smul_apply, smul_eq_mul, hspec_eq] at hMx_i
      have hcalc : ∑ l : V, a l * (y l : ℂ) = c * ∑ l : V, M i l * x l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by simp only [a, mul_assoc, hσ_mul l]
      rw [hcalc]
      change c * (M *ᵥ x) i = (r * y i : ℂ)
      rw [hMx_i, ← hσ_mul i]
      have hne : (μ : ℂ) * (σ i : ℂ) ≠ 0 := mul_ne_zero μ.coe_ne_zero (σ i).coe_ne_zero
      dsimp only [c]
      calc ((μ : ℂ) * (σ i : ℂ))⁻¹ * (((μ : ℂ) * (r : ℂ)) * ((σ i : ℂ) * (y i : ℂ)))
          = (((μ : ℂ) * (σ i : ℂ))⁻¹ * ((μ : ℂ) * (σ i : ℂ))) * ((r : ℂ) * (y i : ℂ)) := by ring
        _ = (r * y i : ℂ) := by rw [inv_mul_cancel₀ hne, one_mul]
    have hre_sum : ∑ l : V, (a l).re * y l = ∑ l : V, N i l * y l := by
      have hre := congrArg Complex.re ha_sum
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero] at hre
      exact hre.trans (congrFun hNy i).symm
    have hre_le : ∀ l ∈ (Finset.univ : Finset V), (a l).re * y l ≤ N i l * y l := fun l _ ↦
      mul_le_mul_of_nonneg_right ((Complex.re_le_norm (a l)).trans_eq (ha_norm l)) (hy_nn l)
    have hre_eq : (a j).re = N i j :=
      mul_right_cancel₀ (hy_pos j).ne'
        ((Finset.sum_eq_sum_iff_of_le hre_le).mp hre_sum j (Finset.mem_univ j))
    have him_sq : (a j).im ^ 2 = 0 := by
      have hns := Complex.normSq_apply (a j)
      rw [Complex.normSq_eq_norm_sq, ha_norm j, hre_eq] at hns
      nlinarith
    have ha_eq : a j = (N i j : ℂ) := Complex.ext hre_eq (sq_eq_zero_iff.mp him_sq)
    have hM_ij : M i j = (μ : ℂ) * (σ i : ℂ) * (N i j : ℂ) * (σ j : ℂ)⁻¹ := by
      have h1 : (μ : ℂ) * (σ i : ℂ) ≠ 0 := mul_ne_zero μ.coe_ne_zero (σ i).coe_ne_zero
      have h2 : (σ j : ℂ) ≠ 0 := (σ j).coe_ne_zero
      calc M i j = ((μ : ℂ) * (σ i : ℂ)) * (((μ : ℂ) * (σ i : ℂ))⁻¹ * M i j * (σ j : ℂ)) *
            (σ j : ℂ)⁻¹ := by
              rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1, one_mul, mul_assoc,
                mul_inv_cancel₀ h2, mul_one]
        _ = (μ : ℂ) * (σ i : ℂ) * (N i j : ℂ) * (σ j : ℂ)⁻¹ := by rw [← ha_eq]
    rw [hM_ij]
    ring

end MuBalanceAndMatrixBounds

section SpectralComparisonAndDegreeBounds

variable {V : Type*}

private theorem subsingleton_gainAdjMatrix_zero (Φ : TGainDigraph V) [Subsingleton V] :
    gainAdjMatrix Φ = 0 := by
  ext u v; rw [Subsingleton.elim u v]; exact gainAdjMatrix_diag Φ v

private theorem subsingleton_adjMatrix_zero (D : Digraph V) (hD : D.IsLoopless)
    [Subsingleton V] : D.adjMatrix ℂ = 0 := by
  ext u v; rw [Subsingleton.elim u v]; exact D.adjMatrix_apply_of_not_adj (hD v)

private theorem subsingleton_isMuBalanced_one (Φ : TGainDigraph V) [Subsingleton V] :
    IsMuBalanced Φ 1 := by
  intro C hC
  have hadj := hC.adj_getLast_head
  rw [Subsingleton.elim (C.getLast hC.ne_nil) (C.head hC.ne_nil)] at hadj
  exact absurd hadj (Φ.loopless _)

/-- **Theorem 3.7**: if `Φ.digraph` is strongly connected, then
$\rho(\Phi) \le \rho(D)$, with equality if and only if $\Phi$ is $\mu$-balanced for some
$\mu \in \mathbb{T}$. -/
theorem specRadius_gainAdjMatrix_le_and_eq_iff [Fintype V] {Φ : TGainDigraph V}
    (hsc : Φ.digraph.IsStronglyConnected) :
    specRadius (gainAdjMatrix Φ) ≤ specRadius (Φ.digraph.adjMatrix ℂ) ∧
      (specRadius (gainAdjMatrix Φ) = specRadius (Φ.digraph.adjMatrix ℂ) ↔
        ∃ μ : Circle, IsMuBalanced Φ μ) := by
  by_cases hnt : Nontrivial V
  · let D := Φ.digraph
    let N : Matrix V V ℝ := D.adjMatrix ℝ
    let M : Matrix V V ℂ := gainAdjMatrix Φ
    have hMN : ∀ i j, ‖M i j‖ ≤ N i j := fun i j ↦ (norm_gainAdjMatrix_apply Φ i j).le
    have hle : specRadius M ≤ specRadius (D.adjMatrix ℂ) := by
      have hspec := (specRadius_le_of_norm_le hMN).2
      rw [← adjMatrix_complex_eq_map_ofReal D] at hspec
      exact (specRadius_le_of_norm_le hMN).1.trans hspec
    refine ⟨hle, ⟨fun heq ↦ ?_, ?_⟩⟩
    · classical
      have hN_irr : N.IsIrreducible :=
        (isIrreducible_adjMatrix_iff_isStronglyConnected D).mpr hsc
      have hrho : Matrix.perronRoot N = specRadius M := by
        rw [← specRadius_adjMatrix_eq_perronRoot D, heq]
      have hM_pos : 0 < specRadius M := hrho ▸ Matrix.perronRoot_pos_of_isIrreducible hN_irr
      obtain ⟨lam, hlam_spec, hlam_norm⟩ := exists_mem_spectrum_norm_eq_specRadius M
      let μ : Circle :=
        ⟨lam / (specRadius M : ℂ), mem_sphere_zero_iff_norm.mpr <| by
          rw [norm_div, hlam_norm, Complex.norm_real,
            Real.norm_of_nonneg (specRadius_nonneg M), div_self hM_pos.ne']⟩
      have hlam_eq : (μ : ℂ) * (specRadius M : ℂ) = lam :=
        div_mul_cancel₀ lam (Complex.ofReal_ne_zero.mpr hM_pos.ne')
      obtain ⟨σ, hM_eq⟩ :=
        wielandt_diagonal_unitary hN_irr hMN (hlam_eq ▸ hlam_spec) hrho
      refine ⟨μ, (isMuBalanced_iff_isSwitchingEquiv_const hsc μ).mpr ?_⟩
      refine ⟨fun v ↦ (σ v)⁻¹, TGainDigraph.ext_on_adj rfl fun u v huv ↦ ?_⟩
      have huvD : D.Adj u v := huv
      have hM_ij := congrFun (congrFun hM_eq u) v
      rw [switchMatrix_inv_eq_conjTranspose, Matrix.smul_apply, smul_eq_mul, switchMatrix_def,
        Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.map_apply, Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj,
        Circle.coe_inv] at hM_ij
      dsimp only [M, N] at hM_ij
      rw [D.adjMatrix_apply_of_adj huvD, Complex.ofReal_one, mul_one,
        gainAdjMatrix_apply_of_adj huvD] at hM_ij
      refine Circle.ext ?_
      rw [TGainDigraph.const_gain_of_adj Φ.loopless μ huvD,
        switch_gain_of_adj (fun v ↦ (σ v)⁻¹) huvD]
      simp only [Circle.coe_mul, Circle.coe_inv, inv_inv, hM_ij]
      have hu0 : (σ u : ℂ) ≠ 0 := (σ u).coe_ne_zero
      have hv0 : (σ v : ℂ) ≠ 0 := (σ v).coe_ne_zero
      calc (μ : ℂ)
          = ((σ u : ℂ)⁻¹ * (σ u : ℂ)) * (μ : ℂ) * ((σ v : ℂ)⁻¹ * (σ v : ℂ)) := by
              rw [inv_mul_cancel₀ hu0, inv_mul_cancel₀ hv0, one_mul, mul_one]
        _ = (σ u : ℂ)⁻¹ * ((μ : ℂ) * ((σ u : ℂ) * (σ v : ℂ)⁻¹)) * (σ v : ℂ) := by ring
    · rintro ⟨μ, hbal⟩
      obtain ⟨σ, hσ⟩ := (isMuBalanced_iff_isSwitchingEquiv_const hsc μ).mp hbal
      rw [← specRadius_switch Φ σ, ← hσ, gainAdjMatrix_const, specRadius_smul_circle]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [subsingleton_gainAdjMatrix_zero Φ, subsingleton_adjMatrix_zero Φ.digraph Φ.loopless]
    exact ⟨le_rfl, ⟨fun _ ↦ ⟨1, subsingleton_isMuBalanced_one Φ⟩, fun _ ↦ rfl⟩⟩

/-- **Remark (`main-5.tex:477-479`)**: if a digon $\{u, v\}$ carries conjugate gains
$\varphi(v, u) = \overline{\varphi(u, v)}$, then $\mu$-balance forces $\mu \in \{+1, -1\}$. -/
theorem mu_eq_one_or_neg_one_of_digon {Φ : TGainDigraph V} {u v : V}
    (huv : Φ.digraph.Adj u v) (hvu : Φ.digraph.Adj v u)
    (hconj : Φ.gain v u = (Φ.gain u v)⁻¹) {μ : Circle}
    (hbal : IsMuBalanced Φ μ) :
    μ = 1 ∨ μ = -1 := by
  have hne : u ≠ v := Φ.loopless.ne_of_adj huv
  have hC : Φ.digraph.IsDirectedCycle [u, v] :=
    ⟨List.cons_ne_nil u [v], by simp [hne],
      List.isChain_cons_cons.mpr ⟨huv, List.isChain_singleton v⟩, hvu⟩
  have hgain := hbal [u, v] hC
  have hcalc : cycleGain Φ [u, v] = 1 := by
    rw [cycleGain_cons]
    change listGain Φ.gain [u, v, u] = 1
    rw [listGain_cons_cons, listGain_cons_cons, listGain_singleton, mul_one, hconj,
      mul_inv_cancel]
  rw [hcalc, List.length_cons, List.length_singleton] at hgain
  have hsq : (μ : ℂ) ^ 2 = 1 := by
    have := congrArg (fun z : Circle ↦ (z : ℂ)) hgain.symm
    simpa using this
  rcases sq_eq_one_iff.mp hsq with h | h <;> [left; right] <;> exact Circle.ext (by simpa using h)

/-- **Theorem 3.8**: $\rho(\Phi) \le \Delta^+(D)$ for every
$\mathbb{T}$-gain digraph $\Phi = (D, \varphi)$. -/
theorem specRadius_gainAdjMatrix_le_maxOutDegree [Fintype V] (Φ : TGainDigraph V) :
    specRadius (gainAdjMatrix Φ) ≤ (maxOutDegree Φ.digraph : ℝ) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · classical
    rw [subsingleton_gainAdjMatrix_zero Φ, specRadius_def, spectrum.spectralRadius_zero,
      ENNReal.toReal_zero]
    exact Nat.cast_nonneg _
  · classical
    obtain ⟨lam, hlam_spec, hlam_norm⟩ :=
      exists_mem_spectrum_norm_eq_specRadius (gainAdjMatrix Φ)
    obtain ⟨x, hx0, hMx⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam_spec
    obtain ⟨p, -, hp_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i : V ↦ ‖x i‖) Finset.univ_nonempty
    have hxp_pos : 0 < ‖x p‖ := by
      by_contra hle
      have h0 : ‖x p‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      exact hx0 (funext fun i ↦ norm_eq_zero.mp
        (le_antisymm ((hp_max i (Finset.mem_univ i)).trans_eq h0) (norm_nonneg _)))
    have hmul : ‖lam‖ * ‖x p‖ ≤ (maxOutDegree Φ.digraph : ℝ) * ‖x p‖ := by
      have hp_eq := congrArg norm (congrFun hMx p)
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul] at hp_eq
      calc ‖lam‖ * ‖x p‖
          = ‖(gainAdjMatrix Φ *ᵥ x) p‖ := hp_eq.symm
        _ = ‖∑ j : V, gainAdjMatrix Φ p j * x j‖ := rfl
        _ ≤ ∑ j : V, ‖gainAdjMatrix Φ p j * x j‖ := norm_sum_le _ _
        _ = ∑ j : V, Φ.digraph.adjMatrix ℝ p j * ‖x j‖ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_gainAdjMatrix_apply]
        _ ≤ ∑ j : V, Φ.digraph.adjMatrix ℝ p j * ‖x p‖ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (hp_max j (Finset.mem_univ j)) (adjMatrix_nonneg Φ.digraph p j)
        _ = (Φ.digraph.outDegree p : ℝ) * ‖x p‖ := by
            rw [← Finset.sum_mul, Φ.digraph.sum_adjMatrix_row ℝ p]
        _ ≤ (maxOutDegree Φ.digraph : ℝ) * ‖x p‖ := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (outDegree_le_maxOutDegree Φ.digraph p)) hxp_pos.le
    rw [← hlam_norm]
    exact le_of_mul_le_mul_right hmul hxp_pos

/-- **Corollary 3.9**: for strongly connected `D`,
$\rho(\Phi) = \Delta^+$ if and only if $D$ is $\Delta^+$-out-regular and $\Phi$ is $\mu$-balanced
for some $\mu \in \mathbb{T}$. -/
theorem specRadius_gainAdjMatrix_eq_maxOutDegree_iff [Fintype V] {Φ : TGainDigraph V}
    (hsc : Φ.digraph.IsStronglyConnected) :
    specRadius (gainAdjMatrix Φ) = (maxOutDegree Φ.digraph : ℝ) ↔
      (∀ v : V, Φ.digraph.outDegree v = maxOutDegree Φ.digraph) ∧
        ∃ μ : Circle, IsMuBalanced Φ μ := by
  have hcomp := specRadius_gainAdjMatrix_le_and_eq_iff hsc
  have hD_le : specRadius (Φ.digraph.adjMatrix ℂ) ≤ (maxOutDegree Φ.digraph : ℝ) := by
    simpa [gainAdjMatrix_trivial] using
      specRadius_gainAdjMatrix_le_maxOutDegree (TGainDigraph.trivial Φ.digraph Φ.loopless)
  have hD_eq_iff : specRadius (Φ.digraph.adjMatrix ℂ) = (maxOutDegree Φ.digraph : ℝ) ↔
      ∀ v : V, Φ.digraph.outDegree v = maxOutDegree Φ.digraph := by
    by_cases hnt : Nontrivial V
    · classical
      let N : Matrix V V ℝ := Φ.digraph.adjMatrix ℝ
      have hN_irr : N.IsIrreducible :=
        (isIrreducible_adjMatrix_iff_isStronglyConnected Φ.digraph).mpr hsc
      rw [specRadius_adjMatrix_eq_perronRoot]
      constructor
      · intro heq
        obtain ⟨r, x, y, hr, hx, hy, hNx, hyN, _⟩ :=
          Matrix.exists_left_right_perron_eigenvectors hN_irr
        have hr_max : r = (maxOutDegree Φ.digraph : ℝ) :=
          (Matrix.perronRoot_eq_of_isIrreducible_mulVec hN_irr hr.le hx hNx).symm.trans heq
        rw [hr_max] at hyN
        have hdot : (y ᵥ* N) ⬝ᵥ (fun _ : V ↦ (1 : ℝ)) = y ⬝ᵥ (N *ᵥ fun _ : V ↦ (1 : ℝ)) :=
          (Matrix.dotProduct_mulVec y N _).symm
        rw [hyN] at hdot
        have hsum_eq : ∑ v : V, (Φ.digraph.outDegree v : ℝ) * y v =
            ∑ v : V, (maxOutDegree Φ.digraph : ℝ) * y v := by
          calc ∑ v : V, (Φ.digraph.outDegree v : ℝ) * y v
              = ∑ v : V, y v * (N *ᵥ fun _ : V ↦ (1 : ℝ)) v :=
                  Finset.sum_congr rfl fun v _ ↦ by
                    have hrow : (N *ᵥ fun _ : V ↦ (1 : ℝ)) v = (Φ.digraph.outDegree v : ℝ) := by
                      dsimp only [N, Matrix.mulVec, dotProduct]
                      simp only [mul_one]
                      exact Φ.digraph.sum_adjMatrix_row ℝ v
                    rw [hrow, mul_comm]
            _ = ((maxOutDegree Φ.digraph : ℝ) • y) ⬝ᵥ (fun _ : V ↦ (1 : ℝ)) := hdot.symm
            _ = ∑ v : V, (maxOutDegree Φ.digraph : ℝ) * y v := by simp [dotProduct]
        have hle : ∀ v ∈ (Finset.univ : Finset V),
            (Φ.digraph.outDegree v : ℝ) * y v ≤ (maxOutDegree Φ.digraph : ℝ) * y v := fun v _ ↦
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (outDegree_le_maxOutDegree Φ.digraph v)) (hy v).le
        intro v
        have hv := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq v (Finset.mem_univ v)
        exact Nat.cast_injective (mul_right_cancel₀ (hy v).ne' hv)
      · intro hreg
        have hN1 :
            N *ᵥ (fun _ : V ↦ (1 : ℝ)) = (maxOutDegree Φ.digraph : ℝ) • (fun _ : V ↦ 1) := by
          ext v
          simp only [N, Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
          rw [Φ.digraph.sum_adjMatrix_row ℝ v, hreg v]
        exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hN_irr (Nat.cast_nonneg _)
          (fun _ ↦ one_pos) hN1
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have hdeg0 : ∀ v : V, Φ.digraph.outDegree v = 0 := fun v ↦ by
        rw [Φ.digraph.outDegree_eq_zero_iff]
        intro w
        exact (Subsingleton.elim w v).symm ▸ Φ.loopless v
      have hmax0 : maxOutDegree Φ.digraph = 0 := by
        rw [maxOutDegree_def]; exact Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ ↦ (hdeg0 v).le)
      rw [subsingleton_adjMatrix_zero Φ.digraph Φ.loopless, hmax0, specRadius_def,
        spectrum.spectralRadius_zero, ENNReal.toReal_zero, Nat.cast_zero]
      exact ⟨fun _ ↦ hdeg0, fun _ ↦ rfl⟩
  constructor
  · intro heq
    have hΦ_eq_D : specRadius (gainAdjMatrix Φ) = specRadius (Φ.digraph.adjMatrix ℂ) :=
      le_antisymm hcomp.1 (heq ▸ hD_le)
    exact ⟨hD_eq_iff.mp (hΦ_eq_D.symm.trans heq), hcomp.2.mp hΦ_eq_D⟩
  · rintro ⟨hreg, hbal⟩
    rw [hcomp.2.mpr hbal, hD_eq_iff.mpr hreg]

end SpectralComparisonAndDegreeBounds

section DigonLowerBound

variable {V : Type*}

/-- Number of digons (symmetric vertex pairs $\{u, v\}$ with $(u, v), (v, u) \in \mathcal{A}$)
of a finite digraph `D`, measured as `#D.toSimpleGraphStrict.edgeFinset`. -/
noncomputable def digonCount [Fintype V] (D : Digraph V) : ℕ := by
  classical exact D.toSimpleGraphStrict.edgeFinset.card

theorem digonCount_def [Fintype V] (D : Digraph V) :
    digonCount D = D.toSimpleGraphStrict.edgeSet.ncard := by
  classical
  rw [digonCount, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

private theorem ncard_digonPairs_eq_sum [Fintype V] (D : Digraph V)
    [∀ u v : V, Decidable (u ≠ v ∧ D.Adj u v ∧ D.Adj v u)] :
    {p : V × V | p.1 ≠ p.2 ∧ D.Adj p.1 p.2 ∧ D.Adj p.2 p.1}.ncard =
      ∑ u : V, ∑ v : V, if u ≠ v ∧ D.Adj u v ∧ D.Adj v u then 1 else 0 := by
  have hcoe : ((Finset.univ.filter fun p : V × V ↦
      p.1 ≠ p.2 ∧ D.Adj p.1 p.2 ∧ D.Adj p.2 p.1 : Finset (V × V)) : Set (V × V)) =
      {p : V × V | p.1 ≠ p.2 ∧ D.Adj p.1 p.2 ∧ D.Adj p.2 p.1} := by ext p; simp
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_filter,
    Fintype.sum_prod_type' (fun u v : V ↦ if u ≠ v ∧ D.Adj u v ∧ D.Adj v u then 1 else 0)]

/-- Twice the digon count equals the number of ordered digon pairs $(u, v)$ with $u \ne v$ and
$(u, v), (v, u) \in \mathcal{A}$. -/
theorem two_mul_digonCount_eq_card [Fintype V] (D : Digraph V) :
    2 * digonCount D =
      {p : V × V | p.1 ≠ p.2 ∧ D.Adj p.1 p.2 ∧ D.Adj p.2 p.1}.ncard := by
  classical
  rw [digonCount_def, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    ← D.toSimpleGraphStrict.sum_degrees_eq_twice_card_edges, ncard_digonPairs_eq_sum]
  have hdeg (v : V) : D.toSimpleGraphStrict.degree v =
      (Finset.univ.filter fun w : V ↦ v ≠ w ∧ D.Adj v w ∧ D.Adj w v).card := by
    rw [← D.toSimpleGraphStrict.card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  simp_rw [hdeg, Finset.card_filter]

/-- Under conjugate digon gains, $\mathrm{tr}(A(\Phi)^2) = 2q$. -/
theorem trace_sq_gainAdjMatrix_eq_two_mul_digonCount [Fintype V] [DecidableEq V]
    {Φ : TGainDigraph V}
    (hconj : ∀ ⦃u v : V⦄, Φ.digraph.Adj u v → Φ.digraph.Adj v u →
      Φ.gain v u = (Φ.gain u v)⁻¹) :
    (gainAdjMatrix Φ ^ 2).trace = ((2 * digonCount Φ.digraph : ℕ) : ℂ) := by
  classical
  rw [two_mul_digonCount_eq_card, ncard_digonPairs_eq_sum, sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  have hentry : ∀ u v : V, gainAdjMatrix Φ u v * gainAdjMatrix Φ v u =
      if u ≠ v ∧ Φ.digraph.Adj u v ∧ Φ.digraph.Adj v u then (1 : ℂ) else 0 := fun u v ↦ by
    by_cases huv : Φ.digraph.Adj u v
    · by_cases hvu : Φ.digraph.Adj v u
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Φ.loopless.ne_of_adj huv, huv, hvu⟩ h),
          gainAdjMatrix_apply_of_adj huv, gainAdjMatrix_apply_of_adj hvu, hconj huv hvu,
          Circle.coe_inv, mul_inv_cancel₀ (Φ.gain u v).coe_ne_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2 hvu),
          gainAdjMatrix_apply_of_not_adj hvu, mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 huv),
        gainAdjMatrix_apply_of_not_adj huv, zero_mul]
  simp_rw [hentry, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private theorem norm_multiset_sum_le (s : Multiset ℂ) : ‖s.sum‖ ≤ (s.map norm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (norm_add_le a t.sum).trans (by gcongr)

private theorem sum_map_norm_sq_le_card_mul (s : Multiset ℂ) {R : ℝ}
    (hR : ∀ z ∈ s, ‖z‖ ≤ R) :
    (s.map fun z ↦ ‖z ^ 2‖).sum ≤ (s.card : ℝ) * R ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : ‖a ^ 2‖ ≤ R ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg a) (hR a (Multiset.mem_cons_self a t)) 2
    have ht := ih fun z hz ↦ hR z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    linarith

/-- **Theorem 3.10**: if every digon of $\Phi$ carries conjugate
gains $\varphi(v, u) = \overline{\varphi(u, v)}$, then $\sqrt{2q / n} \le \rho(\Phi)$, where
$q$ is the number of digons and $n = |V|$. -/
theorem sqrt_two_mul_digonCount_div_card_le_specRadius [Fintype V] {Φ : TGainDigraph V}
    (hconj : ∀ ⦃u v : V⦄, Φ.digraph.Adj u v → Φ.digraph.Adj v u →
      Φ.gain v u = (Φ.gain u v)⁻¹) :
    Real.sqrt (2 * (digonCount Φ.digraph : ℝ) / (Fintype.card V : ℝ)) ≤
      specRadius (gainAdjMatrix Φ) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [Fintype.card_eq_zero, specRadius_nonneg]
  · classical
    let A : Matrix V V ℂ := gainAdjMatrix Φ
    have hsplit : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
    have htr := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hsplit (Polynomial.X ^ 2)
    simp only [map_pow, Polynomial.aeval_X, Polynomial.eval_pow, Polynomial.eval_X] at htr
    have hroots_card : A.charpoly.roots.card = Fintype.card V :=
      hsplit.natDegree_eq_card_roots.symm.trans (Matrix.charpoly_natDegree_eq_dim A)
    have hroots_bound : ∀ μ ∈ A.charpoly.roots, ‖μ‖ ≤ specRadius A := fun μ hμ ↦
      norm_le_specRadius_of_mem_spectrum (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hμ))
    have htr_val : (A ^ 2).trace = ((2 * digonCount Φ.digraph : ℕ) : ℂ) :=
      trace_sq_gainAdjMatrix_eq_two_mul_digonCount hconj
    have h2q_le : 2 * (digonCount Φ.digraph : ℝ) ≤ (Fintype.card V : ℝ) * (specRadius A) ^ 2 := by
      have hnorm_eq : ‖(A ^ 2).trace‖ = 2 * (digonCount Φ.digraph : ℝ) := by
        rw [htr_val, Complex.norm_natCast]; push_cast; rfl
      calc 2 * (digonCount Φ.digraph : ℝ)
          = ‖(A ^ 2).trace‖ := hnorm_eq.symm
        _ = ‖(A.charpoly.roots.map fun μ : ℂ ↦ μ ^ 2).sum‖ := by rw [htr]
        _ ≤ ((A.charpoly.roots.map fun μ : ℂ ↦ μ ^ 2).map norm).sum := norm_multiset_sum_le _
        _ = (A.charpoly.roots.map fun μ : ℂ ↦ ‖μ ^ 2‖).sum := by rw [Multiset.map_map]; rfl
        _ ≤ (A.charpoly.roots.card : ℝ) * (specRadius A) ^ 2 :=
            sum_map_norm_sq_le_card_mul _ hroots_bound
        _ = (Fintype.card V : ℝ) * (specRadius A) ^ 2 := by rw [hroots_card]
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    exact Real.sqrt_le_iff.mpr ⟨specRadius_nonneg A, (div_le_iff₀ hn_pos).mpr (by linarith)⟩

end DigonLowerBound

end Papers.arxiv_2608_23655
