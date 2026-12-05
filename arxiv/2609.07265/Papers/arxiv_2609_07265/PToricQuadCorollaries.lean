module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2609_07265.MainTheorem
public import Papers.arxiv_2609_07265.VariableElimination

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Papers.arxiv_2609_07265.NaturalCoordinates
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# $\mathcal{P}$-Toric Quadratic $(n, m, n - 1)$ Networks and Cusp Obstructions

Formalization of Section 6.2 (`\label{thmPtoricquad}`, Remark 28, and Corollary `\label{propnnn1}`)
of Murad Banaji, *"On the computation of fold and cusp bifurcations in mass action networks via
dual equations"* (`arXiv:2609.07265`), under standard Lean axioms inside
`namespace Papers.arxiv_2609_07265`.

## Main declarations
- `topSourceKernel_two_nonzero_values_of_isQuadraticNetwork`: Banaji–Feliu (2026) Prop. 5.13
  showing that for a quadratic network with trivial partition and $d_Q = 1$, a basis vector of
  $\ker[A \mid \mathbf{1}]$ can be rescaled to a $(-1, 0, 1)$- or $(0, 1, 2)$-vector, and in
  particular has at most two distinct nonzero entries.
- `paramDerivSnd`: the scalar block Jacobian $\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0)$.
- `not_satisfiesB4_of_paramDeriv_snd_eq_zero_of_two_nonzero_values`,
  `not_hasNondegenerateCuspAt_of_paramDeriv_snd_eq_zero_of_two_nonzero_values`,
  `not_hasUnfoldedCuspAt_of_paramDeriv_snd_eq_zero_of_two_nonzero_values`: singular
  $\partial_\mu f_2 = 0$ obstruction whenever $\widehat{Q}$ has at most two nonzero values.
- `satisfiesB0_solvabilityMap_of_paramDeriv_snd_ne_zero`,
  `thmPtoricquad_general_iff`, `thmPtoricquad_general_forward`,
  `thmPtoricquad_iff_of_paramDeriv_snd_ne_zero`, `thmPtoricquad_forward`: Remark 28 and
  Proposition `\label{thmPtoricquad}` reducing unfolded cusp bifurcations of $\tilde{g}_K$ to the
  solvability system $f_1$.
- `not_hasNondegenerateFold_and_cusp_stoichRestrictedMap_of_isPOverdetermined`,
  `isPIndependentSources_trivial_iff_affineIndependent`,
  `not_isPIndependentSources_trivial_iff_not_affineIndependent`,
  `propnnn1_i`, `propnnn1_ii`, `propnnn1_ii_affine`, `propnnn1`:
  overdeterminacy obstruction on $\tilde{g}_K$, affine-independence characterization, and
  Corollary `\label{propnnn1}` forbidding unfolded cusp bifurcations in quadratic $(n, n, n-1)$
  and affinely dependent quadratic $(n, n+1, n-1)$ networks.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 6.2 (lines
  1157–1213).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_07265

open Filter Finset Matrix ODE Set Topology
open scoped ContDiff Matrix

/-! ## Part 1: Two-Nonzero-Values Lemma (`Banaji–Feliu 2026`, Prop. 5.13) -/

section TwoNonzeroValues

private lemma quadratic_row_cases {n : ℕ} (a : Fin n → ℕ) (ha : ∑ i : Fin n, a i ≤ 2) :
    (∀ i, a i = 0) ∨
      (∃ i₁ : Fin n, a i₁ = 1 ∧ ∀ i, i ≠ i₁ → a i = 0) ∨
      (∃ i₁ : Fin n, a i₁ = 2 ∧ ∀ i, i ≠ i₁ → a i = 0) ∨
      (∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ a i₁ = 1 ∧ a i₂ = 1 ∧
        ∀ i, i ≠ i₁ → i ≠ i₂ → a i = 0) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ a i ≠ 0
  have hS_sum : ∑ i ∈ S, a i = ∑ i : Fin n, a i := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i ↦ a i ≠ 0)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬a i ≠ 0), a i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ not_not.mp (Finset.mem_filter.mp hi).2
    rw [h0, add_zero]
  have hS_card : S.card ≤ 2 := by
    have h1 : S.card ≤ ∑ i ∈ S, a i := by
      calc S.card = ∑ _ ∈ S, (1 : ℕ) := Finset.card_eq_sum_ones S
        _ ≤ ∑ i ∈ S, a i := Finset.sum_le_sum fun i hi ↦
          Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
    omega
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1 | h2
  · refine Or.inl fun i ↦ by_contra fun hi ↦ ?_
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      (Finset.card_eq_zero.mp h0 ▸ Finset.notMem_empty i)
  · obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp h1
    have hsum : a i₁ = ∑ i : Fin n, a i := by rw [← hS_sum, hi₁, Finset.sum_singleton]
    have hi1_mem : i₁ ∈ S := by rw [hi₁]; exact Finset.mem_singleton_self i₁
    have hne : a i₁ ≠ 0 := (Finset.mem_filter.mp hi1_mem).2
    have hrest : ∀ i, i ≠ i₁ → a i = 0 := fun i hi ↦ by_contra fun ha0 ↦ by
      have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha0⟩
      rw [hi₁, Finset.mem_singleton] at hm
      exact hi hm
    rcases (by omega : a i₁ = 1 ∨ a i₁ = 2) with ha1 | ha2
    · exact Or.inr (Or.inl ⟨i₁, ha1, hrest⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i₁, ha2, hrest⟩))
  · obtain ⟨i₁, i₂, hne, hi₁₂⟩ := Finset.card_eq_two.mp h2
    have hsum : a i₁ + a i₂ = ∑ i : Fin n, a i := by rw [← hS_sum, hi₁₂, Finset.sum_pair hne]
    have h1_pos : 0 < a i₁ := Nat.pos_of_ne_zero
      (Finset.mem_filter.mp (hi₁₂ ▸ by simp : i₁ ∈ S)).2
    have h2_pos : 0 < a i₂ := Nat.pos_of_ne_zero
      (Finset.mem_filter.mp (hi₁₂ ▸ by simp : i₂ ∈ S)).2
    have hrest : ∀ i, i ≠ i₁ → i ≠ i₂ → a i = 0 := fun i h1' h2' ↦ by_contra fun ha0 ↦ by
      have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha0⟩
      rw [hi₁₂, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim h1' h2'
    exact Or.inr (Or.inr (Or.inr ⟨i₁, i₂, hne, by omega, by omega, hrest⟩))

/-- **Banaji–Feliu (2026), Proposition 5.13**: for a quadratic mass-action network with the trivial
$1$-block partition and $d_Q = 1$, a basis column of $\widehat{Q} = \mathrm{topSourceKernel}\,Q$
can be rescaled to a $(-1, 0, 1)$-vector or a $(0, 1, 2)$-vector, and in particular takes at most
two distinct nonzero values. -/
theorem topSourceKernel_two_nonzero_values_of_isQuadraticNetwork
    {n m dQ : ℕ} {κ R : Type*} {M : MassActionNetwork (Fin n) κ (Fin m) R}
    (hm : 0 < m) (hquad : IsQuadraticNetwork M)
    {Q : Matrix (Fin n ⊕ Fin 1) (Fin dQ) ℝ}
    (hQ : IsSourceKernelMatrix M (trivialReactionPartition m hm) Q)
    (hdQ : dQ = 1) (l : Fin dQ) :
    (∃ t : ℝ, t ≠ 0 ∧
      ((∀ i : Fin n, t * topSourceKernel Q i l ∈ ({-1, 0, 1} : Set ℝ)) ∨
       (∀ i : Fin n, t * topSourceKernel Q i l ∈ ({0, 1, 2} : Set ℝ)))) ∧
    (∃ a b : ℝ, ∀ i : Fin n,
      topSourceKernel Q i l = 0 ∨ topSourceKernel Q i l = a ∨ topSourceKernel Q i l = b) := by
  let P := trivialReactionPartition m hm
  have hsub : ∀ k : Fin dQ, k = l := fun k ↦ Fin.ext (by omega)
  let u₀ : Fin n → ℝ := fun i ↦ topSourceKernel Q i l
  let c₀ : ℝ := botSourceKernel Q 0 l
  have hQc : exponentMatrixReal M *ᵥ u₀ + (fun _ : Fin m ↦ c₀) = 0 := by
    have hmul := hQ.exponentMatrixReal_mulVec_top_add (Pi.single l (1 : ℝ))
    have htop : topSourceKernel Q *ᵥ Pi.single l (1 : ℝ) = u₀ := by
      ext i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single l]
      · simp [u₀]
      · intro k _ hkl; simp [Pi.single_eq_of_ne hkl]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    have hbot_vec : botSourceKernel Q *ᵥ Pi.single l (1 : ℝ) = fun _ : Fin 1 ↦ c₀ := by
      ext k
      rw [Fin.eq_zero k, Matrix.mulVec, dotProduct, Finset.sum_eq_single l]
      · simp [c₀]
      · intro r _ hrl; simp [Pi.single_eq_of_ne hrl]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    have hbot : P.partMatrix *ᵥ (botSourceKernel Q *ᵥ Pi.single l (1 : ℝ)) =
        fun _ : Fin m ↦ c₀ := by
      rw [hbot_vec]; ext j; simp
    rwa [htop, hbot] at hmul
  have hrow : ∀ j : Fin m, ∑ i : Fin n, (exponentMatrix M j i : ℝ) * u₀ i + c₀ = 0 := fun j ↦ by
    simpa [exponentMatrixReal_apply, Matrix.mulVec, dotProduct] using congrFun hQc j
  have hQ_li := ((isSourceKernelMatrix_iff M P).mp hQ).1
  have hQ_sp := ((isSourceKernelMatrix_iff M P).mp hQ).2
  have hQ_col_ne : Q.col l ≠ 0 := hQ_li.ne_zero l
  have hspan_col : Submodule.span ℝ {Q.col l} = LinearMap.ker (augSourceMatrix M P).mulVecLin := by
    rw [← hQ_sp]; refine congrArg (Submodule.span ℝ) (Set.ext fun v ↦ ?_)
    simp only [Set.mem_singleton_iff, Set.mem_range]
    exact ⟨fun h ↦ ⟨l, h.symm⟩, fun ⟨k, hk⟩ ↦ hk.symm.trans (congrArg Q.col (hsub k))⟩
  have hscale_ker : ∀ s : Fin n → ℝ, exponentMatrixReal M *ᵥ s = 0 →
      ∃ t : ℝ, (∀ i : Fin n, t * u₀ i = s i) ∧ t * c₀ = 0 := fun s hs ↦ by
    have hmem : Sum.elim s (fun _ : Fin 1 ↦ (0 : ℝ)) ∈
        LinearMap.ker (augSourceMatrix M P).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, augSourceMatrix_mulVec_sumElim, hs,
        show (fun _ : Fin 1 ↦ (0 : ℝ)) = (0 : Fin 1 → ℝ) from rfl,
        Matrix.mulVec_zero, zero_add]
    rw [← hspan_col, Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    refine ⟨t, fun i ↦ ?_, ?_⟩
    · simpa [u₀] using congrFun ht (Sum.inl i)
    · simpa [c₀] using congrFun ht (Sum.inr 0)
  have hres : ∃ t : ℝ, t ≠ 0 ∧
      ((∀ i : Fin n, t * u₀ i ∈ ({-1, 0, 1} : Set ℝ)) ∨
       (∀ i : Fin n, t * u₀ i ∈ ({0, 1, 2} : Set ℝ))) := by
    by_cases hc0 : c₀ = 0
    · have hu_ne : u₀ ≠ 0 := fun hu ↦ hQ_col_ne (funext fun r ↦ by
        rcases r with i | k
        · simpa [u₀] using congrFun hu i
        · rw [Fin.eq_zero k]; simpa [c₀] using hc0)
      have hn : 0 < n := by
        by_contra hn0; apply hu_ne; ext i; exact absurd i.isLt (by omega)
      have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ |u₀ i|
      obtain ⟨i_max, -, hi_max⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i : Fin n ↦ |u₀ i|
      have hM_pos : 0 < Mmax := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
        exact (abs_pos.mpr hi₀).trans_le (Finset.le_sup' (fun i ↦ |u₀ i|) (Finset.mem_univ i₀))
      let s : Fin n → ℝ := fun i ↦
        if u₀ i = Mmax then 1 else if u₀ i = -Mmax then -1 else 0
      have hs_ne : s ≠ 0 := fun hs0 ↦ by
        have him := congrFun hs0 i_max
        rcases abs_eq (le_of_lt hM_pos) |>.mp hi_max.symm with hpos | hneg
        · simp [s, hpos] at him
        · simp [s, hneg, show -Mmax ≠ Mmax by linarith] at him
      have hs_ker : exponentMatrixReal M *ᵥ s = 0 := by
        ext j
        rw [Pi.zero_apply, exponentMatrixReal_def, Matrix.mulVec, dotProduct]
        simp only [Matrix.map_apply]
        rcases quadratic_row_cases (exponentMatrix M j) (isQuadraticNetwork_iff M |>.mp hquad j)
            with hzero | ⟨i₁, ha1, hrest⟩ | ⟨i₁, ha2, hrest⟩ | ⟨i₁, i₂, hne, ha1, ha2, hrest⟩
        · simp only [hzero, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
        · have hj := hrow j
          rw [Finset.sum_eq_single i₁] at hj
          · have hu1 : u₀ i₁ = 0 := by
              simp only [ha1, Nat.cast_one, one_mul, hc0, add_zero] at hj; exact hj
            rw [Finset.sum_eq_single i₁]
            · simp [s, hu1, hM_pos.ne', hM_pos.ne]
            · intro i _ hi; simp only [hrest i hi, Nat.cast_zero, zero_mul]
            · intro hi; exact absurd (Finset.mem_univ i₁) hi
          · intro i _ hi; simp only [hrest i hi, Nat.cast_zero, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i₁) hi
        · have hj := hrow j
          rw [Finset.sum_eq_single i₁] at hj
          · have hu1 : u₀ i₁ = 0 := by
              simp only [ha2, Nat.cast_ofNat, hc0, add_zero] at hj; linarith
            rw [Finset.sum_eq_single i₁]
            · simp [s, hu1, hM_pos.ne', hM_pos.ne]
            · intro i _ hi; simp only [hrest i hi, Nat.cast_zero, zero_mul]
            · intro hi; exact absurd (Finset.mem_univ i₁) hi
          · intro i _ hi; simp only [hrest i hi, Nat.cast_zero, zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i₁) hi
        · have hsub_sum : ∀ f : Fin n → ℝ, (∀ i, i ≠ i₁ → i ≠ i₂ → f i = 0) →
              ∑ i : Fin n, f i = f i₁ + f i₂ := fun f hf ↦ by
            rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin n)))
              fun i _ hi ↦ hf i (fun h1' ↦ hi (by simp [h1'])) (fun h2' ↦ hi (by simp [h2']))]
            exact Finset.sum_pair hne
          have hj := hrow j
          rw [hsub_sum _ (fun i h1' h2' ↦ by simp only [hrest i h1' h2', Nat.cast_zero, zero_mul]),
            ha1, ha2] at hj
          have hu12 : u₀ i₁ + u₀ i₂ = 0 := by simpa [hc0] using hj
          have hs_pair : s i₁ + s i₂ = 0 := by
            have hba : u₀ i₂ = -u₀ i₁ := eq_neg_of_add_eq_zero_right hu12
            dsimp only [s]; rw [hba]
            by_cases hpos : u₀ i₁ = Mmax
            · have hne_neg : -Mmax ≠ Mmax := by linarith
              simp [hpos, hne_neg]
            · by_cases hneg : u₀ i₁ = -Mmax
              · have hne_neg : -Mmax ≠ Mmax := by linarith
                simp [hneg, hne_neg]
              · have hn1 : -u₀ i₁ ≠ Mmax := fun h ↦ hneg (by linarith)
                have hn2 : -u₀ i₁ ≠ -Mmax := fun h ↦ hpos (by linarith)
                simp [hpos, hneg, hn1, hn2]
          rw [hsub_sum _ (fun i h1' h2' ↦ by simp only [hrest i h1' h2', Nat.cast_zero, zero_mul]),
            ha1, ha2]
          simpa using hs_pair
      obtain ⟨t, ht_eq, _⟩ := hscale_ker s hs_ker
      have ht_ne : t ≠ 0 :=
        fun ht0 ↦ hs_ne (funext fun i ↦ by rw [← ht_eq i, ht0, zero_mul]; rfl)
      refine ⟨t, ht_ne, Or.inl fun i ↦ ?_⟩
      rw [ht_eq i]; dsimp only [s]; split_ifs <;> simp
    · let y : Fin n → ℝ := (-2 / c₀) • u₀
      have hy_row : ∀ j : Fin m, ∑ i : Fin n, (exponentMatrix M j i : ℝ) * y i = 2 := fun j ↦ by
        have hj := hrow j
        calc ∑ i : Fin n, (exponentMatrix M j i : ℝ) * y i
            = (-2 / c₀) * ∑ i : Fin n, (exponentMatrix M j i : ℝ) * u₀ i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [y, Pi.smul_apply, smul_eq_mul]; ring
          _ = (-2 / c₀) * (-c₀) := by rw [eq_neg_of_add_eq_zero_left hj]
          _ = 2 := by field_simp
      let z : Fin n → ℝ := fun i ↦ y i - 1
      have hz_mem : ∀ i : Fin n, z i ∈ ({-1, 0, 1} : Set ℝ) := fun i₀ ↦ by
        by_contra hnot
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        rcases hnot with ⟨hnm1, hn0, hn1⟩
        let s : Fin n → ℝ := fun i ↦ if z i = z i₀ then 1 else if z i = -z i₀ then -1 else 0
        have hs0 : s i₀ = 1 := by simp [s]
        have hs_ker : exponentMatrixReal M *ᵥ s = 0 := by
          ext j
          rw [Pi.zero_apply, exponentMatrixReal_def, Matrix.mulVec, dotProduct]
          simp only [Matrix.map_apply]
          rcases quadratic_row_cases (exponentMatrix M j) (isQuadraticNetwork_iff M |>.mp hquad j)
              with hzero | ⟨i₁, ha1, hrest⟩ | ⟨i₁, ha2, hrest⟩ | ⟨i₁, i₂, hne, ha1, ha2, hrest⟩
          · have h2 := hy_row j
            simp only [hzero, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at h2
            norm_num at h2
          · have hyj := hy_row j
            rw [Finset.sum_eq_single i₁] at hyj
            · have hy1 : y i₁ = 2 := by
                simp only [ha1, Nat.cast_one, one_mul] at hyj; exact hyj
              have hz1 : z i₁ = 1 := by dsimp only [z]; rw [hy1]; norm_num
              rw [Finset.sum_eq_single i₁]
              · simp [s, hz1, Ne.symm hn1,
                  show (1 : ℝ) ≠ -z i₀ from fun h ↦ hnm1 (by linarith)]
              · intro i _ hi; simp only [hrest i hi, Nat.cast_zero, zero_mul]
              · intro hi; exact absurd (Finset.mem_univ i₁) hi
            · intro i _ hi; simp only [hrest i hi, Nat.cast_zero, zero_mul]
            · intro hi; exact absurd (Finset.mem_univ i₁) hi
          · have hyj := hy_row j
            rw [Finset.sum_eq_single i₁] at hyj
            · have hy1 : y i₁ = 1 := by simp only [ha2, Nat.cast_ofNat] at hyj; linarith
              have hz1 : z i₁ = 0 := by simp [z, hy1]
              rw [Finset.sum_eq_single i₁]
              · simp [s, hz1, Ne.symm hn0, Ne.symm (neg_ne_zero.mpr hn0)]
              · intro i _ hi; simp only [hrest i hi, Nat.cast_zero, zero_mul]
              · intro hi; exact absurd (Finset.mem_univ i₁) hi
            · intro i _ hi; simp only [hrest i hi, Nat.cast_zero, zero_mul]
            · intro hi; exact absurd (Finset.mem_univ i₁) hi
          · have hsub_sum : ∀ f : Fin n → ℝ, (∀ i, i ≠ i₁ → i ≠ i₂ → f i = 0) →
                ∑ i : Fin n, f i = f i₁ + f i₂ := fun f hf ↦ by
              rw [← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin n)))
                fun i _ hi ↦ hf i (fun h1' ↦ hi (by simp [h1'])) (fun h2' ↦ hi (by simp [h2']))]
              exact Finset.sum_pair hne
            have hyj := hy_row j
            rw [hsub_sum _
                (fun i h1' h2' ↦ by simp only [hrest i h1' h2', Nat.cast_zero, zero_mul]),
              ha1, ha2] at hyj
            have hy12 : y i₁ + y i₂ = 2 := by simpa using hyj
            have hz12 : z i₁ + z i₂ = 0 := by dsimp only [z]; linarith
            have hs_pair : s i₁ + s i₂ = 0 := by
              have h2 : z i₂ = -z i₁ := eq_neg_of_add_eq_zero_right hz12
              dsimp only [s]; rw [h2]
              by_cases h1p : z i₁ = z i₀
              · have hne' : -z i₀ ≠ z i₀ := fun h ↦ hn0 (by linarith)
                simp [h1p, hne']
              · by_cases h1n : z i₁ = -z i₀
                · have hne' : -z i₀ ≠ z i₀ := fun h ↦ hn0 (by linarith)
                  simp [h1n, hne']
                · have hn1' : -z i₁ ≠ z i₀ := fun h ↦ h1n (by linarith)
                  have hn2' : -z i₁ ≠ -z i₀ := fun h ↦ h1p (by linarith)
                  simp [h1p, h1n, hn1', hn2']
            rw [hsub_sum _
                (fun i h1' h2' ↦ by simp only [hrest i h1' h2', Nat.cast_zero, zero_mul]),
              ha1, ha2]
            simpa using hs_pair
        obtain ⟨t, ht_eq, htc⟩ := hscale_ker s hs_ker
        have ht_ne : t ≠ 0 := fun ht0 ↦ by
          have h0 := ht_eq i₀; rw [ht0, zero_mul, hs0] at h0; norm_num at h0
        exact ht_ne ((mul_eq_zero.mp htc).resolve_right hc0)
      refine ⟨-2 / c₀, div_ne_zero (by norm_num) hc0, Or.inr fun i ↦ ?_⟩
      change y i ∈ ({0, 1, 2} : Set ℝ)
      have hzi := hz_mem i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, z] at hzi ⊢
      rcases hzi with h | h | h
      · left; linarith
      · right; left; linarith
      · right; right; linarith
  refine ⟨hres, ?_⟩
  rcases hres with ⟨t, ht, hmem | hmem⟩
  · refine ⟨1 / t, -1 / t, fun i ↦ ?_⟩
    have hi := hmem i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h | h | h
    · right; right; exact eq_div_of_mul_eq ht (by rw [mul_comm]; exact h)
    · left; exact (mul_eq_zero.mp h).resolve_left ht
    · right; left; exact eq_div_of_mul_eq ht (by rw [mul_comm]; exact h)
  · refine ⟨1 / t, 2 / t, fun i ↦ ?_⟩
    have hi := hmem i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h | h | h
    · left; exact (mul_eq_zero.mp h).resolve_left ht
    · right; left; exact eq_div_of_mul_eq ht (by rw [mul_comm]; exact h)
    · right; right; exact eq_div_of_mul_eq ht (by rw [mul_comm]; exact h)

end TwoNonzeroValues

/-! ## Part 2: Singular $\partial_\mu f_2 = 0$ Obstruction (Remark 28) -/

section SingularObstruction

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}

/-- The $\mu$-block state Jacobian $\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0) :
\mathbb{R}^{d_Q} \to_L \mathbb{R}^{d_Z}$ of the second block of `altEqBlockMap`. -/
def paramDerivSnd (CS : FluxCrossSection M P dα) (W : Matrix (Fin dW) (Fin m) ℝ)
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
    (Z : Matrix (Fin dZ) (Fin n) ℝ) (K : Fin dZ → ℝ)
    (p₀ : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ)) :
    (Fin dQ → ℝ) →L[ℝ] (Fin dZ → ℝ) :=
  fderiv ℝ (fun μ : Fin dQ → ℝ ↦ (altEqBlockMap CS W G Q Z K ((p₀.1.1, μ), p₀.2)).2) p₀.1.2

/-- Definitional unfolding of `paramDerivSnd`. -/
theorem paramDerivSnd_def (CS : FluxCrossSection M P dα) (W : Matrix (Fin dW) (Fin m) ℝ)
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
    (Z : Matrix (Fin dZ) (Fin n) ℝ) (K : Fin dZ → ℝ)
    (p₀ : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ)) :
    paramDerivSnd CS W G Q Z K p₀ =
      fderiv ℝ (fun μ : Fin dQ → ℝ ↦ (altEqBlockMap CS W G Q Z K ((p₀.1.1, μ), p₀.2)).2)
        p₀.1.2 := by rfl

/-- Evaluation formula for `paramDerivSnd`. -/
@[simp, grind =]
theorem paramDerivSnd_apply (CS : FluxCrossSection M P dα) (W : Matrix (Fin dW) (Fin m) ℝ)
    (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ) (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ)
    (Z : Matrix (Fin dZ) (Fin n) ℝ) (K : Fin dZ → ℝ)
    (p₀ : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ)) (w₂ : Fin dQ → ℝ) :
    paramDerivSnd CS W G Q Z K p₀ w₂ =
      fderiv ℝ (fun μ : Fin dQ → ℝ ↦ (altEqBlockMap CS W G Q Z K ((p₀.1.1, μ), p₀.2)).2)
        p₀.1.2 w₂ := by rfl

/-- Relation between `paramDerivSnd` and `stateJac (altEqBlockMap ...)` on `(0, w₂)`. -/
theorem stateJac_altEqBlockMap_zero_fst (CS : FluxCrossSection M P dα)
    (W : Matrix (Fin dW) (Fin m) ℝ) (G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ)
    (Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ) (Z : Matrix (Fin dZ) (Fin n) ℝ) (K : Fin dZ → ℝ)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (w₂ : Fin dQ → ℝ) :
    stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) (0, w₂) =
      (0, paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) w₂) := by
  have hcd : DifferentiableAt ℝ (fun y ↦ altEqBlockMap CS W G Q Z K (y, k₀)) (α₀, μ₀) :=
    (contDiffAt_altEqBlockMap_fst CS W G Q Z K (y₀ := (α₀, μ₀)) hα₀ hμ₀ hk₀).differentiableAt
      (by simp)
  have hcomp : HasFDerivAt
      (fun μ : Fin dQ → ℝ ↦ (altEqBlockMap CS W G Q Z K ((α₀, μ), k₀)).2)
      ((ContinuousLinearMap.snd ℝ (Fin dW → ℝ) (Fin dZ → ℝ)).comp
        ((stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).comp
          (ContinuousLinearMap.inr ℝ (Fin dα → ℝ) (Fin dQ → ℝ)))) μ₀ := by
    have h1 := ((ContinuousLinearMap.snd ℝ (Fin dW → ℝ) (Fin dZ → ℝ)).hasFDerivAt.comp
      (α₀, μ₀) hcd.hasFDerivAt).comp μ₀ (hasFDerivAt_prodMk_right α₀ μ₀)
    have hst : fderiv ℝ (fun y ↦ altEqBlockMap CS W G Q Z K (y, k₀)) (α₀, μ₀) =
        stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) :=
      (stateJac_def (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).symm
    rw [hst, ContinuousLinearMap.comp_assoc] at h1
    exact h1
  have hfst : (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) (0, w₂)).1 = 0 := by
    have hdiv0 : (0 : Fin m → ℝ) / CS.toFun α₀ = 0 := funext fun j ↦ zero_div _
    rw [stateJac_altEqBlockMap CS W G Q Z K hα₀ hμ₀ hk₀ (0, w₂), map_zero, hdiv0,
      Matrix.mulVec_zero, mul_zero]
  refine Prod.ext hfst ?_
  rw [paramDerivSnd_apply, hcomp.fderiv]
  rfl

/-- **Remark 28 (singular $\partial_\mu f_2 = 0$ obstruction on Condition B4)**:
for a $\mathcal{P}$-toric $(n, m, n - 1)$ network whose single-column source-kernel block
$\widehat{Q}$ has at most two distinct nonzero entries, if $\partial_\mu f_2(\alpha_0, \mu_0,
\kappa_0) = 0$ and Condition B2 holds at $((\alpha_0, \mu_0), \kappa_0)$, then Condition B4
fails. -/
theorem not_satisfiesB4_of_paramDeriv_snd_eq_zero_of_two_nonzero_values
    (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    (htor : IsPToric M P) (hrank : HasRank M (n - 1)) (hn : 1 ≤ n)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB0f : SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀))
    (hB2f : SatisfiesB2 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀))
    (hsing : paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (h2val : ∃ l : Fin dQ, ∃ a b : ℝ, ∀ i : Fin n,
      topSourceKernel Q i l = 0 ∨ topSourceKernel Q i l = a ∨ topSourceKernel Q i l = b) :
    ¬ SatisfiesB4 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) := by
  have hdQ : dQ = 1 := by
    have := hQ.card_eq; have := (isPToric_iff M P).mp htor
    have := (hasRank_def M (n - 1)) ▸ hrank
    omega
  obtain ⟨l, a, b, hab⟩ := h2val
  have hsub : ∀ k : Fin dQ, k = l := fun k ↦ Fin.ext (by omega)
  let q : (Fin dα → ℝ) × (Fin dQ → ℝ) := (0, μ₀)
  have hq_ne : q ≠ 0 := fun hq0 ↦ by
    have hμ0 := congrArg Prod.snd hq0
    exact (mem_posOrthant_iff.mp hμ₀ l).ne' (congrFun hμ0 l)
  have hq_ker : q ∈ LinearMap.ker
      (stateJac (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀)).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      stateJac_altEqBlockMap_zero_fst CS W G Q Z K hα₀ hμ₀ hk₀ μ₀, hsing, zero_apply]
    rfl
  set x₀ := equilibriumParam CS G Q (α₀, μ₀) k₀
  set qHat := fderiv ℝ (fun y ↦ equilibriumParam CS G Q y k₀) (α₀, μ₀) q
  set vHat := vHatOf M x₀ qHat
  have hx₀_pos := equilibriumParam_mem_posOrthant CS G Q (y := (α₀, μ₀)) hα₀ hμ₀ hk₀
  have hsolv := ((altEqBlockMap_eq_zero_iff CS W G Q Z K (α₀, μ₀) k₀).mp hzero).1
  obtain ⟨lam₀, hlam₀_pos, hlam₀⟩ := exists_flux_ray_at_zero CS hW hQ hG hα₀ hμ₀ hk₀ hsolv
  set c₀ := k₀ * vecMatPow x₀ (exponentMatrixReal M)
  have hqHat_div : qHat / x₀ = fun i ↦ topSourceKernel Q i l := by
    rw [qHat_div_eq CS G Q hα₀ hμ₀ hk₀ q]
    have hv0 : vOf CS α₀ q.1 = 0 := by simp [q, vOf_zero]
    have hw1 : wOf μ₀ q.2 = 1 := funext fun k ↦ by
      simp [q, wOf_apply, div_self (posOrthant_ne_zero hμ₀ k)]
    rw [hv0, hw1, Matrix.mulVec_zero, zero_add]
    ext i; simp [Matrix.mulVec, dotProduct, Finset.sum_eq_single l, hsub]
  have hq3_eq : (qHat / x₀) ^ 3 = (a + b) • ((qHat / x₀) ^ 2) - (a * b) • (qHat / x₀) := by
    ext i
    have hi : (qHat / x₀) i = 0 ∨ (qHat / x₀) i = a ∨ (qHat / x₀) i = b := by
      rw [hqHat_div]; exact hab i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    rcases hi with h | h | h <;> rw [h] <;> ring
  have hvHat_Z : vHat ∈ subspaceZ P := by
    have hsubZ := vHat_sub_v_mem_subspaceZ CS K hW hQ hG hα₀ hμ₀ hk₀ hq_ker
    have hv0 : vOf CS α₀ q.1 = 0 := by simp [q, vOf_zero]
    simpa [vHat, qHat, x₀, hv0] using hsubZ
  have hAq2_M : exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2) ∈ subspaceM M P CS x₀ α₀ := by
    have hB2eq := (lemB2_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker).1.trans
      ((lemB2_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker).2.1.trans
        (lemB2_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker).2.2.1)
    have hm := hB2eq.mp (satisfiesB2_iff.mp hB2f q hq_ker hq_ne)
    have hv0 : vOf CS α₀ q.1 = 0 := by simp [q, vOf_zero]
    rw [hv0, zero_pow (by norm_num), zero_sub, neg_mem_iff] at hm
    exact hm
  have hAq3_M : exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 3) ∈ subspaceM M P CS x₀ α₀ := by
    rw [hq3_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact sub_mem (Submodule.smul_mem _ _ hAq2_M)
      (Submodule.smul_mem _ _ (subspaceZ_le_subspaceM M P CS x₀ α₀ hvHat_Z))
  obtain ⟨h, hh⟩ := satisfiesB2_iff.mp hB2f q hq_ker hq_ne
  obtain ⟨hqHat_ker, hqHat_im, hqHat_ne'⟩ :=
    qHat_spec hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hq_ker
  have hB0g : SatisfiesB0 (stoichRestrictedMap M x₀) (0, k₀) :=
    (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap hfac CS K hW hQ hG hZ
      hα₀ hμ₀ hk₀ hzero).mpr hB0f
  have hB2g : SatisfiesB2 (stoichRestrictedMap M x₀) (0, k₀) :=
    (lemB2 hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0f).mpr hB2f
  let qRes : M.stoichiometricSubspace ℝ := ⟨qHat, hqHat_im⟩
  have hqRes_ker :
      qRes ∈ LinearMap.ker (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap :=
    (mem_ker_stateJac_stoichRestrictedMap_iff M x₀ k₀ qRes).mpr hqHat_ker
  have hqRes_ne : qRes ≠ 0 := fun h0 ↦ hqHat_ne' hq_ne (congrArg Subtype.val h0)
  obtain ⟨hHat, hhHat⟩ := satisfiesB2_iff.mp hB2g qRes hqRes_ker hqRes_ne
  have hhHat_coe : stateJac (massActionMap M) (x₀, k₀) hHat.1 =
      quadForm (massActionMap M) (x₀, k₀) qHat qHat := by
    have hcoe := congrArg Subtype.val hhHat
    change ((stateJac (stoichRestrictedMap M x₀) (0, k₀) hHat :
        M.stoichiometricSubspace ℝ) : Fin n → ℝ) =
      ((quadForm (stoichRestrictedMap M x₀) (0, k₀) qRes qRes :
        M.stoichiometricSubspace ℝ) : Fin n → ℝ) at hcoe
    rwa [coe_stateJac_stoichRestrictedMap, coe_quadForm_stoichRestrictedMap] at hcoe
  have hterm1 : vHat ^ 3 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 3) ∈ subspaceM M P CS x₀ α₀ :=
    sub_mem (subspaceZ_le_subspaceM M P CS x₀ α₀ (pow_mem_subspaceZ hvHat_Z 3)) hAq3_M
  have hterm2 : vHat * (vHatOf M x₀ hHat.1 - vHat ^ 2 +
      exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) ∈ subspaceM M P CS x₀ α₀ := by
    have hc0_eq : M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * (vHatOf M x₀ hHat.1 - vHat ^ 2 +
        exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2))) = 0 := by
      have heq : c₀ * (vHatOf M x₀ hHat.1 - vHat ^ 2 +
            exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) =
          c₀ * exponentMatrixReal M *ᵥ (hHat.1 / x₀) -
            c₀ * (vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) := by
        ext j; simp [vHat, vHatOf_def]; ring
      have hquad_eq : M.stoichiometricMatrixRing ℝ *ᵥ
          (c₀ * (vHat ^ 2 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2))) =
          quadForm (massActionMap M) (x₀, k₀) qHat qHat := by
        have hx₀' : x₀ ∈ PosOrthant n := hx₀_pos
        rw [quadForm_massActionMap_diag M hx₀' k₀ qHat]
        simp only [c₀, vHat, vHatOf_def]
      rw [heq, mulVec_sub, show M.stoichiometricMatrixRing ℝ *ᵥ (c₀ * exponentMatrixReal M *ᵥ
            (hHat.1 / x₀)) = stateJac (massActionMap M) (x₀, k₀) hHat.1 from by
          have hx₀' : x₀ ∈ PosOrthant n := hx₀_pos
          rw [stateJac_massActionMap M hx₀' k₀ hHat.1, mul_assoc],
        hquad_eq, hhHat_coe, sub_self]
    have hsup := (c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ _).mp hc0_eq
    exact subspaceY_sup_subspaceZ_le_subspaceM M P CS x₀ α₀
      (mul_mem_sup_of_mem_subspaceZ CS α₀ hvHat_Z hsup)
  have hterm3 : exponentMatrixReal M *ᵥ ((qHat / x₀) * (hHat.1 / x₀)) ∈
      subspaceM M P CS x₀ α₀ := by
    have hfin1 : Module.finrank ℝ
        ↥(LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap ⊓
          M.stoichiometricSubspace ℝ) = 1 :=
      (satisfiesB0_stoichRestrictedMap_iff M x₀ k₀).mp hB0g
    rcases rank_jacobian_dichotomy_of_finrank_ker_inf_eq_one M x₀ k₀ hfin1 with
        ⟨hrk_top, -⟩ | ⟨-, hsup_top⟩
    · have hker_dim : Module.finrank ℝ
          (LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap) = 1 := by
        set Jg := (stateJac (massActionMap M) (x₀, k₀)).toLinearMap
        have hrk_eq : (LinearMap.toMatrix' Jg).rank = Module.finrank ℝ (LinearMap.range Jg) := by
          rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
        have hrn := Jg.finrank_range_add_finrank_ker
        have hr := (hasRank_def M (n - 1)) ▸ hrank
        rw [← hrk_eq, hrk_top, hr, Module.finrank_fin_fun] at hrn
        omega
      have hz_ker : hHat.1 + x₀ * ((qHat / x₀) ^ 2) ∈
          LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap := by
        have hx₀' : x₀ ∈ PosOrthant n := hx₀_pos
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_add, hhHat_coe,
          quadForm_massActionMap_diag M hx₀' k₀ qHat,
          stateJac_massActionMap M hx₀' k₀ (x₀ * ((qHat / x₀) ^ 2))]
        have hdiv_sq : (x₀ * ((qHat / x₀) ^ 2)) / x₀ = (qHat / x₀) ^ 2 := funext fun i ↦ by
          rw [Pi.div_apply, Pi.mul_apply, mul_div_cancel_left₀ _ (posOrthant_ne_zero hx₀' i)]
        rw [hdiv_sq]
        have hadd : (k₀ * vecMatPow x₀ (exponentMatrixReal M)) *
              ((exponentMatrixReal M *ᵥ (qHat / x₀)) ^ 2 -
                exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) +
            (k₀ * vecMatPow x₀ (exponentMatrixReal M)) *
              (exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2)) = c₀ * (vHat ^ 2) := by
          ext j
          simp only [c₀, vHat, vHatOf_def, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
          ring
        rw [← Matrix.mulVec_add, hadd]
        exact (c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ _).mpr
          (Submodule.mem_sup_right (pow_mem_subspaceZ hvHat_Z 2))
      obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨qHat, hqHat_ker⟩
        (fun h ↦ hqHat_ne' hq_ne (congrArg Subtype.val h))).mp hker_dim ⟨_, hz_ker⟩
      have ht_eq : hHat.1 = t • qHat - x₀ * ((qHat / x₀) ^ 2) :=
        eq_sub_of_add_eq (congrArg Subtype.val ht).symm
      have hprod_eq :
          (qHat / x₀) * (hHat.1 / x₀) = t • ((qHat / x₀) ^ 2) - (qHat / x₀) ^ 3 := by
        ext i; have hx0i : x₀ i ≠ 0 := posOrthant_ne_zero hx₀_pos i
        have hi := congrFun ht_eq i
        simp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply,
          smul_eq_mul] at hi ⊢
        rw [hi]; field_simp
      rw [hprod_eq, Matrix.mulVec_sub, Matrix.mulVec_smul]
      exact sub_mem (Submodule.smul_mem _ _ hAq2_M) hAq3_M
    · let u : Fin n → ℝ := x₀ * ((qHat / x₀) * (hHat.1 / x₀))
      have hu_mem : u ∈ LinearMap.ker (stateJac (massActionMap M) (x₀, k₀)).toLinearMap ⊔
          M.stoichiometricSubspace ℝ := hsup_top ▸ trivial
      obtain ⟨k_vec, hk_ker, g_im, hg_im, hkg_eq⟩ := Submodule.mem_sup.mp hu_mem
      have hk_sup : vHatOf M x₀ k_vec ∈ subspaceY CS α₀ ⊔ subspaceZ P := by
        refine (c₀_mul_eq_zero_iff_mem_sup hfac CS hα₀ hlam₀_pos hlam₀ _).mp ?_
        have h0 : stateJac (massActionMap M) (x₀, k₀) k_vec = 0 := hk_ker
        rwa [stateJac_massActionMap M hx₀_pos k₀ k_vec] at h0
      have hv_u : exponentMatrixReal M *ᵥ ((qHat / x₀) * (hHat.1 / x₀)) = vHatOf M x₀ u := by
        rw [vHatOf_def]; congr 1; funext i
        exact (mul_div_cancel_left₀ _ (posOrthant_ne_zero hx₀_pos i)).symm
      rw [hv_u, ← hkg_eq, vHatOf_add]
      exact add_mem (subspaceY_sup_subspaceZ_le_subspaceM M P CS x₀ α₀ hk_sup)
        (subspaceA_le_subspaceM M P CS x₀ α₀ (vHatOf_mem_subspaceA hg_im))
  have hphi_M : (2 : ℝ) • (vHat ^ 3 - exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 3)) +
      (3 : ℝ) • (vHat * (vHatOf M x₀ hHat.1 - vHat ^ 2 +
        exponentMatrixReal M *ᵥ ((qHat / x₀) ^ 2))) -
      (3 : ℝ) • (exponentMatrixReal M *ᵥ ((qHat / x₀) * (hHat.1 / x₀))) ∈
      subspaceM M P CS x₀ α₀ :=
    sub_mem (add_mem (Submodule.smul_mem _ _ hterm1) (Submodule.smul_mem _ _ hterm2))
      (Submodule.smul_mem _ _ hterm3)
  have hmem := (lemB4_equiv hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0f hq_ker hq_ne
    hHat.2 hhHat_coe hh).2.mpr hphi_M
  intro hB4
  have hnot := (satisfiesB4_iff_of_ne_zero hB0f hB2f hq_ker hq_ne hh).mp hB4
  rw [← Nat.cast_smul_eq_nsmul ℝ 3, Nat.cast_ofNat] at hnot
  exact hnot hmem

/-- **Remark 28 (`HasNondegenerateCuspAt` obstruction)**: if $\widehat{Q}$ has at most two nonzero
values and $\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0) = 0$, then $\tilde{g}_K$ cannot have a
nondegenerate cusp bifurcation at $(0, \kappa_0)$. -/
theorem not_hasNondegenerateCuspAt_of_paramDeriv_snd_eq_zero_of_two_nonzero_values
    (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    (htor : IsPToric M P) (hrank : HasRank M (n - 1)) (hn : 1 ≤ n)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hsing : paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (h2val : ∃ l : Fin dQ, ∃ a b : ℝ, ∀ i : Fin n,
      topSourceKernel Q i l = 0 ∨ topSourceKernel Q i l = a ∨ topSourceKernel Q i l = b) :
    ¬ HasNondegenerateCuspAt (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀))
      (0, k₀) := by
  intro hcusp
  rcases hasNondegenerateCuspAt_iff.mp hcusp with ⟨hpc, hB4g⟩
  rcases isPotentialCuspPointAt_iff.mp hpc with ⟨_, hB1g, hB2g⟩
  have hB0f := (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap hfac CS K hW hQ hG hZ
    hα₀ hμ₀ hk₀ hzero).mp hB1g.satisfiesB0
  have hmain := foldcuspmain_altEqBlockMap hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0f
  have hB2f : SatisfiesB2 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) := hmain.1.mp hB2g
  have hB4f : SatisfiesB4 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) :=
    (hmain.2.2.2.1 hB2f).mp hB4g
  exact not_satisfiesB4_of_paramDeriv_snd_eq_zero_of_two_nonzero_values hfac CS K hW hQ hG hZ
    htor hrank hn hα₀ hμ₀ hk₀ hzero hB0f hB2f hsing h2val hB4f

/-- **Remark 28 (`HasUnfoldedCuspAt` obstruction)**: if $\widehat{Q}$ has at most two nonzero
values and $\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0) = 0$, then $\tilde{g}_K$ cannot have an
unfolded cusp bifurcation at $(0, \kappa_0)$. -/
theorem not_hasUnfoldedCuspAt_of_paramDeriv_snd_eq_zero_of_two_nonzero_values
    (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    (htor : IsPToric M P) (hrank : HasRank M (n - 1)) (hn : 1 ≤ n)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hsing : paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (h2val : ∃ l : Fin dQ, ∃ a b : ℝ, ∀ i : Fin n,
      topSourceKernel Q i l = 0 ∨ topSourceKernel Q i l = a ∨ topSourceKernel Q i l = b) :
    ¬ HasUnfoldedCuspAt (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀))
      (0, k₀) := fun h ↦
  not_hasNondegenerateCuspAt_of_paramDeriv_snd_eq_zero_of_two_nonzero_values hfac CS K hW hQ hG hZ
    htor hrank hn hα₀ hμ₀ hk₀ hzero hsing h2val (hasUnfoldedCuspAt_iff.mp h).1

end SingularObstruction

/-! ## Part 3: Nonsingular Elimination and Proposition `\label{thmPtoricquad}` -/

section NonsingularAndThmPToricQuad

variable {n m p dα dW dQ dZ : ℕ} {κ R : Type*}
  {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}

private lemma pToric_dims_eq (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ}
    {Z : Matrix (Fin dZ) (Fin n) ℝ} (hW : IsSolvabilityMatrix M P W)
    (hQ : IsSourceKernelMatrix M P Q) (hZ : IsConservationMatrix M Z)
    (htor : IsPToric M P) (hrank : HasRank M (n - 1)) (hn : 1 ≤ n) :
    dQ = 1 ∧ dZ = 1 ∧ dW = dα := by
  have hcW := hW.card_eq; have hcQ := hQ.card_eq; have hcZ := hZ.card_eq
  have hcα := CS.card_eq hfac; have htor' := (isPToric_iff M P).mp htor
  have hr := (hasRank_def M (n - 1)) ▸ hrank
  exact ⟨by omega, by omega, by omega⟩

private lemma elim_equiv_of_paramDeriv_snd_ne_zero
    (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hZ : IsConservationMatrix M Z)
    (htor : IsPToric M P) (hrank : HasRank M (n - 1)) (hn : 1 ≤ n)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hns : paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) ≠ 0) :
    (SatisfiesB0 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) ↔
        SatisfiesB0 (solvabilityMap CS W) (α₀, k₀)) ∧
      (SatisfiesB2 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) ↔
        SatisfiesB2 (solvabilityMap CS W) (α₀, k₀)) ∧
      (SatisfiesB4 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) ↔
        SatisfiesB4 (solvabilityMap CS W) (α₀, k₀)) ∧
      (SatisfiesB5 (altEqBlockMap CS W G Q Z K) ((α₀, μ₀), k₀) ↔
        SatisfiesB5 (solvabilityMap CS W) (α₀, k₀)) := by
  obtain ⟨hdQ, hdZ, hdW⟩ := pToric_dims_eq hfac CS hW hQ hZ htor hrank hn
  have hZQ : dZ = dQ := by omega
  let e₁ : (Fin dW → ℝ) ≃L[ℝ] (Fin dα → ℝ) := castFinEquivL hdW
  let e₂ : (Fin dZ → ℝ) ≃L[ℝ] (Fin dQ → ℝ) := castFinEquivL hZQ
  let f_hat : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ) → (Fin dα → ℝ) :=
    fun p ↦ e₁ (altEqBlockMap CS W G Q Z K p).1
  let g_hat : ((Fin dα → ℝ) × (Fin dQ → ℝ)) × (Fin m → ℝ) → (Fin dQ → ℝ) :=
    fun p ↦ e₂ (altEqBlockMap CS W G Q Z K p).2
  have hcd_all := (contDiffAt_altEqBlockMap CS W G Q Z K (y₀ := (α₀, μ₀)) hα₀ hμ₀ hk₀).of_le
    (by norm_cast : ((3 : ℕ∞ω) ≤ (⊤ : ℕ∞)))
  have hf_hat_cd : ContDiffAt ℝ 3 f_hat ((α₀, μ₀), k₀) :=
    ((e₁.toContinuousLinearMap.comp
      (.fst ℝ (Fin dW → ℝ) (Fin dZ → ℝ))).contDiff.contDiffAt).comp ((α₀, μ₀), k₀) hcd_all
  have hg_hat_cd : ContDiffAt ℝ 3 g_hat ((α₀, μ₀), k₀) :=
    ((e₂.toContinuousLinearMap.comp
      (.snd ℝ (Fin dW → ℝ) (Fin dZ → ℝ))).contDiff.contDiffAt).comp ((α₀, μ₀), k₀) hcd_all
  have hg0 : g_hat ((α₀, μ₀), k₀) = 0 := by
    have h2 := congrArg Prod.snd hzero
    change (altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀)).2 = 0 at h2
    dsimp only [g_hat]; rw [h2, map_zero]
  let L := fderiv ℝ (fun μ : Fin dQ → ℝ ↦ g_hat ((α₀, μ), k₀)) μ₀
  have hL_eq :
      L = e₂.toContinuousLinearMap.comp (paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀)) := by
    change fderiv ℝ (e₂ ∘ fun μ ↦ (altEqBlockMap CS W G Q Z K ((α₀, μ), k₀)).2) μ₀ = _
    rw [e₂.comp_fderiv, paramDerivSnd_def]
  have hL_ne : L ≠ 0 := fun h0 ↦ hns <| by
    ext w i
    have hi : e₂ (paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) w) = 0 := by
      simpa [hL_eq] using DFunLike.congr_fun h0 w
    exact congrFun (e₂.map_eq_zero_iff.mp hi) i
  let l₀ : Fin dQ := ⟨0, by omega⟩
  have hsubQ : ∀ k : Fin dQ, k = l₀ := fun k ↦ Fin.ext (by omega)
  let u₀ : Fin dQ → ℝ := fun _ ↦ 1
  let c : ℝ := L u₀ l₀
  have hc : c ≠ 0 := fun hc0 ↦ by
    apply hL_ne; ext w i
    have hw : w = w l₀ • u₀ := funext fun k ↦ by simp [u₀, hsubQ k]
    rw [hw, map_smul, zero_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hsubQ i]
    dsimp only [c] at hc0; rw [hc0, mul_zero]
  let e_gy : (Fin dQ → ℝ) ≃L[ℝ] (Fin dQ → ℝ) :=
    { toFun := fun w ↦ c • w
      map_add' := fun x y ↦ smul_add c x y
      map_smul' := fun r x ↦ (smul_comm r c x).symm
      invFun := fun w ↦ c⁻¹ • w
      left_inv := fun w ↦ by simp [smul_smul, hc]
      right_inv := fun w ↦ by simp [smul_smul, hc]
      continuous_toFun := continuous_id.const_smul c
      continuous_invFun := continuous_id.const_smul c⁻¹ }
  have he_gy : e_gy.toContinuousLinearMap = L := by
    ext w i
    have hw : w = w l₀ • u₀ := funext fun k ↦ by simp [u₀, hsubQ k]
    calc e_gy.toContinuousLinearMap w i = c * w i := rfl
      _ = w l₀ * (L u₀ l₀) := by rw [hsubQ i]; ring
      _ = (w l₀ • L u₀) i := by rw [hsubQ i]; rfl
      _ = L (w l₀ • u₀) i := by rw [map_smul]
      _ = L w i := by rw [← hw]
  obtain ⟨φ, hφ0, hφ_cd, hg_phi⟩ := exists_implicit_elimination (k := (3 : ℕ∞ω)) (by norm_num)
    hg_hat_cd hg0 e_gy he_gy
  have heq_fg : ∀ᶠ p in 𝓝 ((α₀, μ₀), k₀),
      (f_hat p, g_hat p) = (e₁.prodCongr e₂)
        (altEqBlockMap CS W G Q Z K (ContinuousLinearEquiv.refl ℝ _ p.1, p.2)) :=
    Filter.Eventually.of_forall fun p ↦ Prod.ext rfl rfl
  have heq_red : ∀ᶠ q in 𝓝 (α₀, k₀),
      elimReduced f_hat φ q = e₁ (solvabilityMap CS W (ContinuousLinearEquiv.refl ℝ _ q.1, q.2)) :=
    Filter.Eventually.of_forall fun q ↦ by simp [elimReduced_apply, f_hat, altEqBlockMap_fst]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (clmEquiv_satisfiesB0 heq_fg).symm.trans
      ((elimination_reduced_satisfiesB0 hf_hat_cd hg_hat_cd hφ_cd hφ0 hg_phi he_gy).trans
        (clmEquiv_satisfiesB0 heq_red))
  · exact (clmEquiv_satisfiesB2 heq_fg).symm.trans
      ((elimination_reduced_satisfiesB2 hf_hat_cd hg_hat_cd hφ_cd hφ0 hg_phi he_gy).trans
        (clmEquiv_satisfiesB2 heq_red))
  · exact (clmEquiv_satisfiesB4 heq_fg).symm.trans
      ((elimination_reduced_satisfiesB4 hf_hat_cd hg_hat_cd hφ_cd hφ0 hg_phi he_gy).trans
        (clmEquiv_satisfiesB4 heq_red))
  · exact (clmEquiv_satisfiesB5 heq_fg).symm.trans
      ((elimination_reduced_satisfiesB5 hf_hat_cd hg_hat_cd hφ_cd hφ0 hg_phi he_gy).trans
        (clmEquiv_satisfiesB5 heq_red))

/-- When $\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0) \ne 0$ in a $\mathcal{P}$-toric
$(n, m, n - 1)$ network, Condition B0 for $\tilde{g}_K$ at $(0, \kappa_0)$ is equivalent to
Condition B0 for $f_1$ at $(\alpha_0, \kappa_0)$. -/
theorem satisfiesB0_solvabilityMap_of_paramDeriv_snd_ne_zero
    (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    (htor : IsPToric M P) (hrank : HasRank M (n - 1)) (hn : 1 ≤ n)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hns : paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) ≠ 0) :
    SatisfiesB0 (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) ↔
      SatisfiesB0 (solvabilityMap CS W) (α₀, k₀) :=
  (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero).trans
    (elim_equiv_of_paramDeriv_snd_ne_zero hfac CS K hW hQ hZ htor hrank hn hα₀ hμ₀ hk₀ hzero
      hns).1

/-- **Remark 28 (exact equivalence under $\partial_\mu f_2 \ne 0$)**: for a $\mathcal{P}$-toric
$(n, m, n - 1)$ network with a simply degenerate point of $\tilde{g}_K$ where
$\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0) \ne 0$, $\tilde{g}_K$ has an unfolded cusp
bifurcation at $(0, \kappa_0)$ iff $f_1$ satisfies Conditions B2, B4, and B5 at
$(\alpha_0, \kappa_0)$. -/
theorem thmPtoricquad_general_iff
    (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    (htor : IsPToric M P) (hrank : HasRank M (n - 1)) (hn : 1 ≤ n)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB1g : SatisfiesB1 (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀))
    (hns : paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) ≠ 0) :
    HasUnfoldedCuspAt (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) ↔
      SatisfiesB2 (solvabilityMap CS W) (α₀, k₀) ∧
        SatisfiesB4 (solvabilityMap CS W) (α₀, k₀) ∧
        SatisfiesB5 (solvabilityMap CS W) (α₀, k₀) := by
  have hB0f := (satisfiesB0_stoichRestrictedMap_iff_altEqBlockMap hfac CS K hW hQ hG hZ
    hα₀ hμ₀ hk₀ hzero).mp hB1g.satisfiesB0
  have hmain := foldcuspmain_altEqBlockMap hfac CS K hW hQ hG hZ hα₀ hμ₀ hk₀ hzero hB0f
  have hcusp := (hmain.2.2.2.2.2.2 hB1g).2.2.2.2.2.2
  have helim := elim_equiv_of_paramDeriv_snd_ne_zero hfac CS K hW hQ hZ htor hrank hn
    hα₀ hμ₀ hk₀ hzero hns
  exact hcusp.trans (and_congr helim.2.1 (and_congr helim.2.2.1 helim.2.2.2))

/-- **Remark 28 (unconditional forward implication)**: for any $\mathcal{P}$-toric $(n, m, n - 1)$
network whose single-column source-kernel block $\widehat{Q}$ has at most two distinct nonzero
entries, an unfolded cusp bifurcation of $\tilde{g}_K$ at $(0, \kappa_0)$ forces
$\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0) \ne 0$ and Conditions B2, B4, B5 for $f_1$ at
$(\alpha_0, \kappa_0)$. -/
theorem thmPtoricquad_general_forward
    (hfac : NetworkFactorsOver M P) (CS : FluxCrossSection M P dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin p) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin p) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M P W) (hQ : IsSourceKernelMatrix M P Q)
    (hG : IsAugGenInverse M P G) (hZ : IsConservationMatrix M Z)
    (htor : IsPToric M P) (hrank : HasRank M (n - 1)) (hn : 1 ≤ n)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (h2val : ∃ l : Fin dQ, ∃ a b : ℝ, ∀ i : Fin n,
      topSourceKernel Q i l = 0 ∨ topSourceKernel Q i l = a ∨ topSourceKernel Q i l = b) :
    HasUnfoldedCuspAt (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) →
      SatisfiesB2 (solvabilityMap CS W) (α₀, k₀) ∧
        SatisfiesB4 (solvabilityMap CS W) (α₀, k₀) ∧
        SatisfiesB5 (solvabilityMap CS W) (α₀, k₀) := by
  intro hcusp
  have hB1g : SatisfiesB1 (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) :=
    (isPotentialCuspPointAt_iff.mp
      (hasNondegenerateCuspAt_iff.mp (hasUnfoldedCuspAt_iff.mp hcusp).1).1).2.1
  have hns : paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) ≠ 0 := fun hsing ↦
    not_hasUnfoldedCuspAt_of_paramDeriv_snd_eq_zero_of_two_nonzero_values hfac CS K hW hQ hG hZ
      htor hrank hn hα₀ hμ₀ hk₀ hzero hsing h2val hcusp
  exact (thmPtoricquad_general_iff hfac CS K hW hQ hG hZ htor hrank hn hα₀ hμ₀ hk₀ hzero
    hB1g hns).mp hcusp

/-- **Proposition `\label{thmPtoricquad}` (nonsingular equivalence)**: for a $\mathcal{P}$-toric,
quadratic $(n, m, n - 1)$ network with the trivial partition $\mathcal{P}$, at a simply degenerate
point of $\tilde{g}_K$ with $\partial_\mu f_2(\alpha_0, \mu_0, \kappa_0) \ne 0$, $\tilde{g}_K$ has
an unfolded cusp bifurcation iff $f_1$ satisfies Conditions B2, B4, and B5 at
$(\alpha_0, \kappa_0)$. -/
theorem thmPtoricquad_iff_of_paramDeriv_snd_ne_zero {M : MassActionNetwork (Fin n) κ (Fin m) R}
    (hm : 0 < m) (hquad : IsQuadraticNetwork M)
    (CS : FluxCrossSection M (trivialReactionPartition m hm) dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin 1) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin 1) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M (trivialReactionPartition m hm) W)
    (hQ : IsSourceKernelMatrix M (trivialReactionPartition m hm) Q)
    (hG : IsAugGenInverse M (trivialReactionPartition m hm) G)
    (hZ : IsConservationMatrix M Z)
    (htor : IsPToric M (trivialReactionPartition m hm))
    (hrank : HasRank M (n - 1)) (hn : 1 ≤ n)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0)
    (hB1g : SatisfiesB1 (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀))
    (hns : paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) ≠ 0) :
    HasUnfoldedCuspAt (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) ↔
      SatisfiesB2 (solvabilityMap CS W) (α₀, k₀) ∧
        SatisfiesB4 (solvabilityMap CS W) (α₀, k₀) ∧
        SatisfiesB5 (solvabilityMap CS W) (α₀, k₀) :=
  let _ := hquad
  thmPtoricquad_general_iff (networkFactorsOver_trivial M hm) CS K hW hQ hG hZ htor hrank hn
    hα₀ hμ₀ hk₀ hzero hB1g hns

/-- **Proposition `\label{thmPtoricquad}` (unconditional forward implication)**: for a
$\mathcal{P}$-toric, quadratic $(n, m, n - 1)$ network with the trivial partition $\mathcal{P}$, an
unfolded cusp bifurcation of $\tilde{g}_K$ at $(0, \kappa_0)$ forces Conditions B2, B4, and B5 for
$f_1$ at $(\alpha_0, \kappa_0)$. -/
theorem thmPtoricquad_forward {M : MassActionNetwork (Fin n) κ (Fin m) R}
    (hm : 0 < m) (hquad : IsQuadraticNetwork M)
    (CS : FluxCrossSection M (trivialReactionPartition m hm) dα)
    {W : Matrix (Fin dW) (Fin m) ℝ} {G : Matrix (Fin n ⊕ Fin 1) (Fin m) ℝ}
    {Q : Matrix (Fin n ⊕ Fin 1) (Fin dQ) ℝ} {Z : Matrix (Fin dZ) (Fin n) ℝ} (K : Fin dZ → ℝ)
    (hW : IsSolvabilityMatrix M (trivialReactionPartition m hm) W)
    (hQ : IsSourceKernelMatrix M (trivialReactionPartition m hm) Q)
    (hG : IsAugGenInverse M (trivialReactionPartition m hm) G)
    (hZ : IsConservationMatrix M Z)
    (htor : IsPToric M (trivialReactionPartition m hm))
    (hrank : HasRank M (n - 1)) (hn : 1 ≤ n)
    {α₀ : Fin dα → ℝ} {μ₀ : Fin dQ → ℝ} {k₀ : Fin m → ℝ}
    (hα₀ : α₀ ∈ CS.domain) (hμ₀ : μ₀ ∈ PosOrthant dQ) (hk₀ : k₀ ∈ PosOrthant m)
    (hzero : altEqBlockMap CS W G Q Z K ((α₀, μ₀), k₀) = 0) :
    HasUnfoldedCuspAt (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) →
      SatisfiesB2 (solvabilityMap CS W) (α₀, k₀) ∧
        SatisfiesB4 (solvabilityMap CS W) (α₀, k₀) ∧
        SatisfiesB5 (solvabilityMap CS W) (α₀, k₀) := by
  have hdQ : dQ = 1 :=
    (pToric_dims_eq (networkFactorsOver_trivial M hm) CS hW hQ hZ htor hrank hn).1
  obtain ⟨_, h2val⟩ :=
    topSourceKernel_two_nonzero_values_of_isQuadraticNetwork hm hquad hQ hdQ ⟨0, by omega⟩
  exact thmPtoricquad_general_forward (networkFactorsOver_trivial M hm) CS K hW hQ hG hZ htor
    hrank hn hα₀ hμ₀ hk₀ hzero ⟨⟨0, by omega⟩, h2val⟩

end NonsingularAndThmPToricQuad

/-! ## Part 4: Overdeterminacy Obstruction on $\tilde{g}_K$ and Corollary `\label{propnnn1}` -/

section OverdeterminacyAndPropNNN1

private lemma stoichRestrictedMap_overdetermined_B2_not_B4 {n m p : ℕ} {κ R : Type*}
    {M : MassActionNetwork (Fin n) κ (Fin m) R} {P : ReactionPartition m p}
    (hfac : NetworkFactorsOver M P) (hover : IsPOverdetermined M P)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) (k₀ : Fin m → ℝ)
    (heq : massActionMap M (x₀, k₀) = 0)
    (hB0 : SatisfiesB0 (stoichRestrictedMap M x₀) (0, k₀)) :
    SatisfiesB2 (stoichRestrictedMap M x₀) (0, k₀) ∧
      ¬ SatisfiesB4 (stoichRestrictedMap M x₀) (0, k₀) := by
  set Jg := (stateJac (massActionMap M) (x₀, k₀)).toLinearMap
  set Γ := M.stoichiometricMatrixRing ℝ
  set c₀ := k₀ * vecMatPow x₀ (exponentMatrixReal M)
  have hc₀ : Γ *ᵥ c₀ = 0 := (massActionMap_eq_mulVec M x₀ k₀).symm.trans heq
  let K : Submodule ℝ (Fin n ⊕ Fin p → ℝ) := LinearMap.ker (augSourceMatrix M P).mulVecLin
  have hKdim : Module.finrank ℝ K = n - sourceRank M P := by
    have hrn : (augSourceMatrix M P).rank + Module.finrank ℝ K = n + p := by
      change Module.finrank ℝ (LinearMap.range (augSourceMatrix M P).mulVecLin) + _ = _
      rw [(augSourceMatrix M P).mulVecLin.finrank_range_add_finrank_ker,
        Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    rw [← sourceRank_add_eq M P] at hrn; exact Nat.eq_sub_of_add_eq (by omega)
  let π : (Fin n ⊕ Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v ↦ v ∘ Sum.inl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hπ_inj : Function.Injective (π.domRestrict K) := by
    rw [injective_iff_map_eq_zero]; intro ⟨v, hv⟩ hzero
    have hv0 : v ∘ Sum.inl = 0 := hzero
    have hmul : augSourceMatrix M P *ᵥ v = 0 := hv
    rw [augSourceMatrix_mulVec M P v, hv0, Matrix.mulVec_zero, zero_add] at hmul
    have hvinr : v ∘ Sum.inr = 0 := P.partMatrix_mulVec_injective (by simpa using hmul)
    ext (i | j); exacts [congrFun hv0 i, congrFun hvinr j]
  let D : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Matrix.diagonal x₀).mulVecLin
  have hD_inj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]; intro q hq; ext i
    have hqi : (Matrix.diagonal x₀ *ᵥ q) i = 0 := congrFun hq i
    rw [Matrix.mulVec_diagonal] at hqi
    exact (mul_eq_zero.mp hqi).resolve_left (posOrthant_ne_zero hx₀ i)
  let S : Submodule ℝ (Fin n → ℝ) := (K.map π).map D
  have hSdim : Module.finrank ℝ S = n - sourceRank M P := by
    have h1 : Module.finrank ℝ (K.map π) = Module.finrank ℝ K := by
      have hrange : LinearMap.range (π.domRestrict K) = K.map π := by ext y; simp
      rw [← hrange]; exact (LinearEquiv.ofInjective _ hπ_inj).finrank_eq.symm
    have h2 : Module.finrank ℝ S = Module.finrank ℝ (K.map π) := by
      have hrange : LinearMap.range (D.domRestrict (K.map π)) = S := by ext y; simp [S]
      rw [← hrange]
      exact (LinearEquiv.ofInjective _ fun a b hab ↦ Subtype.ext (hD_inj hab)).finrank_eq.symm
    rw [h2, h1, hKdim]
  have hS_le_ker : S ≤ LinearMap.ker Jg := by
    rintro y ⟨q, ⟨v, hvK, rfl⟩, hDq⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, stateJac_massActionMap M hx₀ k₀ y]
    have hdiv : y / x₀ = π v := funext fun i ↦ by
      have hi : (Matrix.diagonal x₀ *ᵥ π v) i = y i := congrFun hDq i
      rw [Matrix.mulVec_diagonal] at hi
      rw [Pi.div_apply, ← hi, mul_div_cancel_left₀ _ (posOrthant_ne_zero hx₀ i)]
    have hAv : exponentMatrixReal M *ᵥ (π v) = P.partMatrix *ᵥ (-(v ∘ Sum.inr)) := by
      have hv0 : augSourceMatrix M P *ᵥ v = 0 := hvK
      rw [augSourceMatrix_mulVec M P v] at hv0
      change exponentMatrixReal M *ᵥ (π v) + P.partMatrix *ᵥ (v ∘ Sum.inr) = 0 at hv0
      rw [Matrix.mulVec_neg, eq_neg_iff_add_eq_zero]; exact hv0
    rw [hdiv, hAv, mul_comm c₀]; exact hfac.mulVec_partMatrix_mul_eq_zero (-(v ∘ Sum.inr)) hc₀
  have hfin1 : Module.finrank ℝ ↥(LinearMap.ker Jg ⊓ M.stoichiometricSubspace ℝ) = 1 :=
    (satisfiesB0_stoichRestrictedMap_iff M x₀ k₀).mp hB0
  have hsup_top : LinearMap.ker Jg ⊔ M.stoichiometricSubspace ℝ = ⊤ := by
    rcases rank_jacobian_dichotomy_of_finrank_ker_inf_eq_one M x₀ k₀ hfin1 with
        ⟨hrk_top, -⟩ | ⟨-, htop⟩
    · exfalso
      have hrk_eq : (LinearMap.toMatrix' Jg).rank = Module.finrank ℝ (LinearMap.range Jg) := by
        rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      have hrn := Jg.finrank_range_add_finrank_ker
      rw [← hrk_eq, hrk_top, Module.finrank_fin_fun] at hrn
      have hle_ker : n - sourceRank M P ≤ Module.finrank ℝ (LinearMap.ker Jg) :=
        hSdim ▸ Submodule.finrank_mono hS_le_ker
      have hsr := sourceRank_le_species M P
      have hover' : sourceRank M P < M.stoichiometricRank ℝ := (isPOverdetermined_iff M P).mp hover
      omega
    · exact htop
  have hrange_all : ∀ z : Fin n → ℝ,
      Jg z ∈ LinearMap.range (Jg.comp Γ.mulVecLin) := fun z ↦ by
    have hz : z ∈ LinearMap.ker Jg ⊔ M.stoichiometricSubspace ℝ := hsup_top ▸ trivial
    obtain ⟨k, hk, g, hg, rfl⟩ := Submodule.mem_sup.mp hz
    rw [M.stoichiometricSubspace_eq_range_mulVecLin] at hg
    obtain ⟨s, rfl⟩ := hg
    refine ⟨s, ?_⟩
    rw [map_add, LinearMap.mem_ker.mp hk, zero_add]; rfl
  have hinf_pos : 0 < Module.finrank ℝ ↥(S ⊓ M.stoichiometricSubspace ℝ) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S (M.stoichiometricSubspace ℝ)
    have hsup : Module.finrank ℝ ↥(S ⊔ M.stoichiometricSubspace ℝ) ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_mono
        (le_top (a := (S ⊔ M.stoichiometricSubspace ℝ : Submodule ℝ (Fin n → ℝ))))
    have hsr := sourceRank_le_species M P
    have hover' : sourceRank M P < M.stoichiometricRank ℝ := (isPOverdetermined_iff M P).mp hover
    rw [hSdim, ← MassActionNetwork.stoichiometricRank_def] at hsum; omega
  have hne : S ⊓ M.stoichiometricSubspace ℝ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨qHat, hqHat_mem, hqHat_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rcases hqHat_mem with ⟨⟨q_s, ⟨v, hvK, rfl⟩, hDq⟩, hqHat_im⟩
  let v₀ : Fin n → ℝ := v ∘ Sum.inl
  let t₀ : Fin p → ℝ := v ∘ Sum.inr
  have hqHat_eq : qHat = x₀ * v₀ := funext fun i ↦ by
    have hi : (Matrix.diagonal x₀ *ᵥ π v) i = qHat i := congrFun hDq i
    rw [Matrix.mulVec_diagonal] at hi; exact hi.symm
  have hqHat_div : qHat / x₀ = v₀ := funext fun i ↦ by
    simp [hqHat_eq, mul_div_cancel_left₀ _ (posOrthant_ne_zero hx₀ i)]
  have hAv₀ : exponentMatrixReal M *ᵥ v₀ = P.partMatrix *ᵥ (-t₀) := by
    have hv0 : augSourceMatrix M P *ᵥ v = 0 := hvK
    rw [augSourceMatrix_mulVec M P v] at hv0
    change exponentMatrixReal M *ᵥ v₀ + P.partMatrix *ᵥ t₀ = 0 at hv0
    rw [Matrix.mulVec_neg, eq_neg_iff_add_eq_zero]; exact hv0
  let qRes : M.stoichiometricSubspace ℝ := ⟨qHat, hqHat_im⟩
  have hqRes_ne : qRes ≠ 0 := fun h0 ↦ hqHat_ne (congrArg Subtype.val h0)
  have hqRes_ker : qRes ∈ LinearMap.ker (stateJac (stoichRestrictedMap M x₀) (0, k₀)).toLinearMap :=
    (mem_ker_stateJac_stoichRestrictedMap_iff M x₀ k₀ qRes).mpr
      (hS_le_ker ⟨_, ⟨v, hvK, rfl⟩, hDq⟩)
  let a₁ := exponentMatrixReal M *ᵥ v₀
  let a₂ := exponentMatrixReal M *ᵥ (v₀ ^ 2)
  let a₃ := exponentMatrixReal M *ᵥ (v₀ ^ 3)
  have ha₁_sq : c₀ * (a₁ ^ 2) = (P.partMatrix *ᵥ ((-t₀) * (-t₀))) * c₀ := by
    dsimp only [a₁]; rw [hAv₀, sq, P.partMatrix_mulVec_mul_partMatrix_mulVec, mul_comm c₀]
  have ha₁_cube : c₀ * (a₁ ^ 3) = (P.partMatrix *ᵥ ((-t₀) * ((-t₀) * (-t₀)))) * c₀ := by
    dsimp only [a₁]; rw [hAv₀, pow_succ', sq, P.partMatrix_mulVec_mul_partMatrix_mulVec,
      P.partMatrix_mulVec_mul_partMatrix_mulVec, mul_comm c₀]
  have hmul_div : ∀ w : Fin n → ℝ, (-(x₀ * w)) / x₀ = -w := fun w ↦ funext fun i ↦ by
    simp [neg_div, mul_div_cancel_left₀ _ (posOrthant_ne_zero hx₀ i)]
  let h₀ : Fin n → ℝ := -(x₀ * (v₀ ^ 2))
  have hh₀_eq : Jg h₀ = quadForm (massActionMap M) (x₀, k₀) qHat qHat := by
    change stateJac (massActionMap M) (x₀, k₀) h₀ = _
    rw [stateJac_massActionMap M hx₀ k₀ h₀, quadForm_massActionMap_diag M hx₀ k₀ qHat,
      hmul_div, Matrix.mulVec_neg, mul_neg, Matrix.mulVec_neg, hqHat_div]
    change -(Γ *ᵥ (c₀ * a₂)) = Γ *ᵥ (c₀ * (a₁ ^ 2 - a₂))
    rw [mul_sub, Matrix.mulVec_sub, ha₁_sq, hfac.mulVec_partMatrix_mul_eq_zero _ hc₀, zero_sub]
  have hh₀_sup : h₀ ∈ LinearMap.ker Jg ⊔ M.stoichiometricSubspace ℝ := hsup_top ▸ trivial
  obtain ⟨k_h, hk_h, hHat_val, hhHat_im, hh_decomp⟩ := Submodule.mem_sup.mp hh₀_sup
  let hHat : M.stoichiometricSubspace ℝ := ⟨hHat_val, hhHat_im⟩
  have hhHat_eq : stateJac (stoichRestrictedMap M x₀) (0, k₀) hHat =
      quadForm (stoichRestrictedMap M x₀) (0, k₀) qRes qRes := by
    apply Subtype.ext
    rw [coe_stateJac_stoichRestrictedMap, coe_quadForm_stoichRestrictedMap]
    change Jg hHat_val = quadForm (massActionMap M) (x₀, k₀) qHat qHat
    have hsub_h : hHat_val = h₀ - k_h := eq_sub_of_add_eq' hh_decomp
    rw [hsub_h, map_sub, LinearMap.mem_ker.mp hk_h, sub_zero, hh₀_eq]
  have hB2 : SatisfiesB2 (stoichRestrictedMap M x₀) (0, k₀) :=
    (satisfiesB2_iff_of_ne_zero hB0 hqRes_ker hqRes_ne).mpr ⟨hHat, hhHat_eq⟩
  refine ⟨hB2, fun hB4 ↦ (satisfiesB4_iff_of_ne_zero hB0 hB2 hqRes_ker hqRes_ne hhHat_eq).mp hB4 ?_⟩
  rw [mem_range_stateJac_stoichRestrictedMap_iff]
  have hdiff_coe : ((cubicForm (stoichRestrictedMap M x₀) (0, k₀) qRes qRes qRes -
        3 • quadForm (stoichRestrictedMap M x₀) (0, k₀) qRes hHat :
          M.stoichiometricSubspace ℝ) : Fin n → ℝ) =
      Jg (-(x₀ * (v₀ ^ 3)) + (3 : ℝ) • (-(v₀ * k_h))) := by
    change ((cubicForm (stoichRestrictedMap M x₀) (0, k₀) qRes qRes qRes :
        M.stoichiometricSubspace ℝ) : Fin n → ℝ) -
      (3 : ℕ) • ((quadForm (stoichRestrictedMap M x₀) (0, k₀) qRes hHat :
        M.stoichiometricSubspace ℝ) : Fin n → ℝ) = _
    rw [coe_cubicForm_stoichRestrictedMap, coe_quadForm_stoichRestrictedMap,
      ← Nat.cast_smul_eq_nsmul ℝ 3, Nat.cast_ofNat]
    have hsub_h : hHat_val = h₀ - k_h := eq_sub_of_add_eq' hh_decomp
    have hq_sub : quadForm (massActionMap M) (x₀, k₀) qHat hHat_val =
        quadForm (massActionMap M) (x₀, k₀) qHat h₀ -
          quadForm (massActionMap M) (x₀, k₀) qHat k_h := by
      rw [hsub_h]
      exact quadForm_sub_right (massActionMap M) (x₀, k₀) qHat h₀ k_h
    have hw₀ : cubicForm (massActionMap M) (x₀, k₀) qHat qHat qHat -
        (3 : ℝ) • quadForm (massActionMap M) (x₀, k₀) qHat h₀ = Jg (-(x₀ * (v₀ ^ 3))) := by
      change _ = stateJac (massActionMap M) (x₀, k₀) (-(x₀ * (v₀ ^ 3)))
      rw [stateJac_massActionMap M hx₀ k₀, hmul_div, Matrix.mulVec_neg, mul_neg, Matrix.mulVec_neg,
        cubicForm_massActionMap_diag M hx₀ k₀ qHat, quadForm_massActionMap M hx₀ k₀ qHat h₀,
        hqHat_div, hmul_div, Matrix.mulVec_neg,
        show exponentMatrixReal M *ᵥ (v₀ * -(v₀ ^ 2)) = -(exponentMatrixReal M *ᵥ (v₀ ^ 3)) by
          rw [show v₀ * -(v₀ ^ 2) = -(v₀ ^ 3) by ring, Matrix.mulVec_neg]]
      change Γ *ᵥ (c₀ * (a₁ ^ 3 - 3 • (a₁ * a₂) + 2 • a₃)) -
          (3 : ℝ) • (Γ *ᵥ (c₀ * (a₁ * (-a₂) - -a₃))) = -(Γ *ᵥ (c₀ * a₃))
      rw [← Matrix.mulVec_smul Γ (3 : ℝ), ← Matrix.mulVec_sub,
        show c₀ * (a₁ ^ 3 - 3 • (a₁ * a₂) + 2 • a₃) - (3 : ℝ) • (c₀ * (a₁ * (-a₂) - -a₃)) =
          c₀ * (a₁ ^ 3 - a₃) by ext l; simp [nsmul_eq_mul]; ring,
        mul_sub, Matrix.mulVec_sub, ha₁_cube, hfac.mulVec_partMatrix_mul_eq_zero _ hc₀, zero_sub]
    have hqk : quadForm (massActionMap M) (x₀, k₀) qHat k_h = Jg (-(v₀ * k_h)) := by
      rw [quadForm_massActionMap M hx₀ k₀ qHat k_h, hqHat_div]
      have hJk : Γ *ᵥ (c₀ * (exponentMatrixReal M *ᵥ (k_h / x₀))) = 0 := by
        have h' : stateJac (massActionMap M) (x₀, k₀) k_h = 0 := hk_h
        rwa [stateJac_massActionMap M hx₀ k₀ k_h] at h'
      have ht0_k : Γ *ᵥ (c₀ * (a₁ * (exponentMatrixReal M *ᵥ (k_h / x₀)))) = 0 := by
        dsimp only [a₁]; rw [hAv₀]
        have heq_mul : c₀ * ((P.partMatrix *ᵥ (-t₀)) * (exponentMatrixReal M *ᵥ (k_h / x₀))) =
            (P.partMatrix *ᵥ (-t₀)) * (c₀ * (exponentMatrixReal M *ᵥ (k_h / x₀))) := by
          ext j; simp; ring
        rw [heq_mul]
        exact hfac.mulVec_partMatrix_mul_eq_zero (-t₀) hJk
      have hvk_div : (-(v₀ * k_h)) / x₀ = -(v₀ * (k_h / x₀)) := funext fun i ↦ by
        simp [neg_div, mul_div_assoc]
      change Γ *ᵥ (c₀ * (a₁ * (exponentMatrixReal M *ᵥ (k_h / x₀)) -
          exponentMatrixReal M *ᵥ (v₀ * (k_h / x₀)))) =
        stateJac (massActionMap M) (x₀, k₀) (-(v₀ * k_h))
      rw [mul_sub, Matrix.mulVec_sub, ht0_k, zero_sub,
        stateJac_massActionMap M hx₀ k₀ (-(v₀ * k_h)), hvk_div, Matrix.mulVec_neg, mul_neg,
        Matrix.mulVec_neg]
    change cubicForm (massActionMap M) (x₀, k₀) qHat qHat qHat -
        (3 : ℝ) • quadForm (massActionMap M) (x₀, k₀) qHat hHat_val = _
    rw [hq_sub, smul_sub, sub_sub_eq_add_sub, add_sub_right_comm, hw₀, hqk, map_add, map_smul]
  rw [hdiff_coe]
  exact hrange_all _

/-- Algebraic obstruction for $\mathcal{P}$-overdetermined networks on the stoichiometrically
restricted vector field $\tilde{g}_K$: any network factoring over $\mathcal{P}$ with
$s_{\mathcal{P}} < r$ forbids both nondegenerate fold bifurcations and nondegenerate cusp
bifurcations of `stoichRestrictedMap M x₀` at `(0, k₀)` for every $x_0 \in \mathbb{R}^n_+$. -/
theorem not_hasNondegenerateFold_and_cusp_stoichRestrictedMap_of_isPOverdetermined
    {n m p : ℕ} {κ R : Type*} {M : MassActionNetwork (Fin n) κ (Fin m) R}
    {P : ReactionPartition m p} (hfac : NetworkFactorsOver M P) (hover : IsPOverdetermined M P)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) (k₀ : Fin m → ℝ) :
    ¬ HasNondegenerateFoldAt (stoichRestrictedMap M x₀) (0, k₀) ∧
      ¬ HasNondegenerateCuspAt (stoichRestrictedMap M x₀) (0, k₀) := by
  refine ⟨fun hfold ↦ ?_, fun hcusp ↦ ?_⟩
  · rcases hasNondegenerateFoldAt_iff.mp hfold with ⟨heq0, hB1, hnotB2⟩
    have heq : massActionMap M (x₀, k₀) = 0 := by
      ext i; simpa [coe_stoichRestrictedMap] using congrFun (congrArg Subtype.val heq0) i
    exact hnotB2 (stoichRestrictedMap_overdetermined_B2_not_B4 hfac hover hx₀ k₀ heq
      hB1.satisfiesB0).1
  · rcases hasNondegenerateCuspAt_iff.mp hcusp with ⟨hpc, hB4⟩
    rcases isPotentialCuspPointAt_iff.mp hpc with ⟨heq0, hB1, _⟩
    have heq : massActionMap M (x₀, k₀) = 0 := by
      ext i; simpa [coe_stoichRestrictedMap] using congrFun (congrArg Subtype.val heq0) i
    exact (stoichRestrictedMap_overdetermined_B2_not_B4 hfac hover hx₀ k₀ heq
      hB1.satisfiesB0).2 hB4

/-- For the trivial $1$-block partition $\mathcal{P}$, $\mathcal{P}$-independence of the sources
($s_{\mathcal{P}} + 1 = m$) is equivalent to affine independence of the source complex vectors in
$\mathbb{R}^n$. -/
theorem isPIndependentSources_trivial_iff_affineIndependent
    {n m : ℕ} {κ R : Type*} (M : MassActionNetwork (Fin n) κ (Fin m) R) (hm : 0 < m) :
    IsPIndependentSources M (trivialReactionPartition m hm) ↔
      AffineIndependent ℝ (fun j : Fin m ↦ fun i : Fin n ↦ exponentMatrixReal M j i) := by
  let P := trivialReactionPartition m hm
  have hpart : ∀ j : Fin m, P.partMatrix j 0 = 1 := fun j ↦ by simp [P]
  let rows : Fin m → (Fin n ⊕ Fin 1 → ℝ) := fun j r ↦ augSourceMatrix M P j r
  have hcol_eq : (augSourceMatrix M P)ᵀ.col = rows := by
    ext j r; simp [rows, Matrix.col_apply]
  have hrows_inl : ∀ j : Fin m, ∀ i : Fin n, rows j (Sum.inl i) = exponentMatrixReal M j i :=
    fun j i ↦ by simp [rows, augSourceMatrix_def]
  have hrows_inr : ∀ j : Fin m, rows j (Sum.inr 0) = 1 := fun j ↦ by
    simpa [rows, augSourceMatrix_def] using hpart j
  have hli_iff : LinearIndependent ℝ rows ↔
      ∀ w : Fin m → ℝ, ∑ j : Fin m, w j = 0 →
        ∑ j : Fin m, w j • (fun i : Fin n ↦ exponentMatrixReal M j i) = 0 → ∀ j, w j = 0 := by
    rw [Fintype.linearIndependent_iff]
    refine forall_congr' fun w ↦ ?_
    have hsum_iff : ∑ j : Fin m, w j • rows j = 0 ↔
        ∑ j : Fin m, w j = 0 ∧
          ∑ j : Fin m, w j • (fun i : Fin n ↦ exponentMatrixReal M j i) = 0 := by
      constructor
      · intro h
        refine ⟨?_, funext fun i ↦ ?_⟩
        · have hr := congrFun h (Sum.inr 0)
          simpa [Finset.sum_apply, Pi.smul_apply, hrows_inr] using hr
        · have hl := congrFun h (Sum.inl i)
          simpa [Finset.sum_apply, Pi.smul_apply, hrows_inl] using hl
      · rintro ⟨hw0, hvec0⟩
        ext (i | k)
        · have hi := congrFun hvec0 i
          simpa [Finset.sum_apply, Pi.smul_apply, hrows_inl] using hi
        · rw [Fin.eq_zero k]
          simpa [Finset.sum_apply, Pi.smul_apply, hrows_inr] using hw0
    rw [hsum_iff, and_imp]
  have hrank_iff : (augSourceMatrix M P)ᵀ.rank = m ↔
      Function.Injective (augSourceMatrix M P)ᵀ.mulVec := by
    have h := (augSourceMatrix M P)ᵀ.rank_eq_card_iff_mulVec_injective
    rwa [Fintype.card_fin] at h
  rw [isPIndependentSources_iff, sourceRank_add_eq, ← Matrix.rank_transpose, hrank_iff,
    Matrix.mulVec_injective_iff, hcol_eq, hli_iff, affineIndependent_iff]
  constructor
  · intro h s w hs0 hsw j hj
    let w' : Fin m → ℝ := fun r ↦ if r ∈ s then w r else 0
    have hw'0 : ∑ r : Fin m, w' r = 0 := by
      simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hs0
    have hw'v : ∑ r : Fin m, w' r • (fun i : Fin n ↦ exponentMatrixReal M r i) = 0 := by
      have hite : ∀ r : Fin m, w' r • (fun i : Fin n ↦ exponentMatrixReal M r i) =
          if r ∈ s then w r • (fun i : Fin n ↦ exponentMatrixReal M r i) else 0 := fun r ↦ by
        dsimp only [w']; split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]; exact hsw
    simpa [w', hj] using h w' hw'0 hw'v j
  · intro h w hw0 hwv j
    exact h Finset.univ w hw0 hwv j (Finset.mem_univ j)

/-- Negated form of `isPIndependentSources_trivial_iff_affineIndependent`: failure of
$\mathcal{P}$-independence for the trivial partition is equivalent to affine dependence of the
source complex vectors. -/
theorem not_isPIndependentSources_trivial_iff_not_affineIndependent
    {n m : ℕ} {κ R : Type*} (M : MassActionNetwork (Fin n) κ (Fin m) R) (hm : 0 < m) :
    ¬ IsPIndependentSources M (trivialReactionPartition m hm) ↔
      ¬ AffineIndependent ℝ (fun j : Fin m ↦ fun i : Fin n ↦ exponentMatrixReal M j i) :=
  not_congr (isPIndependentSources_trivial_iff_affineIndependent M hm)

/-- **Corollary `\label{propnnn1}`(i)**: quadratic $(n, n, n - 1)$ mass-action networks forbid
unfolded cusp bifurcations on every stoichiometric compatibility class. -/
theorem propnnn1_i {n m : ℕ} {κ R : Type*} {M : MassActionNetwork (Fin n) κ (Fin m) R}
    (hquad : IsQuadraticNetwork M) (hm_eq : m = n) (hrank : HasRank M (n - 1))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    ¬ HasUnfoldedCuspAt (stoichRestrictedMap M x₀) (0, k₀) := by
  by_cases hm1 : m ≤ 1
  · exact not_hasUnfoldedCuspAt_of_le_one hm1
  · have hm : 0 < m := by omega
    have hn : 1 ≤ n := by omega
    let P := trivialReactionPartition m hm
    have hfac := networkFactorsOver_trivial M hm
    intro hcusp
    by_cases hover : IsPOverdetermined M P
    · exact (not_hasNondegenerateFold_and_cusp_stoichRestrictedMap_of_isPOverdetermined hfac
        hover hx₀ k₀).2 (hasUnfoldedCuspAt_iff.mp hcusp).1
    · have hsr_ge : M.stoichiometricRank ℝ ≤ sourceRank M P :=
        not_lt.mp ((isPOverdetermined_iff M P).not.mp hover)
      have hsr_le : sourceRank M P + 1 ≤ m := sourceRank_add_le_reactions M P
      have hr : M.stoichiometricRank ℝ = n - 1 := (hasRank_def M (n - 1)) ▸ hrank
      have htor : IsPToric M P := (isPToric_iff M P).mpr (by omega)
      have heq0 : stoichRestrictedMap M x₀ (0, k₀) = 0 :=
        (isPotentialCuspPointAt_iff.mp
          (hasNondegenerateCuspAt_iff.mp (hasUnfoldedCuspAt_iff.mp hcusp).1).1).1
      have heq : massActionMap M (x₀, k₀) = 0 := by
        ext i; simpa [coe_stoichRestrictedMap] using congrFun (congrArg Subtype.val heq0) i
      have hB1g : SatisfiesB1 (stoichRestrictedMap M x₀) (0, k₀) :=
        (isPotentialCuspPointAt_iff.mp
          (hasNondegenerateCuspAt_iff.mp (hasUnfoldedCuspAt_iff.mp hcusp).1).1).2.1
      obtain ⟨CS, -⟩ :=
        exists_fluxCrossSection hfac ⟨_, equilibriumFlux_mem_posFluxCone hx₀ hk₀ heq⟩
      obtain ⟨W, hW⟩ := exists_isSolvabilityMatrix M P
      obtain ⟨G, hG⟩ := exists_isAugGenInverse M P
      obtain ⟨Q, hQ⟩ := exists_isSourceKernelMatrix M P
      obtain ⟨Z, hZ⟩ := exists_isConservationMatrix M
      let K := Z *ᵥ x₀
      have hx₀_sc : x₀ ∈ posStoichClass Z K := (mem_posStoichClass_iff Z K x₀).mpr ⟨hx₀, rfl⟩
      obtain ⟨⟨hα₀, hμ₀⟩, hzero, hx₀_eq⟩ :=
        equilibriumParamInv_rightInv hfac CS K hW hQ hG hk₀ hx₀_sc heq
      set α₀ := (equilibriumParamInv CS G Q k₀ x₀).1
      set μ₀ := (equilibriumParamInv CS G Q k₀ x₀).2
      have hcusp' : HasUnfoldedCuspAt
          (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) := by
        simpa [α₀, μ₀, hx₀_eq] using hcusp
      have hB1g' : SatisfiesB1
          (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) := by
        simpa [α₀, μ₀, hx₀_eq] using hB1g
      have hns : paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) ≠ 0 := fun hsing ↦ by
        have hdQ : n - sourceRank M P = 1 := by have := (isPToric_iff M P).mp htor; omega
        obtain ⟨_, h2val⟩ := topSourceKernel_two_nonzero_values_of_isQuadraticNetwork hm hquad hQ
          hdQ ⟨0, by omega⟩
        exact not_hasUnfoldedCuspAt_of_paramDeriv_snd_eq_zero_of_two_nonzero_values hfac CS K
          hW hQ hG hZ htor hrank hn hα₀ hμ₀ hk₀ hzero hsing ⟨⟨0, by omega⟩, h2val⟩ hcusp'
      have hB0_solv : SatisfiesB0 (solvabilityMap CS W) (α₀, k₀) :=
        (satisfiesB0_solvabilityMap_of_paramDeriv_snd_ne_zero hfac CS K hW hQ hG hZ htor hrank
          hn hα₀ hμ₀ hk₀ hzero hns).mp hB1g'.satisfiesB0
      have hdα : m - M.stoichiometricRank ℝ - 1 = 0 := by omega
      rw [satisfiesB0_iff] at hB0_solv
      have hbot : LinearMap.ker (stateJac (solvabilityMap CS W) (α₀, k₀)).toLinearMap = ⊥ := by
        rw [eq_bot_iff]; intro v _; ext i; exact absurd i.isLt (by omega)
      rw [hbot, finrank_bot] at hB0_solv
      norm_num at hB0_solv

/-- **Corollary `\label{propnnn1}`(ii)** ($\mathcal{P}$-dependence form): quadratic
$(n, n + 1, n - 1)$ mass-action networks whose sources are not $\mathcal{P}$-independent for the
trivial partition forbid unfolded cusp bifurcations on every stoichiometric compatibility class. -/
theorem propnnn1_ii {n m : ℕ} {κ R : Type*} {M : MassActionNetwork (Fin n) κ (Fin m) R}
    (hquad : IsQuadraticNetwork M) (hm_eq : m = n + 1) (hrank : HasRank M (n - 1))
    (hdep : ¬ IsPIndependentSources M (trivialReactionPartition m (by omega)))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    ¬ HasUnfoldedCuspAt (stoichRestrictedMap M x₀) (0, k₀) := by
  by_cases hm1 : m ≤ 1
  · exact not_hasUnfoldedCuspAt_of_le_one hm1
  · have hm : 0 < m := by omega
    have hn : 1 ≤ n := by omega
    let P := trivialReactionPartition m hm
    have hfac := networkFactorsOver_trivial M hm
    intro hcusp
    by_cases hover : IsPOverdetermined M P
    · exact (not_hasNondegenerateFold_and_cusp_stoichRestrictedMap_of_isPOverdetermined hfac
        hover hx₀ k₀).2 (hasUnfoldedCuspAt_iff.mp hcusp).1
    · have hsr_ge : M.stoichiometricRank ℝ ≤ sourceRank M P :=
        not_lt.mp ((isPOverdetermined_iff M P).not.mp hover)
      have hsr_le : sourceRank M P + 1 ≤ m := sourceRank_add_le_reactions M P
      have hsr_ne : sourceRank M P + 1 ≠ m := fun heq ↦
        hdep (isPIndependentSources_iff.mpr heq)
      have hr : M.stoichiometricRank ℝ = n - 1 := (hasRank_def M (n - 1)) ▸ hrank
      have htor : IsPToric M P := (isPToric_iff M P).mpr (by omega)
      have heq0 : stoichRestrictedMap M x₀ (0, k₀) = 0 :=
        (isPotentialCuspPointAt_iff.mp
          (hasNondegenerateCuspAt_iff.mp (hasUnfoldedCuspAt_iff.mp hcusp).1).1).1
      have heq : massActionMap M (x₀, k₀) = 0 := by
        ext i; simpa [coe_stoichRestrictedMap] using congrFun (congrArg Subtype.val heq0) i
      have hB1g : SatisfiesB1 (stoichRestrictedMap M x₀) (0, k₀) :=
        (isPotentialCuspPointAt_iff.mp
          (hasNondegenerateCuspAt_iff.mp (hasUnfoldedCuspAt_iff.mp hcusp).1).1).2.1
      obtain ⟨CS, -⟩ :=
        exists_fluxCrossSection hfac ⟨_, equilibriumFlux_mem_posFluxCone hx₀ hk₀ heq⟩
      obtain ⟨W, hW⟩ := exists_isSolvabilityMatrix M P
      obtain ⟨G, hG⟩ := exists_isAugGenInverse M P
      obtain ⟨Q, hQ⟩ := exists_isSourceKernelMatrix M P
      obtain ⟨Z, hZ⟩ := exists_isConservationMatrix M
      let K := Z *ᵥ x₀
      have hx₀_sc : x₀ ∈ posStoichClass Z K := (mem_posStoichClass_iff Z K x₀).mpr ⟨hx₀, rfl⟩
      obtain ⟨⟨hα₀, hμ₀⟩, hzero, hx₀_eq⟩ :=
        equilibriumParamInv_rightInv hfac CS K hW hQ hG hk₀ hx₀_sc heq
      set α₀ := (equilibriumParamInv CS G Q k₀ x₀).1
      set μ₀ := (equilibriumParamInv CS G Q k₀ x₀).2
      have hcusp' : HasUnfoldedCuspAt
          (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) := by
        simpa [α₀, μ₀, hx₀_eq] using hcusp
      have hB1g' : SatisfiesB1
          (stoichRestrictedMap M (equilibriumParam CS G Q (α₀, μ₀) k₀)) (0, k₀) := by
        simpa [α₀, μ₀, hx₀_eq] using hB1g
      have hns : paramDerivSnd CS W G Q Z K ((α₀, μ₀), k₀) ≠ 0 := fun hsing ↦ by
        have hdQ : n - sourceRank M P = 1 := by have := (isPToric_iff M P).mp htor; omega
        obtain ⟨_, h2val⟩ := topSourceKernel_two_nonzero_values_of_isQuadraticNetwork hm hquad hQ
          hdQ ⟨0, by omega⟩
        exact not_hasUnfoldedCuspAt_of_paramDeriv_snd_eq_zero_of_two_nonzero_values hfac CS K
          hW hQ hG hZ htor hrank hn hα₀ hμ₀ hk₀ hzero hsing ⟨⟨0, by omega⟩, h2val⟩ hcusp'
      have hB0_solv : SatisfiesB0 (solvabilityMap CS W) (α₀, k₀) :=
        (satisfiesB0_solvabilityMap_of_paramDeriv_snd_ne_zero hfac CS K hW hQ hG hZ htor hrank
          hn hα₀ hμ₀ hk₀ hzero hns).mp hB1g'.satisfiesB0
      have hsolv_245 := (thmPtoricquad_forward hm hquad CS K hW hQ hG hZ htor hrank hn hα₀ hμ₀ hk₀
        hzero hcusp')
      let Θ : (Fin m → ℝ) → (Fin (m - 1 - sourceRank M P) → ℝ) := fun k ↦ vecMatPow k W
      let f_hat : (Fin (m - M.stoichiometricRank ℝ - 1) → ℝ) ×
          (Fin (m - 1 - sourceRank M P) → ℝ) → (Fin (m - 1 - sourceRank M P) → ℝ) :=
        fun q ↦ vecMatPow (CS.toFun q.1) W - q.2
      have heq_rep : ∀ᶠ p in 𝓝 (α₀, k₀), solvabilityMap CS W p = f_hat (p.1, Θ p.2) :=
        Filter.Eventually.of_forall fun p ↦ solvabilityMap_def CS W p
      have hf_hat_cd : ContDiffAt ℝ 2 f_hat (α₀, Θ k₀) := by
        have hvec : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun x : Fin m → ℝ ↦ vecMatPow x W) (CS.toFun α₀) :=
          contDiffAt_vecMatPow W (CS.toFun_mem_posOrthant hα₀)
        have hcs : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun q : (Fin (m - M.stoichiometricRank ℝ - 1) → ℝ) ×
                (Fin (m - 1 - sourceRank M P) → ℝ) ↦ CS.toFun q.1) (α₀, Θ k₀) :=
          (CS.contDiff_toFun.comp contDiff_fst).contDiffAt
        exact ((hvec.comp (α₀, Θ k₀) hcs).sub contDiffAt_snd).of_le
          (by norm_cast : ((2 : ℕ∞ω) ≤ (⊤ : ℕ∞)))
      have hΘ_cd : ContDiffAt ℝ 1 Θ k₀ :=
        (contDiffAt_vecMatPow W hk₀).of_le (by norm_cast : ((1 : ℕ∞ω) ≤ (⊤ : ℕ∞)))
      have hΘ_surj := surjective_fderiv_vecMatPow_of_isSolvabilityMatrix hW hk₀
      have hcodim : Module.finrank ℝ
          ((Fin (m - 1 - sourceRank M P) → ℝ) ⧸
            LinearMap.range (stateJac (solvabilityMap CS W) (α₀, k₀)).toLinearMap) = 1 := by
        set J := (stateJac (solvabilityMap CS W) (α₀, k₀)).toLinearMap
        have h1 := J.finrank_range_add_finrank_ker
        have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range J)
        have hker : Module.finrank ℝ (LinearMap.ker J) = 1 :=
          satisfiesB0_iff.mp hB0_solv
        rw [Module.finrank_fin_fun] at h1 h2
        omega
      have hB0_hat : SatisfiesB0 f_hat (α₀, Θ k₀) :=
        (reparam_satisfiesB0 heq_rep).mp hB0_solv
      have hB5_hat : SatisfiesB5 f_hat (α₀, Θ k₀) :=
        (reparam_satisfiesB5_of_codim_one heq_rep hf_hat_cd hΘ_cd hΘ_surj hB0_solv hcodim
          hsolv_245.1).mp hsolv_245.2.2
      exact not_satisfiesB5_of_le_one (by omega : m - 1 - sourceRank M P ≤ 1) hB0_hat hB5_hat

/-- **Corollary `\label{propnnn1}`(ii)** (affine-dependence form): quadratic $(n, n + 1, n - 1)$
mass-action networks with affinely dependent source complex vectors forbid unfolded cusp
bifurcations on every stoichiometric compatibility class. -/
theorem propnnn1_ii_affine {n m : ℕ} {κ R : Type*} {M : MassActionNetwork (Fin n) κ (Fin m) R}
    (hquad : IsQuadraticNetwork M) (hm_eq : m = n + 1) (hrank : HasRank M (n - 1))
    (hdep : ¬ AffineIndependent ℝ (fun j : Fin m ↦ fun i : Fin n ↦ exponentMatrixReal M j i))
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ PosOrthant n) {k₀ : Fin m → ℝ} (hk₀ : k₀ ∈ PosOrthant m) :
    ¬ HasUnfoldedCuspAt (stoichRestrictedMap M x₀) (0, k₀) :=
  propnnn1_ii hquad hm_eq hrank
    ((not_isPIndependentSources_trivial_iff_not_affineIndependent M (by omega)).mpr hdep)
    hx₀ hk₀

/-- **Corollary `\label{propnnn1}` (Quadratic networks forbidding cusp bifurcations)**:
(i) quadratic $(n, n, n - 1)$ networks forbid unfolded cusp bifurcations, and
(ii) quadratic $(n, n + 1, n - 1)$ networks with affinely dependent sources forbid unfolded cusp
bifurcations. -/
theorem propnnn1 {n m : ℕ} {κ R : Type*} {M : MassActionNetwork (Fin n) κ (Fin m) R}
    (hquad : IsQuadraticNetwork M) (hrank : HasRank M (n - 1)) :
    (m = n → ∀ x₀ ∈ PosOrthant n, ∀ k₀ ∈ PosOrthant m,
      ¬ HasUnfoldedCuspAt (stoichRestrictedMap M x₀) (0, k₀)) ∧
    (m = n + 1 →
      ¬ AffineIndependent ℝ (fun j : Fin m ↦ fun i : Fin n ↦ exponentMatrixReal M j i) →
      ∀ x₀ ∈ PosOrthant n, ∀ k₀ ∈ PosOrthant m,
        ¬ HasUnfoldedCuspAt (stoichRestrictedMap M x₀) (0, k₀)) :=
  ⟨fun hm_eq _ hx₀ _ hk₀ ↦ propnnn1_i hquad hm_eq hrank hx₀ hk₀,
   fun hm_eq hdep _ hx₀ _ hk₀ ↦ propnnn1_ii_affine hquad hm_eq hrank hdep hx₀ hk₀⟩

end OverdeterminacyAndPropNNN1

end Papers.arxiv_2609_07265

