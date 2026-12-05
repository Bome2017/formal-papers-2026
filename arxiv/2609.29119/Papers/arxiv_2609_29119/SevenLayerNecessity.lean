module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Eloi Moliner, Vesa
   Välimäki, "Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms",
   arXiv:2609.29119 (v1), https://arxiv.org/abs/2609.29119v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29119.FourierCircuits
import Mathlib.Tactic

/-!
# Seven-Layer Necessity Bounds for Complex Layered Circuits

This module proves the 7-layer lower bound for complex-entry-preserving layered circuits under
radix or block-width cap `r = 32` computing the length-`32768` packed DFT, a separate router
layer, and a length-`2048` band inverse DFT on a `1411`-element active support, together with an
unconditional non-degenerate joint-hypothesis witness, from Section 4 of Franchino, Moliner, and
Välimäki (arXiv:2609.29119v1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_29119.dftMatrix_entry_ne_zero`,
  `Papers.arxiv_2609_29119.invDftMatrix_entry_ne_zero`: nonvanishing of every entry of
  `dftMatrix n` and `invDftMatrix n`.
* `Papers.arxiv_2609_29119.dftMatrix_complexCircuit_depth_bound`,
  `Papers.arxiv_2609_29119.invDftMatrix_restricted_complexCircuit_depth_bound`: exponential
  fan-in lower bounds `n ≤ r ^ c.depth` and `S.card ≤ r ^ c.depth`.
* `Papers.arxiv_2609_29119.seven_layers_necessary_for_dft_and_bandIfft`,
  `Papers.arxiv_2609_29119.seven_layers_necessary_of_maxWidth`,
  `Papers.arxiv_2609_29119.principalDepth_eq_seven_and_necessary_circuit`: the 7-layer necessity
  and optimality bounds under radix or block-width cap `32`.
* `Papers.arxiv_2609_29119.principalDepth_eq_seven_and_necessary_circuit_witness`: unconditional
  non-degenerate joint-hypothesis witness inhabiting the `3 + 1 + 3 = 7` radix-32 circuit
  configuration.

## Source correspondence

* Section 4 (lines 494–498) ↔ `dftMatrix_complexCircuit_depth_bound`,
  `invDftMatrix_restricted_complexCircuit_depth_bound`,
  `seven_layers_necessary_for_dft_and_bandIfft`, `seven_layers_necessary_of_maxWidth`,
  `principalDepth_eq_seven_and_necessary_circuit`,
  `principalDepth_eq_seven_and_necessary_circuit_witness`.

## Formalization notes

None.
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2609_29119

/-- Every entry of the unnormalised DFT matrix is nonzero. -/
theorem dftMatrix_entry_ne_zero (n : ℕ) (k j : Fin n) : dftMatrix n k j ≠ 0 := by
  rw [dftMatrix_apply]; exact Complex.exp_ne_zero _

/-- Every entry of the inverse DFT matrix `invDftMatrix n` is nonzero for `n ≠ 0`. -/
theorem invDftMatrix_entry_ne_zero (n : ℕ) [NeZero n] (j k : Fin n) : invDftMatrix n j k ≠ 0 := by
  rw [invDftMatrix_apply]
  exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))) (Complex.exp_ne_zero _)

/-- Any complex-entry-preserving layered circuit of radix at most `r` computing `dftMatrix n`
satisfies `n ≤ r ^ c.depth`. -/
theorem dftMatrix_complexCircuit_depth_bound {n r : ℕ} [NeZero n]
    (c : ComplexLayeredCircuit n n) (hr : c.maxRadix ≤ r)
    (heval : ∀ z : Fin n → ℂ, c.eval z = (dftMatrix n).mulVec z) :
    n ≤ r ^ c.depth := by
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hentry : ∀ j : Fin n, c.toMatrix i₀ j = dftMatrix n i₀ j := by
    intro j
    have h := congrFun (heval (Pi.single j 1)) i₀
    rw [c.eval_eq_mulVec] at h
    simpa [Matrix.mulVec_single] using h
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ c.toMatrix i₀ j ≠ 0) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hentry j]
    exact dftMatrix_entry_ne_zero n i₀ j
  simpa [hfilt] using c.rowSupport_card_le_pow hr i₀

/-- Any complex-entry-preserving layered circuit of radix at most `r` matching `invDftMatrix n` on
all complex inputs supported on `S` satisfies `S.card ≤ r ^ c.depth`. -/
theorem invDftMatrix_restricted_complexCircuit_depth_bound {n r : ℕ} [NeZero n]
    (c : ComplexLayeredCircuit n n) (hr : c.maxRadix ≤ r) (S : Finset (Fin n))
    (heval : ∀ u : Fin n → ℂ, (∀ m ∉ S, u m = 0) → c.eval u = (invDftMatrix n).mulVec u) :
    S.card ≤ r ^ c.depth := by
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hsub : S ⊆ Finset.univ.filter fun j : Fin n ↦ c.toMatrix i₀ j ≠ 0 := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsupp : ∀ m ∉ S, (Pi.single j (1 : ℂ) : Fin n → ℂ) m = 0 := by
      intro m hm
      have hne : m ≠ j := fun h ↦ hm (h ▸ hj)
      exact Pi.single_eq_of_ne hne 1
    have h := congrFun (heval (Pi.single j 1) hsupp) i₀
    rw [c.eval_eq_mulVec] at h
    have heq : c.toMatrix i₀ j = invDftMatrix n i₀ j := by simpa [Matrix.mulVec_single] using h
    rw [heq]; exact invDftMatrix_entry_ne_zero n i₀ j
  exact le_trans (Finset.card_le_card hsub) (c.rowSupport_card_le_pow hr i₀)

/-- Seven-layer necessity theorem: under radix cap `32`, any complex-entry-preserving circuit
computing the length-`32768` packed DFT, a separate router of depth at least `1`, and a
length-`2048` band inverse DFT on `1411` active bins requires at least `7` layers in total. -/
theorem seven_layers_necessary_for_dft_and_bandIfft
    (cPacked : ComplexLayeredCircuit 32768 32768)
    (hPackedRadix : cPacked.maxRadix ≤ 32)
    (hPackedEval : ∀ z : Fin 32768 → ℂ, cPacked.eval z = (dftMatrix 32768).mulVec z)
    (dRouter : ℕ) (hRouter : 1 ≤ dRouter)
    (S : Finset (Fin 2048)) (hScard : S.card = 1411)
    (cBand : ComplexLayeredCircuit 2048 2048)
    (hBandRadix : cBand.maxRadix ≤ 32)
    (hBandEval : ∀ u : Fin 2048 → ℂ,
      (∀ m ∉ S, u m = 0) → cBand.eval u = (invDftMatrix 2048).mulVec u) :
    7 ≤ cPacked.depth + dRouter + cBand.depth := by
  have h1 : 32768 ≤ 32 ^ cPacked.depth :=
    dftMatrix_complexCircuit_depth_bound cPacked hPackedRadix hPackedEval
  have h2 : 1411 ≤ 32 ^ cBand.depth := by
    rw [← hScard]
    exact invDftMatrix_restricted_complexCircuit_depth_bound cBand hBandRadix S hBandEval
  have hd1 : 3 ≤ cPacked.depth := by
    by_contra hlt
    have hpow : 32 ^ cPacked.depth ≤ 32 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hd2 : 3 ≤ cBand.depth := by
    by_contra hlt
    have hpow : 32 ^ cBand.depth ≤ 32 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

/-- Seven-layer necessity theorem under a maximum block-width cap of `32`: any
complex-entry-preserving circuit computing the length-`32768` packed DFT, a separate router of
depth at least `1`, and a length-`2048` band inverse DFT on `1411` active bins requires at least
`7` layers in total. -/
theorem seven_layers_necessary_of_maxWidth
    (cPacked : ComplexLayeredCircuit 32768 32768)
    (hPackedWidth : cPacked.maxWidth ≤ 32)
    (hPackedEval : ∀ z : Fin 32768 → ℂ, cPacked.eval z = (dftMatrix 32768).mulVec z)
    (dRouter : ℕ) (hRouter : 1 ≤ dRouter)
    (S : Finset (Fin 2048)) (hScard : S.card = 1411)
    (cBand : ComplexLayeredCircuit 2048 2048)
    (hBandWidth : cBand.maxWidth ≤ 32)
    (hBandEval : ∀ u : Fin 2048 → ℂ,
      (∀ m ∉ S, u m = 0) → cBand.eval u = (invDftMatrix 2048).mulVec u) :
    7 ≤ cPacked.depth + dRouter + cBand.depth :=
  seven_layers_necessary_for_dft_and_bandIfft cPacked
    (le_trans cPacked.maxRadix_le_maxWidth hPackedWidth) hPackedEval
    dRouter hRouter S hScard cBand
    (le_trans cBand.maxRadix_le_maxWidth hBandWidth) hBandEval

/-- Combined optimality of the 7-layer bound for genuine complex-entry-preserving circuits: the
principal configuration achieves `factorisationDepthBound 32 32768 principalBandLen = 7`, which
matches the 7-layer lower bound for any complex-entry-preserving radix-32 circuits evaluating
`dftMatrix 32768`, a separate router layer, and `invDftMatrix 2048` on a `1411`-bin active
support. -/
theorem principalDepth_eq_seven_and_necessary_circuit
    (cPacked : ComplexLayeredCircuit 32768 32768)
    (hPackedRadix : cPacked.maxRadix ≤ 32)
    (hPackedEval : ∀ z : Fin 32768 → ℂ, cPacked.eval z = (dftMatrix 32768).mulVec z)
    (dRouter : ℕ) (hRouter : 1 ≤ dRouter)
    (S : Finset (Fin 2048)) (hScard : S.card = 1411)
    (cBand : ComplexLayeredCircuit 2048 2048)
    (hBandRadix : cBand.maxRadix ≤ 32)
    (hBandEval : ∀ u : Fin 2048 → ℂ,
      (∀ m ∉ S, u m = 0) → cBand.eval u = (invDftMatrix 2048).mulVec u) :
    factorisationDepthBound 32 32768 principalBandLen = 7 ∧
      factorisationDepthBound 32 32768 principalBandLen ≤
        cPacked.depth + dRouter + cBand.depth := by
  refine ⟨principalFactorisationDepthBound_eq, ?_⟩
  rw [principalFactorisationDepthBound_eq]
  exact seven_layers_necessary_for_dft_and_bandIfft cPacked hPackedRadix hPackedEval
    dRouter hRouter S hScard cBand hBandRadix hBandEval

private lemma dftMatrix_mulVec_cast {n m : ℕ} (h : n = m) (z : Fin m → ℂ) (k : Fin m) :
    (dftMatrix n).mulVec (fun i ↦ z (finCongr h i)) (finCongr h.symm k) =
      (dftMatrix m).mulVec z k := by subst h; rfl

private lemma invDftMatrix_mulVec_cast {n m : ℕ} (h : n = m) (z : Fin m → ℂ) (k : Fin m) :
    (invDftMatrix n).mulVec (fun i ↦ z (finCongr h i)) (finCongr h.symm k) =
      (invDftMatrix m).mulVec z k := by subst h; rfl

/-- Unconditional non-degenerate joint-hypothesis witness inhabiting the 7-layer radix-32
configuration (`3 + 1 + 3`) for `dftMatrix 32768`, a separate depth-`1` router, and
`invDftMatrix 2048` on a `1411`-bin active support. -/
theorem principalDepth_eq_seven_and_necessary_circuit_witness :
    ∃ (cPacked : ComplexLayeredCircuit 32768 32768)
      (dRouter : ℕ)
      (S : Finset (Fin 2048))
      (cBand : ComplexLayeredCircuit 2048 2048),
      cPacked.maxWidth ≤ 32 ∧
      cPacked.maxRadix ≤ 32 ∧
      (∀ z : Fin 32768 → ℂ, cPacked.eval z = (dftMatrix 32768).mulVec z) ∧
      1 ≤ dRouter ∧
      S.card = 1411 ∧
      cBand.maxWidth ≤ 32 ∧
      cBand.maxRadix ≤ 32 ∧
      (∀ u : Fin 2048 → ℂ, (∀ m ∉ S, u m = 0) → cBand.eval u = (invDftMatrix 2048).mulVec u) ∧
      cPacked.depth = 3 ∧
      dRouter = 1 ∧
      cBand.depth = 3 ∧
      factorisationDepthBound 32 32768 principalBandLen = 7 ∧
      cPacked.depth + dRouter + cBand.depth = 7 := by
  have hPackedProd : ([32, 32, 32] : List ℕ).prod = 32768 := by decide
  have hBandProd : ([32, 8, 8] : List ℕ).prod = 2048 := by decide
  let cPacked : ComplexLayeredCircuit 32768 32768 :=
    (complexDftCircuit [32, 32, 32]).castDims hPackedProd hPackedProd
  let S : Finset (Fin 2048) := Finset.univ.filter (fun m : Fin 2048 ↦ m.val < 1411)
  let cBand : ComplexLayeredCircuit 2048 2048 :=
    (complexInvDftCircuit [32, 8, 8]).castDims hBandProd hBandProd
  have hPackedW : cPacked.maxWidth ≤ 32 := by
    dsimp only [cPacked]; rw [ComplexLayeredCircuit.maxWidth_castDims]
    exact complexDftCircuit_maxWidth_le (by decide : IsRadixFactorisation 32 32768 [32, 32, 32])
  have hBandW : cBand.maxWidth ≤ 32 := by
    dsimp only [cBand]; rw [ComplexLayeredCircuit.maxWidth_castDims]
    exact complexInvDftCircuit_maxWidth_le (by decide : IsRadixFactorisation 32 2048 [32, 8, 8])
  have hPackedD : cPacked.depth = 3 := by
    dsimp only [cPacked]; rw [ComplexLayeredCircuit.depth_castDims, complexDftCircuit_depth]; rfl
  have hBandD : cBand.depth = 3 := by
    dsimp only [cBand]; rw [ComplexLayeredCircuit.depth_castDims, complexInvDftCircuit_depth]; rfl
  have hPackedEval : ∀ z : Fin 32768 → ℂ, cPacked.eval z = (dftMatrix 32768).mulVec z := by
    intro z; ext k
    rw [ComplexLayeredCircuit.eval_castDims,
      complexDftCircuit_eval (by decide : ∀ m ∈ ([32, 32, 32] : List ℕ), 0 < m)]
    exact dftMatrix_mulVec_cast hPackedProd z k
  have hBandEval : ∀ u : Fin 2048 → ℂ,
      (∀ m ∉ S, u m = 0) → cBand.eval u = (invDftMatrix 2048).mulVec u := by
    intro u _; ext k
    rw [ComplexLayeredCircuit.eval_castDims,
      complexInvDftCircuit_eval (by decide : ∀ m ∈ ([32, 8, 8] : List ℕ), 0 < m)]
    exact invDftMatrix_mulVec_cast hBandProd u k
  have hScard : S.card = 1411 := by
    refine Finset.card_eq_of_bijective (fun i (hi : i < 1411) ↦ ⟨i, by omega⟩)
      (fun m hm ↦ ⟨m.val, (Finset.mem_filter.mp hm).2, Fin.ext rfl⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      (fun i j _ _ hij ↦ Fin.val_eq_of_eq hij)
  exact ⟨cPacked, 1, S, cBand, hPackedW, le_trans cPacked.maxRadix_le_maxWidth hPackedW,
    hPackedEval, le_rfl, hScard, hBandW, le_trans cBand.maxRadix_le_maxWidth hBandW,
    hBandEval, hPackedD, rfl, hBandD, principalFactorisationDepthBound_eq, by omega⟩

end Papers.arxiv_2609_29119
