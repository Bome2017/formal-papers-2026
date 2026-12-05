module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Simplicial
   Regularizability of the Pseudo-Moment Cone and Carathéodory-Type Atomic Decomposition of
   Moment Matrices", arXiv:2605.06854, https://arxiv.org/abs/2605.06854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06854.GenericAvoidance
public import Papers.arxiv_2605_06854.HankelTensorBridge
public import Papers.arxiv_2605_06854.SimplicialRecovery

/-!
# Simplicial Regularizability of the Pseudo-Moment Cone

This module assembles Steps 1–5 of Section 4 of Kang and Yang (`arXiv:2605.06854v1`) to establish
simplicial regularizability of both the homogenized pseudo-moment matrix cone
$\mathcal{M}_{n+1,2d}^{\mathsf{ps}}$ and the inhomogeneous pseudo-moment matrix cone on
$\mathbb{N}_{\le d}^n$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.06854».codim_range_hankelTensorInclusion`,
  `Papers.«arxiv-2605.06854».mul_choose_le_codim_range_hankelTensorInclusion`,
  `Papers.«arxiv-2605.06854».holdsGenericallyOn_paramToRankOneTuple_lt_avoidance`,
  `Papers.«arxiv-2605.06854».span_diag_paramToRankOneTuple_le_range_hankelTensorInclusion`,
  `Papers.«arxiv-2605.06854».holdsGenericallyOn_span_le_inf_range_hankelTensorInclusion`:
  Steps 1–3 codimension calculation (`\eqref{eq:sim:minface-proof-s}`), pullback mixed-term
  avoidance (`\eqref{eq:sim:minface-proof-ploymap}`), and symmetric-square subspace intersection
  (`\eqref{eq:sim:minface-proof-leq}`).
- `Papers.«arxiv-2605.06854».range_congSymm_inf_hankelSubspace_of_span_inf_eq`,
  `Papers.«arxiv-2605.06854».holdsGenericallyOn_range_congSymm_inf_hankelSubspace`:
  Step 4 symmetric-matrix Hankel intersection identity (`\eqref{eq:sim:minface-proof-symsubspace}`).
- `Papers.«arxiv-2605.06854».linearIndependent_plantedAtomMatrix`,
  `Papers.«arxiv-2605.06854».span_plantedAtomMatrix_inter_psdCone_eq_hull`,
  `Papers.«arxiv-2605.06854».range_congSymm_inter_hankelSubspace_inter_psdCone_eq_hull`,
  `Papers.«arxiv-2605.06854».minFace_psdCone_plantedMomentMatrix_inter_hankelSubspace`,
  `Papers.«arxiv-2605.06854».minFace_pseudoMomentMatrixCone_plantedMomentMatrix`:
  Step 5 linear independence, positive semidefinite cone intersection identities
  (`\eqref{eq:sim:minface-proof-LHS}`, `\eqref{eq:sim:minface-proof-RHS}`), and deterministic
  minimal-face formula (`\eqref{eq:sim:minface-condition}`).
- `Papers.«arxiv-2605.06854».simplicial_regularizability_pseudoMomentCone_full`,
  `Papers.«arxiv-2605.06854».simplicial_regularizability_pseudoMomentCone`,
  `Papers.«arxiv-2605.06854».simplicial_regularizability_inhomogPseudoMomentCone_full`,
  `Papers.«arxiv-2605.06854».simplicial_regularizability_inhomogPseudoMomentCone`:
  main generic simplicial regularizability theorems (`\label{thm:sim:minface-condition}`) on
  `pseudoMomentMatrixCone (n + 1) d` and `inhomogPseudoMomentMatrixCone n d`, together with
  Euclidean density and concrete non-vacuity at $(n, d, s) = (3, 2, 2)$.

## Source correspondence

- `sections/simplex.tex`:
  `\label{thm:sim:minface-condition}`, `\eqref{eq:sim:minface-condition}`,
  `\eqref{eq:sim:minface-proof-dimK}`, `\eqref{eq:sim:minface-proof-intersection}`,
  `\eqref{eq:sim:minface-proof-ploymap}`, `\eqref{eq:sim:minface-proof-s}`,
  `\eqref{eq:sim:minface-proof-leq}`, `\eqref{eq:sim:minface-proof-symsubspace}`,
  `\eqref{eq:sim:minface-proof-LHS}`, `\eqref{eq:sim:minface-proof-RHS}`.

-/

@[expose] public section

namespace Papers.arxiv_2605_06854

open Set
open scoped Matrix Topology NNReal

/-! ### Steps 1–3: Codimension of `hankelTensorInclusion` and tensor-space intersection -/

section TensorSpaceIntersection

/-- Whenever `1 ≤ s` and `(s : ℝ) ≤ simplicialAtomBound n d`, the ambient dimension `n` satisfies
`1 ≤ n` and the half-degree `d` satisfies `2 ≤ d`. -/
theorem one_le_and_two_le_of_le_simplicialAtomBound {n d s : ℕ}
    (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    1 ≤ n ∧ 2 ≤ d := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hb_pos : 0 < simplicialAtomBound n d := lt_of_lt_of_le hs_pos hbound
  refine ⟨?_, ?_⟩
  · by_contra hn
    have hn0 : n = 0 := by omega
    rw [hn0, simplicialAtomBound_zero_left] at hb_pos; exact lt_irrefl 0 hb_pos
  · by_contra hd
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · rw [simplicialAtomBound_zero_right] at hb_pos; exact lt_irrefl 0 hb_pos
    · rw [simplicialAtomBound_one] at hb_pos; exact lt_irrefl 0 hb_pos

-- Source: \eqref{eq:sim:minface-proof-s}
/-- Exact codimension of $\mathrm{im}(\iota) \subseteq
\mathcal{S}^2(\mathcal{S}^d(\mathbb{R}^{n+1}))$:
$\mathrm{codim}(\mathrm{im}(\iota)) = \binom{\binom{n+d}{d} + 1}{2} - \binom{n + 2d}{2d}$. -/
theorem codim_range_hankelTensorInclusion (n d : ℕ) :
    subspaceCodim (LinearMap.range (hankelTensorInclusion n d)) =
      Nat.choose (Nat.choose (n + d) d + 1) 2 - Nat.choose (n + 2 * d) (2 * d) := by
  rw [subspaceCodim_eq_finrank_sub, finrank_symmSquare_symmTensor,
    finrank_range_hankelTensorInclusion]

-- Source: \eqref{eq:sim:minface-proof-dimK}, \eqref{eq:sim:minface-proof-s}
/-- If `(s: ℝ) ≤ simplicialAtomBound n d`, then the Hankel tensor image satisfies the codimension
lower bound $s \binom{n+d}{d} \le \mathrm{codim}(\mathrm{im}(\iota))$. -/
theorem mul_choose_le_codim_range_hankelTensorInclusion {n d s : ℕ}
    (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    s * Nat.choose (n + d) d ≤ subspaceCodim (LinearMap.range (hankelTensorInclusion n d)) := by
  have hnat := (le_simplicialAtomBound_iff n d s).mp hbound
  rw [codim_range_hankelTensorInclusion]; omega

-- Source: \eqref{eq:sim:minface-proof-ploymap}
/-- Generic mixed-term avoidance on the affine parameter space $(\mathbb{R} \times \mathbb{R}^n)^s$
obtained by pulling back `generic_symmRankOne_pair_avoidance` along `paramToRankOneTuple`. -/
theorem holdsGenericallyOn_paramToRankOneTuple_lt_avoidance {n d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    {K : Submodule ℝ (SymmTensor (SymmTensor (Fin (n + 1) → ℝ) d) 2)}
    (hcodim : s * Nat.choose (n + d) d ≤ subspaceCodim K) :
    HoldsGenericallyOn Set.univ (fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      Submodule.span ℝ {z | ∃ i j : Fin s, i < j ∧
        z = symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p j)} ⊓
        K = ⊥) :=
  (generic_symmRankOne_pair_avoidance hd hs hcodim).comp_paramToRankOneTuple hd

/-- Every diagonal symmetric square
$(w_i \tilde{z}_i^{\otimes d}) \vee (w_i \tilde{z}_i^{\otimes d})$ lies in
`LinearMap.range (hankelTensorInclusion n d)`, so their linear span is contained in
`LinearMap.range (hankelTensorInclusion n d)`. -/
theorem span_diag_paramToRankOneTuple_le_range_hankelTensorInclusion (n d s : ℕ)
    (p : Fin s → ℝ × (Fin n → ℝ)) :
    Submodule.span ℝ (Set.range fun i : Fin s ↦
      symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p i)) ≤
      LinearMap.range (hankelTensorInclusion n d) := by
  rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; dsimp only; rw [paramToRankOneTuple_apply]
  exact ⟨((p i).1 ^ 2) • pureSymmTensor (2 * d) (prependOne (p i).2),
    hankelTensorInclusion_pureSymmTensor n d (p i).1 (prependOne (p i).2)⟩

private lemma span_le_eq_span_lt_sup_span_diag {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : ℕ} (v : Fin s → V) :
    Submodule.span ℝ {z | ∃ i j : Fin s, i ≤ j ∧ z = symmSquareProd (v i) (v j)} =
      Submodule.span ℝ {z | ∃ i j : Fin s, i < j ∧ z = symmSquareProd (v i) (v j)} ⊔
        Submodule.span ℝ (Set.range fun i : Fin s ↦ symmSquareProd (v i) (v i)) := by
  rw [← Submodule.span_union]; congr 1; ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact (eq_or_lt_of_le hij).elim
      (fun h ↦ h ▸ Or.inr ⟨i, rfl⟩) (fun hlt ↦ Or.inl ⟨i, j, hlt, rfl⟩)
  · rintro (⟨i, j, hlt, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i, j, hlt.le, rfl⟩
    · exact ⟨i, i, le_rfl, rfl⟩

-- Source: \eqref{eq:sim:minface-proof-leq}
/-- Deterministic symmetric-square tensor-space intersection: whenever the strict off-diagonal span
intersects `LinearMap.range (hankelTensorInclusion n d)` trivially, intersecting the full
upper-triangular pairwise span with `LinearMap.range (hankelTensorInclusion n d)` leaves exactly
the diagonal span. -/
theorem span_le_paramToRankOneTuple_inf_range_hankelTensorInclusion {n d s : ℕ}
    {p : Fin s → ℝ × (Fin n → ℝ)}
    (hdisj : Submodule.span ℝ {z | ∃ i j : Fin s, i < j ∧
      z = symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p j)} ⊓
      LinearMap.range (hankelTensorInclusion n d) = ⊥) :
    Submodule.span ℝ {z | ∃ i j : Fin s, i ≤ j ∧
      z = symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p j)} ⊓
      LinearMap.range (hankelTensorInclusion n d) =
    Submodule.span ℝ (Set.range fun i : Fin s ↦
      symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p i)) := by
  rw [span_le_eq_span_lt_sup_span_diag]
  exact sup_inf_eq_right_of_disjoint hdisj
    (span_diag_paramToRankOneTuple_le_range_hankelTensorInclusion n d s p)

-- Source: \eqref{eq:sim:minface-proof-leq}
/-- Generic symmetric-square tensor-space intersection: for `1 ≤ d`,
`1 ≤ s`, and `(s: ℝ) ≤ simplicialAtomBound n d`, generically on
`Fin s → ℝ × (Fin n → ℝ)`, the intersection of the upper-triangular pairwise symmetric-product span
with `LinearMap.range (hankelTensorInclusion n d)` equals the pure diagonal span. -/
theorem holdsGenericallyOn_span_le_inf_range_hankelTensorInclusion {n d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    HoldsGenericallyOn Set.univ (fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      Submodule.span ℝ {z | ∃ i j : Fin s, i ≤ j ∧
        z = symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p j)} ⊓
        LinearMap.range (hankelTensorInclusion n d) =
      Submodule.span ℝ (Set.range fun i : Fin s ↦
        symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p i))) :=
  (holdsGenericallyOn_paramToRankOneTuple_lt_avoidance hd hs
    (mul_choose_le_codim_range_hankelTensorInclusion hbound)).mono
    fun _ _ ↦ span_le_paramToRankOneTuple_inf_range_hankelTensorInclusion

end TensorSpaceIntersection

/-! ### Step 4: Symmetric-matrix Hankel subspace intersection -/

section MatrixSpaceIntersection

-- Source: \eqref{eq:sim:minface-proof-symsubspace}
/-- Deterministic matrix-space transport along `symmSquareIso (symmScaledStdBasis (n + 1)
d).equivFun`:
when the symmetric-square tensor-space equality holds and all weights `(p i).1` are nonzero,
$V_d(Z) \mathbb{S}^s V_d(Z)^\top \cap \mathcal{H}_{n+1,d} = \mathrm{span}\{m_d(z_i)
m_d(z_i)^\top\}$. -/
theorem range_congSymm_inf_hankelSubspace_of_span_inf_eq {n d s : ℕ}
    {p : Fin s → ℝ × (Fin n → ℝ)}
    (htensor : Submodule.span ℝ {z | ∃ i j : Fin s, i ≤ j ∧
      z = symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p j)} ⊓
      LinearMap.range (hankelTensorInclusion n d) =
    Submodule.span ℝ (Set.range fun i : Fin s ↦
      symmSquareProd (paramToRankOneTuple n d s p i) (paramToRankOneTuple n d s p i)))
    (hw : ∀ i : Fin s, (p i).1 ≠ 0) :
    LinearMap.range (congSymm (vandermondeMomentMatrix n d s (fun i ↦ (p i).2))) ⊓
      hankelSubspace (n + 1) d =
    Submodule.span ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (p i).2) := by
  let ψ := symmSquareIso (symmScaledStdBasis (n + 1) d).equivFun
  have hmap := congrArg (Submodule.map ψ.toLinearMap) htensor
  rw [Submodule.map_inf ψ.toLinearMap ψ.injective,
    map_symmSquareIso_span_le_paramToRankOneTuple hw,
    map_symmSquareIso_range_hankelTensorInclusion,
    map_symmSquareIso_span_diag_paramToRankOneTuple hw] at hmap
  exact hmap

-- Source: \eqref{eq:sim:minface-proof-symsubspace}
/-- Generic matrix-space matrix-subspace identity: for
`1 ≤ d`, `1 ≤ s`, and `(s: ℝ) ≤ simplicialAtomBound n d`, generically on
`Fin s → ℝ × (Fin n → ℝ)`, the intersection of
`LinearMap.range (congSymm (vandermondeMomentMatrix n d s (fun i ↦ (p i).2)))` with
`hankelSubspace (n + 1) d` equals
`Submodule.span ℝ (Set.range fun i: Fin s ↦ plantedAtomMatrix d (p i).2)`. -/
theorem holdsGenericallyOn_range_congSymm_inf_hankelSubspace {n d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    HoldsGenericallyOn Set.univ (fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      LinearMap.range (congSymm (vandermondeMomentMatrix n d s (fun i ↦ (p i).2))) ⊓
        hankelSubspace (n + 1) d =
      Submodule.span ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (p i).2)) :=
  (HoldsGenericallyOn.and isIrreducibleVariety_univ
    (holdsGenericallyOn_span_le_inf_range_hankelTensorInclusion hd hs hbound)
    (holdsGenericallyOn_weights_ne_zero n s)).mono
    fun _ _ ⟨htensor, hw⟩ ↦ range_congSymm_inf_hankelSubspace_of_span_inf_eq htensor hw

end MatrixSpaceIntersection

/-! ### Step 5: PSD cone intersection, linear independence, and minimal face -/

section ConeIntersectionAndMinimalFace

private def diagSymmFrobenius {s : ℕ} (c : Fin s → ℝ) : Matrix.SymmFrobenius (Fin s) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal c) (Matrix.isSymm_diagonal c)

@[simp]
private lemma toMatrix_diagSymmFrobenius {s : ℕ} (c : Fin s → ℝ) :
    (diagSymmFrobenius c).toMatrix = Matrix.diagonal c := rfl

private lemma nonneg_of_diagSymmFrobenius_mem_psdCone {s : ℕ} {c : Fin s → ℝ}
    (hc : diagSymmFrobenius c ∈ ProperCone.psdCone (Fin s)) (i : Fin s) :
    0 ≤ c i := by
  have hpsd : (Matrix.diagonal c).PosSemidef := ProperCone.mem_psdCone_iff.mp hc
  have hq := hpsd.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  rw [star_trivial, dotProduct,
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))] at hq
  simpa using hq

private lemma posDef_diagSymmFrobenius_sq {s : ℕ} {w : Fin s → ℝ} (hw : ∀ i : Fin s, w i ≠ 0) :
    (diagSymmFrobenius fun i ↦ w i ^ 2).toMatrix.PosDef := by
  rw [toMatrix_diagSymmFrobenius]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)) fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rw [star_trivial]
  have hsum : x ⬝ᵥ ((Matrix.diagonal fun i ↦ w i ^ 2) *ᵥ x) = ∑ i : Fin s, (w i * x i) ^ 2 := by
    simp only [Matrix.mulVec_diagonal, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (w i * x i))
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero (mul_ne_zero (hw i₀) hi₀)⟩

/-- Whenever `vandermondeMomentMatrix n d s z` has full column rank (`Injective mulVecLin`), the
planted rank-one atom matrices `{plantedAtomMatrix d (z i)}_{i=1}^s` are linearly independent. -/
theorem linearIndependent_plantedAtomMatrix {n d s : ℕ} {z : Fin s → Fin n → ℝ}
    (hV : Function.Injective (vandermondeMomentMatrix n d s z).mulVecLin) :
    LinearIndependent ℝ (fun i : Fin s ↦ plantedAtomMatrix d (z i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcong : congSymm (vandermondeMomentMatrix n d s z) (diagSymmFrobenius c) =
      congSymm (vandermondeMomentMatrix n d s z) 0 := by
    rw [diagSymmFrobenius, congSymm_vandermondeMomentMatrix_diagonal, hc, map_zero]
  have hdiag0 : diagSymmFrobenius c = 0 := congSymm_injective_of_injective hV hcong
  have hentry := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hdiag0) i) i
  simpa using hentry

/-- Generic linear independence of `{plantedAtomMatrix d (p i).2}_{i=1}^s` whenever
`s ≤ Nat.choose (n + d) d`. -/
theorem holdsGenericallyOn_linearIndependent_plantedAtomMatrix {n d s : ℕ}
    (hs : s ≤ Nat.choose (n + d) d) :
    HoldsGenericallyOn Set.univ (fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      LinearIndependent ℝ (fun i : Fin s ↦ plantedAtomMatrix d (p i).2)) :=
  (holdsGenericallyOn_injective_vandermondeMomentMatrix hs).mono
    fun _ _ ↦ linearIndependent_plantedAtomMatrix

-- Source: \eqref{eq:sim:minface-proof-RHS}
/-- Deterministic positive-semidefinite intersection of the planted atom span: when
`vandermondeMomentMatrix n d s z` has full column rank,
$\mathrm{span}\{v_d(\tilde{z}_i) v_d(\tilde{z}_i)^\top\} \cap \mathbb{S}_+ =
\mathrm{cone}\{v_d(\tilde{z}_i) v_d(\tilde{z}_i)^\top\}$. -/
theorem span_plantedAtomMatrix_inter_psdCone_eq_hull {n d s : ℕ} {z : Fin s → Fin n → ℝ}
    (hV : Function.Injective (vandermondeMomentMatrix n d s z).mulVecLin) :
    (Submodule.span ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (z i)) :
        Set (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) ∩
      (ProperCone.psdCone (HomogeneousIndex (n + 1) d) :
        Set (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
    (PointedCone.hull ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (z i)) :
      Set (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) := by
  let H : Fin s → Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d) :=
    fun i ↦ plantedAtomMatrix d (z i)
  let V := vandermondeMomentMatrix n d s z
  apply Subset.antisymm
  · rintro Y ⟨hY_span, hY_psd⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hY_span
    have hY_cong : congSymm V (diagSymmFrobenius c) = ∑ i : Fin s, c i • H i :=
      congSymm_vandermondeMomentMatrix_diagonal n d s z c
    have hmem_inter : congSymm V (diagSymmFrobenius c) ∈
        Set.range (congSymm V) ∩
          (ProperCone.psdCone (HomogeneousIndex (n + 1) d) : Set _) :=
      ⟨⟨diagSymmFrobenius c, rfl⟩, hY_cong ▸ hY_psd⟩
    rw [congSymm_inter_psdCone_eq hV] at hmem_inter
    obtain ⟨Q, hQ_psd, hQ_eq⟩ := hmem_inter
    have hdiag_psd : diagSymmFrobenius c ∈ ProperCone.psdCone (Fin s) :=
      congSymm_injective_of_injective hV hQ_eq ▸ hQ_psd
    exact Submodule.sum_mem (PointedCone.hull ℝ (Set.range H)) fun i _ ↦
      (PointedCone.hull ℝ (Set.range H)).smul_mem
        (nonneg_of_diagSymmFrobenius_mem_psdCone hdiag_psd i)
        (PointedCone.subset_hull ⟨i, rfl⟩)
  · have hcone_le : PointedCone.hull ℝ (Set.range H) ≤
        (Submodule.span ℝ (Set.range H) :
          PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) ⊓
          (ProperCone.psdCone (HomogeneousIndex (n + 1) d)).toPointedCone := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨Submodule.subset_span ⟨i, rfl⟩,
        (mem_pseudoMomentMatrixCone_iff.mp
          (plantedAtomMatrix_mem_pseudoMomentMatrixCone d (z i))).2⟩
    exact hcone_le

-- Source: \eqref{eq:sim:minface-proof-RHS}
/-- Deterministic three-way intersection identity for the Vandermonde congruence, Hankel, and PSD
cones: when $V_d(Z)$ has full column rank and
`range (congSymm V) ⊓ hankelSubspace = span (range H)`,
$(V_d(Z) \mathbb{S}^s V_d(Z)^\top \cap \mathcal{H}_{n+1,d}) \cap \mathbb{S}_+ =
\mathrm{cone}\{v_d(\tilde{z}_i) v_d(\tilde{z}_i)^\top\}$. -/
theorem range_congSymm_inter_hankelSubspace_inter_psdCone_eq_hull {n d s : ℕ}
    {z : Fin s → Fin n → ℝ}
    (hsub : LinearMap.range (congSymm (vandermondeMomentMatrix n d s z)) ⊓
        hankelSubspace (n + 1) d =
      Submodule.span ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (z i)))
    (hV : Function.Injective (vandermondeMomentMatrix n d s z).mulVecLin) :
    (Set.range (congSymm (vandermondeMomentMatrix n d s z)) ∩
        (hankelSubspace (n + 1) d :
          Set (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d)))) ∩
      (ProperCone.psdCone (HomogeneousIndex (n + 1) d) :
        Set (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
    (PointedCone.hull ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (z i)) :
      Set (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) := by
  have hcoe : Set.range (congSymm (vandermondeMomentMatrix n d s z)) ∩
      (hankelSubspace (n + 1) d : Set _) =
      (Submodule.span ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (z i)) : Set _) := by
    simpa only [Submodule.coe_inf, LinearMap.coe_range] using congrArg SetLike.coe hsub
  rw [hcoe, span_plantedAtomMatrix_inter_psdCone_eq_hull hV]

-- Source: \eqref{eq:sim:minface-proof-LHS}
/-- Deterministic PSD minimal-face Hankel slice identity: when
`vandermondeMomentMatrix n d s z` has full column rank and `∀ i, w i ≠ 0`,
$\mathrm{minFace}(X, \mathbb{S}_+) \cap \mathcal{H}_{n+1,d} =
(V_d(Z) \mathbb{S}^s V_d(Z)^\top \cap \mathcal{H}_{n+1,d}) \cap \mathbb{S}_+$. -/
theorem minFace_psdCone_plantedMomentMatrix_inter_hankelSubspace {n d s : ℕ}
    {w : Fin s → ℝ} {z : Fin s → Fin n → ℝ}
    (hV : Function.Injective (vandermondeMomentMatrix n d s z).mulVecLin)
    (hw : ∀ i : Fin s, w i ≠ 0) :
    ((((ProperCone.psdCone (HomogeneousIndex (n + 1) d)).toPointedCone).minFace
        (plantedMomentMatrix d w z) :
      PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) :
      Set (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) ∩
      (hankelSubspace (n + 1) d :
        Set (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
    (Set.range (congSymm (vandermondeMomentMatrix n d s z)) ∩
        (hankelSubspace (n + 1) d :
          Set (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d)))) ∩
      (ProperCone.psdCone (HomogeneousIndex (n + 1) d) :
        Set (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) := by
  have hX : plantedMomentMatrix d w z =
      congSymm (vandermondeMomentMatrix n d s z) (diagSymmFrobenius fun i ↦ w i ^ 2) :=
    (congSymm_vandermondeMomentMatrix_diag_sq n d s w z).symm
  rw [hX, minFace_psdCone_congSymm_of_posDef hV (posDef_diagSymmFrobenius_sq hw),
    ← congSymm_inter_psdCone_eq hV]
  ext Y; simp only [Set.mem_inter_iff]; tauto

/-- For every `X ∈ pseudoMomentMatrixCone m d`, the minimal face
`(pseudoMomentMatrixCone m d).minFace X` is the intersection of the PSD minimal face with
`hankelSubspace m d`. -/
theorem minFace_pseudoMomentMatrixCone_eq_inf_hankelSubspace {m d : ℕ}
    {X : Matrix.SymmFrobenius (HomogeneousIndex m d)} (hX : X ∈ pseudoMomentMatrixCone m d) :
    ((pseudoMomentMatrixCone m d).minFace X :
      PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex m d))) =
    (((ProperCone.psdCone (HomogeneousIndex m d)).toPointedCone).minFace X :
      PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex m d))) ⊓
      (hankelSubspace m d : PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex m d))) := by
  have hX_psd : X ∈ (ProperCone.psdCone (HomogeneousIndex m d)).toPointedCone :=
    (mem_pseudoMomentMatrixCone_iff.mp hX).2
  ext Y
  change Y ∈ (pseudoMomentMatrixCone m d).minFace X ↔
    Y ∈ ((ProperCone.psdCone (HomogeneousIndex m d)).toPointedCone).minFace X ∧
      Y ∈ hankelSubspace m d
  rw [mem_minFace_spectrahedral_iff_range_le (isSpectrahedralCone_pseudoMomentMatrixCone m d) hX,
    mem_minFace_spectrahedral_iff_range_le (isSpectrahedralCone_psdCone _) hX_psd,
    mem_pseudoMomentMatrixCone_iff]
  tauto

-- Source: \eqref{eq:sim:minface-condition}
/-- Deterministic minimal-face theorem: whenever the matrix-space
subspace identity holds, `vandermondeMomentMatrix n d s z` has full column rank, and all weights
`w i` are nonzero, the minimal face of `plantedMomentMatrix d w z` in
`pseudoMomentMatrixCone (n + 1) d` is the conic hull of `{plantedAtomMatrix d (z i)}_{i=1}^s`. -/
theorem minFace_pseudoMomentMatrixCone_plantedMomentMatrix {n d s : ℕ}
    {w : Fin s → ℝ} {z : Fin s → Fin n → ℝ}
    (hsub : LinearMap.range (congSymm (vandermondeMomentMatrix n d s z)) ⊓
        hankelSubspace (n + 1) d =
      Submodule.span ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (z i)))
    (hV : Function.Injective (vandermondeMomentMatrix n d s z).mulVecLin)
    (hw : ∀ i : Fin s, w i ≠ 0) :
    ((pseudoMomentMatrixCone (n + 1) d).minFace (plantedMomentMatrix d w z) :
      PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
    PointedCone.hull ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (z i)) := by
  rw [minFace_pseudoMomentMatrixCone_eq_inf_hankelSubspace
    (plantedMomentMatrix_mem_pseudoMomentMatrixCone d w z)]
  apply SetLike.coe_injective
  change ((((ProperCone.psdCone (HomogeneousIndex (n + 1) d)).toPointedCone).minFace
      (plantedMomentMatrix d w z) :
      PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) :
      Set (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) ∩
      (hankelSubspace (n + 1) d :
        Set (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) = _
  rw [minFace_psdCone_plantedMomentMatrix_inter_hankelSubspace hV hw,
    range_congSymm_inter_hankelSubspace_inter_psdCone_eq_hull hsub hV]

end ConeIntersectionAndMinimalFace

/-! ### Main Theorem: Simplicial regularizability of the pseudo-moment cone -/

section SimplicialRegularizability

/-- Equivalence of simplicial minimal-face identification between
`inhomogPseudoMomentMatrixCone n d` and `pseudoMomentMatrixCone (n + 1) d` under
`homogenizeSymmMatrixEquiv n d`. -/
theorem minFace_inhomogPseudoMomentMatrixCone_eq_hull_iff {n d s : ℕ}
    (w : Fin s → ℝ) (z : Fin s → Fin n → ℝ) :
    (((inhomogPseudoMomentMatrixCone n d).minFace
        (∑ i : Fin s, (w i ^ 2) • Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (z i))) :
      PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d))) =
      PointedCone.hull ℝ (Set.range fun i : Fin s ↦
        Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (z i)))) ↔
    (((pseudoMomentMatrixCone (n + 1) d).minFace (plantedMomentMatrix d w z) :
      PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
      PointedCone.hull ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (z i))) := by
  let e := homogenizeSymmMatrixEquiv n d
  let X_in : Matrix.SymmFrobenius (BoundedMultiIndex n d) :=
    ∑ i : Fin s, (w i ^ 2) • Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (z i))
  let H_in : Fin s → Matrix.SymmFrobenius (BoundedMultiIndex n d) :=
    fun i ↦ Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (z i))
  have heX : e X_in = plantedMomentMatrix d w z := by
    dsimp only [X_in]; rw [map_sum, plantedMomentMatrix_eq_sum_plantedAtomMatrix]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, homogenizeSymmMatrixEquiv_outerSelf_inhomogMonomialVecLp]
  have hhull : (PointedCone.hull ℝ (Set.range H_in)).map e.toLinearMap =
      PointedCone.hull ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (z i)) := by
    change Submodule.map (e.toLinearMap.restrictScalars ℝ≥0)
        (Submodule.span ℝ≥0 (Set.range H_in)) =
      Submodule.span ℝ≥0 (Set.range fun i : Fin s ↦ plantedAtomMatrix d (z i))
    rw [Submodule.map_span]; congr 1
    change e '' Set.range H_in = Set.range fun i : Fin s ↦ plantedAtomMatrix d (z i)
    rw [← Set.range_comp]; exact congrArg Set.range (funext fun i ↦
      homogenizeSymmMatrixEquiv_outerSelf_inhomogMonomialVecLp d (z i))
  have hface_map :
      (((inhomogPseudoMomentMatrixCone n d).minFace X_in : PointedCone ℝ _).map e.toLinearMap) =
        ((pseudoMomentMatrixCone (n + 1) d).minFace (plantedMomentMatrix d w z) :
          PointedCone ℝ _) := by
    rw [← minFace_map_linearEquiv e (inhomogPseudoMomentMatrixCone n d) X_in,
      map_homogenizeSymmMatrixEquiv_inhomogPseudoMomentMatrixCone, heX]
  refine ⟨fun h ↦ by rw [← hface_map, h, hhull], fun h ↦ ?_⟩
  have hmap_eq :
      (((inhomogPseudoMomentMatrixCone n d).minFace X_in : PointedCone ℝ _).map e.toLinearMap) =
        (PointedCone.hull ℝ (Set.range H_in)).map e.toLinearMap := by rw [hface_map, h, hhull]
  ext M
  have hmem : e M ∈
      (((inhomogPseudoMomentMatrixCone n d).minFace X_in : PointedCone ℝ _).map e.toLinearMap) ↔
      e M ∈ (PointedCone.hull ℝ (Set.range H_in)).map e.toLinearMap := by rw [hmap_eq]
  simpa only [PointedCone.mem_map, LinearEquiv.coe_coe, e.injective.eq_iff, exists_eq_right]
    using hmem

/-- Equivalence of linear independence between `{outerSelf (inhomogMonomialVecLp d (z i))}` and
`{plantedAtomMatrix d (z i)}` under `homogenizeSymmMatrixEquiv n d`. -/
theorem linearIndependent_outerSelf_inhomogMonomialVecLp_iff {n d s : ℕ}
    (z : Fin s → Fin n → ℝ) :
    LinearIndependent ℝ (fun i : Fin s ↦
      Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (z i))) ↔
    LinearIndependent ℝ (fun i : Fin s ↦ plantedAtomMatrix d (z i)) := by
  have hcomp : ((homogenizeSymmMatrixEquiv n d).toLinearMap ∘ fun i : Fin s ↦
      Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (z i))) =
      fun i : Fin s ↦ plantedAtomMatrix d (z i) :=
    funext fun i ↦ homogenizeSymmMatrixEquiv_outerSelf_inhomogMonomialVecLp d (z i)
  rw [← hcomp]
  exact (LinearMap.linearIndependent_iff (homogenizeSymmMatrixEquiv n d).toLinearMap
    (LinearEquiv.ker (homogenizeSymmMatrixEquiv n d))).symm

-- Source: \label{thm:sim:minface-condition}, \eqref{eq:sim:minface-condition}
/-- **Simplicial regularizability of the homogenized pseudo-moment cone (full generic bundle)**:
for `1 ≤ d`, `1 ≤ s`, and
`(s: ℝ) ≤ simplicialAtomBound n d`, generically chosen parameters
`p: Fin s → ℝ × (Fin n → ℝ)` simultaneously satisfy the simplicial minimal-face identity, linear
independence of the planted atoms, and nonvanishing of
all weights `(p i).1`. -/
theorem simplicial_regularizability_pseudoMomentCone_full {n d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    HoldsGenericallyOn Set.univ (fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      ((pseudoMomentMatrixCone (n + 1) d).minFace
          (plantedMomentMatrix d (fun i ↦ (p i).1) (fun i ↦ (p i).2)) :
        PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
        PointedCone.hull ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (p i).2) ∧
      LinearIndependent ℝ (fun i : Fin s ↦ plantedAtomMatrix d (p i).2) ∧
      ∀ i : Fin s, (p i).1 ≠ 0) := by
  have hcomb := HoldsGenericallyOn.and isIrreducibleVariety_univ
    (holdsGenericallyOn_range_congSymm_inf_hankelSubspace hd hs hbound)
    (HoldsGenericallyOn.and isIrreducibleVariety_univ
      (holdsGenericallyOn_injective_vandermondeMomentMatrix
        (le_choose_of_le_simplicialAtomBound hbound))
      (holdsGenericallyOn_weights_ne_zero n s))
  exact hcomb.mono fun _ _ ⟨hsub, hV, hw⟩ ↦
    ⟨minFace_pseudoMomentMatrixCone_plantedMomentMatrix hsub hV hw,
      linearIndependent_plantedAtomMatrix hV, hw⟩

-- Source: \label{thm:sim:minface-condition}
/-- **Simplicial regularizability of the homogenized pseudo-moment cone**: for `1 ≤ d`, `1 ≤ s`, and
`(s: ℝ) ≤ simplicialAtomBound n d`, generically chosen parameters
`p: Fin s → ℝ × (Fin n → ℝ)` satisfy
$\mathrm{minFace}\bigl(\sum_{i=1}^s w_i^2 v_d([1; z_i]) v_d([1; z_i])^\top,
\mathcal{M}_{n+1,2d}^{\mathsf{ps}}\bigr) =
\mathrm{cone}\{v_d([1; z_i]) v_d([1; z_i])^\top\}_{i=1}^s$
with $\{v_d([1; z_i]) v_d([1; z_i])^\top\}_{i=1}^s$ linearly independent. -/
theorem simplicial_regularizability_pseudoMomentCone {n d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    HoldsGenericallyOn Set.univ (fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      ((pseudoMomentMatrixCone (n + 1) d).minFace
          (plantedMomentMatrix d (fun i ↦ (p i).1) (fun i ↦ (p i).2)) :
        PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
        PointedCone.hull ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (p i).2) ∧
      LinearIndependent ℝ (fun i : Fin s ↦ plantedAtomMatrix d (p i).2)) :=
  (simplicial_regularizability_pseudoMomentCone_full hd hs hbound).mono
    fun _ _ ⟨hface, hli, _⟩ ↦ ⟨hface, hli⟩

-- Source: \label{thm:sim:minface-condition}
/-- **Simplicial regularizability of the inhomogeneous pseudo-moment cone (full generic bundle)**:
exact transport of
`simplicial_regularizability_pseudoMomentCone_full` onto `inhomogPseudoMomentMatrixCone n d` and
bounded-degree moment atoms `outerSelf (inhomogMonomialVecLp d (p i).2)`. -/
theorem simplicial_regularizability_inhomogPseudoMomentCone_full {n d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    HoldsGenericallyOn Set.univ (fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      ((inhomogPseudoMomentMatrixCone n d).minFace
          (∑ i : Fin s, ((p i).1 ^ 2) •
            Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) :
        PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d))) =
        PointedCone.hull ℝ (Set.range fun i : Fin s ↦
          Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) ∧
      LinearIndependent ℝ (fun i : Fin s ↦
        Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) ∧
      ∀ i : Fin s, (p i).1 ≠ 0) :=
  (simplicial_regularizability_pseudoMomentCone_full hd hs hbound).mono fun p _ ⟨hface, hli, hw⟩ ↦
    ⟨(minFace_inhomogPseudoMomentMatrixCone_eq_hull_iff
        (fun i ↦ (p i).1) (fun i ↦ (p i).2)).mpr hface,
      (linearIndependent_outerSelf_inhomogMonomialVecLp_iff (fun i ↦ (p i).2)).mpr hli, hw⟩

-- Source: \label{thm:sim:minface-condition}
/-- **Simplicial regularizability of the inhomogeneous pseudo-moment cone**: for `1 ≤ d`, `1 ≤ s`,
and
`(s: ℝ) ≤ simplicialAtomBound n d`, generically chosen parameters
`p: Fin s → ℝ × (Fin n → ℝ)` satisfy
$\mathrm{minFace}\bigl(\sum_{i=1}^s w_i^2 m_d(z_i) m_d(z_i)^\top,
\mathcal{M}_{n+1,2d}^{\mathsf{ps}}\bigr) = \mathrm{cone}\{m_d(z_i) m_d(z_i)^\top\}_{i=1}^s$
with $\{m_d(z_i) m_d(z_i)^\top\}_{i=1}^s$ linearly independent. -/
theorem simplicial_regularizability_inhomogPseudoMomentCone {n d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    HoldsGenericallyOn Set.univ (fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      ((inhomogPseudoMomentMatrixCone n d).minFace
          (∑ i : Fin s, ((p i).1 ^ 2) •
            Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) :
        PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d))) =
        PointedCone.hull ℝ (Set.range fun i : Fin s ↦
          Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) ∧
      LinearIndependent ℝ (fun i : Fin s ↦
        Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2))) :=
  (simplicial_regularizability_inhomogPseudoMomentCone_full hd hs hbound).mono
    fun _ _ ⟨hface, hli, _⟩ ↦ ⟨hface, hli⟩

/-- Euclidean density of the parameter locus satisfying simplicial regularizability, atom linear
independence, and weight nonvanishing whenever `1 ≤ d`, `1 ≤ s`, and
`(s : ℝ) ≤ simplicialAtomBound n d`. -/
theorem dense_simplicial_regularizability_pseudoMomentCone {n d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    Dense {p : Fin s → ℝ × (Fin n → ℝ) |
      ((pseudoMomentMatrixCone (n + 1) d).minFace
          (plantedMomentMatrix d (fun i ↦ (p i).1) (fun i ↦ (p i).2)) :
        PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
        PointedCone.hull ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (p i).2) ∧
      LinearIndependent ℝ (fun i : Fin s ↦ plantedAtomMatrix d (p i).2) ∧
      ∀ i : Fin s, (p i).1 ≠ 0} :=
  (simplicial_regularizability_pseudoMomentCone_full hd hs hbound).dense_euclidean_univ

/-- Existence of nonvanishing weights `w` and atom centers `z` realizing a simplicial minimal face
of dimension `s` inside `pseudoMomentMatrixCone (n + 1) d` whenever `1 ≤ d`, `1 ≤ s`, and
`(s : ℝ) ≤ simplicialAtomBound n d`. -/
theorem exists_plantedMomentMatrix_simplicial_minFace {n d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    ∃ (w : Fin s → ℝ) (z : Fin s → Fin n → ℝ),
      ((pseudoMomentMatrixCone (n + 1) d).minFace (plantedMomentMatrix d w z) :
        PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
        PointedCone.hull ℝ (Set.range fun i : Fin s ↦ plantedAtomMatrix d (z i)) ∧
      LinearIndependent ℝ (fun i : Fin s ↦ plantedAtomMatrix d (z i)) ∧
      ∀ i : Fin s, w i ≠ 0 := by
  obtain ⟨p, -, hp⟩ :=
    (simplicial_regularizability_pseudoMomentCone_full hd hs hbound).exists_mem Set.univ_nonempty
  exact ⟨fun i ↦ (p i).1, fun i ↦ (p i).2, hp⟩

-- Source: \label{tab:exp:sbound}
/-- Concrete intended-domain non-vacuity witness at `(n, d, s) = (3, 2, 2)`: there exist
nonzero weights `w: Fin 2 → ℝ` and points `z: Fin 2 → Fin 3 → ℝ` whose planted moment matrix in
`pseudoMomentMatrixCone 4 2` spans a 2-ray simplicial minimal face. -/
theorem exists_simplicial_minFace_three_two_two :
    ∃ (w : Fin 2 → ℝ) (z : Fin 2 → Fin 3 → ℝ),
      ((pseudoMomentMatrixCone 4 2).minFace (plantedMomentMatrix 2 w z) :
        PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex 4 2))) =
        PointedCone.hull ℝ (Set.range fun i : Fin 2 ↦ plantedAtomMatrix 2 (z i)) ∧
      LinearIndependent ℝ (fun i : Fin 2 ↦ plantedAtomMatrix 2 (z i)) ∧
      ∀ i : Fin 2, w i ≠ 0 := by
  have hfl : ⌊simplicialAtomBound 3 2⌋₊ = 2 := table1_theoretical_bounds.1
  have hnn : 0 ≤ simplicialAtomBound 3 2 := by
    by_contra hneg
    have h0 : ⌊simplicialAtomBound 3 2⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
    omega
  have hbound : ((2 : ℕ) : ℝ) ≤ simplicialAtomBound 3 2 :=
    calc ((2 : ℕ) : ℝ)
        = (⌊simplicialAtomBound 3 2⌋₊ : ℝ) := by rw [hfl]
      _ ≤ simplicialAtomBound 3 2 := Nat.floor_le hnn
  exact exists_plantedMomentMatrix_simplicial_minFace (by decide) (by decide) hbound

end SimplicialRegularizability

end Papers.arxiv_2605_06854
