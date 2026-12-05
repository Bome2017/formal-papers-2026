module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Reizi Higuchi,
   "A Countable Three-Generated Orthomodular Lattice with No $\sigma$-Complete
   Embedding", arXiv:2610.14859, https://arxiv.org/abs/2610.14859. Original paper
   copyright (c) 2026 Joaquim Reizi Higuchi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2610_14859/README.md. -/

public import Papers.arxiv_2610_14859.EuclideanSpace

/-!
# Finite Terms, Shift Orbit, and All-Words Bounds in Euclidean Factors

This module formalizes the finite ortholattice terms $a_N, t_N, X_N$, the infinitude shift
operator $F_N$, and the support-subspace word bounds in the finite-dimensional Euclidean factor
lattices `FactorOML N` for Section 5 of Joaquim Reizi Higuchi, *A Countable Three-Generated
Orthomodular Lattice with No $\sigma$-Complete Embedding* (`arXiv:2610.14859`,
`oml_negative_preprint.tex`), derived under standard Lean axioms.

Working directly with `Ortholattice.sasakiProj` and `Ortholattice.sasakiWord` over the generator
set `{genP N, genQ N, genR N}` from `Papers.arxiv_2610_14859.EuclideanSpace`, we verify the
explicit line formulas $a_N = \mathbb{R}(e_0, 0)$, $t_N = \mathbb{R}(e_{N-1}, 0)$, and
$X_N = \mathbb{R}(u_N, 0)$ (including the boundary case $N = 1$), the scalar projection identity
$P_{a_N} P_{X_N}(e_{N-1}, 0) = (e_0 / N, 0)$, the Sasaki identity $\pi_{a_N}\pi_{X_N}(t_N) = a_N$,
the distinctness of iterates $F_N^n(a_N)$ for $n < N$, and the support bound
`sasakiWord w (termT N) ≤ supportSubspace N ((N : ℕ) - 1 - w.length)`, yielding orthogonality
`sasakiWord w (termT N) ≤ (termA N)ᶜ` whenever `w.length + 2 ≤ (N : ℕ)`.

## Main declarations

- `termA`, `termT`, `termX`, `termA_eq_line`, `termT_eq_line`, `termX_eq_line`,
  `starProjection_termA_termX_lastBasisVec`, `sasakiProj_termA_termX_termT`, `termA_ne_bot`,
  `coordinates_one`: coordinate terms $a_N, t_N, X_N$, their rank-one line formulas, the $N = 1$
  edge-case verification, and $\pi_{a_N}\pi_{X_N}(t_N) = a_N \ne \bot$.
- `stepF`, `stepF_basisVec`, `stepF_lastBasisVec`, `stepF_bot`, `stepF_iterate_termA_of_lt`,
  `stepF_iterate_termA_of_le`, `stepF_iterate_termA_ne`: the infinitude shift $F_N$ and pairwise
  distinctness of $F_N^n(a_N)$ for $n < N$.
- `supportSubspace`, `mem_supportSubspace_iff`, `supportSubspace_anti`,
  `termT_le_supportSubspace`, `supportSubspace_one_le_compl_termA`,
  `sasakiProj_genP_supportSubspace`, `sasakiProj_genR_supportSubspace`,
  `sasakiProj_genQ_supportSubspace`, `sasakiWord_termT_le_supportSubspace`,
  `sasakiWord_termT_le_compl_termA`, `coordinates_three_witness`: the support subspaces
  $K_N(\ell)$, all-words orthogonality bound $w(t_N) \le a_N^\perp$ on
  `Ortholattice.sasakiWord` over `{genP N, genQ N, genR N}`, and a non-degenerate $N = 3$ witness.

## Source correspondence

Corresponds to Section 5 of `oml_negative_preprint.tex`:

- : `termA`, `termT`, `termX`.
- : `termA_eq_line`, `termT_eq_line`, `termX_eq_line`,
  `sasakiProj_termA_termX_termT`, `termA_ne_bot`, `coordinates_one`.
- : `starProjection_termA_termX_lastBasisVec`.
- : `stepF`, `stepF_basisVec`, `stepF_lastBasisVec`, `stepF_bot`,
  `stepF_iterate_termA_of_lt`, `stepF_iterate_termA_of_le`, `stepF_iterate_termA_ne`.
- : `supportSubspace`, `mem_supportSubspace_iff`, `supportSubspace_anti`,
  `termT_le_supportSubspace`, `supportSubspace_one_le_compl_termA`,
  `sasakiProj_genP_supportSubspace`, `sasakiProj_genR_supportSubspace`,
  `sasakiProj_genQ_supportSubspace`, `sasakiWord_termT_le_supportSubspace`,
  `sasakiWord_termT_le_compl_termA`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14859

open scoped InnerProductSpace RealInnerProductSpace
open Ortholattice

section CoordinateTerms

/-- The endpoint term $a_N = \pi_{p_N}\pi_{r_N}(p_N' \wedge q_N') \in M_N$. -/
noncomputable def termA (N : ℕ+) : FactorOML N :=
  sasakiProj (genP N) (sasakiProj (genR N) ((genP N)ᶜ ⊓ (genQ N)ᶜ))

/-- Definitional equality unfolding `termA`. -/
lemma termA_def (N : ℕ+) :
    termA N = sasakiProj (genP N) (sasakiProj (genR N) ((genP N)ᶜ ⊓ (genQ N)ᶜ)) := by rfl

/-- The terminal line term $t_N = p_N \wedge q_N \in M_N$. -/
noncomputable def termT (N : ℕ+) : FactorOML N := genP N ⊓ genQ N

/-- Definitional equality unfolding `termT`. -/
lemma termT_def (N : ℕ+) : termT N = genP N ⊓ genQ N := by rfl

/-- The global diagonal line term $X_N = \pi_{p_N}(((q_N \wedge t_N') \vee r_N)') \in M_N$. -/
noncomputable def termX (N : ℕ+) : FactorOML N :=
  sasakiProj (genP N) (((genQ N ⊓ (termT N)ᶜ) ⊔ genR N)ᶜ)

/-- Definitional equality unfolding `termX`. -/
lemma termX_def (N : ℕ+) :
    termX N = sasakiProj (genP N) (((genQ N ⊓ (termT N)ᶜ) ⊔ genR N)ᶜ) := by rfl

/-- Coordinate evaluation: $t_N = \mathbb{R}(e_{N-1}, 0)$ for all $N \in \mathbb{N}^+$. -/
theorem termT_eq_line (N : ℕ+) :
    termT N = lineSubspace N (pairVec N (lastBasisVec N) 0) := by
  apply SetLike.ext
  intro v
  rw [termT_def, ClosedSubmodule.mem_inf, mem_genP, mem_genQ, mem_lineSubspace]
  constructor
  · rintro ⟨hsnd, hq⟩
    rw [hsnd, eq_comm] at hq
    have hker : v.fst ∈ LinearMap.ker (shiftMap N).toLinearMap := hq
    rw [ker_shiftMap, Submodule.mem_span_singleton] at hker
    rcases hker with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← pairVec_fst_snd N v, hsnd, ← hc, pairVec_smul, smul_zero]
  · rintro ⟨c, rfl⟩
    simp [shiftMap_lastBasisVec]

/-- Coordinate evaluation: $a_N = \mathbb{R}(e_0, 0)$ for all $N \in \mathbb{N}^+$. -/
theorem termA_eq_line (N : ℕ+) :
    termA N = lineSubspace N (pairVec N (firstBasisVec N) 0) := by
  have hmeet : (genP N)ᶜ ⊓ (genQ N)ᶜ = lineSubspace N (pairVec N 0 (firstBasisVec N)) := by
    apply SetLike.ext
    intro v
    rw [ClosedSubmodule.mem_inf, mem_compl_genP_iff, mem_compl_genQ_iff, mem_lineSubspace]
    constructor
    · rintro ⟨hfst, hq⟩
      rw [hfst, eq_comm, neg_eq_zero] at hq
      have hker : v.snd ∈ LinearMap.ker (shiftAdj N).toLinearMap := hq
      rw [ker_shiftAdj, Submodule.mem_span_singleton] at hker
      rcases hker with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← pairVec_fst_snd N v, hfst, ← hc, pairVec_smul, smul_zero]
    · rintro ⟨c, rfl⟩
      simp
  rw [termA_def, hmeet, sasakiProj_lineSubspace, starProjection_genR, zero_add,
    sasakiProj_lineSubspace, starProjection_genP]
  have hsmul : pairVec N ((2 : ℝ)⁻¹ • firstBasisVec N) 0 =
      (2 : ℝ)⁻¹ • pairVec N (firstBasisVec N) 0 := by simp
  rw [hsmul]
  exact lineSubspace_smul N (by norm_num) (pairVec N (firstBasisVec N) 0)

private lemma onesVec_sub_shiftAdj_onesVec (N : ℕ+) :
    onesVec N - shiftAdj N (onesVec N) = lastBasisVec N := by
  ext i
  simp only [PiLp.sub_apply, onesVec_apply, shiftAdj_apply, lastBasisVec_apply]
  by_cases hi : (i : ℕ) + 1 < (N : ℕ)
  · have hne : (i : ℕ) ≠ (N : ℕ) - 1 := by omega
    simp only [hi, ↓reduceDIte, hne, ↓reduceIte, sub_self]
  · have heq : (i : ℕ) = (N : ℕ) - 1 := by have := i.isLt; omega
    simp only [hi, ↓reduceDIte]
    simp only [heq, ↓reduceIte, sub_zero]

/-- Coordinate evaluation: $X_N = \mathbb{R}(u_N, 0)$ for all $N \in \mathbb{N}^+$. -/
theorem termX_eq_line (N : ℕ+) :
    termX N = lineSubspace N (pairVec N (onesVec N) 0) := by
  have hinner : ((genQ N ⊓ (termT N)ᶜ) ⊔ genR N)ᶜ =
      lineSubspace N (pairVec N (onesVec N) (-onesVec N)) := by
    rw [Ortholattice.compl_sup]
    apply SetLike.ext
    intro v
    rw [ClosedSubmodule.mem_inf, mem_compl_genR_iff, mem_lineSubspace]
    constructor
    · rintro ⟨hvQ, hvsnd⟩
      have hconst : ∀ (i : Fin N) (hi : (i : ℕ) + 1 < (N : ℕ)),
          v.fst i = v.fst ⟨(i : ℕ) + 1, hi⟩ := by
        intro i hi
        let w : PairSpace N := pairVec N (basisVec N i) (basisVec N ⟨(i : ℕ) + 1, hi⟩)
        have hwQ : w ∈ genQ N := by simp [w, shiftMap_basisVec_succ N i hi]
        have hwT : w ∈ (termT N)ᶜ := by
          rw [termT_eq_line, ClosedSubmodule.compl_eq_orthogonal, ClosedSubmodule.mem_orthogonal]
          intro u hu
          rcases (mem_lineSubspace N _ _).mp hu with ⟨c, rfl⟩
          have hne : (i : ℕ) ≠ (N : ℕ) - 1 := by omega
          simp [w, hne]
        rw [ClosedSubmodule.compl_eq_orthogonal, ClosedSubmodule.mem_orthogonal] at hvQ
        have h0 := hvQ w ⟨hwQ, hwT⟩
        rw [pairSpace_inner_eq] at h0
        have hsum : v.fst i - v.fst ⟨(i : ℕ) + 1, hi⟩ = 0 := by
          simpa [w, hvsnd, sub_eq_add_neg] using h0
        exact sub_eq_zero.mp hsum
      have halleq : ∀ k : ℕ, ∀ hk : k < (N : ℕ), v.fst ⟨k, hk⟩ = v.fst ⟨0, N.pos⟩ := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          have hm' : m < (N : ℕ) := Nat.lt_of_succ_lt hm
          rw [← hconst ⟨m, hm'⟩ hm]
          exact ih hm'
      let c : ℝ := v.fst ⟨0, N.pos⟩
      refine ⟨c, ?_⟩
      have hfst : c • onesVec N = v.fst := by
        ext i
        simp [c, smul_eq_mul, halleq (i : ℕ) i.isLt]
      have hsnd : c • (-onesVec N) = v.snd := by
        rw [smul_neg, hfst, hvsnd, neg_neg]
      rw [pairVec_smul, hfst, hsnd, pairVec_fst_snd]
    · rintro ⟨c, rfl⟩
      refine ⟨?_, by simp⟩
      rw [ClosedSubmodule.compl_eq_orthogonal, ClosedSubmodule.mem_orthogonal]
      intro w hw
      have hwQ : w ∈ genQ N := hw.1
      have hwT : w ∈ (termT N)ᶜ := hw.2
      rw [mem_genQ] at hwQ
      rw [termT_eq_line, ClosedSubmodule.compl_eq_orthogonal,
        ClosedSubmodule.mem_orthogonal] at hwT
      have hwlast : ⟪pairVec N (lastBasisVec N) 0, w⟫_ℝ = 0 :=
        hwT _ (mem_lineSubspace_self N _)
      rw [pairSpace_inner_eq, pairVec_fst, pairVec_snd, inner_zero_left, add_zero,
        inner_lastBasisVec_left] at hwlast
      rw [pairSpace_inner_eq, pairVec_smul, pairVec_fst, pairVec_snd, hwQ, inner_smul_right,
        inner_smul_right, inner_neg_right, inner_shiftMap_left, ← mul_add, ← sub_eq_add_neg,
        ← inner_sub_right, onesVec_sub_shiftAdj_onesVec, inner_lastBasisVec_right, hwlast,
        mul_zero]
  rw [termX_def, hinner, sasakiProj_lineSubspace, starProjection_genP]

/-- Scalar identity: $P_{a_N}(P_{X_N}(e_{N-1}, 0)) = (e_0 / N, 0)$ for every
$N \in \mathbb{N}^+$. -/
theorem starProjection_termA_termX_lastBasisVec (N : ℕ+) :
    (termA N).toSubmodule.starProjection
      ((termX N).toSubmodule.starProjection (pairVec N (lastBasisVec N) 0)) =
        pairVec N ((N : ℝ)⁻¹ • firstBasisVec N) 0 := by
  rw [termX_eq_line, starProjection_lineSubspace, termA_eq_line, starProjection_lineSubspace]
  have hnormX : ‖pairVec N (onesVec N) 0‖ ^ 2 = (N : ℝ) := by
    rw [← real_inner_self_eq_norm_sq (pairVec N (onesVec N) 0)]
    simp only [pairVec_inner, inner_onesVec_self, inner_zero_left, add_zero]
  have hinnerX : ⟪pairVec N (onesVec N) 0, pairVec N (lastBasisVec N) 0⟫_ℝ = 1 := by
    simp [real_inner_comm]
  have hnormA : ‖pairVec N (firstBasisVec N) 0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq (pairVec N (firstBasisVec N) 0)]
    simp only [pairVec_inner, inner_firstBasisVec_left, firstBasisVec_apply, ite_true,
      inner_zero_left, add_zero]
  rw [hnormX, hinnerX, one_div, pairVec_smul, smul_zero, hnormA, div_one]
  simp [inner_smul_right]

/-- Sasaki projection identity $\pi_{a_N}(\pi_{X_N}(t_N)) = a_N$ in `FactorOML N`. -/
theorem sasakiProj_termA_termX_termT (N : ℕ+) :
    sasakiProj (termA N) (sasakiProj (termX N) (termT N)) = termA N := by
  rw [termT_eq_line, sasakiProj_lineSubspace, sasakiProj_lineSubspace,
    starProjection_termA_termX_lastBasisVec]
  have hsmul : pairVec N ((N : ℝ)⁻¹ • firstBasisVec N) 0 =
      (N : ℝ)⁻¹ • pairVec N (firstBasisVec N) 0 := by simp
  have hinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr N.ne_zero)
  rw [hsmul, lineSubspace_smul N hinv, ← termA_eq_line]

/-- At every coordinate $N \in \mathbb{N}^+$, the endpoint line $a_N$ is nonzero. -/
theorem termA_ne_bot (N : ℕ+) : termA N ≠ ⊥ := by
  rw [termA_eq_line]
  apply lineSubspace_ne_bot
  intro h
  rw [pairVec_eq_zero] at h
  exact firstBasisVec_ne_zero N h.1

/-- Edge-case verification at $N = 1$: `termA 1`, `termT 1`, `termX 1`, `genP 1`, and `genQ 1`
all collapse to the same nonzero line. -/
theorem coordinates_one :
    termA 1 = termT 1 ∧ termT 1 = termX 1 ∧ termA 1 = genP 1 ∧ genP 1 = genQ 1 ∧
      termA 1 ≠ ⊥ := by
  have hfl : firstBasisVec 1 = lastBasisVec 1 := by
    simp [firstBasisVec_def, lastBasisVec_def]
  have hfo : onesVec 1 = firstBasisVec 1 := by
    ext i
    have hi : (i : ℕ) = 0 := Nat.lt_one_iff.mp i.isLt
    simp [hi]
  have hshift : ∀ x : CoordSpace 1, shiftMap 1 x = 0 := by
    intro x
    ext i
    have hi : (i : ℕ) = 0 := Nat.lt_one_iff.mp i.isLt
    simp [hi]
  have hgenP : genP 1 = lineSubspace 1 (pairVec 1 (firstBasisVec 1) 0) := by
    apply SetLike.ext
    intro v
    rw [mem_genP, mem_lineSubspace]
    constructor
    · intro hsnd
      refine ⟨v.fst ⟨0, (1 : ℕ+).pos⟩, ?_⟩
      rw [pairVec_smul, smul_zero, ← pairVec_fst_snd 1 v, hsnd, pairVec_inj]
      refine ⟨?_, rfl⟩
      conv_rhs => rw [coordSpace_eq_sum_basisVec 1 v.fst]
      symm
      rw [firstBasisVec_def]
      refine Finset.sum_eq_single (a := (⟨0, (1 : ℕ+).pos⟩ : Fin (1 : ℕ+)))
        (fun i _ hi ↦ ?_) (fun h ↦ ?_)
      · exact absurd (Fin.ext (Nat.lt_one_iff.mp i.isLt)) hi
      · exact absurd (Finset.mem_univ _) h
    · rintro ⟨c, rfl⟩
      simp
  have hgenQ : genP 1 = genQ 1 := by
    apply SetLike.ext
    intro v
    rw [mem_genP, mem_genQ, hshift]
  have ha : termA 1 = genP 1 := by rw [termA_eq_line, hgenP]
  have ht : termA 1 = termT 1 := by rw [termA_eq_line, termT_eq_line, hfl]
  have hx : termT 1 = termX 1 := by rw [termT_eq_line, termX_eq_line, ← hfl, hfo]
  exact ⟨ht, hx, ha, hgenQ, termA_ne_bot 1⟩

end CoordinateTerms

section InfinitudeShift

/-- The infinitude shift operator $F_N(x) = \pi_{p_N} \pi_{r_N} \pi_{p_N'} \pi_{q_N}(x)$ on
`FactorOML N`. -/
noncomputable def stepF (N : ℕ+) (x : FactorOML N) : FactorOML N :=
  sasakiProj (genP N) (sasakiProj (genR N) (sasakiProj (genP N)ᶜ (sasakiProj (genQ N) x)))

/-- Definitional equality unfolding `stepF`. -/
lemma stepF_def (N : ℕ+) (x : FactorOML N) :
    stepF N x =
      sasakiProj (genP N)
        (sasakiProj (genR N) (sasakiProj (genP N)ᶜ (sasakiProj (genQ N) x))) := by rfl

/-- On standard basis lines with $i + 1 < N$, `stepF N` advances the basis index by $1$. -/
theorem stepF_basisVec (N : ℕ+) (i : Fin N) (hi : (i : ℕ) + 1 < (N : ℕ)) :
    stepF N (lineSubspace N (pairVec N (basisVec N i) 0)) =
      lineSubspace N (pairVec N (basisVec N ⟨(i : ℕ) + 1, hi⟩) 0) := by
  rw [stepF_def, sasakiProj_lineSubspace, starProjection_genQ_basisVec_of_lt N i hi,
    lineSubspace_smul N (by norm_num), sasakiProj_lineSubspace,
    starProjection_compl_genP, sasakiProj_lineSubspace, starProjection_genR, zero_add]
  have hsmul : pairVec N ((2 : ℝ)⁻¹ • basisVec N ⟨(i : ℕ) + 1, hi⟩)
      ((2 : ℝ)⁻¹ • basisVec N ⟨(i : ℕ) + 1, hi⟩) =
      (2 : ℝ)⁻¹ • pairVec N (basisVec N ⟨(i : ℕ) + 1, hi⟩)
        (basisVec N ⟨(i : ℕ) + 1, hi⟩) := by simp
  rw [hsmul, lineSubspace_smul N (by norm_num), sasakiProj_lineSubspace, starProjection_genP]

/-- `stepF N` annihilates the terminal basis line $\mathbb{R}(e_{N-1}, 0)$. -/
theorem stepF_lastBasisVec (N : ℕ+) :
    stepF N (lineSubspace N (pairVec N (lastBasisVec N) 0)) = ⊥ := by
  rw [stepF_def, sasakiProj_lineSubspace, starProjection_genQ_lastBasisVec,
    sasakiProj_lineSubspace, starProjection_compl_genP, pairVec_zero, lineSubspace_zero,
    Ortholattice.sasakiProj_bot, Ortholattice.sasakiProj_bot]

/-- `stepF N` fixes `⊥`. -/
@[simp]
theorem stepF_bot (N : ℕ+) : stepF N ⊥ = ⊥ := by
  simp [stepF_def]

/-- For $n < N$, the $n$-fold iterate $F_N^n(a_N)$ equals the basis line $\mathbb{R}(e_n, 0)$. -/
theorem stepF_iterate_termA_of_lt (N : ℕ+) (n : ℕ) (hn : n < (N : ℕ)) :
    (stepF N)^[n] (termA N) = lineSubspace N (pairVec N (basisVec N ⟨n, hn⟩) 0) := by
  induction n with
  | zero =>
    simpa [firstBasisVec_def] using termA_eq_line N
  | succ k ih =>
    have hk : k < (N : ℕ) := Nat.lt_of_succ_lt hn
    rw [Function.iterate_succ_apply', ih hk, stepF_basisVec N ⟨k, hk⟩ hn]

/-- For $n \ge N$, the $n$-fold iterate $F_N^n(a_N)$ collapses to $\bot$. -/
theorem stepF_iterate_termA_of_le (N : ℕ+) (n : ℕ) (hn : (N : ℕ) ≤ n) :
    (stepF N)^[n] (termA N) = ⊥ := by
  induction n with
  | zero =>
    exfalso
    exact absurd N.pos (by omega)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hk : k < (N : ℕ)
    · have hk_eq : k = (N : ℕ) - 1 := by omega
      have hfin : (⟨k, hk⟩ : Fin N) = ⟨(N : ℕ) - 1, Nat.sub_lt N.pos Nat.one_pos⟩ :=
        Fin.ext hk_eq
      rw [stepF_iterate_termA_of_lt N k hk, hfin, ← lastBasisVec_def, stepF_lastBasisVec]
    · rw [ih (by omega), stepF_bot]

/-- Distinct iterates $F_N^m(a_N)$ and $F_N^n(a_N)$ are distinct in $M_N$ whenever
$\max(m, n) < N$. -/
theorem stepF_iterate_termA_ne (N : ℕ+) {m n : ℕ} (hmn : m ≠ n) (hmax : max m n < (N : ℕ)) :
    (stepF N)^[m] (termA N) ≠ (stepF N)^[n] (termA N) := by
  have hm : m < (N : ℕ) := lt_of_le_of_lt (le_max_left m n) hmax
  have hn : n < (N : ℕ) := lt_of_le_of_lt (le_max_right m n) hmax
  rw [stepF_iterate_termA_of_lt N m hm, stepF_iterate_termA_of_lt N n hn]
  intro heq
  have hmem : pairVec N (basisVec N ⟨m, hm⟩) 0 ∈
      lineSubspace N (pairVec N (basisVec N ⟨n, hn⟩) 0) :=
    heq ▸ mem_lineSubspace_self N _
  rcases (mem_lineSubspace N _ _).mp hmem with ⟨c, hc⟩
  rw [pairVec_smul, pairVec_inj] at hc
  have hcoord := congr_fun (congr_arg WithLp.ofLp hc.1) ⟨m, hm⟩
  simp only [PiLp.smul_apply, smul_eq_mul, basisVec_apply, ↓reduceIte, Fin.ext_iff] at hcoord
  simp [hmn] at hcoord

end InfinitudeShift

section SupportBounds

/-- The support subspace $K_N(\ell) = \mathrm{span}\{(e_i, 0), (0, e_i) : \ell \le i < N\} \in
M_N$. -/
noncomputable def supportSubspace (N : ℕ+) (ℓ : ℕ) : FactorOML N :=
  ClosedSubmodule.ofSubmodule
    (Submodule.span ℝ
      ({pairVec N (basisVec N i) 0 | (i : Fin N) (_ : ℓ ≤ (i : ℕ))} ∪
       {pairVec N 0 (basisVec N i) | (i : Fin N) (_ : ℓ ≤ (i : ℕ))}))

/-- Definitional equality unfolding `supportSubspace`. -/
lemma supportSubspace_def (N : ℕ+) (ℓ : ℕ) :
    supportSubspace N ℓ =
      ClosedSubmodule.ofSubmodule
        (Submodule.span ℝ
          ({pairVec N (basisVec N i) 0 | (i : Fin N) (_ : ℓ ≤ (i : ℕ))} ∪
           {pairVec N 0 (basisVec N i) | (i : Fin N) (_ : ℓ ≤ (i : ℕ))})) := by rfl

private lemma mem_supportSubspace_iff_fst_snd (N : ℕ+) (ℓ : ℕ) (v : PairSpace N) :
    v ∈ supportSubspace N ℓ ↔ ∀ i : Fin N, (i : ℕ) < ℓ → v.fst i = 0 ∧ v.snd i = 0 := by
  let S : Submodule ℝ (PairSpace N) :=
    { carrier := { u | ∀ i : Fin N, (i : ℕ) < ℓ → u.fst i = 0 ∧ u.snd i = 0 }
      zero_mem' := fun _ _ ↦ ⟨rfl, rfl⟩
      add_mem' := fun {a b} ha hb i hi ↦ by
        simp [(ha i hi).1, (hb i hi).1, (ha i hi).2, (hb i hi).2]
      smul_mem' := fun c {a} ha i hi ↦ by
        simp [(ha i hi).1, (ha i hi).2] }
  constructor
  · intro hv
    have hle : (supportSubspace N ℓ).toSubmodule ≤ S := by
      rw [supportSubspace_def, ClosedSubmodule.toSubmodule_ofSubmodule, Submodule.span_le]
      rintro u (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) j hj
      · have hij : j ≠ i := Fin.ne_of_val_ne (by omega)
        simp [hij]
      · have hij : j ≠ i := Fin.ne_of_val_ne (by omega)
        simp [hij]
    exact hle hv
  · intro hv
    rw [supportSubspace_def, ClosedSubmodule.mem_ofSubmodule]
    have hv_sum : v = ∑ i : Fin N,
        (v.fst i • pairVec N (basisVec N i) 0 + v.snd i • pairVec N 0 (basisVec N i)) := by
      let L₁ : CoordSpace N →+ PairSpace N :=
        { toFun := fun x ↦ pairVec N x 0
          map_zero' := rfl
          map_add' := fun a b ↦ by simp }
      let L₂ : CoordSpace N →+ PairSpace N :=
        { toFun := fun y ↦ pairVec N 0 y
          map_zero' := rfl
          map_add' := fun a b ↦ by simp }
      have h1 : pairVec N (∑ i : Fin N, v.fst i • basisVec N i) 0 =
          ∑ i : Fin N, pairVec N (v.fst i • basisVec N i) 0 :=
        map_sum L₁ (fun i ↦ v.fst i • basisVec N i) Finset.univ
      have h2 : pairVec N 0 (∑ i : Fin N, v.snd i • basisVec N i) =
          ∑ i : Fin N, pairVec N 0 (v.snd i • basisVec N i) :=
        map_sum L₂ (fun i ↦ v.snd i • basisVec N i) Finset.univ
      conv_lhs =>
        rw [← pairVec_fst_snd N v, coordSpace_eq_sum_basisVec N v.fst,
          coordSpace_eq_sum_basisVec N v.snd,
          show ∀ x y : CoordSpace N, pairVec N x y = pairVec N x 0 + pairVec N 0 y from
            fun x y ↦ by simp,
          h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hv_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < ℓ
    · simp [(hv i hi).1, (hv i hi).2]
    · have hle : ℓ ≤ (i : ℕ) := Nat.le_of_not_lt hi
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.subset_span (Or.inl ⟨i, hle, rfl⟩)
      · exact Submodule.subset_span (Or.inr ⟨i, hle, rfl⟩)

/-- Coordinate characterization of membership in the support subspace `supportSubspace N ℓ`. -/
theorem mem_supportSubspace_iff (N : ℕ+) (ℓ : ℕ) (x y : CoordSpace N) :
    pairVec N x y ∈ supportSubspace N ℓ ↔ ∀ i : Fin N, (i : ℕ) < ℓ → x i = 0 ∧ y i = 0 := by
  simpa using mem_supportSubspace_iff_fst_snd N ℓ (pairVec N x y)

/-- Support subspaces are antitone in the lower support bound $\ell$. -/
theorem supportSubspace_anti (N : ℕ+) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    supportSubspace N ℓ₂ ≤ supportSubspace N ℓ₁ := by
  intro v hv
  rw [mem_supportSubspace_iff_fst_snd] at hv ⊢
  intro i hi
  exact hv i (lt_of_lt_of_le hi h)

/-- Initial support bound: $t_N \le K_N(N - 1)$. -/
theorem termT_le_supportSubspace (N : ℕ+) :
    termT N ≤ supportSubspace N ((N : ℕ) - 1) := by
  rw [termT_eq_line]
  intro v hv
  rcases (mem_lineSubspace N _ _).mp hv with ⟨c, rfl⟩
  rw [pairVec_smul, smul_zero, mem_supportSubspace_iff]
  intro i hi
  have hne : (i : ℕ) ≠ (N : ℕ) - 1 := ne_of_lt hi
  simp [hne]

/-- Any vector in $K_N(1)$ is orthogonal to $a_N$. -/
theorem supportSubspace_one_le_compl_termA (N : ℕ+) :
    supportSubspace N 1 ≤ (termA N)ᶜ := by
  intro v hv
  rw [mem_supportSubspace_iff_fst_snd] at hv
  have hv0 := hv ⟨0, N.pos⟩ Nat.zero_lt_one
  rw [termA_eq_line, ClosedSubmodule.compl_eq_orthogonal, ClosedSubmodule.mem_orthogonal]
  intro u hu
  rcases (mem_lineSubspace N _ _).mp hu with ⟨c, rfl⟩
  rw [pairVec_smul, pairSpace_inner_eq, pairVec_fst, pairVec_snd, smul_zero, inner_zero_left,
    add_zero, inner_smul_left, inner_firstBasisVec_left, hv0.1, mul_zero]

/-- Sasaki projection onto $p_N$ preserves `supportSubspace N ℓ`. -/
theorem sasakiProj_genP_supportSubspace (N : ℕ+) (ℓ : ℕ) :
    sasakiProj (genP N) (supportSubspace N ℓ) ≤ supportSubspace N ℓ := by
  rw [sasakiProj_le_iff_starProjection]
  intro v hv
  rw [mem_supportSubspace_iff_fst_snd] at hv
  rw [← pairVec_fst_snd N v, starProjection_genP, mem_supportSubspace_iff]
  intro i hi
  exact ⟨(hv i hi).1, rfl⟩

/-- Sasaki projection onto $r_N$ preserves `supportSubspace N ℓ`. -/
theorem sasakiProj_genR_supportSubspace (N : ℕ+) (ℓ : ℕ) :
    sasakiProj (genR N) (supportSubspace N ℓ) ≤ supportSubspace N ℓ := by
  rw [sasakiProj_le_iff_starProjection]
  intro v hv
  rw [mem_supportSubspace_iff_fst_snd] at hv
  rw [← pairVec_fst_snd N v, starProjection_genR, mem_supportSubspace_iff]
  intro i hi
  have h0 := hv i hi
  simp [h0.1, h0.2]

/-- Sasaki projection onto $q_N$ lowers the support threshold of `supportSubspace N ℓ` by at
most $1$. -/
theorem sasakiProj_genQ_supportSubspace (N : ℕ+) (ℓ : ℕ) :
    sasakiProj (genQ N) (supportSubspace N ℓ) ≤ supportSubspace N (ℓ - 1) := by
  rw [sasakiProj_le_iff_starProjection]
  intro v hv
  rw [mem_supportSubspace_iff_fst_snd] at hv
  rw [← pairVec_fst_snd N v, starProjection_genQ, mem_supportSubspace_iff]
  have hq : ∀ j : Fin N, (j : ℕ) < ℓ - 1 → qProjFst N v.fst v.snd j = 0 := by
    intro j hj
    have hj_lt : (j : ℕ) < ℓ := lt_of_lt_of_le hj (Nat.sub_le ℓ 1)
    have hj1_lt : (j : ℕ) + 1 < ℓ := by omega
    simp only [qProjFst_apply]
    split_ifs with hjN
    · rw [(hv j hj_lt).1, (hv ⟨(j : ℕ) + 1, hjN⟩ hj1_lt).2]
      norm_num
    · exact (hv j hj_lt).1
  intro i hi
  refine ⟨hq i hi, ?_⟩
  rw [shiftMap_apply]
  split_ifs with hi0
  · rfl
  · have hi1 : (⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin N).1 < ℓ - 1 := by
      dsimp
      omega
    exact hq ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ hi1

/-- All-words support bound: for every word `w` over `{genP N, genQ N, genR N}` and every
$N \in \mathbb{N}^+$, $w(t_N) \le K_N(N - 1 - |w|)$. -/
theorem sasakiWord_termT_le_supportSubspace (N : ℕ+) (w : List (FactorOML N))
    (hw : ∀ s ∈ w, s ∈ ({genP N, genQ N, genR N} : Set (FactorOML N))) :
    sasakiWord w (termT N) ≤ supportSubspace N ((N : ℕ) - 1 - w.length) := by
  induction w with
  | nil =>
    simpa using termT_le_supportSubspace N
  | cons s w ih =>
    have hw_tail : ∀ t ∈ w, t ∈ ({genP N, genQ N, genR N} : Set (FactorOML N)) :=
      fun t ht ↦ hw t (List.mem_cons_of_mem s ht)
    have hmono : sasakiWord (s :: w) (termT N) ≤
        sasakiProj s (supportSubspace N ((N : ℕ) - 1 - w.length)) := by
      rw [sasakiWord_cons]
      exact sasakiProj_mono s (ih hw_tail)
    have hs := hw s List.mem_cons_self
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl
    · refine hmono.trans ((sasakiProj_genP_supportSubspace N _).trans ?_)
      exact supportSubspace_anti N (Nat.sub_le_sub_left (Nat.le_succ _) _)
    · refine hmono.trans ((sasakiProj_genQ_supportSubspace N _).trans ?_)
      rw [List.length_cons, Nat.sub_sub]
    · refine hmono.trans ((sasakiProj_genR_supportSubspace N _).trans ?_)
      exact supportSubspace_anti N (Nat.sub_le_sub_left (Nat.le_succ _) _)

/-- Orthogonality of every finite word orbit element over `{genP N, genQ N, genR N}` to
`termA N` at sufficiently large coordinates $N \ge |w| + 2$. -/
theorem sasakiWord_termT_le_compl_termA (N : ℕ+) (w : List (FactorOML N))
    (hw : ∀ s ∈ w, s ∈ ({genP N, genQ N, genR N} : Set (FactorOML N)))
    (hN : w.length + 2 ≤ (N : ℕ)) :
    sasakiWord w (termT N) ≤ (termA N)ᶜ := by
  refine (sasakiWord_termT_le_supportSubspace N w hw).trans ?_
  refine (supportSubspace_anti N ?_).trans (supportSubspace_one_le_compl_termA N)
  omega

/-- Non-degenerate sanity witness at $N = 3$: `termA 3 ≠ termT 3`, the shift `stepF 3` moves
`termA 3` while `stepF 3` iterated $3$ times vanishes, and the length-$1$ word `[genQ 3]` maps
`termT 3` into `(termA 3)ᶜ`. -/
theorem coordinates_three_witness :
    termA 3 ≠ termT 3 ∧ stepF 3 (termA 3) ≠ termA 3 ∧
      (stepF 3)^[3] (termA 3) = ⊥ ∧ sasakiWord [genQ 3] (termT 3) ≤ (termA 3)ᶜ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hmem : pairVec 3 (firstBasisVec 3) 0 ∈
        lineSubspace 3 (pairVec 3 (lastBasisVec 3) 0) := by
      rw [← termT_eq_line, ← heq, termA_eq_line]
      exact mem_lineSubspace_self 3 _
    rcases (mem_lineSubspace 3 _ _).mp hmem with ⟨c, hc⟩
    rw [pairVec_smul, pairVec_inj] at hc
    have h0 := congr_fun (congr_arg WithLp.ofLp hc.1) ⟨0, by decide⟩
    simp only [PiLp.smul_apply, smul_eq_mul, lastBasisVec_apply, firstBasisVec_apply] at h0
    norm_num at h0
  · exact stepF_iterate_termA_ne 3 (m := 1) (n := 0) (by decide) (by decide)
  · exact stepF_iterate_termA_of_le 3 3 le_rfl
  · refine sasakiWord_termT_le_compl_termA 3 [genQ 3] ?_ (by decide)
    intro s hs
    simp only [List.mem_singleton] at hs
    simp [hs]

end SupportBounds

end Papers.arxiv_2610_14859
