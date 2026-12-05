module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15531.ErrataDistributedCounterexamples

/-!
# Appendix and Graph Formalization Notes Counterexamples

Genuine-carrier counterexamples on `ℝ` and `PiLp 2 _ ℝ` demonstrating the remaining mathematical
discrepancies in `final-arxiv.tex` (`arXiv:2601.15531v2`) while satisfying all standing paper
assumptions of the respective statements:

1. `errata_p_FPR_Q_noninjective_M`: the proof of Proposition `\label{p:FPR-Q}`
   (`final-arxiv.tex` L596) claims $\mathbf{M}$ is injective, which can fail under all six clauses
   of Assumption `\label{a:stand}`.
2. `errata_l_aux_i_not_monotone`: Lemma `\label{l:aux}`(i) (`final-arxiv.tex` L1030–1048) fails
   to yield a monotone operator $\mathcal{S}$ when $P$ has negative entries, even under all
   clauses of `\label{a:stand}`.
3. `errata_l_aux_ii_and_p_aux_2_ii_printed_sums`: the printed $\mathbf{x}_i$-sum in Lemma
   `\label{l:aux}`(ii) (`final-arxiv.tex` L1076) and the printed
   $(\sum_{j < i} N_{ij} - d_i)\mathbf{x}_i$ identity in the proof of Proposition
   `\label{p:aux-2}`(ii) (`final-arxiv.tex` L1122) are nonzero under all standing assumptions,
   including nonemptiness of $\mathrm{zer}(\sum A_i + \sum B_j)$.
4. `errata_graph_change_of_variables`: `\eqref{e:graph-change-of-variables}` (`final-arxiv.tex`
   L766) prints $2\gamma, 2\theta, 2\mathbf{z}$ instead of halving and scaling by $2$.

## Main results

- `errata_p_FPR_Q_noninjective_M`
- `errata_l_aux_i_not_monotone`
- `errata_l_aux_ii_and_p_aux_2_ii_printed_sums`
- `errata_graph_change_of_variables`

## References

- `final-arxiv.tex` (`arXiv:2601.15531v2`): lines 596, 766, 1030–1048, 1076, and 1122.
- See `Papers/arxiv_2601_15531/README.md` (`## Formalization Notes`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_15531

open MonotoneOperator

/-! ### 1. Proof Claim of Injectivity of `M` in `p:FPR-Q` (`final-arxiv.tex` L596) -/

section CounterexampleNoninjectiveM

/-- Counterexample to the claim in the proof of Proposition `\label{p:FPR-Q}` (`final-arxiv.tex`
L596, `arXiv:2601.15531v2`) that $\mathbf{M}$ is injective under Assumption `\label{a:stand}`: for
`n = 2, m = 2`, $M = \begin{pmatrix} 1/2 & 1/2 \\ -1/2 & -1/2 \end{pmatrix}$ satisfies all six
clauses of `IsDistFBStand`, yet `kroneckerActLp M` is not injective. -/
theorem errata_p_FPR_Q_noninjective_M :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i _ ↦ if (i : ℕ) = 0 then 1 / 2 else -1 / 2
    IsDistFBStand ce2StandD M ce2StandN ce2StandP ce2StandR ∧
      ¬ Function.Injective (kroneckerActLp (H := ℝ) M) := by
  intro M
  have hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin 2 ↦ (1 : ℝ)} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have hv0 := congr_fun hv 0
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, M,
        Matrix.of_apply, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero, Pi.zero_apply]
        at hv0
      refine ⟨v 0, funext fun i ↦ ?_⟩
      fin_cases i
      · simp
      · simp; linarith
    · rintro ⟨c, rfl⟩
      ext j
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, M]
      norm_num
  have hstand : IsDistFBStand ce2StandD M ce2StandN ce2StandP ce2StandR := by
    refine ⟨hker, ce2Stand_isDistFBStand.transpose_mulVec_P, ce2Stand_isDistFBStand.mulVec_R, ?_,
      ce2Stand_isDistFBStand.sum_N_eq_sum_d, ce2Stand_isDistFBStand.strictlyLowerTriangular_N,
      ce2Stand_isDistFBStand.2.2.2.2.2.2.1, ce2Stand_isDistFBStand.2.2.2.2.2.2.2⟩
    refine posSemidef_two_by_two _ ?_ ?_ ?_ ?_
    · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, ce2StandN_apply, M]
      norm_num
    · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, ce2StandD_apply,
        ce2StandN_apply, M]
      norm_num
    · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, ce2StandD_apply,
        ce2StandN_apply, M]
      norm_num
    · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, ce2StandD_apply,
        ce2StandN_apply, M]
      norm_num
  refine ⟨hstand, fun hinj ↦ ?_⟩
  let u : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![1, -1]
  have hMu : kroneckerActLp (H := ℝ) M u = kroneckerActLp (H := ℝ) M 0 := by
    ext i
    fin_cases i <;> simp [kroneckerActLp_apply, Fin.sum_univ_two, M, u]
  have hu0 := congrArg (fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ x 0) (hinj hMu)
  norm_num [u] at hu0

end CounterexampleNoninjectiveM

/-! ### 2. Negative Entries in `P` in Lemma `l:aux`(i) (`final-arxiv.tex` L1030–1048) -/

section CounterexampleAuxSMatrix

/-- Counterexample to Lemma `\label{l:aux}`(i) (`final-arxiv.tex` L1030–1048,
`arXiv:2601.15531v2`) when $P$ has negative entries: on $n = 4, p = 2, m = 3$, there exists a full
`IsDistFBStand` matrix tuple with
$P = \begin{pmatrix} 0 & 0 \\ 1 & 0 \\ 1 & 2 \\ -1 & -1 \end{pmatrix}$, maximally monotone
$A_i = \{0\}$, and $1$-cocoercive $B_j = \mathrm{Id}$, yet `auxOpS P A B` is not monotone. -/
theorem errata_l_aux_i_not_monotone :
    let G4 : Digraph (Fin 4) := { Adj := fun i j ↦ (j : ℕ) = (i : ℕ) + 1 }
    let e4 : Fin 3 ≃ {q : Fin 4 × Fin 4 // G4.Adj q.1 q.2} :=
      { toFun := fun i ↦ ⟨(Fin.castSucc i, Fin.succ i), by simp [G4]⟩
        invFun := fun q ↦ ⟨(q.1.1 : ℕ), by have := q.2; dsimp [G4] at this; omega⟩
        left_inv := fun i ↦ Fin.ext rfl
        right_inv := fun q ↦ by
          rcases q with ⟨⟨a, b⟩, hab⟩
          dsimp [G4] at hab
          exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hab.symm)) }
    let d := digraphHalfDegree G4
    let M := digraphIncMatrix G4 e4
    let N := digraphInAdjMatrix G4
    let P : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        match (i : ℕ), (j : ℕ) with
        | 1, 0 => 1
        | 2, 0 => 1
        | 2, 1 => 2
        | 3, 0 => -1
        | 3, 1 => -1
        | _, _ => 0
    let R : Matrix (Fin 2) (Fin 4) ℝ :=
      Matrix.of fun j t ↦ if (j : ℕ) = (t : ℕ) then 1 else 0
    let A : Fin 4 → ℝ → Set ℝ := fun _ ↦ ofFun (0 : ℝ → ℝ)
    let B : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    IsDistFBStand d M N P R ∧
      (∀ i, IsMaximalMonotone (A i)) ∧
      (∀ j, IsCocoercive (1 : ℝ)⁻¹ (B j)) ∧
      ¬ IsSetMonotone (auxOpS P A B) := by
  intro G4 e4 d M N P R A B
  have hG4_ord : IsOrderedDigraph G4 := fun i j hij ↦ Fin.lt_def.mpr (by dsimp [G4] at hij; omega)
  have hG4_conn : G4.toSimpleGraphInclusive.Connected := by
    have hadj : ∀ k : Fin 3, G4.toSimpleGraphInclusive.Adj (Fin.castSucc k) (Fin.succ k) :=
      fun k ↦ ⟨Fin.ne_of_lt (by simp), .inl (by simp [G4])⟩
    have hreach0 : ∀ v : Fin 4, G4.toSimpleGraphInclusive.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact (hadj 0).reachable
      · exact (hadj 0).reachable.trans (hadj 1).reachable
      · exact (hadj 0).reachable.trans ((hadj 1).reachable.trans (hadj 2).reachable)
    exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  have hBase := graphFB_isDistFBStand hG4_ord le_rfl hG4_conn e4
    (h := fun i ↦ ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩)
    (fun i hi ↦ by have := i.isLt; simp at hi ⊢; omega)
  have hStand : IsDistFBStand d M N P R := by
    refine ⟨hBase.ker_transpose, ?_, ?_, hBase.posSemidef, hBase.sum_N_eq_sum_d,
      hBase.strictlyLowerTriangular_N, ?_, ?_⟩
    · ext j; fin_cases j <;>
        (simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four, P,
          Matrix.of_apply]; norm_num)
    · ext j; fin_cases j <;>
        (rw [Matrix.mulVec_apply]; simp only [dotProduct, R]; rw [Fin.sum_univ_four]; norm_num)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [P] at hij ⊢
    · intro j t hjt
      fin_cases j <;> fin_cases t <;> simp [R] at hjt ⊢
  refine ⟨hStand, fun _ ↦ isMaximalMonotone_zero, fun _ x y ↦ by simp [B, sq], ?_⟩
  intro hmono
  let q : PiLp 2 (fun _ : Fin 4 ↦ ℝ) := WithLp.toLp 2 ![0, 0, 0, 1]
  let p : PiLp 2 (fun _ : Fin 4 ↦ ℝ) := WithLp.toLp 2 ![-1, -1, -1, -2]
  have hp_mem : p ∈ auxOpS P A B q := by
    let w : PiLp 2 (fun _ : Fin 4 ↦ ℝ) := WithLp.toLp 2 ![0, 0, 0, -2]
    have hw_diag : w ∈ (prodOp fun i : Fin 4 ↦
        if (i : ℕ) + 1 < 4 then opInv (opAdd (A i) (ofFun (auxF P B i)))
        else opAdd (A i) (ofFun (auxF P B i))) q := by
      intro i
      fin_cases i
      · simp [w, q, A, auxF_def]
      · simp [w, q, A, auxF_def, B, P]
      · simp [w, q, A, auxF_def, B, P]
      · change w 3 ∈ opAdd (A 3) (ofFun (auxF P B 3)) (q 3)
        rw [mem_opAdd_iff]
        refine ⟨0, rfl, _, rfl, ?_⟩
        have hf : Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < ((3 : Fin 4) : ℕ)) = {0, 1} := by
          decide
        rw [auxF_def, hf, Finset.sum_pair (by decide)]
        simp [w, q, B, P]
        norm_num
    have hM : auxSkewMatrix 4 = Matrix.of fun i j : Fin 4 ↦
        if (i : ℕ) + 1 < 4 ∧ (j : ℕ) + 1 = 4 then (-1 : ℝ)
        else if (i : ℕ) + 1 = 4 ∧ (j : ℕ) + 1 < 4 then 1
        else 0 := rfl
    refine ⟨w, hw_diag, kroneckerActCLM (H := ℝ) (auxSkewMatrix 4) q, rfl, ?_⟩
    ext i
    rw [PiLp.add_apply, kroneckerActCLM_apply, kroneckerActLp_apply, hM]
    fin_cases i <;> simp [w, q, p, Fin.sum_univ_four]
  have h0_mem : (0 : PiLp 2 (fun _ : Fin 4 ↦ ℝ)) ∈ auxOpS P A B 0 := by
    refine ⟨0, fun i ↦ ?_, 0, by simp, add_zero 0⟩
    fin_cases i <;> simp [A, auxF_def, B]
  have hineq := hmono hp_mem h0_mem
  have hdot : ⟪q - 0, p - 0⟫_ℝ = -2 := by
    rw [sub_zero, sub_zero, PiLp.inner_apply]
    simp [q, p, Fin.sum_univ_four]
  linarith

end CounterexampleAuxSMatrix

/-! ### 3. Printed Sums in `l:aux`(ii) and `p:aux-2`(ii) (`final-arxiv.tex` L1076, L1122) -/

section CounterexampleAuxSums

/-- Counterexample to the printed `x_i`-sum in Lemma `\label{l:aux}`(ii) (`final-arxiv.tex`
L1076, `arXiv:2601.15531v2`) and the printed `\sum_i (\sum_{j < i} N_{ij} - d_i) x_i` identity in
the proof of Proposition `\label{p:aux-2}`(ii) (`final-arxiv.tex` L1122, `arXiv:2601.15531v2`),
satisfying all standing assumptions including nonemptiness of `zer(A₀ + A₁ + B₀)`. -/
theorem errata_l_aux_ii_and_p_aux_2_ii_printed_sums :
    let A : Fin 2 → ℝ → Set ℝ := ![ofFun fun _ ↦ (-1 / 2 : ℝ), ofFun (id : ℝ → ℝ)]
    let B : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    let x := fbResolvent ce2StandD ce2StandM ce2StandN ce2StandP ce2StandR A B 1 0
    let u := auxU ce2StandD ce2StandM ce2StandN ce2StandP ce2StandR A B 1 0
    IsDistFBStand ce2StandD ce2StandM ce2StandN ce2StandP ce2StandR ∧
      (∀ i, IsMaximalMonotone (A i)) ∧
      (∀ j, IsCocoercive (1 : ℝ)⁻¹ (B j)) ∧
      (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin 1, B j x))).Nonempty ∧
      (1 : ℝ)⁻¹ • ∑ i : Fin 2, ce2StandD i • u i -
        (1 : ℝ)⁻¹ • ∑ i : Fin 2, ∑ j ∈ Finset.Iio i, ce2StandN i j • x i = 1 / 3 ∧
      ∑ i : Fin 2, (∑ j ∈ Finset.Iio i, ce2StandN i j - ce2StandD i) • x i = -1 / 6 := by
  intro A B x u
  have hA : ∀ i, IsMaximalMonotone (A i) := fun i ↦ by
    fin_cases i
    · change IsMaximalMonotone (ofFun fun _ : ℝ ↦ (-1 / 2 : ℝ))
      rw [show (fun _ : ℝ ↦ (-1 / 2 : ℝ)) = fun x : ℝ ↦ 0 * x + (-1 / 2) from
        funext fun _ ↦ by ring]
      exact isMaximalMonotone_ofFun_affine 0 (-1 / 2) le_rfl
    · change IsMaximalMonotone (ofFun (id : ℝ → ℝ))
      rw [show (id : ℝ → ℝ) = fun x : ℝ ↦ 1 * x + 0 from
        funext fun x ↦ by change x = 1 * x + 0; ring]
      exact isMaximalMonotone_ofFun_affine 1 0 zero_le_one
  have hB : ∀ j, IsCocoercive (1 : ℝ)⁻¹ (B j) := fun _ x y ↦ by simp [B]
  have hzer :
      (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin 1, B j x))).Nonempty := by
    refine ⟨1 / 2, ?_⟩
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨0, ?_, 0, ?_, add_zero 0⟩
    · rw [mem_opSum_iff]
      refine ⟨![(-1 / 2 : ℝ), 1 / 2], fun i _ ↦ ?_, by simp [Fin.sum_univ_two]; norm_num⟩
      fin_cases i
      · change _ ∈ ofFun (fun _ : ℝ ↦ (-1 / 2 : ℝ)) (1 / 2); rw [mem_ofFun_iff]; simp
      · change _ ∈ ofFun (id : ℝ → ℝ) (1 / 2); rw [mem_ofFun_iff]; simp
    · rw [mem_ofFun_iff]; simp [B]
  have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by ext j; simp
  have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by ext j; fin_cases j <;> simp
  have hN10 : ce2StandN 1 0 = 1 := by simp [ce2StandN_apply]
  have hx₀ : x 0 = 1 := by
    dsimp only [x]
    rw [fbResolvent_apply, fbResolventStep_def, hIio0, Finset.sum_empty]
    simp only [ce2StandD_apply, fbStepP_def, Fin.val_zero,
      show Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 0) = ∅ by ext j; simp,
      Finset.sum_empty, smul_zero, sub_zero, add_zero, A, Matrix.cons_val_zero]
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, resolvent_ofFun_const (by norm_num) _]
    simp
    norm_num
  have hx₁ : x 1 = 2 / 3 := by
    dsimp only [x]
    rw [fbResolvent_apply, fbResolventStep_def, hIio1, Finset.sum_singleton]
    have hP1 : fbStepP ce2StandP ce2StandR B 1 (WithLp.ofLp x) = 0 := by
      simp [fbStepP_def, B]
    dsimp only [x] at hP1
    rw [hx₀, hN10, one_smul, hP1]
    simp only [ce2StandD_apply, smul_zero, sub_zero, A, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, resolvent_ofFun_id (by norm_num)]
    simp
    norm_num
  have hu₀ : u 0 = 0 := by
    dsimp only [u]
    rw [auxU_def, hIio0, Finset.sum_empty, add_zero]
    simp [ce2StandD_apply]
  have hu₁ : u 1 = 2 := by
    dsimp only [u]
    rw [auxU_def, hIio1, Finset.sum_singleton]
    change (ce2StandD 1)⁻¹ • (kroneckerActLp ce2StandM 0 1 + ce2StandN 1 0 • x 0) = 2
    rw [hx₀, hN10]
    simp [ce2StandD_apply]
  refine ⟨ce2Stand_isDistFBStand, hA, hB, hzer, ?_, ?_⟩
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, hIio0, hIio1, Finset.sum_empty, Finset.sum_singleton]
    simp [ce2StandD_apply, ce2StandN_apply, hu₀, hu₁, hx₁]
    norm_num
  · rw [Fin.sum_univ_two, hIio0, hIio1, Finset.sum_empty, Finset.sum_singleton]
    simp [ce2StandD_apply, ce2StandN_apply, hx₀, hx₁]
    norm_num

end CounterexampleAuxSums

/-! ### 4. Graph Change of Variables `\eqref{e:graph-change-of-variables}` (L766) -/

section CounterexampleGraphEquations

/-- Counterexample to the printed change of variables `\eqref{e:graph-change-of-variables}`
(`final-arxiv.tex` L766, `arXiv:2601.15531v2`): on `dyDigraph` (`n = 2`), substituting
`(2θ, 2γ, 2z)` into `fbResolvent` and `fbOp` at half-degrees `d_i = κ_i / 2` disagrees with
`graphFBResolvent` and `graphFBOp`. -/
theorem errata_graph_change_of_variables :
    let A : Fin 2 → ℝ → Set ℝ := ![ofFun (id : ℝ → ℝ), ofFun (0 : ℝ → ℝ)]
    let B : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    let z : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    graphFBResolvent dyDigraph dyDigraph dyArcEquiv dyPred A B 1 z 0 ≠
      fbResolvent (digraphHalfDegree dyDigraph) (digraphIncMatrix dyDigraph dyArcEquiv)
        (digraphInAdjMatrix dyDigraph) (graphMatrixP 2) (graphMatrixR 2 dyPred) A B 2 ((2 : ℝ) • z)
        0 ∧
    graphFBOp dyDigraph dyDigraph dyArcEquiv dyPred A B 1 1 z 0 ≠
      fbOp (digraphHalfDegree dyDigraph) (digraphIncMatrix dyDigraph dyArcEquiv)
        (digraphInAdjMatrix dyDigraph) (graphMatrixP 2) (graphMatrixR 2 dyPred) A B 2 2
        ((2 : ℝ) • z) 0 := by
  intro A B z
  have hg0 : graphFBResolvent dyDigraph dyDigraph dyArcEquiv dyPred A B 1 z 0 = 1 / 2 := by
    rw [show z = dyPiEquiv ℝ 1 from rfl, graphFBResolvent_dyDigraph_zero]
    rw [dyX₁_def]
    have hres := resolvent_ofFun_id one_pos 1
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at hres
    simpa [A] using hres
  have hg1 : graphFBResolvent dyDigraph dyDigraph dyArcEquiv dyPred A B 1 z 1 = 0 := by
    rw [show z = dyPiEquiv ℝ 1 from rfl, graphFBResolvent_dyDigraph_one, dyX₂_def, dyX₁_def]
    have hx₁ : resolvent (ofFun (id : ℝ → ℝ)) 1 1 = 1 / 2 := by
      have hres := resolvent_ofFun_id one_pos 1
      rw [show (1 : ℝ) + 1 = 2 by norm_num] at hres
      simpa using hres
    simp only [smul_zero, sub_zero]
    rw [hx₁, resolvent_ofFun_zero one_pos]
    norm_num
  have hf0 : fbResolvent (digraphHalfDegree dyDigraph) (digraphIncMatrix dyDigraph dyArcEquiv)
      (digraphInAdjMatrix dyDigraph) (graphMatrixP 2) (graphMatrixR 2 dyPred) A B 2
      ((2 : ℝ) • z) 0 = 4 / 5 := by
    rw [fbResolvent_apply, fbResolventStep_def]
    have hd0 : digraphHalfDegree dyDigraph 0 = 1 / 2 := by
      rw [digraphHalfDegree_def, digraphDegree_dyDigraph_zero]
    have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by ext j; simp
    rw [hIio0, Finset.sum_empty]
    simp only [hd0, fbStepP_def, Fin.val_zero,
      show Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 0) = ∅ by ext j; simp,
      Finset.sum_empty, smul_zero, sub_zero, add_zero, A, Matrix.cons_val_zero]
    rw [show (2 : ℝ) / (1 / 2) = 4 by norm_num, resolvent_ofFun_id (by norm_num)]
    simp [kroneckerActLp_apply, digraphIncMatrix_apply, z]
    norm_num
  have hf1 : fbResolvent (digraphHalfDegree dyDigraph) (digraphIncMatrix dyDigraph dyArcEquiv)
      (digraphInAdjMatrix dyDigraph) (graphMatrixP 2) (graphMatrixR 2 dyPred) A B 2
      ((2 : ℝ) • z) 1 = -12 / 5 := by
    rw [fbResolvent_apply, fbResolventStep_def]
    have hd1 : digraphHalfDegree dyDigraph 1 = 1 / 2 := by
      rw [digraphHalfDegree_def, digraphDegree_dyDigraph_one]
    have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by ext j; fin_cases j <;> simp
    have hsumN : ∑ j ∈ Finset.Iio (1 : Fin 2), digraphInAdjMatrix dyDigraph 1 j •
        (fbResolvent (digraphHalfDegree dyDigraph) (digraphIncMatrix dyDigraph dyArcEquiv)
          (digraphInAdjMatrix dyDigraph) (graphMatrixP 2) (graphMatrixR 2 dyPred) A B 2
          ((2 : ℝ) • z)).ofLp j = 4 / 5 := by
      rw [hIio1, Finset.sum_singleton]
      have hadj01 : dyDigraph.Adj 0 1 := ⟨rfl, rfl⟩
      classical
      rw [digraphInAdjMatrix_apply]
      simp only [hadj01, ↓reduceIte, hf0, one_smul]
    have hP : fbStepP (graphMatrixP 2) (graphMatrixR 2 dyPred) B 1
        (fbResolvent (digraphHalfDegree dyDigraph) (digraphIncMatrix dyDigraph dyArcEquiv)
          (digraphInAdjMatrix dyDigraph) (graphMatrixP 2) (graphMatrixR 2 dyPred) A B 2
          ((2 : ℝ) • z)).ofLp = 0 := by
      simp [fbStepP_def, B]
    rw [hd1, hsumN, hP]
    simp only [smul_zero, sub_zero, A, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (2 : ℝ) / (1 / 2) = 4 by norm_num, resolvent_ofFun_zero (by norm_num)]
    simp [kroneckerActLp_apply, digraphIncMatrix_apply, z]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hg0, hf0]; norm_num
  · rw [graphFBOp_apply, fbOp_apply, Fin.sum_univ_two, Fin.sum_univ_two, hg0, hg1, hf0, hf1]
    simp [digraphIncMatrix_apply, z]
    norm_num

end CounterexampleGraphEquations

end Papers.arxiv_2601_15531
