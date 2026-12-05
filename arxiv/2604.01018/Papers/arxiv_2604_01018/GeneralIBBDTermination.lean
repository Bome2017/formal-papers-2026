module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyungduk Moon, Kangbok Lee, Loïc Paulevé,
   "A Bilevel Integer Programming Approach for the Synchronous Attractor Control Problem",
   arXiv:2604.01018, https://arxiv.org/abs/2604.01018. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01018.GeneralIBBD

/-!
# Decomposed IBBD Cutting-Plane Termination and Witnesses (`arXiv:2604.01018`)

Formalizes the decomposed subproblem validity, finite cutting-plane convergence (via
`Optimization.cuttingPlane_finite_termination`), global optimality certification upon termination,
and concrete non-vacuity witnesses on `Fin 1` and `Fin 2` for general infeasibility-based Benders
decomposition (IBBD) from Definition `\label{def:ibbd}` and Appendix A of Moon, Lee, and Paulevé
(`ijoc_main.tex`, `arXiv:2604.01018`).

## Main declarations

- **Decomposed IBBD validity and finite termination**:
  `IBBD.BilevelIP.isUpperFeasible_iff_forall_mem_subCut`,
  `IBBD.BilevelIP.ibbd_cuttingPlane_finite_termination`,
  `IBBD.BilevelIP.isMinOn_of_ibbd_termination`.
- **Non-vacuity witnesses**: `IBBD.exists_nontrivial_bilevelIP_ibbd_witness`,
  `IBBD.exists_nontrivial_highPointFeasible_not_isUpperFeasible`,
  `IBBD.exists_nontrivial_ibbd_cuttingPlane_witness`.

## Source correspondence

Corresponds to `ijoc_main.tex` (`arXiv:2604.01018`):

- Definition `\label{def:ibbd}` (lines 775–786): decomposed subproblem cut validity and finite
  termination (iii).
- Appendix A `\label{appendix:general-ibbd}` (lines 1699–1736): decomposed IBBD framework.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_01018

namespace IBBD

open scoped Matrix

/-! ### 3. Decomposed IBBD cutting-plane validity and finite termination -/

namespace BilevelIP

section DecomposedIBBD

variable {m₁ m₂ m₃ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]

/-- Soundness of decomposing the IBBD subproblem into categories `κ`: if every generated cut
excluding a candidate is a valid Benders feasibility cut and every infeasible upper-constraint
candidate has at least one category excluding it, then an upper-constraint-feasible candidate `w`
is bilevel feasible if and only if it satisfies every category's cut at `w`. -/
theorem isUpperFeasible_iff_forall_mem_subCut {κ : Type*} {P : BilevelIP m₁ m₂ m₃ n₁ n₂}
    (subCut : κ → (n₁ → ℝ) → Set (n₁ → ℝ))
    (hValid : ∀ k w, P.IsUpperConstraintFeasible w → w ∉ subCut k w →
      P.IsBendersCut (subCut k w))
    (hCover : ∀ w, P.IsUpperConstraintFeasible w → ¬ P.IsUpperFeasible w →
      ∃ k : κ, w ∉ subCut k w)
    {w : n₁ → ℝ} (hw : P.IsUpperConstraintFeasible w) :
    P.IsUpperFeasible w ↔ ∀ k : κ, w ∈ subCut k w := by
  refine ⟨fun hFeas k ↦ ?_, fun hAll ↦ ?_⟩
  · by_contra hNotMem
    exact hNotMem (hValid k w hw hNotMem w hFeas)
  · by_contra hNotFeas
    rcases hCover w hw hNotFeas with ⟨k, hk⟩
    exact hk (hAll k)

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hInf : S.Infinite) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, f n ∈ S := by
  let f : ℕ → ℕ := Nat.rec (Classical.choose (hInf.exists_gt 0))
    fun _ prev ↦ Classical.choose (hInf.exists_gt prev)
  have hfMem : ∀ n, f n ∈ S := fun n ↦ by
    induction n with
    | zero => exact (Classical.choose_spec (hInf.exists_gt 0)).1
    | succ n _ => exact (Classical.choose_spec (hInf.exists_gt (f n))).1
  have hfStep : ∀ n, f n < f (n + 1) := fun n ↦
    (Classical.choose_spec (hInf.exists_gt (f n))).2
  exact ⟨f, strictMono_nat_of_lt_succ hfStep, hfMem⟩

/-- Finite termination of a decomposed IBBD cutting-plane loop via
`Optimization.cuttingPlane_finite_termination`: if `P.W` is finite and a family `subCut` of
decomposed subproblem cut generators produces valid Benders feasibility cuts covering every
infeasible upper-constraint candidate, then any cutting-plane run `(w, k, done)` maintaining
master feasibility, excluding non-terminal iterates via `subCut (k t) (w t)`, and halting only
when all subproblems accept `w t` or the master feasible set is empty visits pairwise distinct
candidates and cuts on non-terminal steps, makes at most `P.W.ncard` non-terminal steps, and
terminates by step `T ≤ P.W.ncard` certifying either bilevel feasibility of `w T` or global
infeasibility of `P`. -/
theorem ibbd_cuttingPlane_finite_termination {κ : Type*} (P : BilevelIP m₁ m₂ m₃ n₁ n₂)
    (hW : P.W.Finite) (subCut : κ → (n₁ → ℝ) → Set (n₁ → ℝ))
    (hValid : ∀ k w, P.IsUpperConstraintFeasible w → w ∉ subCut k w →
      P.IsBendersCut (subCut k w))
    (hCover : ∀ w, P.IsUpperConstraintFeasible w → ¬ P.IsUpperFeasible w →
      ∃ k : κ, w ∉ subCut k w)
    (w : ℕ → n₁ → ℝ) (k : ℕ → κ) (done : ℕ → Prop)
    (hMaster : ∀ t, ¬ done t →
      P.IsMasterFeasible {x | ∀ s < t, ¬ done s → x ∈ subCut (k s) (w s)} (w t))
    (hReject : ∀ t, ¬ done t → w t ∉ subCut (k t) (w t))
    (hDone : ∀ t, done t →
      (P.IsMasterFeasible {x | ∀ s < t, ¬ done s → x ∈ subCut (k s) (w s)} (w t) ∧
        ∀ j : κ, w t ∈ subCut j (w t)) ∨
      ¬ ∃ x, P.IsMasterFeasible {x | ∀ s < t, ¬ done s → x ∈ subCut (k s) (w s)} x) :
    let nonterm : Set ℕ := {t | ¬ done t}
    Set.InjOn w nonterm ∧
      Set.InjOn (fun t ↦ subCut (k t) (w t) ∩ P.W) nonterm ∧
      nonterm.Finite ∧
      nonterm.ncard ≤ P.W.ncard ∧
      ∃ T ≤ P.W.ncard, done T ∧ (P.IsUpperFeasible (w T) ∨ ¬ ∃ x, P.IsUpperFeasible x) := by
  intro nonterm
  have hInjW : Set.InjOn w nonterm := by
    intro s hs t ht hEq
    rcases lt_trichotomy s t with hst | rfl | hts
    · exfalso
      have hMem : w t ∈ subCut (k s) (w s) := (hMaster t ht).2 s hst hs
      rw [← hEq] at hMem
      exact hReject s hs hMem
    · rfl
    · exfalso
      have hMem : w s ∈ subCut (k t) (w t) := (hMaster s hs).2 t hts ht
      rw [hEq] at hMem
      exact hReject t ht hMem
  have hInjCut : Set.InjOn (fun t ↦ subCut (k t) (w t) ∩ P.W) nonterm := by
    intro s hs t ht hEq
    dsimp only at hEq
    rcases lt_trichotomy s t with hst | rfl | hts
    · exfalso
      have hMem : w t ∈ subCut (k s) (w s) ∩ P.W :=
        ⟨(hMaster t ht).2 s hst hs, (hMaster t ht).1.1⟩
      have hMem' : w t ∈ subCut (k t) (w t) ∩ P.W := hEq ▸ hMem
      exact hReject t ht hMem'.1
    · rfl
    · exfalso
      have hMem : w s ∈ subCut (k t) (w t) ∩ P.W :=
        ⟨(hMaster s hs).2 t hts ht, (hMaster s hs).1.1⟩
      have hMem' : w s ∈ subCut (k s) (w s) ∩ P.W := hEq.symm ▸ hMem
      exact hReject s hs hMem'.1
  have hFin : nonterm.Finite := by
    by_contra hInf
    obtain ⟨f, hfMono, hfMem⟩ := exists_strictMono_mem_of_infinite hInf
    let eval : Set (n₁ → ℝ) → (n₁ → ℝ) → ℝ :=
      fun S x ↦ @ite ℝ (x ∈ S) (Classical.propDecidable _) 0 1
    have hCP := Optimization.cuttingPlane_finite_termination hW.powerset eval
      (fun n ↦ w (f n)) (fun _ ↦ 0) (fun n ↦ subCut (k (f n)) (w (f n)) ∩ P.W)
      (fun _ ↦ False)
      (fun s t hst _ ↦ by
        have hlt : f s < f t := hfMono hst
        have hMem : w (f t) ∈ subCut (k (f s)) (w (f s)) ∩ P.W :=
          ⟨(hMaster (f t) (hfMem t)).2 (f s) hlt (hfMem s), (hMaster (f t) (hfMem t)).1.1⟩
        simp only [eval, hMem, ↓reduceIte, le_refl])
      (fun t _ ↦ by
        refine ⟨Set.inter_subset_right, ?_⟩
        have hNotMem : w (f t) ∉ subCut (k (f t)) (w (f t)) ∩ P.W :=
          fun hMem ↦ hReject (f t) (hfMem t) hMem.1
        simp only [eval, hNotMem, ↓reduceIte, zero_lt_one])
    rcases hCP with ⟨_, _, _, T, _, hFalse⟩
    exact hFalse
  have hNcard : nonterm.ncard ≤ P.W.ncard :=
    Set.ncard_le_ncard_of_injOn w (fun t ht ↦ (hMaster t ht).1.1) hInjW hW
  have hExDone : ∃ T ≤ P.W.ncard, done T := by
    by_contra hNo
    push Not at hNo
    have hSub : (Finset.range (P.W.ncard + 1) : Set ℕ) ⊆ nonterm := by
      intro t ht
      exact hNo t (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp ht)))
    have hCardLe : (Finset.range (P.W.ncard + 1) : Set ℕ).ncard ≤ nonterm.ncard :=
      Set.ncard_le_ncard hSub hFin
    rw [Set.ncard_coe_finset, Finset.card_range] at hCardLe
    omega
  rcases hExDone with ⟨T, hTLe, hTDone⟩
  refine ⟨hInjW, hInjCut, hFin, hNcard, T, hTLe, hTDone, ?_⟩
  rcases hDone T hTDone with ⟨hMasterT, hAllT⟩ | hEmptyT
  · exact Or.inl ((isUpperFeasible_iff_forall_mem_subCut subCut hValid hCover hMasterT.1).mpr hAllT)
  · refine Or.inr (not_exists_isUpperFeasible_of_isEmpty_isMasterFeasible ?_ hEmptyT)
    intro x hx s _ hs
    exact hValid (k s) (w s) (hMaster s hs).1 (hReject s hs) x hx

/-- Global optimality certification upon IBBD termination: if `wT` is master feasible under valid
accumulated cuts from non-terminal steps `s < T`, minimizes the upper-level objective on that
master feasible set, and satisfies every decomposed subproblem `subCut j wT`, then `wT` is
upper-level bilevel feasible and globally minimizes `P.cW ⬝ᵥ ·` over `{x | P.IsUpperFeasible x}`.
-/
theorem isMinOn_of_ibbd_termination {κ : Type*} {P : BilevelIP m₁ m₂ m₃ n₁ n₂}
    (subCut : κ → (n₁ → ℝ) → Set (n₁ → ℝ))
    (hValid : ∀ k w, P.IsUpperConstraintFeasible w → w ∉ subCut k w →
      P.IsBendersCut (subCut k w))
    (hCover : ∀ w, P.IsUpperConstraintFeasible w → ¬ P.IsUpperFeasible w →
      ∃ k : κ, w ∉ subCut k w)
    (w : ℕ → n₁ → ℝ) (k : ℕ → κ) (done : ℕ → Prop)
    (hMaster : ∀ t, ¬ done t →
      P.IsMasterFeasible {x | ∀ s < t, ¬ done s → x ∈ subCut (k s) (w s)} (w t))
    (hReject : ∀ t, ¬ done t → w t ∉ subCut (k t) (w t))
    {T : ℕ}
    (hMasterT : P.IsMasterFeasible {x | ∀ s < T, ¬ done s → x ∈ subCut (k s) (w s)} (w T))
    (hAllT : ∀ j : κ, w T ∈ subCut j (w T))
    (hMinT : IsMinOn (fun x ↦ P.cW ⬝ᵥ x)
      {x | P.IsMasterFeasible {x | ∀ s < T, ¬ done s → x ∈ subCut (k s) (w s)} x} (w T)) :
    P.IsUpperFeasible (w T) ∧ IsMinOn (fun x ↦ P.cW ⬝ᵥ x) {x | P.IsUpperFeasible x} (w T) := by
  have hFeasT : P.IsUpperFeasible (w T) :=
    (isUpperFeasible_iff_forall_mem_subCut subCut hValid hCover hMasterT.1).mpr hAllT
  have hCutsValid : P.IsBendersCut {x | ∀ s < T, ¬ done s → x ∈ subCut (k s) (w s)} :=
    fun x hx s _ hs ↦ hValid (k s) (w s) (hMaster s hs).1 (hReject s hs) x hx
  exact ⟨hFeasT, isMinOn_of_isMasterFeasible_of_isUpperFeasible hCutsValid hMinT⟩

end DecomposedIBBD

end BilevelIP

/-! ### 4. Concrete non-vacuity witness on `Fin 1` and `Fin 2` -/

section Witness

private def witnessBilevelIP :
    BilevelIP (Fin 1) (Fin 2) (Fin 1) (Fin 1) (Fin 2) where
  cW := ![1]
  cZ := ![1, 2]
  A := Matrix.of fun _ _ ↦ 1
  a := ![1]
  Bw := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
  Bz := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 0 else -1)
  b := ![0, 1]
  Dw := Matrix.of fun _ _ ↦ 1
  Dz := Matrix.of fun _ _ ↦ -1
  d := ![-1]
  W := {w | Optimization.IsBinaryVec w}
  Z := {z | Optimization.IsBinaryVec z}

private lemma witness_isLowerFeasible_iff {w : Fin 1 → ℝ} {z : Fin 2 → ℝ} :
    witnessBilevelIP.IsLowerFeasible w z ↔
      Optimization.IsBinaryVec z ∧ w 0 - z 0 - z 1 ≤ -1 := by
  simp only [BilevelIP.isLowerFeasible_iff, witnessBilevelIP, Fin.forall_fin_one,
    Matrix.cons_val_fin_one, Set.mem_ofPred_eq]
  have hEq :
      (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℝ)) *ᵥ w +
        Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ (-1 : ℝ)) *ᵥ z) 0 =
        w 0 - z 0 - z 1 := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
      Fin.sum_univ_two, one_mul, neg_mul]
    ring
  rw [hEq]

private lemma witness_coupling_zero_eval (w : Fin 1 → ℝ) (z : Fin 2 → ℝ) :
    (witnessBilevelIP.Bw *ᵥ w + witnessBilevelIP.Bz *ᵥ z) 0 = z 0 - z 1 := by
  simp only [witnessBilevelIP, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num
  ring

private lemma witness_coupling_one_eval (w : Fin 1 → ℝ) (z : Fin 2 → ℝ) :
    (witnessBilevelIP.Bw *ᵥ w + witnessBilevelIP.Bz *ᵥ z) 1 = w 0 - z 1 := by
  simp only [witnessBilevelIP, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_one, Fin.sum_univ_two]
  norm_num
  ring

private lemma witness_z10_isSubproblemLexOptimal :
    witnessBilevelIP.IsSubproblemLexOptimal (![0] : Fin 1 → ℝ) (![1, 0] : Fin 2 → ℝ) 1 := by
  have hz10Bin : Optimization.IsBinaryVec (![1, 0] : Fin 2 → ℝ) := fun j ↦ by
    fin_cases j <;> simp [Optimization.isBinary_iff]
  have hz10Feas : witnessBilevelIP.IsLowerFeasible ![0] ![1, 0] :=
    witness_isLowerFeasible_iff.mpr ⟨hz10Bin, by norm_num⟩
  have hz10Opt : witnessBilevelIP.IsLowerOptimal ![0] ![1, 0] := by
    refine ⟨hz10Feas, fun z' hz' ↦ ?_⟩
    obtain ⟨hz'Bin, hz'Ineq⟩ := witness_isLowerFeasible_iff.mp hz'
    have hDot10 : witnessBilevelIP.cZ ⬝ᵥ (![1, 0] : Fin 2 → ℝ) = 1 := by
      simp [witnessBilevelIP, dotProduct, Fin.sum_univ_two]
    have hDot' : witnessBilevelIP.cZ ⬝ᵥ z' = z' 0 + 2 * z' 1 := by
      simp [witnessBilevelIP, dotProduct, Fin.sum_univ_two]
    rw [hDot10, hDot']
    rcases hz'Bin 0 with h0 | h0 <;> rcases hz'Bin 1 with h1 | h1 <;>
      simp only [Matrix.cons_val_zero] at hz'Ineq <;> linarith
  refine BilevelIP.isSubproblemLexOptimal_iff.mpr ⟨hz10Opt, by norm_num, Fin.forall_fin_two.mpr ?_,
    fun z' Δ' hz'Opt _ hCoup' ↦ ?_⟩
  · constructor
    · rw [witness_coupling_zero_eval]; norm_num [witnessBilevelIP]
    · rw [witness_coupling_one_eval]; norm_num [witnessBilevelIP]
  · have hz'Eq : z' = ![1, 0] := by
      obtain ⟨hz'Bin, hz'Ineq⟩ := witness_isLowerFeasible_iff.mp hz'Opt.1
      have hLe : witnessBilevelIP.cZ ⬝ᵥ z' ≤ witnessBilevelIP.cZ ⬝ᵥ (![1, 0] : Fin 2 → ℝ) :=
        hz'Opt.2 ![1, 0] hz10Feas
      have hDot10 : witnessBilevelIP.cZ ⬝ᵥ (![1, 0] : Fin 2 → ℝ) = 1 := by
        simp [witnessBilevelIP, dotProduct, Fin.sum_univ_two]
      have hDot' : witnessBilevelIP.cZ ⬝ᵥ z' = z' 0 + 2 * z' 1 := by
        simp [witnessBilevelIP, dotProduct, Fin.sum_univ_two]
      rw [hDot10, hDot'] at hLe
      simp only [Matrix.cons_val_zero] at hz'Ineq
      rcases hz'Bin 0 with h0 | h0 <;> rcases hz'Bin 1 with h1 | h1
      · exfalso; linarith
      · exfalso; linarith
      · ext j; fin_cases j <;> simp [h0, h1]
      · exfalso; linarith
    have h0 := hCoup' 0
    rw [hz'Eq, witness_coupling_zero_eval] at h0
    norm_num [witnessBilevelIP] at h0
    linarith

private lemma witness_z11_isSubproblemLexOptimal :
    witnessBilevelIP.IsSubproblemLexOptimal (![1] : Fin 1 → ℝ) (![1, 1] : Fin 2 → ℝ) 0 := by
  have hz11Bin : Optimization.IsBinaryVec (![1, 1] : Fin 2 → ℝ) := fun j ↦ by
    fin_cases j <;> simp [Optimization.isBinary_iff]
  have hz11Feas : witnessBilevelIP.IsLowerFeasible ![1] ![1, 1] :=
    witness_isLowerFeasible_iff.mpr ⟨hz11Bin, by norm_num⟩
  have hz11Unique : ∀ z', witnessBilevelIP.IsLowerFeasible ![1] z' → z' = ![1, 1] := by
    intro z' hz'
    obtain ⟨hz'Bin, hz'Ineq⟩ := witness_isLowerFeasible_iff.mp hz'
    simp only [Matrix.cons_val_zero] at hz'Ineq
    rcases hz'Bin 0 with h0 | h0 <;> rcases hz'Bin 1 with h1 | h1
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · ext j; fin_cases j <;> simp [h0, h1]
  have hz11Opt : witnessBilevelIP.IsLowerOptimal ![1] ![1, 1] :=
    ⟨hz11Feas, fun z' hz' ↦ by rw [hz11Unique z' hz']⟩
  refine BilevelIP.isSubproblemLexOptimal_iff.mpr ⟨hz11Opt, le_rfl, Fin.forall_fin_two.mpr ?_,
    fun _ Δ' _ hΔ' _ ↦ hΔ'⟩
  constructor
  · rw [witness_coupling_zero_eval]; norm_num [witnessBilevelIP]
  · rw [witness_coupling_one_eval]; norm_num [witnessBilevelIP]

private lemma witness_hw₀ : witnessBilevelIP.IsUpperConstraintFeasible ![0] := by
  refine ⟨fun i ↦ by fin_cases i; simp [Optimization.isBinary_iff], fun i ↦ ?_⟩
  fin_cases i
  simp [witnessBilevelIP, Matrix.mulVec, dotProduct]

private lemma witness_hw₁ : witnessBilevelIP.IsUpperConstraintFeasible ![1] := by
  refine ⟨fun i ↦ by fin_cases i; simp [Optimization.isBinary_iff], fun i ↦ ?_⟩
  fin_cases i
  simp [witnessBilevelIP, Matrix.mulVec, dotProduct]

/-- Concrete non-vacuity witness on `Fin 1` and `Fin 2`: there exists a genuine `BilevelIP` with
upper-level binary decisions `w₀ = ![0]` and `w₁ = ![1]` both satisfying the upper-level-only
constraints, such that:
1. at `w₀ = ![0]`, the aggregated subproblem attains unique lexicographic optimum `(![1, 0], 1)`
   with strictly positive slack `1 > 0`, certifying `¬ P.IsUpperFeasible w₀` even though another
   lower-level feasible decision `(0, 1)` satisfies the coupling constraints;
2. at `w₁ = ![1]`, the aggregated subproblem attains lexicographic optimum `(![1, 1], 0)` with zero
   slack, certifying `P.IsFeasible w₁ ![1, 1]`, `P.IsUpperFeasible w₁`, and global optimality of
   `w₁` over `{w | P.IsUpperFeasible w}`. -/
theorem exists_nontrivial_bilevelIP_ibbd_witness :
    ∃ (P : BilevelIP (Fin 1) (Fin 2) (Fin 1) (Fin 1) (Fin 2))
      (w₀ w₁ : Fin 1 → ℝ) (z₀ z₁ : Fin 2 → ℝ),
      P.IsUpperConstraintFeasible w₀ ∧
      P.IsUpperConstraintFeasible w₁ ∧
      P.IsSubproblemLexOptimal w₀ z₀ 1 ∧
      ¬ P.IsUpperFeasible w₀ ∧
      P.IsSubproblemLexOptimal w₁ z₁ 0 ∧
      P.IsFeasible w₁ z₁ ∧
      P.IsUpperFeasible w₁ ∧
      IsMinOn (fun w ↦ P.cW ⬝ᵥ w) {w | P.IsUpperFeasible w} w₁ := by
  have hNotFeas₀ : ¬ witnessBilevelIP.IsUpperFeasible ![0] :=
    BilevelIP.not_isUpperFeasible_of_isSubproblemLexOptimal_pos
      witness_z10_isSubproblemLexOptimal zero_lt_one
  have hFeas₁ : witnessBilevelIP.IsFeasible ![1] ![1, 1] :=
    BilevelIP.isFeasible_of_isSubproblemLexOptimal_zero
      witness_hw₁ witness_z11_isSubproblemLexOptimal
  have hUpper₁ : witnessBilevelIP.IsUpperFeasible ![1] := ⟨![1, 1], hFeas₁⟩
  have hMin₁ : IsMinOn (fun w ↦ witnessBilevelIP.cW ⬝ᵥ w)
      {w | witnessBilevelIP.IsUpperFeasible w} ![1] := by
    intro w hw
    have hwBin : Optimization.IsBinaryVec w := hw.isUpperConstraintFeasible.1
    have hwNe : w ≠ ![0] := fun hEq ↦ hNotFeas₀ (hEq ▸ hw)
    have hwEq : w = ![1] := by
      ext i
      fin_cases i
      rcases hwBin 0 with h0 | h1
      · exact False.elim (hwNe (by ext j; fin_cases j; exact h0))
      · exact h1
    rw [hwEq]
    exact le_rfl
  exact ⟨witnessBilevelIP, ![0], ![1], ![1, 0], ![1, 1],
    witness_hw₀, witness_hw₁, witness_z10_isSubproblemLexOptimal, hNotFeas₀,
    witness_z11_isSubproblemLexOptimal, hFeas₁, hUpper₁, hMin₁⟩

/-- High-point relaxation separation witness on `Fin 1` and `Fin 2`: at `w₀ = ![0]`, the
alternative lower-level response `zAlt = ![0, 1]` satisfies both the lower-level constraints and
the coupling constraints, even though `w₀` is not bilevel feasible because lower-level optimality
selects `![1, 0]`. -/
theorem exists_nontrivial_highPointFeasible_not_isUpperFeasible :
    ∃ (P : BilevelIP (Fin 1) (Fin 2) (Fin 1) (Fin 1) (Fin 2))
      (w₀ : Fin 1 → ℝ) (zAlt : Fin 2 → ℝ),
      P.IsUpperConstraintFeasible w₀ ∧
      P.IsLowerFeasible w₀ zAlt ∧
      P.IsCouplingFeasible w₀ zAlt ∧
      ¬ P.IsUpperFeasible w₀ := by
  have hzAltBin : Optimization.IsBinaryVec (![0, 1] : Fin 2 → ℝ) := fun j ↦ by
    fin_cases j <;> simp [Optimization.isBinary_iff]
  have hzAltLow : witnessBilevelIP.IsLowerFeasible ![0] ![0, 1] :=
    witness_isLowerFeasible_iff.mpr ⟨hzAltBin, by norm_num⟩
  have hzAltCoup : witnessBilevelIP.IsCouplingFeasible ![0] ![0, 1] := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [witness_coupling_zero_eval]; norm_num [witnessBilevelIP]
    · rw [witness_coupling_one_eval]; norm_num [witnessBilevelIP]
  have hNotFeas₀ : ¬ witnessBilevelIP.IsUpperFeasible ![0] :=
    BilevelIP.not_isUpperFeasible_of_isSubproblemLexOptimal_pos
      witness_z10_isSubproblemLexOptimal zero_lt_one
  exact ⟨witnessBilevelIP, ![0], ![0, 1], witness_hw₀, hzAltLow, hzAltCoup, hNotFeas₀⟩

/-- Concrete 2-step decomposed IBBD cutting-plane trace on `Fin 1` and `Fin 2`, demonstrating that
`BilevelIP.ibbd_cuttingPlane_finite_termination` and `BilevelIP.isMinOn_of_ibbd_termination` are
jointly inhabited on a genuine bilevel IP: step 0 visits `![0]` and receives a linear feasibility
cut `{x | 1 ≤ x 0}` from violation category `0 : Fin 2`, and step 1 terminates at the globally
optimal decision `![1]`. -/
theorem exists_nontrivial_ibbd_cuttingPlane_witness :
    ∃ (P : BilevelIP (Fin 1) (Fin 2) (Fin 1) (Fin 1) (Fin 2))
      (subCut : Fin 2 → (Fin 1 → ℝ) → Set (Fin 1 → ℝ))
      (w : ℕ → Fin 1 → ℝ) (k : ℕ → Fin 2) (done : ℕ → Prop),
      P.W.Finite ∧
      (∀ c x, P.IsUpperConstraintFeasible x → x ∉ subCut c x → P.IsBendersCut (subCut c x)) ∧
      (∀ x, P.IsUpperConstraintFeasible x → ¬ P.IsUpperFeasible x → ∃ c, x ∉ subCut c x) ∧
      (∀ t, ¬ done t →
        P.IsMasterFeasible {x | ∀ s < t, ¬ done s → x ∈ subCut (k s) (w s)} (w t)) ∧
      (∀ t, ¬ done t → w t ∉ subCut (k t) (w t)) ∧
      (∀ t, done t →
        (P.IsMasterFeasible {x | ∀ s < t, ¬ done s → x ∈ subCut (k s) (w s)} (w t) ∧
          ∀ j, w t ∈ subCut j (w t)) ∨
        ¬ ∃ x, P.IsMasterFeasible {x | ∀ s < t, ¬ done s → x ∈ subCut (k s) (w s)} x) ∧
      Set.InjOn w {t | ¬ done t} ∧
      {t | ¬ done t}.Finite ∧
      {t | ¬ done t}.ncard ≤ P.W.ncard ∧
      done 1 ∧
      P.IsUpperFeasible (w 1) ∧
      IsMinOn (fun x ↦ P.cW ⬝ᵥ x) {x | P.IsUpperFeasible x} (w 1) := by
  let subCut : Fin 2 → (Fin 1 → ℝ) → Set (Fin 1 → ℝ) :=
    fun c cand ↦ if c = 0 ∧ cand = ![0] then {x | 1 ≤ x 0} else Set.univ
  let w : ℕ → Fin 1 → ℝ := fun t ↦ if t = 0 then ![0] else ![1]
  let k : ℕ → Fin 2 := fun _ ↦ 0
  let done : ℕ → Prop := fun t ↦ 1 ≤ t
  have hWFin : witnessBilevelIP.W.Finite := Optimization.finite_isBinaryVec (Fin 1)
  have hNotFeas₀ : ¬ witnessBilevelIP.IsUpperFeasible ![0] :=
    BilevelIP.not_isUpperFeasible_of_isSubproblemLexOptimal_pos
      witness_z10_isSubproblemLexOptimal zero_lt_one
  have hUpper₁ : witnessBilevelIP.IsUpperFeasible ![1] :=
    BilevelIP.isUpperFeasible_of_isSubproblemLexOptimal_zero
      witness_hw₁ witness_z11_isSubproblemLexOptimal
  have hValid : ∀ c x, witnessBilevelIP.IsUpperConstraintFeasible x → x ∉ subCut c x →
      witnessBilevelIP.IsBendersCut (subCut c x) := by
    intro c x _ _ y hy
    by_cases hCond : c = 0 ∧ x = ![0]
    · simp only [subCut, hCond, and_self, ↓reduceIte, Set.mem_ofPred_eq]
      have hyBin : Optimization.IsBinaryVec y := hy.isUpperConstraintFeasible.1
      have hyNe : y ≠ ![0] := fun hEq ↦ hNotFeas₀ (hEq ▸ hy)
      rcases hyBin 0 with h0 | h1
      · exact False.elim (hyNe (by ext j; fin_cases j; exact h0))
      · linarith
    · simp only [subCut, hCond, ↓reduceIte, Set.mem_univ]
  have hCover : ∀ x, witnessBilevelIP.IsUpperConstraintFeasible x →
      ¬ witnessBilevelIP.IsUpperFeasible x → ∃ c, x ∉ subCut c x := by
    intro x hx hNotFeas
    have hxBin : Optimization.IsBinaryVec x := hx.1
    have hxEq : x = ![0] := by
      ext i
      fin_cases i
      rcases hxBin 0 with h0 | h1
      · exact h0
      · exfalso
        have hx1 : x = ![1] := by ext j; fin_cases j; exact h1
        exact hNotFeas (hx1 ▸ hUpper₁)
    refine ⟨0, ?_⟩
    simp only [subCut, hxEq, and_self, ↓reduceIte, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      not_le, zero_lt_one]
  have hMaster : ∀ t, ¬ done t →
      witnessBilevelIP.IsMasterFeasible
        {x | ∀ s < t, ¬ done s → x ∈ subCut (k s) (w s)} (w t) := by
    intro t ht
    have ht0 : t = 0 := by dsimp [done] at ht; omega
    subst ht0
    exact ⟨witness_hw₀, fun s hs _ ↦ absurd hs (Nat.not_lt_zero s)⟩
  have hReject : ∀ t, ¬ done t → w t ∉ subCut (k t) (w t) := by
    intro t ht
    have ht0 : t = 0 := by dsimp [done] at ht; omega
    subst ht0
    simp only [subCut, k, w, ↓reduceIte, and_self, Set.mem_ofPred_eq, Matrix.cons_val_zero,
      not_le, zero_lt_one]
  have hDone : ∀ t, done t →
      (witnessBilevelIP.IsMasterFeasible
          {x | ∀ s < t, ¬ done s → x ∈ subCut (k s) (w s)} (w t) ∧
        ∀ j, w t ∈ subCut j (w t)) ∨
      ¬ ∃ x, witnessBilevelIP.IsMasterFeasible
        {x | ∀ s < t, ¬ done s → x ∈ subCut (k s) (w s)} x := by
    intro t ht
    have htNe : t ≠ 0 := by dsimp [done] at ht; omega
    have hwt : w t = ![1] := by simp [w, htNe]
    rw [hwt]
    refine Or.inl ⟨⟨witness_hw₁, fun s _ hs ↦ ?_⟩, fun j ↦ ?_⟩
    · have hs0 : s = 0 := by dsimp [done] at hs; omega
      subst hs0
      simp only [subCut, k, w, ↓reduceIte, and_self, Set.mem_ofPred_eq, Matrix.cons_val_zero,
        le_refl]
    · have hNe : (![1] : Fin 1 → ℝ) ≠ ![0] := fun hEq ↦ by
        have h0 := congrFun hEq 0
        norm_num at h0
      simp [subCut, hNe]
  have hTerm := BilevelIP.ibbd_cuttingPlane_finite_termination witnessBilevelIP hWFin subCut
    hValid hCover w k done hMaster hReject hDone
  have hMaster1 : witnessBilevelIP.IsMasterFeasible
      {x | ∀ s < 1, ¬ done s → x ∈ subCut (k s) (w s)} (w 1) := by
    rcases hDone 1 (le_refl 1) with ⟨hM, _⟩ | hEmpty
    · exact hM
    · exfalso
      exact hEmpty ⟨![1], witness_hw₁, fun s _ hs ↦ by
        have hs0 : s = 0 := by dsimp [done] at hs; omega
        subst hs0
        simp [subCut, k, w]⟩
  have hAll1 : ∀ j, w 1 ∈ subCut j (w 1) := by
    rcases hDone 1 (le_refl 1) with ⟨_, hAll⟩ | hEmpty
    · exact hAll
    · exfalso
      exact hEmpty ⟨![1], witness_hw₁, fun s _ hs ↦ by
        have hs0 : s = 0 := by dsimp [done] at hs; omega
        subst hs0
        simp [subCut, k, w]⟩
  have hMin1 : IsMinOn (fun x ↦ witnessBilevelIP.cW ⬝ᵥ x)
      {x | witnessBilevelIP.IsMasterFeasible
        {x | ∀ s < 1, ¬ done s → x ∈ subCut (k s) (w s)} x} (w 1) := by
    intro x hx
    have hxMem : x ∈ subCut (k 0) (w 0) := hx.2 0 zero_lt_one (by dsimp [done]; omega)
    simp only [subCut, k, w, ↓reduceIte, and_self, Set.mem_ofPred_eq] at hxMem
    have hw1 : w 1 = ![1] := by simp [w]
    have hxBin : Optimization.IsBinaryVec x := hx.1.1
    have hx1 : x = ![1] := by
      ext i
      fin_cases i
      rcases hxBin 0 with h0 | h1
      · linarith
      · exact h1
    rw [hw1, hx1]
    exact le_rfl
  have hOpt := BilevelIP.isMinOn_of_ibbd_termination subCut hValid hCover w k done hMaster
    hReject hMaster1 hAll1 hMin1
  have hDone1 : done 1 := le_refl 1
  exact ⟨witnessBilevelIP, subCut, w, k, done, hWFin, hValid, hCover, hMaster, hReject, hDone,
    hTerm.1, hTerm.2.2.1, hTerm.2.2.2.1, hDone1, hOpt.1, hOpt.2⟩

end Witness

end IBBD

end Papers.arxiv_2604_01018
