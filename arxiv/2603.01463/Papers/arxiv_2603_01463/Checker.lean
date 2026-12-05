module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Norman, Jeremy Avigad, "Implementing
   Dependent Type Theory Inhabitation and Unification", arXiv:2603.01463,
   https://arxiv.org/abs/2603.01463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01463.Monads

/-!
# Dependent Type Theory Operational Semantics and Monadic Type Checker

Formalizes the dependent type theory type checker and definitional equality procedures from
Section 2 (`\label{Checker}`, `main.tex:90-141`), `Term.apply` from Section 3.1
(`main.tex:256-267`), and the rigidity predicates `rigid` / `other` from Section 5.1
(`main.tex:522-526`) of Chase Norman and Jeremy Avigad, *Implementing Dependent Type Theory
Inhabitation and Unification* (`arXiv:2603.01463`).

## Main definitions

- `Papers.arxiv_2603_01463.GroundApplyH`, `Papers.arxiv_2603_01463.GroundApply`: big-step
  explicit-substitution β-reduction to WHNF.
- `Papers.arxiv_2603_01463.GroundTermEqH`, `Papers.arxiv_2603_01463.GroundWHNFEqH`,
  `Papers.arxiv_2603_01463.GroundTermEq`, `Papers.arxiv_2603_01463.GroundWHNFEq`: big-step
  judgmental equality of terms and WHNF expressions (`main.tex:97-116`).
- `Papers.arxiv_2603_01463.GroundCheckH`, `Papers.arxiv_2603_01463.GroundCheck`: big-step
  dependent type checking judgment (`main.tex:125-139`).
- `Papers.arxiv_2603_01463.Term.applyFuel`, `Papers.arxiv_2603_01463.rigid`,
  `Papers.arxiv_2603_01463.other`, `Papers.arxiv_2603_01463.termEqFuel`,
  `Papers.arxiv_2603_01463.whnfEqFuel`, `Papers.arxiv_2603_01463.checkFuel`: total
  fuel-indexed monadic implementations matching `main.tex`.

## Main results

- `Papers.arxiv_2603_01463.groundApply_deterministic`: uniqueness of WHNF reduction.
- `Papers.arxiv_2603_01463.groundTermEq_symm`, `Papers.arxiv_2603_01463.groundTermEq_trans`,
  `Papers.arxiv_2603_01463.groundTermEq_refl_of_normalizes`: equivalence properties of
  judgmental equality.
- `Papers.arxiv_2603_01463.groundTermEq_fresh_invariant`,
  `Papers.arxiv_2603_01463.groundCheck_fresh_invariant`: α-invariance under fresh block-ID
  relabeling.
- `Papers.arxiv_2603_01463.groundTermEqH_treeEq`, `Papers.arxiv_2603_01463.groundCheckH_treeEq`:
  invariance under metavariable-ID bisimulation.
- `Papers.arxiv_2603_01463.other_eq_true_iff_rigid`: exact characterization of the `other`
  rigidity predicate (`main.tex:523-526`).
-/

public section

namespace Papers.arxiv_2603_01463

/-! ### Grounded Big-Step Operational Semantics (Section 2 & 3) -/

/-- Height-bounded big-step β-reduction to WHNF under assignment environment `ρ`
(`main.tex:256-267`). -/
inductive GroundApplyH (ρ : Env) : Nat → Term → Block → WHNF → Prop
  | vars {h : Nat} {t : Term} {args : Block} {assn : Assignment} {bid : Nat}
      {types : Option Types}
      (hassn : Env.lookup ρ t.mvar = some assn)
      (hblk : (args :: t.es)[assn.debruijn]? = some (.vars bid types)) :
      GroundApplyH ρ (h + 1) t args {
        head := { blockId := bid, index := assn.index }
        type := types >>= (·.get? assn.index)
        args := .mk assn.args (args :: t.es)
      }
  | terms {h : Nat} {t : Term} {args : Block} {assn : Assignment} {ts : Terms}
      {headTerm : Term} {w : WHNF}
      (hassn : Env.lookup ρ t.mvar = some assn)
      (hblk : (args :: t.es)[assn.debruijn]? = some (.terms ts))
      (hget : ts.get? assn.index = some headTerm)
      (hred : GroundApplyH ρ h headTerm (.terms (.mk assn.args (args :: t.es))) w) :
      GroundApplyH ρ (h + 1) t args w

/-- Big-step β-reduction to WHNF under `ρ` (`main.tex:256-267`). -/
def GroundApply (ρ : Env) (t : Term) (args : Block) (w : WHNF) : Prop :=
  ∃ h, GroundApplyH ρ h t args w

mutual
  /-- Height-bounded judgmental equality of terms under `ρ` starting at fresh ID `n`
  (`main.tex:103-106`). -/
  inductive GroundTermEqH (ρ : Env) : Nat → Nat → Term → Term → Prop
    | mk {h n : Nat} {t1 t2 : Term} {w1 w2 : WHNF}
        (h1 : GroundApplyH ρ (h + 1) t1 (.vars n none) w1)
        (h2 : GroundApplyH ρ (h + 1) t2 (.vars n none) w2)
        (heq : GroundWHNFEqH ρ h (n + 1) w1 w2) :
        GroundTermEqH ρ (h + 1) n t1 t2

  /-- Height-bounded structural equality of WHNF terms under `ρ` starting at fresh ID `n`
  (`main.tex:111-116`). -/
  inductive GroundWHNFEqH (ρ : Env) : Nat → Nat → WHNF → WHNF → Prop
    | mk {h n : Nat} {w1 w2 : WHNF}
        (hhead : w1.head = w2.head)
        (hsize : w1.args.size = w2.args.size)
        (hargs : ∀ (i : Nat) (t1 t2 : Term),
          w1.args.get? i = some t1 → w2.args.get? i = some t2 →
          GroundTermEqH ρ h n t1 t2) :
        GroundWHNFEqH ρ (h + 1) n w1 w2
end

/-- Judgmental equality of terms under `ρ` starting at fresh ID `n` (`main.tex:103-106`). -/
@[expose] def GroundTermEq (ρ : Env) (n : Nat) (t1 t2 : Term) : Prop :=
  ∃ h, GroundTermEqH ρ h n t1 t2

/-- Structural equality of WHNF terms under `ρ` starting at fresh ID `n` (`main.tex:111-116`). -/
@[expose] def GroundWHNFEq (ρ : Env) (n : Nat) (w1 w2 : WHNF) : Prop :=
  ∃ h, GroundWHNFEqH ρ h n w1 w2

/-- Height-bounded big-step dependent type checking judgment `t : ty` under `ρ` starting at fresh
block ID `n` (`main.tex:131-139`). -/
inductive GroundCheckH (ρ : Env) : Nat → Nat → Term → Typ → Prop
  | mk {h n : Nat} {t : Term} {ty : Typ} {w : WHNF} {hty : Typ} {w1 w2 : WHNF}
      (happly : GroundApplyH ρ (h + 1) t (.vars n (some (ty.inputs (.vars n none)))) w)
      (htype : w.type = some hty)
      (hsize : w.args.size = (hty.inputs (.terms w.args)).size)
      (hargs : ∀ (i : Nat) (a : Term) (inp : Typ),
        w.args.get? i = some a →
        (hty.inputs (.terms w.args)).get? i = some inp →
        GroundCheckH ρ h (n + 1) a inp)
      (hout1 : GroundApplyH ρ (h + 1) hty.output (.terms w.args) w1)
      (hout2 : GroundApplyH ρ (h + 1) ty.output (.vars n (some (ty.inputs (.vars n none)))) w2)
      (heq : GroundWHNFEqH ρ h (n + 1) w1 w2) :
      GroundCheckH ρ (h + 1) n t ty

/-- Big-step dependent type checking judgment `t : ty` under `ρ` starting at fresh block ID `n`
(`main.tex:131-139`). -/
@[expose] def GroundCheck (ρ : Env) (n : Nat) (t : Term) (ty : Typ) : Prop :=
  ∃ h, GroundCheckH ρ h n t ty

/-! ### Fundamental Properties of Grounded Semantics -/

theorem GroundApplyH.mono_height {ρ : Env} {h₁ h₂ : Nat} {t : Term} {args : Block} {w : WHNF}
    (hle : h₁ ≤ h₂) (ha : GroundApplyH ρ h₁ t args w) : GroundApplyH ρ h₂ t args w := by
  induction ha generalizing h₂ with
  | vars hassn hblk =>
    cases h₂ with
    | zero => omega
    | succ h₂' => exact .vars hassn hblk
  | terms hassn hblk hget _ ih =>
    cases h₂ with
    | zero => omega
    | succ h₂' => exact .terms hassn hblk hget (ih (by omega))

theorem GroundApplyH.mono_env {ρ ρ' : Env} (hext : Env.Extends ρ ρ') {h : Nat}
    {t : Term} {args : Block} {w : WHNF} (ha : GroundApplyH ρ h t args w) :
    GroundApplyH ρ' h t args w := by
  induction ha with
  | vars hassn hblk => exact .vars (hext.lookup hassn) hblk
  | terms hassn hblk hget _ ih => exact .terms (hext.lookup hassn) hblk hget ih

theorem GroundApplyH.deterministic {ρ : Env} {h₁ h₂ : Nat} {t : Term} {args : Block}
    {w₁ w₂ : WHNF} (ha₁ : GroundApplyH ρ h₁ t args w₁) (ha₂ : GroundApplyH ρ h₂ t args w₂) :
    w₁ = w₂ := by
  induction ha₁ generalizing h₂ w₂ with
  | vars hassn1 hblk1 =>
    cases ha₂ with
    | vars hassn2 hblk2 =>
      rw [hassn1] at hassn2; cases hassn2
      rw [hblk1] at hblk2; cases hblk2
      rfl
    | terms hassn2 hblk2 _ _ =>
      rw [hassn1] at hassn2; cases hassn2
      rw [hblk1] at hblk2; cases hblk2
  | terms hassn1 hblk1 hget1 _ ih =>
    cases ha₂ with
    | vars hassn2 hblk2 =>
      rw [hassn1] at hassn2; cases hassn2
      rw [hblk1] at hblk2; cases hblk2
    | terms hassn2 hblk2 hget2 hred2 =>
      rw [hassn1] at hassn2; cases hassn2
      rw [hblk1] at hblk2; cases hblk2
      rw [hget1] at hget2; cases hget2
      exact ih hred2

theorem groundApply_deterministic {ρ : Env} {t : Term} {args : Block} {w₁ w₂ : WHNF}
    (h1 : GroundApply ρ t args w₁) (h2 : GroundApply ρ t args w₂) : w₁ = w₂ := by
  rcases h1 with ⟨_, ha1⟩
  rcases h2 with ⟨_, ha2⟩
  exact ha1.deterministic ha2

theorem GroundApplyH.blockIdsLt {ρ : Env} {h n : Nat} {t : Term} {args : Block} {w : WHNF}
    (ha : GroundApplyH ρ h t args w) (ht : t.BlockIdsLt n) (hargs : args.BlockIdsLt n) :
    w.BlockIdsLt n := by
  induction ha with
  | @vars _ t args assn bid types hassn hblk =>
    have hes : BlockList.BlockIdsLt n (args :: t.es) :=
      (BlockList.blockIdsLt_cons_iff n args t.es).mpr ⟨hargs, ht⟩
    have hbv : (Block.vars bid types).BlockIdsLt n := BlockList.BlockIdsLt.getElem? hes hblk
    cases types with
    | none =>
      refine ⟨(Block.blockIdsLt_vars_none n bid).mp hbv, fun _ hty ↦ by simp at hty, ?_⟩
      exact (Terms.blockIdsLt_mk n assn.args (args :: t.es)).mpr hes
    | some ts =>
      have ⟨hbid, hts⟩ := (Block.blockIdsLt_vars_some_iff n bid ts).mp hbv
      refine ⟨hbid, fun ty hty ↦ hts.get? hty,
        (Terms.blockIdsLt_mk n assn.args (args :: t.es)).mpr hes⟩
  | @terms _ t args assn ts headTerm _ _ hblk hget _ ih =>
    have hes : BlockList.BlockIdsLt n (args :: t.es) :=
      (BlockList.blockIdsLt_cons_iff n args t.es).mpr ⟨hargs, ht⟩
    have hts : ts.BlockIdsLt n :=
      (Block.blockIdsLt_terms n ts).mp (BlockList.BlockIdsLt.getElem? hes hblk)
    exact ih (Terms.BlockIdsLt.get? hts hget)
      ((Block.blockIdsLt_terms n (.mk assn.args (args :: t.es))).mpr
        ((Terms.blockIdsLt_mk n assn.args (args :: t.es)).mpr hes))

theorem GroundApplyH.allMVars {ρ : Env} {root : MVar} {h : Nat} {t : Term} {args : Block}
    {w : WHNF} (ha : GroundApplyH ρ h t args w)
    (ht : t.AllMVars (MVar.ClosedOrReachable ρ root))
    (hargs : args.AllMVars (MVar.ClosedOrReachable ρ root)) :
    w.AllMVars (MVar.ClosedOrReachable ρ root) := by
  induction ha with
  | @vars _ t args assn bid types hassn hblk =>
    have hes : BlockList.AllMVars (MVar.ClosedOrReachable ρ root) (args :: t.es) :=
      (BlockList.allMVars_cons_iff _ args t.es).mpr ⟨hargs, ht.es_ok⟩
    have hbv := BlockList.AllMVars.getElem? hes hblk
    have hargsM : ∀ c ∈ assn.args, MVar.ClosedOrReachable ρ root c :=
      fun c hc ↦ ht.mvar_ok.child hassn hc
    have htsOk : (Terms.mk assn.args (args :: t.es)).AllMVars (MVar.ClosedOrReachable ρ root) :=
      (Terms.allMVars_mk_iff _ assn.args (args :: t.es)).mpr ⟨hargsM, hes⟩
    cases types with
    | none => exact ⟨fun _ hty ↦ by simp at hty, htsOk⟩
    | some ts =>
      refine ⟨fun ty hty ↦ Types.AllMVars.get? ((Block.allMVars_vars_some _ bid ts).mp hbv) hty,
        htsOk⟩
  | @terms _ t args assn ts headTerm w hassn hblk hget _ ih =>
    have hes : BlockList.AllMVars (MVar.ClosedOrReachable ρ root) (args :: t.es) :=
      (BlockList.allMVars_cons_iff _ args t.es).mpr ⟨hargs, ht.es_ok⟩
    have hts : ts.AllMVars (MVar.ClosedOrReachable ρ root) :=
      (Block.allMVars_terms _ ts).mp (BlockList.AllMVars.getElem? hes hblk)
    have hargsM : ∀ c ∈ assn.args, MVar.ClosedOrReachable ρ root c :=
      fun c hc ↦ ht.mvar_ok.child hassn hc
    exact ih (Terms.AllMVars.get? hts hget)
      ((Block.allMVars_terms _ (.mk assn.args (args :: t.es))).mpr
        ((Terms.allMVars_mk_iff _ assn.args (args :: t.es)).mpr ⟨hargsM, hes⟩))

mutual
  theorem GroundTermEqH.mono_height {ρ : Env} {h₁ h₂ n : Nat} {t1 t2 : Term}
      (hle : h₁ ≤ h₂) (heq : GroundTermEqH ρ h₁ n t1 t2) :
      GroundTermEqH ρ h₂ n t1 t2 := by
    cases heq with
    | mk h1 h2 hw =>
      cases h₂ with
      | zero => omega
      | succ h₂' =>
        exact .mk (h1.mono_height (by omega)) (h2.mono_height (by omega))
          (GroundWHNFEqH.mono_height (by omega) hw)

  theorem GroundWHNFEqH.mono_height {ρ : Env} {h₁ h₂ n : Nat} {w1 w2 : WHNF}
      (hle : h₁ ≤ h₂) (heq : GroundWHNFEqH ρ h₁ n w1 w2) :
      GroundWHNFEqH ρ h₂ n w1 w2 := by
    cases heq with
    | mk hh hs hargs =>
      cases h₂ with
      | zero => omega
      | succ h₂' =>
        exact .mk hh hs fun i t1 t2 h1 h2 ↦
          GroundTermEqH.mono_height (by omega) (hargs i t1 t2 h1 h2)
end

theorem GroundCheckH.mono_height {ρ : Env} {h₁ h₂ n : Nat} {t : Term} {ty : Typ}
    (hle : h₁ ≤ h₂) (hc : GroundCheckH ρ h₁ n t ty) : GroundCheckH ρ h₂ n t ty := by
  induction hc generalizing h₂ with
  | mk happly htype hsize _ hout1 hout2 heq ih =>
    cases h₂ with
    | zero => omega
    | succ h₂' =>
      exact .mk (happly.mono_height (by omega)) htype hsize
        (fun i a inp ha hinp ↦ ih i a inp ha hinp (by omega))
        (hout1.mono_height (by omega)) (hout2.mono_height (by omega))
        (heq.mono_height (by omega))

mutual
  theorem GroundTermEqH.symm {ρ : Env} {h n : Nat} {t1 t2 : Term}
      (heq : GroundTermEqH ρ h n t1 t2) : GroundTermEqH ρ h n t2 t1 := by
    cases heq with
    | mk h1 h2 hw => exact .mk h2 h1 hw.symm

  theorem GroundWHNFEqH.symm {ρ : Env} {h n : Nat} {w1 w2 : WHNF}
      (heq : GroundWHNFEqH ρ h n w1 w2) : GroundWHNFEqH ρ h n w2 w1 := by
    cases heq with
    | mk hh hs hargs =>
      exact .mk hh.symm hs.symm fun i t2 t1 h2 h1 ↦ (hargs i t1 t2 h1 h2).symm
end

mutual
  theorem GroundTermEqH.trans {ρ : Env} {h₁ h₂ n : Nat} {t1 t2 t3 : Term}
      (h12 : GroundTermEqH ρ h₁ n t1 t2) (h23 : GroundTermEqH ρ h₂ n t2 t3) :
      GroundTermEqH ρ (max h₁ h₂) n t1 t3 := by
    cases h12 with
    | @mk h₁' _ _ _ w1 w2 ha1 ha2 hw12 =>
      cases h23 with
      | @mk h₂' _ _ _ w2' w3 ha2' ha3 hw23 =>
        have hEqW : w2 = w2' := ha2.deterministic ha2'
        subst hEqW
        have hmax : max (h₁' + 1) (h₂' + 1) = max h₁' h₂' + 1 := by omega
        rw [hmax]
        exact .mk (ha1.mono_height (by omega)) (ha3.mono_height (by omega))
          (hw12.trans hw23)

  theorem GroundWHNFEqH.trans {ρ : Env} {h₁ h₂ n : Nat} {w1 w2 w3 : WHNF}
      (h12 : GroundWHNFEqH ρ h₁ n w1 w2) (h23 : GroundWHNFEqH ρ h₂ n w2 w3) :
      GroundWHNFEqH ρ (max h₁ h₂) n w1 w3 := by
    cases h12 with
    | @mk h₁' _ _ _ hh1 hs1 hargs1 =>
      cases h23 with
      | @mk h₂' _ _ _ hh2 hs2 hargs2 =>
        have hmax : max (h₁' + 1) (h₂' + 1) = max h₁' h₂' + 1 := by omega
        rw [hmax]
        refine .mk (hh1.trans hh2) (hs1.trans hs2) fun i t1 t3 ht1 ht3 ↦ ?_
        have hi1 : i < w1.args.size := Terms.get?_isSome_iff.mp (by rw [ht1]; rfl)
        have hi2 : i < w2.args.size := hs1 ▸ hi1
        have hsome2 : (w2.args.get? i).isSome := Terms.get?_isSome_iff.mpr hi2
        cases ht2 : w2.args.get? i with
        | none => rw [ht2] at hsome2; cases hsome2
        | some t2 => exact (hargs1 i t1 t2 ht1 ht2).trans (hargs2 i t2 t3 ht2 ht3)
end

/-- Symmetry of judgmental equality (`main.tex:97-116`). -/
theorem groundTermEq_symm {ρ : Env} {n : Nat} {t1 t2 : Term}
    (h : GroundTermEq ρ n t1 t2) : GroundTermEq ρ n t2 t1 :=
  let ⟨k, hk⟩ := h; ⟨k, hk.symm⟩

/-- Transitivity of judgmental equality (`main.tex:97-116`). -/
theorem groundTermEq_trans {ρ : Env} {n : Nat} {t1 t2 t3 : Term}
    (h12 : GroundTermEq ρ n t1 t2) (h23 : GroundTermEq ρ n t2 t3) :
    GroundTermEq ρ n t1 t3 :=
  let ⟨k1, hk1⟩ := h12; let ⟨k2, hk2⟩ := h23; ⟨max k1 k2, hk1.trans hk2⟩

/-- A term normalizes under `ρ` starting at fresh ID `n` if repeated application to fresh variables
reaches WHNF and all arguments normalize recursively. -/
inductive GroundNormalizes (ρ : Env) : Nat → Term → Prop
  | mk {n : Nat} {t : Term} {w : WHNF}
      (happly : GroundApply ρ t (.vars n none) w)
      (hargs : ∀ (i : Nat) (a : Term), w.args.get? i = some a → GroundNormalizes ρ (n + 1) a) :
      GroundNormalizes ρ n t

/-- Reflexivity of judgmental equality on normalizing terms (`main.tex:97-116`). -/
theorem groundTermEq_refl_of_normalizes {ρ : Env} {n : Nat} {t : Term}
    (hn : GroundNormalizes ρ n t) : GroundTermEq ρ n t t := by
  induction hn with
  | @mk n t w happly _ ih =>
    rcases happly with ⟨ha, hred⟩
    have hfin : ∀ k ≤ w.args.size,
        ∃ M, ∀ i < k, ∀ a, w.args.get? i = some a → GroundTermEqH ρ M (n + 1) a a := by
      intro k
      induction k with
      | zero => intro _; exact ⟨0, fun i hi ↦ by omega⟩
      | succ k ihk =>
        intro hk
        rcases ihk (by omega) with ⟨M, hM⟩
        have hsome : (w.args.get? k).isSome := Terms.get?_isSome_iff.mpr (by omega)
        cases hgk : w.args.get? k with
        | none => rw [hgk] at hsome; cases hsome
        | some ak =>
          rcases ih k ak hgk with ⟨Mk, hMk⟩
          refine ⟨max M Mk, fun i hi a hga ↦ ?_⟩
          by_cases hik : i = k
          · subst hik
            rw [hgk] at hga; cases hga
            exact hMk.mono_height (Nat.le_max_right _ _)
          · exact (hM i (by omega) a hga).mono_height (Nat.le_max_left _ _)
    rcases hfin w.args.size (Nat.le_refl _) with ⟨M, hM⟩
    refine ⟨max ha M + 2, .mk (hred.mono_height (by omega)) (hred.mono_height (by omega))
      (.mk rfl rfl fun i t1 t2 h1 h2 ↦ ?_)⟩
    rw [h1] at h2; cases h2
    have hi : i < w.args.size := Terms.get?_isSome_iff.mp (by rw [h1]; rfl)
    exact (hM i hi t1 h1).mono_height (by omega)

/-! ### Block-ID Renaming and α-Invariance (Freshness Invariance) -/

theorem GroundApplyH.renameVar (f : Nat → Nat) {ρ : Env} {h : Nat} {t : Term} {args : Block}
    {w : WHNF} (ha : GroundApplyH ρ h t args w) :
    GroundApplyH ρ h (t.renameVar f) (args.renameVar f) (w.renameVar f) := by
  induction ha with
  | @vars h t args assn bid types hassn hblk =>
    have hblk' :
        (args.renameVar f :: BlockList.renameVar f t.es)[assn.debruijn]? =
          some (.vars (f bid) (types.map (Types.renameVar f))) := by
      have h1 := BlockList.renameVar_getElem? f (args :: t.es) assn.debruijn
      simp only [BlockList.renameVar_cons, hblk, Option.map_some] at h1
      cases types <;> simpa only [Block.renameVar_vars_none, Block.renameVar_vars_some,
        Option.map_none, Option.map_some] using h1
    have hstep := GroundApplyH.vars (h := h) (t := t.renameVar f) (args := args.renameVar f)
      hassn hblk'
    have htypeEq :
        ((types.map (Types.renameVar f)) >>= (·.get? assn.index)) =
          (types >>= (·.get? assn.index)).map (Typ.renameVar f) := by
      cases types with
      | none => rfl
      | some ts => exact Types.renameVar_get? f ts assn.index
    simpa only [WHNF.renameVar_mk, Var.renameVar_mk, htypeEq, Terms.renameVar_mk,
      BlockList.renameVar_cons, Term.renameVar_es] using hstep
  | @terms h t args assn ts headTerm w hassn hblk hget _ ih =>
    have hblk' :
        (args.renameVar f :: BlockList.renameVar f t.es)[assn.debruijn]? =
          some (.terms (ts.renameVar f)) := by
      have h1 := BlockList.renameVar_getElem? f (args :: t.es) assn.debruijn
      simp only [BlockList.renameVar_cons, hblk, Option.map_some, Block.renameVar_terms] at h1
      exact h1
    have hget' : (ts.renameVar f).get? assn.index = some (headTerm.renameVar f) := by
      rw [Terms.renameVar_get?, hget]; rfl
    have ih' : GroundApplyH ρ h (headTerm.renameVar f)
        (.terms (.mk assn.args (args.renameVar f :: (t.renameVar f).es))) (w.renameVar f) := by
      simpa only [Block.renameVar_terms, Terms.renameVar_mk, BlockList.renameVar_cons,
        Term.renameVar_es] using ih
    exact .terms hassn hblk' hget' ih'

mutual
  theorem GroundTermEqH.renameVar {f : Nat → Nat} {ρ : Env} {h n : Nat} {t1 t2 : Term}
      (hf : ∀ k ≥ n, f (k + 1) = f k + 1)
      (heq : GroundTermEqH ρ h n t1 t2) :
      GroundTermEqH ρ h (f n) (t1.renameVar f) (t2.renameVar f) := by
    cases heq with
    | mk h1 h2 hw =>
      have ha1 := h1.renameVar f
      have ha2 := h2.renameVar f
      simp only [Block.renameVar_vars_none] at ha1 ha2
      have hw' := hw.renameVar (fun k hk ↦ hf k (by omega))
      rw [hf n (Nat.le_refl n)] at hw'
      exact .mk ha1 ha2 hw'

  theorem GroundWHNFEqH.renameVar {f : Nat → Nat} {ρ : Env} {h n : Nat} {w1 w2 : WHNF}
      (hf : ∀ k ≥ n, f (k + 1) = f k + 1)
      (heq : GroundWHNFEqH ρ h n w1 w2) :
      GroundWHNFEqH ρ h (f n) (w1.renameVar f) (w2.renameVar f) := by
    cases heq with
    | mk hh hs hargs =>
      refine .mk (congrArg (Var.renameVar f) hh) (by simp [WHNF.renameVar_args, hs]) ?_
      intro i t1' t2' ht1' ht2'
      simp only [WHNF.renameVar_args, Terms.renameVar_get?, Option.map_eq_some_iff] at ht1' ht2'
      rcases ht1' with ⟨t1, ht1, rfl⟩
      rcases ht2' with ⟨t2, ht2, rfl⟩
      exact (hargs i t1 t2 ht1 ht2).renameVar hf
end

theorem GroundCheckH.renameVar {f : Nat → Nat} {ρ : Env} {h n : Nat} {t : Term} {ty : Typ}
    (hf : ∀ k ≥ n, f (k + 1) = f k + 1)
    (hc : GroundCheckH ρ h n t ty) :
    GroundCheckH ρ h (f n) (t.renameVar f) (ty.renameVar f) := by
  induction hc with
  | @mk h n t ty w hty w1 w2 happly htype hsize _ hout1 hout2 heq ih =>
    have hvars :
        (Block.vars n (some (ty.inputs (.vars n none)))).renameVar f =
          Block.vars (f n) (some ((ty.renameVar f).inputs (.vars (f n) none))) := by
      simp only [Block.renameVar_vars_some, Typ.renameVar_inputs, Block.renameVar_vars_none]
    have ha' := happly.renameVar f
    rw [hvars] at ha'
    have htype' : (w.renameVar f).type = some (hty.renameVar f) := by
      simp only [WHNF.renameVar_type, htype, Option.map_some]
    have hsize' :
        (w.renameVar f).args.size =
          ((hty.renameVar f).inputs (.terms (w.renameVar f).args)).size := by
      simpa only [WHNF.renameVar_args, Terms.renameVar_size, Typ.inputs_size,
        Typ.renameVar_mvar] using hsize
    have hout1' : GroundApplyH ρ (h + 1) (hty.renameVar f).output
        (.terms (w.renameVar f).args) (w1.renameVar f) := by
      simpa only [Typ.renameVar_output, Block.renameVar_terms, WHNF.renameVar_args]
        using hout1.renameVar f
    have hout2' : GroundApplyH ρ (h + 1) (ty.renameVar f).output
        (.vars (f n) (some ((ty.renameVar f).inputs (.vars (f n) none)))) (w2.renameVar f) := by
      have := hout2.renameVar f
      rw [hvars, Typ.renameVar_output] at this
      exact this
    have heq' := heq.renameVar (fun k hk ↦ hf k (by omega))
    rw [hf n (Nat.le_refl n)] at heq'
    refine .mk ha' htype' hsize' ?_ hout1' hout2' heq'
    intro i a' inp' ha hinp
    simp only [WHNF.renameVar_args, Terms.renameVar_get?, Option.map_eq_some_iff] at ha
    rcases ha with ⟨a, ha0, rfl⟩
    have hinpEq :
        (hty.renameVar f).inputs (.terms (w.args.renameVar f)) =
          (hty.inputs (.terms w.args)).renameVar f := by
      simp only [Typ.renameVar_inputs, Block.renameVar_terms]
    simp only [WHNF.renameVar_args] at hinp
    rw [hinpEq, Types.renameVar_get?, Option.map_eq_some_iff] at hinp
    rcases hinp with ⟨inp, hinp0, rfl⟩
    have hsub := ih i a inp ha0 hinp0 (fun k hk ↦ hf k (by omega))
    rwa [hf n (Nat.le_refl n)] at hsub

private def shiftUp (m d k : Nat) : Nat := if k < m then k else k + d

private def shiftDown (m d k : Nat) : Nat := if k < m then k else k - d

theorem GroundTermEqH.fresh_le {ρ : Env} {h m n₁ n₂ : Nat} {t1 t2 : Term}
    (ht1 : t1.BlockIdsLt m) (ht2 : t2.BlockIdsLt m) (hm1 : m ≤ n₁) (h12 : n₁ ≤ n₂) :
    GroundTermEqH ρ h n₁ t1 t2 ↔ GroundTermEqH ρ h n₂ t1 t2 := by
  let d := n₂ - n₁
  constructor
  · intro heq
    have hfix : ∀ k < m, shiftUp m d k = k := fun k hk ↦ by simp [shiftUp, hk]
    have hstep : ∀ k ≥ n₁, shiftUp m d (k + 1) = shiftUp m d k + 1 := fun k hk ↦ by
      have hk1 : ¬(k < m) := by omega
      have hk2 : ¬(k + 1 < m) := by omega
      simp [shiftUp, hk1, hk2]; omega
    have hval : shiftUp m d n₁ = n₂ := by
      have : ¬(n₁ < m) := by omega
      simp [shiftUp, this, d]; omega
    have hr := heq.renameVar hstep
    rw [hval, Term.renameVar_eq_self hfix ht1, Term.renameVar_eq_self hfix ht2] at hr
    exact hr
  · intro heq
    have hfix : ∀ k < m, shiftDown m d k = k := fun k hk ↦ by simp [shiftDown, hk]
    have hstep : ∀ k ≥ n₂, shiftDown m d (k + 1) = shiftDown m d k + 1 := fun k hk ↦ by
      have hk1 : ¬(k < m) := by omega
      have hk2 : ¬(k + 1 < m) := by omega
      simp [shiftDown, hk1, hk2, d]; omega
    have hval : shiftDown m d n₂ = n₁ := by
      have : ¬(n₂ < m) := by omega
      simp [shiftDown, this, d]; omega
    have hr := heq.renameVar hstep
    rw [hval, Term.renameVar_eq_self hfix ht1, Term.renameVar_eq_self hfix ht2] at hr
    exact hr

/-- Block-ID freshness (α-equivalence) invariance for `GroundTermEqH`. -/
theorem GroundTermEqH.fresh_invariant {ρ : Env} {h m n₁ n₂ : Nat} {t1 t2 : Term}
    (ht1 : t1.BlockIdsLt m) (ht2 : t2.BlockIdsLt m) (hm1 : m ≤ n₁) (hm2 : m ≤ n₂) :
    GroundTermEqH ρ h n₁ t1 t2 ↔ GroundTermEqH ρ h n₂ t1 t2 := by
  by_cases h12 : n₁ ≤ n₂
  · exact GroundTermEqH.fresh_le ht1 ht2 hm1 h12
  · exact (GroundTermEqH.fresh_le ht1 ht2 hm2 (by omega)).symm

/-- Block-ID freshness invariance for `GroundWHNFEqH`. -/
theorem GroundWHNFEqH.fresh_invariant {ρ : Env} {h m n₁ n₂ : Nat} {w1 w2 : WHNF}
    (hw1 : w1.BlockIdsLt m) (hw2 : w2.BlockIdsLt m) (hm1 : m ≤ n₁) (hm2 : m ≤ n₂) :
    GroundWHNFEqH ρ h n₁ w1 w2 ↔ GroundWHNFEqH ρ h n₂ w1 w2 := by
  constructor
  · intro heq
    cases heq with
    | mk hh hs hargs =>
      refine .mk hh hs fun i t1 t2 ht1 ht2 ↦ ?_
      exact (GroundTermEqH.fresh_invariant
        (hw1.args_lt.get? ht1) (hw2.args_lt.get? ht2) hm1 hm2).mp (hargs i t1 t2 ht1 ht2)
  · intro heq
    cases heq with
    | mk hh hs hargs =>
      refine .mk hh hs fun i t1 t2 ht1 ht2 ↦ ?_
      exact (GroundTermEqH.fresh_invariant
        (hw1.args_lt.get? ht1) (hw2.args_lt.get? ht2) hm1 hm2).mpr (hargs i t1 t2 ht1 ht2)

theorem GroundCheckH.fresh_le {ρ : Env} {h m n₁ n₂ : Nat} {t : Term} {ty : Typ}
    (ht : t.BlockIdsLt m) (hty : ty.BlockIdsLt m) (hm1 : m ≤ n₁) (h12 : n₁ ≤ n₂) :
    GroundCheckH ρ h n₁ t ty ↔ GroundCheckH ρ h n₂ t ty := by
  let d := n₂ - n₁
  constructor
  · intro hc
    have hfix : ∀ k < m, shiftUp m d k = k := fun k hk ↦ by simp [shiftUp, hk]
    have hstep : ∀ k ≥ n₁, shiftUp m d (k + 1) = shiftUp m d k + 1 := fun k hk ↦ by
      have hk1 : ¬(k < m) := by omega
      have hk2 : ¬(k + 1 < m) := by omega
      simp [shiftUp, hk1, hk2]; omega
    have hval : shiftUp m d n₁ = n₂ := by
      have : ¬(n₁ < m) := by omega
      simp [shiftUp, this, d]; omega
    have hr := hc.renameVar hstep
    rw [hval, Term.renameVar_eq_self hfix ht, Typ.renameVar_eq_self hfix hty] at hr
    exact hr
  · intro hc
    have hfix : ∀ k < m, shiftDown m d k = k := fun k hk ↦ by simp [shiftDown, hk]
    have hstep : ∀ k ≥ n₂, shiftDown m d (k + 1) = shiftDown m d k + 1 := fun k hk ↦ by
      have hk1 : ¬(k < m) := by omega
      have hk2 : ¬(k + 1 < m) := by omega
      simp [shiftDown, hk1, hk2, d]; omega
    have hval : shiftDown m d n₂ = n₁ := by
      have : ¬(n₂ < m) := by omega
      simp [shiftDown, this, d]; omega
    have hr := hc.renameVar hstep
    rw [hval, Term.renameVar_eq_self hfix ht, Typ.renameVar_eq_self hfix hty] at hr
    exact hr

/-- Block-ID freshness (α-equivalence) invariance for `GroundCheckH`. -/
theorem GroundCheckH.fresh_invariant {ρ : Env} {h m n₁ n₂ : Nat} {t : Term} {ty : Typ}
    (ht : t.BlockIdsLt m) (hty : ty.BlockIdsLt m) (hm1 : m ≤ n₁) (hm2 : m ≤ n₂) :
    GroundCheckH ρ h n₁ t ty ↔ GroundCheckH ρ h n₂ t ty := by
  by_cases h12 : n₁ ≤ n₂
  · exact GroundCheckH.fresh_le ht hty hm1 h12
  · exact (GroundCheckH.fresh_le ht hty hm2 (by omega)).symm

/-- Freshness invariance for `GroundTermEq`. -/
theorem groundTermEq_fresh_invariant {ρ : Env} {m n₁ n₂ : Nat} {t1 t2 : Term}
    (ht1 : t1.BlockIdsLt m) (ht2 : t2.BlockIdsLt m) (hm1 : m ≤ n₁) (hm2 : m ≤ n₂) :
    GroundTermEq ρ n₁ t1 t2 ↔ GroundTermEq ρ n₂ t1 t2 :=
  exists_congr fun _ ↦ GroundTermEqH.fresh_invariant ht1 ht2 hm1 hm2

/-- Freshness invariance for `GroundCheck`. -/
theorem groundCheck_fresh_invariant {ρ : Env} {m n₁ n₂ : Nat} {t : Term} {ty : Typ}
    (ht : t.BlockIdsLt m) (hty : ty.BlockIdsLt m) (hm1 : m ≤ n₁) (hm2 : m ≤ n₂) :
    GroundCheck ρ n₁ t ty ↔ GroundCheck ρ n₂ t ty :=
  exists_congr fun _ ↦ GroundCheckH.fresh_invariant ht hty hm1 hm2

/-! ### Invariance Under Metavariable-ID Bisimulation (`TreeEq`) -/

theorem GroundApplyH.treeEq {ρ₁ ρ₂ : Env} {h : Nat} {t₁ t₂ : Term} {args₁ args₂ : Block}
    {w₁ : WHNF} (ha : GroundApplyH ρ₁ h t₁ args₁ w₁)
    (ht : Term.TreeEq ρ₁ ρ₂ t₁ t₂) (hargs : Block.TreeEq ρ₁ ρ₂ args₁ args₂) :
    ∃ w₂, GroundApplyH ρ₂ h t₂ args₂ w₂ ∧ WHNF.TreeEq ρ₁ ρ₂ w₁ w₂ := by
  induction ha generalizing t₂ args₂ with
  | @vars h t₁ args₁ a₁ bid types₁ hassn1 hblk1 =>
    rcases ht with ⟨hm, hes⟩
    cases hm with
    | @node _ _ a₁' a₂ h1 h2 hdb hidx hsize hargsEq =>
      rw [hassn1] at h1; cases h1
      have hes' : BlockList.TreeEq ρ₁ ρ₂ (args₁ :: t₁.es) (args₂ :: t₂.es) := .cons hargs hes
      rcases BlockList.TreeEq.getElem? (i := a₁.debruijn) hes' with
        ⟨hn1, _⟩ | ⟨b₁, b₂, hb1, hb2, hbEq⟩
      · rw [hblk1] at hn1; cases hn1
      · rw [hblk1] at hb1; cases hb1
        cases hbEq with
        | varsNone =>
          refine ⟨{ head := { blockId := bid, index := a₂.index }, type := none,
                    args := .mk a₂.args (args₂ :: t₂.es) },
            .vars h2 (hdb ▸ hb2), by simp [hidx], trivial, .mk hsize hargsEq hes'⟩
        | @varsSome _ ts₁ ts₂ hts =>
          refine ⟨{ head := { blockId := bid, index := a₂.index },
                    type := ts₂.get? a₂.index,
                    args := .mk a₂.args (args₂ :: t₂.es) },
            .vars h2 (hdb ▸ hb2), by simp [hidx], ?_, .mk hsize hargsEq hes'⟩
          change match ts₁.get? a₁.index, ts₂.get? a₂.index with
            | none, none => True
            | some ty₁, some ty₂ => Typ.TreeEq ρ₁ ρ₂ ty₁ ty₂
            | _, _ => False
          cases hgt1 : ts₁.get? a₁.index with
          | none =>
            have hnot1 : ¬(a₁.index < ts₁.size) := by
              intro hlt
              have hs' := Types.get?_isSome_iff.mpr hlt
              rw [hgt1] at hs'; cases hs'
            have hnot2 : ¬(a₂.index < ts₂.size) := by rw [← hidx, ← hts.size_eq]; exact hnot1
            cases hgt2 : ts₂.get? a₂.index with
            | none => trivial
            | some _ =>
              have hs2 : a₂.index < ts₂.size := Types.get?_isSome_iff.mp (by rw [hgt2]; rfl)
              exact absurd hs2 hnot2
          | some ty1 =>
            have hi1 : a₁.index < ts₁.size := Types.get?_isSome_iff.mp (by rw [hgt1]; rfl)
            have hi2 : a₂.index < ts₂.size := hidx ▸ hts.size_eq ▸ hi1
            have hsome2 := Types.get?_isSome_iff.mpr hi2
            cases hgt2 : ts₂.get? a₂.index with
            | none => rw [hgt2] at hsome2; cases hsome2
            | some ty2 => exact hts.get? hgt1 (hidx ▸ hgt2)
  | @terms h t₁ args₁ a₁ ts₁ headTerm₁ w₁ hassn1 hblk1 hget1 _ ih =>
    rcases ht with ⟨hm, hes⟩
    cases hm with
    | @node _ _ a₁' a₂ h1 h2 hdb hidx hsize hargsEq =>
      rw [hassn1] at h1; cases h1
      have hes' : BlockList.TreeEq ρ₁ ρ₂ (args₁ :: t₁.es) (args₂ :: t₂.es) := .cons hargs hes
      rcases BlockList.TreeEq.getElem? (i := a₁.debruijn) hes' with
        ⟨hn1, _⟩ | ⟨b₁, b₂, hb1, hb2, hbEq⟩
      · rw [hblk1] at hn1; cases hn1
      · rw [hblk1] at hb1; cases hb1
        cases hbEq with
        | @terms _ ts₂ hts =>
          have hi1 : a₁.index < ts₁.size := Terms.get?_isSome_iff.mp (by rw [hget1]; rfl)
          have hi2 : a₂.index < ts₂.size := hidx ▸ hts.size_eq ▸ hi1
          have hsome2 := Terms.get?_isSome_iff.mpr hi2
          cases hget2 : ts₂.get? a₂.index with
          | none => rw [hget2] at hsome2; cases hsome2
          | some headTerm₂ =>
            have hheadEq : Term.TreeEq ρ₁ ρ₂ headTerm₁ headTerm₂ :=
              hts.get? hget1 (hidx ▸ hget2)
            rcases ih hheadEq (.terms (.mk hsize hargsEq hes')) with ⟨w₂, hw2, hwEq⟩
            exact ⟨w₂, .terms h2 (hdb ▸ hb2) hget2 hw2, hwEq⟩

mutual
  /-- Metavariable-ID bisimulation preserves `GroundTermEqH` at the exact same height `h`. -/
  theorem groundTermEqH_treeEq {ρ₁ ρ₂ : Env} {h n : Nat} {t1 t2 t1' t2' : Term}
      (heq : GroundTermEqH ρ₁ h n t1 t2)
      (h1 : Term.TreeEq ρ₁ ρ₂ t1 t1') (h2 : Term.TreeEq ρ₁ ρ₂ t2 t2') :
      GroundTermEqH ρ₂ h n t1' t2' := by
    cases heq with
    | mk ha1 ha2 hw =>
      rcases ha1.treeEq h1 .varsNone with ⟨w1', ha1', hw1Eq⟩
      rcases ha2.treeEq h2 .varsNone with ⟨w2', ha2', hw2Eq⟩
      exact .mk ha1' ha2' (groundWHNFEqH_treeEq hw hw1Eq hw2Eq)

  /-- Metavariable-ID bisimulation preserves `GroundWHNFEqH` at the exact same height `h`. -/
  theorem groundWHNFEqH_treeEq {ρ₁ ρ₂ : Env} {h n : Nat} {w1 w2 w1' w2' : WHNF}
      (heq : GroundWHNFEqH ρ₁ h n w1 w2)
      (h1 : WHNF.TreeEq ρ₁ ρ₂ w1 w1') (h2 : WHNF.TreeEq ρ₁ ρ₂ w2 w2') :
      GroundWHNFEqH ρ₂ h n w1' w2' := by
    cases heq with
    | mk hh hs hargs =>
      refine .mk (h1.head_eq.symm.trans (hh.trans h2.head_eq))
        (h1.args_eq.size_eq.symm.trans (hs.trans h2.args_eq.size_eq)) ?_
      intro i a1' a2' ha1' ha2'
      have hi1' : i < w1'.args.size := Terms.get?_isSome_iff.mp (by rw [ha1']; rfl)
      have hi1 : i < w1.args.size := h1.args_eq.size_eq ▸ hi1'
      have hi2 : i < w2.args.size := hs ▸ hi1
      have hsome1 := Terms.get?_isSome_iff.mpr hi1
      have hsome2 := Terms.get?_isSome_iff.mpr hi2
      cases ha1 : w1.args.get? i with
      | none => rw [ha1] at hsome1; cases hsome1
      | some a1 =>
        cases ha2 : w2.args.get? i with
        | none => rw [ha2] at hsome2; cases hsome2
        | some a2 =>
          exact groundTermEqH_treeEq (hargs i a1 a2 ha1 ha2)
            (h1.args_eq.get? ha1 ha1') (h2.args_eq.get? ha2 ha2')
end

/-- Metavariable-ID bisimulation preserves `GroundCheckH` at the exact same height `h`. -/
theorem groundCheckH_treeEq {ρ₁ ρ₂ : Env} {h n : Nat} {t t' : Term} {ty ty' : Typ}
    (hc : GroundCheckH ρ₁ h n t ty)
    (ht : Term.TreeEq ρ₁ ρ₂ t t') (hty : Typ.TreeEq ρ₁ ρ₂ ty ty') :
    GroundCheckH ρ₂ h n t' ty' := by
  induction hc generalizing t' ty' with
  | @mk h n t ty w hty0 w1 w2 happly htype hsize _ hout1 hout2 heq ih =>
    have hvarsEq :
        Block.TreeEq ρ₁ ρ₂ (.vars n (some (ty.inputs (.vars n none))))
          (.vars n (some (ty'.inputs (.vars n none)))) :=
      .varsSome (hty.inputs .varsNone)
    rcases happly.treeEq ht hvarsEq with ⟨w', happly', hwEq⟩
    have htype' : ∃ hty0', w'.type = some hty0' ∧ Typ.TreeEq ρ₁ ρ₂ hty0 hty0' := by
      have h21 := hwEq.type_eq
      rw [htype] at h21
      cases hwt' : w'.type with
      | none => rw [hwt'] at h21; exact h21.elim
      | some hty0' =>
        rw [hwt'] at h21
        exact ⟨hty0', rfl, h21⟩
    rcases htype' with ⟨hty0', htype', hhtyEq⟩
    have hinpEq :
        Types.TreeEq ρ₁ ρ₂ (hty0.inputs (.terms w.args)) (hty0'.inputs (.terms w'.args)) :=
      hhtyEq.inputs (.terms hwEq.args_eq)
    have hsize' : w'.args.size = (hty0'.inputs (.terms w'.args)).size :=
      hwEq.args_eq.size_eq.symm.trans (hsize.trans hinpEq.size_eq)
    rcases hout1.treeEq hhtyEq.output (.terms hwEq.args_eq) with ⟨w1', hout1', hw1Eq⟩
    rcases hout2.treeEq hty.output hvarsEq with ⟨w2', hout2', hw2Eq⟩
    refine .mk happly' htype' hsize' ?_ hout1' hout2' (groundWHNFEqH_treeEq heq hw1Eq hw2Eq)
    intro i a' inp' ha' hinp'
    have hi' : i < w'.args.size := Terms.get?_isSome_iff.mp (by rw [ha']; rfl)
    have hi : i < w.args.size := hwEq.args_eq.size_eq ▸ hi'
    have hsomeA := Terms.get?_isSome_iff.mpr hi
    have hsomeI := Types.get?_isSome_iff.mpr (hsize ▸ hi)
    cases ha0 : w.args.get? i with
    | none => rw [ha0] at hsomeA; cases hsomeA
    | some a =>
      cases hinp0 : (hty0.inputs (.terms w.args)).get? i with
      | none => rw [hinp0] at hsomeI; cases hsomeI
      | some inp =>
        exact ih i a inp ha0 hinp0 (hwEq.args_eq.get? ha0 ha') (hinpEq.get? hinp0 hinp')

/-! ### Fuel-Indexed Monadic Type Checker and Unification (Section 2, 3.1, 5.1) -/

/-- Unconditionally rigid constraint predicate (`main.tex:522`). -/
@[expose] def rigid : ConstraintM Bool := fun _ ↦ some true

/-- Total fuel-indexed β-reduction to WHNF inside `SearchM` (`main.tex:256-267`). -/
@[expose] def Term.applyFuel : Nat → Term → Block → ConstraintM Bool → SearchM WHNF
  | 0, _, _, _ => failSearch
  | fuel + 1, t, args, isRigid => do
    let es := args :: t.es
    let assn ← t.mvar.assignment isRigid
    let args' : Terms := .mk assn.args es
    match es[assn.debruijn]? with
    | none => failSearch
    | some (.vars bid types) =>
      pure {
        head := { blockId := bid, index := assn.index }
        type := types >>= (·.get? assn.index)
        args := args'
      }
    | some (.terms ts) =>
      match ts.get? assn.index with
      | none => failSearch
      | some headTerm => headTerm.applyFuel fuel (.terms args') isRigid

theorem Term.applyFuel_succ (fuel : Nat) (t : Term) (args : Block) (isRigid : ConstraintM Bool) :
    t.applyFuel (fuel + 1) args isRigid = (do
      let es := args :: t.es
      let assn ← t.mvar.assignment isRigid
      let args' : Terms := .mk assn.args es
      match es[assn.debruijn]? with
      | none => failSearch
      | some (.vars bid types) =>
        pure {
          head := { blockId := bid, index := assn.index }
          type := types >>= (·.get? assn.index)
          args := args'
        }
      | some (.terms ts) =>
        match ts.get? assn.index with
        | none => failSearch
        | some headTerm => headTerm.applyFuel fuel (.terms args') isRigid) := rfl

/-- Rigidity predicate checking whether applying `t` to `args` reduces without getting stuck on any
unassigned metavariable (`main.tex:523-526`). -/
@[expose] def other (fuel : Nat) (t : Term) (args : Block) : ConstraintM Bool := fun ρ ↦
  match (constraint (t.applyFuel fuel args rigid) 0).run ρ with
  | some cs => some cs.isEmpty
  | none => some false

mutual
  /-- Fuel-indexed monadic definitional equality of terms (`main.tex:103-106`). -/
  @[expose] def termEqFuel : Nat → Term → Term → Judgment
    | 0, _, _ => failJudgment
    | fuel + 1, t1, t2 => judgment do
      let vars ← liftJudgment (fresh none)
      let w1 ← t1.applyFuel (fuel + 1) vars (other (fuel + 1) t2 vars)
      let w2 ← t2.applyFuel (fuel + 1) vars rigid
      liftJudgment (whnfEqFuel fuel w1 w2)
  termination_by f _ _ => (f, 2, 0)

  /-- Fuel-indexed monadic structural equality of WHNF terms (`main.tex:111-116`). -/
  @[expose] def whnfEqFuel : Nat → WHNF → WHNF → Judgment
    | 0, _, _ => failJudgment
    | fuel + 1, w1, w2 =>
      if w1.head == w2.head && w1.args.size == w2.args.size then
        whnfEqArgs fuel w1.args w2.args 0
      else failJudgment
  termination_by f _ _ => (f, 1, 0)

  /-- Loop over argument spines in `whnfEqFuel` (`main.tex:113-114`). -/
  @[expose] def whnfEqArgs (fuel : Nat) (a1 a2 : Terms) (i : Nat) : Judgment :=
    if _ : i < a1.size then
      match a1.get? i, a2.get? i with
      | some t1, some t2 =>
        termEqFuel fuel t1 t2 *> whnfEqArgs fuel a1 a2 (i + 1)
      | _, _ => failJudgment
    else pure ()
  termination_by (fuel, 3, a1.size - i)
end

mutual
  /-- Fuel-indexed monadic dependent type checker (`main.tex:131-139`). -/
  @[expose] def checkFuel : Nat → Term → Typ → Judgment
    | 0, _, _ => failJudgment
    | fuel + 1, t, ty => judgment do
      let vars ← liftJudgment (fresh (some ty))
      let ⟨_head, headType, args⟩ ← t.applyFuel (fuel + 1) vars (fun _ ↦ some false)
      match headType with
      | none => failSearch
      | some hty =>
        let inputs := hty.inputs (.terms args)
        if args.size == inputs.size then
          liftJudgment (checkArgs fuel args inputs 0)
          let w1 ← hty.output.applyFuel (fuel + 1) (.terms args) (other (fuel + 1) ty.output vars)
          let w2 ← ty.output.applyFuel (fuel + 1) vars rigid
          liftJudgment (whnfEqFuel fuel w1 w2)
        else failSearch
  termination_by f _ _ => (f, 1, 0)

  /-- Loop over arguments and expected input types in `checkFuel` (`main.tex:135-136`). -/
  @[expose] def checkArgs (fuel : Nat) (args : Terms) (inputs : Types) (i : Nat) : Judgment :=
    if _ : i < args.size then
      match args.get? i, inputs.get? i with
      | some a, some inp =>
        checkFuel fuel a inp *> checkArgs fuel args inputs (i + 1)
      | _, _ => failJudgment
    else pure ()
  termination_by (fuel, 2, args.size - i)
end

/-! ### Exact Characterization of `other` Rigidity Predicate (Section 5.1, `main.tex:523-526`) -/

private theorem applyFuel_empty_iff_groundApplyH :
    ∀ (fuel : Nat) (ρ : Env) (t : Term) (args : Block) (isRigid : ConstraintM Bool)
      (n : Nat),
      (∃ n', (t.applyFuel fuel args isRigid).run (fun _ s _ ↦ some ((), s)) (n, #[]) ρ =
        some ((), n', #[])) ↔
      ∃ w, GroundApplyH ρ fuel t args w
  | 0, _, _, _, _, _ => by
    constructor
    · rintro ⟨_, h⟩; simp [Term.applyFuel, failSearch] at h
    · rintro ⟨_, h⟩; cases h
  | fuel + 1, ρ, t, args, isRigid, n => by
    simp only [Term.applyFuel, ContT.run_bind]
    cases hm : Env.lookup ρ t.mvar with
    | none =>
      rw [mvar_assignment_none hm]
      constructor
      · rintro ⟨_, h⟩
        injection h with hEq
        have hsz := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.2.size) hEq
        simp at hsz
      · rintro ⟨_, h⟩
        cases h with
        | vars hassn _ => rw [hm] at hassn; cases hassn
        | terms hassn _ _ _ => rw [hm] at hassn; cases hassn
    | some assn =>
      rw [mvar_assignment_some hm]
      cases hblk : (args :: t.es)[assn.debruijn]? with
      | none =>
        simp only [failSearch_run]
        constructor
        · rintro ⟨_, h⟩; cases h
        · rintro ⟨_, h⟩
          cases h with
          | vars hassn hb => rw [hm] at hassn; cases hassn; rw [hblk] at hb; cases hb
          | terms hassn hb _ _ => rw [hm] at hassn; cases hassn; rw [hblk] at hb; cases hb
      | some blk =>
        cases blk with
        | vars bid types =>
          simp only [ContT.run_pure]
          constructor
          · intro _; exact ⟨_, .vars hm hblk⟩
          · intro _; exact ⟨n, rfl⟩
        | terms ts =>
          dsimp only
          cases hget : ts.get? assn.index with
          | none =>
            dsimp only
            simp only [failSearch_run]
            constructor
            · rintro ⟨_, h⟩; cases h
            · rintro ⟨_, h⟩
              cases h with
              | vars hassn hb => rw [hm] at hassn; cases hassn; rw [hblk] at hb; cases hb
              | terms hassn hb hg _ =>
                rw [hm] at hassn; cases hassn; rw [hblk] at hb; cases hb
                rw [hget] at hg; cases hg
          | some headTerm =>
            dsimp only
            rw [applyFuel_empty_iff_groundApplyH fuel ρ headTerm
              (.terms (.mk assn.args (args :: t.es))) isRigid n]
            constructor
            · rintro ⟨w, hw⟩; exact ⟨w, .terms hm hblk hget hw⟩
            · rintro ⟨w, hw⟩
              cases hw with
              | vars hassn hb => rw [hm] at hassn; cases hassn; rw [hblk] at hb; cases hb
              | terms hassn hb hg hred =>
                rw [hm] at hassn; cases hassn; rw [hblk] at hb; cases hb
                rw [hget] at hg; cases hg
                exact ⟨w, hred⟩

/-- Exact characterization of `other` (`main.tex:523-526`): `(other fuel t args).run ρ` returns
`some true` if and only if applying `t` to `args` reduces to a rigid WHNF under `ρ` within `fuel`
steps without getting stuck on any unassigned metavariable. -/
theorem other_eq_true_iff_rigid (fuel : Nat) (t : Term) (args : Block) (ρ : Env) :
    (other fuel t args).run ρ = some true ↔ ∃ w, GroundApplyH ρ fuel t args w := by
  change (match (constraint (t.applyFuel fuel args rigid) 0).run ρ with
    | some cs => some cs.isEmpty
    | none => some false) = some true ↔ _
  rw [constraint_run]
  cases hrun : (t.applyFuel fuel args rigid).run (fun _ s _ ↦ some ((), s)) (0, #[]) ρ with
  | none =>
    simp only [Option.map_none, Option.some.injEq, Bool.false_eq_true, false_iff]
    rintro ⟨w, hw⟩
    have ⟨n', hn'⟩ := (applyFuel_empty_iff_groundApplyH fuel ρ t args rigid 0).mpr ⟨w, hw⟩
    rw [hrun] at hn'
    cases hn'
  | some res =>
    rcases res with ⟨⟨⟩, n', cs⟩
    simp only [Option.map_some, Option.some.injEq, Array.isEmpty_iff_size_eq_zero]
    constructor
    · intro hsz
      have hcs : cs = #[] := Array.eq_empty_of_size_eq_zero hsz
      subst hcs
      exact (applyFuel_empty_iff_groundApplyH fuel ρ t args rigid 0).mp ⟨n', hrun⟩
    · rintro ⟨w, hw⟩
      have ⟨n'', hn''⟩ := (applyFuel_empty_iff_groundApplyH fuel ρ t args rigid 0).mpr ⟨w, hw⟩
      rw [hrun] at hn''
      injection hn'' with hEq
      have hcs : cs = #[] := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.2) hEq
      subst hcs
      rfl

end Papers.arxiv_2603_01463

end
