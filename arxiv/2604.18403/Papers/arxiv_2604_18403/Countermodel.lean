module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Eugenio Orlandelli, "Nested
   Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability
   Rules", arXiv:2604.18403 (v1), https://arxiv.org/abs/2604.18403v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18403.ProofSearch

/-!
# Canonical Countermodel Extraction from an Unprovable Proof-Search Branch

Construction of the canonical countermodel `countermodel` on equivalence classes of terms under
`branchTermRel` from an infinite unprovable branch `unprovableBranch`, together with atomic truth
compatibility (`countermodel_npred_mem_of_hasFormAt`, `countermodel_pred_not_mem`) and frame
condition verification (`countermodel_satisfies_cond`, `countermodel_in_frameClass`).

## Main declarations

- `Papers.arxiv_2604_18403.branchTermRel`, `branchTermRel_refl`, `branchTermRel_euclidean`,
  `branchTermRel_symm`, `branchTermRel_trans`, `branchTermRel_equivalence`: term equivalence.
- `Papers.arxiv_2604_18403.countermodel`: canonical model extracted from `unprovableBranch`.
- `Papers.arxiv_2604_18403.countermodel_evalTerm`, `countermodel_npred_mem_of_hasFormAt`,
  `countermodel_pred_not_mem`: term evaluation and predicate consistency.
- `Papers.arxiv_2604_18403.countermodel_satisfies_cond`, `countermodel_in_frameClass`:
  verification that `countermodel` lies in `FrameClass C`.

## Source correspondence

`app-proofs.tex:108-193` (countermodel extraction and frame condition verification).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section TermEquivalence

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}
variable [DecidableEq Name] [Infinite Name] [Countable Name]
  [Infinite Var] [Countable Var] [Countable Con] [∀ m, Countable (Rel m)]

public section

/-- Branch-induced term equivalence `t ~ s`: `t ≠ s` occurs in some component along
`unprovableBranch`. -/
def branchTermRel (C : Set FrameCond) (mode : DpMode)
    (G₀ : NestedSequent Name Var Con Rel) (t s : Term Var Con) : Prop :=
  ∃ u k, HasFormAt (unprovableBranch C mode G₀ k) u (.neq (.free t) (.free s))

theorem branchTermRel_iff (C : Set FrameCond) (mode : DpMode)
    (G₀ : NestedSequent Name Var Con Rel) (t s : Term Var Con) :
    branchTermRel C mode G₀ t s ↔
      ∃ u k, HasFormAt (unprovableBranch C mode G₀ k) u (.neq (.free t) (.free s)) := by
  conv_lhs => unfold branchTermRel

/-- Reflexivity of `branchTermRel` via `branch_nidref_sat` at the root of `G₀`. -/
theorem branchTermRel_refl {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀)
    (t : Term Var Con) : branchTermRel C mode G₀ t t := by
  have hw : G₀.name ∈ (unprovableBranch C mode G₀ 0).names := by
    simp [NestedSequent.name_mem_names]
  obtain ⟨k, hk⟩ := branch_nidref_sat hwn hunp hw t
  exact (branchTermRel_iff C mode G₀ t t).mpr ⟨G₀.name, k, hk⟩

/-- Euclideanity of `branchTermRel` via `branch_idrig_sat` and `branch_idrep_sat`. -/
theorem branchTermRel_euclidean {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀)
    {t s r : Term Var Con} (hts : branchTermRel C mode G₀ t s)
    (htr : branchTermRel C mode G₀ t r) : branchTermRel C mode G₀ s r := by
  rw [branchTermRel_iff] at hts htr ⊢
  obtain ⟨u, _, h₁⟩ := hts
  obtain ⟨_, _, h₂⟩ := htr
  obtain ⟨_, h₃⟩ := branch_idrig_sat hwn hunp h₂ h₁.mem_names
  let N : Formula Var Con Rel 1 := .neq (.bvar 0) (.free r)
  have hN : N.IsNegLiteral := by simp [N]
  have hNt : N.open0 t = .neq (.free t) (.free r) := by simp [N]
  have hNs : N.open0 s = .neq (.free s) (.free r) := by simp [N]
  obtain ⟨k₄, h₄⟩ := branch_idrep_sat hwn hunp h₁ hN (hNt ▸ h₃)
  exact ⟨u, k₄, hNs ▸ h₄⟩

/-- Symmetry of `branchTermRel`. -/
theorem branchTermRel_symm {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀)
    {t s : Term Var Con} (hts : branchTermRel C mode G₀ t s) :
    branchTermRel C mode G₀ s t :=
  branchTermRel_euclidean hwn hunp hts (branchTermRel_refl hwn hunp t)

/-- Transitivity of `branchTermRel`. -/
theorem branchTermRel_trans {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀)
    {t s r : Term Var Con} (hts : branchTermRel C mode G₀ t s)
    (hsr : branchTermRel C mode G₀ s r) :
    branchTermRel C mode G₀ t r :=
  branchTermRel_euclidean hwn hunp (branchTermRel_symm hwn hunp hts) hsr

/-- Equivalence relation instance for `branchTermRel`. -/
theorem branchTermRel_equivalence {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀) :
    Equivalence
      (branchTermRel C mode G₀ (Name := Name) (Var := Var) (Con := Con) (Rel := Rel)) :=
  ⟨branchTermRel_refl hwn hunp, fun h ↦ branchTermRel_symm hwn hunp h,
    fun h₁ h₂ ↦ branchTermRel_trans hwn hunp h₁ h₂⟩

end

end TermEquivalence

section CountermodelConstruction

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}
variable [DecidableEq Name] [Infinite Name] [Countable Name]
  [Infinite Var] [Countable Var] [Countable Con] [∀ m, Countable (Rel m)]

public section

/-- Canonical countermodel extracted from the infinite unprovable branch `unprovableBranch`. -/
noncomputable def countermodel (C : Set FrameCond) (mode : DpMode)
    (G₀ : NestedSequent Name Var Con Rel) : Model.{u₄, max u₁ u₂} Con Rel where
  W := {u : Name // ∃ k, u ∈ (unprovableBranch C mode G₀ k).names}
  w_nonempty := ⟨⟨G₀.name, 0, by simp [NestedSequent.name_mem_names]⟩⟩
  R := {p | ∃ k, (unprovableBranch C mode G₀ k).PropPathLang p.1.1
    ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) p.2.1}
  U := Quot (branchTermRel C mode G₀ (Name := Name) (Var := Var) (Con := Con) (Rel := Rel))
  u_nonempty := by
    obtain ⟨x, _⟩ := Infinite.exists_notMem_finset (∅ : Finset Var)
    exact ⟨Quot.mk _ (.fvar x)⟩
  D u := {q | ∃ t k, HasTermAt (unprovableBranch C mode G₀ k) u.1 t ∧ q = Quot.mk _ t}
  predInterp u {m} P := {xs | ∃ ts : Fin m → Term Var Con,
    (∃ k, HasFormAt (unprovableBranch C mode G₀ k) u.1 (.npred P (fun i ↦ .free (ts i)))) ∧
    xs = (fun i ↦ Quot.mk (branchTermRel C mode G₀) (ts i))}
  constInterp _ a := Quot.mk _ (.con a)
  constInterp_rigid _ _ := rfl

/-- Underlying component name of a world in `countermodel`. -/
noncomputable def countermodelWorldName {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (u : (countermodel C mode G₀).W) : Name :=
  u.1

/-- Construct a world of `countermodel` from a name appearing along `unprovableBranch`. -/
noncomputable def countermodelMkWorld {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel}
    (z : Name) (hz : ∃ k, z ∈ (unprovableBranch C mode G₀ k).names) :
    (countermodel C mode G₀).W :=
  ⟨z, hz⟩

/-- Canonical variable assignment mapping `x` to `[x]` in `countermodel`. -/
noncomputable def countermodelAssign (C : Set FrameCond) (mode : DpMode)
    (G₀ : NestedSequent Name Var Con Rel) : Var → (countermodel C mode G₀).U :=
  fun x ↦ Quot.mk _ (.fvar x)

/-- Equivalence class `[t]` of a free term `t` in the outer domain of `countermodel`. -/
noncomputable def countermodelQuot (C : Set FrameCond) (mode : DpMode)
    (G₀ : NestedSequent Name Var Con Rel) (t : Term Var Con) : (countermodel C mode G₀).U :=
  Quot.mk _ t

/-- Root-preserving world interpretation mapping every name in `G₀.names` to itself. -/
noncomputable def countermodelRootInterp (C : Set FrameCond) (mode : DpMode)
    (G₀ : NestedSequent Name Var Con Rel) (z : Name) : (countermodel C mode G₀).W := by
  classical
  exact if hz : z ∈ G₀.names then ⟨z, 0, by simp [hz]⟩
    else ⟨G₀.name, 0, by simp [NestedSequent.name_mem_names]⟩

@[simp] theorem countermodelWorldName_mkWorld {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel}
    (z : Name) (hz : ∃ k, z ∈ (unprovableBranch C mode G₀ k).names) :
    countermodelWorldName (countermodelMkWorld (C := C) (mode := mode) (G₀ := G₀) z hz) = z := by
  conv_lhs => unfold countermodelWorldName countermodelMkWorld

theorem countermodelWorldName_mem {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (u : (countermodel C mode G₀).W) :
    ∃ k, countermodelWorldName u ∈ (unprovableBranch C mode G₀ k).names :=
  u.2

theorem countermodelRootInterp_name_of_mem {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} {z : Name} (hz : z ∈ G₀.names) :
    countermodelWorldName (countermodelRootInterp C mode G₀ z) = z := by
  classical
  simp [countermodelWorldName, countermodelRootInterp, hz]

theorem countermodelQuot_eq_iff {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀)
    {t s : Term Var Con} :
    countermodelQuot C mode G₀ t = countermodelQuot C mode G₀ s ↔
      branchTermRel C mode G₀ t s := by
  refine ⟨fun h ↦ ?_, fun h ↦ Quot.sound h⟩
  let P : Quot (branchTermRel C mode G₀ (Name := Name) (Var := Var)
      (Con := Con) (Rel := Rel)) → Prop :=
    Quot.lift (branchTermRel C mode G₀ t) fun a b hab ↦ propext
      ⟨fun hta ↦ branchTermRel_trans hwn hunp hta hab,
        fun htb ↦ branchTermRel_trans hwn hunp htb (branchTermRel_symm hwn hunp hab)⟩
  have ht : P (countermodelQuot C mode G₀ t) := branchTermRel_refl hwn hunp t
  rw [h] at ht
  exact ht

theorem countermodel_R_iff {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} {u v : (countermodel C mode G₀).W} :
    (u, v) ∈ (countermodel C mode G₀).R ↔
      ∃ k, (unprovableBranch C mode G₀ k).PropPathLang (countermodelWorldName u)
        ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) (countermodelWorldName v) := by
  rfl

theorem countermodel_mem_D_iff {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel}
    {u : (countermodel C mode G₀).W} {o : (countermodel C mode G₀).U} :
    o ∈ (countermodel C mode G₀).D u ↔
      ∃ t k, HasTermAt (unprovableBranch C mode G₀ k) (countermodelWorldName u) t ∧
        o = countermodelQuot C mode G₀ t := by
  rfl

theorem countermodel_hasTermAt_mem_D {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel}
    {u : (countermodel C mode G₀).W} {k : ℕ} {t : Term Var Con}
    (ht : HasTermAt (unprovableBranch C mode G₀ k) (countermodelWorldName u) t) :
    countermodelQuot C mode G₀ t ∈ (countermodel C mode G₀).D u :=
  ⟨t, k, ht, rfl⟩

/-- Evaluation of any free term `t` in `countermodel` under `countermodelAssign` equals `[t]`. -/
theorem countermodel_evalTerm (C : Set FrameCond) (mode : DpMode)
    (G₀ : NestedSequent Name Var Con Rel)
    (u : (countermodel C mode G₀).W) (t : Term Var Con) :
    (countermodel C mode G₀).evalTerm u (countermodelAssign C mode G₀) t =
      countermodelQuot C mode G₀ t := by
  cases t with
  | fvar x => rw [Model.evalTerm_fvar]; rfl
  | con a => rw [Model.evalTerm_con]; rfl

/-- Congruence of negative atomic predicate membership in `unprovableBranch` under
`branchTermRel`. -/
theorem countermodel_npred_mem_of_hasFormAt {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀)
    {k₁ : ℕ} {u : (countermodel C mode G₀).W} {m : ℕ} (P : Rel m)
    {ts ss : Fin m → Term Var Con}
    (hk : HasFormAt (unprovableBranch C mode G₀ k₁) (countermodelWorldName u)
      (.npred P (fun i ↦ .free (ts i))))
    (heq : ∀ i : Fin m, branchTermRel C mode G₀ (ts i) (ss i)) :
    ∃ k₂, HasFormAt (unprovableBranch C mode G₀ k₂) (countermodelWorldName u)
      (.npred P (fun i ↦ .free (ss i))) := by
  classical
  let arg : ℕ → Fin m → Term Var Con := fun j i ↦ if i.val < j then ss i else ts i
  have step : ∀ j : ℕ, j ≤ m →
      ∃ k, HasFormAt (unprovableBranch C mode G₀ k) (countermodelWorldName u)
        (.npred P (fun i ↦ .free (arg j i))) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨k₁, ?_⟩
      simpa [arg] using hk
    | succ j ih =>
      intro hj1
      obtain ⟨k, hkj⟩ := ih (Nat.le_of_succ_le hj1)
      let jFin : Fin m := ⟨j, hj1⟩
      obtain ⟨_, _, heqj⟩ := (branchTermRel_iff C mode G₀ _ _).mp (heq jFin)
      obtain ⟨_, heq'⟩ := branch_idrig_sat hwn hunp heqj hkj.mem_names
      let sarg : Fin m → ScopedTerm Var Con 1 :=
        fun i ↦ if i.val = j then .bvar 0 else .free (arg j i)
      let N : Formula Var Con Rel 1 := .npred P sarg
      have hN : N.IsNegLiteral := by simp [N]
      have hopen1 : N.open0 (ts jFin) = .npred P (fun i ↦ .free (arg j i)) := by
        simp only [N, Formula.openAt_npred]
        congr 1; funext i; dsimp only [sarg]
        by_cases hij : i.val = j
        · rw [ite_eq_left hij, ScopedTerm.openAt_inl_self]
          have hif : i = jFin := Fin.ext hij
          dsimp only [arg]
          rw [ite_eq_right (hij ▸ Nat.lt_irrefl j), hif]
        · rw [ite_eq_right hij, ScopedTerm.openAt_inr]
      have hopen2 : N.open0 (ss jFin) = .npred P (fun i ↦ .free (arg (j + 1) i)) := by
        simp only [N, Formula.openAt_npred]
        congr 1; funext i; dsimp only [sarg]
        by_cases hij : i.val = j
        · rw [ite_eq_left hij, ScopedTerm.openAt_inl_self]
          have hif : i = jFin := Fin.ext hij
          dsimp only [arg]
          rw [ite_eq_left (hij ▸ Nat.lt_succ_self j), hif]
        · rw [ite_eq_right hij, ScopedTerm.openAt_inr]
          dsimp only [arg]
          have hlt_iff : i.val < j + 1 ↔ i.val < j := by omega
          simp only [hlt_iff]
      obtain ⟨k', hk'⟩ := branch_idrep_sat hwn hunp heq' hN (hopen1 ▸ hkj)
      exact ⟨k', hopen2 ▸ hk'⟩
  obtain ⟨k₂, hk₂⟩ := step m le_rfl
  have hfin : (fun i : Fin m ↦ ScopedTerm.free (n := 0) (arg m i)) = fun i ↦ .free (ss i) := by
    funext i; dsimp only [arg]; rw [ite_eq_left i.isLt]
  exact ⟨k₂, hfin ▸ hk₂⟩

/-- Any negative predicate literal occurring at `u` along `unprovableBranch` is in `predInterp`. -/
theorem countermodel_npred_mem {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel}
    {k : ℕ} {u : (countermodel C mode G₀).W} {m : ℕ} (P : Rel m)
    {ts : Fin m → Term Var Con}
    (hk : HasFormAt (unprovableBranch C mode G₀ k) (countermodelWorldName u)
      (.npred P (fun i ↦ .free (ts i)))) :
    (fun i ↦ countermodelQuot C mode G₀ (ts i)) ∈
      (countermodel C mode G₀).predInterp u P := by
  change (fun i ↦ countermodelQuot C mode G₀ (ts i)) ∈ {xs | _}
  rw [Set.mem_ofPred_eq]
  exact ⟨ts, ⟨k, hk⟩, rfl⟩

/-- No positive predicate literal occurring at `u` along `unprovableBranch` belongs to
`predInterp`. -/
theorem countermodel_pred_not_mem {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀)
    {k : ℕ} {u : (countermodel C mode G₀).W} {m : ℕ} (P : Rel m)
    {ts : Fin m → Term Var Con}
    (hk : HasFormAt (unprovableBranch C mode G₀ k) (countermodelWorldName u)
      (.pred P (fun i ↦ .free (ts i)))) :
    (fun i ↦ countermodelQuot C mode G₀ (ts i)) ∉
      (countermodel C mode G₀).predInterp u P := by
  intro hmem
  change (fun i ↦ countermodelQuot C mode G₀ (ts i)) ∈ {xs | _} at hmem
  rw [Set.mem_ofPred_eq] at hmem
  obtain ⟨ss, ⟨k₁, hss⟩, heq⟩ := hmem
  have hrel : ∀ i : Fin m, branchTermRel C mode G₀ (ss i) (ts i) := fun i ↦
    (countermodelQuot_eq_iff hwn hunp).mp (congrFun heq i).symm
  obtain ⟨k₂, hts⟩ := countermodel_npred_mem_of_hasFormAt hwn hunp P hss hrel
  let kmax := max k k₂
  have h1 := branch_hasForm_mono hwn hunp (Nat.le_max_left k k₂) trivial hk
  have h2 := branch_hasForm_mono hwn hunp (Nat.le_max_right k k₂) trivial hts
  have h2' : HasFormAt (unprovableBranch C mode G₀ kmax) (countermodelWorldName u)
      (Formula.pred P (fun i ↦ .free (ts i))).neg := by
    rw [Formula.neg_pred]
    exact h2
  exact branch_not_ax hwn hunp kmax (countermodelWorldName u) (Formula.isLiteral_pred P _) h1 h2'

end

end CountermodelConstruction

section FrameConditions

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}
variable [DecidableEq Name] [Infinite Name] [Countable Name]
  [Infinite Var] [Countable Var] [Countable Con] [∀ m, Countable (Rel m)]

private theorem converse_replicate_fwd :
    ∀ n : ℕ, SetRel.PathWord.converse (List.replicate n .fwd) = List.replicate n .bwd
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, SetRel.PathWord.converse_cons, converse_replicate_fwd n,
      SetRel.PathLetter.inv_fwd, ← List.replicate_succ', List.replicate_succ]

private theorem relPow_countermodel_imp {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀) :
    ∀ (m : ℕ) (a b : (countermodel C mode G₀).W),
      (a, b) ∈ RelPow (countermodel C mode G₀).R m →
      ∃ j, (unprovableBranch C mode G₀ j).PropPathLang (countermodelWorldName a)
        ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang (List.replicate m .fwd))
        (countermodelWorldName b)
  | 0, a, b, hab => by
    rw [relPow_zero, SetRel.mem_id] at hab
    subst hab
    obtain ⟨j, hj⟩ := countermodelWorldName_mem a
    refine ⟨j, ?_⟩
    rw [NestedSequent.propPathLang_def]
    exact ⟨[], SetRel.PathGrammar.self_mem_lang _ _,
      ((unprovableBranch C mode G₀ j).propPath_nil_iff _ _).mpr ⟨hj, rfl⟩⟩
  | m + 1, a, b, hab => by
    rw [relPow_succ, SetRel.mem_comp] at hab
    obtain ⟨c, hac, hcb⟩ := hab
    obtain ⟨j₁, hp₁'⟩ := countermodel_R_iff.mp hac
    rw [NestedSequent.propPathLang_def] at hp₁'
    obtain ⟨s₁, hs₁, hp₁⟩ := hp₁'
    obtain ⟨j₂, hp₂'⟩ := relPow_countermodel_imp hwn hunp m c b hcb
    rw [NestedSequent.propPathLang_def] at hp₂'
    obtain ⟨s₂, hs₂, hp₂⟩ := hp₂'
    let j := max j₁ j₂
    have hp₁m := NestedSequent.propPath_mono
      (fun _ h ↦ branch_names_mono hwn hunp (Nat.le_max_left j₁ j₂) h)
      (branch_edges_mono hwn hunp (Nat.le_max_left j₁ j₂)) hp₁
    have hp₂m := NestedSequent.propPath_mono
      (fun _ h ↦ branch_names_mono hwn hunp (Nat.le_max_right j₁ j₂) h)
      (branch_edges_mono hwn hunp (Nat.le_max_right j₁ j₂)) hp₂
    refine ⟨j, ?_⟩
    rw [NestedSequent.propPathLang_def]
    refine ⟨s₁ ++ s₂, ?_, ((unprovableBranch C mode G₀ j).propPath_append_iff _ _ _ _).mpr
      ⟨countermodelWorldName c, hp₁m, hp₂m⟩⟩
    rw [SetRel.PathGrammar.mem_lang_iff] at hs₁ hs₂ ⊢
    rw [List.replicate_succ, show SetRel.PathLetter.fwd :: List.replicate m .fwd =
      [.fwd] ++ List.replicate m .fwd from rfl]
    exact SetRel.PathGrammar.Derives.append hs₁ hs₂

public section

/-- The canonical countermodel satisfies every frame condition `c ∈ C`. -/
theorem countermodel_satisfies_cond {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀)
    {c : FrameCond} (hc : c ∈ C) : (countermodel C mode G₀).toFrame.SatisfiesCond c := by
  cases c with
  | serial =>
    rw [Frame.satisfiesCond_serial, SetRel.isSerial_iff]
    intro u
    obtain ⟨k, hk⟩ := countermodelWorldName_mem u
    obtain ⟨n, vName, hedge⟩ := branch_d_sat hwn hunp hc hk
    have hvName : vName ∈ (unprovableBranch C mode G₀ n).names :=
      ((unprovableBranch C mode G₀ n).mem_names_of_mem_edges hedge).2
    refine ⟨countermodelMkWorld vName ⟨n, hvName⟩, countermodel_R_iff.mpr ⟨n, ?_⟩⟩
    rw [NestedSequent.propPathLang_def]
    refine ⟨[.fwd], fwd_mem_ofGpcSet_lang C, ?_⟩
    rw [NestedSequent.propPath_singleton_iff, SetRel.letterRel_fwd, countermodelWorldName_mkWorld]
    exact hedge
  | gpc n k =>
    rw [Frame.satisfiesCond_gpc, gpcSatisfied_gpcWord_iff]
    intro w u v hwu hwv
    obtain ⟨j₁, hp₁'⟩ := relPow_countermodel_imp hwn hunp n w u hwu
    rw [NestedSequent.propPathLang_def] at hp₁'
    obtain ⟨s₁, hs₁, hp₁⟩ := hp₁'
    obtain ⟨j₂, hp₂'⟩ := relPow_countermodel_imp hwn hunp k w v hwv
    rw [NestedSequent.propPathLang_def] at hp₂'
    obtain ⟨s₂, hs₂, hp₂⟩ := hp₂'
    let j := max j₁ j₂
    have hp₁m := ((unprovableBranch C mode G₀ j).propPath_converse_iff _ _ _).mp
      (NestedSequent.propPath_mono
        (fun _ h ↦ branch_names_mono hwn hunp (Nat.le_max_left j₁ j₂) h)
        (branch_edges_mono hwn hunp (Nat.le_max_left j₁ j₂)) hp₁)
    have hp₂m := NestedSequent.propPath_mono
      (fun _ h ↦ branch_names_mono hwn hunp (Nat.le_max_right j₁ j₂) h)
      (branch_edges_mono hwn hunp (Nat.le_max_right j₁ j₂)) hp₂
    refine countermodel_R_iff.mpr ⟨j, ?_⟩
    rw [NestedSequent.propPathLang_def]
    refine ⟨s₁.converse ++ s₂, ?_,
      ((unprovableBranch C mode G₀ j).propPath_append_iff _ _ _ _).mpr
        ⟨countermodelWorldName w, hp₁m, hp₂m⟩⟩
    rw [SetRel.PathGrammar.mem_lang_iff] at hs₁ hs₂ ⊢
    have hs₁' := SetRel.PathGrammar.Derives.converse
      (SetRel.PathGrammar.isSymm_ofGpcSet (gpcSet C)) hs₁
    rw [converse_replicate_fwd n] at hs₁'
    have hstep : (SetRel.PathGrammar.ofGpcSet (gpcSet C)).Derives [.fwd]
        (FrameCond.gpcWord n k) :=
      Relation.ReflTransGen.single (SetRel.PathGrammar.step_of_mem
        (r := ⟨.fwd, FrameCond.gpcWord n k⟩)
        (SetRel.PathGrammar.mem_ofGpcSet_iff.mpr
          ⟨FrameCond.gpcWord n k, mem_gpcSet_iff.mpr ⟨n, k, hc, rfl⟩, Or.inl rfl⟩))
    rw [FrameCond.gpcWord_def] at hstep
    exact Relation.ReflTransGen.trans hstep (SetRel.PathGrammar.Derives.append hs₁' hs₂)
  | id =>
    rw [Frame.satisfiesCond_id, Frame.isIncreasing_iff]
    intro u v huv q hq
    obtain ⟨k₁, hp₁⟩ := countermodel_R_iff.mp huv
    obtain ⟨t, _, ht, rfl⟩ := countermodel_mem_D_iff.mp hq
    have hdp : dpSideCond C mode (unprovableBranch C mode G₀ k₁)
        (countermodelWorldName u) (countermodelWorldName v) := by
      rw [dpSideCond_def]
      by_cases hdd : FrameCond.dd ∈ C
      · refine Or.inl ⟨hc, hdd, ?_⟩
        rw [NestedSequent.propPathLang_def] at hp₁ ⊢
        obtain ⟨s, hs, hps⟩ := hp₁
        exact ⟨s, SetRel.PathGrammar.lang_mono Set.subset_union_right [.fwd] hs, hps⟩
      · refine Or.inr (Or.inl ⟨hc, hdd, ?_⟩)
        cases mode
        · dsimp only
          rw [NestedSequent.propPathLang_def] at hp₁ ⊢
          obtain ⟨s, hs, hps⟩ := hp₁
          exact ⟨s, SetRel.PathGrammar.lang_mono Set.subset_union_right [.fwd] hs, hps⟩
        · dsimp only
          rw [NestedSequent.propPathLang_def] at hp₁ ⊢
          obtain ⟨s, hs, hps⟩ := hp₁
          exact ⟨s, ofGpcSet_lang_fwd_subset_kleeneFwd C hs, hps⟩
    obtain ⟨k₃, ht₃⟩ := branch_dp_sat hwn hunp (Or.inl hc) ht hdp
    exact countermodel_hasTermAt_mem_D ht₃
  | dd =>
    rw [Frame.satisfiesCond_dd, Frame.isDecreasing_iff]
    intro u v huv q hq
    obtain ⟨k₁, hp₁⟩ := countermodel_R_iff.mp huv
    have hp₁' := (lem_reversing_paths (gpcSet C) (unprovableBranch C mode G₀ k₁) .fwd
      (countermodelWorldName u) (countermodelWorldName v)).mp hp₁
    rw [SetRel.PathLetter.inv_fwd] at hp₁'
    obtain ⟨t, _, ht, rfl⟩ := countermodel_mem_D_iff.mp hq
    have hdp : dpSideCond C mode (unprovableBranch C mode G₀ k₁)
        (countermodelWorldName v) (countermodelWorldName u) := by
      rw [dpSideCond_def]
      by_cases hid : FrameCond.id ∈ C
      · refine Or.inl ⟨hid, hc, ?_⟩
        rw [NestedSequent.propPathLang_def] at hp₁' ⊢
        obtain ⟨s, _, hps⟩ := hp₁'
        exact ⟨s, by rw [s5_union_ofGpcSet_lang_eq_univ]; trivial, hps⟩
      · refine Or.inr (Or.inr ⟨hid, hc, ?_⟩)
        cases mode
        · dsimp only
          rw [NestedSequent.propPathLang_def] at hp₁' ⊢
          obtain ⟨s, hs, hps⟩ := hp₁'
          exact ⟨s, SetRel.PathGrammar.lang_mono Set.subset_union_right [.bwd] hs, hps⟩
        · dsimp only
          rw [NestedSequent.propPathLang_def] at hp₁' ⊢
          obtain ⟨s, hs, hps⟩ := hp₁'
          exact ⟨s, ofGpcSet_lang_bwd_subset_kleeneBwd C hs, hps⟩
    obtain ⟨k₃, ht₃⟩ := branch_dp_sat hwn hunp (Or.inr hc) ht hdp
    exact countermodel_hasTermAt_mem_D ht₃
  | cd =>
    rw [Frame.satisfiesCond_cd, Frame.isClassical_iff]
    intro u
    ext q
    simp only [Set.mem_univ, iff_true]
    obtain ⟨t, rfl⟩ := Quot.exists_rep q
    obtain ⟨k, hk⟩ := countermodelWorldName_mem u
    obtain ⟨k', ht⟩ := branch_cd_sat hwn hunp hc hk t
    exact countermodel_hasTermAt_mem_D ht
  | ne =>
    rw [Frame.satisfiesCond_ne, Frame.isNonEmpty_iff]
    intro u
    obtain ⟨k, hk⟩ := countermodelWorldName_mem u
    obtain ⟨k', y, hy⟩ := branch_ne_sat hwn hunp hc hk
    exact ⟨countermodelQuot C mode G₀ (.fvar y), countermodel_hasTermAt_mem_D hy⟩

/-- The frame underlying `countermodel` belongs to `FrameClass.{u₄, max u₁ u₂} C`. -/
theorem countermodel_in_frameClass {C : Set FrameCond} {mode : DpMode}
    {G₀ : NestedSequent Name Var Con Rel} (hwn : G₀.WellNamed) (hunp : ¬ Provable C mode G₀) :
    (countermodel C mode G₀).toFrame ∈ FrameClass.{u₄, max u₁ u₂} C :=
  mem_frameClass_iff.mpr fun _ hc ↦ countermodel_satisfies_cond hwn hunp hc

end

end FrameConditions

end Papers.arxiv_2604_18403
