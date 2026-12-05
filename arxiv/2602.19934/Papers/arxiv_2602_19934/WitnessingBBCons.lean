module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.WitnessingBB
public import Papers.arxiv_2602_19934.BoundedArithmeticStrict
public import Papers.arxiv_2602_19934.HerbrandSaturation
import Mathlib.Tactic.FinCases

/-!
# Conservativity and Term-Extraction Witnessing for Bounded Replacement

This module proves the model-theoretic conservativity and term-extraction witnessing theorems for
`PV_{i+1}(∥, α, b)` from Section 3.2 (`witnessing.tex:104-135`):

* `IsStrictSigmaBAlpha`: relativized strict `sΣ^b_{i+1}(α)` formulas in `PVParLang i`.
* `herbrandSaturated_models_bb_exQF` and `herbrandSaturated_models_bb_schemes`: every
  Herbrand-saturated model of `PVParTheory ∪ U` satisfies `BB(sΣ^b_{i+1}(α), b)` and
  `BB(bΣ^b_{i+1}, b)`.
* `lemma_pv_bb_conservativity` (`witnessing.tex:109-122`) and `lemma_pv_bb_conservativity_full`
  (for `b = id`, covering full `BB(Σ^b_{i+1})`).
* `thm_bb_term_witness` and `thm_bb_term_witness_full`: extracts a single unary
  `PVParLang i`-term `s(x)` witnessing any `∀ x, ∃ y, ∀ z ≤ tBound(x, y), ψ(x, y, z)`
  consequence of `TPV i + BB(...)`.
-/

public section

namespace Papers.arxiv_2602_19934

open FirstOrder FirstOrder.Language

/-- **Lemma (`lemmaopenbb`, `witnessing.tex:85-102`)**: For every `c : ℕ`, every
`PVParLang i`-term `s(p, x, j)`, and every open formula `φ(p, j, y)`,
`PVParTheory ⊨ (∀ j < (b(|x|) + 1)^c, φ(p, j, s(p, x, j))) →
  ∃ w, ∀ j < (b(|x|) + 1)^c, φ(p, j, w_j)`. -/
theorem lemma_open_bb {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b) (tBound : PVFunc i 2)
    {m : ℕ} (c : ℕ) (s : (PVParLang i).Term (Fin m ⊕ Fin 2))
    (φ : (PVParLang i).BoundedFormula (Fin m) 2)
    (M : Type*) [(PVParLang i).Structure M] [M ⊨ PVParTheory i b hb tBound]
    (p : Fin m → M) (x : M)
    (h : ∀ j : M,
      (Structure.RelMap (L := PVParLang i) PVRel.le
          ![j, Structure.funMap ((pv0ToParHom i).onFunction (pvBoundPow b hb c 0)) ![x] ] ∧
        j ≠ Structure.funMap ((pv0ToParHom i).onFunction (pvBoundPow b hb c 0)) ![x]) →
      φ.Realize p ![j, s.realize (Sum.elim p ![x, j])]) :
    ∃ w : M, ∀ j : M,
      (Structure.RelMap (L := PVParLang i) PVRel.le
          ![j, Structure.funMap ((pv0ToParHom i).onFunction (pvBoundPow b hb c 0)) ![x] ] ∧
        j ≠ Structure.funMap ((pv0ToParHom i).onFunction (pvBoundPow b hb c 0)) ![x]) →
      φ.Realize p ![j, Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0)) ![w, j] ] := by
  obtain ⟨wT, hwT⟩ := lemma_open_bb_term hb tBound s c
  obtain ⟨_, _, hget⟩ := hwT M p x
  exact ⟨wT.realize (Sum.elim p ![x]), fun j hj => by rw [hget j hj]; exact h j hj⟩

/-- **Definition (`witnessing.tex:104-107`)**: Relativized strict `sΣ^b_{i+1}(α)` formulas in
`PVParLang i`: formulas obtained from a strict `sΣ^b_{i+1}` formula (over `PVLang 0`) by
substituting `PVParLang i`-terms (built from `PV_{i+1}` and `α`) for its free parameters. -/
def IsStrictSigmaBAlpha (i : ℕ) {m k : ℕ} (φ : (PVParLang i).BoundedFormula (Fin m) k) : Prop :=
  ∃ (m₀ : ℕ) (φ₀ : (PVLang 0).BoundedFormula (Fin m₀) k)
    (subs : Fin m₀ → (PVParLang i).Term (Fin m)),
    IsStrictSigmaB (i + 1) φ₀ ∧
    φ = ((pv0ToParHom i).onBoundedFormula φ₀).subst subs

/-- Any Herbrand-saturated model `Mhat` of `PVParTheory i b hb tBound ∪ U` satisfies the
bounded-replacement axiom `BB(φ, b)` for every `∃`-open formula `φ = bdEx s θ` (`θ` QF in
`PVParLang i`). -/
theorem herbrandSaturated_models_bb_exQF {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (tBound : PVFunc i 2) {U : (PVParLang i).Theory}
    {Mhat : Type} [(PVParLang i).Structure Mhat] [Nonempty Mhat]
    [hMhat : Mhat ⊨ (PVParTheory i b hb tBound ∪ U)]
    (hsat : ∀ (m p : ℕ) (φ : (PVParLang i).BoundedFormula (Fin m ⊕ Fin p) 1), φ.IsQF →
      ∀ a : Fin p → Mhat, (∀ x : Fin m → Mhat, ∃ y : Mhat, φ.Realize (Sum.elim x a) ![y]) →
      ∃ (k : ℕ) (c : Fin k → Mhat) (ts : Finset ((PVParLang i).Term (Fin m ⊕ Fin k))),
        ts.Nonempty ∧ ∀ x : Fin m → Mhat, ∃ t ∈ ts,
          φ.Realize (Sum.elim x a) ![t.realize (Sum.elim x c)])
    {m : ℕ} (s : (PVParLang i).Term (Fin m ⊕ Fin 2))
    (θ : (PVParLang i).BoundedFormula (Fin m) 3) (hθ : θ.IsQF)
    (p : Fin m → Mhat) (x t : Mhat)
    (hprem : ∀ j : Mhat,
      Structure.RelMap (L :=
        PVParLang i) PVRel.le ![j, Structure.funMap ((pv0ToParHom i).onFunction b)
        ![Structure.funMap ((pv0ToParHom i).onFunction (pvBitLen 0)) ![x] ] ] →
      ∃ y : Mhat, Structure.RelMap (L := PVParLang i) PVRel.le ![y, t] ∧
        (bdEx (pv0ToParHom i) s θ).Realize p ![j, y]) :
    ∃ w : Mhat, ∀ j : Mhat,
      Structure.RelMap (L :=
        PVParLang i) PVRel.le ![j, Structure.funMap ((pv0ToParHom i).onFunction b)
        ![Structure.funMap ((pv0ToParHom i).onFunction (pvBitLen 0)) ![x] ] ] →
      (bdEx (pv0ToParHom i) s θ).Realize p
        ![j, Structure.funMap ((pv0ToParHom i).onFunction (pvSeqGet 0)) ![w, j] ] := by
  let e := pv0ToParHom i
  have hMPar : Mhat ⊨ PVParTheory i b hb tBound := Theory.Model.mono hMhat Set.subset_union_left
  let _ : (PVLang 0).Structure Mhat := e.reduct Mhat
  have hM0 : Mhat ⊨ TPV 0 := par_models_TPV0 (hM := hMPar)
  let jVar : (PVParLang i).Term ((Fin 1 ⊕ Fin (m + 2)) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 0))
  let xVar : (PVParLang i).Term ((Fin 1 ⊕ Fin (m + 2)) ⊕ Fin 1) :=
    Term.var (Sum.inl (Sum.inr (Fin.castSucc (Fin.last m))))
  let tVar : (PVParLang i).Term ((Fin 1 ⊕ Fin (m + 2)) ⊕ Fin 1) :=
    Term.var (Sum.inl (Sum.inr (Fin.last (m + 1))))
  let qVar : (PVParLang i).Term ((Fin 1 ⊕ Fin (m + 2)) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let yT := pvFuncT e (pvFst 0) ![qVar]
  let uT := pvFuncT e (pvSnd 0) ![qVar]
  let subS : Fin m ⊕ Fin 2 → (PVParLang i).Term ((Fin 1 ⊕ Fin (m + 2)) ⊕ Fin 1) :=
    Sum.elim (fun r => Term.var (Sum.inl (Sum.inr r.castSucc.castSucc)))
      (Fin.lastCases yT (fun _ => jVar))
  let subθ : Fin m ⊕ Fin 3 → (PVParLang i).Term (Fin 1 ⊕ Fin (m + 2) ⊕ Fin 1) :=
    Sum.elim (fun r => Term.var (Sum.inr (Sum.inl r.castSucc.castSucc)))
      (Fin.lastCases (uT.relabel (Equiv.sumAssoc _ _ _))
        (Fin.lastCases (yT.relabel (Equiv.sumAssoc _ _ _))
          (fun _ => Term.var (Sum.inl 0))))
  let θFlat : (PVParLang i).BoundedFormula (Fin 1 ⊕ Fin (m + 2)) 1 :=
    (θ.toFormula.subst subθ).relabel (Equiv.sumAssoc _ _ _).symm
  have hθFlat_qf : θFlat.IsQF := (isQF_subst (isQF_toFormula hθ) subθ).relabel _
  let bxT := pvFuncT e b ![pvBitLenT e xVar]
  let χ : (PVParLang i).BoundedFormula (Fin 1 ⊕ Fin (m + 2)) 1 :=
    pvLe e jVar bxT ⟹ (pvLe e yT tVar ⊓ pvLe e uT (s.subst subS) ⊓ θFlat)
  have hχ_qf : χ.IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF.imp
      (((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF).inf
        hθFlat_qf)
  let aParam : Fin (m + 2) → Mhat := Fin.snoc (Fin.snoc p x) t
  have hχ_real : ∀ j q : Mhat, χ.Realize (Sum.elim ![j] aParam) ![q] ↔
      (Structure.RelMap (L := PVParLang i) PVRel.le ![j, Structure.funMap (e.onFunction b)
          ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ] ] →
        Structure.RelMap (L := PVParLang i) PVRel.le
          ![Structure.funMap (e.onFunction (pvFst 0)) ![q], t] ∧
        Structure.RelMap (L := PVParLang i) PVRel.le
          ![Structure.funMap (e.onFunction (pvSnd 0)) ![q],
            s.realize (Sum.elim p ![j, Structure.funMap (e.onFunction (pvFst 0)) ![q] ])] ∧
        θ.Realize p ![j, Structure.funMap (e.onFunction (pvFst 0)) ![q],
          Structure.funMap (e.onFunction (pvSnd 0)) ![q] ]) := fun j q => by
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      realize_pvLe, realize_pvLe, realize_pvLe, Term.realize_subst]
    have hθF : θFlat.Realize (Sum.elim ![j] aParam) ![q] ↔
        θ.Realize p ![j, Structure.funMap (e.onFunction (pvFst 0)) ![q],
          Structure.funMap (e.onFunction (pvSnd 0)) ![q] ] := by
      dsimp only [θFlat]
      rw [BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
      have h0 : (![q] ∘ Fin.natAdd 1 : Fin 0 → Mhat) = default := Subsingleton.elim _ _
      have hq1 : (![q] ∘ Fin.castAdd 0 : Fin 1 → Mhat) = ![q] := by ext r; fin_cases r; rfl
      rw [h0, hq1]
      have heq : (fun z : Fin m ⊕ Fin 3 =>
          (subθ z).realize (Sum.elim (Sum.elim ![j] aParam) ![q] ∘ (Equiv.sumAssoc _ _ _).symm)) =
          Sum.elim p ![j, Structure.funMap (e.onFunction (pvFst 0)) ![q],
            Structure.funMap (e.onFunction (pvSnd 0)) ![q] ] := by
        ext (r | l)
        · simp [subθ, aParam]
        · fin_cases l
          · change (Term.var (Sum.inl 0) : (PVParLang i).Term (Fin 1 ⊕ Fin (m + 2) ⊕ Fin 1)).realize
              (Sum.elim (Sum.elim ![j] aParam) ![q] ∘ (Equiv.sumAssoc _ _ _).symm) = j
            simp
          · change (yT.relabel (Equiv.sumAssoc _ _ _)).realize _ = _
            rw [Term.realize_relabel]
            simp [yT, realize_pvFuncT1, qVar, Function.comp_assoc]
          · change (uT.relabel (Equiv.sumAssoc _ _ _)).realize _ = _
            rw [Term.realize_relabel]
            simp [uT, realize_pvFuncT1, qVar, Function.comp_assoc]
      change (θ.toFormula).Realize _ ↔ _
      rw [heq, BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hsubS : (fun z => (subS z).realize (Sum.elim (Sum.elim ![j] aParam) ![q])) =
        Sum.elim p ![j, Structure.funMap (e.onFunction (pvFst 0)) ![q] ] := by
      ext (r | l)
      · simp [subS, aParam]
      · fin_cases l
        · change jVar.realize (Sum.elim (Sum.elim ![j] aParam) ![q]) = j
          simp [jVar]
        · change yT.realize (Sum.elim (Sum.elim ![j] aParam) ![q]) = _
          simp [yT, realize_pvFuncT1, qVar]
    rw [hθF, hsubS]
    simp [e, pv0ToParHom_onRelation, bxT, realize_pvBitLenT, yT, uT, jVar, xVar, tVar, qVar, aParam,
      realize_pvFuncT1, Term.realize, and_assoc]
  have hall : ∀ v : Fin 1 → Mhat, ∃ q : Mhat, χ.Realize (Sum.elim v aParam) ![q] := by
    intro v
    have hv : v = ![v 0] := by ext r; fin_cases r; rfl
    rw [hv]
    by_cases hj : Structure.RelMap (L := PVParLang i) PVRel.le
        ![v 0, Structure.funMap (e.onFunction b)
          ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ] ]
    · obtain ⟨y, hy, hbd⟩ := hprem (v 0) hj
      obtain ⟨u, hu, hθu⟩ := (realize_bdEx e s θ p ![v 0, y]).mp hbd
      have hsnoc3 : Fin.snoc ![v 0, y] u = ![v 0, y, u] := by ext r; fin_cases r <;> rfl
      rw [hsnoc3] at hθu
      refine ⟨Structure.funMap (e.onFunction (pvPair 0)) ![y, u], (hχ_real (v 0) _).mpr fun _ => ?_⟩
      have hfst : Structure.funMap (e.onFunction (pvFst 0))
          ![Structure.funMap (e.onFunction (pvPair 0)) ![y, u] ] = y := pv0_fst_pair y u
      have hsnd : Structure.funMap (e.onFunction (pvSnd 0))
          ![Structure.funMap (e.onFunction (pvPair 0)) ![y, u] ] = u := pv0_snd_pair y u
      rw [hfst, hsnd]
      exact ⟨hy, by simpa only [e, pv0ToParHom_onRelation] using hu, hθu⟩
    · exact ⟨Classical.arbitrary Mhat, (hχ_real (v 0) _).mpr fun h => (hj h).elim⟩
  obtain ⟨k, cParam, ts, hne, hts⟩ := hsat 1 (m + 2) χ hχ_qf aParam hall
  let N := 1 + (m + 2) + k
  let eIdx : (Fin 1 ⊕ Fin (m + 2)) ⊕ Fin k ≃ Fin N :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let χN : (PVParLang i).BoundedFormula (Fin N) 1 :=
    χ.subst (fun r => Term.var (eIdx (Sum.inl r)))
  have hχN_qf : χN.IsQF := isQF_subst hχ_qf _
  let liftT : (PVParLang i).Term (Fin 1 ⊕ Fin k) → (PVParLang i).Term (Fin N) :=
    Term.relabel (fun a => match a with
      | Sum.inl r => eIdx (Sum.inl (Sum.inl r))
      | Sum.inr r => eIdx (Sum.inr r))
  have hcomb : ∀ l : List ((PVParLang i).Term (Fin 1 ⊕ Fin k)), l ≠ [] →
      ∃ qT : (PVParLang i).Term (Fin N), ∀ j : Mhat,
        (∃ t ∈ l, χ.Realize (Sum.elim ![j] aParam) ![t.realize (Sum.elim ![j] cParam)]) →
        χ.Realize (Sum.elim ![j] aParam)
          ![qT.realize (Sum.elim (Sum.elim ![j] aParam) cParam ∘ eIdx.symm)] := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons t₁ rest ih =>
      intro _
      cases rest with
      | nil =>
        refine ⟨liftT t₁, fun j ⟨t, ht, hreal⟩ => ?_⟩
        rcases List.mem_singleton.mp ht with rfl
        have hre : (liftT t).realize (Sum.elim (Sum.elim ![j] aParam) cParam ∘ eIdx.symm) =
            t.realize (Sum.elim ![j] cParam) := by
          dsimp only [liftT]; rw [Term.realize_relabel]; congr 1; ext (a | r) <;> simp
        rwa [hre]
      | cons t₂ tail =>
        obtain ⟨s₂, hs₂⟩ := ih (List.cons_ne_nil t₂ tail)
        have hcases : ClosedUnderDefByCases (PVParTheory i b hb tBound ∪ U) :=
          closedUnderDefByCases_PVParTheory i b hb tBound
        obtain ⟨sComb, hsComb⟩ :=
          hcases N (substBound1 χN (liftT t₁)) (isQF_substBound1 hχN_qf (liftT t₁)) (liftT t₁) s₂
        refine ⟨sComb, fun j ⟨t, ht, hreal⟩ => ?_⟩
        let vN : Fin N → Mhat := Sum.elim (Sum.elim ![j] aParam) cParam ∘ eIdx.symm
        have hχN_iff : ∀ y : Mhat, χN.Realize vN ![y] ↔ χ.Realize (Sum.elim ![j] aParam) ![y] := by
          intro y
          dsimp only [χN]
          rw [BoundedFormula.realize_subst]
          refine iff_of_eq (congrArg₂ (BoundedFormula.Realize χ) ?_ rfl)
          ext a; simp [vN]
        have hlt1 : (liftT t₁).realize vN = t₁.realize (Sum.elim ![j] cParam) := by
          dsimp only [liftT]; rw [Term.realize_relabel]; congr 1; ext (a | r) <;> simp [vN]
        have hM := hsComb.realize_formula Mhat (v := vN)
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
          Formula.realize_equal, realize_substBound1, hχN_iff] at hM
        rcases hM with ⟨h1, hseq⟩ | ⟨hnot1, hseq⟩
        · rwa [hseq]
        · rw [hseq]
          rcases List.mem_cons.mp ht with rfl | ht_rest
          · rw [hlt1] at hnot1; exact (hnot1 hreal).elim
          · exact hs₂ j ⟨t, ht_rest, hreal⟩
  obtain ⟨qT, hqT⟩ := hcomb ts.toList (by simpa using Finset.nonempty_iff_ne_empty.mp hne)
  let toPar2 : Fin N → Fin (m + 2 + k) ⊕ Fin 2 := fun r =>
    match eIdx.symm r with
    | Sum.inl (Sum.inl _) => Sum.inr 1
    | Sum.inl (Sum.inr a) => Sum.inl (finSumFinEquiv (Sum.inl a))
    | Sum.inr c => Sum.inl (finSumFinEquiv (Sum.inr c))
  let yTerm : (PVParLang i).Term (Fin (m + 2 + k) ⊕ Fin 2) :=
    pvFuncT e (pvFst 0) ![qT.relabel toPar2]
  obtain ⟨wT, hwT⟩ := lemma_open_bb_term hb tBound yTerm 1
  let bigParam : Fin (m + 2 + k) → Mhat := Sum.elim aParam cParam ∘ finSumFinEquiv.symm
  obtain ⟨_, _, hwGet⟩ := hwT Mhat bigParam x
  refine ⟨wT.realize (Sum.elim bigParam ![x]), fun j hj => ?_⟩
  have hj_lt : Structure.RelMap (L := PVParLang i) PVRel.le
        ![j, Structure.funMap (e.onFunction (pvBoundPow b hb 1 0)) ![x] ] ∧
      j ≠ Structure.funMap (e.onFunction (pvBoundPow b hb 1 0)) ![x] := by
    have hbp1 : Structure.funMap (e.onFunction (pvBoundPow b hb 1 0)) ![x] =
        Structure.funMap (e.onFunction (pvSucc 0))
          ![Structure.funMap (e.onFunction b)
            ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ] ] := by
      let a0 : (PVLang 0).Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
      have h := pv0_fact (M := Mhat)
        (pvFuncT pvId (pvBoundPow b hb 1 0) ![a0] ='
          pvSuccT pvId (pvFuncT pvId b ![pvBitLenT pvId a0]))
        (BoundedFormula.IsAtomic.equal _ _).isQF (fun w => by
          let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
          have hnf : ∀ {k} (f : PVFunc 0 k) (u : Fin k → ℕ),
              @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) k (pvId.onFunction f) u = f.fn u :=
            fun f u => pvNatStructure_funMap f u
          simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvSuccT,
            realize_pvBitLenT,
            realize_pvFuncT1, a0, Term.realize, Sum.elim_inl, hnf, pvBoundPow_fn, pvSucc_fn,
            pvBitLen_fn, Matrix.cons_val_fin_one, pvBoundPowFn_one]) ![x]
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, realize_pvSuccT,
        realize_pvBitLenT,
        realize_pvFuncT1, a0, Term.realize, Sum.elim_inl, Matrix.cons_val_zero] at h
      exact h
    rw [hbp1]
    have hj0 : Structure.RelMap (pvId.onRelation PVRel.le) ![j, Structure.funMap (e.onFunction b)
        ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ] ] := by
      change Structure.RelMap (L := PVParLang i) ((pv0ToParHom i).onRelation PVRel.le) _
      rwa [pv0ToParHom_onRelation]
    have hsucc := pv0_lt_succ_self (M := Mhat)
      (Structure.funMap (e.onFunction b) ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ])
    have hle1 : Structure.RelMap (pvId.onRelation PVRel.le)
        ![j, Structure.funMap (e.onFunction (pvSucc 0))
          ![Structure.funMap (e.onFunction b)
            ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ] ] ] :=
      pv0_le_trans hj0 hsucc.1
    have hne1 : j ≠ Structure.funMap (e.onFunction (pvSucc 0))
        ![Structure.funMap (e.onFunction b)
          ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ] ] := fun heq =>
      hsucc.2 (pv0_le_antisymm hsucc.1 (heq ▸ hj0))
    refine ⟨?_, hne1⟩
    change Structure.RelMap (L := PVParLang i) ((pv0ToParHom i).onRelation PVRel.le) _ at hle1
    rwa [pv0ToParHom_onRelation] at hle1
  rw [hwGet j hj_lt]
  have hqGood := hqT j (by
    obtain ⟨t', ht', hr'⟩ := hts ![j]
    exact ⟨t', Finset.mem_toList.mpr ht', hr'⟩)
  have hqRel : (qT.relabel toPar2).realize (Sum.elim bigParam ![x, j]) =
      qT.realize (Sum.elim (Sum.elim ![j] aParam) cParam ∘ eIdx.symm) := by
    rw [Term.realize_relabel]
    congr 1; ext r
    simp only [Function.comp_apply, toPar2]
    cases hsr : eIdx.symm r with
    | inl z =>
      cases z with
      | inl l => fin_cases l; rfl
      | inr a => simp [bigParam]
    | inr c => simp [bigParam]
  have hyEq : yTerm.realize (Sum.elim bigParam ![x, j]) =
      Structure.funMap (e.onFunction (pvFst 0))
        ![qT.realize (Sum.elim (Sum.elim ![j] aParam) cParam ∘ eIdx.symm)] := by
    simp only [yTerm, realize_pvFuncT1, hqRel]
  rw [hyEq]
  obtain ⟨_, hu, hθu⟩ := (hχ_real j _).mp hqGood hj
  rw [realize_bdEx]
  let qVal : Mhat := qT.realize (Sum.elim (Sum.elim ![j] aParam) cParam ∘ eIdx.symm)
  have hsnoc3 : Fin.snoc ![j, Structure.funMap (e.onFunction (pvFst 0)) ![qVal] ]
      (Structure.funMap (e.onFunction (pvSnd 0)) ![qVal]) =
      ![j, Structure.funMap (e.onFunction (pvFst 0)) ![qVal],
        Structure.funMap (e.onFunction (pvSnd 0)) ![qVal] ] := by
    ext r; fin_cases r <;> rfl
  exact ⟨Structure.funMap (e.onFunction (pvSnd 0)) ![qVal],
    by simpa only [pv0ToParHom_onRelation] using hu, by rwa [hsnoc3]⟩

/-- Any Herbrand-saturated model `Mhat` of `PVParTheory i b hb tBound ∪ U` satisfies
`BB(sΣ^b_{i+1}(α), b)` (`witnessing.tex:105-122`) and `BB(bΣ^b_{i+1}, b)`. -/
theorem herbrandSaturated_models_bb_schemes {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (tBound : PVFunc i 2) {U : (PVParLang i).Theory}
    {Mhat : Type} [(PVParLang i).Structure Mhat] [Nonempty Mhat]
    [hMhat : Mhat ⊨ (PVParTheory i b hb tBound ∪ U)]
    (hsat : ∀ (m p : ℕ) (φ : (PVParLang i).BoundedFormula (Fin m ⊕ Fin p) 1), φ.IsQF →
      ∀ a : Fin p → Mhat, (∀ x : Fin m → Mhat, ∃ y : Mhat, φ.Realize (Sum.elim x a) ![y]) →
      ∃ (k : ℕ) (c : Fin k → Mhat) (ts : Finset ((PVParLang i).Term (Fin m ⊕ Fin k))),
        ts.Nonempty ∧ ∀ x : Fin m → Mhat, ∃ t ∈ ts,
          φ.Realize (Sum.elim x a) ![t.realize (Sum.elim x c)]) :
    Mhat ⊨ bbBScheme (pv0ToParHom i) b (fun {_} φ => IsStrictSigmaBAlpha i φ) ∧
      Mhat ⊨ (pv0ToParHom i).onTheory (bbBScheme pvId b (fun {_} φ => IsBSigmaB b (i + 1) φ)) := by
  let e := pv0ToParHom i
  have hMPar : Mhat ⊨ PVParTheory i b hb tBound := Theory.Model.mono hMhat Set.subset_union_left
  let _ : (PVLang i).Structure Mhat := (pvToParHom i).reduct Mhat
  have hMi : Mhat ⊨ TPV i := par_models_TPV (hM := hMPar)
  let _ : (PVLang 0).Structure Mhat := e.reduct Mhat
  have hM0 : Mhat ⊨ TPV 0 := par_models_TPV0 (hM := hMPar)
  have hBBAlpha : Mhat ⊨ bbBScheme e b (fun {_} φ => IsStrictSigmaBAlpha i φ) := by
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, ⟨m₀, φ₀, subs, hφ₀, rfl⟩, rfl⟩
    cases hφ₀ with
    | @bdEx _ _ s₀ χ₀ hχ₀ =>
      obtain ⟨θ, hθ_qf, hθ_eq⟩ := pv_elim_sigmaB_piB (i := i) χ₀ hχ₀.isBArith
      let sPar : (PVParLang i).Term (Fin m ⊕ Fin 2) :=
        (e.onTerm s₀).subst
          (Sum.elim (fun r => (subs r).relabel Sum.inl) (fun r => Term.var (Sum.inr r)))
      let θPar : (PVParLang i).BoundedFormula (Fin m) 3 :=
        ((pvToParHom i).onBoundedFormula θ).subst subs
      have hθPar_qf : θPar.IsQF := isQF_subst (isQF_onBoundedFormula (pvToParHom i) hθ_qf) subs
      have hEq : ∀ (p : Fin m → Mhat) (j y : Mhat),
          ((e.onBoundedFormula (bdEx pvId s₀ χ₀)).subst subs).Realize p ![j, y] ↔
            (bdEx e sPar θPar).Realize p ![j, y] := fun p j y => by
        rw [BoundedFormula.realize_subst, e.realize_onBoundedFormula, realize_bdEx, realize_bdEx]
        have hsEq : sPar.realize (Sum.elim p ![j, y]) =
            s₀.realize (M := Mhat) (Sum.elim (fun r => (subs r).realize p) ![j, y]) := by
          dsimp only [sPar]
          rw [Term.realize_subst, ← e.realize_onTerm]
          congr 1; ext (a | r)
          · simp [Term.realize_relabel]
          · rfl
        rw [hsEq]
        refine exists_congr fun u => and_congr_right fun _ => ?_
        have hcomp : e.onBoundedFormula χ₀ =
            (pvToParHom i).onBoundedFormula ((pvLangHom (Nat.zero_le i)).onBoundedFormula χ₀) :=
          congrFun (LHom.comp_onBoundedFormula (pvToParHom i) (pvLangHom (Nat.zero_le i))) χ₀
        rw [← e.realize_onBoundedFormula (M := Mhat) χ₀, hcomp,
          (pvToParHom i).realize_onBoundedFormula (M := Mhat),
          hθ_eq Mhat (fun r => (subs r).realize p) (Fin.snoc ![j, y] u),
          ← (pvToParHom i).realize_onBoundedFormula (M := Mhat) θ]
        dsimp only [θPar]
        rw [BoundedFormula.realize_subst]
      rw [realize_bbBAxiom]
      intro p x t; dsimp only; intro hprem
      obtain ⟨w, hw⟩ := herbrandSaturated_models_bb_exQF (U := U) hb tBound hsat sPar θPar
        hθPar_qf p x t
        (fun j hj => by
          obtain ⟨y, hy, hφy⟩ := hprem j (by simpa only [e, pv0ToParHom_onRelation] using hj)
          exact ⟨y, by simpa only [e, pv0ToParHom_onRelation] using hy, (hEq p j y).mp hφy⟩)
      exact ⟨w, fun j hj =>
        (hEq p j _).mpr (hw j (by simpa only [e, pv0ToParHom_onRelation] using hj))⟩
  have hBBStrict0 : Mhat ⊨ bbBScheme pvId b (fun {_} φ => IsStrictSigmaB (i + 1) φ) := by
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, hφ, rfl⟩
    rw [realize_bbBAxiom]
    intro p x t; dsimp only; intro hprem
    have hmem : bbBAxiom e b ((e.onBoundedFormula φ).subst Term.var) ∈
        bbBScheme e b (fun {_} ψ => IsStrictSigmaBAlpha i ψ) :=
      ⟨m, (e.onBoundedFormula φ).subst Term.var, ⟨m, φ, Term.var, hφ, rfl⟩, rfl⟩
    have hbb := (realize_bbBAxiom e b _).mp (hBBAlpha.realize_of_mem _ hmem) p x t
    dsimp only at hbb
    have hsubEq : ∀ (j y : Mhat),
        ((e.onBoundedFormula φ).subst Term.var).Realize p ![j, y] ↔
          φ.Realize (M := Mhat) p ![j, y] :=
      fun j y => by rw [BoundedFormula.realize_subst, e.realize_onBoundedFormula]; rfl
    obtain ⟨w, hw⟩ := hbb (fun j hj => by
      obtain ⟨y, hy, hφy⟩ := hprem j hj; exact ⟨y, hy, (hsubEq j y).mpr hφy⟩)
    exact ⟨w, fun j hj => (hsubEq j _).mp (hw j hj)⟩
  have hMBB0 : Mhat ⊨ (TPV 0 ∪ bbBScheme pvId b (fun {_} φ => IsStrictSigmaB (i + 1) φ)) :=
    ⟨fun τ hτ => hτ.elim (hM0.realize_of_mem _) (hBBStrict0.realize_of_mem _)⟩
  have hBB_bSigma : Mhat ⊨ bbBScheme pvId b (fun {_} φ => IsBSigmaB b (i + 1) φ) := by
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, hφ, rfl⟩
    obtain ⟨ψ, hψ, hEq⟩ := prop_bd_exchange hb φ hφ
    have hbbψ := (realize_bbBAxiom pvId b ψ).mp (hBBStrict0.realize_of_mem _ ⟨m, ψ, hψ, rfl⟩)
    rw [realize_bbBAxiom]
    intro p x t; dsimp only; intro hprem
    obtain ⟨w, hw⟩ := hbbψ p x t (fun j hj => by
      obtain ⟨y, hy, hφy⟩ := hprem j hj; exact ⟨y, hy, (hEq Mhat p ![j, y]).mp hφy⟩)
    exact ⟨w, fun j hj => (hEq Mhat p ![j, _]).mpr (hw j hj)⟩
  exact ⟨hBBAlpha, (LHom.onTheory_model e _).mpr hBB_bSigma⟩

/-- **Lemma (`lemmapvbbconservativity`, `witnessing.tex:109-122`)**: For any universal theory `U`,
`PVParTheory i b hb tBound ∪ U ∪ BB(sΣ^b_{i+1}(α), b) ∪ BB(bΣ^b_{i+1}, b)` is `∀∃`-conservative
over `PVParTheory i b hb tBound ∪ U`. -/
theorem lemma_pv_bb_conservativity {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (tBound : PVFunc i 2) (U : (PVParLang i).Theory) [hU : U.IsUniversal] :
    IsConservativeOver (ForallExistsSentences (PVParLang i)) (LHom.id (PVParLang i))
      (PVParTheory i b hb tBound ∪ U)
      ((PVParTheory i b hb tBound ∪ U) ∪
        bbBScheme (pv0ToParHom i) b (fun {_} φ => IsStrictSigmaBAlpha i φ) ∪
        (pv0ToParHom i).onTheory (bbBScheme pvId b (fun {_} φ => IsBSigmaB b (i + 1) φ))) := by
  have _ : (PVParTheory i b hb tBound ∪ U).IsUniversal :=
    ⟨fun σ hσ => hσ.elim (fun h => (isUniversal_PVParTheory i b hb tBound).isUniversal_of_mem h)
      (fun h => hU.isUniversal_of_mem h)⟩
  refine isConservativeOver_forallExists_of_existsElementary (LHom.id (PVParLang i)) _ _
    (fun φ hφ => by
      rw [show (LHom.id (PVParLang i)).onSentence φ = φ from by
        simp [LHom.onSentence, LHom.onFormula] ]
      exact Theory.models_sentence_iff.mpr fun N =>
        N.is_model.realize_of_mem _ (Or.inl (Or.inl hφ))) fun M => ?_
  obtain ⟨Mhat, _, _, hMhatT, f, hf, hsat⟩ :=
    exists_herbrandSaturated_extension (T := PVParTheory i b hb tBound ∪ U) M
  obtain ⟨hBB1, hBB2⟩ := herbrandSaturated_models_bb_schemes (U := U) hb tBound hsat
  refine ⟨Mhat, inferInstance, inferInstance, ?_, f, hf⟩
  exact ⟨fun σ hσ => hσ.elim (fun h => h.elim (hMhatT.realize_of_mem _) (hBB1.realize_of_mem _))
    (hBB2.realize_of_mem _)⟩

/-- For `b = pvIdFn 0`, `PVParTheory ∪ U ∪ BB(Σ^b_{i+1})` (full non-strict `BB`) is also
`∀∃`-conservative over `PVParTheory ∪ U` (via `prop_exchange`). -/
theorem lemma_pv_bb_conservativity_full {i : ℕ} (tBound : PVFunc i 2)
    (U : (PVParLang i).Theory) [hU : U.IsUniversal] :
    IsConservativeOver (ForallExistsSentences (PVParLang i)) (LHom.id (PVParLang i))
      (PVParTheory i (pvIdFn 0) isValidBound_pvIdFn tBound ∪ U)
      ((PVParTheory i (pvIdFn 0) isValidBound_pvIdFn tBound ∪ U) ∪
        (pv0ToParHom i).onTheory (bbScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ))) := by
  have _ : (PVParTheory i (pvIdFn 0) isValidBound_pvIdFn tBound ∪ U).IsUniversal :=
    ⟨fun σ hσ => hσ.elim
      (fun h =>
        (isUniversal_PVParTheory i (pvIdFn 0) isValidBound_pvIdFn tBound).isUniversal_of_mem h)
      (fun h => hU.isUniversal_of_mem h)⟩
  refine isConservativeOver_forallExists_of_existsElementary (LHom.id (PVParLang i)) _ _
    (fun φ hφ => by
      rw [show (LHom.id (PVParLang i)).onSentence φ = φ from by
        simp [LHom.onSentence, LHom.onFormula] ]
      exact Theory.models_sentence_iff.mpr fun N =>
        N.is_model.realize_of_mem _ (Or.inl hφ)) fun M => ?_
  obtain ⟨Mhat, _, _, hMhatT, f, hf, hsat⟩ :=
    exists_herbrandSaturated_extension
      (T := PVParTheory i (pvIdFn 0) isValidBound_pvIdFn tBound ∪ U) M
  obtain ⟨_, hBB_b⟩ := herbrandSaturated_models_bb_schemes (U := U) isValidBound_pvIdFn tBound hsat
  have hMPar : Mhat ⊨ PVParTheory i (pvIdFn 0) isValidBound_pvIdFn tBound :=
    Theory.Model.mono hMhatT Set.subset_union_left
  let _ : (PVLang 0).Structure Mhat := (pv0ToParHom i).reduct Mhat
  have hM0 : Mhat ⊨ TPV 0 := par_models_TPV0 (hM := hMPar)
  have hBBb0 : Mhat ⊨ bbBScheme pvId (pvIdFn 0) (fun {_} φ => IsBSigmaB (pvIdFn 0) (i + 1) φ) :=
    (LHom.onTheory_model (pv0ToParHom i) _).mp hBB_b
  have hBBStrict0 : Mhat ⊨ bbScheme pvId (fun {_} φ => IsStrictSigmaB (i + 1) φ) :=
    ⟨fun σ ⟨m, φ, hφ, hEq⟩ => hBBb0.realize_of_mem σ ⟨m, φ, .of_strict hφ, hEq⟩⟩
  have hMBB0 : Mhat ⊨ (TPV 0 ∪ bbScheme pvId (fun {_} φ => IsStrictSigmaB (i + 1) φ)) :=
    ⟨fun τ hτ => hτ.elim (hM0.realize_of_mem _) (hBBStrict0.realize_of_mem _)⟩
  have hBBFull0 : Mhat ⊨ bbScheme pvId (fun {_} φ => IsSigmaB (i + 1) φ) := by
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, hφ, rfl⟩
    obtain ⟨ψ, hψ, hEq⟩ := prop_exchange φ hφ
    have hbbψ := (realize_bbBAxiom pvId (pvIdFn 0) ψ).mp
      (hBBStrict0.realize_of_mem _ ⟨m, ψ, hψ, rfl⟩)
    rw [realize_bbBAxiom]
    intro p x t; dsimp only; intro hprem
    obtain ⟨w, hw⟩ := hbbψ p x t (fun j hj => by
      obtain ⟨y, hy, hφy⟩ := hprem j hj; exact ⟨y, hy, (hEq Mhat p ![j, y]).mp hφy⟩)
    exact ⟨w, fun j hj => (hEq Mhat p ![j, _]).mpr (hw j hj)⟩
  have hBBFull : Mhat ⊨ (pv0ToParHom i).onTheory (bbScheme pvId (fun {_} φ => IsSigmaB (i +
    1) φ)) :=
    (LHom.onTheory_model (pv0ToParHom i) _).mpr hBBFull0
  refine ⟨Mhat, inferInstance, inferInstance,
    ⟨fun σ hσ => hσ.elim (hMhatT.realize_of_mem _) (hBBFull.realize_of_mem _)⟩, f, hf⟩

/-- **Term-extraction witnessing for `TPV i + BB(bΣ^b_{i+1}, b)`**: If
`TPV i + BB(bΣ^b_{i+1}, b) ⊨ ∀ x, ∃ y, ∀ z ≤ tBound(x, y), ψ(x, y, z)` (`ψ` open in `PVLang i`),
then there is a unary `PVParLang i`-term `s(x)` such that
`PVParTheory i b hb tBound ⊨ ∀ x, ψ(x, s(x), α(x, s(x)))`. -/
theorem thm_bb_term_witness {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b) (tBound : PVFunc i 2)
    (ψ : (PVLang i).BoundedFormula (Fin 2) 1) (hψ : ψ.IsQF)
    (hS : ∀ (M : Type) [(PVLang i).Structure M]
        [M ⊨ (TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory
          (bbBScheme pvId b (fun {_} χ => IsBSigmaB b (i + 1) χ)))]
        [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le ![z, Structure.funMap (L :=
          PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∃ s : (PVParLang i).Term (Fin 1),
      ∀ (M : Type) [(PVParLang i).Structure M] [M ⊨ PVParTheory i b hb tBound] [Nonempty M]
        (x : M),
        ((pvToParHom i).onBoundedFormula ψ).Realize ![x, s.realize ![x] ]
          ![Structure.funMap (L := PVParLang i) PVParFunc.alpha ![x, s.realize ![x] ] ] := by
  let S : (PVLang i).Theory :=
    TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory
      (bbBScheme pvId b (fun {_} χ => IsBSigmaB b (i + 1) χ))
  let T : (PVParLang i).Theory := PVParTheory i b hb tBound ∪ ∅
  let T' : (PVParLang i).Theory :=
    T ∪ bbBScheme (pv0ToParHom i) b (fun {_} χ => IsStrictSigmaBAlpha i χ) ∪
      (pv0ToParHom i).onTheory (bbBScheme pvId b (fun {_} χ => IsBSigmaB b (i + 1) χ))
  have hST' : (pvToParHom i).onTheory S ⊆ T' := by
    intro σ hσ
    rcases hσ with ⟨τ, hτ | hτ, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨τ, hτ, rfl⟩))))
    · rcases hτ with ⟨τ₀, hτ₀, rfl⟩
      exact Or.inr ⟨τ₀, hτ₀, pv0ToParHom_onSentence i τ₀⟩
  let ψ' : (PVLang i).BoundedFormula (Fin 2) 1 :=
    pvLe (pvLangHom (Nat.zero_le i)) (Term.var (Sum.inr 0))
      (Term.func tBound ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]) ⟹ ψ
  have hψ' : ψ'.IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF.imp hψ
  have hS' : ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ S] [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M, ψ'.Realize ![x, y] ![z] := by
    intro M _ _ _ x
    obtain ⟨y, hy⟩ := hS M x
    refine ⟨y, fun z => ?_⟩
    rw [BoundedFormula.realize_imp, realize_pvLe, pvLangHom_onRelation]
    intro hz
    refine hy z ?_
    convert hz using 1
    ext k; fin_cases k
    · rfl
    · change Structure.funMap (L := PVLang i) tBound ![x, y] =
        Structure.funMap (L := PVLang i) tBound _
      congr 1; ext r; fin_cases r <;> rfl
  have _ : (∅ : (PVParLang i).Theory).IsUniversal := ⟨fun _ h => h.elim⟩
  have _ : T.IsUniversal :=
    ⟨fun σ hσ => hσ.elim (fun h => (isUniversal_PVParTheory i b hb tBound).isUniversal_of_mem h)
      False.elim⟩
  obtain ⟨s, hs⟩ := general_witnessing_theorem (pvToParHom i) PVParFunc.alpha T T' S
    (closedUnderDefByCases_PVParTheory i b hb tBound)
    (lemma_pv_bb_conservativity hb tBound ∅) hST' ψ' hψ' hS'
  refine ⟨s, fun M _ hM _ x => ?_⟩
  have hMT : M ⊨ T := ⟨fun σ hσ => hσ.elim (hM.realize_of_mem _) False.elim⟩
  have hres := hs M x
  have hbound : Structure.RelMap (L := PVParLang i) PVRel.le
      ![Structure.funMap (L := PVParLang i) PVParFunc.alpha ![x, s.realize ![x] ],
        Structure.funMap (L := PVParLang i) (PVParFunc.pv tBound) ![x, s.realize ![x] ] ] := by
    exact (realize_pvAlphaBoundAxiom (M := M)).mp
      (hM.realize_of_mem _ (Or.inr (Set.mem_singleton _))) x (s.realize ![x])
  rw [LHom.onBoundedFormula, BoundedFormula.realize_imp] at hres
  apply hres
  have hrel : ((pvToParHom i).onBoundedFormula (pvLe (pvLangHom (Nat.zero_le i))
      (Term.var (Sum.inr 0)) (Term.func tBound ![Term.var (Sum.inl 0),
        Term.var (Sum.inl 1)]))).Realize
      ![x, s.realize ![x] ] ![Structure.funMap (L :=
        PVParLang i) PVParFunc.alpha ![x, s.realize ![x] ] ] ↔
      Structure.RelMap (L := PVParLang i) PVRel.le
        ![Structure.funMap (L := PVParLang i) PVParFunc.alpha ![x, s.realize ![x] ],
          Structure.funMap (L := PVParLang i) (PVParFunc.pv tBound) ![x, s.realize ![x] ] ] := by
    let _ : (PVLang i).Structure M := (pvToParHom i).reduct M
    rw [(pvToParHom i).realize_onBoundedFormula, realize_pvLe, pvLangHom_onRelation]
    change Structure.RelMap (L := PVParLang i) PVRel.le _ ↔ _
    refine iff_of_eq (congrArg (Structure.RelMap (L := PVParLang i) PVRel.le) ?_)
    ext k; fin_cases k
    · rfl
    · change Structure.funMap (L := PVParLang i) (PVParFunc.pv tBound) _ =
        Structure.funMap (L := PVParLang i) (PVParFunc.pv tBound) _
      congr 1; ext r; fin_cases r <;> rfl
  exact hrel.mpr hbound

/-- Full non-strict version of `thm_bb_term_witness` for `b = pvIdFn 0` (`TPV i + BB(Σ^b_{i+1})`).
-/
theorem thm_bb_term_witness_full {i : ℕ} (tBound : PVFunc i 2)
    (ψ : (PVLang i).BoundedFormula (Fin 2) 1) (hψ : ψ.IsQF)
    (hS : ∀ (M : Type) [(PVLang i).Structure M]
        [M ⊨ (TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory
          (bbScheme pvId (fun {_} χ => IsSigmaB (i + 1) χ)))]
        [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le ![z, Structure.funMap (L :=
          PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∃ s : (PVParLang i).Term (Fin 1),
      ∀ (M : Type) [(PVParLang i).Structure M]
        [M ⊨ PVParTheory i (pvIdFn 0) isValidBound_pvIdFn tBound] [Nonempty M] (x : M),
        ((pvToParHom i).onBoundedFormula ψ).Realize ![x, s.realize ![x] ]
          ![Structure.funMap (L := PVParLang i) PVParFunc.alpha ![x, s.realize ![x] ] ] := by
  let S : (PVLang i).Theory :=
    TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory (bbScheme pvId (fun {_} χ => IsSigmaB (i + 1) χ))
  let T : (PVParLang i).Theory := PVParTheory i (pvIdFn 0) isValidBound_pvIdFn tBound ∪ ∅
  let T' : (PVParLang i).Theory :=
    T ∪ (pv0ToParHom i).onTheory (bbScheme pvId (fun {_} χ => IsSigmaB (i + 1) χ))
  have hST' : (pvToParHom i).onTheory S ⊆ T' := by
    intro σ hσ
    rcases hσ with ⟨τ, hτ | hτ, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨τ, hτ, rfl⟩)))
    · rcases hτ with ⟨τ₀, hτ₀, rfl⟩
      exact Or.inr ⟨τ₀, hτ₀, pv0ToParHom_onSentence i τ₀⟩
  let ψ' : (PVLang i).BoundedFormula (Fin 2) 1 :=
    pvLe (pvLangHom (Nat.zero_le i)) (Term.var (Sum.inr 0))
      (Term.func tBound ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]) ⟹ ψ
  have hψ' : ψ'.IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF.imp hψ
  have hS' : ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ S] [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M, ψ'.Realize ![x, y] ![z] := by
    intro M _ _ _ x
    obtain ⟨y, hy⟩ := hS M x
    refine ⟨y, fun z => ?_⟩
    rw [BoundedFormula.realize_imp, realize_pvLe, pvLangHom_onRelation]
    intro hz
    refine hy z ?_
    convert hz using 1
    ext k; fin_cases k
    · rfl
    · change Structure.funMap (L := PVLang i) tBound ![x, y] =
        Structure.funMap (L := PVLang i) tBound _
      congr 1; ext r; fin_cases r <;> rfl
  have _ : (∅ : (PVParLang i).Theory).IsUniversal := ⟨fun _ h => h.elim⟩
  have _ : T.IsUniversal :=
    ⟨fun σ hσ => hσ.elim
      (fun h =>
        (isUniversal_PVParTheory i (pvIdFn 0) isValidBound_pvIdFn tBound).isUniversal_of_mem h)
      False.elim⟩
  obtain ⟨s, hs⟩ := general_witnessing_theorem (pvToParHom i) PVParFunc.alpha T T' S
    (closedUnderDefByCases_PVParTheory i (pvIdFn 0) isValidBound_pvIdFn tBound)
    (lemma_pv_bb_conservativity_full tBound ∅) hST' ψ' hψ' hS'
  refine ⟨s, fun M _ hM _ x => ?_⟩
  have hMT : M ⊨ T := ⟨fun σ hσ => hσ.elim (hM.realize_of_mem _) False.elim⟩
  have hres := hs M x
  have hbound : Structure.RelMap (L := PVParLang i) PVRel.le
      ![Structure.funMap (L := PVParLang i) PVParFunc.alpha ![x, s.realize ![x] ],
        Structure.funMap (L := PVParLang i) (PVParFunc.pv tBound) ![x, s.realize ![x] ] ] := by
    exact (realize_pvAlphaBoundAxiom (M := M)).mp
      (hM.realize_of_mem _ (Or.inr (Set.mem_singleton _))) x (s.realize ![x])
  rw [LHom.onBoundedFormula, BoundedFormula.realize_imp] at hres
  apply hres
  have hrel : ((pvToParHom i).onBoundedFormula (pvLe (pvLangHom (Nat.zero_le i))
      (Term.var (Sum.inr 0)) (Term.func tBound ![Term.var (Sum.inl 0),
        Term.var (Sum.inl 1)]))).Realize
      ![x, s.realize ![x] ] ![Structure.funMap (L :=
        PVParLang i) PVParFunc.alpha ![x, s.realize ![x] ] ] ↔
      Structure.RelMap (L := PVParLang i) PVRel.le
        ![Structure.funMap (L := PVParLang i) PVParFunc.alpha ![x, s.realize ![x] ],
          Structure.funMap (L := PVParLang i) (PVParFunc.pv tBound) ![x, s.realize ![x] ] ] := by
    let _ : (PVLang i).Structure M := (pvToParHom i).reduct M
    rw [(pvToParHom i).realize_onBoundedFormula, realize_pvLe, pvLangHom_onRelation]
    change Structure.RelMap (L := PVParLang i) PVRel.le _ ↔ _
    refine iff_of_eq (congrArg (Structure.RelMap (L := PVParLang i) PVRel.le) ?_)
    ext k; fin_cases k
    · rfl
    · change Structure.funMap (L := PVParLang i) (PVParFunc.pv tBound) _ =
        Structure.funMap (L := PVParLang i) (PVParFunc.pv tBound) _
      congr 1; ext r; fin_cases r <;> rfl
  exact hrel.mpr hbound

end Papers.arxiv_2602_19934
