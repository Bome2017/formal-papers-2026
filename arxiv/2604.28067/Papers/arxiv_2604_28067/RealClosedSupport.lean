module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Hallucination, abstention,
   and computable inseparability", arXiv:2604.28067 (v2), https://arxiv.org/abs/2604.28067v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Algebra.IsRealClosed.Defs
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax

import PaperLib.ModelTheory.Algebra.IsRealClosed.ProofCalculus
import PaperLib.ModelTheory.Decidability.EffectiveProof
import Papers.arxiv_2604_28067.RealClosedCompleteness

/-!
# Real Closed Field Decidability for `Theory.RCF`

Proves `rcf_isDecidable` for `Theory.RCF` under standard Lean axioms, via `rcf_isComplete`
(`Papers.arxiv_2604_28067.RealClosedCompleteness`) and Post's theorem (`computableRCFTheory`
from `PaperLib.ModelTheory.Algebra.IsRealClosed.ProofCalculus`).
-/

public section

namespace Papers.arxiv_2604_28067

open FirstOrder FirstOrder.Language FirstOrder.OrderedRing FirstOrder.Ring

private abbrev rInl : Language.ring →ᴸ Language.ring.sum Language.order := LHom.sumInl
private abbrev rEnc {n : ℕ} (f : Language.ring.Functions n) : ℕ :=
  ComputableLanguage.encodeFunc (rInl.onFunction f)
private def oringVarCode (j : ℕ) : ℕ := varCode (2 * j + 1)
private def oringZeroCode : ℕ := funcCode 0 (rEnc zeroFunc) 0
private def oringOneCode : ℕ := funcCode 0 (rEnc oneFunc) 0
private def oringBinCode (f : Language.ring.Functions 2) (c₁ c₂ : ℕ) : ℕ :=
  funcCode 2 (rEnc f) (Encodable.encode [c₁, c₂])
private def oringPowCode (c : ℕ) : ℕ → ℕ
  | 0 => oringOneCode | d + 1 => oringBinCode mulFunc (oringPowCode c d) c
private def polySumCode (xC : ℕ) : ℕ → ℕ
  | 0 => oringZeroCode
  | m + 1 => oringBinCode addFunc (polySumCode xC m)
      (oringBinCode mulFunc (oringVarCode m) (oringPowCode xC m))
private def iterAllCode : ℕ → ℕ → ℕ
  | 0, c => c | m + 1, c => iterAllCode m (allCode c)

private lemma primrec₂_oringBinCode (f : Language.ring.Functions 2) : Primrec₂ (oringBinCode f) :=
  (primrec_funcCode.comp ((Primrec.const (2, rEnc f)).pair (Primrec.encode.comp
    (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))).to₂

private lemma primrec₂_oringPowCode : Primrec₂ oringPowCode :=
  (Primrec.nat_rec (Primrec.const oringOneCode)
    ((primrec₂_oringBinCode mulFunc).comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq
    fun c d ↦ by induction d with | zero => rfl | succ d ih => simp [oringPowCode, ← ih]

private lemma primrec₂_polySumCode : Primrec₂ polySumCode :=
  (Primrec.nat_rec (Primrec.const oringZeroCode)
    ((primrec₂_oringBinCode addFunc).comp (Primrec.snd.comp Primrec.snd)
      ((primrec₂_oringBinCode mulFunc).comp
        ((primrec_varCode.comp Primrec.nat_double_succ).comp (Primrec.fst.comp Primrec.snd))
        (primrec₂_oringPowCode.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))).to₂).of_eq
    fun xC m ↦ by
      induction m with | zero => rfl | succ m ih => simp [polySumCode, oringVarCode, ← ih]

private lemma primrec₂_iterAllCode : Primrec₂ iterAllCode := by
  have haux : ∀ m c, iterAllCode m c = allCode^[m] c := fun m ↦ by
    induction m with
      | zero => intro c; rfl
      | succ m ih => intro c; rw [iterAllCode, ih, Function.iterate_succ_apply]
  exact ((Primrec.nat_iterate Primrec.fst Primrec.snd
    (primrec_allCode.comp Primrec.snd).to₂).to₂).of_eq fun m c ↦ (haux m c).symm

private lemma encodeTerm_inl_zero {k : ℕ} :
    encodeTerm (rInl.onTerm (0 : Language.ring.Term (Empty ⊕ Fin k))) = oringZeroCode := by
  change encodeTerm (rInl.onTerm (Term.func zeroFunc ![])) = _
  rw [LHom.onTerm, encodeTerm_func, List.ofFn_zero]; rfl

private lemma encodeTerm_inl_add {k : ℕ} (a b : Language.ring.Term (Empty ⊕ Fin k)) :
    encodeTerm (rInl.onTerm (a + b)) =
      oringBinCode addFunc (encodeTerm (rInl.onTerm a)) (encodeTerm (rInl.onTerm b)) := by
  change encodeTerm (rInl.onTerm (Term.func addFunc ![a, b])) = _
  rw [LHom.onTerm, encodeTerm_func, show (List.ofFn fun i : Fin 2 ↦
    encodeTerm (rInl.onTerm (![a, b] i))) =
    [encodeTerm (rInl.onTerm a), encodeTerm (rInl.onTerm b)] from rfl]; rfl

private lemma encodeTerm_inl_mul {k : ℕ} (a b : Language.ring.Term (Empty ⊕ Fin k)) :
    encodeTerm (rInl.onTerm (a * b)) =
      oringBinCode mulFunc (encodeTerm (rInl.onTerm a)) (encodeTerm (rInl.onTerm b)) := by
  change encodeTerm (rInl.onTerm (Term.func mulFunc ![a, b])) = _
  rw [LHom.onTerm, encodeTerm_func, show (List.ofFn fun i : Fin 2 ↦
    encodeTerm (rInl.onTerm (![a, b] i))) =
    [encodeTerm (rInl.onTerm a), encodeTerm (rInl.onTerm b)] from rfl]; rfl

private lemma encodeTerm_inl_var {k : ℕ} (i : Fin k) :
    encodeTerm (rInl.onTerm (Term.var (.inr i) : Language.ring.Term (Empty ⊕ Fin k))) =
      oringVarCode i.val := by
  rw [LHom.onTerm, encodeTerm_var, oringVarCode]; simp [Encodable.encode,
    Encodable.encodeSum, Encodable.encodeSubtype]

private lemma encodeTerm_inl_pow {k : ℕ} (t : Language.ring.Term (Empty ⊕ Fin k)) :
    ∀ m : ℕ, encodeTerm (rInl.onTerm (ringPowTerm t m)) =
      oringPowCode (encodeTerm (rInl.onTerm t)) m
  | 0 => by
    rw [ringPowTerm_zero]; change encodeTerm (rInl.onTerm (Term.func oneFunc ![])) = _
    rw [LHom.onTerm, encodeTerm_func, List.ofFn_zero]; rfl
  | m + 1 => by rw [ringPowTerm_succ, encodeTerm_inl_mul, encodeTerm_inl_pow t m, oringPowCode]

private lemma encodeTerm_inl_sum (n : ℕ) :
    ∀ m (_ : m ≤ n), encodeTerm (rInl.onTerm (computablePolySum n m)) =
      polySumCode (oringVarCode n) m
  | 0, _ => by rw [computablePolySum_zero]; exact encodeTerm_inl_zero
  | m + 1, hm => by
    have hlt : m < n := by omega
    rw [computablePolySum_succ_of_lt hlt, encodeTerm_inl_add, encodeTerm_inl_mul,
      encodeTerm_inl_sum n m (by omega), encodeTerm_inl_pow, encodeTerm_inl_var,
      encodeTerm_inl_var, polySumCode]; rfl

private lemma encodeBoundedFormula_inl_alls :
    ∀ {n : ℕ} (φ : Language.ring.BoundedFormula Empty n),
      encodeBoundedFormula (rInl.onBoundedFormula φ.alls) =
        iterAllCode n (encodeBoundedFormula (rInl.onBoundedFormula φ))
  | 0, _ => rfl
  | _ + 1, φ => by
    rw [BoundedFormula.alls, encodeBoundedFormula_inl_alls φ.all]
    change iterAllCode _ (encodeBoundedFormula (rInl.onBoundedFormula φ).all) = _
    rw [encodeBoundedFormula_all, iterAllCode]

private lemma primrec_encode_rcfOddMonicSentence :
    Primrec fun k : ℕ ↦ encodeSentence (rcfOddMonicSentence k) := by
  have hx : Primrec fun k ↦ oringVarCode (2 * k + 1) :=
    (primrec_varCode.comp Primrec.nat_double_succ).comp Primrec.nat_double_succ
  have hp : Primrec fun k ↦ oringBinCode addFunc (oringPowCode (oringVarCode (2 * k + 1))
      (2 * k + 1)) (polySumCode (oringVarCode (2 * k + 1)) (2 * k + 1)) :=
    (primrec₂_oringBinCode addFunc).comp (primrec₂_oringPowCode.comp hx Primrec.nat_double_succ)
      (primrec₂_polySumCode.comp hx Primrec.nat_double_succ)
  refine (primrec₂_iterAllCode.comp Primrec.nat_double_succ
    (primrec_exCode.comp (primrec₂_equalCode.comp hp (Primrec.const oringZeroCode)))).of_eq
    fun k ↦ ?_
  rw [rcfOddMonicSentence_def, encodeSentence_def, encodeFormula_def]
  change _ = encodeBoundedFormula (rInl.onBoundedFormula
    (∃' (computableMonicPolyTerm (2 * k + 1) =' 0)).alls)
  rw [encodeBoundedFormula_inl_alls]
  change _ = iterAllCode (2 * k + 1) (encodeBoundedFormula
    ((rInl.onTerm (computableMonicPolyTerm (2 * k + 1)) =' rInl.onTerm 0).ex))
  rw [encodeBoundedFormula_ex, encodeBoundedFormula_bdEqual, computableMonicPolyTerm_def,
    encodeTerm_inl_add, encodeTerm_inl_pow, encodeTerm_inl_var,
    encodeTerm_inl_sum (2 * k + 1) (2 * k + 1) le_rfl, encodeTerm_inl_zero]; rfl

private lemma finite_orderedField : Theory.orderedField.Finite := by
  classical
  let l : List FirstOrder.Field.FieldAxiom := [.addAssoc, .zeroAdd, .negAddCancel, .mulAssoc,
    .mulComm, .oneMul, .existsInv, .leftDistrib, .existsPairNE]
  have hfield : Theory.field.Finite :=
    ((l.map FirstOrder.Field.FieldAxiom.toSentence).toFinset.finite_toSet).subset
      fun _ ⟨ax, h⟩ ↦ h ▸ by simp [l]; cases ax <;> simp
  exact Theory.orderedField_def ▸ ((hfield.image _).union ((Set.Finite.insert _
    (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))).image _)).union
    (Set.Finite.insert _ (Set.finite_singleton _))

/-- **Tarski's decidability theorem for `Theory.RCF`**: the first-order theory of real closed
ordered fields is decidable (`Theory.RCF.IsDecidable`). -/
theorem rcf_isDecidable : Theory.RCF.IsDecidable := by
  have hre : computableRCFTheory.IsRE := computableRCFTheory_def ▸
    (Theory.IsRE.of_finite (finite_orderedField.union (Set.finite_singleton _))).union
      (Theory.IsRE.of_computable_range primrec_encode_rcfOddMonicSentence.to_comp)
  have heqv : ∀ σ, computableRCFTheory ⊨ᵇ σ ↔ Theory.RCF ⊨ᵇ σ := fun σ ↦
    (Theory.provable_iff_models _ σ).symm.trans
      (computableRCFTheory_provable_iff_RCF.trans (Theory.provable_iff_models _ σ))
  exact (Theory.isDecidable_congr heqv).mp (Theory.isDecidable_of_isComplete_of_isRE
    ((Theory.isComplete_congr heqv).mpr rcf_isComplete) hre)

end Papers.arxiv_2604_28067
