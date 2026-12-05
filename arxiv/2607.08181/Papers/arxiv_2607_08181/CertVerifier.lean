module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Lehr, Florian Bruse, "Finite
   Convergence of the Modal Mu-Calculus on Almost-Periodic Words", arXiv:2607.08181,
   https://arxiv.org/abs/2607.08181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.Basic
public import Papers.arxiv_2607_08181.BddStratEval
public import Papers.arxiv_2607_08181.FormulaEncoding
public import Papers.arxiv_2607_08181.MuCalculus
public import Papers.arxiv_2607_08181.NNF
public import Papers.arxiv_2607_08181.Words

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Pairing
import Papers.arxiv_2607_08181.NNFCodes

/-!
# Finite-Window Bounded-Visit Certificate Verifier for `L_μ`

Constructs a computable factor enumerator (`factorsOfLen`) and a computable finite-window
bounded-visit parity-game certificate verifier (`checkCert`) for effectively almost-periodic words.

## Main definitions

* `factorsOfLen`: computable enumeration of length-`m` factors of an effectively almost-periodic
  word `w`.
* `replicateZero`, `setNat`: primitive-recursive counter-vector helpers.
* `checkCert`: computable Boolean verifier for encoded finite-window bounded-visit certificates.

## Main results

* `computable_checkCert`: `checkCert w allA` is computable whenever `w` is effectively almost
  periodic.
* `checkCert_sound`: every accepted certificate certifies `0 ∈ Formula.semClosed w φ` via
  `BddStrat.eval₀`.
* `checkCert_of_spec`: semantic interface showing any semantically closed finite-window table is
  accepted by `checkCert`.
-/

public section

namespace Papers.arxiv_2607_08181

open Cslib Cslib.ωSequence

universe u

variable {α : Type u}

/-! ### Primitive-Recursive Helpers and Computable Factor Enumeration -/

private lemma primrecPred_decide {β : Type*} [Primcodable β] {p : β → Prop} [DecidablePred p]
    (hp : PrimrecPred p) : Primrec (fun a : β ↦ decide (p a)) :=
  (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq fun a ↦ by
    by_cases h : p a <;> simp [h]

private lemma mem_factors_iff_infix_extract_recurrenceDist {w : ωSequence α}
    (hw : IsAlmostPeriodic w) (u : List α) :
    u ∈ factors w ↔ u <:+: w.extract 0 (recurrenceDist w u + u.length) := by
  constructor
  · intro hu
    by_cases hinf : u ∈ infFactors w
    · have h1 : u <:+: w.extract 0 (0 + recurrenceDist w u) :=
        recurrenceDist_spec_of_infFactors hw hinf 0
      rw [Nat.zero_add] at h1
      have h2 : w.extract 0 (recurrenceDist w u) <:+:
          w.extract 0 (recurrenceDist w u + u.length) :=
        infix_extract_of_extract_eq (Nat.zero_le 0) (by simp) (by simp)
      exact h1.trans h2
    · obtain ⟨i, hi⟩ := mem_factors_iff.mp hu
      have habs := recurrenceDist_spec_of_notMem_infFactors hinf
      have hilt : i < recurrenceDist w u := by
        by_contra hge
        exact absentAfter_iff.mp habs i (by omega) hi
      exact infix_extract_of_extract_eq (Nat.zero_le i) (by omega) hi
  · intro hinf
    exact factors_of_infix (extract_mem_factors w 0 _) hinf

private def isInfixNat (u v : List ℕ) : Bool :=
  (List.range (v.length + 1)).any fun j ↦
    decide (j + u.length ≤ v.length) &&
      (List.range u.length).all fun i ↦ decide (u[i]? = v[j + i]?)

private lemma isInfixNat_eq_true_iff (u v : List ℕ) :
    isInfixNat u v = true ↔ u <:+: v := by
  simp only [isInfixNat, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨j, _, hjle, hall⟩
    refine ⟨v.take j, v.drop (j + u.length), ?_⟩
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_drop]; omega
    · intro t ht _
      have hlen_t : (v.take j).length = j := by simp; omega
      have hlen_tu : (v.take j ++ u).length = j + u.length := by simp [hlen_t]
      rw [List.getElem_append]
      split_ifs with h1
      · rw [List.getElem_append]
        split_ifs with h2
        · rw [List.getElem_take]
        · have hi : t - j < u.length := by omega
          have heq := hall (t - j) hi
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at heq
          have hidx : j + (t - j) = t := by omega
          simpa [hlen_t, hidx] using Option.some.inj heq
      · rw [List.getElem_drop]
        congr 1; omega
  · rintro ⟨s, t, rfl⟩
    refine ⟨s.length, by simp; omega, by simp, fun i hi ↦ ?_⟩
    have hlt1 : s.length + i < (s ++ u).length := by simp; omega
    have hlt2 : s.length + i < (s ++ u ++ t).length := by simp; omega
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt2,
      List.getElem_append_left hlt1, List.getElem_append_right (Nat.le_add_right s.length i)]
    simp

private lemma primrec_isInfixNat : Primrec₂ isInfixNat := by
  have hinner : Primrec₂ (fun (p : (List ℕ × List ℕ) × ℕ) (i : ℕ) ↦
      decide (p.1.1[i]? = p.1.2[p.2 + i]?)) :=
    (primrecPred_decide (Primrec.eq.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))).to₂
  have hall : Primrec (fun p : (List ℕ × List ℕ) × ℕ ↦
      (List.range p.1.1.length).all fun i ↦ decide (p.1.1[i]? = p.1.2[p.2 + i]?)) :=
    Primrec.list_all
      (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
      hinner
  have hle : Primrec (fun p : (List ℕ × List ℕ) × ℕ ↦
      decide (p.2 + p.1.1.length ≤ p.1.2.length)) :=
    primrecPred_decide (Primrec.nat_le.comp
      (Primrec.nat_add.comp Primrec.snd (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
  exact (Primrec.list_any
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)))
    (Primrec.and.comp hle hall).to₂).to₂

private def allWordsOfLen (L : List α) : ℕ → List (List α)
  | 0 => [[]]
  | m + 1 => L.flatMap fun a ↦ (allWordsOfLen L m).map (a :: ·)

private lemma mem_allWordsOfLen_iff (L : List α) (hL : ∀ a : α, a ∈ L) (m : ℕ) (u : List α) :
    u ∈ allWordsOfLen L m ↔ u.length = m := by
  induction m generalizing u with
  | zero => simp [allWordsOfLen]
  | succ m ih =>
    cases u with
    | nil => simp [allWordsOfLen]
    | cons a us =>
      simp only [allWordsOfLen, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
        Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨_, _, us', hus', _, rfl⟩; exact (ih us').mp hus'
      · intro hlen; exact ⟨a, hL a, us, (ih us).mpr hlen, rfl, rfl⟩

private lemma primrec_allWordsOfLen [Primcodable α] (L : List α) :
    Primrec (allWordsOfLen L) := by
  have hstep_aux : ∀ M : List α,
      Primrec (fun prev : List (List α) ↦ M.flatMap fun a ↦ prev.map (a :: ·)) := by
    intro M
    induction M with
    | nil => exact Primrec.const []
    | cons a M ih =>
      have h1 : Primrec (fun prev : List (List α) ↦ prev.map (a :: ·)) :=
        Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const a) Primrec.snd).to₂
      exact (Primrec.list_append.comp h1 ih).of_eq fun _ ↦ rfl
  let step : ℕ → ℕ × List (List α) → List (List α) :=
    fun _ p ↦ L.flatMap fun a ↦ p.2.map (a :: ·)
  have hstep : Primrec₂ step := ((hstep_aux L).comp (Primrec.snd.comp Primrec.snd)).to₂
  have hrec := Primrec.nat_rec' Primrec.id (Primrec.const ([[]] : List (List α))) hstep
  refine hrec.of_eq fun m ↦ ?_
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [allWordsOfLen, step]
    exact congrArg (fun prev ↦ L.flatMap fun a ↦ prev.map (a :: ·)) ih

private lemma computable_list_filter {β : Type*} [Primcodable β] {p : β → Bool}
    (hp : Computable p) : Computable (fun L : List β ↦ L.filter p) := by
  let step : List β → ℕ × List β → List β := fun L q ↦
    match L[q.1]? with
    | none => q.2
    | some x => cond (p x) (q.2 ++ [x]) q.2
  have hstep : Computable₂ step := by
    have hget : Computable (fun z : List β × ℕ × List β ↦ z.1[z.2.1]?) :=
      Primrec.list_getElem?.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd)
    have hopt := Computable.option_casesOn hget (Computable.snd.comp Computable.snd)
      (Computable.to₂ (Computable.cond (hp.comp Computable.snd)
        (Primrec.list_concat.to_comp.comp
          (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)
        (Computable.snd.comp (Computable.snd.comp Computable.fst))))
    exact hopt.to₂.of_eq fun ⟨L, q⟩ ↦ by dsimp only [step]; cases L[q.1]? <;> rfl
  have hrec := Computable.nat_rec (Primrec.list_length.to_comp) (Computable.const ([] : List β))
    hstep
  refine hrec.of_eq fun L ↦ ?_
  suffices ∀ n : ℕ, Nat.rec ([] : List β) (fun y ih ↦ step L (y, ih)) n = (L.take n).filter p by
    rw [this L.length, List.take_length]
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ih, step]
    by_cases hn : n < L.length
    · rw [List.getElem?_eq_getElem hn, List.take_succ_eq_append_getElem hn, List.filter_append]
      cases hp' : p L[n] <;> simp [hp']
    · have hge : L.length ≤ n := by omega
      rw [List.getElem?_eq_none hge, List.take_of_length_le hge,
        List.take_of_length_le (Nat.le_succ_of_le hge)]

private def wTakeList (w : ωSequence α) (L : ℕ) : List α :=
  (List.range L).map fun n ↦ w n

private lemma wTakeList_eq_extract (w : ωSequence α) (L : ℕ) :
    wTakeList w L = w.extract 0 L := by
  apply List.ext_getElem (by simp [wTakeList])
  intro i hi _
  simp only [wTakeList, List.length_map, List.length_range] at hi
  simp only [wTakeList, List.getElem_map, List.getElem_range]
  rw [ωSequence.get_extract (by omega), Nat.zero_add]

private lemma computable_wTakeList [Primcodable α] {w : ωSequence α}
    (hc : EffectivelyConstructible w) : Computable (wTakeList w) := by
  have hw : Computable (fun n : ℕ ↦ w n) := effectivelyConstructible_iff.mp hc
  have hrec := Computable.nat_rec Computable.id (Computable.const ([] : List α))
    (Computable.to₂ (Primrec.list_concat.to_comp.comp
      (Computable.snd.comp Computable.snd) (hw.comp (Computable.fst.comp Computable.snd))))
  refine hrec.of_eq fun L ↦ ?_
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [wTakeList, List.range_succ, List.map_append, List.map_singleton]
    exact congrArg (· ++ [w L]) ih

private def wTakeCodes [Encodable α] (w : ωSequence α) (L : ℕ) : List ℕ :=
  (wTakeList w L).map Encodable.encode

private lemma wTakeCodes_eq [Encodable α] (w : ωSequence α) (L : ℕ) :
    wTakeCodes w L = (w.extract 0 L).map Encodable.encode := by
  rw [wTakeCodes, wTakeList_eq_extract]

private noncomputable def isFactorBool [Encodable α] (w : ωSequence α) (u : List α) : Bool :=
  isInfixNat (u.map Encodable.encode) (wTakeCodes w (recurrenceDist w u + u.length))

private lemma isFactorBool_eq_true_iff [Encodable α] {w : ωSequence α}
    (hw : IsAlmostPeriodic w) (u : List α) :
    isFactorBool w u = true ↔ u ∈ factors w := by
  rw [isFactorBool, isInfixNat_eq_true_iff, wTakeCodes_eq,
    mem_factors_iff_infix_extract_recurrenceDist hw]
  constructor
  · rintro ⟨s, t, hst⟩
    have hlen : s.length + u.length ≤ recurrenceDist w u + u.length := by
      have hl := congrArg List.length hst
      simp at hl; omega
    refine infix_extract_of_extract_eq (Nat.zero_le s.length) hlen ?_
    apply List.ext_getElem (by simp)
    intro r hr _
    simp only [ωSequence.length_extract, Nat.add_sub_cancel_left] at hr
    rw [ωSequence.get_extract (by omega)]
    apply Encodable.encode_injective
    have hget := congrArg (fun l ↦ l[s.length + r]?) hst
    have h1a : s.length + r < (s ++ u.map Encodable.encode).length := by simp; omega
    have h1 : s.length + r < (s ++ u.map Encodable.encode ++ t).length := by simp; omega
    have h2 : s.length + r < ((w.extract 0 (recurrenceDist w u + u.length)).map
        Encodable.encode).length := by simp; omega
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      List.getElem_append_left h1a, List.getElem_append_right (Nat.le_add_right s.length r),
      List.getElem_map, List.getElem_map, ωSequence.get_extract (by omega)] at hget
    simpa [Nat.zero_add] using (Option.some.inj hget).symm
  · rintro ⟨s, t, hst⟩
    refine ⟨s.map Encodable.encode, t.map Encodable.encode, ?_⟩
    rw [← List.map_append, ← List.map_append, hst]

/-- Computable list of all length-`m` factors of `w`, filtered from `allWordsOfLen allA m`. -/
noncomputable def factorsOfLen [Encodable α] (w : ωSequence α) (allA : List α)
    (m : ℕ) : List (List α) :=
  (allWordsOfLen allA m).filter (isFactorBool w)

theorem mem_factorsOfLen_iff [Encodable α] {w : ωSequence α} (hw : IsAlmostPeriodic w)
    (allA : List α) (hallA : ∀ a : α, a ∈ allA) (m : ℕ) (u : List α) :
    u ∈ factorsOfLen w allA m ↔ u.length = m ∧ u ∈ factors w := by
  simp only [factorsOfLen, List.mem_filter, mem_allWordsOfLen_iff allA hallA,
    isFactorBool_eq_true_iff hw]

private noncomputable def factorsOfLenCodes [Encodable α] (w : ωSequence α) (allA : List α)
    (m : ℕ) : List (List ℕ) :=
  (factorsOfLen w allA m).map (List.map Encodable.encode)

private lemma computable_wTakeCodes [Primcodable α] {w : ωSequence α}
    (hc : EffectivelyConstructible w) : Computable (wTakeCodes w) :=
  (Primrec.list_map Primrec.id (Primrec.encode.comp Primrec.snd).to₂).to_comp.comp
    (computable_wTakeList hc)

private lemma computable_factorsOfLenCodes [Primcodable α] {w : ωSequence α}
    (he : EffectivelyAlmostPeriodic w) (allA : List α) :
    Computable (factorsOfLenCodes w allA) := by
  obtain ⟨hc, _, hR⟩ := effectivelyAlmostPeriodic_iff.mp he
  have hwTC : Computable (wTakeCodes w) := computable_wTakeCodes hc
  have hmap_enc : Primrec (fun u : List α ↦ u.map Encodable.encode) :=
    Primrec.list_map Primrec.id (Primrec.encode.comp Primrec.snd).to₂
  have hisFac : Computable (isFactorBool w) :=
    primrec_isInfixNat.to_comp.comp hmap_enc.to_comp
      (hwTC.comp (Primrec.nat_add.to_comp.comp hR Primrec.list_length.to_comp))
  have hfac : Computable (factorsOfLen w allA) :=
    (computable_list_filter hisFac).comp (primrec_allWordsOfLen allA).to_comp
  have hmap : Primrec (fun L : List (List α) ↦ L.map (List.map Encodable.encode)) :=
    Primrec.list_map Primrec.id (hmap_enc.comp Primrec.snd).to₂
  exact hmap.to_comp.comp hfac

/-! ### Counter-Vector Primitives and Certificate Verifier -/

private def takeNat (L : List ℕ) (D : ℕ) : List ℕ :=
  (List.range D).map fun i ↦ (L[i]?).getD 0

private lemma takeNat_eq_take (L : List ℕ) {D : ℕ} (hD : D ≤ L.length) :
    takeNat L D = L.take D := by
  apply List.ext_getElem (by simp [takeNat]; omega)
  intro i hi _
  simp only [takeNat, List.length_map, List.length_range] at hi
  simp [takeNat, Nat.lt_of_lt_of_le hi hD]

private lemma primrec_takeNat : Primrec₂ takeNat :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0)).to₂).to₂

/-- Counter vector of `k` zeros. -/
def replicateZero (k : ℕ) : List ℕ :=
  (List.range k).map fun _ ↦ 0

theorem replicateZero_eq_ofFn (k : ℕ) :
    replicateZero k = List.ofFn (fun _ : Fin k ↦ (0 : ℕ)) := by
  apply List.ext_getElem (by simp [replicateZero])
  intro i hi _
  simp [replicateZero]

private lemma primrec_replicateZero : Primrec replicateZero :=
  Primrec.list_map Primrec.list_range (Primrec.const 0).to₂

/-- Primitive-recursive counter-vector update at index `X`. -/
def setNat (cs : List ℕ) (X val : ℕ) : List ℕ :=
  (List.range cs.length).map fun i ↦ if i = X then val else (cs[i]?).getD 0

private lemma setNat_getElem?_getD_eq (cs : List ℕ) {X : ℕ} (hX : X < cs.length) (val : ℕ) :
    ((setNat cs X val)[X]?).getD 0 = val := by
  simp [setNat, hX]

private lemma setNat_getElem?_getD_ne (cs : List ℕ) {X Y : ℕ} (hne : Y ≠ X) (val : ℕ) :
    ((setNat cs X val)[Y]?).getD 0 = (cs[Y]?).getD 0 := by
  by_cases hY : Y < cs.length
  · simp [setNat, hY, hne]
  · rw [List.getElem?_eq_none (by simp [setNat]; omega),
      List.getElem?_eq_none (by omega)]

theorem setNat_ofFn {k : ℕ} (f : Fin k → ℕ) {X : ℕ} (hX : X < k) (val : ℕ) :
    setNat (List.ofFn f) X val =
      List.ofFn (Function.update f ⟨X, hX⟩ val) := by
  apply List.ext_getElem (by simp [setNat])
  intro i hi _
  simp only [setNat, List.length_map, List.length_range, List.length_ofFn] at hi
  simp only [setNat, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
  by_cases hiX : i = X
  · subst hiX; simp
  · have hne : (⟨i, hi⟩ : Fin k) ≠ ⟨X, hX⟩ := fun h ↦ hiX (congrArg Fin.val h)
    simp [hiX]

private lemma primrec_setNat : Primrec (fun p : (List ℕ × ℕ) × ℕ ↦ setNat p.1.1 p.1.2 p.2) :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.fst)
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.const 0))).to₂

private def memCert (cert : List (List ℕ × ℕ × List ℕ)) (entry : List ℕ × ℕ × List ℕ) : Bool :=
  cert.any fun e ↦ decide (e = entry)

private lemma memCert_eq_true_iff (cert : List (List ℕ × ℕ × List ℕ))
    (entry : List ℕ × ℕ × List ℕ) :
    memCert cert entry = true ↔ entry ∈ cert := by
  simp only [memCert, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun h ↦ ⟨entry, h, rfl⟩⟩

private lemma primrec_memCert : Primrec₂ memCert :=
  (Primrec.list_any Primrec.fst
    (primrecPred_decide (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂).to₂

private def checkVarBinder (cert : List (List ℕ × ℕ × List ℕ)) (uC : List ℕ) (p : ℕ)
    (cs : List ℕ) (r : ℕ) : Bool :=
  if 2 ≤ r then
    let rk := r - 2
    let rtag := rk.unpair.1
    let rp := rk.unpair.2
    if rp.unpair.1 = p then
      if rtag = 7 then memCert cert (uC, rp.unpair.2, cs)
      else if rtag = 6 then
        if 0 < (cs[p]?.getD 0) then
          memCert cert (uC, rp.unpair.2, setNat cs p ((cs[p]?.getD 0) - 1))
        else false
      else false
    else false
  else false

private lemma primrec_checkVarBinder :
    Primrec (fun z : ((List (List ℕ × ℕ × List ℕ) × List ℕ) × (ℕ × List ℕ)) × ℕ ↦
      checkVarBinder z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2) := by
  let Z := ((List (List ℕ × ℕ × List ℕ) × List ℕ) × (ℕ × List ℕ)) × ℕ
  have hcert : Primrec (fun z : Z ↦ z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have huC : Primrec (fun z : Z ↦ z.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hp : Primrec (fun z : Z ↦ z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hcs : Primrec (fun z : Z ↦ z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hr : Primrec (fun z : Z ↦ z.2) := Primrec.snd
  have hrk := Primrec.nat_sub.comp hr (Primrec.const 2)
  have hrtag := Primrec.fst.comp (Primrec.unpair.comp hrk)
  have hrp := Primrec.snd.comp (Primrec.unpair.comp hrk)
  have hrp1 := Primrec.fst.comp (Primrec.unpair.comp hrp)
  have hrp2 := Primrec.snd.comp (Primrec.unpair.comp hrp)
  have hcval := Primrec.option_getD.comp (Primrec.list_getElem?.comp hcs hp) (Primrec.const 0)
  have hset := primrec_setNat.comp
    (Primrec.pair (Primrec.pair hcs hp) (Primrec.nat_sub.comp hcval (Primrec.const 1)))
  have hnu := primrec_memCert.comp hcert (Primrec.pair huC (Primrec.pair hrp2 hcs))
  have hmu := primrec_memCert.comp hcert (Primrec.pair huC (Primrec.pair hrp2 hset))
  refine Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) hr) ?_ (Primrec.const false)
  refine Primrec.ite (Primrec.eq.comp hrp1 hp) ?_ (Primrec.const false)
  refine Primrec.ite (Primrec.eq.comp hrtag (Primrec.const 7)) hnu ?_
  refine Primrec.ite (Primrec.eq.comp hrtag (Primrec.const 6)) ?_ (Primrec.const false)
  exact Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hcval) hmu (Primrec.const false)

private def checkStep (cert : List (List ℕ × ℕ × List ℕ)) (subfs : List ℕ) (N : ℕ)
    (uC u'C : List ℕ) (aC qCode : ℕ) (cs : List ℕ) : Bool :=
  if qCode = 0 then false
  else if qCode = 1 then true
  else
    let k' := qCode - 2
    let tag := k'.unpair.1
    let p := k'.unpair.2
    if tag = 0 then decide (aC = p)
    else if tag = 1 then !decide (aC = p)
    else if tag = 2 then
      memCert cert (uC, p.unpair.1, cs) || memCert cert (uC, p.unpair.2, cs)
    else if tag = 3 then
      memCert cert (uC, p.unpair.1, cs) && memCert cert (uC, p.unpair.2, cs)
    else if tag = 4 then
      memCert cert (u'C, p, cs)
    else if tag = 5 then
      subfs.any fun r ↦ checkVarBinder cert uC p cs r
    else if tag = 6 then
      memCert cert (uC, p.unpair.2, setNat cs p.unpair.1 N)
    else if tag = 7 then
      memCert cert (uC, p.unpair.2, cs)
    else false

private lemma primrec_checkStep :
    Primrec (fun q : ((List (List ℕ × ℕ × List ℕ) × List ℕ) × (ℕ × ℕ)) ×
        ((List ℕ × List ℕ) × (ℕ × List ℕ)) ↦
      checkStep q.1.1.1 q.1.1.2 q.1.2.1 q.2.1.1 q.2.1.2 q.1.2.2 q.2.2.1 q.2.2.2) := by
  let Q := ((List (List ℕ × ℕ × List ℕ) × List ℕ) × (ℕ × ℕ)) × ((List ℕ × List ℕ) × (ℕ × List ℕ))
  have hcert : Primrec (fun q : Q ↦ q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hsubfs : Primrec (fun q : Q ↦ q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hN : Primrec (fun q : Q ↦ q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have haC : Primrec (fun q : Q ↦ q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have huC : Primrec (fun q : Q ↦ q.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hu'C : Primrec (fun q : Q ↦ q.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hqCode : Primrec (fun q : Q ↦ q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hcs : Primrec (fun q : Q ↦ q.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hk' := Primrec.nat_sub.comp hqCode (Primrec.const 2)
  have htag := Primrec.fst.comp (Primrec.unpair.comp hk')
  have hp := Primrec.snd.comp (Primrec.unpair.comp hk')
  have hp1 := Primrec.fst.comp (Primrec.unpair.comp hp)
  have hp2 := Primrec.snd.comp (Primrec.unpair.comp hp)
  have hmem : ∀ {fu : Q → List ℕ} {fq : Q → ℕ} {fcs : Q → List ℕ},
      Primrec fu → Primrec fq → Primrec fcs →
      Primrec (fun q : Q ↦ memCert q.1.1.1 (fu q, fq q, fcs q)) := fun h1 h2 h3 ↦
    primrec_memCert.comp hcert (Primrec.pair h1 (Primrec.pair h2 h3))
  have hvar : Primrec (fun q : Q ↦
      q.1.1.2.any fun r ↦ checkVarBinder q.1.1.1 q.2.1.1 (q.2.2.1 - 2).unpair.2 q.2.2.2 r) :=
    Primrec.list_any hsubfs
      (primrec_checkVarBinder.comp
        (Primrec.pair
          (Primrec.pair (Primrec.pair (hcert.comp Primrec.fst) (huC.comp Primrec.fst))
            (Primrec.pair (hp.comp Primrec.fst) (hcs.comp Primrec.fst)))
          Primrec.snd)).to₂
  refine Primrec.ite (Primrec.eq.comp hqCode (Primrec.const 0)) (Primrec.const false) ?_
  refine Primrec.ite (Primrec.eq.comp hqCode (Primrec.const 1)) (Primrec.const true) ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
    (primrecPred_decide (Primrec.eq.comp haC hp)) ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
    (Primrec.not.comp (primrecPred_decide (Primrec.eq.comp haC hp))) ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
    (Primrec.or.comp (hmem huC hp1 hcs) (hmem huC hp2 hcs)) ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
    (Primrec.and.comp (hmem huC hp1 hcs) (hmem huC hp2 hcs)) ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) (hmem hu'C hp hcs) ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) hvar ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 6))
    (hmem huC hp2 (primrec_setNat.comp (Primrec.pair (Primrec.pair hcs hp1) hN))) ?_
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 7)) (hmem huC hp2 hcs)
    (Primrec.const false)

private def checkCertRow (cert : List (List ℕ × ℕ × List ℕ)) (subfs : List ℕ) (D N : ℕ)
    (uExtC : List ℕ) : Bool :=
  let uC := takeNat uExtC D
  let u'C := uExtC.tail
  let aC := (uExtC[0]?).getD 0
  cert.all fun e ↦
    if e.1 = uC then checkStep cert subfs N uC u'C aC e.2.1 e.2.2 else true

private lemma primrec_checkCertRow :
    Primrec (fun p : ((List (List ℕ × ℕ × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ ↦
      checkCertRow p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) := by
  let P := ((List (List ℕ × ℕ × List ℕ) × List ℕ) × (ℕ × ℕ)) × List ℕ
  let PE := P × (List ℕ × ℕ × List ℕ)
  have hcert : Primrec (fun p : P ↦ p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have huC : Primrec (fun q : PE ↦ takeNat q.1.2 q.1.1.2.1) :=
    primrec_takeNat.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hu'C : Primrec (fun q : PE ↦ q.1.2.tail) :=
    Primrec.list_tail.comp (Primrec.snd.comp Primrec.fst)
  have haC : Primrec (fun q : PE ↦ (q.1.2[0]?).getD 0) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0))
      (Primrec.const 0)
  have harg := Primrec.pair
    (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) haC))
    (Primrec.pair (Primrec.pair huC hu'C) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_all hcert
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) huC)
      (primrec_checkStep.comp harg) (Primrec.const true)).to₂

private def checkCertWf (k N : ℕ) (cert : List (List ℕ × ℕ × List ℕ)) : Bool :=
  cert.all fun e ↦ decide (e.2.2.length = k) && e.2.2.all fun v ↦ decide (v ≤ N)

private lemma primrec_checkCertWf :
    Primrec (fun p : (ℕ × ℕ) × List (List ℕ × ℕ × List ℕ) ↦ checkCertWf p.1.1 p.1.2 p.2) := by
  let P := (ℕ × ℕ) × List (List ℕ × ℕ × List ℕ)
  have hall_v : Primrec (fun q : P × (List ℕ × ℕ × List ℕ) ↦
      q.2.2.2.all fun v ↦ decide (v ≤ q.1.1.2)) :=
    Primrec.list_all (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (primrecPred_decide
        (Primrec.nat_le.comp Primrec.snd
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).to₂
  exact Primrec.list_all Primrec.snd
    (Primrec.and.comp
      (primrecPred_decide (Primrec.eq.comp
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      hall_v).to₂

private def checkCertRows (cert : List (List ℕ × ℕ × List ℕ)) (subfs : List ℕ) (D N : ℕ)
    (facsD1 : List (List ℕ)) : Bool :=
  facsD1.all fun uExtC ↦ checkCertRow cert subfs D N uExtC

private lemma primrec_checkCertRows :
    Primrec (fun p : ((List (List ℕ × ℕ × List ℕ) × List ℕ) × (ℕ × ℕ)) × List (List ℕ) ↦
      checkCertRows p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) :=
  Primrec.list_all Primrec.snd
    (primrec_checkCertRow.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂

private def checkCertCore (wTakeD : List ℕ) (facsD1 : List (List ℕ))
    (φ₀Code k : ℕ) (subfs : List ℕ) (D N : ℕ)
    (cert : List (List ℕ × ℕ × List ℕ)) : Bool :=
  decide (1 ≤ D) &&
  memCert cert (wTakeD, φ₀Code, replicateZero k) &&
  checkCertWf k N cert &&
  checkCertRows cert subfs D N facsD1

private lemma primrec_checkCertCore :
    Primrec (fun a : ((List ℕ × List (List ℕ)) × ((ℕ × ℕ) × List ℕ)) ×
        ((ℕ × ℕ) × List (List ℕ × ℕ × List ℕ)) ↦
      checkCertCore a.1.1.1 a.1.1.2 a.1.2.1.1 a.1.2.1.2 a.1.2.2 a.2.1.1 a.2.1.2 a.2.2) := by
  let A := ((List ℕ × List (List ℕ)) × ((ℕ × ℕ) × List ℕ)) ×
    ((ℕ × ℕ) × List (List ℕ × ℕ × List ℕ))
  have hwD : Primrec (fun a : A ↦ a.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hfacs : Primrec (fun a : A ↦ a.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hφ₀ : Primrec (fun a : A ↦ a.1.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hk : Primrec (fun a : A ↦ a.1.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hsubfs : Primrec (fun a : A ↦ a.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hD : Primrec (fun a : A ↦ a.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hN : Primrec (fun a : A ↦ a.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hcert : Primrec (fun a : A ↦ a.2.2) := Primrec.snd.comp Primrec.snd
  have h1 := primrecPred_decide (Primrec.nat_le.comp (Primrec.const 1) hD)
  have h2 := primrec_memCert.comp hcert
    (Primrec.pair hwD (Primrec.pair hφ₀ (primrec_replicateZero.comp hk)))
  have h3 := primrec_checkCertWf.comp (Primrec.pair (Primrec.pair hk hN) hcert)
  have h4 := primrec_checkCertRows.comp
    (Primrec.pair (Primrec.pair (Primrec.pair hcert hsubfs) (Primrec.pair hD hN)) hfacs)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4

/-- Computable certificate verifier checking whether code `c : ℕ` encodes a valid finite-window
bounded-visit strategy table certifying `0 ∈ Formula.semClosed w φ`. -/
noncomputable def checkCert [Encodable α] (w : ωSequence α) (allA : List α)
    (φ : Formula α ℕ) (c : ℕ) : Bool :=
  let triple := Denumerable.ofNat (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)) c
  let D := triple.1
  let N := triple.2.1
  let cert := triple.2.2
  let ψCode := Encodable.encode φ.toNNF
  let φ₀Code := nnfRenameUniqueCode ψCode
  let k := nnfBinderCountCode ψCode
  let subfs := nnfSubformulasCode φ₀Code
  checkCertCore (wTakeCodes w D) (factorsOfLenCodes w allA (D + 1)) φ₀Code k subfs D N cert

theorem computable_checkCert [Primcodable α] {w : ωSequence α}
    (he : EffectivelyAlmostPeriodic w) (allA : List α) :
    Computable₂ (checkCert w allA) := by
  obtain ⟨hc, _, _⟩ := effectivelyAlmostPeriodic_iff.mp he
  have hwTC : Computable (wTakeCodes w) := computable_wTakeCodes hc
  have hfacs : Computable (factorsOfLenCodes w allA) := computable_factorsOfLenCodes he allA
  have hψ : Computable (fun p : Formula α ℕ × ℕ ↦ Encodable.encode p.1.toNNF) :=
    ((Primrec.encode.comp primrec_toNNF).comp Primrec.fst).to_comp
  have hφ₀ := primrec_nnfRenameUniqueCode.to_comp.comp hψ
  have hk := primrec_nnfBinderCountCode.to_comp.comp hψ
  have hsubfs := primrec_nnfSubformulasCode.to_comp.comp hφ₀
  have htri : Computable (fun p : Formula α ℕ × ℕ ↦
      Denumerable.ofNat (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)) p.2) :=
    ((Primrec.ofNat (ℕ × ℕ × List (List ℕ × ℕ × List ℕ))).comp Primrec.snd).to_comp
  have hD := Computable.fst.comp htri
  have hN := Computable.fst.comp (Computable.snd.comp htri)
  have hcert := Computable.snd.comp (Computable.snd.comp htri)
  have harg := Computable.pair
    (Computable.pair
      (Computable.pair (hwTC.comp hD) (hfacs.comp (Primrec.succ.to_comp.comp hD)))
      (Computable.pair (Computable.pair hφ₀ hk) hsubfs))
    (Computable.pair (Computable.pair hD hN) hcert)
  exact (primrec_checkCertCore.to_comp.comp harg).to₂

/-! ### Soundness of `checkCert` via `BddStrat.eval₀` -/

private lemma var_mem_subformulas_binder_mem {scope : Set ℕ} {lo hi Z : ℕ} {φ : NNF α ℕ}
    (hwn : NNF.WellNamed scope lo hi φ) (hmem : .var Z ∈ φ.subformulas) (hnot : Z ∉ scope) :
    ∃ σ ψ, .fp σ Z ψ ∈ φ.subformulas := by
  induction φ generalizing scope lo hi with
  | bot | top | atom _ | natom _ => simp at hmem
  | var Y =>
    simp only [NNF.subformulas_var, List.mem_singleton, NNF.var.injEq] at hmem
    subst hmem
    exact False.elim (hnot (NNF.wellNamed_var_iff.mp hwn).2)
  | or a b iha ihb =>
    obtain ⟨mid, _, _, hwna, hwnb⟩ := NNF.wellNamed_or_iff.mp hwn
    simp only [NNF.subformulas_or, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at hmem
    rcases hmem with ha | hb
    · obtain ⟨σ, ψ, h⟩ := iha hwna ha hnot
      exact ⟨σ, ψ, NNF.subformulas_trans h NNF.mem_subformulas_or_left⟩
    · obtain ⟨σ, ψ, h⟩ := ihb hwnb hb hnot
      exact ⟨σ, ψ, NNF.subformulas_trans h NNF.mem_subformulas_or_right⟩
  | and a b iha ihb =>
    obtain ⟨mid, _, _, hwna, hwnb⟩ := NNF.wellNamed_and_iff.mp hwn
    simp only [NNF.subformulas_and, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at hmem
    rcases hmem with ha | hb
    · obtain ⟨σ, ψ, h⟩ := iha hwna ha hnot
      exact ⟨σ, ψ, NNF.subformulas_trans h NNF.mem_subformulas_and_left⟩
    · obtain ⟨σ, ψ, h⟩ := ihb hwnb hb hnot
      exact ⟨σ, ψ, NNF.subformulas_trans h NNF.mem_subformulas_and_right⟩
  | next a iha =>
    simp only [NNF.subformulas_next, List.mem_cons, reduceCtorEq, false_or] at hmem
    obtain ⟨σ, ψ, h⟩ := iha (NNF.wellNamed_next_iff.mp hwn) hmem hnot
    exact ⟨σ, ψ, NNF.subformulas_trans h NNF.mem_subformulas_next⟩
  | fp σ Y a iha =>
    obtain ⟨hY, _, hwna⟩ := NNF.wellNamed_fp_iff.mp hwn
    subst Y
    by_cases hZ : Z = lo
    · subst hZ; exact ⟨σ, a, NNF.self_mem_subformulas _⟩
    · simp only [NNF.subformulas_fp, List.mem_cons, reduceCtorEq, false_or] at hmem
      have hnot' : Z ∉ insert lo scope := by
        rintro (rfl | hsc)
        · exact hZ rfl
        · exact hnot hsc
      obtain ⟨σ', ψ', h⟩ := iha hwna hmem hnot'
      exact ⟨σ', ψ', NNF.subformulas_trans h NNF.mem_subformulas_fp⟩

private lemma encode_nnf_ge_two_cases [Encodable α] {χ : NNF α ℕ}
    (hge : 2 ≤ Encodable.encode χ) :
    let rk := Encodable.encode χ - 2
    let rtag := rk.unpair.1
    let rp := rk.unpair.2
    (rtag = 6 → ∃ X ψ, χ = .fp .mu X ψ ∧ rp.unpair.1 = X ∧ rp.unpair.2 = Encodable.encode ψ) ∧
    (rtag = 7 → ∃ X ψ, χ = .fp .nu X ψ ∧ rp.unpair.1 = X ∧ rp.unpair.2 = Encodable.encode ψ) := by
  cases χ with
  | bot => simp [encode_nnf_bot] at hge
  | top => simp [encode_nnf_top] at hge
  | atom a => simp [encode_nnf_atom, Nat.unpair_pair]
  | natom a => simp [encode_nnf_natom, Nat.unpair_pair]
  | or a b => simp [encode_nnf_or, Nat.unpair_pair]
  | and a b => simp [encode_nnf_and, Nat.unpair_pair]
  | next a => simp [encode_nnf_next, Nat.unpair_pair]
  | var X => simp [encode_nnf_var, Nat.unpair_pair]
  | fp σ X ψ =>
    cases σ with
    | mu =>
      simp only [encode_nnf_fp_mu, Nat.add_sub_cancel_left, Nat.unpair_pair]
      exact ⟨fun _ ↦ ⟨X, ψ, rfl, rfl, rfl⟩, fun h ↦ by omega⟩
    | nu =>
      simp only [encode_nnf_fp_nu, Nat.add_sub_cancel_left, Nat.unpair_pair]
      exact ⟨fun h ↦ by omega, fun _ ↦ ⟨X, ψ, rfl, rfl, rfl⟩⟩

private lemma extract_take_tail_head [Encodable α] (w : ωSequence α) (i D : ℕ) :
    let uExtC := (w.extract i (i + (D + 1))).map Encodable.encode
    takeNat uExtC D = (w.extract i (i + D)).map Encodable.encode ∧
    uExtC.tail = (w.extract (i + 1) (i + 1 + D)).map Encodable.encode ∧
    (uExtC[0]?).getD 0 = Encodable.encode (w i) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [takeNat_eq_take _ (by simp), ← List.map_take]
    congr 1
    apply List.ext_getElem (by simp)
    intro r hr _
    simp only [List.length_take, ωSequence.length_extract, Nat.add_sub_cancel_left] at hr
    rw [List.getElem_take, ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
  · rw [← List.map_tail]
    congr 1
    apply List.ext_getElem (by simp)
    intro r hr _
    simp only [List.length_tail, ωSequence.length_extract, Nat.add_sub_cancel_left] at hr
    rw [List.getElem_tail, ωSequence.get_extract (by omega), ωSequence.get_extract (by omega)]
    congr 1; omega
  · have hpos : 0 < ((w.extract i (i + (D + 1))).map Encodable.encode).length := by simp
    rw [List.getElem?_eq_getElem hpos, Option.getD_some, List.getElem_map,
      ωSequence.get_extract (by omega), Nat.add_zero]

private lemma checkVarBinder_eq_true_iff [Encodable α] {k : ℕ} {φ₀ : NNF α ℕ}
    (hwn₀ : NNF.WellNamed ∅ 0 k φ₀) (cert : List (List ℕ × ℕ × List ℕ))
    (uC : List ℕ) {X : ℕ} (hX : X < k) (cs : List ℕ) :
    ((φ₀.subformulas.map Encodable.encode).any fun r ↦ checkVarBinder cert uC X cs r) = true ↔
      match binderOp hwn₀ X with
      | .nu => (uC, Encodable.encode (binderBody hwn₀ X).1, cs) ∈ cert
      | .mu => 0 < (cs[X]?.getD 0) ∧
          (uC, Encodable.encode (binderBody hwn₀ X).1,
            setNat cs X ((cs[X]?.getD 0) - 1)) ∈ cert := by
  simp only [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨r, ⟨χ, hχ_mem, hr_eq⟩, hvb⟩
    subst hr_eq
    dsimp only [checkVarBinder] at hvb
    split_ifs at hvb with hr2 hrX hr7 hr6 hpos
    · obtain ⟨X', body', hχeq, hX', hbody'⟩ := (encode_nnf_ge_two_cases hr2).2 hr7
      have hXeq : X' = X := hX'.symm.trans hrX
      subst hXeq; subst hχeq
      obtain ⟨_, hop, hbe⟩ := binder_eq_of_mem hwn₀ hχ_mem
      rw [hop]
      rw [memCert_eq_true_iff, hbody', ← hbe] at hvb
      exact hvb
    · obtain ⟨X', body', hχeq, hX', hbody'⟩ := (encode_nnf_ge_two_cases hr2).1 hr6
      have hXeq : X' = X := hX'.symm.trans hrX
      subst hXeq; subst hχeq
      obtain ⟨_, hop, hbe⟩ := binder_eq_of_mem hwn₀ hχ_mem
      rw [hop]
      rw [memCert_eq_true_iff, hbody', ← hbe] at hvb
      exact ⟨hpos, hvb⟩
  · intro h
    have hfp_mem := binder_fp_mem hwn₀ hX
    cases hop : binderOp hwn₀ X with
    | nu =>
      rw [hop] at h
      refine ⟨Encodable.encode (NNF.fp .nu X (binderBody hwn₀ X).1),
        ⟨_, hop ▸ hfp_mem, rfl⟩, ?_⟩
      simp [checkVarBinder, encode_nnf_fp_nu, Nat.unpair_pair, memCert_eq_true_iff, h]
    | mu =>
      rw [hop] at h
      refine ⟨Encodable.encode (NNF.fp .mu X (binderBody hwn₀ X).1),
        ⟨_, hop ▸ hfp_mem, rfl⟩, ?_⟩
      simp [checkVarBinder, encode_nnf_fp_mu, Nat.unpair_pair, memCert_eq_true_iff, h.1, h.2]

theorem checkCert_sound [Encodable α] {w : ωSequence α} (hw : IsAlmostPeriodic w)
    (allA : List α) (hallA : ∀ a : α, a ∈ allA)
    {φ : Formula α ℕ} (hwf : φ.WellFormed) (hcl : φ.IsClosed) {c : ℕ}
    (hchk : checkCert w allA φ c = true) :
    0 ∈ Formula.semClosed w φ := by
  classical
  unfold checkCert at hchk
  set triple := Denumerable.ofNat (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)) c
  let D := triple.1
  let N := triple.2.1
  let cert := triple.2.2
  let ψ := φ.toNNF
  have hψ_cl : ψ.IsClosed := Formula.toNNF_isClosed hcl
  let φ₀ := ψ.renameUnique
  let k := ψ.binderCount
  have hwn₀ : NNF.WellNamed ∅ 0 k φ₀ := NNF.renameUnique_wellNamed hψ_cl
  change checkCertCore (wTakeCodes w D) (factorsOfLenCodes w allA (D + 1))
    (nnfRenameUniqueCode (Encodable.encode ψ)) (nnfBinderCountCode (Encodable.encode ψ))
    (nnfSubformulasCode (nnfRenameUniqueCode (Encodable.encode ψ))) D N cert = true at hchk
  rw [nnfRenameUniqueCode_encode ψ, nnfBinderCountCode_encode ψ,
    nnfSubformulasCode_encode φ₀] at hchk
  simp only [checkCertCore, checkCertWf, checkCertRows, Bool.and_eq_true, decide_eq_true_eq,
    memCert_eq_true_iff, List.all_eq_true] at hchk
  obtain ⟨⟨⟨_, hinit⟩, hcert_wf⟩, hlocal⟩ := hchk
  have hstep_at : ∀ (i : ℕ) (q : Subf φ₀) (cs : List ℕ),
      ((w.extract i (i + D)).map Encodable.encode, Encodable.encode q.1, cs) ∈ cert →
      checkStep cert (φ₀.subformulas.map Encodable.encode) N
        ((w.extract i (i + D)).map Encodable.encode)
        ((w.extract (i + 1) (i + 1 + D)).map Encodable.encode)
        (Encodable.encode (w i)) (Encodable.encode q.1) cs = true := by
    intro i q cs hmem
    let uExt := w.extract i (i + (D + 1))
    have huExt_fac : uExt ∈ factorsOfLen w allA (D + 1) := by
      rw [mem_factorsOfLen_iff hw allA hallA]
      exact ⟨by simp [uExt], extract_mem_factors w i _⟩
    have huExtC_mem : uExt.map Encodable.encode ∈ factorsOfLenCodes w allA (D + 1) :=
      List.mem_map_of_mem huExt_fac
    obtain ⟨htake, htail, hhead⟩ := extract_take_tail_head w i D
    have hloc := hlocal (uExt.map Encodable.encode) huExtC_mem
    simp only [checkCertRow, List.all_eq_true] at hloc
    have hloc' := hloc _ hmem
    simpa only [uExt, htake, htail, hhead, ↓reduceIte] using hloc'
  let St : Type u :=
    { t : ℕ × Subf φ₀ × List ℕ //
      t.2.2.length = k ∧
      (∀ v ∈ t.2.2, v ≤ N) ∧
      ((w.extract t.1 (t.1 + D)).map Encodable.encode, Encodable.encode t.2.1.1, t.2.2) ∈ cert }
  let stepRel : St → St → Prop := fun s s' ↦
    match s.1.2.1.1 with
    | .or q₁ q₂ => s'.1.1 = s.1.1 ∧ (s'.1.2.1.1 = q₁ ∨ s'.1.2.1.1 = q₂) ∧ s'.1.2.2 = s.1.2.2
    | .and q₁ q₂ => s'.1.1 = s.1.1 ∧ (s'.1.2.1.1 = q₁ ∨ s'.1.2.1.1 = q₂) ∧ s'.1.2.2 = s.1.2.2
    | .next q₁ => s'.1.1 = s.1.1 + 1 ∧ s'.1.2.1.1 = q₁ ∧ s'.1.2.2 = s.1.2.2
    | .fp .mu X body =>
      s'.1.1 = s.1.1 ∧ s'.1.2.1.1 = body ∧ s'.1.2.2 = setNat s.1.2.2 X N
    | .fp .nu _ body =>
      s'.1.1 = s.1.1 ∧ s'.1.2.1.1 = body ∧ s'.1.2.2 = s.1.2.2
    | .var X =>
      s'.1.1 = s.1.1 ∧ s'.1.2.1.1 = (binderBody hwn₀ X).1 ∧
        match binderOp hwn₀ X with
        | .nu => s'.1.2.2 = s.1.2.2
        | .mu => 0 < (s.1.2.2[X]?.getD 0) ∧
            s'.1.2.2 = setNat s.1.2.2 X ((s.1.2.2[X]?.getD 0) - 1)
    | _ => False
  let mkSt : ∀ (i : ℕ) (q : Subf φ₀) (cs : List ℕ),
      ((w.extract i (i + D)).map Encodable.encode, Encodable.encode q.1, cs) ∈ cert → St :=
    fun i q cs hm ↦
      let hwf_e := hcert_wf _ hm
      ⟨(i, q, cs), hwf_e.1, fun v hv ↦ hwf_e.2 v hv, hm⟩
  let B : BddStrat w hwn₀ false N :=
    { St := St
      pos := fun s ↦ s.1.1
      subf := fun s ↦ s.1.2.1
      edges := {p | stepRel p.1 p.2}
      no_bot := fun s _ hbot ↦ by
        have hs := hstep_at s.1.1 s.1.2.1 s.1.2.2 s.2.2.2
        rw [hbot, encode_nnf_bot] at hs
        simp [checkStep] at hs
      no_top := fun _ h ↦ by cases h
      atom_ok := fun s a ha ↦ by
        have hs := hstep_at s.1.1 s.1.2.1 s.1.2.2 s.2.2.2
        rw [ha, encode_nnf_atom] at hs
        simp only [checkStep, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte,
          show 2 + Nat.pair 0 (Encodable.encode a) ≠ 1 by omega,
          Nat.add_sub_cancel_left, Nat.unpair_pair, decide_eq_true_eq] at hs
        exact Encodable.encode_injective hs
      natom_ok := fun s a ha ↦ by
        have hs := hstep_at s.1.1 s.1.2.1 s.1.2.2 s.2.2.2
        rw [ha, encode_nnf_natom] at hs
        simp only [checkStep, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte,
          show 2 + Nat.pair 1 (Encodable.encode a) ≠ 1 by omega,
          Nat.add_sub_cancel_left, Nat.unpair_pair, Nat.one_ne_zero,
          Bool.not_eq_true', decide_eq_false_iff_not] at hs
        exact fun h ↦ hs (congrArg Encodable.encode h)
      or_step := fun s q₁ q₂ hor ↦ by
        have hs := hstep_at s.1.1 s.1.2.1 s.1.2.2 s.2.2.2
        rw [hor, encode_nnf_or] at hs
        simp only [checkStep, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte,
          show 2 + Nat.pair 2 (Nat.pair (Encodable.encode q₁) (Encodable.encode q₂)) ≠ 1 by omega,
          Nat.add_sub_cancel_left, Nat.unpair_pair, Nat.reduceEqDiff,
          Bool.or_eq_true, memCert_eq_true_iff] at hs
        have hq₁ : q₁ ∈ φ₀.subformulas :=
          NNF.subformulas_trans (hor ▸ NNF.mem_subformulas_or_left) s.1.2.1.2
        have hq₂ : q₂ ∈ φ₀.subformulas :=
          NNF.subformulas_trans (hor ▸ NNF.mem_subformulas_or_right) s.1.2.1.2
        rcases hs with h1 | h2
        · exact ⟨mkSt s.1.1 ⟨q₁, hq₁⟩ s.1.2.2 h1, by simp [stepRel, hor, mkSt], rfl, Or.inl rfl⟩
        · exact ⟨mkSt s.1.1 ⟨q₂, hq₂⟩ s.1.2.2 h2, by simp [stepRel, hor, mkSt], rfl, Or.inr rfl⟩
      and_step := fun s q₁ q₂ hand ↦ by
        have hs := hstep_at s.1.1 s.1.2.1 s.1.2.2 s.2.2.2
        rw [hand, encode_nnf_and] at hs
        simp only [checkStep, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte,
          show 2 + Nat.pair 3 (Nat.pair (Encodable.encode q₁) (Encodable.encode q₂)) ≠ 1 by omega,
          Nat.add_sub_cancel_left, Nat.unpair_pair, Nat.reduceEqDiff,
          Bool.and_eq_true, memCert_eq_true_iff] at hs
        have hq₁ : q₁ ∈ φ₀.subformulas :=
          NNF.subformulas_trans (hand ▸ NNF.mem_subformulas_and_left) s.1.2.1.2
        have hq₂ : q₂ ∈ φ₀.subformulas :=
          NNF.subformulas_trans (hand ▸ NNF.mem_subformulas_and_right) s.1.2.1.2
        exact ⟨⟨mkSt s.1.1 ⟨q₁, hq₁⟩ s.1.2.2 hs.1, by simp [stepRel, hand, mkSt], rfl, rfl⟩,
          ⟨mkSt s.1.1 ⟨q₂, hq₂⟩ s.1.2.2 hs.2, by simp [stepRel, hand, mkSt], rfl, rfl⟩⟩
      next_step := fun s q₁ hnext ↦ by
        have hs := hstep_at s.1.1 s.1.2.1 s.1.2.2 s.2.2.2
        rw [hnext, encode_nnf_next] at hs
        simp only [checkStep, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte,
          show 2 + Nat.pair 4 (Encodable.encode q₁) ≠ 1 by omega,
          Nat.add_sub_cancel_left, Nat.unpair_pair, Nat.reduceEqDiff,
          memCert_eq_true_iff] at hs
        have hq₁ : q₁ ∈ φ₀.subformulas :=
          NNF.subformulas_trans (hnext ▸ NNF.mem_subformulas_next) s.1.2.1.2
        exact ⟨mkSt (s.1.1 + 1) ⟨q₁, hq₁⟩ s.1.2.2 hs, by simp [stepRel, hnext, mkSt], rfl, rfl⟩
      fp_step := fun s σ X body hfp ↦ by
        have hs := hstep_at s.1.1 s.1.2.1 s.1.2.2 s.2.2.2
        have hbody : body ∈ φ₀.subformulas :=
          NNF.subformulas_trans (hfp ▸ NNF.mem_subformulas_fp) s.1.2.1.2
        cases σ with
        | mu =>
          rw [hfp, encode_nnf_fp_mu] at hs
          simp only [checkStep, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte,
            show 2 + Nat.pair 6 (Nat.pair X (Encodable.encode body)) ≠ 1 by omega,
            Nat.add_sub_cancel_left, Nat.unpair_pair, Nat.reduceEqDiff,
            memCert_eq_true_iff] at hs
          exact ⟨mkSt s.1.1 ⟨body, hbody⟩ (setNat s.1.2.2 X N) hs,
            by simp [stepRel, hfp, mkSt], rfl, rfl⟩
        | nu =>
          rw [hfp, encode_nnf_fp_nu] at hs
          simp only [checkStep, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte,
            show 2 + Nat.pair 7 (Nat.pair X (Encodable.encode body)) ≠ 1 by omega,
            Nat.add_sub_cancel_left, Nat.unpair_pair, Nat.reduceEqDiff,
            memCert_eq_true_iff] at hs
          exact ⟨mkSt s.1.1 ⟨body, hbody⟩ s.1.2.2 hs,
            by simp [stepRel, hfp, mkSt], rfl, rfl⟩
      var_step := fun s X hvar ↦ by
        have hX : X < k := NNF.var_lt_of_mem_subformulas hwn₀ (hvar ▸ s.1.2.1.2)
        have hs := hstep_at s.1.1 s.1.2.1 s.1.2.2 s.2.2.2
        rw [hvar, encode_nnf_var] at hs
        simp only [checkStep, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte,
          show 2 + Nat.pair 5 X ≠ 1 by omega, Nat.add_sub_cancel_left, Nat.unpair_pair,
          Nat.reduceEqDiff] at hs
        rw [checkVarBinder_eq_true_iff hwn₀ cert _ hX] at hs
        cases hop : binderOp hwn₀ X with
        | nu =>
          rw [hop] at hs
          exact ⟨mkSt s.1.1 (binderBody hwn₀ X) s.1.2.2 hs,
            by simp [stepRel, hvar, hop, mkSt], rfl, rfl⟩
        | mu =>
          rw [hop] at hs
          exact ⟨mkSt s.1.1 (binderBody hwn₀ X) (setNat s.1.2.2 X ((s.1.2.2[X]?.getD 0) - 1)) hs.2,
            by simp [stepRel, hvar, hop, hs.1, mkSt], rfl, rfl⟩
      bdd_visits := fun d hd hodd m γ hγ_step hγ_prio S hS ↦ by
        have hd_odd : d % 2 = 1 := by simp at hodd; omega
        let X : ℕ := d / 2
        have hd_eq : d = 2 * X + 1 := by omega
        have hX_lt : X < k := by omega
        have hS_var : ∀ t ∈ S, (γ t).1.2.1.1 = .var X ∧ binderOp hwn₀ X = .mu := by
          intro t ht
          have hp_eq : (subfPrio hwn₀ (γ t).1.2.1).1 = 2 * X + 1 := hd_eq ▸ hS t ht
          cases hq : (γ t).1.2.1.1 with
          | var Y =>
            have hY_lt : Y < k := NNF.var_lt_of_mem_subformulas hwn₀ (hq ▸ (γ t).1.2.1.2)
            cases hopY : binderOp hwn₀ Y with
            | mu =>
              have := subfPrio_var_mu hwn₀ hq hY_lt hopY
              have hYX : Y = X := by omega
              subst hYX; exact ⟨rfl, hopY⟩
            | nu =>
              have := subfPrio_var_nu hwn₀ hq hY_lt hopY
              omega
          | bot | top | atom _ | natom _ | or _ _ | and _ _ | next _ | fp _ _ _ =>
            have := subfPrio_nonvar hwn₀ (fun Z h ↦ by rw [hq] at h; cases h)
            omega
        by_cases hS_empty : S = ∅
        · subst hS_empty; simp
        obtain ⟨t₀, ht₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
        have hopX : binderOp hwn₀ X = .mu := (hS_var t₀ ht₀).2
        have hfp_mem : .fp .mu X (binderBody hwn₀ X).1 ∈ φ₀.subformulas :=
          hopX ▸ binder_fp_mem hwn₀ hX_lt
        obtain ⟨sc', lo', hi', hsc', _, _, hwn_fp⟩ :=
          NNF.mem_subformulas_wellNamed (fun _ hy ↦ False.elim hy) hwn₀ hfp_mem
        obtain ⟨hXlo, _, hwn_body⟩ := NNF.wellNamed_fp_iff.mp hwn_fp
        subst hXlo
        let body := (binderBody hwn₀ X).1
        let cVal : Fin (m + 1) → ℕ := fun t ↦ ((γ t).1.2.2[X]?.getD 0)
        have hstep_body : ∀ (i : Fin m),
            (γ i.castSucc).1.2.1.1 ∈ body.subformulas →
            (γ i.succ).1.2.1.1 ∈ body.subformulas ∧
            ((γ i.castSucc).1.2.1.1 = .var X →
              0 < cVal i.castSucc ∧ cVal i.succ = cVal i.castSucc - 1) ∧
            ((γ i.castSucc).1.2.1.1 ≠ .var X → cVal i.succ = cVal i.castSucc) := by
          intro i hmem_b
          have hst : stepRel (γ i.castSucc) (γ i.succ) := hγ_step i
          dsimp only [stepRel] at hst
          cases hq : (γ i.castSucc).1.2.1.1 with
          | bot | top | atom _ | natom _ => rw [hq] at hst; exact False.elim hst
          | or q₁ q₂ =>
            rw [hq] at hst
            obtain ⟨_, hsub, hcs⟩ := hst
            refine ⟨?_, (fun h ↦ by cases h), fun _ ↦ by simp [cVal, hcs]⟩
            rcases hsub with h1 | h2
            · exact NNF.subformulas_trans (h1 ▸ NNF.mem_subformulas_or_left) (hq ▸ hmem_b)
            · exact NNF.subformulas_trans (h2 ▸ NNF.mem_subformulas_or_right) (hq ▸ hmem_b)
          | and q₁ q₂ =>
            rw [hq] at hst
            obtain ⟨_, hsub, hcs⟩ := hst
            refine ⟨?_, (fun h ↦ by cases h), fun _ ↦ by simp [cVal, hcs]⟩
            rcases hsub with h1 | h2
            · exact NNF.subformulas_trans (h1 ▸ NNF.mem_subformulas_and_left) (hq ▸ hmem_b)
            · exact NNF.subformulas_trans (h2 ▸ NNF.mem_subformulas_and_right) (hq ▸ hmem_b)
          | next q₁ =>
            rw [hq] at hst
            obtain ⟨_, hsub, hcs⟩ := hst
            exact ⟨NNF.subformulas_trans (hsub ▸ NNF.mem_subformulas_next) (hq ▸ hmem_b),
              (fun h ↦ by cases h), fun _ ↦ by simp [cVal, hcs]⟩
          | fp σ Y ψ₁ =>
            rw [hq] at hst
            have hsc_ins : ∀ Z ∈ insert X sc', Z < X + 1 := by
              rintro Z (rfl | hZ)
              · exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt (hsc' Z hZ)
            have hYge : X + 1 ≤ Y :=
              (NNF.fp_mem_subformulas_range hsc_ins hwn_body (hq ▸ hmem_b)).1
            have hYne : X ≠ Y := by omega
            cases σ with
            | mu =>
              obtain ⟨_, hsub, hcs⟩ := hst
              refine ⟨NNF.subformulas_trans (hsub ▸ NNF.mem_subformulas_fp) (hq ▸ hmem_b),
                (fun h ↦ by cases h), fun _ ↦ ?_⟩
              simp only [cVal, hcs]
              exact setNat_getElem?_getD_ne _ hYne N
            | nu =>
              obtain ⟨_, hsub, hcs⟩ := hst
              exact ⟨NNF.subformulas_trans (hsub ▸ NNF.mem_subformulas_fp) (hq ▸ hmem_b),
                (fun h ↦ by cases h), fun _ ↦ by simp [cVal, hcs]⟩
          | var Z =>
            rw [hq] at hst
            obtain ⟨_, hsub, hcs⟩ := hst
            by_cases hZeq : Z = X
            · subst hZeq
              rw [hopX] at hcs
              refine ⟨hsub ▸ NNF.self_mem_subformulas body, fun _ ↦ ⟨hcs.1, ?_⟩,
                fun h ↦ False.elim (h rfl)⟩
              simp only [cVal, hcs.2]
              exact setNat_getElem?_getD_eq _ ((γ i.castSucc).2.1.symm ▸ hX_lt) _
            · have hZ_lt : Z < k :=
                NNF.var_lt_of_mem_subformulas hwn₀ (hq ▸ (γ i.castSucc).1.2.1.2)
              have hZgt : X < Z := by
                by_contra hle
                have hp_ge := hγ_prio i.castSucc
                cases hopZ : binderOp hwn₀ Z with
                | mu => have := subfPrio_var_mu hwn₀ hq hZ_lt hopZ; omega
                | nu => have := subfPrio_var_nu hwn₀ hq hZ_lt hopZ; omega
              have hZnot : Z ∉ insert X sc' := by
                rintro (rfl | hscZ)
                · omega
                · have := hsc' Z hscZ; omega
              obtain ⟨σ', ψ', hfpZ⟩ :=
                var_mem_subformulas_binder_mem hwn_body (hq ▸ hmem_b) hZnot
              have hfpZ₀ : .fp σ' Z ψ' ∈ φ₀.subformulas :=
                NNF.subformulas_trans hfpZ (NNF.subformulas_trans NNF.mem_subformulas_fp hfp_mem)
              obtain ⟨_, _, hbeZ⟩ := binder_eq_of_mem hwn₀ hfpZ₀
              have hbodyZ_mem : (binderBody hwn₀ Z).1 ∈ body.subformulas :=
                NNF.subformulas_trans (hbeZ ▸ NNF.mem_subformulas_fp) hfpZ
              refine ⟨hsub ▸ hbodyZ_mem, fun h ↦ False.elim (hZeq (NNF.var.inj h)), fun _ ↦ ?_⟩
              cases hopZ : binderOp hwn₀ Z with
              | nu => rw [hopZ] at hcs; simp [cVal, hcs]
              | mu =>
                rw [hopZ] at hcs
                simp only [cVal, hcs.2]
                exact setNat_getElem?_getD_ne _ (Ne.symm hZeq) _
        have hstrict : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ < t₂ → cVal t₂ < cVal t₁ := by
          intro t₁ ht₁ t₂ ht₂ hlt
          have hvar1 : (γ t₁).1.2.1.1 = .var X := (hS_var t₁ ht₁).1
          have ht1_lt : t₁.1 < m := lt_of_lt_of_le hlt (Nat.le_of_lt_succ t₂.2)
          let i₁ : Fin m := ⟨t₁.1, ht1_lt⟩
          have hst1 : stepRel (γ i₁.castSucc) (γ i₁.succ) := hγ_step i₁
          have hi1_eq : i₁.castSucc = t₁ := Fin.ext rfl
          rw [hi1_eq] at hst1
          simp only [stepRel, hvar1, hopX] at hst1
          obtain ⟨_, hsub1, hpos1, hcs1⟩ := hst1
          have hc1 : cVal i₁.succ = cVal t₁ - 1 := by
            simp only [cVal, hcs1]
            exact setNat_getElem?_getD_eq _ ((γ t₁).2.1.symm ▸ hX_lt) _
          have hwalk : ∀ r : ℕ, (hr : t₁.1 + 1 + r ≤ m) →
              (γ ⟨t₁.1 + 1 + r, by omega⟩).1.2.1.1 ∈ body.subformulas ∧
              cVal ⟨t₁.1 + 1 + r, by omega⟩ ≤ cVal i₁.succ := by
            intro r
            induction r with
            | zero =>
              intro _
              have heq : (⟨t₁.1 + 1 + 0, by omega⟩ : Fin (m + 1)) = i₁.succ :=
                Fin.ext (by simp [i₁])
              rw [heq]
              exact ⟨hsub1 ▸ NNF.self_mem_subformulas body, le_rfl⟩
            | succ r ihr =>
              intro hr
              obtain ⟨hmem_r, hle_r⟩ := ihr (by omega)
              let j : Fin m := ⟨t₁.1 + 1 + r, by omega⟩
              have hj_cast : j.castSucc = ⟨t₁.1 + 1 + r, by omega⟩ := Fin.ext rfl
              have hj_succ : j.succ = ⟨t₁.1 + 1 + (r + 1), by omega⟩ :=
                Fin.ext (by simp [j]; omega)
              obtain ⟨hmem_s, hdec_s, hkeep_s⟩ := hstep_body j (hj_cast ▸ hmem_r)
              rw [hj_succ] at hmem_s hdec_s hkeep_s
              rw [hj_cast] at hdec_s hkeep_s
              refine ⟨hmem_s, ?_⟩
              by_cases hv : (γ ⟨t₁.1 + 1 + r, by omega⟩).1.2.1.1 = .var X
              · have := (hdec_s hv).2; omega
              · have := hkeep_s hv; omega
          have hr_eq : (⟨t₁.1 + 1 + (t₂.1 - (t₁.1 + 1)), by omega⟩ : Fin (m + 1)) = t₂ :=
            Fin.ext (by change t₁.1 + 1 + (t₂.1 - (t₁.1 + 1)) = t₂.1; omega)
          have hle2 := (hwalk (t₂.1 - (t₁.1 + 1)) (by omega)).2
          rw [hr_eq] at hle2
          change 0 < cVal t₁ at hpos1
          omega
        have hmaps : ∀ t ∈ S, cVal t ∈ Finset.Icc 1 N := by
          intro t ht
          rw [Finset.mem_Icc]
          have hvar := (hS_var t ht).1
          have hst := hstep_at (γ t).1.1 (γ t).1.2.1 (γ t).1.2.2 (γ t).2.2.2
          rw [hvar, encode_nnf_var] at hst
          simp only [checkStep, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte,
            show 2 + Nat.pair 5 X ≠ 1 by omega, Nat.add_sub_cancel_left, Nat.unpair_pair,
            Nat.reduceEqDiff] at hst
          rw [checkVarBinder_eq_true_iff hwn₀ cert _ hX_lt, hopX] at hst
          have hlt_len : X < (γ t).1.2.2.length := (γ t).2.1.symm ▸ hX_lt
          have hleN : cVal t ≤ N := by
            simp only [cVal, List.getElem?_eq_getElem hlt_len, Option.getD_some]
            exact (γ t).2.2.1 _ (List.getElem_mem hlt_len)
          exact ⟨hst.1, hleN⟩
        have hinj : Set.InjOn cVal S := by
          intro t₁ ht₁ t₂ ht₂ heq
          rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
          · exact False.elim (ne_of_lt (hstrict t₁ ht₁ t₂ ht₂ hlt) heq.symm)
          · rfl
          · exact False.elim (ne_of_lt (hstrict t₂ ht₂ t₁ ht₁ hgt) heq)
        simpa using Finset.card_le_card_of_injOn cVal hmaps hinj }
  have hinit' : ((w.extract 0 (0 + D)).map Encodable.encode, Encodable.encode φ₀,
      replicateZero k) ∈ cert := by
    simpa [wTakeCodes_eq] using hinit
  let s₀ : B.St := mkSt 0 ⟨φ₀, NNF.self_mem_subformulas φ₀⟩ (replicateZero k) hinit'
  have hpos0 : B.pos s₀ = 0 := rfl
  have hsub0 : (B.subf s₀).1 = φ₀ := rfl
  have h0_nnf : 0 ∈ NNF.semClosed w φ₀ := hpos0 ▸ (B.eval₀ (le_refl (N + 1)) hsub0).1
  rw [← Formula.toNNF_sem w hwf hcl]
  change 0 ∈ NNF.semClosed w ψ
  rw [← NNF.sem_renameUnique w hψ_cl]
  exact h0_nnf

/-! ### Semantic Completeness Interface for `checkCert` -/

theorem checkCert_of_spec [Encodable α] {w : ωSequence α} (hw : IsAlmostPeriodic w)
    (allA : List α) (hallA : ∀ a : α, a ∈ allA)
    {φ : Formula α ℕ} (hcl : φ.IsClosed)
    {D N : ℕ} {cert : List (List ℕ × ℕ × List ℕ)}
    (hD : 1 ≤ D)
    (hinit : ((w.extract 0 D).map Encodable.encode,
      Encodable.encode φ.toNNF.renameUnique, replicateZero φ.toNNF.binderCount) ∈ cert)
    (hwf_cert : ∀ e ∈ cert, e.2.2.length = φ.toNNF.binderCount ∧ ∀ v ∈ e.2.2, v ≤ N)
    (hstep : ∀ (i : ℕ) (e : List ℕ × ℕ × List ℕ), e ∈ cert →
      e.1 = (w.extract i (i + D)).map Encodable.encode →
      ∃ (q : Subf φ.toNNF.renameUnique),
        e.2.1 = Encodable.encode q.1 ∧
        match q.1 with
        | .bot => False
        | .top => True
        | .atom a => w i = a
        | .natom a => w i ≠ a
        | .or q₁ q₂ =>
          (e.1, Encodable.encode q₁, e.2.2) ∈ cert ∨ (e.1, Encodable.encode q₂, e.2.2) ∈ cert
        | .and q₁ q₂ =>
          (e.1, Encodable.encode q₁, e.2.2) ∈ cert ∧ (e.1, Encodable.encode q₂, e.2.2) ∈ cert
        | .next q₁ =>
          ((w.extract (i + 1) (i + 1 + D)).map Encodable.encode, Encodable.encode q₁, e.2.2) ∈ cert
        | .fp .mu X body =>
          (e.1, Encodable.encode body, setNat e.2.2 X N) ∈ cert
        | .fp .nu _ body =>
          (e.1, Encodable.encode body, e.2.2) ∈ cert
        | .var X =>
          let hwn₀ := NNF.renameUnique_wellNamed (Formula.toNNF_isClosed hcl)
          match binderOp hwn₀ X with
          | .nu => (e.1, Encodable.encode (binderBody hwn₀ X).1, e.2.2) ∈ cert
          | .mu => 0 < (e.2.2[X]?.getD 0) ∧
              (e.1, Encodable.encode (binderBody hwn₀ X).1,
                setNat e.2.2 X ((e.2.2[X]?.getD 0) - 1)) ∈ cert) :
    checkCert w allA φ (Encodable.encode (D, N, cert)) = true := by
  let ψ := φ.toNNF
  let φ₀ := ψ.renameUnique
  let k := ψ.binderCount
  have hwn₀ : NNF.WellNamed ∅ 0 k φ₀ := NNF.renameUnique_wellNamed (Formula.toNNF_isClosed hcl)
  unfold checkCert
  rw [Denumerable.ofNat_encode]
  change checkCertCore (wTakeCodes w D) (factorsOfLenCodes w allA (D + 1))
    (nnfRenameUniqueCode (Encodable.encode ψ)) (nnfBinderCountCode (Encodable.encode ψ))
    (nnfSubformulasCode (nnfRenameUniqueCode (Encodable.encode ψ))) D N cert = true
  rw [nnfRenameUniqueCode_encode ψ, nnfBinderCountCode_encode ψ, nnfSubformulasCode_encode φ₀]
  simp only [checkCertCore, checkCertWf, checkCertRows, Bool.and_eq_true, decide_eq_true_eq,
    memCert_eq_true_iff, List.all_eq_true]
  refine ⟨⟨⟨hD, by simpa [wTakeCodes_eq] using hinit⟩, hwf_cert⟩, ?_⟩
  intro uExtC huExtC
  obtain ⟨uExt, huExt_mem, rfl⟩ := List.mem_map.mp huExtC
  obtain ⟨huExt_len, huExt_fac⟩ := (mem_factorsOfLen_iff hw allA hallA (D + 1) uExt).mp huExt_mem
  obtain ⟨i, hi_eq⟩ := mem_factors_iff.mp huExt_fac
  have huExt_eq : uExt = w.extract i (i + (D + 1)) := by rw [← hi_eq, huExt_len]
  obtain ⟨htake, htail, hhead⟩ := extract_take_tail_head w i D
  simp only [checkCertRow, List.all_eq_true, huExt_eq, htake, htail, hhead]
  intro e he
  split_ifs with he1
  · obtain ⟨⟨q0, hq0⟩, hq_enc, hspec⟩ := hstep i e he he1
    rw [hq_enc]
    cases q0 with
    | bot => exact False.elim hspec
    | top => simp [checkStep, encode_nnf_top]
    | atom a =>
      simp only [checkStep, encode_nnf_atom, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and,
        ↓reduceIte, show 2 + Nat.pair 0 (Encodable.encode a) ≠ 1 by omega,
        Nat.add_sub_cancel_left, Nat.unpair_pair, decide_eq_true_eq]
      exact congrArg Encodable.encode hspec
    | natom a =>
      simp only [checkStep, encode_nnf_natom, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and,
        ↓reduceIte, show 2 + Nat.pair 1 (Encodable.encode a) ≠ 1 by omega,
        Nat.add_sub_cancel_left, Nat.unpair_pair, Nat.one_ne_zero,
        Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun h ↦ hspec (Encodable.encode_injective h)
    | or q₁ q₂ =>
      simp only [checkStep, encode_nnf_or, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and,
        ↓reduceIte,
        show 2 + Nat.pair 2 (Nat.pair (Encodable.encode q₁) (Encodable.encode q₂)) ≠ 1 by omega,
        Nat.add_sub_cancel_left, Nat.unpair_pair, Nat.reduceEqDiff,
        Bool.or_eq_true, memCert_eq_true_iff]
      simpa [he1] using hspec
    | and q₁ q₂ =>
      simp only [checkStep, encode_nnf_and, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and,
        ↓reduceIte,
        show 2 + Nat.pair 3 (Nat.pair (Encodable.encode q₁) (Encodable.encode q₂)) ≠ 1 by omega,
        Nat.add_sub_cancel_left, Nat.unpair_pair, Nat.reduceEqDiff,
        Bool.and_eq_true, memCert_eq_true_iff]
      simpa [he1] using hspec
    | next q₁ =>
      simp only [checkStep, encode_nnf_next, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and,
        ↓reduceIte, show 2 + Nat.pair 4 (Encodable.encode q₁) ≠ 1 by omega,
        Nat.add_sub_cancel_left, Nat.unpair_pair, Nat.reduceEqDiff, memCert_eq_true_iff]
      exact hspec
    | fp σ X body =>
      cases σ with
      | mu =>
        simp only [checkStep, encode_nnf_fp_mu, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and,
          ↓reduceIte, show 2 + Nat.pair 6 (Nat.pair X (Encodable.encode body)) ≠ 1 by omega,
          Nat.add_sub_cancel_left, Nat.unpair_pair, Nat.reduceEqDiff, memCert_eq_true_iff]
        simpa [he1] using hspec
      | nu =>
        simp only [checkStep, encode_nnf_fp_nu, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and,
          ↓reduceIte, show 2 + Nat.pair 7 (Nat.pair X (Encodable.encode body)) ≠ 1 by omega,
          Nat.add_sub_cancel_left, Nat.unpair_pair, Nat.reduceEqDiff, memCert_eq_true_iff]
        simpa [he1] using hspec
    | var X =>
      have hX : X < k := NNF.var_lt_of_mem_subformulas hwn₀ hq0
      simp only [checkStep, encode_nnf_var, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and,
        ↓reduceIte, show 2 + Nat.pair 5 X ≠ 1 by omega, Nat.add_sub_cancel_left,
        Nat.unpair_pair, Nat.reduceEqDiff]
      rw [checkVarBinder_eq_true_iff hwn₀ cert _ hX]
      cases hop : binderOp hwn₀ X <;> simpa [he1, hop] using hspec
  · rfl

end Papers.arxiv_2607_08181
