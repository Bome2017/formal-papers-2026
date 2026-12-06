module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julie Cailler, Noé Delorme, Simon Perdrix,
   Sophie Tourret, "Towards Term-based Verification of Diagrammatic Equivalence",
   arXiv:2602.11035, https://arxiv.org/abs/2602.11035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2602_11035.Preprocessing

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases

/-!
# Permutations, Interpretation, Canonical Forms, and Canonizing Map `CF`

This module formalizes Section 4.1 (`main.tex:621-699`) of
*Towards Term-based Verification of Diagrammatic Equivalence* (`arXiv:2602.11035`).

## Main definitions

* `PermObj`, `permDirectSum`, and `permSwap`: the collection `Perm = ⋃_{n ∈ ℕ} Perm(n)` of finite
  permutations represented via Mathlib's `Equiv.Perm (Fin n)` (`main.tex:628-636`).
* `interp` and `interpPerm`: the interpretation `⟦·⟧ : ⟨Σ₀⟩ → Perm` (Definition 3,
  `main.tex:638-646`, using the consistent convention `⟦σ_{n,m}⟧ = (m+1, ..., m+n, 1, ..., m)`).
* `literalInterp`: the verbatim formula from `main.tex:642` (`(n+1, ..., n+m, 1, ..., n)`), paired
  with compiling counterexamples showing it contradicts `eq:naturality`, `main.tex:648`,
  `lem:cfcfterm`, and `lem:cfispreserved`.
* `toboggan`, `RawTerm.IsCanonicalForm`, and `Term.IsCanonicalForm`: toboggans `τ_d := σ_{d-1,1}`
  and canonical forms `⟨Σ₀⟩^cf` (Definition 4, `def:cf`, `main.tex:648-660`).
* `permRestrictOne`, `cfRep`, and `cf`: the canonizing map `CF : Perm → ⟨Σ₀⟩^cf` (Definition 5,
  `main.tex:669-681`).

## Main results

* `cf_isCanonicalForm`: `CF(π) ∈ ⟨Σ₀⟩^cf` for every permutation `π ∈ Perm`.
* `cf_interp_of_isCanonicalForm`: Lemma 4 (`lem:cfcfterm`, `main.tex:685-698`),
  `CF(⟦t⟧) = t` for every `t ∈ ⟨Σ₀⟩^cf`.
* `literalInterp_not_naturality`, `literalInterp_toboggan3_ne`,
  `literalInterp_cf_counterexample`, `literalInterp_r14_counterexample`: counterexamples showing
  that the verbatim formula at `main.tex:642` contradicts `eq:naturality`, `main.tex:648`,
  Lemma 4, and rule `(R14)`.
* `example2_cf`: verification of Example 2 (`ex:examplecf`, `main.tex:662-667`).
-/

public section

namespace Papers.arxiv_2602_11035

/-! ### Permutations `Perm` and operations (`main.tex:628-636`) -/

/-- Every well-formed raw term over `Σ₀` has equal domain and codomain (`main.tex:623`). -/
theorem sym_dom_eq_cod {t : RawTerm symSignature.Gen} (hwf : t.WellFormed symSignature) :
    t.dom symSignature = t.cod symSignature := by
  induction t with
  | id _ => rfl
  | gen _ => rfl
  | seq u v ihu ihv =>
    rcases hwf with ⟨hu, hv, huv⟩
    exact (ihu hu).trans (huv.trans (ihv hv))
  | par u v ihu ihv =>
    simp [ihu hwf.1, ihv hwf.2]

/-- Every well-formed term in `⟨Σ₀⟩` has `t.dom = t.cod` (`main.tex:623`). -/
theorem Term.sym_dom_eq_cod (t : Term symSignature) : t.dom = t.cod :=
  Papers.arxiv_2602_11035.sym_dom_eq_cod t.wf

/-- The collection `Perm = ⋃_{n ∈ ℕ} Perm(n)` of all finite permutations (`main.tex:636`). -/
abbrev PermObj : Type :=
  Σ n : ℕ, Equiv.Perm (Fin n)

/-- Parallel direct sum `π₁ ⊕ π₂ ∈ Perm(n + m)` of two permutations (`main.tex:630-634`). -/
def permDirectSum {n m : ℕ} (π₁ : Equiv.Perm (Fin n)) (π₂ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (n + m)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr π₁ π₂)

/-- Block-swap permutation `σ_{n,m}` sending the top `n` wires `0..n-1` to `m..m+n-1` and the
bottom `m` wires `n..n+m-1` to `0..m-1` (1-indexed `(m+1, ..., m+n, 1, ..., m)`). -/
def permSwap (n m : ℕ) : Equiv.Perm (Fin (n + m)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin n) (Fin m))).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm m n)))

theorem permDirectSum_val {n m : ℕ} (π₁ : Equiv.Perm (Fin n)) (π₂ : Equiv.Perm (Fin m))
    (i : Fin (n + m)) :
    (permDirectSum π₁ π₂ i).val =
      if h : i.val < n then (π₁ ⟨i.val, h⟩).val
      else n + (π₂ ⟨i.val - n, by omega⟩).val := by
  unfold permDirectSum
  simp only [Equiv.permCongr_apply]
  split_ifs with h
  · have hsym : finSumFinEquiv.symm i = Sum.inl ⟨i.val, h⟩ := by
      have h0 := finSumFinEquiv_symm_apply_castAdd (n := m) ⟨i.val, h⟩
      rwa [show Fin.castAdd m ⟨i.val, h⟩ = i from by ext; rfl] at h0
    rw [hsym]
    simp [finSumFinEquiv_apply_left]
  · have hsym : finSumFinEquiv.symm i = Sum.inr ⟨i.val - n, by omega⟩ := by
      have h0 := finSumFinEquiv_symm_apply_natAdd (m := n) (⟨i.val - n, by omega⟩ : Fin m)
      rwa [show Fin.natAdd n (⟨i.val - n, by omega⟩ : Fin m) = i from by ext; simp; omega] at h0
    rw [hsym]
    simp [finSumFinEquiv_apply_right]

theorem permSwap_val (n m : ℕ) (i : Fin (n + m)) :
    (permSwap n m i).val = if i.val < n then m + i.val else i.val - n := by
  unfold permSwap
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  split_ifs with h
  · have hsym : finSumFinEquiv.symm i = Sum.inl ⟨i.val, h⟩ := by
      have h0 := finSumFinEquiv_symm_apply_castAdd (n := m) ⟨i.val, h⟩
      rwa [show Fin.castAdd m ⟨i.val, h⟩ = i from by ext; rfl] at h0
    rw [hsym]
    simp [finSumFinEquiv_apply_right]
  · have hsym : finSumFinEquiv.symm i = Sum.inr ⟨i.val - n, by omega⟩ := by
      have h0 := finSumFinEquiv_symm_apply_natAdd (m := n) (⟨i.val - n, by omega⟩ : Fin m)
      rwa [show Fin.natAdd n (⟨i.val - n, by omega⟩ : Fin m) = i from by ext; simp; omega] at h0
    rw [hsym]
    simp [finSumFinEquiv_apply_left]

/-- Equality criterion in `PermObj` when the sizes agree. -/
theorem permObj_eq_iff {n₁ n₂ : ℕ} {π₁ : Equiv.Perm (Fin n₁)} {π₂ : Equiv.Perm (Fin n₂)}
    (hn : n₁ = n₂) :
    (⟨n₁, π₁⟩ : PermObj) = ⟨n₂, π₂⟩ ↔
      ∀ i : Fin n₁, (π₁ i).val = (π₂ (finCongr hn i)).val := by
  subst hn
  constructor
  · intro h i
    cases h; rfl
  · intro h
    congr 1
    ext i
    exact h i

/-! ### Interpretation `⟦·⟧ : ⟨Σ₀⟩ → Perm` (Definition 3, `main.tex:638-646`) -/

/-- Sized permutation interpretation of a well-formed raw term in `⟨Σ₀⟩` (repaired convention
`⟦σ_{n,m}⟧ = (m+1, ..., m+n, 1, ..., m)`, consistent with `eq:naturality`, `main.tex:648, 650`,
and `(R14)`). -/
def interpPerm : (t : RawTerm symSignature.Gen) → t.WellFormed symSignature →
    Equiv.Perm (Fin (t.dom symSignature))
  | .id _, _ => 1
  | .gen g, _ => permSwap g.1 g.2
  | .seq u v, ⟨hu, hv, huv⟩ =>
    (finCongr (by rw [sym_dom_eq_cod hu, huv])).permCongr (interpPerm v hv) * interpPerm u hu
  | .par u v, ⟨hu, hv⟩ => permDirectSum (interpPerm u hu) (interpPerm v hv)

/-- The interpretation map `⟦·⟧ : ⟨Σ₀⟩ → Perm` (Definition 3, `main.tex:638-646`). -/
def interp (t : Term symSignature) : PermObj :=
  ⟨t.dom, interpPerm t.raw t.wf⟩

theorem interp_fst (t : Term symSignature) : (interp t).1 = t.dom := by rfl

/-- Direct `ℕ → ℕ` wire-tracing semantics of a raw term in `⟨Σ₀⟩`, agreeing with `interpPerm`
on every wire `i < t.dom symSignature`. -/
@[expose]
def evalWire : RawTerm symSignature.Gen → ℕ → ℕ
  | .id _, i => i
  | .gen g, i => if i < g.1 then g.2 + i else i - g.1
  | .seq u v, i => evalWire v (evalWire u i)
  | .par u v, i =>
    if i < u.dom symSignature then evalWire u i
    else u.dom symSignature + evalWire v (i - u.dom symSignature)

@[simp] theorem evalWire_id (n i : ℕ) : evalWire (.id n) i = i := rfl

theorem evalWire_gen (n m i : ℕ) :
    evalWire (.gen (n, m)) i = if i < n then m + i else i - n := rfl

@[simp] theorem evalWire_seq (u v : RawTerm symSignature.Gen) (i : ℕ) :
    evalWire (.seq u v) i = evalWire v (evalWire u i) := rfl

theorem evalWire_par (u v : RawTerm symSignature.Gen) (i : ℕ) :
    evalWire (.par u v) i =
      if i < u.dom symSignature then evalWire u i
      else u.dom symSignature + evalWire v (i - u.dom symSignature) := rfl

/-- `interpPerm` agrees pointwise on `Fin (t.dom symSignature)` with `evalWire`. -/
theorem interpPerm_val_eq_evalWire :
    ∀ (t : RawTerm symSignature.Gen) (hwf : t.WellFormed symSignature)
      (i : Fin (t.dom symSignature)),
      (interpPerm t hwf i).val = evalWire t i.val
  | .id _, _, _ => rfl
  | .gen g, _, i => permSwap_val g.1 g.2 i
  | .seq u v, ⟨hu, hv, huv⟩, i => by
    let i' : Fin (u.dom symSignature) := finCongr (RawTerm.dom_seq u v) i
    have hvu : v.dom symSignature = u.dom symSignature := huv.symm.trans (sym_dom_eq_cod hu).symm
    have hdef : (interpPerm (.seq u v) ⟨hu, hv, huv⟩ i).val =
        (((finCongr hvu).permCongr (interpPerm v hv) * interpPerm u hu) i').val := rfl
    rw [hdef]
    simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, finCongr_symm,
      finCongr_apply, Fin.val_cast]
    rw [interpPerm_val_eq_evalWire v hv, Fin.val_cast, interpPerm_val_eq_evalWire u hu]
    rfl
  | .par u v, ⟨hu, hv⟩, i => by
    let i' : Fin (u.dom symSignature + v.dom symSignature) := finCongr (RawTerm.dom_par u v) i
    have hi' : i'.val = i.val := rfl
    have hdef : (interpPerm (.par u v) ⟨hu, hv⟩ i).val =
        (permDirectSum (interpPerm u hu) (interpPerm v hv) i').val := rfl
    rw [hdef, permDirectSum_val]
    simp only [evalWire, ← hi']
    split_ifs with h
    · exact interpPerm_val_eq_evalWire u hu ⟨i'.val, h⟩
    · rw [interpPerm_val_eq_evalWire v hv]

/-- `interpPerm` on a `Term symSignature` agrees pointwise with `evalWire`. -/
theorem interpPerm_term_val (t : Term symSignature) (i : Fin t.dom) :
    (interpPerm t.raw t.wf i).val = evalWire t.raw i.val :=
  interpPerm_val_eq_evalWire t.raw t.wf i

/-- Helper to compare `interp t₁ = interp t₂` pointwise on indices once `t₁.dom = t₂.dom`. -/
theorem interp_eq_of_val {t₁ t₂ : Term symSignature} (hdom : t₁.dom = t₂.dom)
    (hval : ∀ i : Fin t₁.dom,
      (interpPerm t₁.raw t₁.wf i).val = (interpPerm t₂.raw t₂.wf (finCongr hdom i)).val) :
    interp t₁ = interp t₂ :=
  (permObj_eq_iff hdom).mpr hval

/-- Helper to compare `interp t₁ = interp t₂` via `evalWire` once `t₁.dom = t₂.dom`. -/
theorem interp_eq_of_evalWire {t₁ t₂ : Term symSignature} (hdom : t₁.dom = t₂.dom)
    (hval : ∀ i < t₁.dom, evalWire t₁.raw i = evalWire t₂.raw i) :
    interp t₁ = interp t₂ := by
  refine interp_eq_of_val hdom fun i ↦ ?_
  rw [interpPerm_term_val, interpPerm_term_val]
  simpa using hval i.val i.isLt

/-! ### Toboggans `τ_d` and canonical forms `⟨Σ₀⟩^cf` (Def. 4, `def:cf`, `main.tex:648-660`) -/

/-- The toboggan generator `τ_d := σ_{d-1, 1}` of size `d` (`main.tex:648`). -/
@[expose]
def toboggan (d : ℕ) : symSignature.Gen := (d - 1, 1)

/-- The toboggan term `τ_d := σ_{d-1, 1} : d → d` (for `d ≥ 1`). -/
@[expose]
def tobogganTerm (d : ℕ) : Term symSignature := symGen (d - 1) 1

/-- The toboggan layer `L^k_ℓ(τ_d)` (`main.tex:650`). -/
@[expose]
def tobogganLayer (k ℓ d : ℕ) : Term symSignature := layerTerm k ℓ (toboggan d)

theorem toboggan_eq (d : ℕ) : toboggan d = (d - 1, 1) := rfl

theorem tobogganTerm_eq_symGen (d : ℕ) : tobogganTerm d = symGen (d - 1) 1 := rfl

@[simp] theorem tobogganTerm_dom (d : ℕ) : (tobogganTerm d).dom = d - 1 + 1 := rfl

@[simp] theorem tobogganTerm_cod (d : ℕ) : (tobogganTerm d).cod = d - 1 + 1 := rfl

theorem tobogganLayer_eq (k ℓ d : ℕ) : tobogganLayer k ℓ d = layerTerm k ℓ (toboggan d) := rfl

theorem tobogganLayer_raw (k ℓ d : ℕ) :
    (tobogganLayer k ℓ d).raw = layerRaw k ℓ (toboggan d) := rfl

theorem toboggan_dom {d : ℕ} (hd : 1 ≤ d) : symSignature.dom (toboggan d) = d := by
  simp only [symSignature_dom, toboggan]; omega

theorem toboggan_cod {d : ℕ} (hd : 1 ≤ d) : symSignature.cod (toboggan d) = d := by
  simp only [symSignature_cod, toboggan]; omega

theorem tobogganLayer_dom {k ℓ d : ℕ} (hd : 1 ≤ d) :
    (tobogganLayer k ℓ d).dom = k + d + ℓ := by
  simp only [tobogganLayer, layerTerm_dom, toboggan_dom hd]

theorem tobogganLayer_cod {k ℓ d : ℕ} (hd : 1 ≤ d) :
    (tobogganLayer k ℓ d).cod = k + d + ℓ := by
  simp only [tobogganLayer, layerTerm_cod, toboggan_cod hd]

/-- Direct wire-tracing action of a toboggan layer `L^k_ℓ(τ_d)` (`main.tex:650`). -/
theorem evalWire_tobogganLayer {k ℓ d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    evalWire (layerRaw k ℓ (toboggan d)) i =
      if i < k then i
      else if i + 1 < k + d then i + 1
      else if i + 1 = k + d then k
      else i := by
  simp only [layerRaw_eq, evalWire, RawTerm.dom_id, RawTerm.dom_gen, toboggan_dom hd]
  simp only [toboggan]
  by_cases h1 : i < k
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i + 1 < k + d
    · have ha : i - k < d := by omega
      have hb : i - k < d - 1 := by omega
      simp [h2, ha, hb]; omega
    · by_cases h3 : i + 1 = k + d
      · have ha : i - k < d := by omega
        have hb : ¬ i - k < d - 1 := by omega
        simp [h3, ha, hb]; omega
      · have ha : ¬ i - k < d := by omega
        simp [h2, h3, ha]; omega

/-- Exact permutation action of a toboggan layer `L^k_ℓ(τ_d)` (`main.tex:650`):
wires `< k` and `≥ k + d` are fixed, wires `k .. k + d - 2` shift down by `1`, and wire
`k + d - 1` jumps up to `k`. -/
theorem interpPerm_tobogganLayer {k ℓ d : ℕ} (hd : 1 ≤ d)
    (hwf : (layerRaw k ℓ (toboggan d)).WellFormed symSignature)
    (i : Fin ((layerRaw k ℓ (toboggan d)).dom symSignature)) :
    (interpPerm (layerRaw k ℓ (toboggan d)) hwf i).val =
      if i.val < k then i.val
      else if i.val + 1 < k + d then i.val + 1
      else if i.val + 1 = k + d then k
      else i.val :=
  (interpPerm_val_eq_evalWire _ hwf i).trans (evalWire_tobogganLayer hd i.val)

/-- A non-empty right-nested sequence of toboggan layers in canonical form with leading upper
width `k` (Definition 4, `def:cf`, `main.tex:658-660`). -/
inductive RawTerm.IsCFLayers : ℕ → RawTerm symSignature.Gen → Prop
  | single (k ℓ d : ℕ) (hd : 2 ≤ d) :
      IsCFLayers k (layerRaw k ℓ (toboggan d))
  | cons (k ℓ d : ℕ) (hd : 2 ≤ d) {k₂ : ℕ} {rest : RawTerm symSignature.Gen}
      (hrest : IsCFLayers k₂ rest) (hlt : k < k₂) :
      IsCFLayers k (.seq (layerRaw k ℓ (toboggan d)) rest)

/-- Raw canonical-form predicate `⟨Σ₀⟩^cf` (Definition 4, `def:cf`, `main.tex:658-660`). -/
inductive RawTerm.IsCanonicalForm : RawTerm symSignature.Gen → Prop
  | id (n : ℕ) : IsCanonicalForm (.id n)
  | layers {k : ℕ} {t : RawTerm symSignature.Gen} : IsCFLayers k t → IsCanonicalForm t

/-- A well-formed term `t ∈ ⟨Σ₀⟩` is in canonical form (`t ∈ ⟨Σ₀⟩^cf`, Definition 4, `def:cf`,
`main.tex:658-660`). -/
def Term.IsCanonicalForm (t : Term symSignature) : Prop :=
  t.raw.IsCanonicalForm

/-- Characterization of `Term.IsCanonicalForm`. -/
theorem Term.isCanonicalForm_iff (t : Term symSignature) :
    t.IsCanonicalForm ↔ t.raw.IsCanonicalForm := by rfl

private theorem isCFLayers_to_isNFLayers {k : ℕ} {t : RawTerm symSignature.Gen}
    (h : t.IsCFLayers k) :
    ∃ d, 2 ≤ d ∧ t.IsNFLayers symSignature (k + d) := by
  induction h with
  | single k ℓ d hd =>
    refine ⟨d, hd, ?_⟩
    have hdom : symSignature.dom (toboggan d) = d := toboggan_dom (by omega)
    rw [← hdom]
    exact RawTerm.IsNFLayers.single (S := symSignature) k ℓ (toboggan d)
  | @cons k ℓ d hd k₂ rest hrest hlt ih =>
    rcases ih with ⟨d₂, hd₂, hnf₂⟩
    refine ⟨d, hd, ?_⟩
    have hdom : symSignature.dom (toboggan d) = d := toboggan_dom (by omega)
    have hlt' : k < k₂ + d₂ := by omega
    rw [← hdom]
    exact RawTerm.IsNFLayers.cons (S := symSignature) k ℓ (toboggan d) hnf₂ hlt'

/-- Every canonical form is in normal form (`⟨Σ₀⟩^cf ⊂ ⟨Σ₀⟩^nf`, `main.tex:683`). -/
theorem Term.IsCanonicalForm.isNormalForm {t : Term symSignature}
    (h : t.IsCanonicalForm) : t.IsNormalForm := by
  rw [Term.isCanonicalForm_iff] at h
  rw [Term.isNormalForm_iff]
  rcases t with ⟨raw, wf⟩
  dsimp only
  have hraw : raw.IsCanonicalForm := h
  clear wf h
  cases hraw with
  | id n => exact RawTerm.IsNormalForm.id n
  | layers hcf =>
    obtain ⟨_, _, hnf⟩ := isCFLayers_to_isNFLayers hcf
    exact RawTerm.IsNormalForm.layers hnf

/-- Every canonical form is preprocessed (`⟨Σ₀⟩^cf ⊂ ⟨Σ₀⟩^pp`, `main.tex:683`). -/
theorem Term.IsCanonicalForm.isPreprocessed {t : Term symSignature}
    (h : t.IsCanonicalForm) : t.IsPreprocessed :=
  h.isNormalForm.isPreprocessed

/-! ### Canonizing map `CF : Perm → ⟨Σ₀⟩^cf` (Definition 5, `main.tex:669-681`) -/

private def permRestrictOneFun {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (i : Fin n) : Fin n :=
  (π ((π.symm 0).succAbove i)).pred (by
    intro h
    have h1 : (π.symm 0).succAbove i = π.symm 0 := by
      apply π.injective
      simpa using h
    exact Fin.succAbove_ne (π.symm 0) i h1)

/-- The restricted permutation `π|_1 ∈ Perm(n)` of `π ∈ Perm(n + 1)` obtained by deleting `1`
from the codomain and `π⁻¹(1)` from the domain (`main.tex:680`). -/
noncomputable def permRestrictOne {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (permRestrictOneFun π)
    (Finite.injective_iff_bijective.mp fun i j hij ↦ by
      have h1 : π ((π.symm 0).succAbove i) = π ((π.symm 0).succAbove j) := by
        simpa [permRestrictOneFun, Fin.pred_inj] using hij
      exact Fin.succAbove_right_injective (π.injective h1))

theorem permRestrictOne_val {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    (permRestrictOne π i).val =
      if h : i.val < (π.symm 0).val then (π ⟨i.val, by omega⟩).val - 1
      else (π ⟨i.val + 1, by omega⟩).val - 1 := by
  change (permRestrictOneFun π i).val = _
  simp only [permRestrictOneFun, Fin.val_pred]
  split_ifs with h
  · have hlt : i.castSucc < π.symm 0 := h
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  · have hle : π.symm 0 ≤ i.castSucc := Nat.le_of_not_lt h
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    rfl

/-- Structural canonizing map `CF` into `NFRep symSignature` (Definition 5, `main.tex:669-681`). -/
noncomputable def cfRep : (n : ℕ) → Equiv.Perm (Fin n) → NFRep symSignature
  | 0, _ => .id 0
  | 1, _ => .id 1
  | n + 2, π =>
    let rest := NFRep.par (.id 1) (cfRep (n + 1) (permRestrictOne π))
    if π 0 = 0 then
      rest
    else
      let d := (π.symm 0).val + 1
      NFRep.seq (.layers ⟨0, (n + 2) - d, toboggan d⟩ []) rest

private theorem symm_zero_val_pos {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} (h0 : π 0 ≠ 0) :
    0 < (π.symm 0).val := by
  by_contra h
  have hzero : π.symm 0 = 0 := Fin.ext (Nat.eq_zero_of_not_pos h)
  exact h0 (by simpa [hzero] using π.apply_symm_apply 0)

private theorem cfRep_wf_dom_cod :
    ∀ (n : ℕ) (π : Equiv.Perm (Fin n)),
      (cfRep n π).WellFormed ∧ (cfRep n π).dom = n ∧ (cfRep n π).cod = n
  | 0, _ => ⟨NFRep.wellFormed_id 0, rfl, rfl⟩
  | 1, _ => ⟨NFRep.wellFormed_id 1, rfl, rfl⟩
  | n + 2, π => by
    obtain ⟨wfr, domr, codr⟩ := cfRep_wf_dom_cod (n + 1) (permRestrictOne π)
    have hpar := NFRep.par_wf_dom_cod (NFRep.wellFormed_id 1) wfr
    have hpdom : (NFRep.par (.id 1) (cfRep (n + 1) (permRestrictOne π))).dom = n + 2 := by
      rw [hpar.2.1, domr]; change 1 + (n + 1) = n + 2; omega
    have hpcod : (NFRep.par (.id 1) (cfRep (n + 1) (permRestrictOne π))).cod = n + 2 := by
      rw [hpar.2.2, codr]; change 1 + (n + 1) = n + 2; omega
    unfold cfRep
    split_ifs with h0
    · exact ⟨hpar.1, hpdom, hpcod⟩
    · have hp_pos : 0 < (π.symm 0).val := symm_zero_val_pos h0
      have hp_lt : (π.symm 0).val < n + 2 := (π.symm 0).isLt
      let d := (π.symm 0).val + 1
      let L : Layer symSignature := ⟨0, (n + 2) - d, toboggan d⟩
      have hLdom : L.dom = n + 2 := by
        simp only [L, d, Layer.dom_mk, toboggan_dom (show 1 ≤ (π.symm 0).val + 1 by omega)]; omega
      have hLcod : L.cod = n + 2 := by
        simp only [L, d, Layer.cod_mk, toboggan_cod (show 1 ≤ (π.symm 0).val + 1 by omega)]; omega
      have hseq := NFRep.seq_wf_dom_cod (a := .layers L []) (b := NFRep.par (.id 1)
        (cfRep (n + 1) (permRestrictOne π))) (NFRep.wellFormed_single L) hpar.1
        (by simp only [NFRep.cod_layers, layerListCod_nil, hLcod, hpdom])
      refine ⟨hseq.1, ?_, ?_⟩
      · exact hseq.2.1.trans hLdom
      · exact hseq.2.2.trans hpcod

/-- The canonizing map `CF : Perm → ⟨Σ₀⟩^cf` (Definition 5, `main.tex:669-681`). -/
noncomputable def cf (π : PermObj) : Term symSignature :=
  (cfRep π.1 π.2).toTerm (cfRep_wf_dom_cod π.1 π.2).1

theorem cf_raw (π : PermObj) : (cf π).raw = (cfRep π.1 π.2).toRaw :=
  NFRep.toTerm_raw _ _

@[simp] theorem cf_dom (π : PermObj) : (cf π).dom = π.1 := by
  change (cf π).raw.dom symSignature = π.1
  rw [cf_raw, NFRep.toRaw_dom]
  exact (cfRep_wf_dom_cod π.1 π.2).2.1

@[simp] theorem cf_cod (π : PermObj) : (cf π).cod = π.1 := by
  change (cf π).raw.cod symSignature = π.1
  rw [cf_raw, NFRep.toRaw_cod]
  exact (cfRep_wf_dom_cod π.1 π.2).2.2

private theorem isCFLayers_shiftUpper (m : ℕ) {k : ℕ} {L : Layer symSignature}
    {Ls : List (Layer symSignature)}
    (h : (layerListToRaw L Ls).IsCFLayers k) :
    (layerListToRaw (L.shiftUpper m) (Ls.map (·.shiftUpper m))).IsCFLayers (k + m) := by
  induction Ls generalizing L k with
  | nil =>
    generalize hraw : layerListToRaw L [] = t at h
    cases h with
    | single _ ℓ d hd =>
      simp only [layerListToRaw_nil, Layer.toRaw_eq, layerRaw_eq, RawTerm.par.injEq,
        RawTerm.id.injEq, RawTerm.gen.injEq] at hraw
      rcases hraw with ⟨hk, hgen, hℓ⟩
      have hL : L = ⟨k, ℓ, toboggan d⟩ := Layer.ext hk hℓ hgen
      subst hL
      simpa [Layer.shiftUpper_mk, Layer.toRaw_eq] using
        RawTerm.IsCFLayers.single (k + m) ℓ d hd
    | cons _ _ _ _ _ _ => simp [Layer.toRaw_eq, layerRaw_eq] at hraw
  | cons L' Ls ih =>
    generalize hraw : layerListToRaw L (L' :: Ls) = t at h
    cases h with
    | single _ _ _ _ => simp [layerRaw_eq] at hraw
    | @cons _ ℓ d hd k₂ rest hrest hlt =>
      simp only [layerListToRaw_cons, RawTerm.seq.injEq, Layer.toRaw_eq, layerRaw_eq,
        RawTerm.par.injEq, RawTerm.id.injEq, RawTerm.gen.injEq] at hraw
      rcases hraw with ⟨⟨hk, hgen, hℓ⟩, hrestEq⟩
      have hL : L = ⟨k, ℓ, toboggan d⟩ := Layer.ext hk hℓ hgen
      subst hL
      subst hrestEq
      have hrec := ih hrest
      have hlt' : k + m < k₂ + m := by omega
      simpa [Layer.shiftUpper_mk, Layer.toRaw_eq] using
        RawTerm.IsCFLayers.cons (k + m) ℓ d hd hrec hlt'

private theorem cfRep_toRaw_isCanonicalForm :
    ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), (cfRep n π).toRaw.IsCanonicalForm
  | 0, _ => RawTerm.IsCanonicalForm.id 0
  | 1, _ => RawTerm.IsCanonicalForm.id 1
  | n + 2, π => by
    have hrec := cfRep_toRaw_isCanonicalForm (n + 1) (permRestrictOne π)
    unfold cfRep
    cases hcf : cfRep (n + 1) (permRestrictOne π) with
    | id m =>
      split_ifs with h0
      · exact RawTerm.IsCanonicalForm.id (1 + m)
      · have hp_pos : 0 < (π.symm 0).val := symm_zero_val_pos h0
        have hd : 2 ≤ (π.symm 0).val + 1 := by omega
        exact RawTerm.IsCanonicalForm.layers (RawTerm.IsCFLayers.single 0 _ _ hd)
    | layers L Ls =>
      rw [hcf] at hrec
      have hL : ∃ k, (layerListToRaw L Ls).IsCFLayers k := by
        generalize hraw : (NFRep.layers L Ls).toRaw = t at hrec
        cases hrec with
        | id m => cases Ls <;> simp [Layer.toRaw_eq, layerRaw_eq] at hraw
        | @layers k _ hcf' => rw [← hraw] at hcf'; exact ⟨k, hcf'⟩
      rcases hL with ⟨k, hk⟩
      have hshift := isCFLayers_shiftUpper 1 hk
      split_ifs with h0
      · exact RawTerm.IsCanonicalForm.layers hshift
      · have hp_pos : 0 < (π.symm 0).val := symm_zero_val_pos h0
        have hd : 2 ≤ (π.symm 0).val + 1 := by omega
        have hlt0 : 0 < (L.shiftUpper 1).height := by
          rw [Layer.height_eq, Layer.shiftUpper_upper]; omega
        rw [NFRep.par_id_layers, NFRep.seq_single_layers_of_lt _ hlt0, NFRep.toRaw_layers,
          layerListToRaw_cons]
        exact RawTerm.IsCanonicalForm.layers
          (RawTerm.IsCFLayers.cons 0 _ _ hd hshift (Nat.succ_pos k))

/-- Every term produced by `CF` is in canonical form (`CF : Perm → ⟨Σ₀⟩^cf`,
`main.tex:669-681`). -/
theorem cf_isCanonicalForm (π : PermObj) : (cf π).IsCanonicalForm := by
  rw [Term.isCanonicalForm_iff, cf_raw]
  exact cfRep_toRaw_isCanonicalForm π.1 π.2

/-! ### Lemma 4 (`lem:cfcfterm`, `main.tex:685-698`): `CF(⟦t⟧) = t` for `t ∈ ⟨Σ₀⟩^cf` -/

private theorem cfRep_congr {n₁ n₂ : ℕ} {π₁ : Equiv.Perm (Fin n₁)} {π₂ : Equiv.Perm (Fin n₂)}
    (hn : n₁ = n₂) (hval : ∀ i : Fin n₁, (π₁ i).val = (π₂ (finCongr hn i)).val) :
    cfRep n₁ π₁ = cfRep n₂ π₂ := by
  subst hn
  congr 1
  ext i
  exact hval i

private theorem cfRep_one_id : ∀ n : ℕ, cfRep n (1 : Equiv.Perm (Fin n)) = .id n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have hrest : permRestrictOne (1 : Equiv.Perm (Fin (n + 2))) = 1 := by
      ext i
      rw [permRestrictOne_val]
      have h0 : ((1 : Equiv.Perm (Fin (n + 2))).symm 0).val = 0 := rfl
      simp [h0]
    conv_lhs => unfold cfRep
    simp only [Equiv.Perm.coe_one, id_eq, ↓reduceIte, hrest, cfRep_one_id (n + 1), NFRep.par_id_id]
    congr 1; omega

private theorem cfRep_directSum_one {n : ℕ} (π : Equiv.Perm (Fin n)) :
    cfRep (1 + n) (permDirectSum (1 : Equiv.Perm (Fin 1)) π) =
      NFRep.par (.id 1) (cfRep n π) := by
  cases n with
  | zero => rfl
  | succ n =>
    have hEq : 1 + (n + 1) = n + 2 := by omega
    let σ : Equiv.Perm (Fin (n + 2)) :=
      (finCongr hEq).permCongr (permDirectSum (1 : Equiv.Perm (Fin 1)) π)
    have hσ_val : ∀ i : Fin (n + 2), (σ i).val =
        if h : i.val < 1 then 0 else 1 + (π ⟨i.val - 1, by omega⟩).val := by
      intro i
      simp only [σ, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, permDirectSum_val,
        finCongr_symm]
      split_ifs with h
      · simp
      · simp
    have hcongr : cfRep (1 + (n + 1)) (permDirectSum (1 : Equiv.Perm (Fin 1)) π) =
        cfRep (n + 2) σ := by
      refine cfRep_congr hEq fun i ↦ ?_
      simp [σ]
    rw [hcongr]
    have hσ0 : σ 0 = 0 := by
      ext; rw [hσ_val]; simp
    have hσsymm0 : σ.symm 0 = 0 := by
      rw [Equiv.symm_apply_eq]; exact hσ0.symm
    have hrest : permRestrictOne σ = π := by
      ext i
      rw [permRestrictOne_val]
      simp only [hσsymm0, Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte]
      rw [hσ_val]
      simp
    conv_lhs => unfold cfRep
    simp only [hσ0, ↓reduceIte, hrest]

private theorem cfRep_directSum_id (k : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    cfRep (k + n) (permDirectSum (1 : Equiv.Perm (Fin k)) π) =
      NFRep.par (.id k) (cfRep n π) := by
  induction k with
  | zero =>
    have hEq : 0 + n = n := Nat.zero_add n
    have hcongr : cfRep (0 + n) (permDirectSum (1 : Equiv.Perm (Fin 0)) π) = cfRep n π := by
      refine cfRep_congr hEq fun i ↦ ?_
      rw [permDirectSum_val]
      simp only [Nat.not_lt_zero, ↓reduceDIte, zero_add]
      congr 1
    rw [hcongr]
    cases h : cfRep n π with
    | id m => simp
    | layers L Ls =>
      simp only [NFRep.par_id_layers, NFRep.layers.injEq]
      refine ⟨by ext <;> simp, ?_⟩
      have hid : (fun x : Layer symSignature ↦ x.shiftUpper 0) = id := by
        funext x; ext <;> simp
      rw [hid, List.map_id]
  | succ k ih =>
    have hEq : (k + 1) + n = 1 + (k + n) := by omega
    have hcongr : cfRep ((k + 1) + n) (permDirectSum (1 : Equiv.Perm (Fin (k + 1))) π) =
        cfRep (1 + (k + n))
          (permDirectSum (1 : Equiv.Perm (Fin 1))
            (permDirectSum (1 : Equiv.Perm (Fin k)) π)) := by
      refine cfRep_congr hEq fun i ↦ ?_
      rw [permDirectSum_val, permDirectSum_val]
      simp only [finCongr_apply, Fin.val_cast]
      split_ifs with h1 h2
      · simp only [Equiv.Perm.coe_one, id_eq]
      · rw [permDirectSum_val]
        have hlt : i.val - 1 < k := by omega
        simp [hlt]; omega
      · omega
      · rw [permDirectSum_val]
        have hnot : ¬ i.val - 1 < k := by omega
        simp only [hnot, ↓reduceDIte]
        have heq : (⟨i.val - 1 - k, by omega⟩ : Fin n) = ⟨i.val - (k + 1), by omega⟩ := by
          ext; simp; omega
        rw [heq]; omega
    rw [hcongr, cfRep_directSum_one, ih]
    have hassoc := NFRep.par_assoc (a := NFRep.id 1) (b := NFRep.id k) (c := cfRep n π)
      (NFRep.wellFormed_id 1) (NFRep.wellFormed_id k) (cfRep_wf_dom_cod n π).1
    rw [← hassoc]
    simp only [NFRep.par_id_id, Nat.add_comm 1 k]

private def seqLen {Gen : Type*} : RawTerm Gen → ℕ
  | .seq _ v => 1 + seqLen v
  | _ => 0

private theorem isCFLayers_shiftDown (m : ℕ) {k : ℕ} {raw : RawTerm symSignature.Gen}
    (hcf : raw.IsCFLayers k) (hwf : raw.WellFormed symSignature) (hm : m ≤ k) :
    ∃ (raw' : RawTerm symSignature.Gen) (hwf' : raw'.WellFormed symSignature)
      (hdom : raw.dom symSignature = m + raw'.dom symSignature),
      raw'.IsCFLayers (k - m) ∧
      seqLen raw' = seqLen raw ∧
      (∀ i : Fin (raw.dom symSignature),
        (interpPerm raw hwf i).val =
          (permDirectSum (1 : Equiv.Perm (Fin m)) (interpPerm raw' hwf')
            (finCongr hdom i)).val) ∧
      NFRep.ofRaw symSignature raw = NFRep.par (.id m) (NFRep.ofRaw symSignature raw') := by
  induction hcf with
  | single k ℓ d hd =>
    let raw' := layerRaw (k - m) ℓ (toboggan d)
    have hwf' : raw'.WellFormed symSignature := ⟨trivial, trivial, trivial⟩
    have hdom : (layerRaw k ℓ (toboggan d)).dom symSignature = m + raw'.dom symSignature := by
      simp only [raw', layerRaw_dom, toboggan_dom (show 1 ≤ d by omega)]
      omega
    refine ⟨raw', hwf', hdom, RawTerm.IsCFLayers.single (k - m) ℓ d hd, rfl, ?_, ?_⟩
    · intro i
      rw [interpPerm_val_eq_evalWire, evalWire_tobogganLayer (by omega), permDirectSum_val]
      simp only [finCongr_apply, Fin.val_cast]
      by_cases hlt : i.val < m
      · have hlt' : i.val < k := by omega
        simp [hlt, hlt']
      · simp only [hlt, ↓reduceDIte]
        rw [interpPerm_val_eq_evalWire, evalWire_tobogganLayer (by omega)]
        dsimp only
        split_ifs <;> omega
    · simp only [raw', NFRep.ofRaw_layerRaw, NFRep.par_id_layers, List.map_nil, NFRep.layers.injEq]
      refine ⟨?_, trivial⟩
      ext <;> simp
      omega
  | @cons k ℓ d hd k₂ rest hrest hlt ih =>
    have hw1 : (layerRaw k ℓ (toboggan d)).WellFormed symSignature := hwf.1
    have hw2 : rest.WellFormed symSignature := hwf.2.1
    have h12 : (layerRaw k ℓ (toboggan d)).cod symSignature = rest.dom symSignature := hwf.2.2
    have hm2 : m ≤ k₂ := by omega
    obtain ⟨rest', hwf_r', hdom_r', hcf_r', hlen_r', hval_r', hnf_r'⟩ := ih hw2 hm2
    let raw' := RawTerm.seq (layerRaw (k - m) ℓ (toboggan d)) rest'
    have h12' : (layerRaw (k - m) ℓ (toboggan d)).cod symSignature = rest'.dom symSignature := by
      simp only [layerRaw_cod, toboggan_cod (show 1 ≤ d by omega)] at h12 ⊢
      omega
    have hwf' : raw'.WellFormed symSignature := ⟨⟨trivial, trivial, trivial⟩, hwf_r', h12'⟩
    have hdom : (RawTerm.seq (layerRaw k ℓ (toboggan d)) rest).dom symSignature =
        m + raw'.dom symSignature := by
      simp only [raw', RawTerm.dom_seq, layerRaw_dom, toboggan_dom (show 1 ≤ d by omega)]
      omega
    refine ⟨raw', hwf', hdom, RawTerm.IsCFLayers.cons (k - m) ℓ d hd hcf_r' (by omega),
      by simp [raw', seqLen, hlen_r'], ?_, ?_⟩
    · intro i
      have hrest_ew : ∀ j : Fin (rest.dom symSignature),
          evalWire rest j.val =
            if j.val < m then j.val else m + evalWire rest' (j.val - m) := by
        intro j
        have hv := hval_r' j
        rw [interpPerm_val_eq_evalWire, permDirectSum_val] at hv
        simp only [finCongr_apply, Fin.val_cast] at hv
        rw [hv]
        split_ifs with h
        · rfl
        · rw [interpPerm_val_eq_evalWire]
      have h1_lt : evalWire (layerRaw k ℓ (toboggan d)) i.val < rest.dom symSignature := by
        have hdom_eq : (layerRaw k ℓ (toboggan d)).dom symSignature = rest.dom symSignature := by
          rw [sym_dom_eq_cod hw1, h12]
        have hi_lt : i.val < (layerRaw k ℓ (toboggan d)).dom symSignature := i.isLt
        rw [← interpPerm_val_eq_evalWire _ hw1 ⟨i.val, hi_lt⟩]
        exact hdom_eq ▸ (interpPerm _ hw1 ⟨i.val, hi_lt⟩).isLt
      rw [interpPerm_val_eq_evalWire _ hwf, evalWire,
        hrest_ew ⟨evalWire (layerRaw k ℓ (toboggan d)) i.val, h1_lt⟩, permDirectSum_val]
      simp only [finCongr_apply, Fin.val_cast]
      rw [evalWire_tobogganLayer (by omega)]
      by_cases hltm : i.val < m
      · have hk : i.val < k := by omega
        simp [hltm, hk]
      · simp only [hltm, ↓reduceDIte]
        rw [interpPerm_val_eq_evalWire, show evalWire raw' (i.val - m) =
          evalWire rest' (evalWire (layerRaw (k - m) ℓ (toboggan d)) (i.val - m)) from rfl,
          evalWire_tobogganLayer (by omega)]
        have hge : ¬ (if i.val < k then i.val else if i.val + 1 < k + d then i.val + 1
            else if i.val + 1 = k + d then k else i.val) < m := by
          split_ifs <;> omega
        simp only [hge, ↓reduceIte]
        congr 2
        split_ifs <;> omega
    · simp only [raw', NFRep.ofRaw_seq]
      have hhead : NFRep.ofRaw symSignature (layerRaw k ℓ (toboggan d)) =
          NFRep.par (.id m) (NFRep.ofRaw symSignature (layerRaw (k - m) ℓ (toboggan d))) := by
        simp only [NFRep.ofRaw_layerRaw, NFRep.par_id_layers, List.map_nil, NFRep.layers.injEq]
        refine ⟨?_, trivial⟩
        ext <;> simp
        omega
      rw [hhead, hnf_r', ← NFRep.par_id_left_seq]

/-- Core step of Lemma 4: composing `L^0_ℓ(τ_d)` with `id_1 ⊕ ρ` yields
`L^0_ℓ(τ_d) • (id_1 ⋆ CF(ρ))` under `cfRep`. -/
private theorem cfRep_tobogganZero_comp (ℓ d : ℕ) (hd : 2 ≤ d)
    (ρ : Equiv.Perm (Fin (d - 1 + ℓ)))
    (σ : Equiv.Perm (Fin (d + ℓ)))
    (hσ : ∀ i : Fin (d + ℓ), (σ i).val =
      if h1 : i.val + 1 < d then 1 + (ρ ⟨i.val, by omega⟩).val
      else if h2 : i.val + 1 = d then 0
      else 1 + (ρ ⟨i.val - 1, by omega⟩).val) :
    cfRep (d + ℓ) σ =
      NFRep.seq (.layers ⟨0, ℓ, toboggan d⟩ []) (NFRep.par (.id 1) (cfRep (d - 1 + ℓ) ρ)) := by
  have hsz : d + ℓ = (d - 2 + ℓ) + 2 := by omega
  have hsz1 : d - 1 + ℓ = (d - 2 + ℓ) + 1 := by omega
  let σ' : Equiv.Perm (Fin ((d - 2 + ℓ) + 2)) := (finCongr hsz).permCongr σ
  let ρ' : Equiv.Perm (Fin ((d - 2 + ℓ) + 1)) := (finCongr hsz1).permCongr ρ
  have hσ'_val : ∀ i : Fin ((d - 2 + ℓ) + 2), (σ' i).val =
      if h1 : i.val + 1 < d then 1 + (ρ ⟨i.val, by omega⟩).val
      else if h2 : i.val + 1 = d then 0
      else 1 + (ρ ⟨i.val - 1, by omega⟩).val := by
    intro i
    simp only [σ', Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, finCongr_symm]
    exact hσ (finCongr hsz.symm i)
  have hcongr_σ : cfRep (d + ℓ) σ = cfRep ((d - 2 + ℓ) + 2) σ' :=
    cfRep_congr hsz fun i ↦ by simp [σ']
  have hcongr_ρ : cfRep (d - 1 + ℓ) ρ = cfRep ((d - 2 + ℓ) + 1) ρ' :=
    cfRep_congr hsz1 fun i ↦ by simp [ρ']
  rw [hcongr_σ, hcongr_ρ]
  have hσ'0 : σ' 0 ≠ 0 := by
    intro h0
    have hv := hσ'_val 0
    have hlt : (0 : Fin ((d - 2 + ℓ) + 2)).val + 1 < d := by simp; omega
    simp only [hlt, ↓reduceDIte] at hv
    have : (σ' 0).val = 0 := congrArg Fin.val h0
    omega
  have hσ'symm0 : (σ'.symm 0).val = d - 1 := by
    have hp : σ' ⟨d - 1, by omega⟩ = 0 := by
      ext
      have hv := hσ'_val ⟨d - 1, by omega⟩
      have h1 : ¬ (d - 1) + 1 < d := by omega
      have h2 : (d - 1) + 1 = d := by omega
      simpa [h1, h2] using hv
    have hinv : σ'.symm 0 = ⟨d - 1, by omega⟩ := (Equiv.symm_apply_eq σ').mpr hp.symm
    exact congrArg Fin.val hinv
  have hrest : permRestrictOne σ' = ρ' := by
    ext i
    rw [permRestrictOne_val, hσ'symm0]
    simp only [ρ', Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, finCongr_symm]
    split_ifs with hlt
    · have hv := hσ'_val ⟨i.val, by omega⟩
      have h1 : i.val + 1 < d := by omega
      simp only [h1, ↓reduceDIte] at hv
      rw [hv]; simp only [Nat.add_sub_cancel_left]; congr 2
    · have hv := hσ'_val ⟨i.val + 1, by omega⟩
      have h1 : ¬ (i.val + 1) + 1 < d := by omega
      have h2 : ¬ (i.val + 1) + 1 = d := by omega
      simp only [h1, h2, ↓reduceDIte] at hv
      rw [hv]; simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel]; congr 2
  conv_lhs => unfold cfRep
  simp only [hσ'0, ↓reduceIte, hσ'symm0, hrest]
  have hd_eq : d - 1 + 1 = d := by omega
  have hℓ_eq : (d - 2 + ℓ) + 2 - d = ℓ := by omega
  rw [hd_eq, hℓ_eq]

private theorem cfRep_interpPerm_isCFLayers_aux :
    ∀ (N : ℕ) {k : ℕ} {raw : RawTerm symSignature.Gen}, raw.IsCFLayers k →
      ∀ (hwf : raw.WellFormed symSignature), seqLen raw ≤ N →
      cfRep (raw.dom symSignature) (interpPerm raw hwf) = NFRep.ofRaw symSignature raw
  | N, k, raw, hcf, hwf, hlen => by
    cases hcf with
    | single k ℓ d hd =>
      let raw0 := layerRaw 0 ℓ (toboggan d)
      have hwf0 : raw0.WellFormed symSignature := ⟨trivial, trivial, trivial⟩
      have hdom0 : raw0.dom symSignature = d + ℓ := by
        simp only [raw0, layerRaw_dom, toboggan_dom (show 1 ≤ d by omega)]; omega
      have hdom : (layerRaw k ℓ (toboggan d)).dom symSignature = k + (d + ℓ) := by
        simp only [layerRaw_dom, toboggan_dom (show 1 ≤ d by omega)]; omega
      let σ : Equiv.Perm (Fin (d + ℓ)) := (finCongr hdom0).permCongr (interpPerm raw0 hwf0)
      have hσ_val : ∀ i : Fin (d + ℓ), (σ i).val =
          if h1 : i.val + 1 < d then 1 + ((1 : Equiv.Perm (Fin (d - 1 + ℓ))) ⟨i.val, by omega⟩).val
          else if h2 : i.val + 1 = d then 0
          else 1 + ((1 : Equiv.Perm (Fin (d - 1 + ℓ))) ⟨i.val - 1, by omega⟩).val := by
        intro i
        have hact := interpPerm_tobogganLayer (k := 0) (ℓ := ℓ) (d := d) (by omega) hwf0
          (finCongr hdom0.symm i)
        have hval0 : (σ i).val = (interpPerm raw0 hwf0 (finCongr hdom0.symm i)).val := by
          simp [σ]
        rw [hval0, hact]
        simp only [finCongr_apply, Fin.val_cast, Nat.not_lt_zero, ↓reduceIte, zero_add,
          Equiv.Perm.coe_one, id_eq]
        split_ifs <;> omega
      have hval : ∀ i : Fin ((layerRaw k ℓ (toboggan d)).dom symSignature),
          (interpPerm (layerRaw k ℓ (toboggan d)) hwf i).val =
            (permDirectSum (1 : Equiv.Perm (Fin k)) σ (finCongr hdom i)).val := by
        intro i
        have hact := interpPerm_tobogganLayer (k := k) (ℓ := ℓ) (d := d) (by omega) hwf i
        rw [permDirectSum_val]
        simp only [finCongr_apply, Fin.val_cast]
        rw [hact]
        by_cases h1 : i.val < k
        · simp [h1]
        · simp only [h1, ↓reduceIte, ↓reduceDIte]
          rw [hσ_val]
          simp only [Equiv.Perm.coe_one, id_eq]
          split_ifs <;> omega
      rw [cfRep_congr hdom hval, cfRep_directSum_id,
        cfRep_tobogganZero_comp ℓ d hd 1 σ hσ_val, cfRep_one_id]
      simp only [NFRep.par_id_id, NFRep.seq_layers_id, NFRep.par_id_layers, NFRep.ofRaw_layerRaw,
        List.map_nil, NFRep.layers.injEq]
      refine ⟨?_, trivial⟩
      ext <;> simp
    | @cons k ℓ d hd k₂ rest hrest hlt =>
      cases N with
      | zero => simp [seqLen] at hlen
      | succ N =>
        have hw1 : (layerRaw k ℓ (toboggan d)).WellFormed symSignature := hwf.1
        have hw2 : rest.WellFormed symSignature := hwf.2.1
        have h12 : (layerRaw k ℓ (toboggan d)).cod symSignature = rest.dom symSignature := hwf.2.2
        have hrest_len : seqLen rest ≤ N := by simp [seqLen] at hlen; omega
        obtain ⟨rest', hwf_r', hdom_r', hcf_r', hlen_r', hval_r', hnf_r'⟩ :=
          isCFLayers_shiftDown (k + 1) hrest hw2 (by omega)
        have hdom_raw : (RawTerm.seq (layerRaw k ℓ (toboggan d)) rest).dom symSignature =
            k + (d + ℓ) := by
          simp only [RawTerm.dom_seq, layerRaw_dom, toboggan_dom (show 1 ≤ d by omega)]; omega
        have hdom_r'_eq : rest'.dom symSignature = d - 1 + ℓ := by
          have h12' : k + d + ℓ = rest.dom symSignature := by
            simpa [toboggan_cod (show 1 ≤ d by omega)] using h12
          omega
        let ρ : Equiv.Perm (Fin (d - 1 + ℓ)) :=
          (finCongr hdom_r'_eq).permCongr (interpPerm rest' hwf_r')
        have hρ_val : ∀ j : Fin (d - 1 + ℓ), (ρ j).val =
            (interpPerm rest' hwf_r' (finCongr hdom_r'_eq.symm j)).val := by
          intro j; simp [ρ]
        let raw0 := layerRaw 0 ℓ (toboggan d)
        have hwf0 : raw0.WellFormed symSignature := ⟨trivial, trivial, trivial⟩
        have hdom0 : raw0.dom symSignature = d + ℓ := by
          simp only [raw0, layerRaw_dom, toboggan_dom (show 1 ≤ d by omega)]; omega
        have h1ρ : 1 + (d - 1 + ℓ) = d + ℓ := by omega
        let σ : Equiv.Perm (Fin (d + ℓ)) :=
          (finCongr h1ρ).permCongr (permDirectSum (1 : Equiv.Perm (Fin 1)) ρ) *
            (finCongr hdom0).permCongr (interpPerm raw0 hwf0)
        have hσ_val : ∀ i : Fin (d + ℓ), (σ i).val =
            if h1 : i.val + 1 < d then 1 + (ρ ⟨i.val, by omega⟩).val
            else if h2 : i.val + 1 = d then 0
            else 1 + (ρ ⟨i.val - 1, by omega⟩).val := by
          intro i
          simp only [σ, Equiv.Perm.mul_apply, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast,
            finCongr_symm, permDirectSum_val]
          have hact := interpPerm_tobogganLayer (k := 0) (ℓ := ℓ) (d := d) (by omega) hwf0
            (finCongr hdom0.symm i)
          simp only [finCongr_apply, Fin.val_cast, Nat.not_lt_zero, ↓reduceIte, zero_add] at hact
          by_cases h1 : i.val + 1 < d
          · have hv : (interpPerm raw0 hwf0 (Fin.cast hdom0.symm i)).val = i.val + 1 := by
              simpa [raw0, h1] using hact
            have hnot1 : ¬ (interpPerm raw0 hwf0 (Fin.cast hdom0.symm i)).val < 1 := by omega
            simp only [h1, hnot1, ↓reduceDIte]
            congr 1; congr 1; congr 1; ext; simp [hv]
          · by_cases h2 : i.val + 1 = d
            · have hv : (interpPerm raw0 hwf0 (Fin.cast hdom0.symm i)).val = 0 := by
                simpa [raw0, h1, h2] using hact
              rw [show (if h : (interpPerm raw0 hwf0 (Fin.cast hdom0.symm i)).val < 1 then
                    ((1 : Equiv.Perm (Fin 1)) ⟨_, h⟩).val
                  else 1 + (ρ ⟨_, _⟩).val) = 0 by simp [hv]]
              simp only [h1, ↓reduceDIte]
              simp only [h2, ↓reduceDIte]
            · have hv : (interpPerm raw0 hwf0 (Fin.cast hdom0.symm i)).val = i.val := by
                simpa [raw0, h1, h2] using hact
              have hnot1 : ¬ (interpPerm raw0 hwf0 (Fin.cast hdom0.symm i)).val < 1 := by omega
              simp only [h1, h2, hnot1, ↓reduceDIte]
              congr 1; congr 1; congr 1; ext; simp [hv]
        have hval_raw : ∀ i : Fin ((RawTerm.seq (layerRaw k ℓ (toboggan d)) rest).dom
            symSignature),
            (interpPerm (RawTerm.seq (layerRaw k ℓ (toboggan d)) rest) hwf i).val =
              (permDirectSum (1 : Equiv.Perm (Fin k)) σ (finCongr hdom_raw i)).val := by
          intro i
          have hrest_ew : ∀ j : Fin (rest.dom symSignature),
              evalWire rest j.val =
                if j.val < k + 1 then j.val else k + 1 + evalWire rest' (j.val - (k + 1)) := by
            intro j
            have hv := hval_r' j
            rw [interpPerm_val_eq_evalWire, permDirectSum_val] at hv
            simp only [finCongr_apply, Fin.val_cast] at hv
            rw [hv]
            split_ifs with h
            · rfl
            · rw [interpPerm_val_eq_evalWire]
          have h1_lt : evalWire (layerRaw k ℓ (toboggan d)) i.val < rest.dom symSignature := by
            have hdom_eq : (layerRaw k ℓ (toboggan d)).dom symSignature =
                rest.dom symSignature := by
              rw [sym_dom_eq_cod hw1, h12]
            have hi_lt : i.val < (layerRaw k ℓ (toboggan d)).dom symSignature := i.isLt
            rw [← interpPerm_val_eq_evalWire _ hw1 ⟨i.val, hi_lt⟩]
            exact hdom_eq ▸ (interpPerm _ hw1 ⟨i.val, hi_lt⟩).isLt
          rw [interpPerm_val_eq_evalWire _ hwf, evalWire,
            hrest_ew ⟨evalWire (layerRaw k ℓ (toboggan d)) i.val, h1_lt⟩, permDirectSum_val]
          simp only [finCongr_apply, Fin.val_cast]
          rw [evalWire_tobogganLayer (by omega)]
          by_cases hk : i.val < k
          · have hk1 : i.val < k + 1 := by omega
            simp [hk, hk1]
          · simp only [hk, ↓reduceIte, ↓reduceDIte]
            rw [hσ_val]
            by_cases h1 : i.val + 1 < k + d
            · have h1' : (⟨i.val - k, by omega⟩ : Fin (d + ℓ)).val + 1 < d := by simp; omega
              have hnot1 : ¬ i.val + 1 < k + 1 := by omega
              simp only [h1, h1', hnot1, ↓reduceIte, ↓reduceDIte, hρ_val,
                interpPerm_val_eq_evalWire, finCongr_apply, Fin.val_cast]
              have hidx : i.val + 1 - (k + 1) = i.val - k := by omega
              rw [hidx]; omega
            · by_cases h2 : i.val + 1 = k + d
              · have h2' : (⟨i.val - k, by omega⟩ : Fin (d + ℓ)).val + 1 = d := by simp; omega
                have hlt1 : k < k + 1 := by omega
                simp [h2, h2', hlt1]
              · have h1' : ¬ (⟨i.val - k, by omega⟩ : Fin (d + ℓ)).val + 1 < d := by simp; omega
                have h2' : ¬ (⟨i.val - k, by omega⟩ : Fin (d + ℓ)).val + 1 = d := by simp; omega
                have hnot1 : ¬ i.val < k + 1 := by omega
                simp only [h1, h2, h1', h2', hnot1, ↓reduceIte, ↓reduceDIte, hρ_val,
                  interpPerm_val_eq_evalWire, finCongr_apply, Fin.val_cast]
                have hidx : i.val - (k + 1) = i.val - k - 1 := by omega
                rw [hidx]; omega
        rw [cfRep_congr hdom_raw hval_raw, cfRep_directSum_id,
          cfRep_tobogganZero_comp ℓ d hd ρ σ hσ_val]
        have hih := cfRep_interpPerm_isCFLayers_aux N hcf_r' hwf_r' (by omega)
        have hcongr_r : cfRep (d - 1 + ℓ) ρ =
            cfRep (rest'.dom symSignature) (interpPerm rest' hwf_r') :=
          (cfRep_congr hdom_r'_eq fun i ↦ by simp [ρ]).symm
        rw [hcongr_r, hih, NFRep.par_id_left_seq]
        have hassoc := NFRep.par_assoc (a := NFRep.id k) (b := NFRep.id 1)
          (c := NFRep.ofRaw symSignature rest') (NFRep.wellFormed_id k) (NFRep.wellFormed_id 1)
          (NFRep.ofRaw_wf_dom_cod hwf_r').1
        rw [← hassoc]
        have hhead : NFRep.par (.id k) (NFRep.layers (S := symSignature)
            ⟨0, ℓ, toboggan d⟩ []) = NFRep.layers ⟨k, ℓ, toboggan d⟩ [] := by
          simp only [NFRep.par_id_layers, List.map_nil, NFRep.layers.injEq]
          refine ⟨?_, trivial⟩
          ext <;> simp
        have hk1 : NFRep.par (S := symSignature) (.id k) (.id 1) = .id (k + 1) := rfl
        rw [hhead, hk1, ← hnf_r']
        simp only [NFRep.ofRaw_seq, NFRep.ofRaw_layerRaw]

/-- **Lemma 4** (`lem:cfcfterm`, `main.tex:685-698`):
`CF(⟦t⟧) = t` for every term `t ∈ ⟨Σ₀⟩^cf` in canonical form. -/
theorem cf_interp_of_isCanonicalForm {t : Term symSignature} (ht : t.IsCanonicalForm) :
    cf (interp t) = t := by
  have hnf : t.IsNormalForm := ht.isNormalForm
  rw [Term.isCanonicalForm_iff] at ht
  rcases t with ⟨raw, wf⟩
  have hraw_cf : raw.IsCanonicalForm := ht
  clear ht
  ext
  rw [cf_raw]
  change (cfRep (raw.dom symSignature) (interpPerm raw wf)).toRaw = raw
  cases hraw_cf with
  | id n =>
    change (cfRep n 1).toRaw = RawTerm.id n
    rw [cfRep_one_id]; rfl
  | layers hcf =>
    rw [cfRep_interpPerm_isCFLayers_aux (seqLen raw) hcf wf le_rfl]
    have hnf_eq := congrArg Term.raw (nf_of_isNormalForm hnf)
    simpa [nf_raw] using hnf_eq

/-! ### Counterexamples for the Verbatim `main.tex:642` Formula -/

/-- The verbatim interpretation formula from `main.tex:642`, setting
`⟦σ_{n,m}⟧ := (n+1, ..., n+m, 1, ..., n)` (the inverse of `permSwap n m`). -/
def literalInterpPerm : (t : RawTerm symSignature.Gen) → t.WellFormed symSignature →
    Equiv.Perm (Fin (t.dom symSignature))
  | .id _, _ => 1
  | .gen g, _ => (finCongr (Nat.add_comm g.2 g.1)).permCongr (permSwap g.2 g.1)
  | .seq u v, ⟨hu, hv, huv⟩ =>
    (finCongr (by rw [sym_dom_eq_cod hu, huv])).permCongr (literalInterpPerm v hv) *
      literalInterpPerm u hu
  | .par u v, ⟨hu, hv⟩ => permDirectSum (literalInterpPerm u hu) (literalInterpPerm v hv)

/-- Verbatim interpretation `⟨Σ₀⟩ → Perm` from `main.tex:642`. -/
def literalInterp (t : Term symSignature) : PermObj :=
  ⟨t.dom, literalInterpPerm t.raw t.wf⟩

/-- First component (wire count) of `literalInterp t`. -/
theorem literalInterp_fst (t : Term symSignature) : (literalInterp t).1 = t.dom := by rfl

/-- Direct `ℕ → ℕ` wire-tracing semantics of the verbatim `main.tex:642` formula. -/
@[expose]
def literalEvalWire : RawTerm symSignature.Gen → ℕ → ℕ
  | .id _, i => i
  | .gen g, i => if i < g.2 then g.1 + i else i - g.2
  | .seq u v, i => literalEvalWire v (literalEvalWire u i)
  | .par u v, i =>
    if i < u.dom symSignature then literalEvalWire u i
    else u.dom symSignature + literalEvalWire v (i - u.dom symSignature)

/-- `literalInterpPerm` agrees pointwise on `Fin (t.dom symSignature)` with `literalEvalWire`. -/
theorem literalInterpPerm_val_eq_evalWire :
    ∀ (t : RawTerm symSignature.Gen) (hwf : t.WellFormed symSignature)
      (i : Fin (t.dom symSignature)),
      (literalInterpPerm t hwf i).val = literalEvalWire t i.val
  | .id _, _, _ => rfl
  | .gen g, _, i => by
    rcases g with ⟨n, m⟩
    let i' : Fin (n + m) := i
    have hdef : (literalInterpPerm (.gen (n, m)) trivial i).val =
        (((finCongr (Nat.add_comm m n)).permCongr (permSwap m n)) i').val := rfl
    rw [hdef]
    simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, finCongr_symm, permSwap_val]
    rfl
  | .seq u v, ⟨hu, hv, huv⟩, i => by
    let i' : Fin (u.dom symSignature) := finCongr (RawTerm.dom_seq u v) i
    have hvu : v.dom symSignature = u.dom symSignature := huv.symm.trans (sym_dom_eq_cod hu).symm
    have hdef : (literalInterpPerm (.seq u v) ⟨hu, hv, huv⟩ i).val =
        (((finCongr hvu).permCongr (literalInterpPerm v hv) *
          literalInterpPerm u hu) i').val := rfl
    rw [hdef]
    simp only [Equiv.Perm.mul_apply, Equiv.permCongr_apply, finCongr_symm,
      finCongr_apply, Fin.val_cast]
    rw [literalInterpPerm_val_eq_evalWire v hv, Fin.val_cast,
      literalInterpPerm_val_eq_evalWire u hu]
    rfl
  | .par u v, ⟨hu, hv⟩, i => by
    let i' : Fin (u.dom symSignature + v.dom symSignature) := finCongr (RawTerm.dom_par u v) i
    have hi' : i'.val = i.val := rfl
    have hdef : (literalInterpPerm (.par u v) ⟨hu, hv⟩ i).val =
        (permDirectSum (literalInterpPerm u hu) (literalInterpPerm v hv) i').val := rfl
    rw [hdef, permDirectSum_val]
    simp only [literalEvalWire, ← hi']
    split_ifs with h
    · exact literalInterpPerm_val_eq_evalWire u hu ⟨i'.val, h⟩
    · rw [literalInterpPerm_val_eq_evalWire v hv]

/-- `literalInterpPerm` on a `Term symSignature` agrees pointwise with `literalEvalWire`. -/
theorem literalInterpPerm_term_val (t : Term symSignature) (i : Fin t.dom) :
    (literalInterpPerm t.raw t.wf i).val = literalEvalWire t.raw i.val :=
  literalInterpPerm_val_eq_evalWire t.raw t.wf i

/-- Counterexample (`main.tex:642`): the verbatim formula for `⟦σ_{n,m}⟧` fails to respect
the naturality coherence equation `(9)` (`eq:naturality`) on `t = σ_{1,1}`, `k = 1`, even though
`PermProEq` equates both sides. -/
theorem literalInterp_not_naturality :
    let lhs : Term symSignature :=
      Term.seq (Term.par (symGen 1 1) (Term.id 1)) (symGen 2 1) rfl
    let rhs : Term symSignature :=
      Term.seq (symGen 2 1) (Term.par (Term.id 1) (symGen 1 1)) rfl
    PermProEq lhs rhs ∧ literalInterp lhs ≠ literalInterp rhs := by
  intro lhs rhs
  refine ⟨ProEq.eq_extra (PropEqGen.naturality (symGen 1 1) 1), fun h ↦ ?_⟩
  have hval := (permObj_eq_iff (show lhs.dom = rhs.dom from rfl)).mp h ⟨0, by decide⟩
  have h1 := literalInterpPerm_term_val lhs ⟨0, by decide⟩
  have h2 := literalInterpPerm_term_val rhs
    (finCongr (show lhs.dom = rhs.dom from rfl) ⟨0, by decide⟩)
  exact absurd (h1.symm.trans (hval.trans h2)) (by decide)

/-- Counterexample (`main.tex:642` vs `main.tex:648`): under the verbatim formula,
`⟦τ_3⟧ = ⟦σ_{2,1}⟧` maps wire `0` (1-indexed `1`) to `2` (1-indexed `3`), contradicting
`main.tex:648` (`⟦τ_3⟧ = (2, 3, 1)`). -/
theorem literalInterp_toboggan3_ne :
    (literalInterpPerm (tobogganTerm 3).raw (tobogganTerm 3).wf ⟨0, by decide⟩).val = 2 ∧
    (interpPerm (tobogganTerm 3).raw (tobogganTerm 3).wf ⟨0, by decide⟩).val = 1 := by
  constructor
  · exact (literalInterpPerm_val_eq_evalWire _ _ ⟨0, by decide⟩).trans (by decide)
  · exact (interpPerm_val_eq_evalWire _ _ ⟨0, by decide⟩).trans (by decide)

/-- Counterexample (`main.tex:642` vs Lemma 4): under the verbatim formula,
`L^0_0(τ_3) ∈ ⟨Σ₀⟩^cf` fails Lemma 4 (`CF(⟦L^0_0(τ_3)⟧) ≠ L^0_0(τ_3)`). -/
theorem literalInterp_cf_counterexample :
    (tobogganLayer 0 0 3).IsCanonicalForm ∧
    cf (literalInterp (tobogganLayer 0 0 3)) ≠ tobogganLayer 0 0 3 := by
  refine ⟨(Term.isCanonicalForm_iff _).mpr
    (RawTerm.IsCanonicalForm.layers (RawTerm.IsCFLayers.single 0 0 3 (by decide))), fun h ↦ ?_⟩
  have hraw := congrArg Term.raw h
  rw [cf_raw] at hraw
  have h3 : (tobogganLayer 0 0 3).dom = 3 := rfl
  let π : Equiv.Perm (Fin 3) := (finCongr h3).permCongr
    (literalInterpPerm (tobogganLayer 0 0 3).raw (tobogganLayer 0 0 3).wf)
  have hπ_eval : ∀ i : Fin 3, (π i).val = if i.val < 1 then 2 + i.val else i.val - 1 := by
    intro i
    have hval : (π i).val =
        (literalInterpPerm (tobogganLayer 0 0 3).raw (tobogganLayer 0 0 3).wf
          (finCongr h3.symm i)).val := rfl
    rw [hval, literalInterpPerm_term_val]
    simp only [finCongr_apply, Fin.val_cast]
    fin_cases i <;> decide
  have hπ0 : (π 0).val = 2 := by rw [hπ_eval]; decide
  have hπ1 : (π ⟨1, by decide⟩).val = 0 := by rw [hπ_eval]; decide
  have hπ0_ne : π 0 ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    rw [hπ0] at this; exact absurd this (by decide)
  have hπsymm0 : π.symm 0 = ⟨1, by decide⟩ := by
    rw [Equiv.symm_apply_eq]; ext; exact hπ1.symm
  have hcf_eq : cfRep (tobogganLayer 0 0 3).dom
      (literalInterpPerm (tobogganLayer 0 0 3).raw (tobogganLayer 0 0 3).wf) = cfRep 3 π :=
    cfRep_congr h3 fun _ ↦ rfl
  change (cfRep (tobogganLayer 0 0 3).dom
    (literalInterpPerm (tobogganLayer 0 0 3).raw (tobogganLayer 0 0 3).wf)).toRaw = _ at hraw
  rw [hcf_eq] at hraw
  unfold cfRep at hraw
  simp only [hπ0_ne, ↓reduceIte, hπsymm0] at hraw
  cases hsub : cfRep 2 (permRestrictOne π) with
  | id m =>
    rw [hsub, NFRep.par_id_id, NFRep.seq_layers_id, NFRep.toRaw_layers, layerListToRaw_nil,
      Layer.toRaw_eq, tobogganLayer_raw] at hraw
    simp only [toboggan] at hraw
    cases hraw
  | layers L Ls =>
    have hlt0 : 0 < (L.shiftUpper 1).height := by
      rw [Layer.height_eq, Layer.shiftUpper_upper]; omega
    rw [hsub, NFRep.par_id_layers, NFRep.seq_single_layers_of_lt _ hlt0, NFRep.toRaw_layers,
      layerListToRaw_cons, tobogganLayer_raw, layerRaw_eq] at hraw
    cases hraw

/-- Counterexample (`main.tex:642` vs Lemma 5): under the verbatim formula,
rule `(R14)` on `σ_{1,2}` does not preserve `literalInterp`. -/
theorem literalInterp_r14_counterexample :
    let lhs : Term symSignature := symGen 1 2
    let rhs : Term symSignature :=
      Term.seq (Term.par (symGen 1 1) (Term.id 1)) (Term.par (Term.id 1) (tobogganTerm 2)) rfl
    literalInterp lhs ≠ literalInterp rhs := by
  intro lhs rhs h
  have hval := (permObj_eq_iff (show lhs.dom = rhs.dom from rfl)).mp h ⟨0, by decide⟩
  have h1 := literalInterpPerm_term_val lhs ⟨0, by decide⟩
  have h2 := literalInterpPerm_term_val rhs
    (finCongr (show lhs.dom = rhs.dom from rfl) ⟨0, by decide⟩)
  exact absurd (h1.symm.trans (hval.trans h2)) (by decide)

/-! ### Example 2 (`ex:examplecf`, `main.tex:662-667`) -/

/-- Verification of Example 2 (`ex:examplecf`, `main.tex:662-667`): the 5-wire term
`(id_1 ⊗ τ_2 ⊗ τ_2) ; (σ_{2,2} ⊗ id_1) ; (σ_{1,2} ⊗ τ_2) ; (id_1 ⊗ σ_{1,2} ⊗ id_1) ;
(id_3 ⊗ τ_2) ; (τ_4 ⊗ id_1)` has the same permutation interpretation as the canonical form
`C⃗^{[0,1,2,3]}_{[2,0,1,0]}([3,4,2,2]) ∈ ⟨Σ₀⟩^cf`. -/
theorem example2_cf :
    let t : Term symSignature :=
      Term.seq
        (Term.seq
          (Term.seq
            (Term.seq
              (Term.seq
                (Term.par (Term.par (Term.id 1) (tobogganTerm 2)) (tobogganTerm 2))
                (Term.par (symGen 2 2) (Term.id 1)) rfl)
              (Term.par (symGen 1 2) (tobogganTerm 2)) rfl)
            (Term.par (Term.par (Term.id 1) (symGen 1 2)) (Term.id 1)) rfl)
          (Term.par (Term.id 3) (tobogganTerm 2)) rfl)
        (Term.par (tobogganTerm 4) (Term.id 1)) rfl
    let c : Term symSignature :=
      Term.seq (tobogganLayer 0 2 3)
        (Term.seq (tobogganLayer 1 0 4)
          (Term.seq (tobogganLayer 2 1 2) (tobogganLayer 3 0 2) rfl) rfl) rfl
    c.IsCanonicalForm ∧ interp t = interp c := by
  refine ⟨?_, ?_⟩
  · exact (Term.isCanonicalForm_iff _).mpr
      (RawTerm.IsCanonicalForm.layers
        (RawTerm.IsCFLayers.cons 0 2 3 (by decide)
          (RawTerm.IsCFLayers.cons 1 0 4 (by decide)
            (RawTerm.IsCFLayers.cons 2 1 2 (by decide)
              (RawTerm.IsCFLayers.single 3 0 2 (by decide)) (by decide))
            (by decide))
          (by decide)))
  · refine interp_eq_of_evalWire rfl fun i hi ↦ ?_
    have hi5 : i < 5 := hi
    match i, hi5 with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide

end Papers.arxiv_2602_11035
