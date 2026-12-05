module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaspars Balodis, "An Optimal Separation
   Between Certificate Complexity and Approximate Degree", arXiv:2608.30351,
   https://arxiv.org/abs/2608.30351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30351.ApproxDegree
public import Papers.arxiv_2608_30351.Defs
public import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Black-box verifiable-puzzle totalization

Formalization of Lemma 2.5 (`lem:totalization`) and its proof in Appendix B (`app:totalization`)
of `arXiv:2608.30351`, combining the `II ⇒ I` totalization of Balodis–Ben-David–Göös–Jain–Kothari
with the cheat-sheet approximate-degree principle of Aaronson–Ben-David–Kothari.

## Main definitions

* `totalizationIndexEquiv`: coordinate layout of `k` base strings in `{0, 1}^m` and `2^k`
  cheat-sheet cells each holding `k` descriptors of length `ℓ'`.
* `totalize`: the total Boolean function on `k * m + 2^k * k * ℓ'` bits.
* `packWitnessPred`: packaging a two-argument witness predicate `BitString m → BitString ℓ' → Bool`
  as a `BooleanFunction (m + ℓ')`.

## Main results

* `totalize_certificateComplexityFor_false_ge`:
  `min (2^k) (min (C_{\bar 0}(F, z)) (C_{\bar 1}(F, z))) ≤ C_0(g)`.
* `totalize_unambiguousOneCertificateComplexity_le`: `UC_1(g) ≤ k * (ℓ' + w)`.
* `totalize_approxDegree_le`: explicit approximate-degree upper bound
  `adeg(g) ≤ (34 * (k + 2) + 1) * (√(6k) + 1) * (34 * (log₂(84k) + 1) + 1) * d`.
* `verifiable_puzzle_totalization`: packaged statement of Lemma 2.5 (`lem:totalization`).
-/

public section

open scoped NNReal

namespace Papers.arxiv_2608_30351

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-! ### Coordinate layout and totalized function -/

/-- Package a predicate on `BitString m × BitString ℓ'` as a `BooleanFunction (m + ℓ')`. -/
def packWitnessPred {m ℓ' : ℕ} (φ : BitString m → BitString ℓ' → Bool) :
    BooleanFunction (m + ℓ') :=
  fun w ↦ φ (fstBits w) (sndBits w)

/-- Pointwise evaluation of `packWitnessPred`. -/
theorem packWitnessPred_apply {m ℓ' : ℕ} (φ : BitString m → BitString ℓ' → Bool)
    (w : BitString (m + ℓ')) :
    packWitnessPred φ w = φ (fstBits w) (sndBits w) := by
  rfl

/-- Coordinate equivalence for the `2^k` cheat-sheet cells, each holding `k` descriptors of
length `ℓ'`. -/
def cellIndexEquiv (k ℓ' : ℕ) :
    ((Fin k → Bool) × Fin k × Fin ℓ') ≃ Fin (2 ^ k * k * ℓ') :=
  ((Equiv.prodCongr (BitString.equivFin k) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _).symm).trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)

/-- Full coordinate equivalence for the cheat-sheet totalization on
`k * m + 2 ^ k * k * ℓ'` bits. -/
def totalizationIndexEquiv (m ℓ' k : ℕ) :
    ((Fin k × Fin m) ⊕ ((Fin k → Bool) × Fin k × Fin ℓ')) ≃ Fin (k * m + 2 ^ k * k * ℓ') :=
  (Equiv.sumCongr finProdFinEquiv (cellIndexEquiv k ℓ')).trans finSumFinEquiv

/-- Extract the `t`-th base input `u^{(t)} ∈ {0, 1}^m`. -/
def baseInput (m ℓ' k : ℕ) (x : BitString (k * m + 2 ^ k * k * ℓ')) (t : Fin k) :
    BitString m :=
  fun i ↦ x (totalizationIndexEquiv m ℓ' k (Sum.inl (t, i)))

/-- Extract the `t`-th descriptor `y_c^{(t)} ∈ {0, 1}^{ℓ'}` in cell `c`. -/
def cellDesc (m ℓ' k : ℕ) (x : BitString (k * m + 2 ^ k * k * ℓ')) (c : Fin k → Bool)
    (t : Fin k) : BitString ℓ' :=
  fun j ↦ x (totalizationIndexEquiv m ℓ' k (Sum.inr (c, t, j)))

/-- Indicator predicate `g_c` that cell `c` contains descriptors accepted by `φ_{c_t}` on all `k`
base inputs. -/
def cellPred {m ℓ' : ℕ} (φ : Bool → BitString m → BitString ℓ' → Bool) (k : ℕ)
    (c : Fin k → Bool) : BooleanFunction (k * m + 2 ^ k * k * ℓ') :=
  fun x ↦ decide (∀ t : Fin k, φ (c t) (baseInput m ℓ' k x t) (cellDesc m ℓ' k x c t) = true)

/-- The totalized cheat-sheet Boolean function `g` on `k * m + 2^k * k * ℓ'` bits. -/
def totalize {m ℓ' : ℕ} (φ : Bool → BitString m → BitString ℓ' → Bool) (k : ℕ) :
    BooleanFunction (k * m + 2 ^ k * k * ℓ') :=
  fun x ↦ decide (∃ c : Fin k → Bool, cellPred φ k c x = true)

/-- Under soundness/completeness, at most one cell predicate `g_c` can accept a given input. -/
theorem cellPred_unique {m ℓ' k : ℕ} {F : PartialBooleanFunction m}
    {φ : Bool → BitString m → BitString ℓ' → Bool}
    (hchar : ∀ u b, F u = some b ↔ ∃ y, φ b u y = true)
    {x : BitString (k * m + 2 ^ k * k * ℓ')} {c c' : Fin k → Bool}
    (hc : cellPred φ k c x = true) (hc' : cellPred φ k c' x = true) : c = c' := by
  funext t
  have h1 : φ (c t) (baseInput m ℓ' k x t) (cellDesc m ℓ' k x c t) = true :=
    (of_decide_eq_true hc) t
  have h2 : φ (c' t) (baseInput m ℓ' k x t) (cellDesc m ℓ' k x c' t) = true :=
    (of_decide_eq_true hc') t
  have hF1 : F (baseInput m ℓ' k x t) = some (c t) := (hchar _ _).2 ⟨_, h1⟩
  have hF2 : F (baseInput m ℓ' k x t) = some (c' t) := (hchar _ _).2 ⟨_, h2⟩
  exact Option.some.inj (hF1.symm.trans hF2)

/-! ### `0`-certificate complexity lower bound -/

/-- **Lemma 2.5 (`lem:totalization`)**, `C₀` lower bound:
`min (2^k) (min (C_{\bar 0}(F, z)) (C_{\bar 1}(F, z))) ≤ C₀(totalize φ k)`. -/
theorem totalize_certificateComplexityFor_false_ge {m ℓ' k : ℕ} (hk : 1 ≤ k)
    {F : PartialBooleanFunction m} {z : BitString m} (hz : F z = none)
    {φ : Bool → BitString m → BitString ℓ' → Bool}
    (hchar : ∀ u b, F u = some b ↔ ∃ y, φ b u y = true) :
    min (2 ^ k) (min (coCertificateComplexityAt F false z) (coCertificateComplexityAt F true z)) ≤
      certificateComplexityFor (totalize φ k) false := by
  classical
  -- Construct the hard `0`-input `x₀` with all `k` base inputs equal to `z`.
  let e := totalizationIndexEquiv m ℓ' k
  let x₀ : BitString (k * m + 2 ^ k * k * ℓ') := fun idx ↦
    match e.symm idx with
    | Sum.inl (_, i) => z i
    | Sum.inr _ => false
  have hbase₀ : ∀ t, baseInput m ℓ' k x₀ t = z := fun t ↦ by
    funext i
    simp [baseInput, x₀, e]
  have hx₀_false : totalize φ k x₀ = false := by
    rw [totalize, decide_eq_false_iff_not]
    rintro ⟨c, hc⟩
    have h0 : φ (c ⟨0, hk⟩) (baseInput m ℓ' k x₀ ⟨0, hk⟩)
        (cellDesc m ℓ' k x₀ c ⟨0, hk⟩) = true := (of_decide_eq_true hc) ⟨0, hk⟩
    rw [hbase₀] at h0
    have hF : F z = some (c ⟨0, hk⟩) := (hchar z (c ⟨0, hk⟩)).2 ⟨_, h0⟩
    rw [hz] at hF
    cases hF
  refine le_trans ?_ (certificateComplexityAt_le_certificateComplexityFor hx₀_false)
  refine le_certificateComplexityAt fun S hS ↦ ?_
  by_contra hlt
  push Not at hlt
  have hltH : #S < 2 ^ k := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt0 : #S < coCertificateComplexityAt F false z :=
    lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have hlt1 : #S < coCertificateComplexityAt F true z :=
    lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  -- Find a cell `c` untouched by `S`.
  let cellOf (idx : Fin (k * m + 2 ^ k * k * ℓ')) : Finset (Fin k → Bool) :=
    match e.symm idx with
    | Sum.inl _ => ∅
    | Sum.inr (c, _, _) => {c}
  let touchedCells : Finset (Fin k → Bool) := S.biUnion cellOf
  have hcard_touched : #touchedCells ≤ #S := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ idx ∈ S, #(cellOf idx)
        ≤ ∑ _idx ∈ S, 1 := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          dsimp only [cellOf]
          cases e.symm idx <;> simp
      _ = #S := by simp
  have hcard_all : #(Finset.univ : Finset (Fin k → Bool)) = 2 ^ k := by simp
  have hne_untouched : (Finset.univ \ touchedCells).Nonempty := by
    refine Finset.card_pos.1 ?_
    have hsub : touchedCells ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, hcard_all]
    omega
  obtain ⟨c, hc_mem⟩ := hne_untouched
  have hc_untouched : c ∉ touchedCells := (Finset.mem_sdiff.1 hc_mem).2
  have hc_disj : ∀ idx ∈ S, ∀ t j, e.symm idx ≠ Sum.inr (c, t, j) := by
    intro idx hidx t j heq
    apply hc_untouched
    refine Finset.mem_biUnion.2 ⟨idx, hidx, ?_⟩
    simp [cellOf, heq]
  -- For each `t`, restrict `S` to base input `t`, obtain a `c t`-completion `u t` and witness.
  have hex_u : ∀ t : Fin k, ∃ u : BitString m,
      (∀ i : Fin m, e (Sum.inl (t, i)) ∈ S → u i = z i) ∧
      ∃ y : BitString ℓ', φ (c t) u y = true := by
    intro t
    let St : Finset (Fin m) := Finset.univ.filter fun i ↦ e (Sum.inl (t, i)) ∈ S
    have hSt_le : #St ≤ #S := by
      have hinj : Set.InjOn (fun i : Fin m ↦ e (Sum.inl (t, i))) (St : Set (Fin m)) :=
        fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (e.injective h))).2
      have hsub : St.image (fun i : Fin m ↦ e (Sum.inl (t, i))) ⊆ S := by
        intro idx hidx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hidx
        exact (Finset.mem_filter.1 hi).2
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hρA : Agrees (restrict z St) z := agrees_restrict_iff.2 fun _ _ ↦ rfl
    have hρsize : size (restrict z St) < coCertificateComplexityAt F (c t) z := by
      rw [size, support_restrict]
      cases hct : c t
      · exact lt_of_le_of_lt hSt_le hlt0
      · exact lt_of_le_of_lt hSt_le hlt1
    obtain ⟨u, huA, huF⟩ := exists_completion_of_lt_coCertificateComplexityAt hρA hρsize
    obtain ⟨y, hy⟩ := (hchar u (c t)).1 huF
    refine ⟨u, fun i hi ↦ ?_, y, hy⟩
    exact agrees_restrict_iff.1 huA i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
  choose u hu_agree y hy using hex_u
  -- Assemble the `1`-completion `x'` agreeing with `x₀` on `S`.
  let x' : BitString (k * m + 2 ^ k * k * ℓ') := fun idx ↦
    match e.symm idx with
    | Sum.inl (t, i) => u t i
    | Sum.inr (c', t, j) => if c' = c then y t j else false
  have hx'_agree : ∀ idx ∈ S, x' idx = x₀ idx := by
    intro idx hidx
    dsimp only [x', x₀]
    cases hsym : e.symm idx with
    | inl p =>
      rcases p with ⟨t, i⟩
      have hidx' : e (Sum.inl (t, i)) ∈ S := by
        rw [← hsym, Equiv.apply_symm_apply]
        exact hidx
      exact hu_agree t i hidx'
    | inr q =>
      rcases q with ⟨c', t, j⟩
      have hne : c' ≠ c := fun hcc ↦ hc_disj idx hidx t j (by rw [hsym, hcc])
      simp [hne]
  have hx'_true : totalize φ k x' = true := by
    rw [totalize, decide_eq_true_iff]
    refine ⟨c, decide_eq_true fun t ↦ ?_⟩
    have hb : baseInput m ℓ' k x' t = u t := by
      funext i
      simp [baseInput, x', e]
    have hd : cellDesc m ℓ' k x' c t = y t := by
      funext j
      simp [cellDesc, x', e]
    rw [hb, hd]
    exact hy t
  have hsame : totalize φ k x' = totalize φ k x₀ := hS x' hx'_agree
  rw [hx'_true, hx₀_false] at hsame
  cases hsame

/-! ### Unambiguous `1`-certificate complexity upper bound -/

/-- **Lemma 2.5 (`lem:totalization`)**, `UC₁` upper bound: under descriptor persistence of width
`≤ w`, `UC₁(totalize φ k) ≤ k * (ℓ' + w)`. -/
theorem totalize_unambiguousOneCertificateComplexity_le {m ℓ' w k : ℕ}
    {F : PartialBooleanFunction m}
    {φ : Bool → BitString m → BitString ℓ' → Bool}
    (hchar : ∀ u b, F u = some b ↔ ∃ y, φ b u y = true)
    (I : Bool → BitString ℓ' → Finset (Fin m))
    (hIcard : ∀ b y, #(I b y) ≤ w)
    (hpersist : ∀ b u u' y, φ b u y = true → (∀ i ∈ I b y, u' i = u i) → φ b u' y = true) :
    unambiguousOneCertificateComplexity (totalize φ k) ≤ k * (ℓ' + w) := by
  classical
  let e := totalizationIndexEquiv m ℓ' k
  -- For a cell address `c` and input `x`, define the canonical coordinate set reading cell `c`
  -- and the persistent sets `I (c t) (y_c^{(t)})` in each base input `t`.
  let certSet (c : Fin k → Bool) (x : BitString (k * m + 2 ^ k * k * ℓ')) :
      Finset (Fin (k * m + 2 ^ k * k * ℓ')) :=
    (Finset.univ.biUnion fun p : Fin k × Fin ℓ' ↦ {e (Sum.inr (c, p.1, p.2))}) ∪
    (Finset.univ.biUnion fun t : Fin k ↦
      (I (c t) (cellDesc m ℓ' k x c t)).image fun i ↦ e (Sum.inl (t, i)))
  have hcertSet_card : ∀ c x, #(certSet c x) ≤ k * (ℓ' + w) := by
    intro c x
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : #(Finset.univ.biUnion fun p : Fin k × Fin ℓ' ↦ {e (Sum.inr (c, p.1, p.2))}) ≤
        k * ℓ' := by
      refine Finset.card_biUnion_le.trans ?_
      simp
    have h2 : #(Finset.univ.biUnion fun t : Fin k ↦
        (I (c t) (cellDesc m ℓ' k x c t)).image fun i ↦ e (Sum.inl (t, i))) ≤ k * w := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ t : Fin k, #((I (c t) (cellDesc m ℓ' k x c t)).image fun i ↦ e (Sum.inl (t, i)))
          ≤ ∑ t : Fin k, #(I (c t) (cellDesc m ℓ' k x c t)) :=
            Finset.sum_le_sum fun t _ ↦ Finset.card_image_le
        _ ≤ ∑ _t : Fin k, w := Finset.sum_le_sum fun t _ ↦ hIcard _ _
        _ = k * w := by simp
    have hsum : k * ℓ' + k * w = k * (ℓ' + w) := by ring
    omega
  -- Map each `1`-input `x` to its canonical partial assignment `ρ(x)`.
  let canonCert (x : BitString (k * m + 2 ^ k * k * ℓ')) :
      QueryComplexity.PartialAssignment (k * m + 2 ^ k * k * ℓ') :=
    if h : ∃ c : Fin k → Bool, cellPred φ k c x = true then
      restrict x (certSet h.choose x)
    else
      restrict x ∅
  let U : Finset (QueryComplexity.PartialAssignment (k * m + 2 ^ k * k * ℓ')) :=
    (Finset.univ.filter fun x ↦ totalize φ k x = true).image canonCert
  refine unambiguousOneCertificateComplexity_le (U := U) (isUnambiguousOneCover_iff.2 ⟨?_, ?_⟩)
  · -- Every `ρ ∈ U` has size `≤ k * (ℓ' + w)` and forces `totalize φ k = true`.
    intro ρ hρ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hρ
    have hgx : totalize φ k x = true := (Finset.mem_filter.1 hx).2
    have hex : ∃ c : Fin k → Bool, cellPred φ k c x = true := of_decide_eq_true hgx
    simp only [canonCert, hex, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · rw [size, support_restrict]
      exact hcertSet_card _ x
    · intro x' hx'
      set c := hex.choose
      have hc : cellPred φ k c x = true := hex.choose_spec
      have hagree := agrees_restrict_iff.1 hx'
      rw [totalize, decide_eq_true_iff]
      refine ⟨c, decide_eq_true fun t ↦ ?_⟩
      have hdesc : cellDesc m ℓ' k x' c t = cellDesc m ℓ' k x c t := by
        funext j
        apply hagree
        refine Finset.mem_union_left _ ?_
        exact Finset.mem_biUnion.2 ⟨(t, j), Finset.mem_univ _, Finset.mem_singleton_self _⟩
      rw [hdesc]
      refine hpersist (c t) (baseInput m ℓ' k x t) (baseInput m ℓ' k x' t)
        (cellDesc m ℓ' k x c t) ((of_decide_eq_true hc) t) fun i hi ↦ ?_
      apply hagree
      refine Finset.mem_union_right _ ?_
      exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩
  · -- Unambiguity: every `1`-input `x'` agrees with `canonCert x'` and with no other `ρ ∈ U`.
    intro x' hx'
    have hex' : ∃ c : Fin k → Bool, cellPred φ k c x' = true := of_decide_eq_true hx'
    refine ⟨canonCert x', ⟨Finset.mem_image.2 ⟨x', Finset.mem_filter.2 ⟨Finset.mem_univ x', hx'⟩,
      rfl⟩, ?_⟩, ?_⟩
    · simp only [canonCert, hex', ↓reduceDIte, agrees_restrict_iff]
      intro _ _
      exact trivial
    · rintro ρ ⟨hρU, hAx'⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hρU
      have hgx : totalize φ k x = true := (Finset.mem_filter.1 hx).2
      have hex : ∃ c : Fin k → Bool, cellPred φ k c x = true := of_decide_eq_true hgx
      simp only [canonCert, hex, hex', ↓reduceDIte] at hAx' ⊢
      set c := hex.choose
      set c' := hex'.choose
      have hc : cellPred φ k c x = true := hex.choose_spec
      have hc' : cellPred φ k c' x' = true := hex'.choose_spec
      have hagree := agrees_restrict_iff.1 hAx'
      -- Agreement on `certSet c x` forces `cellPred φ k c x' = true`, hence `c = c'`.
      have hdesc : ∀ t, cellDesc m ℓ' k x' c t = cellDesc m ℓ' k x c t := fun t ↦ by
        funext j
        apply hagree
        refine Finset.mem_union_left _ ?_
        exact Finset.mem_biUnion.2 ⟨(t, j), Finset.mem_univ _, Finset.mem_singleton_self _⟩
      have hcx' : cellPred φ k c x' = true := by
        refine decide_eq_true fun t ↦ ?_
        rw [hdesc t]
        refine hpersist (c t) (baseInput m ℓ' k x t) (baseInput m ℓ' k x' t)
          (cellDesc m ℓ' k x c t) ((of_decide_eq_true hc) t) fun i hi ↦ ?_
        apply hagree
        refine Finset.mem_union_right _ ?_
        exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩
      have hceq : c = c' := cellPred_unique hchar hcx' hc'
      -- Since `c = c'` and cell `c` matches, `certSet c x = certSet c' x'`.
      have hset : certSet c x = certSet c' x' := by
        rw [← hceq]
        simp only [certSet, hdesc]
      funext idx
      simp only [QueryComplexity.restrict]
      rw [hset]
      split_ifs with hmem
      · rw [← hset] at hmem
        exact congrArg some (hagree idx hmem).symm
      · rfl

/-! ### Approximate-degree upper bound -/

/-- Explicit degree overhead factor in Lemma 2.5 (`lem:totalization`) as a function of `k`. -/
@[expose] def totalizeDegFactor (k : ℕ) : ℕ :=
  (34 * (k + 2) + 1) * ((Nat.sqrt (6 * k) + 1) * (34 * (Nat.log 2 (84 * k) + 1) + 1))

/-- **Lemma 2.5 (`lem:totalization`)**, approximate-degree upper bound:
if `adeg(φ_0), adeg(φ_1) ≤ d` and `k ≥ 1`, then
`adeg(totalize φ k) ≤ totalizeDegFactor k * d`. -/
theorem totalize_approxDegree_le {m ℓ' k d : ℕ} (hk : 1 ≤ k)
    {F : PartialBooleanFunction m}
    {φ : Bool → BitString m → BitString ℓ' → Bool}
    (hchar : ∀ u b, F u = some b ↔ ∃ y, φ b u y = true)
    (hdeg : ∀ b : Bool, approxDegree (1 / 3) (packWitnessPred (φ b)) ≤ d) :
    approxDegree (1 / 3) (totalize φ k) ≤ totalizeDegFactor k * d := by
  let e := totalizationIndexEquiv m ℓ' k
  set Dcell := (Nat.sqrt (6 * k) + 1) * (34 * (Nat.log 2 (84 * k) + 1) + 1) * d
  -- Step 1: Bound `adeg(cellPred φ k c) ≤ Dcell` via Lemma 2.4(2).
  have hcell_deg : ∀ c : Fin k → Bool, approxDegree (1 / 3) (cellPred φ k c) ≤ Dcell := by
    intro c
    let g_conj : Fin k → BooleanFunction (k * m + 2 ^ k * k * ℓ') :=
      fun t x ↦ φ (c t) (baseInput m ℓ' k x t) (cellDesc m ℓ' k x c t)
    have hconj_deg : ∀ t : Fin k, approxDegree (1 / 3) (g_conj t) ≤ d := by
      intro t
      let σ : Fin (m + ℓ') → Fin (k * m + 2 ^ k * k * ℓ') :=
        Fin.addCases (fun i ↦ e (Sum.inl (t, i))) (fun j ↦ e (Sum.inr (c, t, j)))
      have hre : g_conj t = fun x ↦ packWitnessPred (φ (c t)) (fun idx ↦ x (σ idx)) := by
        funext x
        simp only [g_conj, packWitnessPred]
        congr 1
        · funext i
          simp [fstBits, baseInput, σ, e, Fin.addCases_left]
        · funext j
          simp [sndBits, cellDesc, σ, e, Fin.addCases_right]
      rw [hre]
      exact (approxDegree_comp_reindex σ (packWitnessPred (φ (c t)))).trans (hdeg (c t))
    exact approxDegree_and_bounded hk hconj_deg
  -- Step 2: Boost each `cellPred φ k c` to error `(1 / 2) ^ (k + 2)` via Lemma 2.4(1).
  have hboost : ∀ c : Fin k → Bool,
      ∃ p : BitString (k * m + 2 ^ k * k * ℓ') → ℝ,
        p ∈ lowDegree ℝ (Fin (k * m + 2 ^ k * k * ℓ')) ((34 * (k + 2) + 1) * Dcell) ∧
        ∀ x, |p x - bitVal ℝ (cellPred φ k c x)| ≤ (1 / 2 : ℝ) ^ (k + 2) := by
    intro c
    obtain ⟨q, hq, hqapp⟩ :=
      exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := cellPred φ k c)
    have hqapp' : ∀ x, |q x - bitVal ℝ (cellPred φ k c x)| ≤ 1 / 3 := fun x ↦ by
      have hx := hqapp x
      norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hx
      exact hx
    have hqI : ∀ x, q x ∈ Set.Icc (-(1 / 3 : ℝ)) (4 / 3) := fun x ↦ by
      have habs := abs_le.1 (hqapp' x)
      cases hval : cellPred φ k c x <;> rw [hval] at habs <;>
        simp only [bitVal_false, bitVal_true] at habs <;>
        constructor <;> linarith [habs.1, habs.2]
    obtain ⟨p, hpdeg, _, hperr⟩ :=
      error_reduction_pow_two (lowDegree_mono (hcell_deg c) hq) hqapp' hqI (k + 2)
    exact ⟨p, hpdeg, hperr⟩
  choose p hpdeg hperr using hboost
  -- Step 3: Sum over all `2^k` cells; mutual exclusivity gives error `≤ 1/4 ≤ 1/3`.
  let P : BitString (k * m + 2 ^ k * k * ℓ') → ℝ := fun x ↦ ∑ c : Fin k → Bool, p c x
  have hPdeg : P ∈ lowDegree ℝ (Fin (k * m + 2 ^ k * k * ℓ')) (totalizeDegFactor k * d) := by
    have hPeq : P = ∑ c : Fin k → Bool, p c := by
      funext x
      simp [P, Finset.sum_apply]
    have hdeg_eq : (34 * (k + 2) + 1) * Dcell = totalizeDegFactor k * d := by
      simp only [Dcell, totalizeDegFactor]
      ring
    rw [hPeq, ← hdeg_eq]
    exact sum_mem_lowDegree _ fun c _ ↦ hpdeg c
  refine approxDegree_le_of_mem_lowDegree hPdeg fun x ↦ ?_
  have hsum_bits : bitVal ℝ (totalize φ k x) = ∑ c : Fin k → Bool, bitVal ℝ (cellPred φ k c x) := by
    by_cases hex : ∃ c : Fin k → Bool, cellPred φ k c x = true
    · obtain ⟨c₀, hc₀⟩ := hex
      rw [totalize, decide_eq_true ⟨c₀, hc₀⟩, bitVal_true]
      symm
      rw [Finset.sum_eq_single c₀]
      · simp [hc₀]
      · intro c _ hne
        have hcf : cellPred φ k c x = false := by
          cases hval : cellPred φ k c x
          · rfl
          · exact absurd (cellPred_unique hchar hval hc₀) hne
        simp [hcf]
      · intro h
        exact absurd (Finset.mem_univ c₀) h
    · rw [totalize, decide_eq_false hex, bitVal_false]
      symm
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hcf : cellPred φ k c x = false := by
        cases hval : cellPred φ k c x
        · rfl
        · exact absurd ⟨c, hval⟩ hex
      simp [hcf]
  rw [hsum_bits]
  have hdiff : P x - ∑ c : Fin k → Bool, bitVal ℝ (cellPred φ k c x) =
      ∑ c : Fin k → Bool, (p c x - bitVal ℝ (cellPred φ k c x)) := by
    simp [P, Finset.sum_sub_distrib]
  rw [hdiff]
  calc |∑ c : Fin k → Bool, (p c x - bitVal ℝ (cellPred φ k c x))|
      ≤ ∑ c : Fin k → Bool, |p c x - bitVal ℝ (cellPred φ k c x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin k → Bool, (1 / 2 : ℝ) ^ (k + 2) :=
        Finset.sum_le_sum fun c _ ↦ hperr c x
    _ = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 2) := by simp
    _ = 1 / 4 := by
        rw [one_div_pow, pow_add]
        have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp
        norm_num
    _ ≤ ((1 / 3 : ℝ≥0) : ℝ) := by norm_num

/-- **Lemma 2.5 (`lem:totalization`)**: Verifiable-puzzle totalization packaging all three bounds
(`C₀(g)`, `UC₁(g)`, and `adeg(g)`) on the total function `g = totalize φ k` of arity
`k * m + 2^k * k * ℓ'`. -/
theorem verifiable_puzzle_totalization {m ℓ' w k d : ℕ} (hk : 1 ≤ k)
    {F : PartialBooleanFunction m} {z : BitString m} (hz : F z = none)
    {φ : Bool → BitString m → BitString ℓ' → Bool}
    (hchar : ∀ u b, F u = some b ↔ ∃ y, φ b u y = true)
    (I : Bool → BitString ℓ' → Finset (Fin m))
    (hIcard : ∀ b y, #(I b y) ≤ w)
    (hpersist : ∀ b u u' y, φ b u y = true → (∀ i ∈ I b y, u' i = u i) → φ b u' y = true)
    (hdeg : ∀ b : Bool, approxDegree (1 / 3) (packWitnessPred (φ b)) ≤ d) :
    ∃ g : BooleanFunction (k * m + 2 ^ k * k * ℓ'),
      min (2 ^ k) (min (coCertificateComplexityAt F false z)
        (coCertificateComplexityAt F true z)) ≤ certificateComplexityFor g false ∧
      unambiguousOneCertificateComplexity g ≤ k * (ℓ' + w) ∧
      approxDegree (1 / 3) g ≤ totalizeDegFactor k * d :=
  ⟨totalize φ k,
    totalize_certificateComplexityFor_false_ge hk hz hchar,
    totalize_unambiguousOneCertificateComplexity_le hchar I hIcard hpersist,
    totalize_approxDegree_le hk hchar hdeg⟩

/-- `168 * ℓ ≤ 2 ^ (3 * ℓ)` for all `ℓ ≥ 5`. -/
private theorem mul_168_le_pow_three_mul {ℓ : ℕ} (hℓ : 5 ≤ ℓ) : 168 * ℓ ≤ 2 ^ (3 * ℓ) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (3 * (k + 1)) = 8 * 2 ^ (3 * k) := by
      rw [show 3 * (k + 1) = 3 * k + 3 by ring, pow_add]
      ring
    rw [hpow]
    omega

/-- Cubic upper bound `totalizeDegFactor (2 * ℓ) ≤ 30000 * ℓ ^ 3` for `ℓ ≥ 5`. -/
theorem totalizeDegFactor_two_mul_le {ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    totalizeDegFactor (2 * ℓ) ≤ 30000 * ℓ ^ 3 := by
  unfold totalizeDegFactor
  have h1 : 34 * (2 * ℓ + 2) + 1 ≤ 82 * ℓ := by omega
  have hsqrt : Nat.sqrt (6 * (2 * ℓ)) ≤ 2 * ℓ := by
    by_contra hgt
    push Not at hgt
    have hge : (2 * ℓ + 1) ^ 2 ≤ Nat.sqrt (6 * (2 * ℓ)) ^ 2 := Nat.pow_le_pow_left hgt 2
    have hle : Nat.sqrt (6 * (2 * ℓ)) ^ 2 ≤ 6 * (2 * ℓ) := by
      simpa [sq] using Nat.sqrt_le (6 * (2 * ℓ))
    nlinarith
  have h2 : Nat.sqrt (6 * (2 * ℓ)) + 1 ≤ 3 * ℓ := by omega
  have hlog : Nat.log 2 (84 * (2 * ℓ)) ≤ 3 * ℓ := by
    by_contra hgt
    push Not at hgt
    have hpow := Nat.pow_log_le_self 2 (show 84 * (2 * ℓ) ≠ 0 by omega)
    have h1' : 2 ^ (3 * ℓ + 1) ≤ 2 ^ Nat.log 2 (84 * (2 * ℓ)) :=
      Nat.pow_le_pow_right (by norm_num) hgt
    have h2' := mul_168_le_pow_three_mul hℓ
    have h3' : 2 ^ (3 * ℓ + 1) = 2 * 2 ^ (3 * ℓ) := by rw [pow_succ]; ring
    omega
  have h3 : 34 * (Nat.log 2 (84 * (2 * ℓ)) + 1) + 1 ≤ 109 * ℓ := by omega
  have h23 : (Nat.sqrt (6 * (2 * ℓ)) + 1) * (34 * (Nat.log 2 (84 * (2 * ℓ)) + 1) + 1) ≤
      (3 * ℓ) * (109 * ℓ) := Nat.mul_le_mul h2 h3
  calc (34 * (2 * ℓ + 2) + 1) *
        ((Nat.sqrt (6 * (2 * ℓ)) + 1) * (34 * (Nat.log 2 (84 * (2 * ℓ)) + 1) + 1))
      ≤ (82 * ℓ) * ((3 * ℓ) * (109 * ℓ)) := Nat.mul_le_mul h1 h23
    _ = 26814 * ℓ ^ 3 := by ring
    _ ≤ 30000 * ℓ ^ 3 := by nlinarith [pow_nonneg (Nat.zero_le ℓ) 3]

end Papers.arxiv_2608_30351
