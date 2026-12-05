module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Petrović, "How far is
   Kolmogorov-Loveland randomness from Martin-Löf randomness?", arXiv:2610.13585 (v1),
   https://arxiv.org/abs/2610.13585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13585.PartialMeasures

/-!
# Literal Section 3 Counterexamples (`arXiv:2610.13585v1`)

Formalizes the literal Section 3 construction from Tomislav Petrović, *"How far is
Kolmogorov-Loveland randomness from Martin-Löf randomness?"* (`arXiv:2610.13585v1`), exhibits
explicit counterexamples under standard Lean axioms refuting the literal claims `\label{cl_v}` and
`\label{cl_indstep}`, and establishes the sharp stopped-martingale repair.

## Main declarations

- `runningMaxCap`, `litWeightedCap`, `wordSubsetClopenBool`, `litFQ`, `LitAssumpH`, `LitAllH`:
  running-supremum capital, literal weighted capital `C_n`, clopen cylinder inclusion test, and
  literal Section 3 recursion `(F, Q)` and assumptions `H`.
- `idEncoding`, `ceMu0`, `ceMu1`, `ceMu2`, `ceMeas`, `ceSeq`, `nonvacuity_ceLitSetup`,
  `not_claim_cl_v_literal`, `not_claim_cl_indstep_literal`: computable counterexample witnessing
  failure of the literal `\label{cl_v}` (`C_2(b') = 7/4 < 2` with `C_2(b'0) = 2`,
  `C_2(b'1) = 9/4`) and divergence of `litFQ`.
- `stoppedCap`, `repairedWeightedCap`, `repaired_cl_v`, `RepairedAssumpH`, `RepairedAllH`,
  `repairedFQ`, `partrec_repairedFQ`, `repaired_cl_indstep`, `repaired_cl_H`: stopped-martingale
  repair freezing each term at threshold `2 / q_i` and verifying computability, `repaired_cl_v`,
  `repaired_cl_indstep`, and `repaired_cl_H`.

## Source correspondence

Corresponds to `KLR=_EMLR.tex` Section 3 (`L199-301`),
specifically `L200`, `L214-252`, `\label{cl_H}` (`L253-259`), `\label{cl_v}` (`L261-265`), and
`\label{cl_indstep}` (`L281-300`).

## Formalization Notes

In `KLR=_EMLR.tex` (`L224`, `L261-285`), using the running supremum
`\hat μ_i` inside `C_n` fails the martingale identity `(C_i(b'0) + C_i(b'1)) / 2 = C_i(b')`,
refuting `\label{cl_v}` (`not_claim_cl_v_literal`) and `\label{cl_indstep}`
(`not_claim_cl_indstep_literal`). Replacing `\hat μ_i` in `C_n` by the stopped martingale
`stoppedCap (μ i) (2 / q_i)` and enforcing `b.length < b''.length` in the search restores
`\label{cl_v}` (`repaired_cl_v`), `\label{cl_indstep}` (`repaired_cl_indstep`), and `\label{cl_H}`
(`repaired_cl_H`).
-/

public section

namespace Papers.arxiv_2610_13585

open Computability

section PrivateHelpers

/-- Domain equivalence between `μ.capital` and `μ.toFun`. -/
lemma ratCapital_dom_iff (μ : RatPartialMeasure) (s : List Bool) :
    (μ.capital s).Dom ↔ (μ.toFun s).Dom := by
  rw [Part.dom_iff_mem, Part.dom_iff_mem]
  constructor
  · rintro ⟨q, hq⟩
    rcases RatPartialMeasure.mem_capital_iff.mp hq with ⟨r, hr, -⟩
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨(2 : ℚ) ^ s.length * r, RatPartialMeasure.mem_capital_iff.mpr ⟨r, hr, rfl⟩⟩

/-- Rational capital at the empty word is `1`. -/
lemma ratCapital_nil (μ : RatPartialMeasure) : μ.capital [] = Part.some 1 :=
  Part.eq_some_iff.mpr (RatPartialMeasure.mem_capital_iff.mpr ⟨1, μ.nil_eq_one, by simp⟩)

/-- Martingale average identity for rational partial measures. -/
lemma ratCapital_sibling_avg {μ : RatPartialMeasure} {a : List Bool}
    (h0 : (μ.toFun (a ++ [false])).Dom) {v v₀ v₁ : ℚ}
    (hv : v ∈ μ.capital a) (hv₀ : v₀ ∈ μ.capital (a ++ [false]))
    (hv₁ : v₁ ∈ μ.capital (a ++ [true])) : (v₀ + v₁) / 2 = v := by
  have ha := μ.parent_dom a false h0
  have h1 := μ.sibling_dom a false h0
  rcases RatPartialMeasure.mem_capital_iff.mp hv with ⟨r, hr, rfl⟩
  rcases RatPartialMeasure.mem_capital_iff.mp hv₀ with ⟨r₀, hr₀, rfl⟩
  rcases RatPartialMeasure.mem_capital_iff.mp hv₁ with ⟨r₁, hr₁, rfl⟩
  have madd := μ.sibling_add a ha h0 h1
  rw [Part.get_eq_of_mem hr ha, Part.get_eq_of_mem hr₀ h0, Part.get_eq_of_mem hr₁ h1] at madd
  simp only [List.length_append, List.length_singleton, pow_succ]
  rw [madd]
  ring

/-- Computability of rational `≤` branching. -/
lemma computable_rat_ite_le {α : Type*} [Primcodable α] {a b : α → ℚ}
    (ha : Computable a) (hb : Computable b) :
    Computable fun x ↦ if a x ≤ b x then true else false := by
  obtain ⟨fle, hfle, hfle_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  refine (hfle.comp (ha.pair hb)).of_eq fun x ↦ ?_
  have hiff : fle (a x, b x) = true ↔ a x ≤ b x := Eq.to_iff (congr_fun hfle_eq (a x, b x)).symm
  by_cases h : a x ≤ b x
  · simp [hiff.mpr h, h]
  · simp [Bool.eq_false_iff.mpr fun ht ↦ h (hiff.mp ht), h]

private lemma computable_rat_max {α : Type*} [Primcodable α] {a b : α → ℚ}
    (ha : Computable a) (hb : Computable b) : Computable fun x ↦ max (a x) (b x) := by
  refine (Computable.cond (computable_rat_ite_le ha hb) hb ha).of_eq fun x ↦ ?_
  by_cases h : a x ≤ b x
  · simp [h]
  · simp [h, le_of_not_ge h]

private lemma partrec_rat_ite_le {α σ : Type*} [Primcodable α] [Primcodable σ]
    {a b : α → ℚ} {f g : α →. σ} (ha : Computable a) (hb : Computable b)
    (hf : Partrec f) (hg : Partrec g) :
    Partrec fun x ↦ if a x ≤ b x then f x else g x := by
  refine (Partrec.cond (computable_rat_ite_le ha hb) hf hg).of_eq fun x ↦ ?_
  by_cases h : a x ≤ b x <;> simp [h]

/-- Partial computability of rational `<` branching. -/
lemma partrec_rat_ite_lt {α σ : Type*} [Primcodable α] [Primcodable σ]
    {a b : α → ℚ} {f g : α →. σ} (ha : Computable a) (hb : Computable b)
    (hf : Partrec f) (hg : Partrec g) :
    Partrec fun x ↦ if a x < b x then f x else g x := by
  obtain ⟨flt, hflt, hflt_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  refine (Partrec.cond (hflt.comp (ha.pair hb)) hf hg).of_eq fun x ↦ ?_
  have hiff : flt (a x, b x) = true ↔ a x < b x := Eq.to_iff (congr_fun hflt_eq (a x, b x)).symm
  by_cases h : a x < b x
  · simp [hiff.mpr h, h]
  · simp [Bool.eq_false_iff.mpr fun ht ↦ h (hiff.mp ht), h]

/-- Parameterized partial computability of `RatPartialMeasure.capital`. -/
lemma partrec_ratCapital {α : Type*} [Primcodable α] {μ : α → RatPartialMeasure}
    (hμ : Partrec fun p : α × List Bool ↦ (μ p.1).toFun p.2) :
    Partrec fun p : α × List Bool ↦ (μ p.1).capital p.2 := by
  have hpow : Computable₂ (fun (p : α × List Bool) (_ : ℚ) ↦ (2 : ℚ) ^ p.2.length) :=
    Computable₂.mk <| computable_rat_pow.comp (Computable.const 2)
      (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))
  have hmul : Computable₂ (fun (p : α × List Bool) (q : ℚ) ↦ (2 : ℚ) ^ p.2.length * q) :=
    Computable₂.mk <| computable_rat_mul.comp (hpow.comp Computable.fst Computable.snd)
      Computable.snd
  exact (Partrec.map hμ hmul).of_eq fun p ↦ by rw [RatPartialMeasure.capital_def]

private lemma two_pow_le_binaryWordEquiv_symm (w : List Bool) :
    2 ^ w.length - 1 ≤ binaryWordEquiv.symm w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ zero_lt_two
    rw [List.length_cons, pow_succ', binaryWordEquiv_symm_cons]
    cases b <;> simp <;> omega

private lemma nat_pair_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Nat.pair a₁ b₁ ≤ Nat.pair a₂ b₂ := by
  simp only [Nat.pair]
  split_ifs with h₁ h₂ h₂
  · exact Nat.add_le_add (Nat.mul_le_mul hb hb) ha
  · have hle2 : b₂ ≤ a₂ := not_lt.mp h₂
    have hle1 : b₁ ≤ a₂ := le_trans hb hle2
    rcases Nat.eq_or_lt_of_le hle1 with h_eq | hlt
    · have : a₁ < b₁ := h₁
      rw [← h_eq]
      have : b₁ * b₁ ≤ b₁ * b₁ := le_rfl
      omega
    · have hsq : (b₁ + 1) * (b₁ + 1) ≤ a₂ * a₂ := Nat.mul_le_mul hlt hlt
      have : b₁ * b₁ + a₁ < (b₁ + 1) * (b₁ + 1) := by nlinarith
      omega
  · have hlt : a₁ + 1 ≤ b₂ := lt_of_le_of_lt ha h₂
    have hsq : (a₁ + 1) * (a₁ + 1) ≤ b₂ * b₂ := Nat.mul_le_mul hlt hlt
    have : a₁ * a₁ + a₁ + b₁ < (a₁ + 1) * (a₁ + 1) := by nlinarith [not_lt.mp h₁]
    omega
  · have hle : b₁ ≤ a₁ := not_lt.mp h₁
    have hle2 : b₂ ≤ a₂ := not_lt.mp h₂
    have h1' : a₁ * a₁ ≤ a₂ * a₂ := Nat.mul_le_mul ha ha
    omega

end PrivateHelpers

section RunningMaxAndLitWeightedCap

private def runningMaxCapPrefix (μ : RatPartialMeasure) (b : List Bool) : ℕ → Part ℚ
  | 0 => μ.capital []
  | k + 1 => (runningMaxCapPrefix μ b k).bind fun r ↦
    (μ.capital (b.take (k + 1))).map fun c ↦ max r c

/-- Running-supremum capital `\hat μ(b) = sup_{ℓ ≤ |b|} \dot μ(b[0:ℓ])` (`L200`). -/
def runningMaxCap (μ : RatPartialMeasure) (b : List Bool) : Part ℚ :=
  runningMaxCapPrefix μ b b.length

private lemma runningMaxCapPrefix_eq_of_isPrefix (μ : RatPartialMeasure) {a b : List Bool}
    (hab : a <+: b) : ∀ k ≤ a.length, runningMaxCapPrefix μ a k = runningMaxCapPrefix μ b k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hka := Nat.le_of_succ_le hk
    rw [runningMaxCapPrefix, runningMaxCapPrefix, ih hka]
    obtain ⟨t, rfl⟩ := hab
    rw [List.take_append_of_le_length hk]

/-- Base value of `runningMaxCap` at `[]`. -/
@[simp, grind =]
lemma runningMaxCap_nil (μ : RatPartialMeasure) : runningMaxCap μ [] = Part.some 1 := by
  rw [runningMaxCap, List.length_nil, runningMaxCapPrefix, ratCapital_nil]

/-- Step equation for `runningMaxCap` on `a ++ [v]`. -/
lemma runningMaxCap_append_singleton (μ : RatPartialMeasure) (a : List Bool) (v : Bool) :
    runningMaxCap μ (a ++ [v]) =
      (runningMaxCap μ a).bind fun r ↦ (μ.capital (a ++ [v])).map fun c ↦ max r c := by
  rw [runningMaxCap, List.length_append, List.length_singleton, runningMaxCapPrefix,
    ← runningMaxCapPrefix_eq_of_isPrefix μ (List.prefix_append a [v]) a.length le_rfl,
    List.take_of_length_le (by simp)]
  rfl

/-- Domain characterization for `runningMaxCap`. -/
theorem runningMaxCap_dom_iff (μ : RatPartialMeasure) (b : List Bool) :
    (runningMaxCap μ b).Dom ↔ (μ.toFun b).Dom := by
  induction b using List.reverseRecOn with
  | nil => simp [μ.nil_eq_one.1]
  | append_singleton a v ih =>
    rw [runningMaxCap_append_singleton]
    constructor
    · intro h
      obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp h
      rw [Part.mem_bind_iff] at hq
      obtain ⟨r, -, hc⟩ := hq
      rw [Part.mem_map_iff] at hc
      obtain ⟨c', hc', -⟩ := hc
      exact (ratCapital_dom_iff μ (a ++ [v])).mp hc'.1
    · intro h
      have hca : (runningMaxCap μ a).Dom := ih.mpr (μ.parent_dom a v h)
      have hcv : (μ.capital (a ++ [v])).Dom := (ratCapital_dom_iff μ (a ++ [v])).mpr h
      exact Part.dom_iff_mem.mpr ⟨_, Part.mem_bind_iff.mpr
        ⟨_, Part.get_mem hca, (Part.mem_map_iff _).mpr ⟨_, Part.get_mem hcv, rfl⟩⟩⟩

/-- Every value of `runningMaxCap` is at least `1`. -/
lemma runningMaxCap_ge_one {μ : RatPartialMeasure} {b : List Bool} {q : ℚ}
    (hq : q ∈ runningMaxCap μ b) : 1 ≤ q := by
  induction b using List.reverseRecOn generalizing q with
  | nil => rw [runningMaxCap_nil, Part.mem_some_iff] at hq; subst hq; exact le_rfl
  | append_singleton a v ih =>
    rw [runningMaxCap_append_singleton, Part.mem_bind_iff] at hq
    obtain ⟨r, hr, hc⟩ := hq
    rw [Part.mem_map_iff] at hc
    obtain ⟨c, _, rfl⟩ := hc
    exact (ih hr).trans (le_max_left r c)

/-- `runningMaxCap` is monotone under the prefix order `<+:`. -/
theorem runningMaxCap_mono_isPrefix {μ : RatPartialMeasure} {a b : List Bool} (hab : a <+: b)
    {qa qb : ℚ} (ha : qa ∈ runningMaxCap μ a) (hb : qb ∈ runningMaxCap μ b) : qa ≤ qb := by
  obtain ⟨t, rfl⟩ := hab
  induction t using List.reverseRecOn generalizing qb with
  | nil =>
    rw [List.append_nil] at hb
    exact le_of_eq (Part.mem_unique ha hb)
  | append_singleton u v ih =>
    rw [← List.append_assoc, runningMaxCap_append_singleton, Part.mem_bind_iff] at hb
    obtain ⟨r, hr, hc⟩ := hb
    rw [Part.mem_map_iff] at hc
    obtain ⟨c, _, rfl⟩ := hc
    exact (ih hr).trans (le_max_left r c)

/-- The running supremum `runningMaxCap μ b` dominates `μ.capital b`. -/
lemma capital_le_runningMaxCap {μ : RatPartialMeasure} {b : List Bool} {q r : ℚ}
    (hq : q ∈ μ.capital b) (hr : r ∈ runningMaxCap μ b) : q ≤ r := by
  induction b using List.reverseRecOn generalizing q r with
  | nil =>
    rw [ratCapital_nil, Part.mem_some_iff] at hq
    rw [runningMaxCap_nil, Part.mem_some_iff] at hr
    subst hq; subst hr; exact le_rfl
  | append_singleton a v _ =>
    rw [runningMaxCap_append_singleton, Part.mem_bind_iff] at hr
    obtain ⟨r₀, -, hc⟩ := hr
    rw [Part.mem_map_iff] at hc
    obtain ⟨c, hc', rfl⟩ := hc
    rw [Part.mem_unique hq hc']
    exact le_max_right r₀ c

/-- Parameterized partial computability of `runningMaxCap`. -/
lemma partrec_runningMaxCap_param {α : Type*} [Primcodable α] {μ : α → RatPartialMeasure}
    (hμ : Partrec fun p : α × List Bool ↦ (μ p.1).toFun p.2) :
    Partrec fun p : α × List Bool ↦ runningMaxCap (μ p.1) p.2 := by
  have hcap : Partrec fun p : α × List Bool ↦ (μ p.1).capital p.2 := partrec_ratCapital hμ
  let step : (α × List Bool) × (ℕ × ℚ) →. ℚ := fun q ↦
    ((μ q.1.1).capital (q.1.2.take (q.2.1 + 1))).map fun c ↦ max q.2.2 c
  have htake : Computable fun q : (α × List Bool) × (ℕ × ℚ) ↦ q.1.2.take (q.2.1 + 1) :=
    Primrec.list_take.to_comp.comp
      ((Primrec.succ.to_comp.comp
        (Computable.fst (α := ℕ) (β := ℚ) |>.comp Computable.snd)).of_eq fun _ ↦ rfl)
      (Computable.snd.comp Computable.fst)
  have hcap' : Partrec fun q : (α × List Bool) × (ℕ × ℚ) ↦
      (μ q.1.1).capital (q.1.2.take (q.2.1 + 1)) :=
    hcap.comp ((Computable.fst.comp Computable.fst).pair htake)
  have hmax : Computable₂ (fun (q : (α × List Bool) × (ℕ × ℚ)) (c : ℚ) ↦ max q.2.2 c) :=
    Computable₂.mk <| computable_rat_max
      (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd
  have hstep : Partrec₂ (fun (p : α × List Bool) (kr : ℕ × ℚ) ↦ step (p, kr)) :=
    (Partrec.map hcap' hmax).to₂
  refine (Partrec.nat_rec (Primrec.list_length.to_comp.comp Computable.snd)
    (Computable.const (1 : ℚ)).partrec hstep).of_eq fun ⟨a, b⟩ ↦ ?_
  rw [runningMaxCap]
  suffices ∀ k : ℕ, Nat.rec (Part.some (1 : ℚ))
      (fun y IH ↦ IH.bind fun r ↦ ((μ a).capital (b.take (y + 1))).map fun c ↦ max r c) k =
      runningMaxCapPrefix (μ a) b k from this b.length
  intro k; induction k with
  | zero => simp [runningMaxCapPrefix, ratCapital_nil]
  | succ k ih => dsimp only; rw [ih]; rfl

/-- `runningMaxCap μ` is partial recursive whenever `μ.toFun` is partial recursive. -/
theorem partrec_runningMaxCap {μ : RatPartialMeasure} (hμ : Partrec μ.toFun) :
    Partrec (runningMaxCap μ) := by
  have hp : Partrec fun p : Unit × List Bool ↦ ((fun _ : Unit ↦ μ) p.1).toFun p.2 :=
    hμ.comp Computable.snd
  exact (partrec_runningMaxCap_param (μ := fun _ : Unit ↦ μ) hp).comp
    ((Computable.const ()).pair Computable.id)

private def litWeightedCapAux (μ : ℕ → RatPartialMeasure) (qs : List ℚ) (b : List Bool) :
    ℕ → Part ℚ
  | 0 => Part.some 0
  | k + 1 => (litWeightedCapAux μ qs b k).bind fun acc ↦
    let q := qs.getD k 0
    if 0 < q then (runningMaxCap (μ k) b).map fun m ↦ acc + q * m else Part.some acc

/-- Literal Section 3 weighted capital sum `C_n(b) = ∑_{i < n, q_i > 0} q_i * \hat μ_i(b)`
(`L224`, `L242`). -/
def litWeightedCap (μ : ℕ → RatPartialMeasure) (qs : List ℚ) (b : List Bool) : Part ℚ :=
  litWeightedCapAux μ qs b qs.length

private lemma litWeightedCapAux_eq_of_isPrefix (μ : ℕ → RatPartialMeasure) {qs₁ qs₂ : List ℚ}
    (hqs : qs₁ <+: qs₂) (b : List Bool) :
    ∀ k ≤ qs₁.length, litWeightedCapAux μ qs₁ b k = litWeightedCapAux μ qs₂ b k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < qs₁.length := hk
    rw [litWeightedCapAux, litWeightedCapAux, ih (Nat.le_of_succ_le hk)]
    obtain ⟨t, rfl⟩ := hqs
    have hgetD : (qs₁ ++ t).getD k 0 = qs₁.getD k 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    simp only [hgetD]

/-- Base value of `litWeightedCap` at empty weight list `[]`. -/
@[simp, grind =]
lemma litWeightedCap_nil (μ : ℕ → RatPartialMeasure) (b : List Bool) :
    litWeightedCap μ [] b = Part.some 0 := by rfl

/-- Step equation for `litWeightedCap` on `qs ++ [q]`. -/
lemma litWeightedCap_append_singleton (μ : ℕ → RatPartialMeasure) (qs : List ℚ) (q : ℚ)
    (b : List Bool) :
    litWeightedCap μ (qs ++ [q]) b =
      (litWeightedCap μ qs b).bind fun acc ↦
        if 0 < q then (runningMaxCap (μ qs.length) b).map fun m ↦ acc + q * m
        else Part.some acc := by
  rw [litWeightedCap, List.length_append, List.length_singleton, litWeightedCapAux,
    ← litWeightedCapAux_eq_of_isPrefix μ (List.prefix_append qs [q]) b qs.length le_rfl]
  simp [List.getD_eq_getElem?_getD, litWeightedCap]

/-- Every value of `litWeightedCap` is nonnegative. -/
lemma litWeightedCap_nonneg {μ : ℕ → RatPartialMeasure} {qs : List ℚ} {b : List Bool} {c : ℚ}
    (hc : c ∈ litWeightedCap μ qs b) : 0 ≤ c := by
  induction qs using List.reverseRecOn generalizing c with
  | nil => rw [litWeightedCap_nil, Part.mem_some_iff] at hc; subst hc; exact le_rfl
  | append_singleton qs q ih =>
    rw [litWeightedCap_append_singleton, Part.mem_bind_iff] at hc
    obtain ⟨acc, hacc, hrest⟩ := hc
    split_ifs at hrest with hq
    · rw [Part.mem_map_iff] at hrest
      obtain ⟨m, hm, rfl⟩ := hrest
      have hm1 := runningMaxCap_ge_one hm
      nlinarith [ih hacc]
    · rw [Part.mem_some_iff] at hrest; subst hrest; exact ih hacc

/-- `litWeightedCap` is monotone in `b` under `<+:`. -/
lemma litWeightedCap_mono_isPrefix {μ : ℕ → RatPartialMeasure} {qs : List ℚ} {a b : List Bool}
    (hab : a <+: b) {ca cb : ℚ} (ha : ca ∈ litWeightedCap μ qs a)
    (hb : cb ∈ litWeightedCap μ qs b) : ca ≤ cb := by
  induction qs using List.reverseRecOn generalizing ca cb with
  | nil =>
    rw [litWeightedCap_nil, Part.mem_some_iff] at ha hb
    subst ha; subst hb; exact le_rfl
  | append_singleton qs q ih =>
    rw [litWeightedCap_append_singleton, Part.mem_bind_iff] at ha hb
    obtain ⟨acca, hacca, ha'⟩ := ha
    obtain ⟨accb, haccb, hb'⟩ := hb
    have ih' := ih hacca haccb
    split_ifs at ha' hb' with hq
    · rw [Part.mem_map_iff] at ha' hb'
      obtain ⟨ma, hma, rfl⟩ := ha'
      obtain ⟨mb, hmb, rfl⟩ := hb'
      have hm := runningMaxCap_mono_isPrefix hab hma hmb
      nlinarith
    · rw [Part.mem_some_iff] at ha' hb'; subst ha'; subst hb'; exact ih'

/-- `litWeightedCap` is monotone in weight list `qs` under `<+:`. -/
lemma litWeightedCap_mono_qs_isPrefix {μ : ℕ → RatPartialMeasure} {qs₁ qs₂ : List ℚ}
    (hqs : qs₁ <+: qs₂) {b : List Bool} {c₁ c₂ : ℚ} (h₁ : c₁ ∈ litWeightedCap μ qs₁ b)
    (h₂ : c₂ ∈ litWeightedCap μ qs₂ b) : c₁ ≤ c₂ := by
  obtain ⟨t, rfl⟩ := hqs
  induction t using List.reverseRecOn generalizing c₂ with
  | nil => rw [List.append_nil] at h₂; exact le_of_eq (Part.mem_unique h₁ h₂)
  | append_singleton u q ih =>
    rw [← List.append_assoc, litWeightedCap_append_singleton, Part.mem_bind_iff] at h₂
    obtain ⟨acc, hacc, hrest⟩ := h₂
    have ih' := ih hacc
    split_ifs at hrest with hq
    · rw [Part.mem_map_iff] at hrest
      obtain ⟨m, hm, rfl⟩ := hrest
      have hm1 := runningMaxCap_ge_one hm
      nlinarith
    · rw [Part.mem_some_iff] at hrest; subst hrest; exact ih'

/-- Domain characterization for `litWeightedCap`. -/
theorem litWeightedCap_dom_iff (μ : ℕ → RatPartialMeasure) (qs : List ℚ) (b : List Bool) :
    (litWeightedCap μ qs b).Dom ↔
      ∀ (i : ℕ) (hi : i < qs.length), 0 < qs[i] → ((μ i).toFun b).Dom := by
  induction qs using List.reverseRecOn with
  | nil => simp
  | append_singleton qs q ih =>
    rw [litWeightedCap_append_singleton]
    constructor
    · intro h i hi hqi
      obtain ⟨acc, hacc, hrest⟩ := Part.dom_iff_mem.mp h
      rw [List.length_append, List.length_singleton, Nat.lt_succ_iff] at hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · rw [List.getElem_append_left hlt] at hqi
        exact (ih.mp hacc.1) i hlt hqi
      · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton] at hqi
        obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp h
        rw [Part.mem_bind_iff] at hx
        obtain ⟨acc', _, hrest'⟩ := hx
        rw [ite_eq_left hqi, Part.mem_map_iff] at hrest'
        obtain ⟨m, hm, -⟩ := hrest'
        exact (runningMaxCap_dom_iff (μ qs.length) b).mp hm.1
    · intro h
      have hprev : (litWeightedCap μ qs b).Dom := ih.mpr fun i hi hqi ↦ by
        have hi' : i < (qs ++ [q]).length := by simp [Nat.lt_succ_of_lt hi]
        have hqi' : 0 < (qs ++ [q])[i] := by rwa [List.getElem_append_left hi]
        exact h i hi' hqi'
      by_cases hq : 0 < q
      · have hqi' : 0 < (qs ++ [q])[qs.length] := by simp [hq]
        have hdom : (runningMaxCap (μ qs.length) b).Dom :=
          (runningMaxCap_dom_iff (μ qs.length) b).mpr (h qs.length (by simp) hqi')
        refine Part.dom_iff_mem.mpr
          ⟨(litWeightedCap μ qs b).get hprev + q * (runningMaxCap (μ qs.length) b).get hdom,
            Part.mem_bind_iff.mpr ⟨_, Part.get_mem hprev, ?_⟩⟩
        rw [ite_eq_left hq]
        exact (Part.mem_map_iff _).mpr ⟨_, Part.get_mem hdom, rfl⟩
      · refine Part.dom_iff_mem.mpr ⟨(litWeightedCap μ qs b).get hprev,
          Part.mem_bind_iff.mpr ⟨_, Part.get_mem hprev, ?_⟩⟩
        rw [ite_eq_right hq]; exact Part.mem_some _

/-- Decidable check testing whether `PiNat.wordCylinder b ⊆ clopenSet L`. -/
def wordSubsetClopenBool (b : List Bool) (L : List (List Bool)) : Bool :=
  (cylinderDiffList b L).isEmpty

/-- Definitional unfolding of `wordSubsetClopenBool`. -/
lemma wordSubsetClopenBool_def (b : List Bool) (L : List (List Bool)) :
    wordSubsetClopenBool b L = (cylinderDiffList b L).isEmpty := by rfl

/-- `wordSubsetClopenBool b L = true` iff `PiNat.wordCylinder b ⊆ clopenSet L`. -/
@[simp, grind =]
theorem wordSubsetClopenBool_eq_true_iff {b : List Bool} {L : List (List Bool)} :
    wordSubsetClopenBool b L = true ↔ PiNat.wordCylinder b ⊆ clopenSet L := by
  rw [wordSubsetClopenBool_def, List.isEmpty_iff, ← Set.sdiff_eq_empty, clopenSet_def,
    wordCylinder_diff_biUnion_eq_cylinderDiffList]
  constructor
  · intro heq; simp [heq]
  · intro hbot
    by_contra hne
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨α, hα⟩ := PiNat.wordCylinder_nonempty w
    have hmem : α ∈ (∅ : Set (ℕ → Bool)) := hbot ▸ Set.mem_iUnion₂.mpr ⟨w, hw, hα⟩
    exact Set.notMem_empty α hmem

/-- Computing `wordSubsetClopenBool` is primitive recursive. -/
theorem primrec₂_wordSubsetClopenBool : Primrec₂ wordSubsetClopenBool := by
  have hisEmpty : Primrec (fun l : List (List Bool) ↦ l.isEmpty) :=
    (Primrec.list_casesOn Primrec.id (Primrec.const true)
      (Primrec.const false).to₂).of_eq fun l ↦ by cases l <;> rfl
  exact (hisEmpty.comp primrec_cylinderDiffList).to₂

end RunningMaxAndLitWeightedCap

section LiteralSection3

private def litSearchPred (E : Encoding) (μ : ℕ → RatPartialMeasure)
    (a b' : List Bool) (d : ℕ) (qs' : List ℚ) (c' : ℚ) (k : ℕ) : Part Bool :=
  let a' := binaryWordEquiv k.unpair.1
  let b'' := binaryWordEquiv k.unpair.2
  if decide (a <+: a') && decide (a'.length = a.length + d) && decide (b' <+: b'') &&
      wordSubsetClopenBool b'' (E.gen a') then
    (litWeightedCap μ qs' b'').map fun c'' ↦ if c'' ≤ c' then true else false
  else Part.some false

private def litFQStep (E : Encoding) (μ : ℕ → RatPartialMeasure) (s : List Bool)
    (st : (List Bool × List Bool) × List ℚ) : Part ((List Bool × List Bool) × List ℚ) :=
  let a := st.1.1
  let b := st.1.2
  let qs := st.2
  (litWeightedCap μ qs b).bind fun c ↦
    if c < 2 then
      if wordSubsetClopenBool b (E.gen a) then
        let b' := b ++ s
        let qPart :=
          if s.isEmpty then (runningMaxCap (μ qs.length) b).map fun m ↦ (2 - c) / (2 * m)
          else Part.some 0
        qPart.bind fun q ↦
          let qs' := qs ++ [q]
          (litWeightedCap μ qs' b').bind fun c' ↦
            (Nat.rfind (litSearchPred E μ a b' (2 * s.length + 2) qs' c')).map fun k ↦
              ((binaryWordEquiv k.unpair.1, binaryWordEquiv k.unpair.2), qs')
      else Part.none
    else Part.none

private def litFQPrefix (E : Encoding) (μ : ℕ → RatPartialMeasure) (x : List (List Bool)) :
    ℕ → Part ((List Bool × List Bool) × List ℚ)
  | 0 => Part.some (([], []), [])
  | k + 1 => (litFQPrefix E μ x k).bind (litFQStep E μ (x.getD k []))

/-- Literal Section 3 combined partial recursion `(F, Q)` (`L214-252`), returning
`((a, b), [q₀, ..., q_{n-1}])`. -/
def litFQ (E : Encoding) (μ : ℕ → RatPartialMeasure) (x : List (List Bool)) :
    Part ((List Bool × List Bool) × List ℚ) :=
  litFQPrefix E μ x x.length

private lemma litFQPrefix_eq_of_isPrefix (E : Encoding) (μ : ℕ → RatPartialMeasure)
    {x y : List (List Bool)} (hxy : x <+: y) :
    ∀ k ≤ x.length, litFQPrefix E μ x k = litFQPrefix E μ y k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < x.length := hk
    rw [litFQPrefix, litFQPrefix, ih (Nat.le_of_succ_le hk)]
    obtain ⟨t, rfl⟩ := hxy
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

/-- Base value of `litFQ` on the empty list `[]`. -/
@[simp, grind =]
lemma litFQ_nil (E : Encoding) (μ : ℕ → RatPartialMeasure) :
    litFQ E μ [] = Part.some (([], []), []) := by rfl

private lemma litFQ_append_singleton_step (E : Encoding) (μ : ℕ → RatPartialMeasure)
    (x : List (List Bool)) (s : List Bool) :
    litFQ E μ (x ++ [s]) = (litFQ E μ x).bind (litFQStep E μ s) := by
  rw [litFQ, List.length_append, List.length_singleton, litFQPrefix,
    ← litFQPrefix_eq_of_isPrefix E μ (List.prefix_append x [s]) x.length le_rfl]
  simp [List.getD_eq_getElem?_getD, litFQ]

/-- Length invariant: any output `((a, b), qs) ∈ litFQ E μ x` has `qs.length = x.length`. -/
lemma litFQ_length_qs {E : Encoding} {μ : ℕ → RatPartialMeasure} {x : List (List Bool)}
    {a b : List Bool} {qs : List ℚ} (h : ((a, b), qs) ∈ litFQ E μ x) : qs.length = x.length := by
  induction x using List.reverseRecOn generalizing a b qs with
  | nil => rw [litFQ_nil, Part.mem_some_iff] at h; rcases h with ⟨_, rfl⟩; rfl
  | append_singleton x s ih =>
    rw [litFQ_append_singleton_step, Part.mem_bind_iff] at h
    obtain ⟨⟨⟨a₀, b₀⟩, qs₀⟩, h₀, hstep⟩ := h
    rw [litFQStep, Part.mem_bind_iff] at hstep
    obtain ⟨c, -, hif⟩ := hstep
    by_cases hc : c < 2
    · rw [ite_eq_left hc] at hif
      by_cases hsub : wordSubsetClopenBool b₀ (E.gen a₀) = true
      · rw [ite_eq_left hsub] at hif
        rw [Part.mem_bind_iff] at hif
        obtain ⟨q, -, hrest⟩ := hif
        rw [Part.mem_bind_iff] at hrest
        obtain ⟨c', -, hif2⟩ := hrest
        rw [Part.mem_map_iff] at hif2
        obtain ⟨k, -, heq⟩ := hif2
        rcases Prod.mk.inj heq with ⟨_, rfl⟩
        simp [ih h₀]
      · rw [ite_eq_right hsub] at hif
        exact False.elim (Part.notMem_none _ hif)
    · rw [ite_eq_right hc] at hif
      exact False.elim (Part.notMem_none _ hif)

/-- Literal Section 3 assumption `H(x')` (`L234-237`) for the last entry of `x'`. -/
def LitAssumpH (E : Encoding) (μ : ℕ → RatPartialMeasure) (x' : List (List Bool)) : Prop :=
  match x'.reverse with
  | [] => True
  | s :: rx =>
    let x := rx.reverse
    ∃ a b qs, ((a, b), qs) ∈ litFQ E μ x ∧
      if s = [] then
        ∀ b' : List Bool, b <+: b' →
          (∃ c ∈ litWeightedCap μ qs b', c < 2) → ((μ x.length).toFun b').Dom
      else
        ¬ ((μ x.length).toFun (b ++ s)).Dom ∧ ∃ c ∈ litWeightedCap μ qs (b ++ s), c < 2

/-- Definitional unfolding of `LitAssumpH`. -/
lemma litAssumpH_def (E : Encoding) (μ : ℕ → RatPartialMeasure) (x' : List (List Bool)) :
    LitAssumpH E μ x' =
      (match x'.reverse with
      | [] => True
      | s :: rx =>
        let x := rx.reverse
        ∃ a b qs, ((a, b), qs) ∈ litFQ E μ x ∧
          if s = [] then
            ∀ b' : List Bool, b <+: b' →
              (∃ c ∈ litWeightedCap μ qs b', c < 2) → ((μ x.length).toFun b').Dom
          else
            ¬ ((μ x.length).toFun (b ++ s)).Dom ∧ ∃ c ∈ litWeightedCap μ qs (b ++ s), c < 2) := by
  rfl

/-- Characterization of `LitAssumpH` on `x ++ [s]`. -/
lemma litAssumpH_append_singleton (E : Encoding) (μ : ℕ → RatPartialMeasure)
    (x : List (List Bool)) (s : List Bool) :
    LitAssumpH E μ (x ++ [s]) ↔
      ∃ a b qs, ((a, b), qs) ∈ litFQ E μ x ∧
        if s = [] then
          ∀ b' : List Bool, b <+: b' →
            (∃ c ∈ litWeightedCap μ qs b', c < 2) → ((μ x.length).toFun b').Dom
        else
          ¬ ((μ x.length).toFun (b ++ s)).Dom ∧ ∃ c ∈ litWeightedCap μ qs (b ++ s), c < 2 := by
  simp [LitAssumpH]

/-- Literal all-prefix assumption `LitAllH` (`L254`, `L262`, `L282`). -/
def LitAllH (E : Encoding) (μ : ℕ → RatPartialMeasure) (x : List (List Bool)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ x.length → LitAssumpH E μ (x.take k)

/-- Definitional unfolding of `LitAllH`. -/
lemma litAllH_def (E : Encoding) (μ : ℕ → RatPartialMeasure) (x : List (List Bool)) :
    LitAllH E μ x = ∀ k : ℕ, 1 ≤ k → k ≤ x.length → LitAssumpH E μ (x.take k) := by rfl

/-- Logical characterization of `LitAllH`. -/
@[simp, grind =]
lemma litAllH_iff {E : Encoding} {μ : ℕ → RatPartialMeasure} {x : List (List Bool)} :
    LitAllH E μ x ↔ ∀ k : ℕ, 1 ≤ k → k ≤ x.length → LitAssumpH E μ (x.take k) := by rfl

end LiteralSection3

section Counterexamples

/-- The identity encoding `s ↦ [s]`. -/
def idEncoding : Encoding where
  gen s := [s]
  measure_eq s := by simp [clopenSet_def]
  eq_union_children s := by
    rw [clopenSet_def, clopenSet_def, clopenSet_def]
    simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
    exact wordCylinder_eq_union_children s
  disjoint_children s := by
    rw [clopenSet_def, clopenSet_def]
    simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
    exact disjoint_wordCylinder_children s

/-- Generator equation for `idEncoding`. -/
@[simp, grind =]
lemma idEncoding_gen (s : List Bool) : idEncoding.gen s = [s] := by rfl

/-- Set equation for `idEncoding`. -/
@[simp, grind =]
lemma idEncoding_set (s : List Bool) : idEncoding.set s = PiNat.wordCylinder s := by
  rw [Encoding.set_def, clopenSet_def]; simp

/-- `idEncoding` is a computable encoding. -/
theorem isComputableEncoding_idEncoding : IsComputableEncoding idEncoding := by
  rw [isComputableEncoding_def]
  exact (Computable.list_concat.comp (Computable.const ([] : List (List Bool)))
    Computable.id).of_eq fun _ ↦ rfl

private def ceB4 : List Bool := List.replicate 4 false
private def ceB5 : List Bool := List.replicate 5 false
private def ceB6 : List Bool := List.replicate 6 false

private def ceMu0Step (a : List Bool) (v : Bool) (r : ℚ) : ℚ :=
  if a = ceB4 then if v then (3 / 8) * r else (5 / 8) * r
  else if a = ceB5 then if v then (7 / 10) * r else (3 / 10) * r
  else if a = ceB6 then if v then 0 else r
  else r / 2

private def ceMu0Prefix (s : List Bool) : ℕ → ℚ
  | 0 => 1
  | k + 1 => ceMu0Step (s.take k) (s.getD k false) (ceMu0Prefix s k)

private lemma ceMu0Prefix_nonneg (s : List Bool) : ∀ k, 0 ≤ ceMu0Prefix s k
  | 0 => by norm_num [ceMu0Prefix]
  | k + 1 => by
    have ih := ceMu0Prefix_nonneg s k
    dsimp only [ceMu0Prefix, ceMu0Step]
    split_ifs <;> linarith

private lemma ceMu0Prefix_eq_of_isPrefix {a s : List Bool} (has : a <+: s) :
    ∀ k ≤ a.length, ceMu0Prefix a k = ceMu0Prefix s k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hka := Nat.le_of_succ_le hk
    rw [ceMu0Prefix, ceMu0Prefix, ih hka]
    obtain ⟨t, rfl⟩ := has
    simp [List.take_append_of_le_length hka, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hk]

/-- First counterexample rational partial measure `ceMu0` (`\dot μ₀(0⁵) = 5/4`,
`\dot μ₀(0⁶) = 3/4`, `\dot μ₀(0⁷) = 3/2`, `\dot μ₀(0⁶1) = 0`). -/
def ceMu0 : RatPartialMeasure where
  toFun s := Part.some (ceMu0Prefix s s.length)
  nil_eq_one := by simp [ceMu0Prefix]
  nonneg s q hq := by rw [Part.mem_some_iff] at hq; subst hq; exact ceMu0Prefix_nonneg s s.length
  parent_dom _ _ _ := trivial
  sibling_dom _ _ _ := trivial
  sibling_add a _ _ _ := by
    have hgf : (a ++ [false]).getD a.length false = false := by
      simp [List.getD_eq_getElem?_getD]
    have hgt : (a ++ [true]).getD a.length false = true := by
      simp [List.getD_eq_getElem?_getD]
    have htf : (a ++ [false]).take a.length = a := by simp
    have htt : (a ++ [true]).take a.length = a := by simp
    have h0 : ceMu0Prefix (a ++ [false]) (a ++ [false]).length =
        ceMu0Step a false (ceMu0Prefix a a.length) := by
      rw [List.length_append, List.length_singleton, ceMu0Prefix,
        ← ceMu0Prefix_eq_of_isPrefix (List.prefix_append a [false]) a.length le_rfl, htf, hgf]
    have h1 : ceMu0Prefix (a ++ [true]) (a ++ [true]).length =
        ceMu0Step a true (ceMu0Prefix a a.length) := by
      rw [List.length_append, List.length_singleton, ceMu0Prefix,
        ← ceMu0Prefix_eq_of_isPrefix (List.prefix_append a [true]) a.length le_rfl, htt, hgt]
    change ceMu0Prefix a a.length =
      ceMu0Prefix (a ++ [false]) (a ++ [false]).length +
      ceMu0Prefix (a ++ [true]) (a ++ [true]).length
    rw [h0, h1]
    dsimp only [ceMu0Step]
    by_cases h4 : a = ceB4
    · simp only [h4, ↓reduceIte, Bool.false_eq_true]; ring
    · by_cases h5 : a = ceB5
      · subst h5
        simp only [show ceB5 ≠ ceB4 by decide, ↓reduceIte, Bool.false_eq_true]; ring
      · by_cases h6 : a = ceB6
        · subst h6
          simp only [show ceB6 ≠ ceB4 by decide, show ceB6 ≠ ceB5 by decide, ↓reduceIte,
            Bool.false_eq_true]; ring
        · simp only [h4, h5, h6, ↓reduceIte]; ring

private def ceMu1Step (a : List Bool) (v : Bool) (r : ℚ) : ℚ :=
  if a = ceB6 then if v then r else 0 else r / 2

private def ceMu1Prefix (s : List Bool) : ℕ → ℚ
  | 0 => 1
  | k + 1 => ceMu1Step (s.take k) (s.getD k false) (ceMu1Prefix s k)

private lemma ceMu1Prefix_nonneg (s : List Bool) : ∀ k, 0 ≤ ceMu1Prefix s k
  | 0 => by norm_num [ceMu1Prefix]
  | k + 1 => by
    have ih := ceMu1Prefix_nonneg s k
    dsimp only [ceMu1Prefix, ceMu1Step]
    split_ifs <;> linarith

private lemma ceMu1Prefix_eq_of_isPrefix {a s : List Bool} (has : a <+: s) :
    ∀ k ≤ a.length, ceMu1Prefix a k = ceMu1Prefix s k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hka := Nat.le_of_succ_le hk
    rw [ceMu1Prefix, ceMu1Prefix, ih hka]
    obtain ⟨t, rfl⟩ := has
    simp [List.take_append_of_le_length hka, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hk]

/-- Second counterexample rational partial measure `ceMu1` (`\dot μ₁(0⁷) = 0`,
`\dot μ₁(0⁶1) = 2`, uniform elsewhere). -/
def ceMu1 : RatPartialMeasure where
  toFun s := Part.some (ceMu1Prefix s s.length)
  nil_eq_one := by simp [ceMu1Prefix]
  nonneg s q hq := by rw [Part.mem_some_iff] at hq; subst hq; exact ceMu1Prefix_nonneg s s.length
  parent_dom _ _ _ := trivial
  sibling_dom _ _ _ := trivial
  sibling_add a _ _ _ := by
    have hgf : (a ++ [false]).getD a.length false = false := by
      simp [List.getD_eq_getElem?_getD]
    have hgt : (a ++ [true]).getD a.length false = true := by
      simp [List.getD_eq_getElem?_getD]
    have htf : (a ++ [false]).take a.length = a := by simp
    have htt : (a ++ [true]).take a.length = a := by simp
    have h0 : ceMu1Prefix (a ++ [false]) (a ++ [false]).length =
        ceMu1Step a false (ceMu1Prefix a a.length) := by
      rw [List.length_append, List.length_singleton, ceMu1Prefix,
        ← ceMu1Prefix_eq_of_isPrefix (List.prefix_append a [false]) a.length le_rfl, htf, hgf]
    have h1 : ceMu1Prefix (a ++ [true]) (a ++ [true]).length =
        ceMu1Step a true (ceMu1Prefix a a.length) := by
      rw [List.length_append, List.length_singleton, ceMu1Prefix,
        ← ceMu1Prefix_eq_of_isPrefix (List.prefix_append a [true]) a.length le_rfl, htt, hgt]
    change ceMu1Prefix a a.length =
      ceMu1Prefix (a ++ [false]) (a ++ [false]).length +
      ceMu1Prefix (a ++ [true]) (a ++ [true]).length
    rw [h0, h1]
    dsimp only [ceMu1Step]
    by_cases h6 : a = ceB6
    · simp only [h6, ↓reduceIte, Bool.false_eq_true]; ring
    · simp only [h6, ↓reduceIte]; ring

/-- Third counterexample rational partial measure `ceMu2`, uniform on length `≤ 5` and undefined on
length `≥ 6`. -/
def ceMu2 : RatPartialMeasure where
  toFun s := if s.length ≤ 5 then Part.some ((2 : ℚ)⁻¹ ^ s.length) else Part.none
  nil_eq_one := by simp
  nonneg s q hq := by
    split_ifs at hq with h
    · rw [Part.mem_some_iff] at hq; subst hq; positivity
    · exact False.elim (Part.notMem_none q hq)
  parent_dom a v h := by
    split_ifs at h with h1
    · rw [List.length_append, List.length_singleton] at h1
      rw [ite_eq_left (by omega)]; trivial
    · exact absurd h id
  sibling_dom a v h := by
    split_ifs at h with h1
    · rw [List.length_append, List.length_singleton] at h1 ⊢
      rw [ite_eq_left h1]; trivial
    · exact absurd h id
  sibling_add a ha h0 h1 := by
    have hlen : a.length + 1 ≤ 5 := by
      by_contra hgt
      change (if (a ++ [false]).length ≤ 5 then
        Part.some ((2 : ℚ)⁻¹ ^ (a ++ [false]).length) else Part.none).Dom at h0
      rw [List.length_append, List.length_singleton, ite_eq_right hgt] at h0
      exact h0
    have ha' : a.length ≤ 5 := by omega
    have hv' : (a ++ [false]).length ≤ 5 := by simp [hlen]
    have ht' : (a ++ [true]).length ≤ 5 := by simp [hlen]
    have hga : (if a.length ≤ 5 then Part.some ((2 : ℚ)⁻¹ ^ a.length) else Part.none).get ha =
        (2 : ℚ)⁻¹ ^ a.length :=
      Part.get_eq_of_mem (by rw [ite_eq_left ha']; exact Part.mem_some _) ha
    have hg0 : (if (a ++ [false]).length ≤ 5 then
        Part.some ((2 : ℚ)⁻¹ ^ (a ++ [false]).length) else Part.none).get h0 =
        (2 : ℚ)⁻¹ ^ (a ++ [false]).length :=
      Part.get_eq_of_mem (by rw [ite_eq_left hv']; exact Part.mem_some _) h0
    have hg1 : (if (a ++ [true]).length ≤ 5 then
        Part.some ((2 : ℚ)⁻¹ ^ (a ++ [true]).length) else Part.none).get h1 =
        (2 : ℚ)⁻¹ ^ (a ++ [true]).length :=
      Part.get_eq_of_mem (by rw [ite_eq_left ht']; exact Part.mem_some _) h1
    change (if a.length ≤ 5 then Part.some ((2 : ℚ)⁻¹ ^ a.length) else Part.none).get ha =
      (if (a ++ [false]).length ≤ 5 then
        Part.some ((2 : ℚ)⁻¹ ^ (a ++ [false]).length) else Part.none).get h0 +
      (if (a ++ [true]).length ≤ 5 then
        Part.some ((2 : ℚ)⁻¹ ^ (a ++ [true]).length) else Part.none).get h1
    rw [hga, hg0, hg1]
    simp only [List.length_append, List.length_singleton, pow_succ]
    ring

/-- Counterexample enumeration of rational partial measures. -/
def ceMeas : ℕ → RatPartialMeasure
  | 0 => ceMu0
  | 1 => ceMu1
  | 2 => ceMu2
  | _ + 3 => uniformRatMeasure

/-- Counterexample input sequence `[[], [], [false, false]]`. -/
def ceSeq : List (List Bool) := [[], [], [false, false]]

/-- Definitional unfolding of `ceSeq`. -/
@[simp, grind =] lemma ceSeq_def : ceSeq = [[], [], [false, false]] := by rfl

private lemma partrec_ceMu0 : Partrec ceMu0.toFun := by
  have hk : Computable fun q : List Bool × (ℕ × ℚ) ↦ q.2.1 :=
    (Computable.fst (α := ℕ) (β := ℚ) |>.comp Computable.snd).of_eq fun _ ↦ rfl
  have htake : Computable fun q : List Bool × (ℕ × ℚ) ↦ q.1.take q.2.1 :=
    Primrec.list_take.to_comp.comp hk Computable.fst
  have hget : Computable fun q : List Bool × (ℕ × ℚ) ↦ q.1.getD q.2.1 false :=
    (Primrec.list_getD false).to_comp.comp Computable.fst hk
  have hr : Computable fun q : List Bool × (ℕ × ℚ) ↦ q.2.2 :=
    (Computable.snd (α := ℕ) (β := ℚ) |>.comp Computable.snd).of_eq fun _ ↦ rfl
  have heq4 : Computable fun q : List Bool × (ℕ × ℚ) ↦ decide (q.1.take q.2.1 = ceB4) :=
    Primrec.eq.decide.to_comp.comp htake (Computable.const ceB4)
  have heq5 : Computable fun q : List Bool × (ℕ × ℚ) ↦ decide (q.1.take q.2.1 = ceB5) :=
    Primrec.eq.decide.to_comp.comp htake (Computable.const ceB5)
  have heq6 : Computable fun q : List Bool × (ℕ × ℚ) ↦ decide (q.1.take q.2.1 = ceB6) :=
    Primrec.eq.decide.to_comp.comp htake (Computable.const ceB6)
  let b4 := Computable.cond hget
    (computable_rat_mul.comp (Computable.const (3 / 8 : ℚ)) hr)
    (computable_rat_mul.comp (Computable.const (5 / 8 : ℚ)) hr)
  let b5 := Computable.cond hget
    (computable_rat_mul.comp (Computable.const (7 / 10 : ℚ)) hr)
    (computable_rat_mul.comp (Computable.const (3 / 10 : ℚ)) hr)
  let b6 := Computable.cond hget (Computable.const (0 : ℚ)) hr
  let brest := computable_rat_div.comp hr (Computable.const (2 : ℚ))
  have hstep : Computable₂ fun (s : List Bool) (kr : ℕ × ℚ) ↦
      ceMu0Step (s.take kr.1) (s.getD kr.1 false) kr.2 :=
    Computable₂.mk <| (Computable.cond heq4 b4 (Computable.cond heq5 b5
      (Computable.cond heq6 b6 brest))).of_eq fun q ↦ by
      dsimp only [ceMu0Step]
      by_cases h4 : q.1.take q.2.1 = ceB4
      · by_cases hv : q.1.getD q.2.1 false = true <;> simp [h4]
      · by_cases h5 : q.1.take q.2.1 = ceB5
        · by_cases hv : q.1.getD q.2.1 false = true <;> simp [h5]
        · by_cases h6 : q.1.take q.2.1 = ceB6
          · by_cases hv : q.1.getD q.2.1 false = true <;> simp [h6]
          · simp [h4, h5, h6]
  refine (Computable.nat_rec Primrec.list_length.to_comp (Computable.const (1 : ℚ))
    hstep).partrec.of_eq fun s ↦ ?_
  suffices ∀ k, Nat.rec (1 : ℚ) (fun y IH ↦ ceMu0Step (s.take y) (s.getD y false) IH) k =
      ceMu0Prefix s k from congr_arg Part.some (this s.length)
  intro k; induction k with | zero => rfl | succ k ih => dsimp only; rw [ih]; rfl

private lemma partrec_ceMu1 : Partrec ceMu1.toFun := by
  have hk : Computable fun q : List Bool × (ℕ × ℚ) ↦ q.2.1 :=
    (Computable.fst (α := ℕ) (β := ℚ) |>.comp Computable.snd).of_eq fun _ ↦ rfl
  have htake : Computable fun q : List Bool × (ℕ × ℚ) ↦ q.1.take q.2.1 :=
    Primrec.list_take.to_comp.comp hk Computable.fst
  have hget : Computable fun q : List Bool × (ℕ × ℚ) ↦ q.1.getD q.2.1 false :=
    (Primrec.list_getD false).to_comp.comp Computable.fst hk
  have hr : Computable fun q : List Bool × (ℕ × ℚ) ↦ q.2.2 :=
    (Computable.snd (α := ℕ) (β := ℚ) |>.comp Computable.snd).of_eq fun _ ↦ rfl
  have heq6 : Computable fun q : List Bool × (ℕ × ℚ) ↦ decide (q.1.take q.2.1 = ceB6) :=
    Primrec.eq.decide.to_comp.comp htake (Computable.const ceB6)
  let b6 := Computable.cond hget hr (Computable.const (0 : ℚ))
  let brest := computable_rat_div.comp hr (Computable.const (2 : ℚ))
  have hstep : Computable₂ fun (s : List Bool) (kr : ℕ × ℚ) ↦
      ceMu1Step (s.take kr.1) (s.getD kr.1 false) kr.2 :=
    Computable₂.mk <| (Computable.cond heq6 b6 brest).of_eq fun q ↦ by
      dsimp only [ceMu1Step]
      by_cases h6 : q.1.take q.2.1 = ceB6
      · by_cases hv : q.1.getD q.2.1 false = true <;> simp [h6]
      · simp [h6]
  refine (Computable.nat_rec Primrec.list_length.to_comp (Computable.const (1 : ℚ))
    hstep).partrec.of_eq fun s ↦ ?_
  suffices ∀ k, Nat.rec (1 : ℚ) (fun y IH ↦ ceMu1Step (s.take y) (s.getD y false) IH) k =
      ceMu1Prefix s k from congr_arg Part.some (this s.length)
  intro k; induction k with | zero => rfl | succ k ih => dsimp only; rw [ih]; rfl

private lemma partrec_ceMu2 : Partrec ceMu2.toFun := by
  have hle : Computable fun s : List Bool ↦ decide (s.length ≤ 5) :=
    (Primrec.nat_le.comp Primrec.list_length (Primrec.const 5)).decide.to_comp
  have hpow : Partrec fun s : List Bool ↦ Part.some ((2 : ℚ)⁻¹ ^ s.length) :=
    (computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Primrec.list_length.to_comp).partrec
  refine (Partrec.cond hle hpow Partrec.none).of_eq fun s ↦ ?_
  by_cases h : s.length ≤ 5 <;> simp [ceMu2, h]

private lemma partrec_ceMeas_apply (i : ℕ) : Partrec (ceMeas i).toFun := by
  rcases i with _ | _ | _ | _
  · exact partrec_ceMu0
  · exact partrec_ceMu1
  · exact partrec_ceMu2
  · exact partrec_uniformRatMeasure

private lemma partrec₂_ceMeas : Partrec₂ fun i w ↦ (ceMeas i).toFun w := by
  have hc0 : Computable fun p : ℕ × List Bool ↦ decide (p.1 = 0) :=
    (Primrec.eq.comp Primrec.fst (Primrec.const 0)).decide.to_comp
  have hc1 : Computable fun p : ℕ × List Bool ↦ decide (p.1 = 1) :=
    (Primrec.eq.comp Primrec.fst (Primrec.const 1)).decide.to_comp
  have hc2 : Computable fun p : ℕ × List Bool ↦ decide (p.1 = 2) :=
    (Primrec.eq.comp Primrec.fst (Primrec.const 2)).decide.to_comp
  refine (Partrec.cond hc0 (partrec_ceMu0.comp Computable.snd)
    (Partrec.cond hc1 (partrec_ceMu1.comp Computable.snd)
      (Partrec.cond hc2 (partrec_ceMu2.comp Computable.snd)
        (partrec_uniformRatMeasure.comp Computable.snd)))).of_eq fun p ↦ ?_
  rcases p with ⟨i, w⟩
  rcases i with _ | _ | _ | n <;> simp [ceMeas]

private lemma ceMu0_prefix_le4 {s : List Bool} (hs : s.length ≤ 4) :
    ceMu0.toFun s = Part.some ((2 : ℚ)⁻¹ ^ s.length) := by
  change Part.some (ceMu0Prefix s s.length) = Part.some ((2 : ℚ)⁻¹ ^ s.length)
  congr 1
  suffices ∀ k ≤ s.length, ceMu0Prefix s k = (2 : ℚ)⁻¹ ^ k from this s.length le_rfl
  intro k hk
  induction k with
  | zero => simp [ceMu0Prefix]
  | succ k ih =>
    have hlen : (s.take k).length < 4 := by rw [List.length_take]; omega
    have h4 : s.take k ≠ ceB4 := fun h ↦ by
      have hl := congr_arg List.length h; simp [ceB4] at hl; omega
    have h5 : s.take k ≠ ceB5 := fun h ↦ by
      have hl := congr_arg List.length h; simp [ceB5] at hl; omega
    have h6 : s.take k ≠ ceB6 := fun h ↦ by
      have hl := congr_arg List.length h; simp [ceB6] at hl; omega
    rw [ceMu0Prefix, ceMu0Step, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
      ih (Nat.le_of_succ_le hk), pow_succ]
    ring

private lemma runningMaxCap_ceMu0_le4 {s : List Bool} (hs : s.length ≤ 4) :
    runningMaxCap ceMu0 s = Part.some 1 := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton a v ih =>
    have ha : a.length ≤ 4 := by simp at hs; omega
    have hcap : ceMu0.capital (a ++ [v]) = Part.some 1 := by
      rw [RatPartialMeasure.capital_def, ceMu0_prefix_le4 hs, Part.map_some,
        ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    rw [runningMaxCap_append_singleton, ih ha, hcap]; simp

private lemma ceMu1_prefix_le6 {s : List Bool} (hs : s.length ≤ 6) :
    ceMu1.toFun s = Part.some ((2 : ℚ)⁻¹ ^ s.length) := by
  change Part.some (ceMu1Prefix s s.length) = Part.some ((2 : ℚ)⁻¹ ^ s.length)
  congr 1
  suffices ∀ k ≤ s.length, ceMu1Prefix s k = (2 : ℚ)⁻¹ ^ k from this s.length le_rfl
  intro k hk
  induction k with
  | zero => simp [ceMu1Prefix]
  | succ k ih =>
    have hlen : (s.take k).length < 6 := by rw [List.length_take]; omega
    have h6 : s.take k ≠ ceB6 := fun h ↦ by
      have hl := congr_arg List.length h; simp [ceB6] at hl; omega
    rw [ceMu1Prefix, ceMu1Step, ite_eq_right h6, ih (Nat.le_of_succ_le hk), pow_succ]
    ring

private lemma runningMaxCap_ceMu1_le6 {s : List Bool} (hs : s.length ≤ 6) :
    runningMaxCap ceMu1 s = Part.some 1 := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton a v ih =>
    have ha : a.length ≤ 6 := by simp at hs; omega
    have hcap : ceMu1.capital (a ++ [v]) = Part.some 1 := by
      rw [RatPartialMeasure.capital_def, ceMu1_prefix_le6 hs, Part.map_some,
        ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    rw [runningMaxCap_append_singleton, ih ha, hcap]; simp

private lemma bwe_3 : binaryWordEquiv 3 = [false, false] := by
  have h : binaryWordEquiv.symm [false, false] = 3 := by
    simp [binaryWordEquiv_symm_cons, binaryWordEquiv_symm_nil]
  rw [← h, binaryWordEquiv.apply_symm_apply]

private lemma bwe_15 : binaryWordEquiv 15 = ceB4 := by
  have h : binaryWordEquiv.symm ceB4 = 15 := by
    simp [ceB4, binaryWordEquiv_symm_cons, binaryWordEquiv_symm_nil]
  rw [← h, binaryWordEquiv.apply_symm_apply]

private lemma litFQ_ceSeq_one :
    litFQ idEncoding ceMeas [[]] = Part.some (([false, false], [false, false]), [1]) := by
  rw [show ([[]] : List (List Bool)) = [] ++ [[]] by rfl, litFQ_append_singleton_step, litFQ_nil,
    Part.bind_some]
  dsimp only [litFQStep]
  rw [litWeightedCap_nil, Part.bind_some, ite_eq_left (by norm_num)]
  have hsub : wordSubsetClopenBool [] (idEncoding.gen []) = true := by
    rw [wordSubsetClopenBool_eq_true_iff, ← Encoding.set_def, idEncoding_set]
  rw [ite_eq_left hsub]
  simp only [List.append_nil, List.isEmpty_nil, ↓reduceIte, List.length_nil, ceMeas,
    runningMaxCap_nil, Part.map_some, sub_zero, mul_one, div_self (by norm_num : (2 : ℚ) ≠ 0),
    Part.bind_some]
  have hcap1 : litWeightedCap ceMeas ([] ++ [1]) [] = Part.some 1 := by
    rw [litWeightedCap_append_singleton, litWeightedCap_nil, Part.bind_some,
      ite_eq_left (by norm_num)]
    simp [ceMeas]
  rw [hcap1, Part.bind_some]
  have hp3 : Nat.pair 3 3 = 15 := by norm_num [Nat.pair]
  have hu15 : (15 : ℕ).unpair = (3, 3) := by rw [← hp3, Nat.unpair_pair]
  have ha' : binaryWordEquiv (15 : ℕ).unpair.1 = [false, false] := by rw [hu15, bwe_3]
  have hb'' : binaryWordEquiv (15 : ℕ).unpair.2 = [false, false] := by rw [hu15, bwe_3]
  have hrfind : Nat.rfind (litSearchPred idEncoding ceMeas [] [] 2 ([] ++ [1]) 1) =
      Part.some 15 := by
    refine Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ⟨?_, ?_⟩)
    · dsimp only [litSearchPred]
      rw [ha', hb'']
      have hcond : (decide ([] <+: [false, false]) &&
          decide ([false, false].length = ([] : List Bool).length + 2) &&
          decide ([] <+: [false, false]) &&
          wordSubsetClopenBool [false, false] (idEncoding.gen [false, false])) = true := by
        have hs : wordSubsetClopenBool [false, false] (idEncoding.gen [false, false]) = true := by
          rw [wordSubsetClopenBool_eq_true_iff, ← Encoding.set_def, idEncoding_set]
        simp only [List.nil_prefix, decide_true, List.length_cons, List.length_nil,
          Bool.and_self, hs]
      rw [ite_eq_left hcond]
      have hle2 : ([false, false] : List Bool).length ≤ 4 := by decide
      have hm : runningMaxCap (ceMeas 0) [false, false] = Part.some 1 :=
        runningMaxCap_ceMu0_le4 hle2
      have hcap2 : litWeightedCap ceMeas ([] ++ [1]) [false, false] = Part.some 1 := by
        rw [litWeightedCap_append_singleton, litWeightedCap_nil, Part.bind_some,
          ite_eq_left (by norm_num), List.length_nil, hm]
        simp
      rw [hcap2, Part.map_some]; simp
    · intro m hm
      dsimp only [litSearchPred]
      split_ifs with hcond
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq, wordSubsetClopenBool_eq_true_iff,
          ← Encoding.set_def, idEncoding_set, PiNat.wordCylinder_subset_wordCylinder_iff] at hcond
        have ha_len : (binaryWordEquiv m.unpair.1).length = 2 := by simpa using hcond.1.1.2
        have hb_len : 2 ≤ (binaryWordEquiv m.unpair.2).length :=
          ha_len ▸ hcond.2.length_le
        have h1 : 3 ≤ m.unpair.1 := by
          simpa [ha_len] using two_pow_le_binaryWordEquiv_symm (binaryWordEquiv m.unpair.1)
        have h2 : 3 ≤ m.unpair.2 := by
          have := two_pow_le_binaryWordEquiv_symm (binaryWordEquiv m.unpair.2)
          have hpow : 4 ≤ 2 ^ (binaryWordEquiv m.unpair.2).length :=
            (show 2 ^ 2 = 4 by norm_num) ▸ Nat.pow_le_pow_right zero_lt_two hb_len
          simp only [Equiv.symm_apply_apply] at this; omega
        have hpair : 15 ≤ m := by
          calc (15 : ℕ) = Nat.pair 3 3 := hp3.symm
            _ ≤ Nat.pair m.unpair.1 m.unpair.2 := nat_pair_mono h1 h2
            _ = m := Nat.pair_unpair m
        omega
      · exact Part.mem_some _
  rw [hrfind, Part.map_some, ha', hb'']; rfl

private lemma litFQ_ceSeq_two :
    litFQ idEncoding ceMeas [[], []] = Part.some ((ceB4, ceB4), [1, 1 / 2]) := by
  rw [show ([[], []] : List (List Bool)) = [[]] ++ [[]] by rfl, litFQ_append_singleton_step,
    litFQ_ceSeq_one, Part.bind_some]
  dsimp only [litFQStep]
  have hc1 : litWeightedCap ceMeas [1] [false, false] = Part.some 1 := by
    rw [show ([1] : List ℚ) = [] ++ [1] by rfl, litWeightedCap_append_singleton,
      litWeightedCap_nil, Part.bind_some, ite_eq_left (by norm_num)]
    simp [ceMeas, runningMaxCap_ceMu0_le4 (by decide : ([false, false] : List Bool).length ≤ 4)]
  rw [hc1, Part.bind_some, ite_eq_left (by norm_num)]
  have hsub : wordSubsetClopenBool [false, false] (idEncoding.gen [false, false]) = true := by
    rw [wordSubsetClopenBool_eq_true_iff, ← Encoding.set_def, idEncoding_set]
  rw [ite_eq_left hsub]
  simp only [List.append_nil, List.isEmpty_nil, ↓reduceIte, List.length_singleton, ceMeas,
    runningMaxCap_ceMu1_le6 (by decide : ([false, false] : List Bool).length ≤ 6), Part.map_some,
    mul_one, Part.bind_some]
  have hq : ((2 : ℚ) - 1) / 2 = 1 / 2 := by norm_num
  rw [hq]
  have hcap2 : litWeightedCap ceMeas ([1] ++ [1 / 2]) [false, false] = Part.some (3 / 2) := by
    rw [litWeightedCap_append_singleton, hc1, Part.bind_some, ite_eq_left (by norm_num)]
    simp [ceMeas, runningMaxCap_ceMu1_le6 (by decide : ([false, false] : List Bool).length ≤ 6)]
    norm_num
  rw [hcap2, Part.bind_some]
  have hpair15 : Nat.pair 15 15 = 255 := by norm_num [Nat.pair]
  have hu255 : (255 : ℕ).unpair = (15, 15) := by rw [← hpair15, Nat.unpair_pair]
  have ha' : binaryWordEquiv (255 : ℕ).unpair.1 = ceB4 := by rw [hu255, bwe_15]
  have hb'' : binaryWordEquiv (255 : ℕ).unpair.2 = ceB4 := by rw [hu255, bwe_15]
  have hrfind : Nat.rfind (litSearchPred idEncoding ceMeas [false, false] [false, false]
      (2 * ([] : List Bool).length + 2) ([1] ++ [1 / 2]) (3 / 2)) = Part.some 255 := by
    refine Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ⟨?_, ?_⟩)
    · dsimp only [litSearchPred]
      rw [ha', hb'']
      have hcond : (decide ([false, false] <+: ceB4) &&
          decide (ceB4.length = [false, false].length + (2 * ([] : List Bool).length + 2)) &&
          decide ([false, false] <+: ceB4) &&
          wordSubsetClopenBool ceB4 (idEncoding.gen ceB4)) = true := by
        have hs : wordSubsetClopenBool ceB4 (idEncoding.gen ceB4) = true := by
          rw [wordSubsetClopenBool_eq_true_iff, ← Encoding.set_def, idEncoding_set]
        have hpf : [false, false] <+: ceB4 := by decide
        have hl : ceB4.length = [false, false].length + (2 * ([] : List Bool).length + 2) := by
          decide
        simp only [hpf, decide_true, hl, Bool.and_self, hs]
      rw [ite_eq_left hcond]
      have hcap0 : litWeightedCap ceMeas [1] ceB4 = Part.some 1 := by
        rw [show ([1] : List ℚ) = [] ++ [1] by rfl, litWeightedCap_append_singleton,
          litWeightedCap_nil, Part.bind_some, ite_eq_left (by norm_num)]
        simp [ceMeas, runningMaxCap_ceMu0_le4 (by decide : ceB4.length ≤ 4)]
      have hcap4 : litWeightedCap ceMeas ([1] ++ [1 / 2]) ceB4 = Part.some (3 / 2) := by
        rw [litWeightedCap_append_singleton, hcap0, Part.bind_some, ite_eq_left (by norm_num)]
        simp [ceMeas, runningMaxCap_ceMu1_le6 (by decide : ceB4.length ≤ 6)]
        norm_num
      rw [hcap4, Part.map_some]; simp
    · intro m hm
      dsimp only [litSearchPred]
      split_ifs with hcond
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq, wordSubsetClopenBool_eq_true_iff,
          ← Encoding.set_def, idEncoding_set, PiNat.wordCylinder_subset_wordCylinder_iff] at hcond
        have ha_len : (binaryWordEquiv m.unpair.1).length = 4 := by
          simpa using hcond.1.1.2
        have hb_len : 4 ≤ (binaryWordEquiv m.unpair.2).length := ha_len ▸ hcond.2.length_le
        have h1 : 15 ≤ m.unpair.1 := by
          simpa [ha_len] using two_pow_le_binaryWordEquiv_symm (binaryWordEquiv m.unpair.1)
        have h2 : 15 ≤ m.unpair.2 := by
          have := two_pow_le_binaryWordEquiv_symm (binaryWordEquiv m.unpair.2)
          have hpow : 16 ≤ 2 ^ (binaryWordEquiv m.unpair.2).length :=
            (show 2 ^ 4 = 16 by norm_num) ▸ Nat.pow_le_pow_right zero_lt_two hb_len
          simp only [Equiv.symm_apply_apply] at this; omega
        have hpair : 255 ≤ m := by
          calc (255 : ℕ) = Nat.pair 15 15 := hpair15.symm
            _ ≤ Nat.pair m.unpair.1 m.unpair.2 := nat_pair_mono h1 h2
            _ = m := Nat.pair_unpair m
        omega
      · exact Part.mem_some _
  rw [hrfind, Part.map_some, ha', hb'']; rfl

private lemma ceMu0_b5 : ceMu0.capital ceB5 = Part.some (5 / 4) := by
  have hb4 : ceMu0Prefix ceB4 4 = (2 : ℚ)⁻¹ ^ 4 :=
    Part.some_inj.mp (ceMu0_prefix_le4 (by decide))
  have hpref : ceMu0Prefix ceB5 5 = (5 / 8) * (2 : ℚ)⁻¹ ^ 4 := by
    have h4 : ceMu0Prefix ceB5 4 = ceMu0Prefix ceB4 4 :=
      (ceMu0Prefix_eq_of_isPrefix (by decide : ceB4 <+: ceB5) 4 (by decide)).symm
    rw [show (5 : ℕ) = 4 + 1 by rfl, ceMu0Prefix, h4, hb4]
    have ht : ceB5.take 4 = ceB4 := by decide
    have hg : ceB5.getD 4 false = false := by decide
    rw [ht, hg]; simp [ceMu0Step]
  rw [RatPartialMeasure.capital_def]
  have hto : ceMu0.toFun ceB5 = Part.some ((5 / 8) * (2 : ℚ)⁻¹ ^ 4) := by
    change Part.some (ceMu0Prefix ceB5 ceB5.length) = _
    rw [show ceB5.length = 5 by decide, hpref]
  rw [hto, show ceB5.length = 5 by decide, Part.map_some]
  norm_num

private lemma ceMu0_b6 : ceMu0.capital ceB6 = Part.some (3 / 4) := by
  have hb5 : ceMu0Prefix ceB5 5 = (5 / 8) * (2 : ℚ)⁻¹ ^ 4 := by
    have h := ceMu0_b5
    rw [RatPartialMeasure.capital_def] at h
    have hto : ceMu0.toFun ceB5 = Part.some (ceMu0Prefix ceB5 5) := rfl
    rw [hto, show ceB5.length = 5 by decide, Part.map_some, Part.some_inj] at h
    linarith
  have hpref : ceMu0Prefix ceB6 6 = (3 / 16) * (2 : ℚ)⁻¹ ^ 4 := by
    have h5 : ceMu0Prefix ceB6 5 = ceMu0Prefix ceB5 5 :=
      (ceMu0Prefix_eq_of_isPrefix (by decide : ceB5 <+: ceB6) 5 (by decide)).symm
    rw [show (6 : ℕ) = 5 + 1 by rfl, ceMu0Prefix, h5, hb5]
    have ht : ceB6.take 5 = ceB5 := by decide
    have hg : ceB6.getD 5 false = false := by decide
    rw [ht, hg, ceMu0Step, ite_eq_right (by decide : ceB5 ≠ ceB4), ite_eq_left rfl]
    simp; ring
  rw [RatPartialMeasure.capital_def]
  have hto : ceMu0.toFun ceB6 = Part.some ((3 / 16) * (2 : ℚ)⁻¹ ^ 4) := by
    change Part.some (ceMu0Prefix ceB6 ceB6.length) = _
    rw [show ceB6.length = 6 by decide, hpref]
  rw [hto, show ceB6.length = 6 by decide, Part.map_some]
  norm_num

private lemma runningMaxCap_ceMu0_b5 : runningMaxCap ceMu0 ceB5 = Part.some (5 / 4) := by
  rw [show ceB5 = ceB4 ++ [false] by decide, runningMaxCap_append_singleton,
    runningMaxCap_ceMu0_le4 (by decide : ceB4.length ≤ 4),
    show ceB4 ++ [false] = ceB5 by decide, ceMu0_b5]
  simp; norm_num

private lemma runningMaxCap_ceMu0_b6 : runningMaxCap ceMu0 ceB6 = Part.some (5 / 4) := by
  rw [show ceB6 = ceB5 ++ [false] by decide, runningMaxCap_append_singleton,
    runningMaxCap_ceMu0_b5, show ceB5 ++ [false] = ceB6 by decide, ceMu0_b6]
  simp; norm_num

private lemma ceMu0_b6_child (v : Bool) :
    ceMu0.capital (ceB6 ++ [v]) = Part.some (if v then 0 else 3 / 2) := by
  have hb6 : ceMu0Prefix ceB6 6 = (3 / 16) * (2 : ℚ)⁻¹ ^ 4 := by
    have h := ceMu0_b6
    rw [RatPartialMeasure.capital_def] at h
    have hto : ceMu0.toFun ceB6 = Part.some (ceMu0Prefix ceB6 6) := rfl
    rw [hto, show ceB6.length = 6 by decide, Part.map_some, Part.some_inj] at h
    linarith
  have hpref : ceMu0Prefix (ceB6 ++ [v]) 7 = if v then 0 else (3 / 16) * (2 : ℚ)⁻¹ ^ 4 := by
    have h6 : ceMu0Prefix (ceB6 ++ [v]) 6 = ceMu0Prefix ceB6 6 :=
      (ceMu0Prefix_eq_of_isPrefix (List.prefix_append ceB6 [v]) 6 (by decide)).symm
    rw [show (7 : ℕ) = 6 + 1 by rfl, ceMu0Prefix, h6, hb6]
    have ht : (ceB6 ++ [v]).take 6 = ceB6 := by simp [ceB6]
    have hg : (ceB6 ++ [v]).getD 6 false = v := by simp [ceB6, List.getD_eq_getElem?_getD]
    rw [ht, hg, ceMu0Step, ite_eq_right (by decide : ceB6 ≠ ceB4),
      ite_eq_right (by decide : ceB6 ≠ ceB5), ite_eq_left rfl]
  rw [RatPartialMeasure.capital_def]
  have hto : ceMu0.toFun (ceB6 ++ [v]) =
      Part.some (if v then 0 else (3 / 16) * (2 : ℚ)⁻¹ ^ 4) := by
    change Part.some (ceMu0Prefix (ceB6 ++ [v]) (ceB6 ++ [v]).length) = _
    rw [show (ceB6 ++ [v]).length = 7 by simp [ceB6], hpref]
  rw [hto, show (ceB6 ++ [v]).length = 7 by simp [ceB6], Part.map_some]
  cases v <;> norm_num

private lemma ceMu1_b6_child (v : Bool) :
    ceMu1.capital (ceB6 ++ [v]) = Part.some (if v then 2 else 0) := by
  have hb6 : ceMu1Prefix ceB6 6 = (2 : ℚ)⁻¹ ^ 6 :=
    Part.some_inj.mp (ceMu1_prefix_le6 (by decide : ceB6.length ≤ 6))
  have hpref : ceMu1Prefix (ceB6 ++ [v]) 7 = if v then (2 : ℚ)⁻¹ ^ 6 else 0 := by
    have h6 : ceMu1Prefix (ceB6 ++ [v]) 6 = ceMu1Prefix ceB6 6 :=
      (ceMu1Prefix_eq_of_isPrefix (List.prefix_append ceB6 [v]) 6 (by decide)).symm
    rw [show (7 : ℕ) = 6 + 1 by rfl, ceMu1Prefix, h6, hb6]
    have ht : (ceB6 ++ [v]).take 6 = ceB6 := by simp [ceB6]
    have hg : (ceB6 ++ [v]).getD 6 false = v := by simp [ceB6, List.getD_eq_getElem?_getD]
    rw [ht, hg, ceMu1Step, ite_eq_left rfl]
  rw [RatPartialMeasure.capital_def]
  have hto : ceMu1.toFun (ceB6 ++ [v]) = Part.some (if v then (2 : ℚ)⁻¹ ^ 6 else 0) := by
    change Part.some (ceMu1Prefix (ceB6 ++ [v]) (ceB6 ++ [v]).length) = _
    rw [show (ceB6 ++ [v]).length = 7 by simp [ceB6], hpref]
  rw [hto, show (ceB6 ++ [v]).length = 7 by simp [ceB6], Part.map_some]
  cases v <;> norm_num

private lemma ceLitWeighted_b6 :
    litWeightedCap ceMeas [1, 1 / 2, 0] ceB6 = Part.some (7 / 4) := by
  rw [show ([1, 1 / 2, 0] : List ℚ) = [1, 1 / 2] ++ [0] by rfl, litWeightedCap_append_singleton,
    show ([1, 1 / 2] : List ℚ) = [1] ++ [1 / 2] by rfl, litWeightedCap_append_singleton,
    show ([1] : List ℚ) = [] ++ [1] by rfl, litWeightedCap_append_singleton, litWeightedCap_nil,
    Part.bind_some, ite_eq_left (by norm_num)]
  have h0 : runningMaxCap (ceMeas ([] : List ℚ).length) ceB6 = Part.some (5 / 4) := by
    simpa [ceMeas] using runningMaxCap_ceMu0_b6
  have h1 : runningMaxCap (ceMeas (([] ++ [1] : List ℚ).length)) ceB6 = Part.some 1 := by
    simpa [ceMeas] using runningMaxCap_ceMu1_le6 (by decide : ceB6.length ≤ 6)
  rw [h0, Part.map_some, Part.bind_some, ite_eq_left (by norm_num : (0 : ℚ) < 1 / 2),
    h1, Part.map_some, Part.bind_some, ite_eq_right (by norm_num : ¬ (0 : ℚ) < 0)]
  norm_num

private lemma ceLitWeighted_b6_child (v : Bool) :
    litWeightedCap ceMeas [1, 1 / 2, 0] (ceB6 ++ [v]) = Part.some (if v then 9 / 4 else 2) := by
  rw [show ([1, 1 / 2, 0] : List ℚ) = [1, 1 / 2] ++ [0] by rfl, litWeightedCap_append_singleton,
    show ([1, 1 / 2] : List ℚ) = [1] ++ [1 / 2] by rfl, litWeightedCap_append_singleton,
    show ([1] : List ℚ) = [] ++ [1] by rfl, litWeightedCap_append_singleton, litWeightedCap_nil,
    Part.bind_some, ite_eq_left (by norm_num)]
  have h0 : runningMaxCap (ceMeas ([] : List ℚ).length) (ceB6 ++ [v]) =
      Part.some (if v then 5 / 4 else 3 / 2) := by
    change runningMaxCap ceMu0 (ceB6 ++ [v]) = _
    rw [runningMaxCap_append_singleton, runningMaxCap_ceMu0_b6, ceMu0_b6_child v, Part.bind_some,
      Part.map_some]
    cases v <;> norm_num
  have h1 : runningMaxCap (ceMeas (([] ++ [1] : List ℚ).length)) (ceB6 ++ [v]) =
      Part.some (if v then 2 else 1) := by
    change runningMaxCap ceMu1 (ceB6 ++ [v]) = _
    rw [runningMaxCap_append_singleton, runningMaxCap_ceMu1_le6 (by decide : ceB6.length ≤ 6),
      ceMu1_b6_child v, Part.bind_some, Part.map_some]
    cases v <;> norm_num
  rw [h0, Part.map_some, Part.bind_some, ite_eq_left (by norm_num : (0 : ℚ) < 1 / 2),
    h1, Part.map_some, Part.bind_some, ite_eq_right (by norm_num : ¬ (0 : ℚ) < 0)]
  cases v <;> norm_num

/-- Non-vacuity witness for the literal Section 3 counterexample setup (`idEncoding`, `ceMeas`,
`ceSeq`). -/
theorem nonvacuity_ceLitSetup :
    IsComputableEncoding idEncoding ∧
    (∀ i : ℕ, Partrec (ceMeas i).toFun) ∧
    Partrec₂ (fun i w ↦ (ceMeas i).toFun w) ∧
    LitAllH idEncoding ceMeas ceSeq := by
  refine ⟨isComputableEncoding_idEncoding, partrec_ceMeas_apply, partrec₂_ceMeas, ?_⟩
  intro k hk1 hk2
  rw [ceSeq_def, List.length_cons, List.length_cons, List.length_singleton] at hk2
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl
  · rw [show ceSeq.take 1 = [] ++ [[]] by rfl, litAssumpH_append_singleton]
    refine ⟨[], [], [], Part.eq_some_iff.mp (litFQ_nil _ _), ?_⟩
    rw [ite_eq_left rfl]
    intro b' _ _
    change (ceMu0.toFun b').Dom
    exact trivial
  · rw [show ceSeq.take 2 = [[]] ++ [[]] by rfl, litAssumpH_append_singleton]
    refine ⟨[false, false], [false, false], [1], Part.eq_some_iff.mp litFQ_ceSeq_one, ?_⟩
    rw [ite_eq_left rfl]
    intro b' _ _
    change (ceMu1.toFun b').Dom
    exact trivial
  · rw [show ceSeq.take 3 = [[], []] ++ [[false, false]] by rfl, litAssumpH_append_singleton]
    refine ⟨ceB4, ceB4, [1, 1 / 2], Part.eq_some_iff.mp litFQ_ceSeq_two, ?_⟩
    rw [ite_eq_right (by decide : [false, false] ≠ [])]
    have hce : ceB4 ++ [false, false] = ceB6 := by decide
    rw [List.length_cons, List.length_singleton, ceMeas, hce]
    refine ⟨by simp [ceMu2, ceB6], 7 / 4, ?_, by norm_num⟩
    have h74 : (7 / 4 : ℚ) ∈ litWeightedCap ceMeas [1, 1 / 2, 0] ceB6 := by
      rw [ceLitWeighted_b6]; exact Part.mem_some _
    rw [show ([1, 1 / 2, 0] : List ℚ) = [1, 1 / 2] ++ [0] by rfl,
      litWeightedCap_append_singleton, Part.mem_bind_iff] at h74
    obtain ⟨acc, hacc, hrest⟩ := h74
    simp only [lt_self_iff_false, ↓reduceIte, Part.mem_some_iff] at hrest
    rwa [hrest]

/-- **Refutation of `\label{cl_v}` (`L261-265`)**: under the literal Section 3 definitions and
all standing assumptions `LitAllH`, on `b' = 0⁶` (`ceB6`) we have `C_2(b') = 7/4 < 2` while both
extensions satisfy `2 ≤ C_2(b'0) = 2` and `2 ≤ C_2(b'1) = 9/4`. -/
theorem not_claim_cl_v_literal :
    ∃ (E : Encoding) (μ : ℕ → RatPartialMeasure) (x : List (List Bool)) (s : List Bool)
      (a b b' : List Bool) (qs : List ℚ) (q c : ℚ),
      IsComputableEncoding E ∧
      (∀ i : ℕ, Partrec (μ i).toFun) ∧
      Partrec₂ (fun i w ↦ (μ i).toFun w) ∧
      LitAllH E μ (x ++ [s]) ∧
      ((a, b), qs) ∈ litFQ E μ x ∧
      (if s = [] then
        ∃ cb ∈ litWeightedCap μ qs b, ∃ m ∈ runningMaxCap (μ qs.length) b,
          q = (2 - cb) / (2 * m)
      else q = 0) ∧
      b <+: b' ∧
      c ∈ litWeightedCap μ (qs ++ [q]) b' ∧
      c < 2 ∧
      ∀ v : Bool, (litWeightedCap μ (qs ++ [q]) (b' ++ [v])).Dom ∧
        ∀ cv ∈ litWeightedCap μ (qs ++ [q]) (b' ++ [v]), 2 ≤ cv := by
  obtain ⟨hE, hμ1, hμ2, hall⟩ := nonvacuity_ceLitSetup
  refine ⟨idEncoding, ceMeas, [[], []], [false, false], ceB4, ceB4, ceB6, [1, 1 / 2], 0, 7 / 4,
    hE, hμ1, hμ2, hall, Part.eq_some_iff.mp litFQ_ceSeq_two, by simp, ⟨[false, false], by decide⟩,
    ?_, by norm_num, ?_⟩
  · rw [show ([1, 1 / 2] ++ [0] : List ℚ) = [1, 1 / 2, 0] by rfl, ceLitWeighted_b6]
    exact Part.mem_some _
  · intro v
    rw [show ([1, 1 / 2] ++ [0] : List ℚ) = [1, 1 / 2, 0] by rfl, ceLitWeighted_b6_child v]
    refine ⟨trivial, fun cv hcv ↦ ?_⟩
    rw [Part.mem_some_iff] at hcv; subst hcv
    cases v <;> norm_num

/-- **Refutation of `\label{cl_indstep}` (`L281-285`)**: under the literal Section 3 definitions and
all standing assumptions `LitAllH`, `litFQ idEncoding ceMeas ceSeq` diverges (`¬ Dom`). -/
theorem not_claim_cl_indstep_literal :
    ∃ (E : Encoding) (μ : ℕ → RatPartialMeasure) (x : List (List Bool)),
      IsComputableEncoding E ∧
      (∀ i : ℕ, Partrec (μ i).toFun) ∧
      Partrec₂ (fun i w ↦ (μ i).toFun w) ∧
      LitAllH E μ x ∧ ¬ (litFQ E μ x).Dom := by
  obtain ⟨hE, hμ1, hμ2, hall⟩ := nonvacuity_ceLitSetup
  refine ⟨idEncoding, ceMeas, ceSeq, hE, hμ1, hμ2, hall, ?_⟩
  rw [ceSeq_def, show ([[], [], [false, false]] : List (List Bool)) = [[], []] ++ [[false, false]]
    by rfl, litFQ_append_singleton_step, litFQ_ceSeq_two, Part.bind_some]
  dsimp only [litFQStep]
  have hcb : litWeightedCap ceMeas [1, 1 / 2] ceB4 = Part.some (3 / 2) := by
    rw [show ([1, 1 / 2] : List ℚ) = [1] ++ [1 / 2] by rfl, litWeightedCap_append_singleton,
      show ([1] : List ℚ) = [] ++ [1] by rfl, litWeightedCap_append_singleton, litWeightedCap_nil]
    simp [ceMeas, runningMaxCap_ceMu0_le4 (by decide : ceB4.length ≤ 4),
      runningMaxCap_ceMu1_le6 (by decide : ceB4.length ≤ 6)]
    norm_num
  rw [hcb, Part.bind_some, ite_eq_left (by norm_num)]
  have hsub : wordSubsetClopenBool ceB4 (idEncoding.gen ceB4) = true := by
    rw [wordSubsetClopenBool_eq_true_iff, ← Encoding.set_def, idEncoding_set]
  rw [ite_eq_left hsub]
  simp only [show ([false, false] : List Bool).isEmpty = false by rfl, Bool.false_eq_true,
    ↓reduceIte, Part.bind_some, show ceB4 ++ [false, false] = ceB6 by decide,
    show ([1, 1 / 2] ++ [0] : List ℚ) = [1, 1 / 2, 0] by rfl, ceLitWeighted_b6,
    show 2 * ([false, false] : List Bool).length + 2 = 6 by rfl]
  intro hdom
  rw [Part.dom_iff_mem] at hdom
  obtain ⟨y, hy⟩ := hdom
  rw [Part.mem_map_iff] at hy
  obtain ⟨k, hk, -⟩ := hy
  have hspec := Nat.rfind_spec hk
  dsimp only [litSearchPred] at hspec
  split_ifs at hspec with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq, wordSubsetClopenBool_eq_true_iff,
      ← Encoding.set_def, idEncoding_set, PiNat.wordCylinder_subset_wordCylinder_iff] at hcond
    have hlen : 10 ≤ (binaryWordEquiv k.unpair.2).length := by
      have := hcond.1.1.2; rw [show ceB4.length = 4 by decide] at this
      have := hcond.2.length_le; omega
    have hpref : ceB6 <+: binaryWordEquiv k.unpair.2 := hcond.1.2
    obtain ⟨t, ht⟩ := hpref
    rcases t with _ | ⟨v, t'⟩
    · simp only [List.append_nil] at ht; rw [← ht] at hlen; simp [ceB6] at hlen
    · have hv_pref : ceB6 ++ [v] <+: binaryWordEquiv k.unpair.2 := ⟨t', by rw [← ht]; simp⟩
      rw [Part.mem_map_iff] at hspec
      obtain ⟨c'', hc'', hle_b⟩ := hspec
      have hle : c'' ≤ 7 / 4 := by split_ifs at hle_b with h; exact h
      have hv_in : (if v then (9 / 4 : ℚ) else 2) ∈
          litWeightedCap ceMeas [1, 1 / 2, 0] (ceB6 ++ [v]) := by
        rw [ceLitWeighted_b6_child v]; exact Part.mem_some _
      have hmono := litWeightedCap_mono_isPrefix hv_pref hv_in hc''
      cases v <;> norm_num at hmono <;> linarith
  · simp at hspec

end Counterexamples

end Papers.arxiv_2610_13585
