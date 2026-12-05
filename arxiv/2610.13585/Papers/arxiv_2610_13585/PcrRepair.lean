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

public import Papers.arxiv_2610_13585.PcrErrata

/-!
# Stopped-Martingale Repair for Section 3 (`arXiv:2610.13585v1`)

Sharp stopped-martingale repair for Section 3 of Tomislav Petrović, *"How far is
Kolmogorov-Loveland randomness from Martin-Löf randomness?"* (`arXiv:2610.13585v1`), replacing
the running supremum in `C_n` by the stopped martingale `stoppedCap (μ i) (2 / q_i)` frozen at
threshold `2 / q_i` and proving computability, `repaired_cl_v`, `repaired_cl_indstep`, and
`repaired_cl_H`.

## Main declarations

- `stoppedCap`, `repairedWeightedCap`, `repaired_cl_v`, `RepairedAssumpH`, `RepairedAllH`,
  `repairedFQ`, `partrec_repairedFQ`, `repaired_cl_indstep`, `repaired_cl_H`.
-/

public section

namespace Papers.arxiv_2610_13585

open Computability

section StoppedMartingaleRepair

private def stoppedCapPrefix (μ : RatPartialMeasure) (B : ℚ) (s : List Bool) :
    ℕ → Part (Bool × ℚ)
  | 0 => (μ.capital []).map fun c ↦ (if B ≤ c then true else false, c)
  | k + 1 => (stoppedCapPrefix μ B s k).bind fun st ↦
    if st.1 then Part.some st
    else (μ.capital (s.take (k + 1))).map fun c ↦ (if B ≤ c then true else false, c)

/-- Stopped martingale capital freezing at the shortest prefix `k ≤ |s|` where
`B ≤ \dot μ(s[0:k])`. -/
def stoppedCap (μ : RatPartialMeasure) (B : ℚ) (s : List Bool) : Part ℚ :=
  (stoppedCapPrefix μ B s s.length).map Prod.snd

private lemma stoppedCap_def (μ : RatPartialMeasure) (B : ℚ) (s : List Bool) :
    stoppedCap μ B s = (stoppedCapPrefix μ B s s.length).map Prod.snd := by rfl

private lemma stoppedCapPrefix_eq_of_isPrefix (μ : RatPartialMeasure) (B : ℚ) {a s : List Bool}
    (has : a <+: s) :
    ∀ k ≤ a.length, stoppedCapPrefix μ B a k = stoppedCapPrefix μ B s k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hka := Nat.le_of_succ_le hk
    rw [stoppedCapPrefix, stoppedCapPrefix, ih hka]
    obtain ⟨t, rfl⟩ := has
    rw [List.take_append_of_le_length hk]

private lemma stoppedCapPrefix_inv (μ : RatPartialMeasure) (B : ℚ) (s : List Bool) :
    ∀ (k : ℕ), k ≤ s.length → ∀ (fl : Bool) (q : ℚ), (fl, q) ∈ stoppedCapPrefix μ B s k →
      (fl = true ↔ B ≤ q) ∧ 0 ≤ q ∧
        (fl = false → q ∈ μ.capital (s.take k) ∧
          ∀ j ≤ k, ∃ c ∈ μ.capital (s.take j), c < B) ∧
        (fl = true → ∃ j ≤ k, q ∈ μ.capital (s.take j)) := by
  intro k hk fl q hq; induction k generalizing fl q with
  | zero =>
    rw [stoppedCapPrefix, Part.mem_map_iff] at hq; obtain ⟨c, hc, heq⟩ := hq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    refine ⟨?_, μ.capital_nonneg hc, fun hfl ↦ ⟨by simpa using hc, fun j hj ↦ ?_⟩,
      fun _ ↦ ⟨0, le_rfl, by simpa using hc⟩⟩
    · by_cases h : B ≤ c <;> simp [h]
    · obtain rfl : j = 0 := Nat.le_zero.mp hj
      refine ⟨c, by simpa using hc, ?_⟩
      by_cases h : B ≤ c
      · simp [h] at hfl
      · exact not_le.mp h
  | succ k ih =>
    rw [stoppedCapPrefix, Part.mem_bind_iff] at hq; obtain ⟨⟨fl₀, q₀⟩, h₀, hrest⟩ := hq
    obtain ⟨hinv, hnn₀, hf₀, ht₀⟩ := ih (Nat.le_of_succ_le hk) fl₀ q₀ h₀
    cases fl₀
    · simp only [Bool.false_eq_true, ↓reduceIte, Part.mem_map_iff] at hrest
      obtain ⟨c, hc, heq⟩ := hrest; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      refine ⟨?_, μ.capital_nonneg hc, fun hfl ↦ ⟨hc, fun j hj ↦ ?_⟩,
        fun _ ↦ ⟨k + 1, le_rfl, hc⟩⟩
      · by_cases h : B ≤ c <;> simp [h]
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le hj)) with hlt | rfl
        · exact (hf₀ rfl).2 j (Nat.le_of_lt_succ hlt)
        · by_cases h : B ≤ c
          · simp [h] at hfl
          · exact ⟨c, hc, not_le.mp h⟩
    · simp only [↓reduceIte, Part.mem_some_iff, Prod.mk.injEq] at hrest
      rcases hrest with ⟨rfl, rfl⟩; obtain ⟨j, hj, hcj⟩ := ht₀ rfl
      refine ⟨hinv, hnn₀, ?_, fun _ ↦ ⟨j, hj.trans (Nat.le_succ k), hcj⟩⟩
      intro h; cases h

/-- Base value of `stoppedCap` at `[]`. -/
@[simp, grind =]
lemma stoppedCap_nil (μ : RatPartialMeasure) (B : ℚ) : stoppedCap μ B [] = Part.some 1 := by
  rw [stoppedCap_def, List.length_nil, stoppedCapPrefix, ratCapital_nil, Part.map_some,
    Part.map_some]

/-- Domain characterization for `stoppedCap`. -/
theorem stoppedCap_dom_iff (μ : RatPartialMeasure) (B : ℚ) (s : List Bool) :
    (stoppedCap μ B s).Dom ↔
      (μ.toFun s).Dom ∨ ∃ k ≤ s.length, ∃ c ∈ μ.capital (s.take k), B ≤ c := by
  rw [stoppedCap_def, Part.dom_iff_mem]
  constructor
  · rintro ⟨q, hq⟩; rw [Part.mem_map_iff] at hq
    obtain ⟨⟨fl, q₀⟩, hst, rfl⟩ := hq
    obtain ⟨hinv, _, hf, ht⟩ := stoppedCapPrefix_inv μ B s s.length le_rfl fl q₀ hst
    cases fl
    · left; obtain ⟨hq', -⟩ := hf rfl; rw [List.take_length] at hq'
      exact (ratCapital_dom_iff μ s).mp hq'.1
    · right; obtain ⟨j, hj, hcj⟩ := ht rfl; exact ⟨j, hj, q₀, hcj, hinv.mp rfl⟩
  · have hpref_dom : ∀ m : ℕ,
        (∀ j ≤ m, (μ.toFun (s.take j)).Dom) → (stoppedCapPrefix μ B s m).Dom := by
      intro m; induction m with
      | zero =>
        intro hdom; rw [stoppedCapPrefix, Part.dom_iff_mem]
        obtain ⟨c₀, hc₀⟩ :=
          Part.dom_iff_mem.mp ((ratCapital_dom_iff μ []).mpr (hdom 0 (Nat.zero_le _)))
        exact ⟨_, (Part.mem_map_iff _).mpr ⟨c₀, hc₀, rfl⟩⟩
      | succ m ih =>
        intro hdom; rw [stoppedCapPrefix]
        obtain ⟨⟨fl₀, q₀⟩, h₀⟩ := Part.dom_iff_mem.mp
          (ih fun j hj ↦ hdom j (hj.trans (Nat.le_succ m)))
        cases fl₀ with
        | true => exact Part.dom_iff_mem.mpr ⟨(true, q₀), Part.mem_bind_iff.mpr ⟨_, h₀, by simp⟩⟩
        | false =>
          obtain ⟨c₀, hc₀⟩ := Part.dom_iff_mem.mp
            ((ratCapital_dom_iff μ (s.take (m + 1))).mpr (hdom (m + 1) le_rfl))
          refine Part.dom_iff_mem.mpr ⟨(if B ≤ c₀ then true else false, c₀),
            Part.mem_bind_iff.mpr ⟨(false, q₀), h₀, ?_⟩⟩
          simp only [Bool.false_eq_true, ↓reduceIte, Part.mem_map_iff]; exact ⟨c₀, hc₀, rfl⟩
    rintro (hs | ⟨k, hk, c, hc, hBc⟩)
    · obtain ⟨st, hst⟩ := Part.dom_iff_mem.mp
        (hpref_dom s.length fun j _ ↦ μ.dom_prefix (List.take_prefix j s) hs)
      exact ⟨st.2, (Part.mem_map_iff _).mpr ⟨st, hst, rfl⟩⟩
    · have hkdom := hpref_dom k fun j hj ↦
        μ.dom_prefix (List.take_prefix_take_left hj) ((ratCapital_dom_iff μ (s.take k)).mp hc.1)
      obtain ⟨⟨flk, qk⟩, hqk⟩ := Part.dom_iff_mem.mp hkdom
      obtain ⟨hinv, -, hf, -⟩ := stoppedCapPrefix_inv μ B s k hk flk qk hqk
      have htrue : flk = true := by
        cases flk with
        | true => rfl
        | false =>
          obtain ⟨c', hc', _⟩ := (hf rfl).2 k le_rfl
          have := Part.mem_unique hc hc'; linarith
      subst htrue
      suffices ∀ m, (true, qk) ∈ stoppedCapPrefix μ B s (k + m) by
        have := this (s.length - k); rw [Nat.add_sub_of_le hk] at this
        exact ⟨qk, (Part.mem_map_iff _).mpr ⟨(true, qk), this, rfl⟩⟩
      intro m; induction m with
      | zero => simpa using hqk
      | succ m ih => rw [← Nat.add_assoc, stoppedCapPrefix]
                     exact Part.mem_bind_iff.mpr ⟨(true, qk), ih, by simp⟩

/-- Every value of `stoppedCap` is nonnegative. -/
lemma stoppedCap_nonneg {μ : RatPartialMeasure} {B : ℚ} {s : List Bool} {q : ℚ}
    (hq : q ∈ stoppedCap μ B s) : 0 ≤ q := by
  rw [stoppedCap_def, Part.mem_map_iff] at hq
  obtain ⟨⟨fl, q'⟩, hst, rfl⟩ := hq
  exact (stoppedCapPrefix_inv μ B s s.length le_rfl fl q' hst).2.1

/-- `stoppedCap` never exceeds `runningMaxCap`. -/
theorem stoppedCap_le_runningMaxCap {μ : RatPartialMeasure} {B : ℚ} {s : List Bool} {q r : ℚ}
    (hq : q ∈ stoppedCap μ B s) (hr : r ∈ runningMaxCap μ s) : q ≤ r := by
  rw [stoppedCap_def, Part.mem_map_iff] at hq
  obtain ⟨⟨fl, q'⟩, hst, rfl⟩ := hq
  obtain ⟨-, -, hf, ht⟩ := stoppedCapPrefix_inv μ B s s.length le_rfl fl q' hst
  cases fl
  · have hq' := (hf rfl).1; rw [List.take_length] at hq'; exact capital_le_runningMaxCap hq' hr
  · obtain ⟨j, hj, hcj⟩ := ht rfl
    have hdomj : (runningMaxCap μ (s.take j)).Dom :=
      (runningMaxCap_dom_iff μ (s.take j)).mpr ((ratCapital_dom_iff μ _).mp hcj.1)
    exact (capital_le_runningMaxCap hcj (Part.get_mem hdomj)).trans
      (runningMaxCap_mono_isPrefix (List.take_prefix j s) (Part.get_mem hdomj) hr)

/-- Once `stoppedCap` reaches or exceeds `B`, it stays frozen on every extension of `a`. -/
theorem stoppedCap_mono_of_ge {μ : RatPartialMeasure} {B : ℚ} {a b : List Bool} (hab : a <+: b)
    {q : ℚ} (hq : q ∈ stoppedCap μ B a) (hge : B ≤ q) : q ∈ stoppedCap μ B b := by
  rw [stoppedCap_def, Part.mem_map_iff] at hq ⊢
  obtain ⟨⟨fl, q'⟩, hst, rfl⟩ := hq
  obtain ⟨hinv, -⟩ := stoppedCapPrefix_inv μ B a a.length le_rfl fl q' hst
  obtain rfl : fl = true := hinv.mpr hge
  obtain ⟨t, rfl⟩ := hab
  rw [stoppedCapPrefix_eq_of_isPrefix μ B (List.prefix_append a t) a.length le_rfl] at hst
  suffices ∀ m, (true, q') ∈ stoppedCapPrefix μ B (a ++ t) (a.length + m) by
    refine ⟨(true, q'), ?_, rfl⟩; simpa [List.length_append] using this t.length
  intro m; induction m with
  | zero => simpa using hst
  | succ m ih => rw [← Nat.add_assoc, stoppedCapPrefix]; exact Part.mem_bind_iff.mpr ⟨_, ih,
    by simp⟩

/-- If `μ.capital` stays strictly below `B` on all proper prefixes of `s`, then
`stoppedCap μ B s = μ.capital s`. -/
theorem stoppedCap_eq_capital_of_lt {μ : RatPartialMeasure} {B : ℚ} {s : List Bool}
    (hlt : ∀ k < s.length, ∃ c ∈ μ.capital (s.take k), c < B) :
    stoppedCap μ B s = μ.capital s := by
  cases s using List.reverseRecOn with
  | nil => simp [ratCapital_nil]
  | append_singleton a v =>
    have hdoma : (μ.toFun a).Dom := by
      obtain ⟨c, hc, -⟩ := hlt a.length (by simp)
      rw [List.take_append_of_le_length le_rfl, List.take_length] at hc
      exact (ratCapital_dom_iff μ a).mp hc.1
    have hpref : ∀ k ≤ a.length, (false, (μ.capital (a.take k)).get
        ((ratCapital_dom_iff μ _).mpr (μ.dom_prefix (List.take_prefix k a) hdoma))) ∈
        stoppedCapPrefix μ B (a ++ [v]) k := by
      intro k hk; induction k with
      | zero =>
        rw [stoppedCapPrefix, Part.mem_map_iff]
        obtain ⟨c, hc, hcB⟩ := hlt 0 (by simp)
        have hc0 : c ∈ μ.capital [] := by simpa using hc
        have hc0' : c ∈ μ.capital (a.take 0) := by simpa using hc0
        refine ⟨c, hc0, ?_⟩
        rw [ite_eq_right (not_le.mpr hcB)]
        exact Prod.ext rfl (Part.get_eq_of_mem hc0' _).symm
      | succ k ih =>
        rw [stoppedCapPrefix, Part.mem_bind_iff]
        refine ⟨_, ih (Nat.le_of_succ_le hk), ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, Part.mem_map_iff]
        obtain ⟨c, hc, hcB⟩ := hlt (k + 1) (by simp; omega)
        have hca : c ∈ μ.capital (a.take (k + 1)) := by
          rwa [List.take_append_of_le_length hk] at hc
        refine ⟨c, hc, ?_⟩
        rw [ite_eq_right (not_le.mpr hcB)]
        congr 1; exact (Part.get_eq_of_mem hca _).symm
    have ha' := hpref a.length le_rfl
    have hstep : stoppedCapPrefix μ B (a ++ [v]) (a.length + 1) =
        (μ.capital (a ++ [v])).map fun c ↦ (if B ≤ c then true else false, c) := by
      rw [stoppedCapPrefix, Part.eq_some_iff.mpr ha', Part.bind_some]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (a ++ [v]).take (a.length + 1) = a ++ [v] by simp]
    rw [stoppedCap_def, List.length_append, List.length_singleton, hstep, Part.map_map]
    exact Part.map_id' (fun _ ↦ rfl) _

/-- Martingale averaging identity for `stoppedCap` when `v < B` and `(μ.toFun (a ++ [false])).Dom`.
-/
theorem stoppedCap_sibling_avg_of_lt {μ : RatPartialMeasure} {B : ℚ} {a : List Bool} {v : ℚ}
    (hv : v ∈ stoppedCap μ B a) (hlt : v < B) (h0 : (μ.toFun (a ++ [false])).Dom) :
    ∃ v₀ ∈ stoppedCap μ B (a ++ [false]), ∃ v₁ ∈ stoppedCap μ B (a ++ [true]),
      (v₀ + v₁) / 2 = v := by
  rw [stoppedCap_def, Part.mem_map_iff] at hv
  obtain ⟨⟨fl, q⟩, hst, rfl⟩ := hv
  obtain ⟨hinv, -, hf, -⟩ := stoppedCapPrefix_inv μ B a a.length le_rfl fl q hst
  have hfl : fl = false := by
    cases fl with | false => rfl | true => exact False.elim ((not_le.mpr hlt) (hinv.mp rfl))
  subst hfl; obtain ⟨hqa, hlt_all⟩ := hf rfl; rw [List.take_length] at hqa
  have hlt_child : ∀ u : Bool, ∀ k < (a ++ [u]).length,
      ∃ c ∈ μ.capital ((a ++ [u]).take k), c < B := fun u k hk ↦ by
    rw [List.length_append, List.length_singleton, Nat.lt_succ_iff] at hk
    obtain ⟨c, hc, hcB⟩ := hlt_all k hk
    exact ⟨c, by rwa [List.take_append_of_le_length hk], hcB⟩
  have h1 := μ.sibling_dom a false h0
  rw [stoppedCap_eq_capital_of_lt (hlt_child false), stoppedCap_eq_capital_of_lt (hlt_child true)]
  have hc0 : (μ.capital (a ++ [false])).Dom := (ratCapital_dom_iff μ _).mpr h0
  have hc1 : (μ.capital (a ++ [true])).Dom := (ratCapital_dom_iff μ _).mpr h1
  exact ⟨_, Part.get_mem hc0, _, Part.get_mem hc1,
    ratCapital_sibling_avg h0 hqa (Part.get_mem hc0) (Part.get_mem hc1)⟩

/-- If `μ.capital a ≥ B` at some prefix `a <+: s`, then `stoppedCap μ B s` halts and is `≥ B`. -/
theorem le_stoppedCap_of_capital_ge {μ : RatPartialMeasure} {B : ℚ} {a s : List Bool}
    (has : a <+: s) {c : ℚ} (hc : c ∈ μ.capital a) (hge : B ≤ c) :
    ∃ q ∈ stoppedCap μ B s, B ≤ q := by
  have hc' : c ∈ μ.capital (s.take a.length) := by obtain ⟨t, rfl⟩ := has; simpa using hc
  have hdom : (stoppedCap μ B s).Dom :=
    (stoppedCap_dom_iff μ B s).mpr (Or.inr ⟨a.length, has.length_le, c, hc', hge⟩)
  refine ⟨(stoppedCap μ B s).get hdom, Part.get_mem hdom, ?_⟩
  have hmem := Part.get_mem hdom
  change (stoppedCap μ B s).get hdom ∈ (stoppedCapPrefix μ B s s.length).map Prod.snd at hmem
  rw [Part.mem_map_iff] at hmem; obtain ⟨⟨fl, q⟩, hst, hq⟩ := hmem
  dsimp only at hq; rw [← hq]
  obtain ⟨hinv, -, hf, -⟩ := stoppedCapPrefix_inv μ B s s.length le_rfl fl q hst
  cases fl
  · obtain ⟨c', hc'', _⟩ := (hf rfl).2 a.length has.length_le
    rw [Part.mem_unique hc' hc''] at hge; linarith
  · exact hinv.mp rfl

private lemma partrec_stoppedCap_param {α : Type*} [Primcodable α] {μ : α → RatPartialMeasure}
    (hμ : Partrec fun p : α × List Bool ↦ (μ p.1).toFun p.2) :
    Partrec fun p : (α × ℚ) × List Bool ↦ stoppedCap (μ p.1.1) p.1.2 p.2 := by
  have hcap := partrec_ratCapital hμ
  let g : (α × ℚ) × List Bool →. Bool × ℚ := fun p ↦
    ((μ p.1.1).capital []).map fun c ↦ (if p.1.2 ≤ c then true else false, c)
  have hg : Partrec g := Partrec.map
    (hcap.comp ((Computable.fst.comp Computable.fst).pair (Computable.const ([] : List Bool))))
    (Computable₂.mk <| (computable_rat_ite_le
      (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd).pair
      Computable.snd)
  let h : (α × ℚ) × List Bool → ℕ × (Bool × ℚ) →. Bool × ℚ := fun p kst ↦
    if kst.2.1 then Part.some kst.2
    else ((μ p.1.1).capital (p.2.take (kst.1 + 1))).map fun c ↦
      (if p.1.2 ≤ c then true else false, c)
  have hh : Partrec₂ h := by
    let Q := ((α × ℚ) × List Bool) × (ℕ × (Bool × ℚ))
    have hk : Computable fun q : Q ↦ q.2.1 :=
      (Computable.fst (α := ℕ) (β := Bool × ℚ) |>.comp Computable.snd).of_eq fun _ ↦ rfl
    have htake : Computable fun q : Q ↦ q.1.2.take (q.2.1 + 1) :=
      Primrec.list_take.to_comp.comp ((Primrec.succ.to_comp.comp hk).of_eq fun _ ↦ rfl)
        (Computable.snd.comp Computable.fst)
    have hcap' := hcap.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair htake)
    have hmap : Computable₂ (fun (q : Q) (c : ℚ) ↦ (if q.1.1.2 ≤ c then true else false, c)) :=
      Computable₂.mk <| (computable_rat_ite_le
        (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        Computable.snd).pair Computable.snd
    have hfl : Computable fun q : Q ↦ q.2.2.1 := (Computable.fst (α := Bool) (β := ℚ) |>.comp
      (Computable.snd (α := ℕ) (β := Bool × ℚ) |>.comp Computable.snd)).of_eq fun _ ↦ rfl
    have hst : Computable fun q : Q ↦ q.2.2 :=
      (Computable.snd (α := ℕ) (β := Bool × ℚ) |>.comp Computable.snd).of_eq fun _ ↦ rfl
    exact (Partrec.cond hfl hst.partrec (Partrec.map hcap' hmap)).of_eq fun q ↦ by
      cases hq : q.2.2.1 <;> simp [h, hq]
  have hrec := Partrec.nat_rec (Primrec.list_length.to_comp.comp Computable.snd) hg hh
  refine (Partrec.map hrec (Computable.snd.comp Computable.snd).to₂).of_eq fun ⟨⟨a, B⟩, s⟩ ↦ ?_
  rw [stoppedCap_def]; congr 1
  suffices ∀ k, Nat.rec (g ((a, B), s))
      (fun y IH ↦ IH.bind fun st ↦ h ((a, B), s) (y, st)) k =
      stoppedCapPrefix (μ a) B s k from this s.length
  intro k; induction k with | zero => rfl | succ k ih => dsimp only; rw [ih]; rfl

/-- `stoppedCap μ B` is partial recursive whenever `μ.toFun` is partial recursive. -/
theorem partrec_stoppedCap {μ : RatPartialMeasure} (hμ : Partrec μ.toFun) (B : ℚ) :
    Partrec (stoppedCap μ B) := by
  have hp : Partrec fun p : Unit × List Bool ↦ (fun _ : Unit ↦ μ) p.1 |>.toFun p.2 :=
    hμ.comp Computable.snd
  exact (partrec_stoppedCap_param (μ := fun _ : Unit ↦ μ) hp).comp
    ((Computable.const ((), B)).pair Computable.id)

private def repairedWeightedCapAux (μ : ℕ → RatPartialMeasure) (qs : List ℚ) (b : List Bool) :
    ℕ → Part ℚ
  | 0 => Part.some 0
  | k + 1 => (repairedWeightedCapAux μ qs b k).bind fun acc ↦
    let q := qs.getD k 0
    if 0 < q then (stoppedCap (μ k) (2 / q) b).map fun m ↦ acc + q * m else Part.some acc

/-- Stopped-martingale weighted sum `∑_{i < n, q_i > 0} q_i * stoppedCap (μ i) (2 / q_i) b`. -/
def repairedWeightedCap (μ : ℕ → RatPartialMeasure) (qs : List ℚ) (b : List Bool) : Part ℚ :=
  repairedWeightedCapAux μ qs b qs.length

private lemma repairedWeightedCap_def (μ : ℕ → RatPartialMeasure) (qs : List ℚ) (b : List Bool) :
    repairedWeightedCap μ qs b = repairedWeightedCapAux μ qs b qs.length := by rfl

private lemma repairedWeightedCapAux_eq_of_isPrefix (μ : ℕ → RatPartialMeasure) {qs₁ qs₂ : List ℚ}
    (hqs : qs₁ <+: qs₂) (b : List Bool) :
    ∀ k ≤ qs₁.length, repairedWeightedCapAux μ qs₁ b k = repairedWeightedCapAux μ qs₂ b k := by
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < qs₁.length := hk
    rw [repairedWeightedCapAux, repairedWeightedCapAux, ih (Nat.le_of_succ_le hk)]
    obtain ⟨t, rfl⟩ := hqs
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

/-- Base value of `repairedWeightedCap` at `[]`. -/
@[simp, grind =]
lemma repairedWeightedCap_nil (μ : ℕ → RatPartialMeasure) (b : List Bool) :
    repairedWeightedCap μ [] b = Part.some 0 := by rfl

/-- Step equation for `repairedWeightedCap` on `qs ++ [q]`. -/
lemma repairedWeightedCap_append_singleton (μ : ℕ → RatPartialMeasure) (qs : List ℚ) (q : ℚ)
    (b : List Bool) :
    repairedWeightedCap μ (qs ++ [q]) b =
      (repairedWeightedCap μ qs b).bind fun acc ↦
        if 0 < q then (stoppedCap (μ qs.length) (2 / q) b).map fun m ↦ acc + q * m
        else Part.some acc := by
  rw [repairedWeightedCap_def, List.length_append, List.length_singleton, repairedWeightedCapAux,
    ← repairedWeightedCapAux_eq_of_isPrefix μ (List.prefix_append qs [q]) b qs.length le_rfl]
  simp [List.getD_eq_getElem?_getD, repairedWeightedCap_def]

/-- Every value of `repairedWeightedCap` is nonnegative. -/
lemma repairedWeightedCap_nonneg {μ : ℕ → RatPartialMeasure} {qs : List ℚ} {b : List Bool} {c : ℚ}
    (hc : c ∈ repairedWeightedCap μ qs b) : 0 ≤ c := by
  induction qs using List.reverseRecOn generalizing c with
  | nil => rw [repairedWeightedCap_nil, Part.mem_some_iff] at hc; subst hc; exact le_rfl
  | append_singleton qs q ih =>
    rw [repairedWeightedCap_append_singleton, Part.mem_bind_iff] at hc
    obtain ⟨acc, hacc, hrest⟩ := hc
    split_ifs at hrest with hq
    · rw [Part.mem_map_iff] at hrest; obtain ⟨m, hm, rfl⟩ := hrest
      exact add_nonneg (ih hacc) (mul_nonneg hq.le (stoppedCap_nonneg hm))
    · rw [Part.mem_some_iff] at hrest; subst hrest; exact ih hacc

/-- `repairedWeightedCap` is monotone in weight list `qs` under `<+:`. -/
lemma repairedWeightedCap_mono_qs_isPrefix {μ : ℕ → RatPartialMeasure} {qs₁ qs₂ : List ℚ}
    (hqs : qs₁ <+: qs₂) {b : List Bool} {c₁ c₂ : ℚ} (h₁ : c₁ ∈ repairedWeightedCap μ qs₁ b)
    (h₂ : c₂ ∈ repairedWeightedCap μ qs₂ b) : c₁ ≤ c₂ := by
  obtain ⟨t, rfl⟩ := hqs
  induction t using List.reverseRecOn generalizing c₂ with
  | nil => rw [List.append_nil] at h₂; exact le_of_eq (Part.mem_unique h₁ h₂)
  | append_singleton u q ih =>
    rw [← List.append_assoc, repairedWeightedCap_append_singleton, Part.mem_bind_iff] at h₂
    obtain ⟨acc, hacc, hrest⟩ := h₂; have ih' := ih hacc
    split_ifs at hrest with hq
    · rw [Part.mem_map_iff] at hrest; obtain ⟨m, hm, rfl⟩ := hrest
      linarith [mul_nonneg hq.le (stoppedCap_nonneg hm)]
    · rw [Part.mem_some_iff] at hrest; subst hrest; exact ih'

private lemma repairedWeightedCap_sibling_avg {μ : ℕ → RatPartialMeasure} {qs : List ℚ}
    {a : List Bool} {c : ℚ} (hc : c ∈ repairedWeightedCap μ qs a) (hc2 : c < 2)
    (hdom : ∀ i : ℕ, ∀ (hi : i < qs.length), 0 < qs[i] → ((μ i).toFun (a ++ [false])).Dom) :
    ∃ c₀ ∈ repairedWeightedCap μ qs (a ++ [false]),
      ∃ c₁ ∈ repairedWeightedCap μ qs (a ++ [true]), (c₀ + c₁) / 2 = c := by
  induction qs using List.reverseRecOn generalizing c with
  | nil =>
    rw [repairedWeightedCap_nil, Part.mem_some_iff] at hc; subst hc
    exact ⟨0, by simp, 0, by simp, by norm_num⟩
  | append_singleton qs q ih =>
    rw [repairedWeightedCap_append_singleton, Part.mem_bind_iff] at hc
    obtain ⟨acc, hacc, hrest⟩ := hc
    have hdom' : ∀ i : ℕ, ∀ (hi : i < qs.length), 0 < qs[i] → ((μ i).toFun (a ++ [false])).Dom :=
      fun i hi hqi ↦ hdom i (by simp [Nat.lt_succ_of_lt hi]) (by rwa [List.getElem_append_left hi])
    have hacc2 : acc < 2 := by
      split_ifs at hrest with hq
      · rw [Part.mem_map_iff] at hrest; obtain ⟨m, hm, rfl⟩ := hrest
        linarith [mul_nonneg hq.le (stoppedCap_nonneg hm)]
      · rw [Part.mem_some_iff] at hrest; subst hrest; exact hc2
    obtain ⟨c₀, hc₀, c₁, hc₁, havg⟩ := ih hacc hacc2 hdom'
    by_cases hq : 0 < q
    · rw [ite_eq_left hq, Part.mem_map_iff] at hrest; obtain ⟨m, hm, rfl⟩ := hrest
      have hm_lt : m < 2 / q := by
        rw [lt_div_iff₀ hq, mul_comm]; linarith [repairedWeightedCap_nonneg hacc]
      obtain ⟨m₀, hm₀, m₁, hm₁, hmavg⟩ :=
        stoppedCap_sibling_avg_of_lt hm hm_lt (hdom qs.length (by simp) (by simp [hq]))
      refine ⟨c₀ + q * m₀, ?_, c₁ + q * m₁, ?_, by linear_combination havg + q * hmavg⟩
      · rw [repairedWeightedCap_append_singleton, Part.mem_bind_iff]
        exact ⟨c₀, hc₀, by rw [ite_eq_left hq, Part.mem_map_iff]; exact ⟨m₀, hm₀, rfl⟩⟩
      · rw [repairedWeightedCap_append_singleton, Part.mem_bind_iff]
        exact ⟨c₁, hc₁, by rw [ite_eq_left hq, Part.mem_map_iff]; exact ⟨m₁, hm₁, rfl⟩⟩
    · rw [ite_eq_right hq, Part.mem_some_iff] at hrest; subst hrest
      refine ⟨c₀, ?_, c₁, ?_, havg⟩
      · rw [repairedWeightedCap_append_singleton, Part.mem_bind_iff]
        exact ⟨c₀, hc₀, by rw [ite_eq_right hq]; exact Part.mem_some _⟩
      · rw [repairedWeightedCap_append_singleton, Part.mem_bind_iff]
        exact ⟨c₁, hc₁, by rw [ite_eq_right hq]; exact Part.mem_some _⟩

/-- **Sharp repair of `\label{cl_v}`**: if `c ∈ repairedWeightedCap μ qs b'`, `c < 2`, and every
active `μ_i` (`q_i > 0`) is defined on `b' ++ [false]`, then at least one child `b' ++ [v]` has
`cv ≤ c < 2`. -/
theorem repaired_cl_v {μ : ℕ → RatPartialMeasure} {qs : List ℚ} {b' : List Bool} {c : ℚ}
    (hc : c ∈ repairedWeightedCap μ qs b') (hc2 : c < 2)
    (hdom : ∀ i : ℕ, ∀ (hi : i < qs.length), 0 < qs[i] → ((μ i).toFun (b' ++ [false])).Dom) :
    ∃ v : Bool, ∃ cv ∈ repairedWeightedCap μ qs (b' ++ [v]), cv ≤ c ∧ cv < 2 := by
  obtain ⟨c₀, hc₀, c₁, hc₁, havg⟩ := repairedWeightedCap_sibling_avg hc hc2 hdom
  by_cases hle : c₀ ≤ c
  · exact ⟨false, c₀, hc₀, hle, hle.trans_lt hc2⟩
  · have hle1 : c₁ ≤ c := by linarith
    exact ⟨true, c₁, hc₁, hle1, hle1.trans_lt hc2⟩

private def repairedCapLeAux (μ : ℕ → RatPartialMeasure) (qs : List ℚ) (b : List Bool) :
    ℕ → Part (Option ℚ)
  | 0 => Part.some (some 0)
  | k + 1 => (repairedCapLeAux μ qs b k).bind fun acc? ↦
    match acc? with
    | none => Part.some none
    | some acc =>
      let q := qs.getD k 0
      if 0 < q then
        if acc < 2 then (stoppedCap (μ k) (2 / q) b).map fun m ↦ some (acc + q * m)
        else Part.some none
      else Part.some (some acc)

private lemma repairedCapLeAux_sound {μ : ℕ → RatPartialMeasure} {qs : List ℚ} {b : List Bool} :
    ∀ k (acc : ℚ), some acc ∈ repairedCapLeAux μ qs b k →
      acc ∈ repairedWeightedCapAux μ qs b k := by
  intro k acc h
  induction k generalizing acc with
  | zero =>
    rw [repairedCapLeAux, Part.mem_some_iff, Option.some.injEq] at h
    subst h; exact Part.mem_some _
  | succ k ih =>
    rw [repairedCapLeAux, Part.mem_bind_iff] at h
    obtain ⟨acc?, hacc?, hrest⟩ := h
    rcases acc? with _ | acc₀
    · rw [Part.mem_some_iff] at hrest; cases hrest
    · rw [repairedWeightedCapAux, Part.mem_bind_iff]
      refine ⟨acc₀, ih acc₀ hacc?, ?_⟩; dsimp only at hrest ⊢
      by_cases hq : 0 < qs.getD k 0
      · by_cases h2 : acc₀ < 2
        · rw [ite_eq_left hq, ite_eq_left h2, Part.mem_map_iff] at hrest
          obtain ⟨m, hm, heq⟩ := hrest; cases heq
          rw [ite_eq_left hq, Part.mem_map_iff]; exact ⟨m, hm, rfl⟩
        · rw [ite_eq_left hq, ite_eq_right h2, Part.mem_some_iff] at hrest; cases hrest
      · rw [ite_eq_right hq, Part.mem_some_iff, Option.some.injEq] at hrest; subst hrest
        rw [ite_eq_right hq]; exact Part.mem_some _

private lemma repairedWeightedCapAux_nonneg {μ : ℕ → RatPartialMeasure} {qs : List ℚ}
    {b : List Bool} : ∀ k, ∀ acc ∈ repairedWeightedCapAux μ qs b k, 0 ≤ acc := by
  intro k; induction k with
  | zero => intro acc h; rw [repairedWeightedCapAux, Part.mem_some_iff] at h; subst h; exact le_rfl
  | succ k ih =>
    intro acc h; rw [repairedWeightedCapAux, Part.mem_bind_iff] at h; obtain ⟨acc₀, hacc₀, hrest⟩ :=
      h
    by_cases hq : 0 < qs.getD k 0
    · rw [ite_eq_left hq, Part.mem_map_iff] at hrest; obtain ⟨m, hm, rfl⟩ := hrest
      exact add_nonneg (ih acc₀ hacc₀) (mul_nonneg hq.le (stoppedCap_nonneg hm))
    · rw [ite_eq_right hq, Part.mem_some_iff] at hrest; rw [hrest]; exact ih acc₀ hacc₀

private lemma repairedCapLeAux_complete {μ : ℕ → RatPartialMeasure} {qs : List ℚ} {b : List Bool} :
    ∀ k (acc : ℚ), acc ∈ repairedWeightedCapAux μ qs b k → acc < 2 →
      some acc ∈ repairedCapLeAux μ qs b k := by
  intro k acc h hlt; induction k generalizing acc with
  | zero => rw [repairedWeightedCapAux, Part.mem_some_iff] at h; subst h; exact Part.mem_some _
  | succ k ih =>
    rw [repairedWeightedCapAux, Part.mem_bind_iff] at h; obtain ⟨acc₀, hacc₀, hrest⟩ := h
    have hnn₀ := repairedWeightedCapAux_nonneg k acc₀ hacc₀
    rw [repairedCapLeAux, Part.mem_bind_iff]
    by_cases hq : 0 < qs.getD k 0
    · rw [ite_eq_left hq, Part.mem_map_iff] at hrest; obtain ⟨m, hm, rfl⟩ := hrest
      have hacc₀_lt : acc₀ < 2 := by linarith [mul_nonneg hq.le (stoppedCap_nonneg hm)]
      refine ⟨some acc₀, ih acc₀ hacc₀ hacc₀_lt, ?_⟩
      dsimp only; rw [ite_eq_left hq, ite_eq_left hacc₀_lt, Part.mem_map_iff]; exact ⟨m, hm, rfl⟩
    · rw [ite_eq_right hq, Part.mem_some_iff] at hrest
      refine ⟨some acc₀, ih acc₀ hacc₀ (hrest ▸ hlt), ?_⟩
      dsimp only; rw [ite_eq_right hq, hrest]; exact Part.mem_some _

private lemma repairedCapLeAux_dom {μ : ℕ → RatPartialMeasure} {qs : List ℚ} {b : List Bool}
    {k : ℕ} (hdom : ∀ j < k, 0 < qs.getD j 0 →
      (∃ acc ∈ repairedWeightedCapAux μ qs b j, acc < 2) → ((μ j).toFun b).Dom) :
    (repairedCapLeAux μ qs b k).Dom := by
  induction k with
  | zero => simp [repairedCapLeAux]
  | succ k ih =>
    rw [repairedCapLeAux]
    obtain ⟨acc?, hacc?⟩ := Part.dom_iff_mem.mp (ih fun j hj ↦ hdom j (Nat.lt_succ_of_lt hj))
    rcases acc? with _ | acc
    · exact Part.dom_iff_mem.mpr ⟨none, Part.mem_bind_iff.mpr ⟨none, hacc?, Part.mem_some _⟩⟩
    · by_cases hq : 0 < qs.getD k 0
      · by_cases h2 : acc < 2
        · have hsc : (stoppedCap (μ k) (2 / qs.getD k 0) b).Dom :=
            (stoppedCap_dom_iff (μ k) _ b).mpr (Or.inl
              (hdom k (Nat.lt_succ_self k) hq ⟨acc, repairedCapLeAux_sound k acc hacc?, h2⟩))
          refine Part.dom_iff_mem.mpr ⟨some (acc + qs.getD k 0 *
            (stoppedCap (μ k) (2 / qs.getD k 0) b).get hsc),
            Part.mem_bind_iff.mpr ⟨some acc, hacc?, ?_⟩⟩
          dsimp only; rw [ite_eq_left hq, ite_eq_left h2, Part.mem_map_iff]
          exact ⟨_, Part.get_mem hsc, rfl⟩
        · exact Part.dom_iff_mem.mpr ⟨none, Part.mem_bind_iff.mpr ⟨some acc, hacc?, by
            dsimp only; rw [ite_eq_left hq, ite_eq_right h2]; exact Part.mem_some _⟩⟩
      · exact Part.dom_iff_mem.mpr ⟨some acc, Part.mem_bind_iff.mpr ⟨some acc, hacc?, by
          dsimp only; rw [ite_eq_right hq]; exact Part.mem_some _⟩⟩

private def repairedSearchPred (E : Encoding) (μ : ℕ → RatPartialMeasure)
    (a b b' : List Bool) (d : ℕ) (qs' : List ℚ) (c' : ℚ) (k : ℕ) : Part Bool :=
  let a' := binaryWordEquiv k.unpair.1
  let b'' := binaryWordEquiv k.unpair.2
  if decide (a <+: a') && decide (a'.length = a.length + d) && decide (b' <+: b'') &&
      decide (b.length < b''.length) && wordSubsetClopenBool b'' (E.gen a') then
    (repairedCapLeAux μ qs' b'' qs'.length).map fun acc? ↦
      match acc? with | none => false | some acc => if acc ≤ c' then true else false
  else Part.some false

private def repairedFQStep (E : Encoding) (μ : ℕ → RatPartialMeasure) (s : List Bool)
    (st : (List Bool × List Bool) × List ℚ) : Part ((List Bool × List Bool) × List ℚ) :=
  let a := st.1.1; let b := st.1.2; let qs := st.2
  (repairedWeightedCap μ qs b).bind fun c ↦
    if c < 2 then
      if wordSubsetClopenBool b (E.gen a) then
        let b' := b ++ s
        let qPart :=
          if s.isEmpty then (runningMaxCap (μ qs.length) b).map fun m ↦ (2 - c) / (2 * m)
          else Part.some 0
        qPart.bind fun q ↦
          let qs' := qs ++ [q]
          (repairedWeightedCap μ qs' b').bind fun c' ↦
            if c' < 2 then
              (Nat.rfind (repairedSearchPred E μ a b b' (2 * s.length + 2) qs' c')).map fun k ↦
                ((binaryWordEquiv k.unpair.1, binaryWordEquiv k.unpair.2), qs')
            else Part.none
      else Part.none
    else Part.none

private def repairedFQPrefix (E : Encoding) (μ : ℕ → RatPartialMeasure)
    (x : List (List Bool)) : ℕ → Part ((List Bool × List Bool) × List ℚ)
  | 0 => Part.some (([], []), [])
  | k + 1 => (repairedFQPrefix E μ x k).bind (repairedFQStep E μ (x.getD k []))

/-- Repaired Section 3 combined partial recursion `(F, Q)` using `repairedWeightedCap` and
strict extension `b.length < b''.length`. -/
def repairedFQ (E : Encoding) (μ : ℕ → RatPartialMeasure) (x : List (List Bool)) :
    Part ((List Bool × List Bool) × List ℚ) :=
  repairedFQPrefix E μ x x.length

private lemma repairedFQ_def (E : Encoding) (μ : ℕ → RatPartialMeasure) (x : List (List Bool)) :
    repairedFQ E μ x = repairedFQPrefix E μ x x.length := by rfl

private lemma repairedFQPrefix_eq_of_isPrefix (E : Encoding) (μ : ℕ → RatPartialMeasure)
    {x y : List (List Bool)} (hxy : x <+: y) :
    ∀ k ≤ x.length, repairedFQPrefix E μ x k = repairedFQPrefix E μ y k := by
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < x.length := hk
    rw [repairedFQPrefix, repairedFQPrefix, ih (Nat.le_of_succ_le hk)]
    obtain ⟨t, rfl⟩ := hxy; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

/-- Base value of `repairedFQ` on the empty list `[]`. -/
@[simp, grind =]
lemma repairedFQ_nil (E : Encoding) (μ : ℕ → RatPartialMeasure) :
    repairedFQ E μ [] = Part.some (([], []), []) := by rfl

private lemma repairedFQ_append_singleton (E : Encoding) (μ : ℕ → RatPartialMeasure)
    (x : List (List Bool)) (s : List Bool) :
    repairedFQ E μ (x ++ [s]) = (repairedFQ E μ x).bind (repairedFQStep E μ s) := by
  rw [repairedFQ_def, List.length_append, List.length_singleton, repairedFQPrefix,
    ← repairedFQPrefix_eq_of_isPrefix E μ (List.prefix_append x [s]) x.length le_rfl]
  simp [List.getD_eq_getElem?_getD, repairedFQ_def]

/-- Length invariant: any output `((a, b), qs) ∈ repairedFQ E μ x` has `qs.length = x.length`. -/
lemma repairedFQ_length_qs {E : Encoding} {μ : ℕ → RatPartialMeasure} {x : List (List Bool)}
    {a b : List Bool} {qs : List ℚ} (h : ((a, b), qs) ∈ repairedFQ E μ x) :
    qs.length = x.length := by
  induction x using List.reverseRecOn generalizing a b qs with
  | nil => rw [repairedFQ_nil, Part.mem_some_iff] at h; rcases h with ⟨_, rfl⟩; rfl
  | append_singleton x s ih =>
    rw [repairedFQ_append_singleton, Part.mem_bind_iff] at h
    obtain ⟨⟨⟨a₀, b₀⟩, qs₀⟩, h₀, hstep⟩ := h
    dsimp only [repairedFQStep] at hstep; rw [Part.mem_bind_iff] at hstep
    obtain ⟨c, -, hif⟩ := hstep
    by_cases hc : c < 2
    swap; · rw [ite_eq_right hc] at hif; exact False.elim (Part.notMem_none _ hif)
    rw [ite_eq_left hc] at hif
    by_cases hsub : wordSubsetClopenBool b₀ (E.gen a₀) = true
    swap; · rw [ite_eq_right hsub] at hif; exact False.elim (Part.notMem_none _ hif)
    rw [ite_eq_left hsub, Part.mem_bind_iff] at hif; obtain ⟨q, -, hrest⟩ := hif
    rw [Part.mem_bind_iff] at hrest; obtain ⟨c', -, hif2⟩ := hrest
    by_cases hc' : c' < 2
    swap; · rw [ite_eq_right hc'] at hif2; exact False.elim (Part.notMem_none _ hif2)
    rw [ite_eq_left hc', Part.mem_map_iff] at hif2; obtain ⟨k, -, heq⟩ := hif2
    rcases Prod.mk.inj heq with ⟨_, rfl⟩; simp [ih h₀]

/-- Repaired Section 3 assumption `H(x')` using `repairedWeightedCap`. -/
def RepairedAssumpH (E : Encoding) (μ : ℕ → RatPartialMeasure) (x' : List (List Bool)) : Prop :=
  match x'.reverse with
  | [] => True
  | s :: rx =>
    let x := rx.reverse
    ∃ a b qs, ((a, b), qs) ∈ repairedFQ E μ x ∧
      if s = [] then
        ∀ b' : List Bool, b <+: b' →
          (∃ c ∈ repairedWeightedCap μ qs b', c < 2) → ((μ x.length).toFun b').Dom
      else
        ¬ ((μ x.length).toFun (b ++ s)).Dom ∧ ∃ c ∈ repairedWeightedCap μ qs (b ++ s), c < 2

/-- Definitional unfolding of `RepairedAssumpH`. -/
lemma repairedAssumpH_def (E : Encoding) (μ : ℕ → RatPartialMeasure) (x' : List (List Bool)) :
    RepairedAssumpH E μ x' =
      (match x'.reverse with
      | [] => True
      | s :: rx =>
        let x := rx.reverse
        ∃ a b qs, ((a, b), qs) ∈ repairedFQ E μ x ∧
          if s = [] then
            ∀ b' : List Bool, b <+: b' →
              (∃ c ∈ repairedWeightedCap μ qs b', c < 2) → ((μ x.length).toFun b').Dom
          else
            ¬ ((μ x.length).toFun (b ++ s)).Dom ∧
              ∃ c ∈ repairedWeightedCap μ qs (b ++ s), c < 2) := by rfl

/-- Characterization of `RepairedAssumpH` on `x ++ [s]`. -/
lemma repairedAssumpH_append_singleton (E : Encoding) (μ : ℕ → RatPartialMeasure)
    (x : List (List Bool)) (s : List Bool) :
    RepairedAssumpH E μ (x ++ [s]) ↔
      ∃ a b qs, ((a, b), qs) ∈ repairedFQ E μ x ∧
        if s = [] then
          ∀ b' : List Bool, b <+: b' →
            (∃ c ∈ repairedWeightedCap μ qs b', c < 2) → ((μ x.length).toFun b').Dom
        else
          ¬ ((μ x.length).toFun (b ++ s)).Dom ∧
            ∃ c ∈ repairedWeightedCap μ qs (b ++ s), c < 2 := by simp [RepairedAssumpH]

/-- Repaired all-prefix assumption `RepairedAllH`. -/
def RepairedAllH (E : Encoding) (μ : ℕ → RatPartialMeasure) (x : List (List Bool)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ x.length → RepairedAssumpH E μ (x.take k)

/-- Definitional unfolding of `RepairedAllH`. -/
lemma repairedAllH_def (E : Encoding) (μ : ℕ → RatPartialMeasure) (x : List (List Bool)) :
    RepairedAllH E μ x = ∀ k : ℕ, 1 ≤ k → k ≤ x.length → RepairedAssumpH E μ (x.take k) := by rfl

/-- Logical characterization of `RepairedAllH`. -/
@[simp, grind =]
lemma repairedAllH_iff {E : Encoding} {μ : ℕ → RatPartialMeasure} {x : List (List Bool)} :
    RepairedAllH E μ x ↔ ∀ k : ℕ, 1 ≤ k → k ≤ x.length → RepairedAssumpH E μ (x.take k) := by rfl

private lemma partrec_repairedWeightedCap (μ : ℕ → RatPartialMeasure)
    (hμ : Partrec₂ fun i s ↦ (μ i).toFun s) :
    Partrec₂ fun qs b ↦ repairedWeightedCap μ qs b := by
  have hsc : Partrec fun p : (ℕ × ℚ) × List Bool ↦ stoppedCap (μ p.1.1) p.1.2 p.2 :=
    partrec_stoppedCap_param hμ
  let h : List ℚ × List Bool → ℕ × ℚ →. ℚ := fun p kacc ↦
    let q := p.1.getD kacc.1 0
    if 0 < q then (stoppedCap (μ kacc.1) (2 / q) p.2).map fun m ↦ kacc.2 + q * m
    else Part.some kacc.2
  have hh : Partrec₂ h := by
    have hqs : Computable fun z : (List ℚ × List Bool) × (ℕ × ℚ) ↦ z.1.1 :=
      (Computable.fst (α := List ℚ) (β := List Bool) |>.comp Computable.fst).of_eq fun _ ↦ rfl
    have hk : Computable fun z : (List ℚ × List Bool) × (ℕ × ℚ) ↦ z.2.1 :=
      (Computable.fst (α := ℕ) (β := ℚ) |>.comp Computable.snd).of_eq fun _ ↦ rfl
    have hq : Computable fun z : (List ℚ × List Bool) × (ℕ × ℚ) ↦ z.1.1.getD z.2.1 0 :=
      (Primrec.list_getD (0 : ℚ)).to_comp.comp hqs hk
    have hdiv : Computable fun z : (List ℚ × List Bool) × (ℕ × ℚ) ↦ 2 / z.1.1.getD z.2.1 0 :=
      computable_rat_div.comp (Computable.const (2 : ℚ)) hq
    have hb : Computable fun z : (List ℚ × List Bool) × (ℕ × ℚ) ↦ z.1.2 :=
      (Computable.snd (α := List ℚ) (β := List Bool) |>.comp Computable.fst).of_eq fun _ ↦ rfl
    have hsc' : Partrec fun z : (List ℚ × List Bool) × (ℕ × ℚ) ↦
        stoppedCap (μ z.2.1) (2 / z.1.1.getD z.2.1 0) z.1.2 :=
      hsc.comp ((hk.pair hdiv).pair hb)
    have hacc : Computable fun z : (List ℚ × List Bool) × (ℕ × ℚ) ↦ z.2.2 :=
      (Computable.snd (α := ℕ) (β := ℚ) |>.comp Computable.snd).of_eq fun _ ↦ rfl
    have hmap : Computable₂ (fun (z : (List ℚ × List Bool) × (ℕ × ℚ)) (m : ℚ) ↦
        z.2.2 + z.1.1.getD z.2.1 0 * m) :=
      Computable₂.mk <| computable_rat_add.comp (hacc.comp Computable.fst)
        (computable_rat_mul.comp (hq.comp Computable.fst) Computable.snd)
    exact (partrec_rat_ite_lt (Computable.const (0 : ℚ)) hq
      (Partrec.map hsc' hmap) hacc.partrec).to₂
  refine (Partrec.nat_rec (Primrec.list_length.to_comp.comp Computable.fst)
    (Computable.const (0 : ℚ)).partrec hh).of_eq fun p ↦ ?_
  rcases p with ⟨qs, b⟩
  change Nat.rec (Part.some (0 : ℚ)) (fun y IH ↦ IH.bind fun acc ↦ h (qs, b) (y, acc)) qs.length =
    repairedWeightedCap μ qs b
  rw [repairedWeightedCap_def]
  suffices ∀ k, Nat.rec (Part.some (0 : ℚ)) (fun y IH ↦ IH.bind fun acc ↦ h (qs, b) (y, acc)) k =
      repairedWeightedCapAux μ qs b k from this qs.length
  intro k; induction k with | zero => rfl | succ k ih => dsimp only; rw [ih]; rfl

private lemma partrec_repairedCapLePos (μ : ℕ → RatPartialMeasure)
    (hμ : Partrec₂ fun i s ↦ (μ i).toFun s) :
    Partrec fun z : ((List ℚ × List Bool) × ℕ) × ℚ ↦
      let q := z.1.1.1.getD z.1.2 0
      if z.2 < 2 then (stoppedCap (μ z.1.2) (2 / q) z.1.1.2).map fun m ↦ some (z.2 + q * m)
      else Part.some (none : Option ℚ) := by
  have hsc : Partrec fun p : (ℕ × ℚ) × List Bool ↦ stoppedCap (μ p.1.1) p.1.2 p.2 :=
    partrec_stoppedCap_param hμ
  have hqs : Computable fun z : ((List ℚ × List Bool) × ℕ) × ℚ ↦ z.1.1.1 :=
    (Computable.fst (α := List ℚ) (β := List Bool) |>.comp
      (Computable.fst (α := List ℚ × List Bool) (β := ℕ) |>.comp Computable.fst)).of_eq
      fun _ ↦ rfl
  have hb : Computable fun z : ((List ℚ × List Bool) × ℕ) × ℚ ↦ z.1.1.2 :=
    (Computable.snd (α := List ℚ) (β := List Bool) |>.comp
      (Computable.fst (α := List ℚ × List Bool) (β := ℕ) |>.comp Computable.fst)).of_eq
      fun _ ↦ rfl
  have hk : Computable fun z : ((List ℚ × List Bool) × ℕ) × ℚ ↦ z.1.2 :=
    (Computable.snd (α := List ℚ × List Bool) (β := ℕ) |>.comp Computable.fst).of_eq
      fun _ ↦ rfl
  have hq : Computable fun z : ((List ℚ × List Bool) × ℕ) × ℚ ↦ z.1.1.1.getD z.1.2 0 :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp hqs hk
  have hdiv : Computable fun z : ((List ℚ × List Bool) × ℕ) × ℚ ↦ 2 / z.1.1.1.getD z.1.2 0 :=
    computable_rat_div.comp (Computable.const (2 : ℚ)) hq
  have hsc' : Partrec fun z : ((List ℚ × List Bool) × ℕ) × ℚ ↦
      stoppedCap (μ z.1.2) (2 / z.1.1.1.getD z.1.2 0) z.1.1.2 :=
    (hsc.comp ((hk.pair hdiv).pair hb)).of_eq fun _ ↦ rfl
  have hmap : Computable₂ (fun (z : ((List ℚ × List Bool) × ℕ) × ℚ) (m : ℚ) ↦
      some (z.2 + z.1.1.1.getD z.1.2 0 * m)) :=
    Computable₂.mk <| (Computable.option_some (α := ℚ) |>.comp (computable_rat_add.comp
      ((Computable.snd (α := (List ℚ × List Bool) × ℕ) (β := ℚ)).comp Computable.fst)
      (computable_rat_mul.comp (hq.comp Computable.fst) Computable.snd))).of_eq fun _ ↦ rfl
  have hm := Partrec.map hsc' hmap
  exact (partrec_rat_ite_lt (Computable.snd (α := (List ℚ × List Bool) × ℕ) (β := ℚ))
    (Computable.const (2 : ℚ)) hm (Computable.const (none : Option ℚ)).partrec).of_eq fun _ ↦ rfl

private lemma partrec_repairedCapLeInner (μ : ℕ → RatPartialMeasure)
    (hμ : Partrec₂ fun i s ↦ (μ i).toFun s) :
    Partrec fun z : ((List ℚ × List Bool) × ℕ) × ℚ ↦
      let q := z.1.1.1.getD z.1.2 0
      if 0 < q then
        if z.2 < 2 then (stoppedCap (μ z.1.2) (2 / q) z.1.1.2).map fun m ↦ some (z.2 + q * m)
        else Part.some none
      else Part.some (some z.2) := by
  have hq : Computable fun z : ((List ℚ × List Bool) × ℕ) × ℚ ↦ z.1.1.1.getD z.1.2 0 :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp
      ((Computable.fst (α := List ℚ) (β := List Bool) |>.comp
        (Computable.fst (α := List ℚ × List Bool) (β := ℕ) |>.comp Computable.fst)).of_eq
        fun _ ↦ rfl)
      ((Computable.snd (α := List ℚ × List Bool) (β := ℕ) |>.comp Computable.fst).of_eq
        fun _ ↦ rfl)
  have helse : Partrec fun z : ((List ℚ × List Bool) × ℕ) × ℚ ↦ Part.some (some z.2) :=
    ((Computable.option_some (α := ℚ)).comp
      (Computable.snd (α := (List ℚ × List Bool) × ℕ) (β := ℚ))).partrec.of_eq fun _ ↦ rfl
  exact (partrec_rat_ite_lt (Computable.const (0 : ℚ)) hq
    (partrec_repairedCapLePos μ hμ) helse).of_eq fun _ ↦ rfl

private lemma partrec_repairedCapLeAux (μ : ℕ → RatPartialMeasure)
    (hμ : Partrec₂ fun i s ↦ (μ i).toFun s) :
    Partrec fun p : List ℚ × List Bool ↦ repairedCapLeAux μ p.1 p.2 p.1.length := by
  let h : List ℚ × List Bool → ℕ × Option ℚ →. Option ℚ := fun p kacc ↦
    match kacc.2 with
    | none => Part.some none
    | some acc =>
      let q := p.1.getD kacc.1 0
      if 0 < q then
        if acc < 2 then (stoppedCap (μ kacc.1) (2 / q) p.2).map fun m ↦ some (acc + q * m)
        else Part.some none
      else Part.some (some acc)
  have hh : Partrec₂ h := by
    have hk : Computable fun z : (List ℚ × List Bool) × (ℕ × Option ℚ) ↦ z.2.1 :=
      (Computable.fst (α := ℕ) (β := Option ℚ) |>.comp Computable.snd).of_eq fun _ ↦ rfl
    have ho : Computable fun z : (List ℚ × List Bool) × (ℕ × Option ℚ) ↦ z.2.2 :=
      (Computable.snd (α := ℕ) (β := Option ℚ) |>.comp Computable.snd).of_eq fun _ ↦ rfl
    have hnone : Partrec fun _ : (List ℚ × List Bool) × (ℕ × Option ℚ) ↦
        Part.some (none : Option ℚ) := (Computable.const (none : Option ℚ)).partrec
    refine (Partrec.cond (Primrec.option_isSome.to_comp.comp ho)
      ((partrec_repairedCapLeInner μ hμ).comp ((Computable.fst.pair hk).pair
        (Primrec.option_getD.to_comp.comp ho (Computable.const (0 : ℚ)))))
      hnone).to₂.of_eq fun z ↦ ?_
    rcases z with ⟨⟨qs, b⟩, ⟨k, _ | acc⟩⟩ <;> rfl
  refine (Partrec.nat_rec (Primrec.list_length.to_comp.comp Computable.fst)
    (Computable.const (some (0 : ℚ))).partrec hh).of_eq fun ⟨qs, b⟩ ↦ ?_
  suffices ∀ k, Nat.rec (Part.some (some (0 : ℚ)))
      (fun y IH ↦ IH.bind fun acc? ↦ h (qs, b) (y, acc?)) k =
      repairedCapLeAux μ qs b k from this qs.length
  intro k; induction k with | zero => rfl | succ k ih => dsimp only; rw [ih]; rfl

private lemma computable_repairedSearchCond (E : Encoding) (hE : IsComputableEncoding E) :
    Computable fun x : (((List Bool × List Bool) × (List Bool × ℕ)) × (List ℚ × ℚ)) × ℕ ↦
      decide (x.1.1.1.1 <+: binaryWordEquiv x.2.unpair.1) &&
      decide ((binaryWordEquiv x.2.unpair.1).length = x.1.1.1.1.length + x.1.1.2.2) &&
      decide (x.1.1.2.1 <+: binaryWordEquiv x.2.unpair.2) &&
      decide (x.1.1.1.2.length < (binaryWordEquiv x.2.unpair.2).length) &&
      wordSubsetClopenBool (binaryWordEquiv x.2.unpair.2)
        (E.gen (binaryWordEquiv x.2.unpair.1)) := by
  let A := (((List Bool × List Bool) × (List Bool × ℕ)) × (List ℚ × ℚ)) × ℕ
  have hp1 : Computable fun x : A ↦ x.1.1 :=
    (Computable.fst (α := (List Bool × List Bool) × (List Bool × ℕ)) (β := List ℚ × ℚ) |>.comp
      Computable.fst).of_eq fun _ ↦ rfl
  have h1a : Computable fun x : A ↦ x.1.1.1.1 :=
    (Computable.fst.comp (Computable.fst.comp hp1)).of_eq fun _ ↦ rfl
  have h1b : Computable fun x : A ↦ x.1.1.1.2 :=
    (Computable.snd.comp (Computable.fst.comp hp1)).of_eq fun _ ↦ rfl
  have h1b' : Computable fun x : A ↦ x.1.1.2.1 :=
    (Computable.fst.comp (Computable.snd.comp hp1)).of_eq fun _ ↦ rfl
  have h1d : Computable fun x : A ↦ x.1.1.2.2 :=
    (Computable.snd.comp (Computable.snd.comp hp1)).of_eq fun _ ↦ rfl
  have hu : Computable fun x : A ↦ x.2.unpair := Computable.unpair.comp Computable.snd
  have ha' : Computable fun x : A ↦ binaryWordEquiv x.2.unpair.1 :=
    computable_binaryWordEquiv.comp (Computable.fst.comp hu)
  have hb'' : Computable fun x : A ↦ binaryWordEquiv x.2.unpair.2 :=
    computable_binaryWordEquiv.comp (Computable.snd.comp hu)
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (List.primrecRel_isPrefix.decide.to_comp.comp h1a ha')
      (Primrec.eq.decide.to_comp.comp (Primrec.list_length.to_comp.comp ha')
        (Primrec.nat_add.to_comp.comp (Primrec.list_length.to_comp.comp h1a) h1d)))
    (List.primrecRel_isPrefix.decide.to_comp.comp h1b' hb''))
    (Primrec.nat_lt.decide.to_comp.comp (Primrec.list_length.to_comp.comp h1b)
      (Primrec.list_length.to_comp.comp hb'')))
    (primrec₂_wordSubsetClopenBool.to_comp.comp hb'' ((isComputableEncoding_def E ▸ hE).comp ha'))

private lemma computable_ratLeOptionBool :
    Computable₂ fun (c' : ℚ) (acc? : Option ℚ) ↦
      match acc? with | none => false | some acc => if acc ≤ c' then true else false := by
  obtain ⟨fle, hfle, hfle_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  have hisSome : Computable fun q : ℚ × Option ℚ ↦ q.2.isSome :=
    Primrec.option_isSome.to_comp.comp Computable.snd
  have hget : Computable fun q : ℚ × Option ℚ ↦ q.2.getD 0 :=
    Primrec.option_getD.to_comp.comp Computable.snd (Computable.const (0 : ℚ))
  refine Computable₂.mk <| (Computable.cond hisSome (hfle.comp (hget.pair Computable.fst))
    (Computable.const false)).of_eq fun ⟨c', acc?⟩ ↦ ?_
  rcases acc? with _ | acc
  · rfl
  · have hiff : fle (acc, c') = true ↔ acc ≤ c' := Eq.to_iff (congr_fun hfle_eq (acc, c')).symm
    by_cases h : acc ≤ c'
    · simp [hiff.mpr h, h]
    · simp [Bool.eq_false_iff.mpr fun ht ↦ h (hiff.mp ht), h]

private lemma partrec_repairedSearchPred {E : Encoding} {μ : ℕ → RatPartialMeasure}
    (hE : IsComputableEncoding E) (hμ : Partrec₂ fun i s ↦ (μ i).toFun s) :
    Partrec₂ fun (p : ((List Bool × List Bool) × (List Bool × ℕ)) × (List ℚ × ℚ)) (k : ℕ) ↦
      repairedSearchPred E μ p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2 k := by
  let A := (((List Bool × List Bool) × (List Bool × ℕ)) × (List ℚ × ℚ)) × ℕ
  have h1qs : Computable fun x : A ↦ x.1.2.1 :=
    (Computable.fst.comp (Computable.snd.comp Computable.fst)).of_eq fun _ ↦ rfl
  have h1c : Computable fun x : A ↦ x.1.2.2 :=
    (Computable.snd.comp (Computable.snd.comp Computable.fst)).of_eq fun _ ↦ rfl
  have hb'' : Computable fun x : A ↦ binaryWordEquiv x.2.unpair.2 :=
    computable_binaryWordEquiv.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  have hle_aux := (partrec_repairedCapLeAux μ hμ).comp (h1qs.pair hb'')
  have hmap : Computable₂ (fun (x : A) (acc? : Option ℚ) ↦
      match acc? with | none => false | some acc => if acc ≤ x.1.2.2 then true else false) :=
    Computable₂.mk <| computable_ratLeOptionBool.comp (h1c.comp Computable.fst) Computable.snd
  refine (Partrec.cond (computable_repairedSearchCond E hE) (Partrec.map hle_aux hmap)
    (Computable.const false).partrec).to₂.of_eq fun ⟨p, k⟩ ↦ ?_
  dsimp only [repairedSearchPred]
  by_cases h : (decide (p.1.1.1 <+: binaryWordEquiv k.unpair.1) &&
      decide ((binaryWordEquiv k.unpair.1).length = p.1.1.1.length + p.1.2.2) &&
      decide (p.1.2.1 <+: binaryWordEquiv k.unpair.2) &&
      decide (p.1.1.2.length < (binaryWordEquiv k.unpair.2).length) &&
      wordSubsetClopenBool (binaryWordEquiv k.unpair.2)
        (E.gen (binaryWordEquiv k.unpair.1))) = true
  · simp only [h, Bool.cond_true, ↓reduceIte]
  · have hf := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]; rfl

private lemma partrec_repairedFQStep_qPart (μ : ℕ → RatPartialMeasure)
    (hμ : Partrec₂ fun i s ↦ (μ i).toFun s) :
    Partrec fun z : (List Bool × ((List Bool × List Bool) × List ℚ)) × ℚ ↦
      if z.1.1.isEmpty then (runningMaxCap (μ z.1.2.2.length) z.1.2.1.2).map fun m ↦
        (2 - z.2) / (2 * m)
      else Part.some (0 : ℚ) := by
  let S := List Bool × ((List Bool × List Bool) × List ℚ); let P₁ := S × ℚ
  have hs0 : Computable fun p : S ↦ p.1 := Computable.fst
  have hb0 : Computable fun p : S ↦ p.2.1.2 :=
    (Computable.snd.comp (Computable.fst.comp Computable.snd)).of_eq fun _ ↦ rfl
  have hqs0 : Computable fun p : S ↦ p.2.2 :=
    (Computable.snd.comp Computable.snd).of_eq fun _ ↦ rfl
  have his : Computable fun z : P₁ ↦ z.1.1.isEmpty :=
    (Primrec.list_casesOn Primrec.id (Primrec.const true)
      (Primrec.const false).to₂).to_comp.comp (hs0.comp Computable.fst) |>.of_eq
        fun z ↦ by cases z.1.1 <;> rfl
  have hrm : Partrec fun p : ℕ × List Bool ↦ runningMaxCap (μ p.1) p.2 :=
    partrec_runningMaxCap_param (α := ℕ) hμ
  have hrm' : Partrec fun z : P₁ ↦ runningMaxCap (μ z.1.2.2.length) z.1.2.1.2 :=
    hrm.comp ((Primrec.list_length.to_comp.comp (hqs0.comp Computable.fst)).pair
      (hb0.comp Computable.fst))
  have hmap : Computable₂ (fun (z : P₁) (m : ℚ) ↦ (2 - z.2) / (2 * m)) :=
    Computable₂.mk <| computable_rat_div.comp
      (computable_rat_sub.comp (Computable.const 2) (Computable.snd.comp Computable.fst))
      (computable_rat_mul.comp (Computable.const 2) Computable.snd)
  refine (Partrec.cond his (Partrec.map hrm' hmap) (Computable.const (0 : ℚ)).partrec).of_eq
    fun z ↦ ?_
  cases z.1.1.isEmpty
  · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [Bool.cond_true, ↓reduceIte]

private lemma partrec_repairedFQStep_search {E : Encoding} {μ : ℕ → RatPartialMeasure}
    (hE : IsComputableEncoding E) (hμ : Partrec₂ fun i s ↦ (μ i).toFun s) :
    Partrec fun z : (((List Bool × ((List Bool × List Bool) × List ℚ)) × ℚ) × ℚ) × ℚ ↦
      if z.2 < 2 then
        (Nat.rfind (repairedSearchPred E μ z.1.1.1.2.1.1 z.1.1.1.2.1.2
          (z.1.1.1.2.1.2 ++ z.1.1.1.1) (2 * z.1.1.1.1.length + 2)
          (z.1.1.1.2.2 ++ [z.1.2]) z.2)).map fun k ↦
            ((binaryWordEquiv k.unpair.1, binaryWordEquiv k.unpair.2),
              z.1.1.1.2.2 ++ [z.1.2])
      else Part.none := by
  let S := List Bool × ((List Bool × List Bool) × List ℚ)
  let P₁ := S × ℚ; let P₂ := P₁ × ℚ; let P₃ := P₂ × ℚ
  have hs0 : Computable fun p : S ↦ p.1 := Computable.fst
  have ha0 : Computable fun p : S ↦ p.2.1.1 :=
    (Computable.fst.comp (Computable.fst.comp Computable.snd)).of_eq fun _ ↦ rfl
  have hb0 : Computable fun p : S ↦ p.2.1.2 :=
    (Computable.snd.comp (Computable.fst.comp Computable.snd)).of_eq fun _ ↦ rfl
  have hqs0 : Computable fun p : S ↦ p.2.2 := (Computable.snd.comp Computable.snd).of_eq fun _ ↦ rfl
  have hqs' : Computable fun z : P₂ ↦ z.1.1.2.2 ++ [z.2] :=
    Computable.list_concat.comp (hqs0.comp (Computable.fst.comp Computable.fst)) Computable.snd
  have ha3 : Computable fun z : P₃ ↦ z.1.1.1.2.1.1 :=
    ha0.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hb3 : Computable fun z : P₃ ↦ z.1.1.1.2.1.2 :=
    hb0.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hs3 : Computable fun z : P₃ ↦ z.1.1.1.1 :=
    hs0.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hd3 : Computable fun z : P₃ ↦ 2 * z.1.1.1.1.length + 2 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      Primrec.list_length) (Primrec.const 2)).to_comp.comp hs3
  have harg := ((ha3.pair hb3).pair ((Primrec.list_append.to_comp.comp hb3 hs3).pair hd3)).pair
    ((hqs'.comp Computable.fst).pair Computable.snd)
  have hrfind : Partrec fun p : ((List Bool × List Bool) × (List Bool × ℕ)) × (List ℚ × ℚ) ↦
      Nat.rfind (repairedSearchPred E μ p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2) :=
    Partrec.rfind (partrec_repairedSearchPred hE hμ)
  have hdec : Computable₂ fun (qs' : List ℚ) (k : ℕ) ↦
      ((binaryWordEquiv k.unpair.1, binaryWordEquiv k.unpair.2), qs') :=
    Computable₂.mk <| ((computable_binaryWordEquiv.comp
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))).pair
      (computable_binaryWordEquiv.comp
        (Computable.snd.comp (Computable.unpair.comp Computable.snd)))).pair Computable.fst
  have hmap : Computable₂ (fun (z : P₃) (k : ℕ) ↦
      ((binaryWordEquiv k.unpair.1, binaryWordEquiv k.unpair.2), z.1.1.1.2.2 ++ [z.1.2])) :=
    Computable₂.mk <| hdec.comp (hqs'.comp (Computable.fst.comp Computable.fst)) Computable.snd
  refine (partrec_rat_ite_lt (Computable.snd (α := P₂) (β := ℚ)) (Computable.const (2 : ℚ))
    (Partrec.map (hrfind.comp harg) hmap) Partrec.none).of_eq fun z ↦ ?_
  by_cases h : z.2 < 2
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

private lemma partrec_repairedFQStep_body {E : Encoding} {μ : ℕ → RatPartialMeasure}
    (hE : IsComputableEncoding E) (hμ : Partrec₂ fun i s ↦ (μ i).toFun s) :
    Partrec fun z : (List Bool × ((List Bool × List Bool) × List ℚ)) × ℚ ↦
      if wordSubsetClopenBool z.1.2.1.2 (E.gen z.1.2.1.1) = true then
        let b' := z.1.2.1.2 ++ z.1.1
        let qPart :=
          if z.1.1.isEmpty then (runningMaxCap (μ z.1.2.2.length) z.1.2.1.2).map fun m ↦
            (2 - z.2) / (2 * m)
          else Part.some 0
        qPart.bind fun q ↦
          let qs' := z.1.2.2 ++ [q]
          (repairedWeightedCap μ qs' b').bind fun c' ↦
            if c' < 2 then
              (Nat.rfind (repairedSearchPred E μ z.1.2.1.1 z.1.2.1.2 b' (2 * z.1.1.length + 2)
                qs' c')).map fun k ↦
                  ((binaryWordEquiv k.unpair.1, binaryWordEquiv k.unpair.2), qs')
            else Part.none
      else Part.none := by
  let S := List Bool × ((List Bool × List Bool) × List ℚ); let P₁ := S × ℚ; let P₂ := P₁ × ℚ
  have hs0 : Computable fun p : S ↦ p.1 := Computable.fst
  have ha0 : Computable fun p : S ↦ p.2.1.1 :=
    (Computable.fst.comp (Computable.fst.comp Computable.snd)).of_eq fun _ ↦ rfl
  have hb0 : Computable fun p : S ↦ p.2.1.2 :=
    (Computable.snd.comp (Computable.fst.comp Computable.snd)).of_eq fun _ ↦ rfl
  have hqs0 : Computable fun p : S ↦ p.2.2 := (Computable.snd.comp Computable.snd).of_eq fun _ ↦ rfl
  have hsub : Computable fun z : P₁ ↦ wordSubsetClopenBool z.1.2.1.2 (E.gen z.1.2.1.1) :=
    primrec₂_wordSubsetClopenBool.to_comp.comp (hb0.comp Computable.fst)
      ((isComputableEncoding_def E ▸ hE).comp (ha0.comp Computable.fst))
  have hqs' : Computable fun z : P₂ ↦ z.1.1.2.2 ++ [z.2] :=
    Computable.list_concat.comp (hqs0.comp (Computable.fst.comp Computable.fst)) Computable.snd
  have hb' : Computable fun z : P₂ ↦ z.1.1.2.1.2 ++ z.1.1.1 :=
    Primrec.list_append.to_comp.comp (hb0.comp (Computable.fst.comp Computable.fst))
      (hs0.comp (Computable.fst.comp Computable.fst))
  have hwc := partrec_repairedWeightedCap μ hμ
  have hc' : Partrec fun z : P₂ ↦ repairedWeightedCap μ (z.1.1.2.2 ++ [z.2])
      (z.1.1.2.1.2 ++ z.1.1.1) := hwc.comp hqs' hb'
  have hbody2 := Partrec.bind hc' (partrec_repairedFQStep_search hE hμ).to₂
  have hbody1 := Partrec.bind (partrec_repairedFQStep_qPart μ hμ) hbody2.to₂
  refine (Partrec.cond hsub hbody1 Partrec.none).of_eq fun z ↦ ?_
  by_cases h : wordSubsetClopenBool z.1.2.1.2 (E.gen z.1.2.1.1) = true
  · simp only [h, Bool.cond_true, ↓reduceIte]
  · have hf := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]

private lemma partrec_repairedFQStep {E : Encoding} {μ : ℕ → RatPartialMeasure}
    (hE : IsComputableEncoding E) (hμ : Partrec₂ fun i s ↦ (μ i).toFun s) :
    Partrec fun p : List Bool × ((List Bool × List Bool) × List ℚ) ↦
      repairedFQStep E μ p.1 p.2 := by
  let S := List Bool × ((List Bool × List Bool) × List ℚ)
  have hb0 : Computable fun p : S ↦ p.2.1.2 :=
    (Computable.snd.comp (Computable.fst.comp Computable.snd)).of_eq fun _ ↦ rfl
  have hqs0 : Computable fun p : S ↦ p.2.2 :=
    (Computable.snd.comp Computable.snd).of_eq fun _ ↦ rfl
  have hc : Partrec fun p : S ↦ repairedWeightedCap μ p.2.2 p.2.1.2 :=
    (partrec_repairedWeightedCap μ hμ).comp hqs0 hb0
  exact Partrec.bind hc (partrec_rat_ite_lt (Computable.snd (α := S) (β := ℚ))
    (Computable.const (2 : ℚ)) (partrec_repairedFQStep_body hE hμ) Partrec.none).to₂

/-- `repairedFQ E μ` is partial recursive whenever `E` is a computable encoding and
`(i, s) ↦ (μ i).toFun s` is jointly partial recursive. -/
theorem partrec_repairedFQ {E : Encoding} {μ : ℕ → RatPartialMeasure}
    (hE : IsComputableEncoding E) (hμ : Partrec₂ fun i s ↦ (μ i).toFun s) :
    Partrec (repairedFQ E μ) := by
  have hstep := partrec_repairedFQStep hE hμ
  have hstep2 : Partrec₂ fun (x : List (List Bool))
      (kst : ℕ × ((List Bool × List Bool) × List ℚ)) ↦
      repairedFQStep E μ (x.getD kst.1 []) kst.2 :=
    (hstep.comp (((Primrec.list_getD ([] : List Bool)).to_comp.comp Computable.fst
      (Computable.fst.comp Computable.snd)).pair (Computable.snd.comp Computable.snd))).to₂
  refine (Partrec.nat_rec Primrec.list_length.to_comp
    (Computable.const ((([] : List Bool), ([] : List Bool)), ([] : List ℚ))).partrec
    hstep2).of_eq fun x ↦ ?_
  change Nat.rec (Part.some ((([] : List Bool), ([] : List Bool)), ([] : List ℚ)))
    (fun y IH ↦ IH.bind fun st ↦ repairedFQStep E μ (x.getD y []) st) x.length = repairedFQ E μ x
  rw [repairedFQ_def]
  suffices ∀ k, Nat.rec (Part.some (([], []), []))
      (fun y IH ↦ IH.bind fun st ↦ repairedFQStep E μ (x.getD y []) st) k =
      repairedFQPrefix E μ x k from this x.length
  intro k; induction k with | zero => rfl | succ k ih => dsimp only; rw [ih]; rfl

private lemma encoding_set_eq_iUnion_length (E : Encoding) (a : List Bool) (d : ℕ) :
    E.set a = ⋃ (a' : {w : List Bool // a <+: w ∧ w.length = a.length + d}), E.set a'.1 := by
  induction d with
  | zero =>
    ext β; simp only [Set.mem_iUnion, Subtype.exists]
    exact ⟨fun h ↦ ⟨a, ⟨List.prefix_rfl, rfl⟩, h⟩, fun ⟨a', ⟨ha', hlen⟩, hβ⟩ ↦
      ha'.eq_of_length_le hlen.le ▸ hβ⟩
  | succ d ih =>
    ext β; rw [ih]; simp only [Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨a', ⟨ha', hlen⟩, hβ⟩
      have hch := E.eq_union_children a'
      rw [← Encoding.set_def, ← Encoding.set_def, ← Encoding.set_def] at hch; rw [hch] at hβ
      rcases hβ with h0 | h1
      · exact ⟨a' ++ [false], ⟨ha'.trans (List.prefix_append _ _), by simp [hlen]; omega⟩, h0⟩
      · exact ⟨a' ++ [true], ⟨ha'.trans (List.prefix_append _ _), by simp [hlen]; omega⟩, h1⟩
    · rintro ⟨a'', ⟨ha'', hlen⟩, hβ⟩
      have htake_pref : a <+: a''.take (a.length + d) := by
        obtain ⟨t, rfl⟩ := ha''
        rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
        exact List.prefix_append _ _
      exact ⟨a''.take (a.length +
        d), ⟨htake_pref, by rw [List.length_take, min_eq_left (by omega)]⟩,
        E.set_subset_of_isPrefix (List.take_prefix _ _) hβ⟩

private lemma exists_encoding_cover_of_subset (E : Encoding) {a b'' : List Bool} (d : ℕ)
    (hsub : PiNat.wordCylinder b'' ⊆ E.set a)
    (hmax : ∀ a' : List Bool, a <+: a' → a'.length = a.length + d →
      maxLenList (E.gen a') ≤ b''.length) :
    ∃ a' : List Bool, a <+: a' ∧ a'.length = a.length + d ∧ PiNat.wordCylinder b'' ⊆ E.set a' := by
  obtain ⟨β, hβ⟩ := PiNat.wordCylinder_nonempty b''
  have hβE : β ∈ E.set a := hsub hβ
  rw [encoding_set_eq_iUnion_length E a d, Set.mem_iUnion] at hβE
  obtain ⟨⟨a', ha', hlen⟩, hβa'⟩ := hβE; rw [Encoding.set_def, mem_clopenSet_iff] at hβa'
  obtain ⟨σ, hσ, hβσ⟩ := hβa'
  have hσlen : σ.length ≤ b''.length := (length_le_maxLenList hσ).trans (hmax a' ha' hlen)
  have hpref : σ <+: b'' := by
    rw [← mem_wordCylinder_iff_prefixWord.mp hβ]; exact (mem_wordCylinder_iff_isPrefix hσlen).mp hβσ
  refine ⟨a', ha', hlen, fun γ hγ ↦ ?_⟩
  rw [Encoding.set_def, mem_clopenSet_iff]; exact ⟨σ, hσ, hpref.wordCylinder_subset hγ⟩

/-- Structural inversion for one step of `repairedFQ E μ (x ++ [s])`. -/
theorem repairedFQ_append_singleton_inv {E : Encoding} {μ : ℕ → RatPartialMeasure}
    {x : List (List Bool)} {s a' b' : List Bool} {qs' : List ℚ}
    (h : ((a', b'), qs') ∈ repairedFQ E μ (x ++ [s])) :
    ∃ a b qs q, ((a, b), qs) ∈ repairedFQ E μ x ∧ qs' = qs ++ [q] ∧
      (s ≠ [] → q = 0) ∧ (s = [] → 0 < q) ∧
      a <+: a' ∧ a'.length = a.length + (2 * s.length + 2) ∧
      b ++ s <+: b' ∧ b.length < b'.length ∧ PiNat.wordCylinder b' ⊆ E.set a' ∧
      ∃ c' ∈ repairedWeightedCap μ qs' b', c' < 2 := by
  rw [repairedFQ_append_singleton, Part.mem_bind_iff] at h; obtain ⟨⟨⟨a, b⟩, qs⟩, h₀, hstep⟩ := h
  dsimp only [repairedFQStep] at hstep; rw [Part.mem_bind_iff] at hstep; obtain ⟨c, hc, hif⟩ :=
    hstep
  by_cases hc2 : c < 2
  swap; · rw [ite_eq_right hc2] at hif; exact False.elim (Part.notMem_none _ hif)
  rw [ite_eq_left hc2] at hif
  by_cases hsub : wordSubsetClopenBool b (E.gen a) = true
  swap; · rw [ite_eq_right hsub] at hif; exact False.elim (Part.notMem_none _ hif)
  rw [ite_eq_left hsub, Part.mem_bind_iff] at hif; obtain ⟨q, hq, hrest⟩ := hif
  rw [Part.mem_bind_iff] at hrest; obtain ⟨c_mid, -, hif2⟩ := hrest
  by_cases hc_mid2 : c_mid < 2
  swap; · rw [ite_eq_right hc_mid2] at hif2; exact False.elim (Part.notMem_none _ hif2)
  rw [ite_eq_left hc_mid2, Part.mem_map_iff] at hif2; obtain ⟨k, hk, heq⟩ := hif2
  rcases Prod.mk.inj heq with ⟨hmk, hqs⟩; rcases Prod.mk.inj hmk with ⟨ha_eq, hb_eq⟩
  have htrue := Nat.rfind_spec hk; dsimp only [repairedSearchPred] at htrue
  split_ifs at htrue with hcond; swap; · simp at htrue
  rw [Part.mem_map_iff] at htrue; obtain ⟨acc?, hacc?, hle_b⟩ := htrue
  rcases acc? with _ | c'; · simp at hle_b
  have hc'_le : c' ≤ c_mid := by
    by_cases hle : c' ≤ c_mid
    · exact hle
    · simp [hle] at hle_b
  have hc'_mem : c' ∈ repairedWeightedCap μ (qs ++ [q]) b' := by
    rw [repairedWeightedCap_def, ← hb_eq]; exact repairedCapLeAux_sound _ c' hacc?
  simp only [Bool.and_eq_true, decide_eq_true_eq, wordSubsetClopenBool_eq_true_iff,
    ← Encoding.set_def] at hcond
  have hsne : s ≠ [] → q = 0 := fun hne ↦ by
    have his : s.isEmpty = false := Bool.eq_false_iff.mpr fun he ↦ hne (List.isEmpty_iff.mp he)
    rw [ite_eq_right (by simp [his]), Part.mem_some_iff] at hq; exact hq
  have hsem : s = [] → 0 < q := fun he ↦ by
    subst he; simp only [List.isEmpty_nil, ↓reduceIte, Part.mem_map_iff] at hq
    obtain ⟨m, hm, rfl⟩ := hq
    have hm1 := runningMaxCap_ge_one hm; exact div_pos (by linarith) (by linarith)
  exact ⟨a, b, qs, q, h₀, hqs.symm, hsne, hsem, ha_eq ▸ hcond.1.1.1.1, ha_eq ▸ hcond.1.1.1.2,
    hb_eq ▸ hcond.1.1.2, hb_eq ▸ hcond.1.2, ha_eq ▸ hb_eq ▸ hcond.2,
    c', hqs ▸ hc'_mem, hc'_le.trans_lt hc_mid2⟩

private lemma repairedFQ_getElem_eq_zero_of_ne_nil {E : Encoding} {μ : ℕ → RatPartialMeasure} :
    ∀ {x : List (List Bool)} {a b : List Bool} {qs : List ℚ}
      (h : ((a, b), qs) ∈ repairedFQ E μ x),
      ∀ (k : ℕ) (hk : k < x.length), x[k] ≠ [] →
        qs[k]'(by rw [repairedFQ_length_qs h]; exact hk) = 0 := by
  intro x; induction x using List.reverseRecOn with
  | nil => intro _ _ _ _ k hk; simp at hk
  | append_singleton x s ih =>
    intro a b qs h k hk hne
    obtain ⟨_, _, qs₀, q, h₀, rfl, hsne, -⟩ := repairedFQ_append_singleton_inv h
    have hlen₀ := repairedFQ_length_qs h₀
    rw [List.length_append, List.length_singleton, Nat.lt_succ_iff] at hk
    rcases lt_or_eq_of_le hk with hlt | rfl
    · simpa [List.getElem_append_left (hlen₀ ▸ hlt)] using
        ih h₀ k hlt (by simpa [List.getElem_append_left hlt] using hne)
    · simp [List.getElem_append_right hlen₀.le, hlen₀, hsne (by simpa using hne)]

private lemma repairedFQ_prefix_state {E : Encoding} {μ : ℕ → RatPartialMeasure} :
    ∀ {x : List (List Bool)} {a b : List Bool} {qs : List ℚ},
      ((a, b), qs) ∈ repairedFQ E μ x →
      ∀ j ≤ x.length, ∃ aⱼ bⱼ qsⱼ,
        ((aⱼ, bⱼ), qsⱼ) ∈ repairedFQ E μ (x.take j) ∧ bⱼ <+: b ∧ qs.take j = qsⱼ := by
  intro x; induction x using List.reverseRecOn with
  | nil =>
    intro a b qs hfq j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj
    rw [repairedFQ_nil, Part.mem_some_iff] at hfq; rcases hfq with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨[], [], [], by simp, List.prefix_rfl, rfl⟩
  | append_singleton x₀ s₀ ih =>
    intro a b qs hfq j hj
    obtain ⟨_, _, qs₀, q₀, h₀, rfl, _, _, _, _, hb₀s, -⟩ := repairedFQ_append_singleton_inv hfq
    have hlen₀ := repairedFQ_length_qs h₀
    rw [List.length_append, List.length_singleton, Nat.le_succ_iff] at hj
    rcases hj with hjx | rfl
    · obtain ⟨aⱼ, bⱼ, qsⱼ, hfqⱼ, hbbⱼ, hqsⱼ⟩ := ih h₀ j hjx
      rw [List.take_append_of_le_length hjx, List.take_append_of_le_length (hlen₀ ▸ hjx)]
      exact ⟨aⱼ, bⱼ, qsⱼ, hfqⱼ, hbbⱼ.trans ((List.prefix_append _ s₀).trans hb₀s), hqsⱼ⟩
    · exact ⟨a, b, qs₀ ++ [q₀], by rwa [List.take_of_length_le (by simp)],
        List.prefix_rfl, by simp [hlen₀]⟩

private lemma repaired_allH_dom_at {E : Encoding} {μ : ℕ → RatPartialMeasure}
    {x : List (List Bool)} {s a b : List Bool} {qs : List ℚ} {q : ℚ}
    (hall : RepairedAllH E μ (x ++ [s])) (hfq : ((a, b), qs) ∈ repairedFQ E μ x)
    (hs0 : s ≠ [] → q = 0) {i : ℕ} (hi : i < (qs ++ [q]).length)
    (hqi : 0 < (qs ++ [q]).getD i 0) {u : List Bool} (hbu : b <+: u) {ci : ℚ}
    (hci : ci ∈ repairedWeightedCap μ ((qs ++ [q]).take i) u) (hci2 : ci < 2) :
    ((μ i).toFun u).Dom := by
  have hlen_qs : qs.length = x.length := repairedFQ_length_qs hfq
  have hi_x : i ≤ x.length := by rw [List.length_append, List.length_singleton] at hi; omega
  cases Nat.eq_or_lt_of_le hi_x with
  | inl heq =>
    subst heq
    have hqi' : 0 < q := by simpa [List.getD_eq_getElem?_getD, hlen_qs] using hqi
    have hs_empty : s = [] := by
      by_contra hne; rw [hs0 hne] at hqi'; exact (lt_irrefl (0 : ℚ)) hqi'
    have hax := hall (x.length + 1) (by omega) (by simp)
    rw [List.take_of_length_le (by simp), repairedAssumpH_append_singleton] at hax
    obtain ⟨a', b', qs', hfq', hcond⟩ := hax
    rcases Part.mem_unique hfq hfq' with hmk
    rcases Prod.mk.inj hmk with ⟨hmk2, rfl⟩; rcases Prod.mk.inj hmk2 with ⟨rfl, rfl⟩
    rw [ite_eq_left hs_empty] at hcond
    have hqsi : (qs ++ [q]).take qs.length = qs := by simp
    rw [← hlen_qs] at hci; rw [hqsi] at hci
    exact hcond u hbu ⟨ci, hci, hci2⟩
  | inr hlt =>
    have hax := hall (i + 1) (by omega) (by simp; omega)
    rw [List.take_append_of_le_length (Nat.succ_le_of_lt hlt),
      List.take_succ_eq_append_getElem hlt, repairedAssumpH_append_singleton] at hax
    obtain ⟨a', b', qs', hfq', hcond⟩ := hax
    obtain ⟨aᵢ, bᵢ, qsᵢ, hfqᵢ, hbbᵢ, hqsᵢ⟩ := repairedFQ_prefix_state hfq i (le_of_lt hlt)
    rcases Part.mem_unique hfqᵢ hfq' with hmk
    rcases Prod.mk.inj hmk with ⟨hmk2, rfl⟩; rcases Prod.mk.inj hmk2 with ⟨rfl, rfl⟩
    rw [List.length_take_of_le (le_of_lt hlt)] at hcond
    have hxi : x[i] = [] := by
      by_contra hne
      have hq0 := repairedFQ_getElem_eq_zero_of_ne_nil hfq i hlt hne
      have hq_val : (qs ++ [q]).getD i 0 = qs[i] := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hlen_qs ▸ hlt), List.getElem?_eq_getElem (hlen_qs ▸ hlt)]
      rw [hq_val, hq0] at hqi; exact (lt_irrefl 0) hqi
    rw [ite_eq_left hxi] at hcond
    have hqsi_eq : (qs ++ [q]).take i = qs.take i :=
      List.take_append_of_le_length (hlen_qs ▸ hlt.le)
    rw [hqsi_eq, hqsᵢ] at hci
    exact hcond u (hbbᵢ.trans hbu) ⟨ci, hci, hci2⟩

private lemma repaired_boot_dom_of_allH {E : Encoding} {μ : ℕ → RatPartialMeasure}
    {x : List (List Bool)} {s a b : List Bool} {qs : List ℚ} {q : ℚ}
    (hall : RepairedAllH E μ (x ++ [s])) (hfq : ((a, b), qs) ∈ repairedFQ E μ x)
    (hs0 : s ≠ [] → q = 0) {u : List Bool} (hbu : b <+: u) {cu : ℚ}
    (hcu : cu ∈ repairedWeightedCap μ (qs ++ [q]) u) (hcu2 : cu < 2) :
    ∀ k ≤ (qs ++ [q]).length, ∀ i : ℕ, i < k →
      0 < (qs ++ [q]).getD i 0 → ((μ i).toFun (u ++ [false])).Dom := by
  intro k hk; induction k with
  | zero => intro i hi _; omega
  | succ k ih =>
    have hkle : k ≤ (qs ++ [q]).length := Nat.le_of_succ_le hk
    have ih' := ih hkle
    intro i hi hqi
    rw [Nat.lt_succ_iff] at hi
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact ih' i hlt hqi
    · let qs_i := (qs ++ [q]).take i
      have hqs_pref : qs_i <+: qs ++ [q] := List.take_prefix i _
      have hdom_i : (repairedWeightedCap μ qs_i u).Dom := by
        rw [repairedWeightedCap_def, repairedWeightedCapAux_eq_of_isPrefix μ hqs_pref u qs_i.length
          le_rfl, List.length_take, min_eq_left hkle]
        suffices ∀ m ≤ i, (repairedWeightedCapAux μ (qs ++ [q]) u m).Dom from this i le_rfl
        intro m hm; induction m with
        | zero => simp [repairedWeightedCapAux]
        | succ m ihm =>
          rw [repairedWeightedCapAux]
          obtain ⟨acc, hacc⟩ := Part.dom_iff_mem.mp (ihm (Nat.le_of_succ_le hm))
          by_cases hqm : 0 < (qs ++ [q]).getD m 0
          · have hm' : (stoppedCap (μ m) (2 / (qs ++ [q]).getD m 0) u).Dom :=
              (stoppedCap_dom_iff (μ m) _ u).mpr (Or.inl ((μ m).parent_dom u false (ih' m hm hqm)))
            refine Part.dom_iff_mem.mpr ⟨acc + (qs ++ [q]).getD m 0 *
              (stoppedCap (μ m) (2 / (qs ++ [q]).getD m 0) u).get hm',
              Part.mem_bind_iff.mpr ⟨acc, hacc, ?_⟩⟩
            rw [ite_eq_left hqm, Part.mem_map_iff]; exact ⟨_, Part.get_mem hm', rfl⟩
          · refine Part.dom_iff_mem.mpr ⟨acc, Part.mem_bind_iff.mpr ⟨acc, hacc, ?_⟩⟩
            rw [ite_eq_right hqm]; exact Part.mem_some _
      obtain ⟨ci, hci⟩ := Part.dom_iff_mem.mp hdom_i
      have hci2 : ci < 2 := (repairedWeightedCap_mono_qs_isPrefix hqs_pref hci hcu).trans_lt hcu2
      have hdom_cl : ∀ j : ℕ, ∀ (hj : j < qs_i.length), 0 < qs_i[j] →
          ((μ j).toFun (u ++ [false])).Dom := fun j hj hqj ↦ by
        have hji : j < i := lt_of_lt_of_le hj (by simp [qs_i])
        have hjq : 0 < (qs ++ [q]).getD j 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (lt_of_lt_of_le hji hkle),
            Option.getD_some]; simpa [qs_i] using hqj
        exact ih' j hji hjq
      obtain ⟨v, cv, hcv, _, hcv2⟩ := repaired_cl_v hci hci2 hdom_cl
      have hdom_uv := repaired_allH_dom_at hall hfq hs0 hk hqi
        (hbu.trans (List.prefix_append u [v])) hcv hcv2
      cases v with
      | false => exact hdom_uv
      | true => exact (μ i).sibling_dom u true hdom_uv

private lemma repaired_cl_indstep_ext (μ : ℕ → RatPartialMeasure)
    {qs' : List ℚ} {b' : List Bool} {c' : ℚ} (hc' : c' ∈ repairedWeightedCap μ qs' b')
    (hc'2 : c' < 2) (hdom : ∀ (i : ℕ) (hi : i < qs'.length), 0 < qs'[i] →
      ∀ {u : List Bool} {cu : ℚ}, b' <+: u → cu ∈ repairedWeightedCap μ qs' u → cu < 2 →
        ((μ i).toFun (u ++ [false])).Dom) :
    ∀ n : ℕ, ∃ b'' : List Bool, b' <+: b'' ∧ b''.length = b'.length + n ∧
      ∃ c'' ∈ repairedWeightedCap μ qs' b'', c'' ≤ c' ∧ c'' < 2 := by
  intro n; induction n with
  | zero => exact ⟨b', List.prefix_rfl, rfl, c', hc', le_rfl, hc'2⟩
  | succ n ih =>
    obtain ⟨u, hbu, hlen, cu, hcu, hcu_le, hcu2⟩ := ih
    obtain ⟨v, cv, hcv, hcv_le, hcv2⟩ :=
      repaired_cl_v hcu hcu2 fun i hi hqi ↦ hdom i hi hqi hbu hcu hcu2
    exact ⟨u ++ [v], hbu.trans (List.prefix_append _ _), by simp [hlen]; omega, cv, hcv,
      hcv_le.trans hcu_le, hcv2⟩

private lemma wordMaxLenBound (E : Encoding) (a : List Bool) (d : ℕ) :
    ∃ L : ℕ, ∀ a' : List Bool, a <+: a' → a'.length = a.length + d → maxLenList (E.gen a') ≤ L := by
  have hfin : ∃ L : ℕ, ∀ t : List Bool, t.length = d → maxLenList (E.gen (a ++ t)) ≤ L := by
    induction d generalizing a with
    | zero =>
      refine ⟨maxLenList (E.gen a), fun t ht ↦ ?_⟩
      obtain rfl : t = [] := List.length_eq_zero_iff.mp ht; simp
    | succ d ih =>
      obtain ⟨L0, h0⟩ := ih (a ++ [false]); obtain ⟨L1, h1⟩ := ih (a ++ [true])
      refine ⟨max L0 L1, fun t ht ↦ ?_⟩
      rcases t with _ | ⟨v, t'⟩
      · simp at ht
      · have ht' : t'.length = d := by simp at ht; omega
        cases v
        · simpa [List.append_assoc] using (h0 t' ht').trans (le_max_left L0 L1)
        · simpa [List.append_assoc] using (h1 t' ht').trans (le_max_right L0 L1)
  obtain ⟨L, hL⟩ := hfin
  refine ⟨L, fun a' ha' hlen ↦ ?_⟩
  obtain ⟨t, rfl⟩ := ha'; exact hL t (by simp at hlen; omega)

/-- **Repaired `\label{cl_indstep}` (`L281-285`)**: under `RepairedAllH E μ x`, `repairedFQ E μ x`
is defined and satisfies condition `(CA)` (`C_n^*(b) < 2` and `wordCylinder b ⊆ E.set a`). -/
theorem repaired_cl_indstep {E : Encoding} {μ : ℕ → RatPartialMeasure} {x : List (List Bool)}
    (hall : RepairedAllH E μ x) :
    ∃ a b qs, ((a, b), qs) ∈ repairedFQ E μ x ∧
      (∃ c ∈ repairedWeightedCap μ qs b, c < 2) ∧ PiNat.wordCylinder b ⊆ E.set a := by
  induction x using List.reverseRecOn with
  | nil =>
    exact ⟨[], [], [], by rw [repairedFQ_nil]; exact Part.mem_some _,
      ⟨0, by simp, by norm_num⟩, by rw [Encoding.set_nil_eq_univ]; exact Set.subset_univ _⟩
  | append_singleton x s ih =>
    have hallx : RepairedAllH E μ x := fun k hk1 hk2 ↦ by
      have := hall k hk1 (by simp; omega); rwa [List.take_append_of_le_length hk2] at this
    obtain ⟨a, b, qs, hfq, ⟨c, hc, hc2⟩, hsub⟩ := ih hallx
    have hax := hall (x.length + 1) (by omega) (by simp)
    rw [List.take_of_length_le (by simp), repairedAssumpH_append_singleton] at hax
    obtain ⟨_, _, _, hfq₀, hcond⟩ := hax
    rcases Part.mem_unique hfq hfq₀ with hmk
    rcases Prod.mk.inj hmk with ⟨hmk2, rfl⟩; rcases Prod.mk.inj hmk2 with ⟨rfl, rfl⟩
    have hlen_qs : qs.length = x.length := repairedFQ_length_qs hfq
    let b' := b ++ s
    have hsub_b' : PiNat.wordCylinder b' ⊆ E.set a :=
      (PiNat.wordCylinder_subset_wordCylinder_iff.mpr (List.prefix_append b s)).trans hsub
    have hsub_bool : wordSubsetClopenBool b (E.gen a) = true := by
      rw [wordSubsetClopenBool_eq_true_iff, ← Encoding.set_def]; exact hsub
    have hq_exists : ∃ q : ℚ, q ∈ (if s.isEmpty then
        (runningMaxCap (μ qs.length) b).map fun m ↦ (2 - c) / (2 * m) else Part.some 0) ∧
        (s ≠ [] → q = 0) ∧ ∃ c' ∈ repairedWeightedCap μ (qs ++ [q]) b', c' < 2 := by
      by_cases hs : s = []
      · subst hs; rw [ite_eq_left rfl] at hcond
        have hdom_x := hlen_qs ▸ hcond b List.prefix_rfl ⟨c, hc, hc2⟩
        have hrm_dom := (runningMaxCap_dom_iff (μ qs.length) b).mpr hdom_x
        set m := (runningMaxCap (μ qs.length) b).get hrm_dom
        have hm_mem := Part.get_mem hrm_dom; have hm1 := runningMaxCap_ge_one hm_mem
        set q := (2 - c) / (2 * m)
        have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
        have hsc_dom := (stoppedCap_dom_iff (μ qs.length) (2 / q) b).mpr (Or.inl hdom_x)
        set ms := (stoppedCap (μ qs.length) (2 / q) b).get hsc_dom
        have hms_mem := Part.get_mem hsc_dom
        have hms_le := stoppedCap_le_runningMaxCap hms_mem hm_mem
        have hm_ne : m ≠ 0 := by linarith
        have hqms : q * ms ≤ (2 - c) / 2 := by
          have h1 := mul_le_mul_of_nonneg_left hms_le hq_pos.le
          have h2 : q * m = (2 - c) / 2 := by dsimp only [q]; field_simp
          linarith
        refine ⟨q, ?_, fun hne ↦ absurd rfl hne, c + q * ms, ?_, by linarith⟩
        · simp only [List.isEmpty_nil, ↓reduceIte, Part.mem_map_iff]; exact ⟨m, hm_mem, rfl⟩
        · simp only [b', List.append_nil]; rw [repairedWeightedCap_append_singleton,
            Part.mem_bind_iff]
          exact ⟨c, hc, by rw [ite_eq_left hq_pos, Part.mem_map_iff]; exact ⟨ms, hms_mem, rfl⟩⟩
      · have his : s.isEmpty = false := Bool.eq_false_iff.mpr fun he ↦ hs (List.isEmpty_iff.mp he)
        rw [ite_eq_right hs] at hcond; obtain ⟨_, c', hc', hc'2⟩ := hcond
        refine ⟨0, by simp [his], fun _ ↦ rfl, c', ?_, hc'2⟩
        rw [repairedWeightedCap_append_singleton, Part.mem_bind_iff]
        exact ⟨c', hc', by rw [ite_eq_right (lt_irrefl (0 : ℚ))]; exact Part.mem_some _⟩
    obtain ⟨q, hq_mem, hs0, c', hc', hc'2⟩ := hq_exists
    have hboot : ∀ (i : ℕ) (hi : i < (qs ++ [q]).length), 0 < (qs ++ [q])[i] →
        ∀ {u : List Bool} {cu : ℚ}, b' <+: u → cu ∈ repairedWeightedCap μ (qs ++ [q]) u →
          cu < 2 → ((μ i).toFun (u ++ [false])).Dom := by
      intro i hi hqi u cu hbu hcu hcu2
      have hqi' : 0 < (qs ++ [q]).getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hqi
      exact repaired_boot_dom_of_allH hall hfq hs0 ((List.prefix_append b s).trans hbu)
        hcu hcu2 (qs ++ [q]).length le_rfl i hi hqi'
    obtain ⟨L, hL⟩ := wordMaxLenBound E a (2 * s.length + 2)
    obtain ⟨b'', hbb'', hlen_b'', c'', hc'', hc''_le, hc''2⟩ :=
      repaired_cl_indstep_ext μ hc' hc'2 hboot (max L (b.length + 1))
    have hsub_b'' := (PiNat.wordCylinder_subset_wordCylinder_iff.mpr hbb'').trans hsub_b'
    obtain ⟨a', ha'p, ha'len, ha'sub⟩ := exists_encoding_cover_of_subset E (2 * s.length + 2)
      hsub_b'' fun a' ha' hlen ↦ (hL a' ha' hlen).trans (by omega)
    let k0 := Nat.pair (binaryWordEquiv.symm a') (binaryWordEquiv.symm b'')
    have ha'k : binaryWordEquiv k0.unpair.1 = a' := by
      simp [k0, Nat.unpair_pair, binaryWordEquiv.apply_symm_apply]
    have hb''k : binaryWordEquiv k0.unpair.2 = b'' := by
      simp [k0, Nat.unpair_pair, binaryWordEquiv.apply_symm_apply]
    have hk0_true : true ∈ repairedSearchPred E μ a b b' (2 * s.length + 2) (qs ++ [q]) c' k0 := by
      have hcond_k : (decide (a <+: binaryWordEquiv k0.unpair.1) &&
          decide ((binaryWordEquiv k0.unpair.1).length = a.length + (2 * s.length + 2)) &&
          decide (b' <+: binaryWordEquiv k0.unpair.2) &&
          decide (b.length < (binaryWordEquiv k0.unpair.2).length) &&
          wordSubsetClopenBool (binaryWordEquiv k0.unpair.2)
            (E.gen (binaryWordEquiv k0.unpair.1))) = true := by
        rw [ha'k, hb''k]
        have hw : wordSubsetClopenBool b'' (E.gen a') = true := by
          rw [wordSubsetClopenBool_eq_true_iff, ← Encoding.set_def]; exact ha'sub
        simp [ha'p, ha'len, hbb'', show b.length < b''.length by omega, hw]
      dsimp only [repairedSearchPred]; rw [ite_eq_left hcond_k, hb''k, Part.mem_map_iff]
      exact ⟨some c'', repairedCapLeAux_complete (qs ++ [q]).length c'' hc'' hc''2, by
        simp [hc''_le]⟩
    have hdom_pred : ∀ m, m < k0 → (repairedSearchPred E μ a b b' (2 * s.length + 2)
        (qs ++ [q]) c' m).Dom := by
      intro m _; dsimp only [repairedSearchPred]
      split_ifs with hcond_m
      · change (repairedCapLeAux μ (qs ++ [q]) (binaryWordEquiv m.unpair.2) (qs ++ [q]).length).Dom
        refine repairedCapLeAux_dom fun j hj hqj ⟨acc, hacc, hacc2⟩ ↦ ?_
        have hacc_take : acc ∈ repairedWeightedCap μ ((qs ++ [q]).take j)
            (binaryWordEquiv m.unpair.2) := by
          rw [repairedWeightedCap_def, List.length_take_of_le hj.le,
            repairedWeightedCapAux_eq_of_isPrefix μ (List.take_prefix j _) _ j
              (List.length_take_of_le hj.le).symm.le]; exact hacc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond_m
        exact repaired_allH_dom_at hall hfq hs0 hj hqj
          ((List.prefix_append b s).trans hcond_m.1.1.2) hacc_take hacc2
      · exact trivial
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp
      (Nat.rfind_dom.mpr ⟨k0, hk0_true, fun {m} hm ↦ hdom_pred m hm⟩)
    have hk_spec := Nat.rfind_spec hk; dsimp only [repairedSearchPred] at hk_spec
    split_ifs at hk_spec with hcond_min; swap; · simp at hk_spec
    rw [Part.mem_map_iff] at hk_spec; obtain ⟨acc?, hacc?, hle_b⟩ := hk_spec
    rcases acc? with _ | acc_min; · simp at hle_b
    have hle_c' : acc_min ≤ c' := by
      by_cases hle : acc_min ≤ c'
      · exact hle
      · simp [hle] at hle_b
    have hc_min : acc_min ∈ repairedWeightedCap μ (qs ++ [q]) (binaryWordEquiv k.unpair.2) := by
      rw [repairedWeightedCap_def]; exact repairedCapLeAux_sound _ acc_min hacc?
    simp only [Bool.and_eq_true, decide_eq_true_eq, wordSubsetClopenBool_eq_true_iff,
      ← Encoding.set_def] at hcond_min
    refine ⟨binaryWordEquiv k.unpair.1, binaryWordEquiv k.unpair.2, qs ++ [q], ?_,
      ⟨acc_min, hc_min, hle_c'.trans_lt hc'2⟩, hcond_min.2⟩
    rw [repairedFQ_append_singleton, Part.mem_bind_iff]; refine ⟨((a, b), qs), hfq, ?_⟩
    dsimp only [repairedFQStep]; rw [Part.mem_bind_iff]; refine ⟨c, hc, ?_⟩
    rw [ite_eq_left hc2, ite_eq_left hsub_bool, Part.mem_bind_iff]
    refine ⟨q, hq_mem, Part.mem_bind_iff.mpr ⟨c', hc', ?_⟩⟩
    rw [ite_eq_left hc'2, Part.mem_map_iff]; exact ⟨k, hk, rfl⟩

/-- **Repaired `\label{cl_H}` (`L253-259`)**: under `RepairedAllH E μ x`, there exists a string `s`
extending `x` such that `RepairedAssumpH E μ (x ++ [s])` holds. -/
theorem repaired_cl_H {E : Encoding} {μ : ℕ → RatPartialMeasure} {x : List (List Bool)}
    (hall : RepairedAllH E μ x) :
    ∃ s : List Bool, RepairedAssumpH E μ (x ++ [s]) := by
  obtain ⟨a, b, qs, hfq, ⟨c, hc, hc2⟩, _⟩ := repaired_cl_indstep hall
  by_cases hex : ∃ b' : List Bool, b <+: b' ∧ ¬ ((μ x.length).toFun b').Dom ∧
      ∃ c' ∈ repairedWeightedCap μ qs b', c' < 2
  · obtain ⟨b', hbb', hndom, c', hc', hc'2⟩ := hex
    by_cases hne : b' = b
    · subst hne
      have hdom_all : ∀ i : ℕ, ∀ (hi : i < qs.length), 0 < qs[i] →
          ((μ i).toFun (b' ++ [false])).Dom := fun i hi hqi ↦ by
        have hx_ne : x ≠ [] := by
          rintro rfl; rw [repairedFQ_nil, Part.mem_some_iff] at hfq
          rcases hfq with ⟨_, rfl⟩; simp at hi
        let x₀ := x.dropLast; let s₀ := x.getLast hx_ne
        have hx_eq : x₀ ++ [s₀] = x := List.dropLast_append_getLast hx_ne
        obtain ⟨_, b₀, qs₀, q₀, hfq₀, hqs_eq, hs₀, _, _, _, hb₀s, -⟩ :=
          repairedFQ_append_singleton_inv (hx_eq ▸ hfq)
        have hqi' : 0 < (qs₀ ++ [q₀]).getD i 0 := by
          rw [← hqs_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact hqi
        exact repaired_boot_dom_of_allH (hx_eq ▸ hall) hfq₀ hs₀
          ((List.prefix_append b₀ s₀).trans hb₀s)
          (hqs_eq ▸ hc') hc'2 (qs₀ ++ [q₀]).length le_rfl i (hqs_eq ▸ hi) hqi'
      obtain ⟨v, cv, hcv, _, hcv2⟩ := repaired_cl_v hc' hc'2 hdom_all
      refine ⟨[v], ?_⟩; rw [repairedAssumpH_append_singleton]; refine ⟨a, b', qs, hfq, ?_⟩
      rw [ite_eq_right (by simp)]
      exact ⟨fun hdom ↦ hndom ((μ x.length).parent_dom b' v hdom), cv, hcv, hcv2⟩
    · obtain ⟨s, rfl⟩ := hbb'; have hsne : s ≠ [] := fun h ↦ hne (by simp [h])
      refine ⟨s, ?_⟩; rw [repairedAssumpH_append_singleton]
      exact ⟨a, b, qs, hfq, by rw [ite_eq_right hsne]; exact ⟨hndom, c', hc', hc'2⟩⟩
  · push Not at hex
    refine ⟨[], ?_⟩; rw [repairedAssumpH_append_singleton]; refine ⟨a, b, qs, hfq, ?_⟩
    rw [ite_eq_left rfl]; intro b' hbb' ⟨c', hc', hc'2⟩; by_contra hndom
    exact (hex b' hbb' hndom c' hc').not_gt hc'2

end StoppedMartingaleRepair

end Papers.arxiv_2610_13585
