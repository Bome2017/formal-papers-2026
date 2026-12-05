module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zena M. Ariola, Paul Downen, Hugo Herbelin,
   "Proving and Computing: The Infinite Pigeonhole Principle and Countable Choice",
   arXiv:2603.04006, https://arxiv.org/abs/2603.04006, DOI: https://doi.org/10.4204/EPTCS.441.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Stream.Defs
public import Papers.arxiv_2603_04006.ControlMachine
public import Papers.arxiv_2603_04006.Streams

import Mathlib.Data.Stream.Init
import Mathlib.Tactic.Linarith

/-!
# Universal Operational Soundness of `countDown1` and Figure 1 (`infinite_bool`)

Universal termination, soundness, and structural characterization theorems for `countDown1`
(Section 3, `main.tex:920-928`) and Figure 1 (`infinite_bool`, Section 4.1, `main.tex:1029-1055`)
in the delimited-control CEK machine of `ControlMachine.lean`, from Zena M. Ariola, Paul Downen,
and Hugo Herbelin, *"Proving and Computing: The Infinite Pigeonhole Principle and Countable
Choice"* (`arXiv:2603.04006`).

## Main definitions

- `listKont`: continuation stack prepending a list of natural numbers before returning to `k`.
- `firstColorPrefixAux`, `firstColorPrefix`: pure specification computing the first color class
  (`bs.head` or `!bs.head`) to reach `n` occurrences in `bs`.

## Main results

- `countDown1_eval_take`: for every `n, k : ℕ`, `take (countDown1 n) k` evaluates under delimited
  control to `(countDown n).take k`.
- `firstColorPrefix_spec`: `firstColorPrefix bs n` has length `n`, is strictly increasing, is
  monochromatic on `bs`, and has no holes.
- `infiniteBool_eval_take` and `infiniteBool_sound`: universal termination and soundness of
  Figure 1 (`infiniteBoolExpr`) on every `bs : Stream' Bool` and `n : ℕ`.
-/

public section

namespace Papers.arxiv_2603_04006

/-! ### Continuation List-Prepending and Generic CEK Stepping Helpers -/

/-- Continuation stack that prepends each element of `acc` (in order) to the returned list value
before handing the result to `k`. -/
def listKont : List ℕ → CtrlKont → CtrlKont
  | [], k => k
  | a :: rest, k => listKont rest (.consArg2 (.nat a) k)

/-- Prepending the empty list leaves the continuation unchanged. -/
@[simp]
theorem listKont_nil (k : CtrlKont) : listKont [] k = k := by rfl

/-- Prepending `a :: rest` pushes `.consArg2 (.nat a)` onto the continuation before recursing. -/
@[simp]
theorem listKont_cons (a : ℕ) (rest : List ℕ) (k : CtrlKont) :
    listKont (a :: rest) k = listKont rest (.consArg2 (.nat a) k) := by rfl

/-- Appending a single element to the accumulator wraps the outer continuation in `.consArg2`. -/
theorem listKont_append_singleton (acc : List ℕ) (d : ℕ) (k : CtrlKont) :
    listKont (acc ++ [d]) k = .consArg2 (.nat d) (listKont acc k) := by
  induction acc generalizing k with
  | nil => rfl
  | cons a rest ih => exact ih (.consArg2 (.nat a) k)

/-- Returning `valOfNatList xs` to `listKont acc k` steps to returning `valOfNatList (acc ++ xs)`
to `k`. -/
theorem ctrlSteps_listKont_ret (acc xs : List ℕ) (k : CtrlKont) :
    CtrlSteps (.ret (valOfNatList xs) (listKont acc k))
      (.ret (valOfNatList (acc ++ xs)) k) := by
  induction acc generalizing xs k with
  | nil => exact Relation.ReflTransGen.refl
  | cons a rest ih =>
    have h1 := ih xs (.consArg2 (.nat a) k)
    have h2 : ctrlStep (.ret (valOfNatList (rest ++ xs)) (.consArg2 (.nat a) k)) =
        some (.ret (valOfNatList (a :: (rest ++ xs))) k) := rfl
    exact h1.trans (Relation.ReflTransGen.single h2)

/-- A natural-number list value is never equal to a delayed stream value. -/
theorem valOfNatList_ne_stream (l : List ℕ) (hd : CtrlVal) (env : CtrlEnv) (tl : CtrlExpr) :
    valOfNatList l ≠ .stream hd env tl := by
  cases l <;> intro h <;> cases h

/-- Transfer any non-empty reduction from `.takeRest k κ` to `.takeCount vStream κ`
(both execute `ctrlTakeVal vStream k κ` identically on the first step). -/
theorem ctrlSteps_takeCount_of_takeRest
    {vStream : CtrlVal} {k : ℕ} {κ : CtrlKont} {c : CtrlConfig}
    (h : CtrlSteps (.ret vStream (.takeRest k κ)) c)
    (hne : c ≠ .ret vStream (.takeRest k κ)) :
    CtrlSteps (.ret (.nat k) (.takeCount vStream κ)) c := by
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hstep hrest => exact Relation.ReflTransGen.head hstep hrest

/-- The wrapped `corecM` next-closure produced by `corecCCombinator` evaluated in `envBase`. -/
private def corecCWrappedNext (envBase : CtrlEnv) (vBase vNext vInit : CtrlVal) : CtrlVal :=
  .clos (.extend vInit (.extend vNext (.extend vBase envBase)))
    (.callcc <|
      .inr (.app (.app (.var 3) (.var 1))
        (.lam <| .app (.var 1) (.inl (.var 0)))))

/-- The `ret` continuation closure passed by `corecC` to the user's `next` function. -/
private def corecCRetVal (envBase : CtrlEnv) (vBase vNext vInit0 vCur : CtrlVal)
    (kDisj : CtrlKont) : CtrlVal :=
  let envR := CtrlEnv.extend (.cont kDisj)
    (.extend vCur (.extend vInit0 (.extend vNext (.extend vBase envBase))))
  .clos envR (.app (.var 1) (.inl (.var 0)))

/-- Calling the `ret` continuation closure produced by `corecC` on any stream value `vStream`
aborts the current continuation `k'` and delivers `vStream` directly to the tail caller `k`. -/
private theorem ctrlSteps_corecC_throw_ret
    (envBase : CtrlEnv) (vBase vNext vInit0 vCur vStream : CtrlVal)
    (envM : CtrlEnv) (k k' : CtrlKont) :
    let kDisj : CtrlKont :=
      .caseSum envM (.var 0) (.corecM (.var 3) (.var 2) (.var 0)) k
    CtrlSteps
      (.ret vStream (.appArg (corecCRetVal envBase vBase vNext vInit0 vCur kDisj) k'))
      (.ret vStream k) := by
  repeat first
    | exact Relation.ReflTransGen.refl
    | refine Relation.ReflTransGen.head rfl ?_

/-- Generic `corecC` tail step: forcing `corecMTailExpr` on a `corecC`-created stream node
evaluates `vNext vCur vRet` under continuation `.inr kDisj`. -/
private theorem ctrlSteps_corecC_tail
    (envBase : CtrlEnv) (vBase vNext vInit0 vCur : CtrlVal) (k : CtrlKont) :
    let vWrap := corecCWrappedNext envBase vBase vNext vInit0
    let envM := CtrlEnv.extend vCur (.extend vWrap (.extend vBase .empty))
    let kDisj : CtrlKont :=
      .caseSum envM (.var 0) (.corecM (.var 3) (.var 2) (.var 0)) k
    let envR := CtrlEnv.extend (.cont kDisj)
      (.extend vCur (.extend vInit0 (.extend vNext (.extend vBase envBase))))
    CtrlSteps
      (.eval corecMTailExpr envM k)
      (.ret vCur (.appArg vNext (.appFun envR
        (.lam (.app (.var 1) (.inl (.var 0)))) (.inr kDisj)))) := by
  repeat first
    | exact Relation.ReflTransGen.refl
    | refine Relation.ReflTransGen.head rfl ?_

/-- When the user's `next` in `corecC` returns a new state `vNextCur` normally to `.inr kDisj`,
execution re-enters `.corecMInit vBase vWrap k` with `vNextCur`. -/
private theorem ctrlSteps_corecC_continue
    (envBase : CtrlEnv) (vBase vNext vInit0 vCur vNextCur : CtrlVal) (k : CtrlKont) :
    let vWrap := corecCWrappedNext envBase vBase vNext vInit0
    let envM := CtrlEnv.extend vCur (.extend vWrap (.extend vBase .empty))
    let kDisj : CtrlKont :=
      .caseSum envM (.var 0) (.corecM (.var 3) (.var 2) (.var 0)) k
    CtrlSteps
      (.ret vNextCur (.inr kDisj))
      (.ret vNextCur (.corecMInit vBase vWrap k)) := by
  repeat first
    | exact Relation.ReflTransGen.refl
    | refine Relation.ReflTransGen.head rfl ?_

/-! ### Universal Prefix Soundness of `countDown1` (Section 3, `main.tex:920-928`) -/

private def zeroesStreamVal (envZ : CtrlEnv) : CtrlVal :=
  .stream (.nat 0)
    (.extend (.nat 0)
      (.extend (.clos envZ (.var 0)) (.extend (.clos envZ (.var 0)) .empty)))
    coiterTailExpr

private theorem ctrlSteps_zeroes_mk (envZ : CtrlEnv) (k : CtrlKont) :
    CtrlSteps (.eval zeroesExpr envZ k) (.ret (zeroesStreamVal envZ) k) := by
  repeat first
    | exact Relation.ReflTransGen.refl
    | refine Relation.ReflTransGen.head rfl ?_

private theorem ctrlSteps_zeroesStream_takeRest (envZ : CtrlEnv) :
    ∀ (k : ℕ) (κ : CtrlKont),
      CtrlSteps (.ret (zeroesStreamVal envZ) (.takeRest k κ))
        (.ret (valOfNatList (zeroes.take k)) κ)
  | 0, κ =>
    have h0 : zeroes.take 0 = [] := rfl
    h0 ▸ Relation.ReflTransGen.single rfl
  | 1, κ => by
    have h1 : zeroes.take 1 = [0] := by
      rw [Stream'.take_succ]
      have hhd : zeroes.head = 0 := get_zeroes 0
      rw [hhd]; rfl
    exact h1 ▸ Relation.ReflTransGen.single rfl
  | m + 2, κ => by
    have hstep : CtrlSteps (.ret (zeroesStreamVal envZ) (.takeRest (m + 2) κ))
        (.ret (zeroesStreamVal envZ) (.takeRest (m + 1) (.consArg2 (.nat 0) κ))) := by
      repeat first
        | exact Relation.ReflTransGen.refl
        | refine Relation.ReflTransGen.head rfl ?_
    have hrec := ctrlSteps_zeroesStream_takeRest envZ (m + 1) (.consArg2 (.nat 0) κ)
    have hcons : CtrlSteps
        (.ret (valOfNatList (zeroes.take (m + 1))) (.consArg2 (.nat 0) κ))
        (.ret (valOfNatList (0 :: zeroes.take (m + 1))) κ) :=
      Relation.ReflTransGen.single rfl
    have heq : 0 :: zeroes.take (m + 1) = zeroes.take (m + 2) := by
      have htail : zeroes.tail = zeroes := by
        apply Stream'.ext; intro j; simp [Stream'.get_tail]
      have hhd : zeroes.head = 0 := get_zeroes 0
      conv_rhs => rw [Stream'.take_succ, hhd, htail]
    exact hstep.trans (hrec.trans (heq ▸ hcons))

private def cdNextUserVal : CtrlVal :=
  .clos .empty
    (.lam (.ifThenElse (.isZero (.var 1)) (.app (.var 0) zeroesExpr) (.pred (.var 1))))

private def cdStreamVal (n0 n : ℕ) : CtrlVal :=
  let vBase := CtrlVal.clos .empty (.var 0)
  let vWrap := corecCWrappedNext .empty vBase cdNextUserVal (.nat n0)
  .stream (.nat n) (.extend (.nat n) (.extend vWrap (.extend vBase .empty))) corecMTailExpr

private theorem ctrlSteps_cdStream_takeRest (n0 : ℕ) :
    ∀ (k n : ℕ) (κ : CtrlKont),
      CtrlSteps (.ret (cdStreamVal n0 n) (.takeRest k κ))
        (.ret (valOfNatList ((countDown n).take k)) κ)
  | 0, n, κ =>
    have h0 : (countDown n).take 0 = [] := rfl
    h0 ▸ Relation.ReflTransGen.single rfl
  | 1, n, κ => by
    have h1 : (countDown n).take 1 = [n] := by
      rw [Stream'.take_succ, head_countDown]; rfl
    exact h1 ▸ Relation.ReflTransGen.single rfl
  | m + 2, 0, κ => by
    let vBase := CtrlVal.clos .empty (.var 0)
    let vWrap := corecCWrappedNext .empty vBase cdNextUserVal (.nat n0)
    let envM := CtrlEnv.extend (.nat 0) (.extend vWrap (.extend vBase .empty))
    let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat 0) κ)
    let kDisj : CtrlKont := .caseSum envM (.var 0) (.corecM (.var 3) (.var 2) (.var 0)) k1
    let vRet := corecCRetVal .empty vBase cdNextUserVal (.nat n0) (.nat 0) kDisj
    let envZ := CtrlEnv.extend vRet (.extend (.nat 0) .empty)
    have hforce : CtrlSteps (.ret (cdStreamVal n0 0) (.takeRest (m + 2) κ))
        (.eval corecMTailExpr envM k1) :=
      Relation.ReflTransGen.single rfl
    have htail := ctrlSteps_corecC_tail .empty vBase cdNextUserVal (.nat n0) (.nat 0) k1
    have hbranch : CtrlSteps
        (.ret (.nat 0) (.appArg cdNextUserVal (.appFun
          (.extend (.cont kDisj)
            (.extend (.nat 0) (.extend (.nat n0) (.extend cdNextUserVal (.extend vBase .empty)))))
          (.lam (.app (.var 1) (.inl (.var 0)))) (.inr kDisj))))
        (.eval zeroesExpr envZ (.appArg vRet (.inr kDisj))) := by
      repeat first
        | exact Relation.ReflTransGen.refl
        | refine Relation.ReflTransGen.head rfl ?_
    have hzero := ctrlSteps_zeroes_mk envZ (.appArg vRet (.inr kDisj))
    have hthrow := ctrlSteps_corecC_throw_ret .empty vBase cdNextUserVal (.nat n0) (.nat 0)
      (zeroesStreamVal envZ) envM k1 (.inr kDisj)
    have htake := ctrlSteps_zeroesStream_takeRest envZ (m + 1) (.consArg2 (.nat 0) κ)
    have hcons : CtrlSteps
        (.ret (valOfNatList (zeroes.take (m + 1))) (.consArg2 (.nat 0) κ))
        (.ret (valOfNatList (0 :: zeroes.take (m + 1))) κ) :=
      Relation.ReflTransGen.single rfl
    have heq : 0 :: zeroes.take (m + 1) = (countDown 0).take (m + 2) := by
      conv_rhs => rw [Stream'.take_succ, head_countDown, tail_countDown]
      simp
    exact hforce.trans (htail.trans (hbranch.trans (hzero.trans (hthrow.trans
      (htake.trans (heq ▸ hcons))))))
  | m + 2, n + 1, κ => by
    let vBase := CtrlVal.clos .empty (.var 0)
    let vWrap := corecCWrappedNext .empty vBase cdNextUserVal (.nat n0)
    let envM := CtrlEnv.extend (.nat (n + 1)) (.extend vWrap (.extend vBase .empty))
    let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat (n + 1)) κ)
    let kDisj : CtrlKont := .caseSum envM (.var 0) (.corecM (.var 3) (.var 2) (.var 0)) k1
    have hforce : CtrlSteps (.ret (cdStreamVal n0 (n + 1)) (.takeRest (m + 2) κ))
        (.eval corecMTailExpr envM k1) :=
      Relation.ReflTransGen.single rfl
    have htail := ctrlSteps_corecC_tail .empty vBase cdNextUserVal (.nat n0) (.nat (n + 1)) k1
    have hbranch : CtrlSteps
        (.ret (.nat (n + 1)) (.appArg cdNextUserVal (.appFun
          (.extend (.cont kDisj) (.extend (.nat (n + 1))
            (.extend (.nat n0) (.extend cdNextUserVal (.extend vBase .empty)))))
          (.lam (.app (.var 1) (.inl (.var 0)))) (.inr kDisj))))
        (.ret (.nat n) (.inr kDisj)) := by
      have h1 : CtrlSteps
          (.ret (.nat (n + 1)) (.appArg cdNextUserVal (.appFun
            (.extend (.cont kDisj) (.extend (.nat (n + 1))
              (.extend (.nat n0) (.extend cdNextUserVal (.extend vBase .empty)))))
            (.lam (.app (.var 1) (.inl (.var 0)))) (.inr kDisj))))
          (.ret (.nat ((n + 1) - 1)) (.inr kDisj)) := by
        repeat first
          | exact Relation.ReflTransGen.refl
          | refine Relation.ReflTransGen.head rfl ?_
      simpa using h1
    have hcont := ctrlSteps_corecC_continue .empty vBase cdNextUserVal (.nat n0)
      (.nat (n + 1)) (.nat n) k1
    have hhead : CtrlSteps (.ret (.nat n) (.corecMInit vBase vWrap k1))
        (.ret (cdStreamVal n0 n) k1) := by
      repeat first
        | exact Relation.ReflTransGen.refl
        | refine Relation.ReflTransGen.head rfl ?_
    have hrec := ctrlSteps_cdStream_takeRest n0 (m + 1) n (.consArg2 (.nat (n + 1)) κ)
    have hcons : CtrlSteps
        (.ret (valOfNatList ((countDown n).take (m + 1))) (.consArg2 (.nat (n + 1)) κ))
        (.ret (valOfNatList ((n + 1) :: (countDown n).take (m + 1))) κ) :=
      Relation.ReflTransGen.single rfl
    have heq : (n + 1) :: (countDown n).take (m + 1) = (countDown (n + 1)).take (m + 2) := by
      conv_rhs => rw [Stream'.take_succ, head_countDown, tail_countDown]
      simp
    exact hforce.trans (htail.trans (hbranch.trans (hcont.trans (hhead.trans
      (hrec.trans (heq ▸ hcons))))))

/-- **Universal prefix soundness of `countDown1` (`main.tex:920-928`)**: for every `n, k : ℕ`,
`take (countDown1 n) k` evaluates under delimited control to `(countDown n).take k`. -/
theorem countDown1_eval_take (n k : ℕ) :
    CtrlEval (.take (countDown1Expr n) (.nat k)) (valOfNatList ((countDown n).take k)) := by
  apply ctrlEval_of_steps
  have h1 : CtrlSteps (.eval (.take (countDown1Expr n) (.nat k)) .empty .halt)
      (.ret (.nat k) (.takeCount (cdStreamVal n n) .halt)) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  have h2 := ctrlSteps_takeCount_of_takeRest (ctrlSteps_cdStream_takeRest n k n .halt)
    (fun h ↦ CtrlKont.noConfusion (CtrlConfig.ret.inj h).2)
  exact h1.trans h2

/-! ### Pure Specification `firstColorPrefix` for Figure 1 (`infinite_bool`) -/

/-- Auxiliary scanner for `firstColorPrefix`: given `bs`, target `n`, next unread index `d`,
and accumulated indices `acc₀` (color `bs.head`) and `acc₁` (color `!bs.head`), returns the first
accumulator to reach length `n`. -/
def firstColorPrefixAux (bs : Stream' Bool) (n d : ℕ) (acc₀ acc₁ : List ℕ) : List ℕ :=
  if acc₀.length ≥ n then acc₀
  else if acc₁.length ≥ n then acc₁
  else if bs.get d == bs.head then
    firstColorPrefixAux bs n (d + 1) (acc₀ ++ [d]) acc₁
  else
    firstColorPrefixAux bs n (d + 1) acc₀ (acc₁ ++ [d])
termination_by (n - acc₀.length) + (n - acc₁.length)
decreasing_by
  all_goals simp only [List.length_append, List.length_singleton]; omega

/-- Pure specification of Figure 1 (`infinite_bool`): returns the first `n` occurrences of
whichever Boolean (`bs.head` or `!bs.head`) reaches `n` occurrences first in `bs`. -/
def firstColorPrefix (bs : Stream' Bool) (n : ℕ) : List ℕ :=
  firstColorPrefixAux bs n 0 [] []

private def firstColorSpec (bs : Stream' Bool) (n : ℕ) (L : List ℕ) : Prop :=
  L.length = n ∧
  (∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j]) ∧
  ∃ b : Bool,
    (∀ x ∈ L, bs.get x = b) ∧
    (∀ (hn : 0 < L.length) (m' : ℕ),
      m' ≤ L[L.length - 1] → bs.get m' = b → m' ∈ L)

private theorem firstColorPrefixAux_spec_ind (bs : Stream' Bool) (n : ℕ) :
    ∀ (m d : ℕ) (acc₀ acc₁ : List ℕ),
      (n - acc₀.length) + (n - acc₁.length) = m →
      acc₀.length ≤ n → acc₁.length ≤ n →
      (∀ i j, (hi : i < acc₀.length) → (hj : j < acc₀.length) → i < j → acc₀[i] < acc₀[j]) →
      (∀ i j, (hi : i < acc₁.length) → (hj : j < acc₁.length) → i < j → acc₁[i] < acc₁[j]) →
      (∀ x ∈ acc₀, x < d ∧ bs.get x = bs.head) →
      (∀ x ∈ acc₁, x < d ∧ bs.get x = !bs.head) →
      (∀ m' < d, bs.get m' = bs.head → m' ∈ acc₀) →
      (∀ m' < d, bs.get m' = !bs.head → m' ∈ acc₁) →
      firstColorSpec bs n (firstColorPrefixAux bs n d acc₀ acc₁) := by
  intro m
  induction m with
  | zero =>
    intro d acc₀ acc₁ hm hlen₀ hlen₁ hmono₀ _ hmem₀ _ hcov₀ _
    have hge : acc₀.length ≥ n := by omega
    rw [firstColorPrefixAux]
    simp only [hge, ↓reduceIte]
    refine ⟨by omega, hmono₀, bs.head, fun x hx ↦ (hmem₀ x hx).2, fun hn m' hm' hbm ↦ ?_⟩
    have hlt : acc₀[acc₀.length - 1] < d := (hmem₀ (acc₀[acc₀.length - 1]) (List.getElem_mem _)).1
    exact hcov₀ m' (by omega) hbm
  | succ m ih =>
    intro d acc₀ acc₁ hm hlen₀ hlen₁ hmono₀ hmono₁ hmem₀ hmem₁ hcov₀ hcov₁
    rw [firstColorPrefixAux]
    split_ifs with h0 h1 hcol
    · refine ⟨by omega, hmono₀, bs.head, fun x hx ↦ (hmem₀ x hx).2, fun hn m' hm' hbm ↦ ?_⟩
      have hlt : acc₀[acc₀.length - 1] < d := (hmem₀ (acc₀[acc₀.length - 1]) (List.getElem_mem _)).1
      exact hcov₀ m' (by omega) hbm
    · refine ⟨by omega, hmono₁, !bs.head, fun x hx ↦ (hmem₁ x hx).2, fun hn m' hm' hbm ↦ ?_⟩
      have hlt : acc₁[acc₁.length - 1] < d := (hmem₁ (acc₁[acc₁.length - 1]) (List.getElem_mem _)).1
      exact hcov₁ m' (by omega) hbm
    · have hbd : bs.get d = bs.head := by simpa using hcol
      apply ih (d + 1) (acc₀ ++ [d]) acc₁ (by simp; omega) (by simp; omega) hlen₁
      · intro i j hi hj hij
        simp only [List.length_append, List.length_singleton] at hi hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjl | rfl
        · have hil : i < acc₀.length := by omega
          rw [List.getElem_append_left hil, List.getElem_append_left hjl]
          exact hmono₀ i j hil hjl hij
        · have hil : i < acc₀.length := by omega
          rw [List.getElem_append_left hil, List.getElem_append_right (Nat.le_refl _)]
          simpa using (hmem₀ acc₀[i] (List.getElem_mem hil)).1
      · exact hmono₁
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact ⟨Nat.lt_succ_of_lt (hmem₀ x hx).1, (hmem₀ x hx).2⟩
        · exact ⟨Nat.lt_succ_self _, hbd⟩
      · intro x hx
        exact ⟨Nat.lt_succ_of_lt (hmem₁ x hx).1, (hmem₁ x hx).2⟩
      · intro m' hm' hbm
        simp only [List.mem_append, List.mem_singleton]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm') with hlt | rfl
        · exact Or.inl (hcov₀ m' hlt hbm)
        · exact Or.inr rfl
      · intro m' hm' hbm
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm') with hlt | rfl
        · exact hcov₁ m' hlt hbm
        · rw [hbd] at hbm; cases bs.head <;> simp at hbm
    · have hbd : bs.get d = !bs.head := by
        cases hb : bs.get d <;> cases h0' : bs.head <;> simp [hb, h0'] at hcol ⊢
      apply ih (d + 1) acc₀ (acc₁ ++ [d]) (by simp; omega) hlen₀ (by simp; omega) hmono₀
      · intro i j hi hj hij
        simp only [List.length_append, List.length_singleton] at hi hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjl | rfl
        · have hil : i < acc₁.length := by omega
          rw [List.getElem_append_left hil, List.getElem_append_left hjl]
          exact hmono₁ i j hil hjl hij
        · have hil : i < acc₁.length := by omega
          rw [List.getElem_append_left hil, List.getElem_append_right (Nat.le_refl _)]
          simpa using (hmem₁ acc₁[i] (List.getElem_mem hil)).1
      · intro x hx
        exact ⟨Nat.lt_succ_of_lt (hmem₀ x hx).1, (hmem₀ x hx).2⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact ⟨Nat.lt_succ_of_lt (hmem₁ x hx).1, (hmem₁ x hx).2⟩
        · exact ⟨Nat.lt_succ_self _, hbd⟩
      · intro m' hm' hbm
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm') with hlt | rfl
        · exact hcov₀ m' hlt hbm
        · rw [hbd] at hbm; cases bs.head <;> simp at hbm
      · intro m' hm' hbm
        simp only [List.mem_append, List.mem_singleton]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm') with hlt | rfl
        · exact Or.inl (hcov₁ m' hlt hbm)
        · exact Or.inr rfl

/-- Combinatorial soundness of `firstColorPrefix`: length `n`, strictly increasing,
monochromatic, and no holes. -/
theorem firstColorPrefix_spec (bs : Stream' Bool) (n : ℕ) :
    let L := firstColorPrefix bs n
    L.length = n ∧
    (∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j]) ∧
    ∃ b : Bool,
      (∀ x ∈ L, bs.get x = b) ∧
      (∀ (hn : 0 < L.length) (m : ℕ), m ≤ L[L.length - 1] → bs.get m = b → m ∈ L) :=
  firstColorPrefixAux_spec_ind bs n (n + n) 0 [] [] (by simp) (Nat.zero_le n) (Nat.zero_le n)
    (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by omega) (fun _ h => by omega)

/-! ### Universal Operational Soundness of Figure 1 (`infinite_bool`) -/

private def ibInNextBody : CtrlExpr :=
  .lam <|
    .letIn (.fst (.var 1)) <|
    .letIn (.snd (.var 2)) <|
      .ifThenElse (.boolEq (.bsHead (.var 0)) (.var 10))
        (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
        (.pair (.succ (.var 1)) (.bsTail (.var 0)))

private def ibOutNextBody : CtrlExpr :=
  .letIn (.fst (.fst (.var 0))) <|
  .letIn (.snd (.fst (.var 1))) <|
  .letIn (.snd (.var 2)) <|
    .ifThenElse (.boolEq (.bsHead (.var 1)) (.var 5))
      (.pair (.pair (.succ (.var 2)) (.bsTail (.var 1))) (.var 0))
      (.callcc <|
        .app (.var 1) <|
          corecCExpr
            (.lam (.fst (.var 0)))
            (.lam ibInNextBody)
            (.pair (.succ (.var 3)) (.bsTail (.var 2))))

private def ibOutBase (b₀ : Bool) (vStart : CtrlVal) : CtrlVal :=
  .clos (.extend vStart (.extend (.bool b₀) .empty)) (.fst (.fst (.var 0)))

private def ibOutNext (b₀ : Bool) (vStart : CtrlVal) : CtrlVal :=
  .clos (.extend vStart (.extend (.bool b₀) .empty)) ibOutNextBody

private def ibOutStream (b₀ : Bool) (vStart : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) (vSwitch : CtrlVal) : CtrlVal :=
  .stream (.nat d)
    (.extend (.pair (.pair (.nat d) (.bstream rest)) vSwitch)
      (.extend (ibOutNext b₀ vStart) (.extend (ibOutBase b₀ vStart) .empty)))
    coiterTailExpr

private def ibInStream (envC : CtrlEnv) (vInInit0 : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) : CtrlVal :=
  let vInBase := CtrlVal.clos envC (.fst (.var 0))
  let vInNext := CtrlVal.clos envC ibInNextBody
  let vWrap := corecCWrappedNext envC vInBase vInNext vInInit0
  .stream (.nat d)
    (.extend (.pair (.nat d) (.bstream rest))
      (.extend vWrap (.extend vInBase .empty)))
    corecMTailExpr

private theorem ctrlSteps_ibOut_init (b₀ : Bool) (vStart : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) (vSwitch : CtrlVal) (k : CtrlKont) :
    CtrlSteps
      (.ret (.pair (.pair (.nat d) (.bstream rest)) vSwitch)
        (.coiterInit (ibOutBase b₀ vStart) (ibOutNext b₀ vStart) k))
      (.ret (ibOutStream b₀ vStart d rest vSwitch) k) := by
  repeat first
    | exact Relation.ReflTransGen.refl
    | refine Relation.ReflTransGen.head rfl ?_

private theorem ctrlSteps_ibIn_init (envC : CtrlEnv) (vInInit0 : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) (k : CtrlKont) :
    let vInBase := CtrlVal.clos envC (.fst (.var 0))
    let vInNext := CtrlVal.clos envC ibInNextBody
    let vWrap := corecCWrappedNext envC vInBase vInNext vInInit0
    CtrlSteps
      (.ret (.pair (.nat d) (.bstream rest)) (.corecMInit vInBase vWrap k))
      (.ret (ibInStream envC vInInit0 d rest) k) := by
  repeat first
    | exact Relation.ReflTransGen.refl
    | refine Relation.ReflTransGen.head rfl ?_

private theorem ctrlSteps_ibOut_step_same (b₀ : Bool) (vStart : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) (vSwitch : CtrlVal) (m : ℕ) (k : CtrlKont)
    (hhead : rest.head = b₀) :
    CtrlSteps
      (.ret (ibOutStream b₀ vStart d rest vSwitch) (.takeRest (m + 2) k))
      (.ret (ibOutStream b₀ vStart (d + 1) rest.tail vSwitch)
        (.takeRest (m + 1) (.consArg2 (.nat d) k))) := by
  let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat d) k)
  let vSt := CtrlVal.pair (.pair (.nat d) (.bstream rest)) vSwitch
  let envBranch := CtrlEnv.extend vSwitch (.extend (.bstream rest) (.extend (.nat d)
    (.extend vSt (.extend vStart (.extend (.bool b₀) .empty)))))
  have h1 : CtrlSteps (.ret (ibOutStream b₀ vStart d rest vSwitch) (.takeRest (m + 2) k))
      (.ret (.bool (rest.head == b₀))
        (.ifBranch envBranch
          (.pair (.pair (.succ (.var 2)) (.bsTail (.var 1))) (.var 0))
          (.callcc <| .app (.var 1) <| corecCExpr (.lam (.fst (.var 0)))
            (.lam ibInNextBody) (.pair (.succ (.var 3)) (.bsTail (.var 2))))
          (.coiterInit (ibOutBase b₀ vStart) (ibOutNext b₀ vStart) k1))) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  have hbeq : (rest.head == b₀) = true := by simp [hhead]
  rw [hbeq] at h1
  have h2 : CtrlSteps
      (.ret (.bool true)
        (.ifBranch envBranch
          (.pair (.pair (.succ (.var 2)) (.bsTail (.var 1))) (.var 0))
          (.callcc <| .app (.var 1) <| corecCExpr (.lam (.fst (.var 0)))
            (.lam ibInNextBody) (.pair (.succ (.var 3)) (.bsTail (.var 2))))
          (.coiterInit (ibOutBase b₀ vStart) (ibOutNext b₀ vStart) k1)))
      (.ret (ibOutStream b₀ vStart (d + 1) rest.tail vSwitch) k1) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  exact h1.trans h2

private theorem ctrlSteps_ibOut_step_switch (b₀ : Bool) (vStart : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) (vSwitch : CtrlVal) (m : ℕ) (k : CtrlKont)
    (hhead : rest.head = !b₀) :
    let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat d) k)
    let kRestart : CtrlKont := .coiterInit (ibOutBase b₀ vStart) (ibOutNext b₀ vStart) k1
    let vSt := CtrlVal.pair (.pair (.nat d) (.bstream rest)) vSwitch
    let envC := CtrlEnv.extend (.cont kRestart) (.extend vSwitch (.extend (.bstream rest)
      (.extend (.nat d) (.extend vSt (.extend vStart (.extend (.bool b₀) .empty))))))
    let vInInit0 := CtrlVal.pair (.nat (d + 1)) (.bstream rest.tail)
    CtrlSteps
      (.ret (ibOutStream b₀ vStart d rest vSwitch) (.takeRest (m + 2) k))
      (.ret (ibInStream envC vInInit0 (d + 1) rest.tail) (.appArg vSwitch kRestart)) := by
  let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat d) k)
  let kRestart : CtrlKont := .coiterInit (ibOutBase b₀ vStart) (ibOutNext b₀ vStart) k1
  let vSt := CtrlVal.pair (.pair (.nat d) (.bstream rest)) vSwitch
  let envBranch := CtrlEnv.extend vSwitch (.extend (.bstream rest) (.extend (.nat d)
    (.extend vSt (.extend vStart (.extend (.bool b₀) .empty)))))
  let envC := CtrlEnv.extend (.cont kRestart) envBranch
  let vInInit0 := CtrlVal.pair (.nat (d + 1)) (.bstream rest.tail)
  have h1 : CtrlSteps (.ret (ibOutStream b₀ vStart d rest vSwitch) (.takeRest (m + 2) k))
      (.ret (.bool (rest.head == b₀))
        (.ifBranch envBranch
          (.pair (.pair (.succ (.var 2)) (.bsTail (.var 1))) (.var 0))
          (.callcc <| .app (.var 1) <| corecCExpr (.lam (.fst (.var 0)))
            (.lam ibInNextBody) (.pair (.succ (.var 3)) (.bsTail (.var 2))))
          kRestart)) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  have hbeq : (rest.head == b₀) = false := by cases b₀ <;> simp [hhead]
  rw [hbeq] at h1
  have h2 : CtrlSteps
      (.ret (.bool false)
        (.ifBranch envBranch
          (.pair (.pair (.succ (.var 2)) (.bsTail (.var 1))) (.var 0))
          (.callcc <| .app (.var 1) <| corecCExpr (.lam (.fst (.var 0)))
            (.lam ibInNextBody) (.pair (.succ (.var 3)) (.bsTail (.var 2))))
          kRestart))
      (.ret (ibInStream envC vInInit0 (d + 1) rest.tail) (.appArg vSwitch kRestart)) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  exact h1.trans h2

private theorem ctrlSteps_ibIn_step_same (b₀ : Bool) (envC : CtrlEnv) (vInInit0 : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) (m : ℕ) (k : CtrlKont)
    (hb0 : envC.lookup 6 = some (.bool b₀)) (hhead : rest.head = !b₀) :
    CtrlSteps
      (.ret (ibInStream envC vInInit0 d rest) (.takeRest (m + 2) k))
      (.ret (ibInStream envC vInInit0 (d + 1) rest.tail)
        (.takeRest (m + 1) (.consArg2 (.nat d) k))) := by
  let vInBase := CtrlVal.clos envC (.fst (.var 0))
  let vInNext := CtrlVal.clos envC ibInNextBody
  let vWrap := corecCWrappedNext envC vInBase vInNext vInInit0
  let vCur := CtrlVal.pair (.nat d) (.bstream rest)
  let envM := CtrlEnv.extend vCur (.extend vWrap (.extend vInBase .empty))
  let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat d) k)
  let kDisj : CtrlKont := .caseSum envM (.var 0) (.corecM (.var 3) (.var 2) (.var 0)) k1
  let vRet := corecCRetVal envC vInBase vInNext vInInit0 vCur kDisj
  let envIf := CtrlEnv.extend (.bstream rest) (.extend (.nat d)
    (.extend vRet (.extend vCur envC)))
  have hforce : CtrlSteps (.ret (ibInStream envC vInInit0 d rest) (.takeRest (m + 2) k))
      (.eval corecMTailExpr envM k1) :=
    Relation.ReflTransGen.single rfl
  have htail := ctrlSteps_corecC_tail envC vInBase vInNext vInInit0 vCur k1
  have hlookup : envIf.lookup 10 = some (.bool b₀) := hb0
  have hstep1 : CtrlSteps
      (.ret vCur (.appArg vInNext (.appFun
        (.extend (.cont kDisj)
          (.extend vCur (.extend vInInit0 (.extend vInNext (.extend vInBase envC)))))
        (.lam (.app (.var 1) (.inl (.var 0)))) (.inr kDisj))))
      (.eval (.var 10) envIf
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.inr kDisj)))) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  have hstep2 : ctrlStep
      (.eval (.var 10) envIf
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.inr kDisj)))) =
      some (.ret (.bool b₀)
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.inr kDisj)))) :=
    ctrlStep_eval_var hlookup
  have hstep3 : CtrlSteps
      (.ret (.bool b₀)
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.inr kDisj))))
      (.ret (.bool (rest.head == b₀))
        (.ifBranch envIf
          (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
          (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.inr kDisj))) :=
    Relation.ReflTransGen.single rfl
  have hbeq : (rest.head == b₀) = false := by cases b₀ <;> simp [hhead]
  rw [hbeq] at hstep3
  have hstep4 : CtrlSteps
      (.ret (.bool false)
        (.ifBranch envIf
          (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
          (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.inr kDisj)))
      (.ret (.pair (.nat (d + 1)) (.bstream rest.tail)) (.inr kDisj)) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  have hcont := ctrlSteps_corecC_continue envC vInBase vInNext vInInit0 vCur
    (.pair (.nat (d + 1)) (.bstream rest.tail)) k1
  have hinit := ctrlSteps_ibIn_init envC vInInit0 (d + 1) rest.tail k1
  exact hforce.trans (htail.trans (hstep1.trans
    (Relation.ReflTransGen.head hstep2
      (hstep3.trans (hstep4.trans (hcont.trans hinit))))))

private theorem ctrlSteps_ibIn_step_switch (b₀ : Bool) (envC : CtrlEnv)
    (vInInit0 vRestart : CtrlVal)
    (d : ℕ) (rest : Stream' Bool) (m : ℕ) (k : CtrlKont)
    (hrest : envC.lookup 0 = some vRestart)
    (hb0 : envC.lookup 6 = some (.bool b₀)) (hhead : rest.head = b₀) :
    let vInBase := CtrlVal.clos envC (.fst (.var 0))
    let vInNext := CtrlVal.clos envC ibInNextBody
    let vWrap := corecCWrappedNext envC vInBase vInNext vInInit0
    let vCur := CtrlVal.pair (.nat d) (.bstream rest)
    let envM := CtrlEnv.extend vCur (.extend vWrap (.extend vInBase .empty))
    let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat d) k)
    let kDisj : CtrlKont := .caseSum envM (.var 0) (.corecM (.var 3) (.var 2) (.var 0)) k1
    let vRet := corecCRetVal envC vInBase vInNext vInInit0 vCur kDisj
    CtrlSteps
      (.ret (ibInStream envC vInInit0 d rest) (.takeRest (m + 2) k))
      (.ret (.pair (.pair (.nat (d + 1)) (.bstream rest.tail)) vRet)
        (.appArg vRestart (.inr kDisj))) := by
  let vInBase := CtrlVal.clos envC (.fst (.var 0))
  let vInNext := CtrlVal.clos envC ibInNextBody
  let vWrap := corecCWrappedNext envC vInBase vInNext vInInit0
  let vCur := CtrlVal.pair (.nat d) (.bstream rest)
  let envM := CtrlEnv.extend vCur (.extend vWrap (.extend vInBase .empty))
  let k1 : CtrlKont := .takeRest (m + 1) (.consArg2 (.nat d) k)
  let kDisj : CtrlKont := .caseSum envM (.var 0) (.corecM (.var 3) (.var 2) (.var 0)) k1
  let vRet := corecCRetVal envC vInBase vInNext vInInit0 vCur kDisj
  let envIf := CtrlEnv.extend (.bstream rest) (.extend (.nat d)
    (.extend vRet (.extend vCur envC)))
  have hforce : CtrlSteps (.ret (ibInStream envC vInInit0 d rest) (.takeRest (m + 2) k))
      (.eval corecMTailExpr envM k1) :=
    Relation.ReflTransGen.single rfl
  have htail := ctrlSteps_corecC_tail envC vInBase vInNext vInInit0 vCur k1
  have hlookupB : envIf.lookup 10 = some (.bool b₀) := hb0
  have hlookupR : envIf.lookup 4 = some vRestart := hrest
  have hstep1 : CtrlSteps
      (.ret vCur (.appArg vInNext (.appFun
        (.extend (.cont kDisj)
          (.extend vCur (.extend vInInit0 (.extend vInNext (.extend vInBase envC)))))
        (.lam (.app (.var 1) (.inl (.var 0)))) (.inr kDisj))))
      (.eval (.var 10) envIf
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.inr kDisj)))) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  have hstep2 : ctrlStep
      (.eval (.var 10) envIf
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.inr kDisj)))) =
      some (.ret (.bool b₀)
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.inr kDisj)))) :=
    ctrlStep_eval_var hlookupB
  have hstep3 : CtrlSteps
      (.ret (.bool b₀)
        (.boolEqArg2 rest.head
          (.ifBranch envIf
            (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
            (.pair (.succ (.var 1)) (.bsTail (.var 0)))
            (.inr kDisj))))
      (.ret (.bool (rest.head == b₀))
        (.ifBranch envIf
          (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
          (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.inr kDisj))) :=
    Relation.ReflTransGen.single rfl
  have hbeq : (rest.head == b₀) = true := by simp [hhead]
  rw [hbeq] at hstep3
  have hstep4 : CtrlSteps
      (.ret (.bool true)
        (.ifBranch envIf
          (.app (.var 4) (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2)))
          (.pair (.succ (.var 1)) (.bsTail (.var 0)))
          (.inr kDisj)))
      (.eval (.var 4) envIf
        (.appFun envIf (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2))
          (.inr kDisj))) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  have hstep5 : ctrlStep
      (.eval (.var 4) envIf
        (.appFun envIf (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2))
          (.inr kDisj))) =
      some (.ret vRestart
        (.appFun envIf (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2))
          (.inr kDisj))) :=
    ctrlStep_eval_var hlookupR
  have hstep6 : CtrlSteps
      (.ret vRestart
        (.appFun envIf (.pair (.pair (.succ (.var 1)) (.bsTail (.var 0))) (.var 2))
          (.inr kDisj)))
      (.ret (.pair (.pair (.nat (d + 1)) (.bstream rest.tail)) vRet)
        (.appArg vRestart (.inr kDisj))) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  exact hforce.trans (htail.trans (hstep1.trans
    (Relation.ReflTransGen.head hstep2
      (hstep3.trans (hstep4.trans (Relation.ReflTransGen.head hstep5 hstep6))))))

/-- Main simultaneous induction proving Figure 1 (`infinite_bool`) computes `firstColorPrefixAux`
from both outer (`coiter`) and inner (`corecC`) modes. -/
private theorem infiniteBool_main_ind (bs : Stream' Bool) (n : ℕ) (vStart : CtrlVal)
    (κ : CtrlKont) :
    ∀ (m d : ℕ) (acc₀ acc₁ : List ℕ),
      acc₀.length < n → acc₁.length < n →
      (n - acc₀.length) + (n - acc₁.length) = m →
      (bs.get d = bs.head →
        ∀ (vSwitch : CtrlVal),
          (∀ vStream k' c,
            c ≠ .ret vStream (.takeRest (n - acc₁.length) (listKont acc₁ κ)) →
            CtrlSteps (.ret vStream (.takeRest (n - acc₁.length) (listKont acc₁ κ))) c →
            CtrlSteps (.ret vStream (.appArg vSwitch k')) c) →
          CtrlSteps
            (.ret (ibOutStream bs.head vStart d (bs.drop (d + 1)) vSwitch)
              (.takeRest (n - acc₀.length) (listKont acc₀ κ)))
            (.ret (valOfNatList (firstColorPrefixAux bs n d acc₀ acc₁)) κ)) ∧
      (bs.get d = !bs.head →
        ∀ (envC : CtrlEnv) (vInInit0 vRestart : CtrlVal),
          envC.lookup 0 = some vRestart →
          envC.lookup 6 = some (.bool bs.head) →
          (∀ vSt k', CtrlSteps (.ret vSt (.appArg vRestart k'))
            (.ret vSt (.coiterInit (ibOutBase bs.head vStart) (ibOutNext bs.head vStart)
              (.takeRest (n - acc₀.length) (listKont acc₀ κ))))) →
          CtrlSteps
            (.ret (ibInStream envC vInInit0 d (bs.drop (d + 1)))
              (.takeRest (n - acc₁.length) (listKont acc₁ κ)))
            (.ret (valOfNatList (firstColorPrefixAux bs n d acc₀ acc₁)) κ)) := by
  intro m
  induction m with
  | zero =>
    intro d acc₀ acc₁ h0 h1 hm
    omega
  | succ m ih =>
    intro d acc₀ acc₁ h0 h1 hm
    constructor
    · -- Outer mode (`bs.get d = bs.head`)
      intro hbd vSwitch hSwitch
      have hspec : firstColorPrefixAux bs n d acc₀ acc₁ =
          firstColorPrefixAux bs n (d + 1) (acc₀ ++ [d]) acc₁ := by
        rw [firstColorPrefixAux]
        have hlt0 : ¬ acc₀.length ≥ n := by omega
        have hlt1 : ¬ acc₁.length ≥ n := by omega
        have hbeq : (bs.get d == bs.head) = true := by simp [hbd]
        simp only [hlt0, hlt1, hbeq, ↓reduceIte]
      rw [hspec]
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h0) with heq0 | hlt0'
      · have hrem : n - acc₀.length = 1 := by omega
        have hdone : firstColorPrefixAux bs n (d + 1) (acc₀ ++ [d]) acc₁ = acc₀ ++ [d] := by
          rw [firstColorPrefixAux]
          have hge : (acc₀ ++ [d]).length ≥ n := by simp; omega
          simp only [hge, ↓reduceIte]
        rw [hrem, hdone]
        have htake1 : CtrlSteps
            (.ret (ibOutStream bs.head vStart d (bs.drop (d + 1)) vSwitch)
              (.takeRest 1 (listKont acc₀ κ)))
            (.ret (valOfNatList [d]) (listKont acc₀ κ)) :=
          Relation.ReflTransGen.single rfl
        exact htake1.trans (ctrlSteps_listKont_ret acc₀ [d] κ)
      · obtain ⟨r, hr⟩ : ∃ r, n - acc₀.length = r + 2 := ⟨n - acc₀.length - 2, by omega⟩
        rw [hr]
        have hdropHead : (bs.drop (d + 1)).head = bs.get (d + 1) := Stream'.head_drop bs (d + 1)
        have hdropTail : (bs.drop (d + 1)).tail = bs.drop (d + 2) := by
          rw [Stream'.tail_drop']
        have hsub : r + 1 = n - (acc₀ ++ [d]).length := by simp; omega
        have hacc0' : (acc₀ ++ [d]).length < n := by simp; omega
        have hm' : (n - (acc₀ ++ [d]).length) + (n - acc₁.length) = m := by simp; omega
        cases hbnext : bs.get (d + 1) == bs.head
        · have hne : bs.get (d + 1) = !bs.head := by
            cases h1' : bs.get (d + 1) <;> cases h2' : bs.head <;> simp [h1', h2'] at hbnext ⊢
          have hstep := ctrlSteps_ibOut_step_switch bs.head vStart d (bs.drop (d + 1)) vSwitch r
            (listKont acc₀ κ) (hdropHead.trans hne)
          rw [hdropTail] at hstep
          let k1 : CtrlKont := .takeRest (r + 1) (.consArg2 (.nat d) (listKont acc₀ κ))
          let kRestart : CtrlKont :=
            .coiterInit (ibOutBase bs.head vStart) (ibOutNext bs.head vStart) k1
          let vSt := CtrlVal.pair (.pair (.nat d) (.bstream (bs.drop (d + 1)))) vSwitch
          let envC := CtrlEnv.extend (.cont kRestart) (.extend vSwitch
            (.extend (.bstream (bs.drop (d + 1))) (.extend (.nat d)
              (.extend vSt (.extend vStart (.extend (.bool bs.head) .empty))))))
          let vInInit0 := CtrlVal.pair (.nat (d + 1)) (.bstream (bs.drop (d + 2)))
          have hrec := (ih (d + 1) (acc₀ ++ [d]) acc₁ hacc0' h1 hm').2 hne envC vInInit0
            (.cont kRestart) rfl rfl (by
              intro vS k'
              have hjump : CtrlSteps (.ret vS (.appArg (.cont kRestart) k')) (.ret vS kRestart) :=
                Relation.ReflTransGen.single rfl
              rw [listKont_append_singleton, ← hsub]
              exact hjump)
          have hne_cfg :
              CtrlConfig.ret
                (valOfNatList (firstColorPrefixAux bs n (d + 1) (acc₀ ++ [d]) acc₁)) κ ≠
              .ret (ibInStream envC vInInit0 (d + 1) (bs.drop (d + 2)))
                (.takeRest (n - acc₁.length) (listKont acc₁ κ)) :=
            fun h ↦ valOfNatList_ne_stream _ _ _ _ (CtrlConfig.ret.inj h).1
          exact hstep.trans (hSwitch _ kRestart _ hne_cfg hrec)
        · have heq : bs.get (d + 1) = bs.head := by simpa using hbnext
          have hstep := ctrlSteps_ibOut_step_same bs.head vStart d (bs.drop (d + 1)) vSwitch r
            (listKont acc₀ κ) (hdropHead.trans heq)
          rw [hdropTail, ← listKont_append_singleton, hsub] at hstep
          have hrec := (ih (d + 1) (acc₀ ++ [d]) acc₁ hacc0' h1 hm').1 heq vSwitch hSwitch
          exact hstep.trans hrec
    · -- Inner mode (`bs.get d = !bs.head`)
      intro hbd envC vInInit0 vRestart hlookR hlookB hRestart
      have hspec : firstColorPrefixAux bs n d acc₀ acc₁ =
          firstColorPrefixAux bs n (d + 1) acc₀ (acc₁ ++ [d]) := by
        rw [firstColorPrefixAux]
        have hlt0 : ¬ acc₀.length ≥ n := by omega
        have hlt1 : ¬ acc₁.length ≥ n := by omega
        have hbeq : (bs.get d == bs.head) = false := by
          cases h1' : bs.get d <;> cases h2' : bs.head <;> simp [h1', h2'] at hbd ⊢
        simp only [hlt0, hlt1, hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [hspec]
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with heq1 | hlt1'
      · have hrem : n - acc₁.length = 1 := by omega
        have hdone : firstColorPrefixAux bs n (d + 1) acc₀ (acc₁ ++ [d]) = acc₁ ++ [d] := by
          rw [firstColorPrefixAux]
          have hlt0 : ¬ acc₀.length ≥ n := by omega
          have hge1 : (acc₁ ++ [d]).length ≥ n := by simp; omega
          simp only [hlt0, hge1, ↓reduceIte]
        rw [hrem, hdone]
        have htake1 : CtrlSteps
            (.ret (ibInStream envC vInInit0 d (bs.drop (d + 1)))
              (.takeRest 1 (listKont acc₁ κ)))
            (.ret (valOfNatList [d]) (listKont acc₁ κ)) :=
          Relation.ReflTransGen.single rfl
        exact htake1.trans (ctrlSteps_listKont_ret acc₁ [d] κ)
      · obtain ⟨r, hr⟩ : ∃ r, n - acc₁.length = r + 2 := ⟨n - acc₁.length - 2, by omega⟩
        rw [hr]
        have hdropHead : (bs.drop (d + 1)).head = bs.get (d + 1) := Stream'.head_drop bs (d + 1)
        have hdropTail : (bs.drop (d + 1)).tail = bs.drop (d + 2) := by
          rw [Stream'.tail_drop']
        have hsub : r + 1 = n - (acc₁ ++ [d]).length := by simp; omega
        have hacc1' : (acc₁ ++ [d]).length < n := by simp; omega
        have hm' : (n - acc₀.length) + (n - (acc₁ ++ [d]).length) = m := by simp; omega
        cases hbnext : bs.get (d + 1) == bs.head
        · have hne : bs.get (d + 1) = !bs.head := by
            cases h1' : bs.get (d + 1) <;> cases h2' : bs.head <;> simp [h1', h2'] at hbnext ⊢
          have hstep := ctrlSteps_ibIn_step_same bs.head envC vInInit0 d (bs.drop (d + 1)) r
            (listKont acc₁ κ) hlookB (hdropHead.trans hne)
          rw [hdropTail, ← listKont_append_singleton, hsub] at hstep
          have hrec := (ih (d + 1) acc₀ (acc₁ ++ [d]) h0 hacc1' hm').2 hne envC vInInit0 vRestart
            hlookR hlookB hRestart
          exact hstep.trans hrec
        · have heq : bs.get (d + 1) = bs.head := by simpa using hbnext
          have hstep := ctrlSteps_ibIn_step_switch bs.head envC vInInit0 vRestart d
            (bs.drop (d + 1)) r (listKont acc₁ κ) hlookR hlookB (hdropHead.trans heq)
          rw [hdropTail] at hstep
          let vInBase := CtrlVal.clos envC (.fst (.var 0))
          let vInNext := CtrlVal.clos envC ibInNextBody
          let vWrap := corecCWrappedNext envC vInBase vInNext vInInit0
          let vCur := CtrlVal.pair (.nat d) (.bstream (bs.drop (d + 1)))
          let envM := CtrlEnv.extend vCur (.extend vWrap (.extend vInBase .empty))
          let k1 : CtrlKont := .takeRest (r + 1) (.consArg2 (.nat d) (listKont acc₁ κ))
          let kDisj : CtrlKont := .caseSum envM (.var 0) (.corecM (.var 3) (.var 2) (.var 0)) k1
          let vRet := corecCRetVal envC vInBase vInNext vInInit0 vCur kDisj
          have hrst := hRestart
            (.pair (.pair (.nat (d + 1)) (.bstream (bs.drop (d + 2)))) vRet) (.inr kDisj)
          have hinit := ctrlSteps_ibOut_init bs.head vStart (d + 1) (bs.drop (d + 2)) vRet
            (.takeRest (n - acc₀.length) (listKont acc₀ κ))
          have hrec := (ih (d + 1) acc₀ (acc₁ ++ [d]) h0 hacc1' hm').1 heq vRet (by
            intro vStream k' c _ hcont
            have hth := ctrlSteps_corecC_throw_ret envC vInBase vInNext vInInit0 vCur
              vStream envM k1 k'
            have hcont' : CtrlSteps (.ret vStream k1) c := by
              rw [listKont_append_singleton, ← hsub] at hcont
              exact hcont
            exact hth.trans hcont')
          exact hstep.trans (hrst.trans (hinit.trans hrec))

/-- **Universal operational equivalence of Figure 1 (`infinite_bool`, `main.tex:1029-1055`)**:
for every Boolean stream `bs` and every observation length `n`, `take (infinite_bool bs) n`
evaluates under delimited control to `firstColorPrefix bs n`. -/
theorem infiniteBool_eval_take (bs : Stream' Bool) (n : ℕ) :
    CtrlEval (.take (infiniteBoolExpr bs) (.nat n)) (valOfNatList (firstColorPrefix bs n)) := by
  apply ctrlEval_of_steps
  let kStart : CtrlKont := .takeStream .empty (.nat n) .halt
  let vStart : CtrlVal := .cont kStart
  have hboot : CtrlSteps (.eval (.take (infiniteBoolExpr bs) (.nat n)) .empty .halt)
      (.ret (.nat n) (.takeCount (ibOutStream bs.head vStart 0 bs.tail vStart) .halt)) := by
    repeat first
      | exact Relation.ReflTransGen.refl
      | refine Relation.ReflTransGen.head rfl ?_
  cases n with
  | zero =>
    have hspec : firstColorPrefix bs 0 = [] := by
      unfold firstColorPrefix
      rw [firstColorPrefixAux]; simp
    rw [hspec]
    exact hboot.trans (Relation.ReflTransGen.single rfl)
  | succ m =>
    have htail_eq : bs.tail = bs.drop 1 := Stream'.tail_eq_drop bs
    have hmain := (infiniteBool_main_ind bs (m + 1) vStart .halt (2 * (m + 1)) 0 [] []
      (Nat.succ_pos m) (Nat.succ_pos m) (by simp only [List.length_nil, Nat.sub_zero]; omega)).1
      rfl vStart (by
        intro vStream k' c hne hcont
        have h1 : CtrlSteps (.ret vStream (.appArg vStart k'))
            (.ret (.nat (m + 1)) (.takeCount vStream .halt)) := by
          repeat first
            | exact Relation.ReflTransGen.refl
            | refine Relation.ReflTransGen.head rfl ?_
        have hcont' : CtrlSteps (.ret vStream (.takeRest (m + 1) .halt)) c := by
          simpa [listKont] using hcont
        have hne' : c ≠ .ret vStream (.takeRest (m + 1) .halt) := by
          simpa [listKont] using hne
        exact h1.trans (ctrlSteps_takeCount_of_takeRest hcont' hne'))
    have htr := ctrlSteps_takeCount_of_takeRest
      (by simpa [htail_eq, listKont, firstColorPrefix] using hmain)
      (fun h ↦ CtrlKont.noConfusion (CtrlConfig.ret.inj h).2)
    exact hboot.trans htr

/-- **Universal soundness of Figure 1 (`infinite_bool`, `main.tex:1029-1055, 1209-1216`)**:
for every Boolean stream `bs` and every `n : ℕ`, `take (infinite_bool bs) n` terminates and
outputs a strictly increasing, monochromatic, no-holes list of `n` indices into `bs`. -/
theorem infiniteBool_sound (bs : Stream' Bool) (n : ℕ) :
    ∃ L : List ℕ, ∃ b : Bool,
      CtrlEval (.take (infiniteBoolExpr bs) (.nat n)) (valOfNatList L) ∧
      L.length = n ∧
      (∀ i j, (hi : i < L.length) → (hj : j < L.length) → i < j → L[i] < L[j]) ∧
      (∀ x ∈ L, bs.get x = b) ∧
      (∀ (hn : 0 < L.length) (m : ℕ), m ≤ L[L.length - 1] → bs.get m = b → m ∈ L) := by
  rcases firstColorPrefix_spec bs n with ⟨hlen, hmono, b, hcol, hnoholes⟩
  exact ⟨firstColorPrefix bs n, b, infiniteBool_eval_take bs n, hlen, hmono, hcol, hnoholes⟩

end Papers.arxiv_2603_04006
