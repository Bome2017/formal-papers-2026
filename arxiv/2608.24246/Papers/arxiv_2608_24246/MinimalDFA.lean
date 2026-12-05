module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Da-Jung Cho, Szilárd Zsolt Fazekas, Max
   Wiedenhöft, "Deterministic Bandwidth of Finite Languages", arXiv:2608.24246,
   https://arxiv.org/abs/2608.24246, DOI: https://doi.org/10.4204/EPTCS.451.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24246.Defs
public import Cslib.Computability.Languages.MyhillNerode
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Powerset

/-! # Minimal Partial DFAs and Residual Languages

Theory of trim and minimal partial DFAs (without sink states) and left-quotient / residual
languages used throughout Section 5 (`main.tex:499-508, 670-699`) of `arXiv:2608.24246`.

## Main definitions

* `leftQuotient`: left-quotient $u^{-1} L = \{v \mid u v \in L\}$ (`main.tex:697`).
* `PartialDFA.IsTrim`: all states are reachable from the initial state and co-reachable to an
  accepting state (no sink state).
* `PartialDFA.IsMinimalPartialDFA`: trim partial DFA accepting `L` with pairwise distinct
  state residuals.
* `PartialDFAIso`: isomorphism of partial DFAs.
* `NonemptyResidual` and `minimalPartialDFA`: canonical minimal partial DFA of any nonempty
  language `L`, finite whenever `L` is finite.

## Main results

* `leftQuotient_eq_iff_nerodeCongruence`: connects `leftQuotient` to Cslib's
  `Language.NerodeCongruence`.
* `minimalPartialDFA_isMinimal` and `nonemptyResidual_finite`: existence and finiteness of the
  canonical minimal partial DFA for finite nonempty languages.
* `PartialDFA.IsMinimalPartialDFA.iso`: uniqueness of the minimal partial DFA up to isomorphism.
* `PartialDFA.IsMinimalPartialDFA.card_le_of_accepts_eq`: state-count minimality among all
  partial DFAs accepting `L`.
* `PartialDFA.IsMinimalPartialDFA.existsUnique_terminal`: unique sinkless final state `f`
  reachable from every state (`main.tex:507`).
-/

public section

namespace Papers.arxiv_2608_24246

/-! ## Left Quotients and Residuals -/

/-- Left-quotient (Brzozowski derivative / residual) $u^{-1} L = \{v \mid u v \in L\}$
(`main.tex:697`). -/
def leftQuotient {α : Type*} (L : Language α) (u : List α) : Language α :=
  {v | u ++ v ∈ L}

@[simp]
theorem mem_leftQuotient {α : Type*} (L : Language α) (u v : List α) :
    v ∈ leftQuotient L u ↔ u ++ v ∈ L := Iff.rfl

@[simp]
theorem leftQuotient_nil {α : Type*} (L : Language α) : leftQuotient L [] = L := by
  ext v
  simp

theorem leftQuotient_append {α : Type*} (L : Language α) (u v : List α) :
    leftQuotient L (u ++ v) = leftQuotient (leftQuotient L u) v := by
  ext w
  simp [List.append_assoc]

/-- Two words have equal left-quotients iff they are Nerode-equivalent in
`Cslib.Computability.Languages.MyhillNerode`. -/
theorem leftQuotient_eq_iff_nerodeCongruence {α : Type} (L : Language α) (u v : List α) :
    leftQuotient L u = leftQuotient L v ↔ (L.NerodeCongruence).r u v := by
  constructor
  · intro h z
    have hz : z ∈ leftQuotient L u ↔ z ∈ leftQuotient L v := by rw [h]
    exact hz
  · intro h
    ext z
    exact h z

/-- For any partial DFA `M`, if `M.eval u = some p`, then `M.acceptsFrom p = u⁻¹ L(M)`
(`main.tex:696-698`). -/
theorem PartialDFA.acceptsFrom_eq_leftQuotient {Q α : Type*} {M : PartialDFA Q α} {p : Q}
    {u : List α} (hu : M.eval u = some p) :
    M.acceptsFrom p = leftQuotient M.accepts u := by
  ext v
  exact M.mem_acceptsFrom_of_eval hu

/-- For any partial DFA `M`, if `M.evalFrom p x = some r`, then
`M.acceptsFrom r = x⁻¹ (M.acceptsFrom p)`. -/
theorem PartialDFA.acceptsFrom_eq_leftQuotient_of_evalFrom {Q α : Type*} {M : PartialDFA Q α}
    {p r : Q} {x : List α} (hx : M.evalFrom p x = some r) :
    M.acceptsFrom r = leftQuotient (M.acceptsFrom p) x := by
  ext v
  exact M.mem_acceptsFrom_of_evalFrom hx

/-! ## Trim and Minimal Partial DFAs, and Isomorphisms -/

namespace PartialDFA

variable {Q Q' α : Type*}

/-- A partial DFA is *trim* (has only useful states, no sink state) if every state is reachable
from `M.start` and co-reachable to `M.accept` (`main.tex:414, 507`). -/
def IsTrim (M : PartialDFA Q α) : Prop :=
  (∀ q : Q, ∃ u : List α, M.eval u = some q) ∧
  (∀ q : Q, (M.acceptsFrom q).Nonempty)

/-- Characterization of `PartialDFA.IsTrim`. -/
theorem isTrim_iff (M : PartialDFA Q α) :
    M.IsTrim ↔
      (∀ q : Q, ∃ u : List α, M.eval u = some q) ∧
      (∀ q : Q, (M.acceptsFrom q).Nonempty) := Iff.rfl

/-- A partial DFA `M` is the *minimal partial DFA* recognizing `L` if it accepts `L`, is trim
(no unreachable or dead/sink states), and distinct states have distinct residual languages
(`main.tex:503-508, 670-698`). -/
def IsMinimalPartialDFA (M : PartialDFA Q α) (L : Language α) : Prop :=
  M.accepts = L ∧ M.IsTrim ∧ Function.Injective M.acceptsFrom

/-- Characterization of `PartialDFA.IsMinimalPartialDFA`. -/
theorem isMinimalPartialDFA_iff (M : PartialDFA Q α) (L : Language α) :
    M.IsMinimalPartialDFA L ↔ M.accepts = L ∧ M.IsTrim ∧ Function.Injective M.acceptsFrom :=
  Iff.rfl

/-- An isomorphism between two partial DFAs over the same alphabet `α`. -/
structure Iso (M : PartialDFA Q α) (M' : PartialDFA Q' α) where
  /-- Bijection between state spaces. -/
  toEquiv : Q ≃ Q'
  /-- Preservation of the initial state. -/
  map_start : toEquiv M.start = M'.start
  /-- Equivariance of the partial transition function. -/
  map_step : ∀ q a, M'.step (toEquiv q) a = (M.step q a).map toEquiv
  /-- Preservation of accepting states. -/
  map_accept : ∀ q, toEquiv q ∈ M'.accept ↔ q ∈ M.accept

namespace Iso

/-- Equivariance of `evalFrom` under a partial DFA isomorphism. -/
theorem map_evalFrom {M : PartialDFA Q α} {M' : PartialDFA Q' α} (e : Iso M M')
    (q : Q) (w : List α) :
    M'.evalFrom (e.toEquiv q) w = (M.evalFrom q w).map e.toEquiv := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rw [evalFrom_cons, evalFrom_cons, e.map_step]
    cases h : M.step q a with
    | none => simp
    | some q₁ =>
      simp only [Option.map_some, Option.bind_some]
      exact ih q₁

/-- Equivariance of `eval` under a partial DFA isomorphism. -/
theorem map_eval {M : PartialDFA Q α} {M' : PartialDFA Q' α} (e : Iso M M') (w : List α) :
    M'.eval w = (M.eval w).map e.toEquiv := by
  rw [eval, ← e.map_start, e.map_evalFrom, eval]

/-- Residual languages are invariant under partial DFA isomorphisms. -/
theorem acceptsFrom_eq {M : PartialDFA Q α} {M' : PartialDFA Q' α} (e : Iso M M') (q : Q) :
    M'.acceptsFrom (e.toEquiv q) = M.acceptsFrom q := by
  ext w
  rw [mem_acceptsFrom, mem_acceptsFrom, e.map_evalFrom]
  constructor
  · rintro ⟨r', hr', hmap⟩
    cases h : M.evalFrom q w with
    | none => simp [h] at hmap
    | some r =>
      simp only [h, Option.map_some, Option.some.injEq] at hmap
      subst hmap
      exact ⟨r, (e.map_accept r).mp hr', rfl⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨e.toEquiv r, (e.map_accept r).mpr hr, by simp [h]⟩

/-- Accepted languages are invariant under partial DFA isomorphisms. -/
theorem accepts_eq {M : PartialDFA Q α} {M' : PartialDFA Q' α} (e : Iso M M') :
    M'.accepts = M.accepts := by
  rw [accepts_eq_acceptsFrom_start, accepts_eq_acceptsFrom_start, ← e.map_start,
    e.acceptsFrom_eq]

/-- Inverse of a partial DFA isomorphism. -/
def symm {M : PartialDFA Q α} {M' : PartialDFA Q' α} (e : Iso M M') : Iso M' M where
  toEquiv := e.toEquiv.symm
  map_start := by rw [← e.map_start, Equiv.symm_apply_apply]
  map_step q' a := by
    have h := e.map_step (e.toEquiv.symm q') a
    rw [Equiv.apply_symm_apply] at h
    rw [h, Option.map_map]
    have hid : (e.toEquiv.symm ∘ e.toEquiv) = id := by
      funext x
      exact e.toEquiv.symm_apply_apply x
    rw [hid, Option.map_id]
    rfl
  map_accept q' := by
    have h := e.map_accept (e.toEquiv.symm q')
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

end Iso

/-! ### Residual Transfer, Minimality, and Uniqueness -/

/-- If `M` is minimal for `L` and `A` accepts `L`, then every state `p` of `M` has a
corresponding state `p_A` of `A` with identical residual language (`main.tex:767`). -/
theorem IsMinimalPartialDFA.exists_same_residual {M : PartialDFA Q α} {A : PartialDFA Q' α}
    {L : Language α} (hM : M.IsMinimalPartialDFA L) (hA : A.accepts = L) (p : Q) :
    ∃ pA : Q', A.acceptsFrom pA = M.acceptsFrom p := by
  obtain ⟨hML, ⟨hreach, hcoreach⟩, -⟩ := hM
  obtain ⟨u, hu⟩ := hreach p
  obtain ⟨z, hz⟩ := hcoreach p
  have huz : u ++ z ∈ A.accepts := by
    rw [hA, ← hML, ← M.mem_acceptsFrom_of_eval hu]
    exact hz
  obtain ⟨pA, hpA⟩ := A.eval_ne_none_of_append_mem huz
  refine ⟨pA, ?_⟩
  rw [A.acceptsFrom_eq_leftQuotient hpA, M.acceptsFrom_eq_leftQuotient hu, hA, hML]

/-- Stepping from states with equal residuals along a word `x` defined in a minimal partial DFA
`M` is also defined in `A` and preserves residual equality (`main.tex:767-773`). -/
theorem IsMinimalPartialDFA.evalFrom_transfer {M : PartialDFA Q α} {A : PartialDFA Q' α}
    {L : Language α} (hM : M.IsMinimalPartialDFA L) {p : Q} {pA : Q'}
    (hres : A.acceptsFrom pA = M.acceptsFrom p) {x : List α} {r : Q}
    (hx : M.evalFrom p x = some r) :
    ∃ rA : Q', A.evalFrom pA x = some rA ∧ A.acceptsFrom rA = M.acceptsFrom r := by
  obtain ⟨z, hz⟩ := hM.2.1.2 r
  have hxz : x ++ z ∈ A.acceptsFrom pA := by
    rw [hres, ← M.mem_acceptsFrom_of_evalFrom hx]
    exact hz
  obtain ⟨f, -, hf⟩ := (A.mem_acceptsFrom pA (x ++ z)).mp hxz
  obtain ⟨rA, hrA, -⟩ := (A.evalFrom_append_eq_some_iff pA f x z).mp hf
  refine ⟨rA, hrA, ?_⟩
  rw [A.acceptsFrom_eq_leftQuotient_of_evalFrom hrA,
    M.acceptsFrom_eq_leftQuotient_of_evalFrom hx, hres]

/-- Any partial DFA accepting `L` has at least as many states as the minimal partial DFA `M`
(`main.tex:771`). -/
theorem IsMinimalPartialDFA.card_le_of_accepts_eq [Fintype Q] [Fintype Q']
    {M : PartialDFA Q α} {A : PartialDFA Q' α} {L : Language α}
    (hM : M.IsMinimalPartialDFA L) (hA : A.accepts = L) :
    Fintype.card Q ≤ Fintype.card Q' := by
  classical
  let φ : Q → Q' := fun p ↦ (hM.exists_same_residual hA p).choose
  have hφ : ∀ p, A.acceptsFrom (φ p) = M.acceptsFrom p :=
    fun p ↦ (hM.exists_same_residual hA p).choose_spec
  have hinj : Function.Injective φ := by
    intro p₁ p₂ heq
    apply hM.2.2
    rw [← hφ p₁, ← hφ p₂, heq]
  exact Fintype.card_le_of_injective φ hinj

/-- Uniqueness up to isomorphism: any two minimal partial DFAs recognizing the same language `L`
are isomorphic (`main.tex:505`). -/
theorem IsMinimalPartialDFA.iso {M : PartialDFA Q α} {M' : PartialDFA Q' α} {L : Language α}
    (hM : M.IsMinimalPartialDFA L) (hM' : M'.IsMinimalPartialDFA L) :
    Nonempty (Iso M M') := by
  classical
  let f : Q → Q' := fun p ↦ (hM.exists_same_residual hM'.1 p).choose
  have hf : ∀ p, M'.acceptsFrom (f p) = M.acceptsFrom p :=
    fun p ↦ (hM.exists_same_residual hM'.1 p).choose_spec
  let g : Q' → Q := fun p' ↦ (hM'.exists_same_residual hM.1 p').choose
  have hg : ∀ p', M.acceptsFrom (g p') = M'.acceptsFrom p' :=
    fun p' ↦ (hM'.exists_same_residual hM.1 p').choose_spec
  have hfg : ∀ p', f (g p') = p' := fun p' ↦ hM'.2.2 ((hf (g p')).trans (hg p'))
  have hgf : ∀ p, g (f p) = p := fun p ↦ hM.2.2 ((hg (f p)).trans (hf p))
  refine ⟨{
    toEquiv := ⟨f, g, hgf, hfg⟩
    map_start := hM'.2.2 (by
      change M'.acceptsFrom (f M.start) = M'.acceptsFrom M'.start
      rw [hf, ← accepts_eq_acceptsFrom_start, ← accepts_eq_acceptsFrom_start, hM.1, hM'.1])
    map_step := fun q a ↦ by
      cases hs : M.step q a with
      | some r =>
        have hstep1 : M.evalFrom q [a] = some r := by simpa using hs
        obtain ⟨r', hr', hres⟩ := hM.evalFrom_transfer (hf q) hstep1
        have hr'_step : M'.step (f q) a = some r' := by simpa using hr'
        have hr'_eq : r' = f r := hM'.2.2 (hres.trans (hf r).symm)
        simp [hr'_step, hr'_eq]
      | none =>
        cases hs' : M'.step (f q) a with
        | none => rfl
        | some r' =>
          have hstep1' : M'.evalFrom (f q) [a] = some r' := by simpa using hs'
          obtain ⟨r, hr, -⟩ := hM'.evalFrom_transfer (hf q).symm hstep1'
          have hr_step : M.step q a = some r := by simpa using hr
          simp [hs] at hr_step
    map_accept := fun q ↦ by
      change f q ∈ M'.accept ↔ q ∈ M.accept
      rw [← M'.nil_mem_acceptsFrom, ← M.nil_mem_acceptsFrom, hf q]
  }⟩

/-- Every minimal partial DFA recognizing a finite language is acyclic (`main.tex:507`). -/
theorem IsMinimalPartialDFA.acyclic {M : PartialDFA Q α} {L : Language α}
    (hM : M.IsMinimalPartialDFA L) (hfin : L.Finite) {p : Q} {w : List α} (hw : w ≠ []) :
    M.evalFrom p w ≠ some p := by
  intro hloop
  obtain ⟨u, hu⟩ := hM.2.1.1 p
  obtain ⟨z, hz⟩ := hM.2.1.2 p
  obtain ⟨r, hr_acc, hr_eval⟩ := (M.mem_acceptsFrom p z).mp hz
  have hpow : ∀ m : ℕ, M.evalFrom p (List.replicate m w).flatten = some p := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, evalFrom_append, hloop, Option.bind_some, ih]
  let pump : ℕ → List α := fun m ↦ u ++ (List.replicate m w).flatten ++ z
  have hpump_mem : ∀ m, pump m ∈ L := by
    intro m
    rw [← hM.1, mem_accepts]
    refine ⟨r, hr_acc, ?_⟩
    simp only [pump, eval_append, hu, Option.bind_some, hpow m, hr_eval]
  have hpump_inj : Function.Injective pump := by
    intro m₁ m₂ heq
    have hlen := congrArg List.length heq
    simp only [pump, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul] at hlen
    have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw
    nlinarith
  exact Set.infinite_range_of_injective hpump_inj (hfin.subset (Set.range_subset_iff.mpr hpump_mem))

/-- Unique terminal (sinkless) final state `f` of the minimal partial DFA of a finite nonempty
language, reachable from every state (`main.tex:507`). -/
theorem IsMinimalPartialDFA.existsUnique_terminal {M : PartialDFA Q α} {L : Language α}
    (hM : M.IsMinimalPartialDFA L) (hfin : L.Finite) :
    ∃! f : Q, (∀ a, M.step f a = none) ∧ f ∈ M.accept ∧
      ∀ q : Q, ∃ w : List α, M.evalFrom q w = some f := by
  have hL_ne : L.Nonempty := by
    rw [← hM.1, accepts_eq_acceptsFrom_start]
    exact hM.2.1.2 M.start
  have hlen_fin : (List.length '' L).Finite := hfin.image List.length
  have hlen_ne : (List.length '' L).Nonempty := hL_ne.image List.length
  obtain ⟨D, hD_mem, hD_max⟩ := hlen_fin.exists_maximal hlen_ne
  obtain ⟨w0, hw0_L, hw0_len⟩ := hD_mem
  have hw0_L' : w0 ∈ L := hw0_L
  have hw0_acc : w0 ∈ M.accepts := hM.1.symm ▸ hw0_L'
  obtain ⟨f, hf_acc, hf_eval⟩ := (M.mem_accepts w0).mp hw0_acc
  have hf_res : M.acceptsFrom f = (1 : Language α) := by
    ext v
    rw [M.mem_acceptsFrom_of_eval hf_eval, hM.1, Language.mem_one]
    constructor
    · intro hv
      by_contra hne
      have hlen_gt : D < (w0 ++ v).length := by
        rw [List.length_append, hw0_len]
        have := List.length_pos_iff.mpr hne
        omega
      have hle := hD_max ⟨w0 ++ v, hv, rfl⟩ (Nat.le_of_lt hlen_gt)
      omega
    · rintro rfl
      simpa using hw0_L'
  have hf_term : ∀ a, M.step f a = none := by
    intro a
    cases hs : M.step f a with
    | none => rfl
    | some r =>
      obtain ⟨z, hz⟩ := hM.2.1.2 r
      have hmem : a :: z ∈ M.acceptsFrom f := by
        have hstep1 : M.evalFrom f [a] = some r := by simpa using hs
        have := (M.mem_acceptsFrom_of_evalFrom hstep1).mp hz
        simpa using this
      rw [hf_res, Language.mem_one] at hmem
      exact absurd hmem (List.cons_ne_nil a z)
  have hf_reach : ∀ q : Q, ∃ w : List α, M.evalFrom q w = some f := by
    intro q
    obtain ⟨u, hu⟩ := hM.2.1.1 q
    have hq_fin : (M.acceptsFrom q).Finite := by
      have hinj : Function.Injective (fun z : List α ↦ u ++ z) :=
        fun _ _ h ↦ List.append_cancel_left h
      have hsub : (fun z ↦ u ++ z) '' (M.acceptsFrom q : Set (List α)) ⊆ (L : Set (List α)) := by
        rintro _ ⟨z, hz, rfl⟩
        have hz' : z ∈ M.acceptsFrom q := hz
        have hmem : u ++ z ∈ M.accepts := (M.mem_acceptsFrom_of_eval hu).mp hz'
        exact hM.1 ▸ hmem
      exact (hfin.subset hsub).of_finite_image (Set.injOn_of_injective hinj)
    have hq_ne : (M.acceptsFrom q).Nonempty := hM.2.1.2 q
    obtain ⟨m, ⟨w, hw_q, hw_len⟩, hm_max⟩ :=
      (hq_fin.image List.length).exists_maximal (hq_ne.image List.length)
    have hw_q' : w ∈ M.acceptsFrom q := hw_q
    obtain ⟨r, -, hr_eval⟩ := (M.mem_acceptsFrom q w).mp hw_q'
    have hr_res : M.acceptsFrom r = (1 : Language α) := by
      ext z
      rw [M.mem_acceptsFrom_of_evalFrom hr_eval, Language.mem_one]
      constructor
      · intro hz
        by_contra hne
        have hlen_gt : m < (w ++ z).length := by
          rw [List.length_append, hw_len]
          have := List.length_pos_iff.mpr hne
          omega
        have hle := hm_max ⟨w ++ z, hz, rfl⟩ (Nat.le_of_lt hlen_gt)
        omega
      · rintro rfl
        simpa using hw_q'
    have hrf : r = f := hM.2.2 (hr_res.trans hf_res.symm)
    exact ⟨w, hrf ▸ hr_eval⟩
  refine ⟨f, ⟨hf_term, hf_acc, hf_reach⟩, ?_⟩
  rintro f' ⟨hf'_term, -, -⟩
  have hf'_res : M.acceptsFrom f' = (1 : Language α) := by
    ext v
    rw [Language.mem_one]
    constructor
    · intro hv
      cases v with
      | nil => rfl
      | cons a v =>
        obtain ⟨r, -, hr⟩ := (M.mem_acceptsFrom f' (a :: v)).mp hv
        simp [evalFrom_cons, hf'_term a] at hr
    · rintro rfl
      obtain ⟨z, hz⟩ := hM.2.1.2 f'
      cases z with
      | nil => exact hz
      | cons a z =>
        obtain ⟨r, -, hr⟩ := (M.mem_acceptsFrom f' (a :: z)).mp hz
        simp [evalFrom_cons, hf'_term a] at hr
  exact hM.2.2 (hf'_res.trans hf_res.symm)

end PartialDFA

/-! ## Canonical Minimal Partial DFA Construction -/

/-- The type of nonempty left-quotients (residuals) of a language `L`. -/
@[expose]
def NonemptyResidual {α : Type*} (L : Language α) : Type _ :=
  {R : Language α // ∃ u : List α, R = leftQuotient L u ∧ R.Nonempty}

/-- For a finite language `L`, the set of all nonempty residuals of `L` is finite
(without requiring the alphabet `α` to be finite). -/
theorem nonemptyResidual_finite {α : Type*} {L : Language α} (hfin : L.Finite) :
    Finite (NonemptyResidual L) := by
  let suffixesOf (w : List α) : Set (List α) :=
    (fun i : ℕ ↦ w.drop i) '' Set.Iic w.length
  have hsuf_fin : ∀ w : List α, (suffixesOf w).Finite :=
    fun w ↦ (Set.finite_Iic w.length).image _
  let allSuf : Set (List α) := ⋃ w ∈ (L : Set (List α)), suffixesOf w
  have hall_fin : allSuf.Finite := hfin.biUnion fun w _ ↦ hsuf_fin w
  have hsub : ∀ R : NonemptyResidual L, Set.Subset R.val allSuf := by
    rintro ⟨R, u, rfl, -⟩
    intro v hv
    have huv : u ++ v ∈ (L : Set (List α)) := hv
    refine Set.mem_biUnion huv ?_
    refine ⟨u.length, by simp, ?_⟩
    simp
  let emb : NonemptyResidual L → {S : Set (List α) // S ⊆ allSuf} :=
    fun R ↦ ⟨R.val, hsub R⟩
  have hemb_inj : Function.Injective emb := by
    intro R₁ R₂ heq
    have hval : (emb R₁).val = (emb R₂).val := congrArg Subtype.val heq
    exact Subtype.ext hval
  have hpow_fin : Finite {S : Set (List α) // S ⊆ allSuf} := hall_fin.finite_subsets.to_subtype
  exact Finite.of_injective emb hemb_inj

/-- Canonical minimal partial DFA for any nonempty language `L` (`main.tex:503-508`). -/
noncomputable def minimalPartialDFA {α : Type*} (L : Language α) (hne : L.Nonempty) :
    PartialDFA (NonemptyResidual L) α where
  start := ⟨L, [], (leftQuotient_nil L).symm, hne⟩
  accept := {R | [] ∈ R.val}
  step R a :=
    let := Classical.dec (leftQuotient R.val [a]).Nonempty
    if h : (leftQuotient R.val [a]).Nonempty then
      some ⟨leftQuotient R.val [a], by
        obtain ⟨u, hu, -⟩ := R.property
        exact ⟨u ++ [a], by rw [leftQuotient_append, ← hu], h⟩⟩
    else none

private theorem minimalPartialDFA_evalFrom_iff {α : Type*} (L : Language α) (hne : L.Nonempty)
    (R R' : NonemptyResidual L) (u : List α) :
    (minimalPartialDFA L hne).evalFrom R u = some R' ↔ R'.val = leftQuotient R.val u := by
  classical
  induction u generalizing R with
  | nil =>
    simp only [PartialDFA.evalFrom_nil, Option.some.injEq, leftQuotient_nil]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext h.symm⟩
  | cons a u ih =>
    rw [PartialDFA.evalFrom_cons]
    have hcons : a :: u = [a] ++ u := rfl
    rw [hcons, leftQuotient_append]
    dsimp only [minimalPartialDFA]
    split_ifs with h
    · exact ih ⟨leftQuotient R.val [a], _⟩
    · simp only [Option.bind_none, reduceCtorEq, false_iff]
      intro heq
      obtain ⟨-, -, hR'ne⟩ := R'.property
      rw [heq] at hR'ne
      obtain ⟨v, hv⟩ := hR'ne
      exact h ⟨u ++ v, hv⟩

/-- The residual language of state `R` in `minimalPartialDFA L hne` is `R.val`. -/
@[simp]
theorem minimalPartialDFA_acceptsFrom {α : Type*} (L : Language α) (hne : L.Nonempty)
    (R : NonemptyResidual L) :
    (minimalPartialDFA L hne).acceptsFrom R = R.val := by
  ext w
  rw [PartialDFA.mem_acceptsFrom]
  constructor
  · rintro ⟨R', hR'_acc, hR'_eval⟩
    rw [minimalPartialDFA_evalFrom_iff] at hR'_eval
    have hnil : [] ∈ R'.val := hR'_acc
    rw [hR'_eval, mem_leftQuotient, List.append_nil] at hnil
    exact hnil
  · intro hw
    have hnil : [] ∈ leftQuotient R.val w := by
      rw [mem_leftQuotient, List.append_nil]
      exact hw
    have hne' : (leftQuotient R.val w).Nonempty := ⟨[], hnil⟩
    obtain ⟨u, hu, -⟩ := R.property
    let R' : NonemptyResidual L :=
      ⟨leftQuotient R.val w, u ++ w, by rw [leftQuotient_append, ← hu], hne'⟩
    refine ⟨R', hnil, (minimalPartialDFA_evalFrom_iff L hne R R' w).mpr rfl⟩

/-- `minimalPartialDFA L hne` is a minimal partial DFA recognizing `L`. -/
theorem minimalPartialDFA_isMinimal {α : Type*} (L : Language α) (hne : L.Nonempty) :
    (minimalPartialDFA L hne).IsMinimalPartialDFA L := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [PartialDFA.accepts_eq_acceptsFrom_start, minimalPartialDFA_acceptsFrom]
    rfl
  · intro R
    obtain ⟨u, hu, -⟩ := R.property
    exact ⟨u, (minimalPartialDFA_evalFrom_iff L hne _ R u).mpr hu⟩
  · intro R
    rw [minimalPartialDFA_acceptsFrom]
    exact R.property.choose_spec.2
  · intro R₁ R₂ heq
    rw [minimalPartialDFA_acceptsFrom, minimalPartialDFA_acceptsFrom] at heq
    exact Subtype.ext heq

end Papers.arxiv_2608_24246
