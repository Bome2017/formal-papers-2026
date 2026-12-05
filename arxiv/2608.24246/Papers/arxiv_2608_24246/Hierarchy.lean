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
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-! # The Infinite Hierarchy of $k$-Bandwidth DFAs

Formalization of Section 3 (*The Hierarchy of $k$-Bandwidth DFAs*, `main.tex:185-395`) and the
answers to Questions 1 and 3 (`main.tex:156-158, 178-180`) of `arXiv:2608.24246`.

## Main definitions

* `palindromeWord`: the word $a^i b^{k^2} a^i$ over two letters `a, b : Σ`.
* `palindromeLang`: the finite witness language $L_{f, k} = \{a^i b^{k^2} a^i \mid i \in [k]\}$
  (`main.tex:201`).
* `palindromeDFA`: explicit $k$-BW-DFA with $1 + k + k(k^2 + k)$ states accepting $L_{f, k}$
  (`main.tex:204`, Figure 1).

## Main results

* `finiteDFABandwidthClass_ssubset`: Proposition 2 (`proposition:dfa-bandwidth-finite-hierarchy`,
  `main.tex:196-198`) — $\mathcal{L}_{f, k - 1} \subsetneq \mathcal{L}_{f, k}$ for all $k \ge 2$,
  even over a binary alphabet.
* `dfaBandwidthClass_ssubset`: Corollary (`main.tex:190-192`) —
  $\mathcal{L}_{d, k - 1} \subsetneq \mathcal{L}_{d, k}$ for all $k \ge 2$, even over a binary
  alphabet (derived directly from Proposition 2 without external axioms).
* `no_uniform_finite_dfa_bandwidth`: negative answer to Question 1 (`main.tex:156-160`).
* `exists_finite_language_dfaBandwidth_eq`: affirmative answer to Question 3 (`main.tex:178-180`).
-/

public section

namespace Papers.arxiv_2608_24246

/-! ## Witness Palindrome Language $L_{f, k}$ -/

/-- The word $a^i b^{k^2} a^i$ used in Proposition 2 (`main.tex:201`). -/
@[expose]
def palindromeWord {α : Type*} (a b : α) (k i : ℕ) : List α :=
  List.replicate i a ++ List.replicate (k * k) b ++ List.replicate i a

/-- The finite witness language $L_{f, k} = \{a^i b^{k^2} a^i \mid 1 \le i \le k\}$
(`main.tex:201`). -/
def palindromeLang {α : Type*} (a b : α) (k : ℕ) : Language α :=
  {w | ∃ i, 1 ≤ i ∧ i ≤ k ∧ w = palindromeWord a b k i}

theorem mem_palindromeLang_iff {α : Type*} {a b : α} {k : ℕ} {w : List α} :
    w ∈ palindromeLang a b k ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ w = palindromeWord a b k i := Iff.rfl

/-- $L_{f, k}$ is finite for every $k$. -/
theorem palindromeLang_finite {α : Type*} (a b : α) (k : ℕ) :
    (palindromeLang a b k).Finite := by
  have hsub : ∀ w, w ∈ palindromeLang a b k → w ∈ palindromeWord a b k '' Set.Icc 1 k := by
    intro w hw
    obtain ⟨i, h1, hk, rfl⟩ := hw
    exact ⟨i, ⟨h1, hk⟩, rfl⟩
  exact ((Set.finite_Icc 1 k).image (palindromeWord a b k)).subset hsub

/-- Uniqueness of parameters in a word of the form $a^i b^m a^{i'}$ when $a \ne b$ and $m \ge 1$. -/
private theorem replicate_aba_inj {α : Type*} {a b : α} (hab : a ≠ b)
    {i m i' j m' j' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (heq : List.replicate i a ++ List.replicate m b ++ List.replicate i' a =
      List.replicate j a ++ List.replicate m' b ++ List.replicate j' a) :
    i = j ∧ m = m' ∧ i' = j' := by
  have hpref : ∀ {x y : ℕ} {u v : List α},
      (u.head? ≠ some a) → (v.head? ≠ some a) →
      List.replicate x a ++ u = List.replicate y a ++ v → x = y ∧ u = v := by
    intro x
    induction x with
    | zero =>
      intro y u v hu _ h
      cases y with
      | zero => simpa using h
      | succ y =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
        exact absurd (by simp [h]) hu
    | succ x ih =>
      intro y u v hu hv h
      cases y with
      | zero =>
        simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] at h
        exact absurd (by simp [← h]) hv
      | succ y =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
        obtain ⟨hxy, huv⟩ := ih hu hv h.2
        exact ⟨congrArg Nat.succ hxy, huv⟩
  have hhead_b : ∀ {r s : ℕ}, 0 < r →
      (List.replicate r b ++ List.replicate s a).head? ≠ some a := by
    intro r s hr
    cases r with
    | zero => omega
    | succ r =>
      simp only [List.replicate_succ, List.cons_append, List.head?_cons]
      exact fun h ↦ hab (Option.some.inj h).symm
  simp only [List.append_assoc] at heq
  obtain ⟨hij, hrest⟩ := hpref (hhead_b hm) (hhead_b hm') heq
  have hpref_b : ∀ {x y : ℕ} {u v : List α},
      (u.head? ≠ some b) → (v.head? ≠ some b) →
      List.replicate x b ++ u = List.replicate y b ++ v → x = y ∧ u = v := by
    intro x
    induction x with
    | zero =>
      intro y u v hu _ h
      cases y with
      | zero => simpa using h
      | succ y =>
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
        exact absurd (by simp [h]) hu
    | succ x ih =>
      intro y u v hu hv h
      cases y with
      | zero =>
        simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] at h
        exact absurd (by simp [← h]) hv
      | succ y =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
        obtain ⟨hxy, huv⟩ := ih hu hv h.2
        exact ⟨congrArg Nat.succ hxy, huv⟩
  have hhead_a : ∀ {s : ℕ}, (List.replicate s a).head? ≠ some b := by
    intro s
    cases s with
    | zero => simp
    | succ s =>
      simp only [List.replicate_succ, List.head?_cons]
      exact fun h ↦ hab (Option.some.inj h)
  obtain ⟨hmm', htail⟩ := hpref_b hhead_a hhead_a hrest
  have hi'j' : i' = j' := by
    have hlen := congrArg List.length htail
    simpa using hlen
  exact ⟨hij, hmm', hi'j'⟩

/-! ## Upper Bound: Explicit $k$-BW-DFA for $L_{f, k}$ -/

/-- State count $1 + k + k(k^2 + k)$ of the explicit $k$-BW-DFA for $L_{f, k}$
(`main.tex:204`). -/
@[expose]
def palindromeNumStates (k : ℕ) : ℕ :=
  1 + k + k * (k * k + k)

/-- Explicit $k$-BW-DFA accepting $L_{f, k}$ (`main.tex:204`, Figure 1).
State `0` is the initial state, states `1 .. k` read the prefix $a^i$, and for each
$i \in \{1, \dots, k\}$ and $1 \le t \le k^2 + i$, state $i + t k$ lies on the $i$-th parallel
lane advancing by stride $k$. -/
def palindromeDFA {α : Type*} [DecidableEq α] (a b : α) (k : ℕ) (hk : 2 ≤ k) :
    PartialDFA (Fin (palindromeNumStates k)) α where
  start := ⟨0, by unfold palindromeNumStates; omega⟩
  accept := {s | ∃ i, 1 ≤ i ∧ i ≤ k ∧ s.val = i + (k * k + i) * k}
  step s c :=
    if hs0 : s.val = 0 then
      if c = a then some ⟨1, by unfold palindromeNumStates; nlinarith⟩ else none
    else if hsk : s.val ≤ k then
      if c = a then
        if hlt : s.val < k then
          some ⟨s.val + 1, by unfold palindromeNumStates; nlinarith⟩
        else none
      else if c = b then
        some ⟨s.val + k, by unfold palindromeNumStates; nlinarith⟩
      else none
    else
      let i := (s.val - 1) % k + 1
      let t := (s.val - 1) / k
      if htb : t < k * k then
        if c = b then
          some ⟨s.val + k, by
            unfold palindromeNumStates
            have hmod : (s.val - 1) % k < k := Nat.mod_lt _ (by omega)
            have hdiv := Nat.div_add_mod (s.val - 1) k
            have hsub : s.val = (s.val - 1) + 1 := by omega
            have ht_le : (s.val - 1) / k + 1 ≤ k * k := by omega
            nlinarith⟩
        else none
      else if hta : t < k * k + i then
        if c = a then
          some ⟨s.val + k, by
            unfold palindromeNumStates
            have hmod : (s.val - 1) % k < k := Nat.mod_lt _ (by omega)
            have hdiv := Nat.div_add_mod (s.val - 1) k
            have hsub : s.val = (s.val - 1) + 1 := by omega
            have ht_le : (s.val - 1) / k + 1 ≤ k * k + k := by omega
            nlinarith⟩
        else none
      else none

/-- Every transition of `palindromeDFA` has circular distance `1` or `k`, establishing
bandwidth `k`. -/
theorem palindromeDFA_hasBandwidth {α : Type*} [DecidableEq α] (a b : α) (k : ℕ) (hk : 2 ≤ k) :
    (palindromeDFA a b k hk).HasBandwidth k := by
  refine (PartialDFA.hasBandwidth_iff _ k).mpr
    ⟨by omega, palindromeNumStates k, Equiv.refl _, ?_⟩
  intro q₁ c q₂ hstep
  have h1 : ∀ {u v : Fin (palindromeNumStates k)},
      v.val = u.val + 1 →
      0 < circularDist (palindromeNumStates k) u.val v.val ∧
        circularDist (palindromeNumStates k) u.val v.val ≤ k := by
    intro u v huv
    rw [circularDist_eq_sub (by omega) v.isLt]
    omega
  have hk_step : ∀ {u v : Fin (palindromeNumStates k)},
      v.val = u.val + k →
      0 < circularDist (palindromeNumStates k) u.val v.val ∧
        circularDist (palindromeNumStates k) u.val v.val ≤ k := by
    intro u v huv
    rw [circularDist_eq_sub (by omega) v.isLt]
    omega
  dsimp only [palindromeDFA] at hstep
  split_ifs at hstep
  all_goals cases hstep
  · exact h1 (by simp; omega)
  · exact h1 rfl
  · exact hk_step rfl
  · exact hk_step rfl
  · exact hk_step rfl

private lemma lane_div_mod {k i t : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (i + t * k - 1) % k + 1 = i ∧ (i + t * k - 1) / k = t := by
  have hk : 0 < k := by omega
  have hsub : i + t * k - 1 = (i - 1) + k * t := by rw [Nat.mul_comm]; omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (by omega)]
  omega

private lemma palindromeDFA_step_zero_a {α : Type*} [DecidableEq α] {a b : α} {k : ℕ}
    (hk : 2 ≤ k) :
    (palindromeDFA a b k hk).step ⟨0, by unfold palindromeNumStates; omega⟩ a =
      some ⟨1, by unfold palindromeNumStates; nlinarith⟩ := by
  simp [palindromeDFA]

private lemma palindromeDFA_step_prefix_a {α : Type*} [DecidableEq α] {a b : α} {k i : ℕ}
    (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i < k)
    (hiN : i < palindromeNumStates k) :
    (palindromeDFA a b k hk).step ⟨i, hiN⟩ a =
      some ⟨i + 1, by unfold palindromeNumStates; nlinarith⟩ := by
  have h0 : i ≠ 0 := by omega
  have hle : i ≤ k := by omega
  simp [palindromeDFA, h0, hle, hik]

private lemma palindromeDFA_step_prefix_b {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {k i : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hiN : i < palindromeNumStates k) :
    (palindromeDFA a b k hk).step ⟨i, hiN⟩ b =
      some ⟨i + k, by unfold palindromeNumStates; nlinarith⟩ := by
  have h0 : i ≠ 0 := by omega
  simp [palindromeDFA, h0, hik, hab.symm]

private lemma palindromeDFA_step_lane_b {α : Type*} [DecidableEq α] {a b : α}
    {k i t : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) (ht1 : 1 ≤ t) (htb : t < k * k)
    (hN : i + t * k < palindromeNumStates k) :
    (palindromeDFA a b k hk).step ⟨i + t * k, hN⟩ b =
      some ⟨i + (t + 1) * k, by unfold palindromeNumStates; nlinarith⟩ := by
  have h0 : i + t * k ≠ 0 := by nlinarith
  have hgt : ¬ i + t * k ≤ k := by nlinarith
  obtain ⟨_, hdiv⟩ := lane_div_mod hi1 hik (t := t)
  simp only [palindromeDFA, h0, hgt, ↓reduceDIte, hdiv, htb, ↓reduceIte]
  congr 1
  ext
  simp [Nat.add_mul, Nat.add_assoc]

private lemma palindromeDFA_step_lane_a {α : Type*} [DecidableEq α] {a b : α}
    {k i t : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) (ht1 : k * k ≤ t) (hta : t < k * k + i)
    (hN : i + t * k < palindromeNumStates k) :
    (palindromeDFA a b k hk).step ⟨i + t * k, hN⟩ a =
      some ⟨i + (t + 1) * k, by unfold palindromeNumStates; nlinarith⟩ := by
  have h0 : i + t * k ≠ 0 := by nlinarith
  have hgt : ¬ i + t * k ≤ k := by nlinarith
  obtain ⟨hmod, hdiv⟩ := lane_div_mod hi1 hik (t := t)
  have hnotb : ¬ t < k * k := by omega
  simp only [palindromeDFA, h0, hgt, ↓reduceDIte, hdiv, hmod, hnotb, hta, ↓reduceIte]
  congr 1
  ext
  simp [Nat.add_mul, Nat.add_assoc]

private lemma palindromeDFA_eval_replicate_a {α : Type*} [DecidableEq α] {a b : α} {k : ℕ}
    (hk : 2 ≤ k) :
    ∀ i, 1 ≤ i → ∀ (hik : i ≤ k),
      (palindromeDFA a b k hk).eval (List.replicate i a) =
        some ⟨i, by unfold palindromeNumStates; nlinarith⟩ := by
  intro i hi1 hik
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero =>
      rw [List.replicate_one, PartialDFA.eval_singleton]
      exact palindromeDFA_step_zero_a (a := a) (b := b) hk
    | succ i =>
      have hrep : List.replicate (i + 1 + 1) a = List.replicate (i + 1) a ++ [a] :=
        List.replicate_succ'
      rw [hrep, PartialDFA.eval_append, ih (by omega) (by omega), Option.bind_some,
        PartialDFA.evalFrom_singleton]
      exact palindromeDFA_step_prefix_a (a := a) (b := b) hk (by omega) (by omega) _

private lemma palindromeDFA_evalFrom_lane_b {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {k i : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∀ t (ht : t ≤ k * k),
      (palindromeDFA a b k hk).evalFrom ⟨i, by unfold palindromeNumStates; nlinarith⟩
        (List.replicate t b) =
        some ⟨i + t * k, by unfold palindromeNumStates; nlinarith⟩ := by
  intro t ht
  induction t with
  | zero =>
    rw [List.replicate_zero, PartialDFA.evalFrom_nil]
    congr 1
    ext
    simp
  | succ t ih =>
    rw [List.replicate_succ', PartialDFA.evalFrom_append, ih (by omega), Option.bind_some,
      PartialDFA.evalFrom_singleton]
    cases t with
    | zero =>
      have hst : (⟨i + 0 * k, by unfold palindromeNumStates; nlinarith⟩ :
          Fin (palindromeNumStates k)) =
          ⟨i, by unfold palindromeNumStates; nlinarith⟩ := Fin.ext (by simp)
      rw [hst, palindromeDFA_step_prefix_b hab hk hi1 hik _]
      congr 1
      ext
      simp
    | succ t =>
      exact palindromeDFA_step_lane_b hk hi1 hik (by omega) (by omega) _

private lemma palindromeDFA_evalFrom_lane_a {α : Type*} [DecidableEq α] {a b : α}
    {k i : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∀ r (hr : r ≤ i),
      (palindromeDFA a b k hk).evalFrom
        ⟨i + (k * k) * k, by unfold palindromeNumStates; nlinarith⟩
        (List.replicate r a) =
        some ⟨i + (k * k + r) * k, by unfold palindromeNumStates; nlinarith⟩ := by
  intro r hr
  induction r with
  | zero =>
    rw [List.replicate_zero, PartialDFA.evalFrom_nil]
    rfl
  | succ r ih =>
    rw [List.replicate_succ', PartialDFA.evalFrom_append, ih (by omega), Option.bind_some,
      PartialDFA.evalFrom_singleton]
    have hstep := palindromeDFA_step_lane_a (a := a) (b := b) hk hi1 hik (t := k * k + r)
      (by omega) (by omega) (by unfold palindromeNumStates; nlinarith)
    rw [hstep]
    rfl

private lemma palindromeDFA_accepts_tail_a {α : Type*} [DecidableEq α] {a b : α}
    {k i : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∀ d r (hr : r + d = i) (w : List α),
      w ∈ (palindromeDFA a b k hk).acceptsFrom
        ⟨i + (k * k + r) * k, by unfold palindromeNumStates; nlinarith⟩ →
      w = List.replicate d a := by
  intro d
  induction d with
  | zero =>
    intro r hr w hw
    have hri : r = i := by omega
    subst r
    cases w with
    | nil => rfl
    | cons c w =>
      obtain ⟨f, -, hf⟩ := (PartialDFA.mem_acceptsFrom _ _ _).mp hw
      simp only [PartialDFA.evalFrom_cons] at hf
      have h0 : i + (k * k + i) * k ≠ 0 := by nlinarith
      have hgt : ¬ i + (k * k + i) * k ≤ k := by nlinarith
      obtain ⟨hmod, hdiv⟩ := lane_div_mod hi1 hik (t := k * k + i)
      have hnotb : ¬ k * k + i < k * k := by omega
      have hnota : ¬ k * k + i < k * k + i := by omega
      have hnone : (palindromeDFA a b k hk).step
          ⟨i + (k * k + i) * k, by unfold palindromeNumStates; nlinarith⟩ c = none := by
        simp only [palindromeDFA, h0, hgt, ↓reduceDIte, hdiv, hmod, hnotb, hnota]
      rw [hnone] at hf
      simp at hf
  | succ d ih =>
    intro r hr w hw
    cases w with
    | nil =>
      rw [PartialDFA.nil_mem_acceptsFrom] at hw
      obtain ⟨j, hj1, hjk, heq⟩ := hw
      dsimp only at heq
      have hmod_l := (lane_div_mod hi1 hik (t := k * k + r)).1
      have hdiv_l := (lane_div_mod hi1 hik (t := k * k + r)).2
      have hmod_r := (lane_div_mod hj1 hjk (t := k * k + j)).1
      have hdiv_r := (lane_div_mod hj1 hjk (t := k * k + j)).2
      rw [heq] at hmod_l hdiv_l
      omega
    | cons c w =>
      obtain ⟨f, hf_acc, hf⟩ := (PartialDFA.mem_acceptsFrom _ _ _).mp hw
      simp only [PartialDFA.evalFrom_cons] at hf
      have h0 : i + (k * k + r) * k ≠ 0 := by nlinarith
      have hgt : ¬ i + (k * k + r) * k ≤ k := by nlinarith
      obtain ⟨hmod, hdiv⟩ := lane_div_mod hi1 hik (t := k * k + r)
      have hnotb : ¬ k * k + r < k * k := by omega
      have hta : k * k + r < k * k + i := by omega
      by_cases hca : c = a
      · subst c
        have hstep := palindromeDFA_step_lane_a (a := a) (b := b) hk hi1 hik (t := k * k + r)
          (by omega) hta (by unfold palindromeNumStates; nlinarith)
        rw [hstep, Option.bind_some] at hf
        have hw' : w = List.replicate d a :=
          ih (r + 1) (by omega) w ((PartialDFA.mem_acceptsFrom _ _ _).mpr ⟨f, hf_acc, hf⟩)
        simp [hw', List.replicate_succ]
      · have hnone : (palindromeDFA a b k hk).step
            ⟨i + (k * k + r) * k, by unfold palindromeNumStates; nlinarith⟩ c = none := by
          simp only [palindromeDFA, h0, hgt, ↓reduceDIte, hdiv, hmod, hnotb, hta, hca, ↓reduceIte]
        rw [hnone] at hf
        simp at hf

private lemma palindromeDFA_accepts_lane_b {α : Type*} [DecidableEq α] {a b : α}
    {k i : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    ∀ d t, 1 ≤ t → ∀ (htd : t + d = k * k) (w : List α),
      w ∈ (palindromeDFA a b k hk).acceptsFrom
        ⟨i + t * k, by unfold palindromeNumStates; nlinarith⟩ →
      w = List.replicate d b ++ List.replicate i a := by
  intro d
  induction d with
  | zero =>
    intro t ht1 htd w hw
    have hteq : t = k * k := by omega
    subst t
    have hst : (⟨i + (k * k) * k, by unfold palindromeNumStates; nlinarith⟩ :
        Fin (palindromeNumStates k)) =
        ⟨i + (k * k + 0) * k, by unfold palindromeNumStates; nlinarith⟩ := Fin.ext (by simp)
    rw [hst] at hw
    simpa using palindromeDFA_accepts_tail_a hk hi1 hik i 0 (by omega) w hw
  | succ d ih =>
    intro t ht1 htd w hw
    cases w with
    | nil =>
      rw [PartialDFA.nil_mem_acceptsFrom] at hw
      obtain ⟨j, hj1, hjk, heq⟩ := hw
      dsimp only at heq
      have hdiv_l := (lane_div_mod hi1 hik (t := t)).2
      have hdiv_r := (lane_div_mod hj1 hjk (t := k * k + j)).2
      rw [heq] at hdiv_l
      omega
    | cons c w =>
      obtain ⟨f, hf_acc, hf⟩ := (PartialDFA.mem_acceptsFrom _ _ _).mp hw
      simp only [PartialDFA.evalFrom_cons] at hf
      have h0 : i + t * k ≠ 0 := by nlinarith
      have hgt : ¬ i + t * k ≤ k := by nlinarith
      obtain ⟨_, hdiv⟩ := lane_div_mod hi1 hik (t := t)
      have htb : t < k * k := by omega
      by_cases hcb : c = b
      · subst c
        have hstep := palindromeDFA_step_lane_b (a := a) (b := b) hk hi1 hik ht1 htb
          (by unfold palindromeNumStates; nlinarith)
        rw [hstep, Option.bind_some] at hf
        have hw' := ih (t + 1) (by omega) (by omega) w
          ((PartialDFA.mem_acceptsFrom _ _ _).mpr ⟨f, hf_acc, hf⟩)
        rw [hw', List.replicate_succ, List.cons_append]
      · have hnone : (palindromeDFA a b k hk).step
            ⟨i + t * k, by unfold palindromeNumStates; nlinarith⟩ c = none := by
          simp only [palindromeDFA, h0, hgt, ↓reduceDIte, hdiv, htb, hcb, ↓reduceIte]
        rw [hnone] at hf
        simp at hf

private lemma palindromeDFA_accepts_prefix {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {k : ℕ} (hk : 2 ≤ k) :
    ∀ d i, 1 ≤ i → ∀ (hid : i + d = k) (w : List α),
      w ∈ (palindromeDFA a b k hk).acceptsFrom
        ⟨i, by unfold palindromeNumStates; nlinarith⟩ →
      ∃ j, i ≤ j ∧ j ≤ k ∧
        w = List.replicate (j - i) a ++ List.replicate (k * k) b ++ List.replicate j a := by
  intro d
  induction d with
  | zero =>
    intro i hi1 hid w hw
    have hik : i = k := by omega
    subst i
    cases w with
    | nil =>
      rw [PartialDFA.nil_mem_acceptsFrom] at hw
      obtain ⟨j, hj1, hjk, heq⟩ := hw
      dsimp only at heq
      nlinarith
    | cons c w =>
      obtain ⟨f, hf_acc, hf⟩ := (PartialDFA.mem_acceptsFrom _ _ _).mp hw
      simp only [PartialDFA.evalFrom_cons] at hf
      by_cases hcb : c = b
      · subst c
        have hstep := palindromeDFA_step_prefix_b hab hk (i := k) (by omega) le_rfl
          (by unfold palindromeNumStates; nlinarith)
        rw [hstep, Option.bind_some] at hf
        have hkk1 : 1 ≤ k * k := by nlinarith
        have hst : (⟨k + k, by unfold palindromeNumStates; nlinarith⟩ :
            Fin (palindromeNumStates k)) =
            ⟨k + 1 * k, by unfold palindromeNumStates; nlinarith⟩ := Fin.ext (by simp)
        rw [hst] at hf
        have hw' := palindromeDFA_accepts_lane_b hk (i := k) (by omega) le_rfl (k * k - 1) 1
          le_rfl (by omega) w ((PartialDFA.mem_acceptsFrom _ _ _).mpr ⟨f, hf_acc, hf⟩)
        refine ⟨k, le_rfl, le_rfl, ?_⟩
        rw [Nat.sub_self, List.replicate_zero, List.nil_append, hw', ← List.cons_append]
        congr 1
        rw [← List.replicate_succ, show k * k - 1 + 1 = k * k by omega]
      · have h0 : k ≠ 0 := by omega
        have hnone : (palindromeDFA a b k hk).step
            ⟨k, by unfold palindromeNumStates; nlinarith⟩ c = none := by
          simp [palindromeDFA, h0, hcb]
        rw [hnone] at hf
        simp at hf
  | succ d ih =>
    intro i hi1 hid w hw
    cases w with
    | nil =>
      rw [PartialDFA.nil_mem_acceptsFrom] at hw
      obtain ⟨j, hj1, hjk, heq⟩ := hw
      dsimp only at heq
      nlinarith
    | cons c w =>
      obtain ⟨f, hf_acc, hf⟩ := (PartialDFA.mem_acceptsFrom _ _ _).mp hw
      simp only [PartialDFA.evalFrom_cons] at hf
      by_cases hca : c = a
      · subst c
        have hstep := palindromeDFA_step_prefix_a (a := a) (b := b) hk hi1 (by omega)
          (by unfold palindromeNumStates; nlinarith)
        rw [hstep, Option.bind_some] at hf
        obtain ⟨j, hj1, hjk, hw'⟩ := ih (i + 1) (by omega) (by omega) w
          ((PartialDFA.mem_acceptsFrom _ _ _).mpr ⟨f, hf_acc, hf⟩)
        refine ⟨j, by omega, hjk, ?_⟩
        rw [hw', List.append_assoc, List.append_assoc, ← List.cons_append, ← List.replicate_succ]
        have hsub : j - (i + 1) + 1 = j - i := by omega
        rw [hsub]
      · by_cases hcb : c = b
        · subst c
          have hstep := palindromeDFA_step_prefix_b hab hk hi1 (by omega)
            (by unfold palindromeNumStates; nlinarith)
          rw [hstep, Option.bind_some] at hf
          have hkk1 : 1 ≤ k * k := by nlinarith
          have hst : (⟨i + k, by unfold palindromeNumStates; nlinarith⟩ :
              Fin (palindromeNumStates k)) =
              ⟨i + 1 * k, by unfold palindromeNumStates; nlinarith⟩ := Fin.ext (by simp)
          rw [hst] at hf
          have hw' := palindromeDFA_accepts_lane_b hk hi1 (by omega) (k * k - 1) 1
            le_rfl (by omega) w ((PartialDFA.mem_acceptsFrom _ _ _).mpr ⟨f, hf_acc, hf⟩)
          refine ⟨i, le_rfl, by omega, ?_⟩
          rw [Nat.sub_self, List.replicate_zero, List.nil_append, hw', ← List.cons_append]
          congr 1
          rw [← List.replicate_succ, show k * k - 1 + 1 = k * k by omega]
        · have h0 : i ≠ 0 := by omega
          have hle : i ≤ k := by omega
          have hnone : (palindromeDFA a b k hk).step
              ⟨i, by unfold palindromeNumStates; nlinarith⟩ c = none := by
            simp [palindromeDFA, h0, hle, hca, hcb]
          rw [hnone] at hf
          simp at hf

/-- The explicit $k$-BW-DFA `palindromeDFA` accepts exactly $L_{f, k}$. -/
theorem palindromeDFA_accepts {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (k : ℕ) (hk : 2 ≤ k) :
    (palindromeDFA a b k hk).accepts = palindromeLang a b k := by
  ext w
  rw [mem_palindromeLang_iff]
  constructor
  · intro hw
    cases w with
    | nil =>
      rw [PartialDFA.nil_mem_accepts] at hw
      obtain ⟨j, hj1, _, heq⟩ := hw
      simp [palindromeDFA] at heq
      nlinarith
    | cons c w =>
      obtain ⟨f, hf_acc, hf⟩ := (PartialDFA.mem_accepts _ _).mp hw
      simp only [PartialDFA.eval_cons] at hf
      by_cases hca : c = a
      · subst c
        have hstep := palindromeDFA_step_zero_a (a := a) (b := b) hk
        change ((palindromeDFA a b k hk).step ⟨0, _⟩ a).bind _ = some f at hf
        rw [hstep, Option.bind_some] at hf
        obtain ⟨j, hj1, hjk, hw'⟩ := palindromeDFA_accepts_prefix hab hk (k - 1) 1 le_rfl
          (by omega) w ((PartialDFA.mem_acceptsFrom _ _ _).mpr ⟨f, hf_acc, hf⟩)
        refine ⟨j, hj1, hjk, ?_⟩
        unfold palindromeWord
        rw [hw', List.append_assoc, List.append_assoc, ← List.cons_append, ← List.replicate_succ]
        have hsub : j - 1 + 1 = j := by omega
        rw [hsub]
      · have hnone : (palindromeDFA a b k hk).step
            ⟨0, by unfold palindromeNumStates; omega⟩ c = none := by
          simp [palindromeDFA, hca]
        change ((palindromeDFA a b k hk).step ⟨0, _⟩ c).bind _ = some f at hf
        rw [hnone] at hf
        simp at hf
  · rintro ⟨i, hi1, hik, rfl⟩
    rw [PartialDFA.mem_accepts]
    refine ⟨⟨i + (k * k + i) * k, by unfold palindromeNumStates; nlinarith⟩,
      ⟨i, hi1, hik, rfl⟩, ?_⟩
    unfold palindromeWord
    rw [PartialDFA.eval_append, PartialDFA.eval_append,
      palindromeDFA_eval_replicate_a hk i hi1 hik, Option.bind_some,
      palindromeDFA_evalFrom_lane_b hab hk hi1 hik (k * k) le_rfl, Option.bind_some,
      palindromeDFA_evalFrom_lane_a hk hi1 hik i le_rfl]

/-- $L_{f, k} \in \mathcal{L}_{f, k}$ for every $k \ge 2$ and $a \ne b$. -/
theorem palindromeLang_mem_finiteDFABandwidthClass {α : Type*} {a b : α} (hab : a ≠ b)
    {k : ℕ} (hk : 2 ≤ k) :
    palindromeLang a b k ∈ finiteDFABandwidthClass α k := by
  classical
  rw [mem_finiteDFABandwidthClass_iff, isBandwidthDFALanguage_iff]
  exact ⟨palindromeLang_finite a b k, palindromeNumStates k, palindromeDFA a b k hk,
    palindromeDFA_hasBandwidth a b k hk, palindromeDFA_accepts hab k hk⟩

/-! ## Lower Bound: No $(k - 1)$-BW-DFA Accepts $L_{f, k}$ -/

/-- Cut-crossing lower bound (`main.tex:336-391`): no $(k - 1)$-BW-DFA accepts $L_{f, k}$. -/
theorem not_isBandwidthDFALanguage_palindromeLang {α : Type*} {a b : α} (hab : a ≠ b)
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsBandwidthDFALanguage (k - 1) (palindromeLang a b k) := by
  rw [isBandwidthDFALanguage_iff]
  rintro ⟨n, B, hbw, hacc⟩
  set h := k - 1
  have hh_pos : 0 < h := by omega
  obtain ⟨m, idx, hstart0, hstep⟩ := PartialDFA.hasBandwidth_exists_idx_zero hbw B.start
  have hm_eq : m = n := by
    have hcard := Fintype.card_congr idx
    simpa using hcard.symm
  subst m
  -- Step 1: Define the states s_{i, t} = δ(q_0, a^(i+1) b^t) for i : Fin k, t : Fin (k^2 + 1).
  have hdef : ∀ (i : Fin k) (t : Fin (k * k + 1)),
      ∃ q, B.eval (List.replicate (i.val + 1) a ++ List.replicate t.val b) = some q := by
    intro i t
    have hmem : palindromeWord a b k (i.val + 1) ∈ B.accepts := by
      rw [hacc]
      exact ⟨i.val + 1, by omega, by omega, rfl⟩
    have hsplit : (List.replicate (i.val + 1) a ++ List.replicate t.val b) ++
        (List.replicate (k * k - t.val) b ++ List.replicate (i.val + 1) a) =
        palindromeWord a b k (i.val + 1) := by
      unfold palindromeWord
      simp only [List.append_assoc]
      congr 1
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le (by omega)]
    exact B.eval_ne_none_of_append_mem (hsplit.symm ▸ hmem)
  classical
  let s : Fin k × Fin (k * k + 1) → Fin n := fun p ↦ (hdef p.1 p.2).choose
  have hs_eval : ∀ (i : Fin k) (t : Fin (k * k + 1)),
      B.eval (List.replicate (i.val + 1) a ++ List.replicate t.val b) = some (s (i, t)) :=
    fun i t ↦ (hdef i t).choose_spec
  -- Step 2: All states s_{i, t} are pairwise distinct.
  have hs_inj : Function.Injective s := by
    rintro ⟨i, t⟩ ⟨j, u⟩ heq
    have hmem_i : palindromeWord a b k (i.val + 1) ∈ B.accepts := by
      rw [hacc]
      exact ⟨i.val + 1, by omega, by omega, rfl⟩
    have hsplit_i : (List.replicate (i.val + 1) a ++ List.replicate t.val b) ++
        (List.replicate (k * k - t.val) b ++ List.replicate (i.val + 1) a) =
        palindromeWord a b k (i.val + 1) := by
      unfold palindromeWord
      simp only [List.append_assoc]
      congr 1
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le (by omega)]
    have hsuf : List.replicate (k * k - t.val) b ++ List.replicate (i.val + 1) a ∈
        B.acceptsFrom (s (i, t)) := by
      rw [B.mem_acceptsFrom_of_eval (hs_eval i t), hsplit_i]
      exact hmem_i
    rw [heq, B.mem_acceptsFrom_of_eval (hs_eval j u), hacc] at hsuf
    obtain ⟨r, hr1, hrk, hword⟩ := hsuf
    unfold palindromeWord at hword
    have hword' : List.replicate (j.val + 1) a ++
        List.replicate (u.val + (k * k - t.val)) b ++ List.replicate (i.val + 1) a =
        List.replicate r a ++ List.replicate (k * k) b ++ List.replicate r a := by
      rw [← hword]
      simp only [List.append_assoc]
      congr 1
      rw [← List.append_assoc, ← List.replicate_add]
    have hkk_pos : 0 < k * k := by nlinarith
    have hum_pos : 0 < u.val + (k * k - t.val) := by
      by_cases htu : t.val < k * k
      · omega
      · have htk : t.val = k * k := by omega
        by_contra hu0
        have hu_zero : u.val = 0 := by omega
        have hlen := congrArg List.length hword'
        simp only [List.length_append, List.length_replicate] at hlen
        have h1 : j.val + 1 + 0 + (i.val + 1) = r + k * k + r := by omega
        have h2 : j.val + 1 ≤ k := by omega
        have h3 : i.val + 1 ≤ k := by omega
        nlinarith
    obtain ⟨hj_r, hmid, hi_r⟩ := replicate_aba_inj hab hum_pos hkk_pos hword'
    have hij : i = j := Fin.ext (by omega)
    have htu : t = u := Fin.ext (by omega)
    exact Prod.ext hij htu
  -- Step 3: Cardinality bound n ≥ k(k^2 + 1).
  have hn_ge : k * (k * k + 1) ≤ n := by
    have hcard := Fintype.card_le_of_injective s hs_inj
    simpa [Fintype.card_prod] using hcard
  -- Step 4: Every prefix state s_{i, 0} lies in P = {q | idx q ≤ k * h}.
  have hs0_le : ∀ i : Fin k, (idx (s (i, ⟨0, by omega⟩)) : ℕ) ≤ k * h := by
    intro i
    have hev : B.evalFrom B.start (List.replicate (i.val + 1) a) =
        some (s (i, ⟨0, by omega⟩)) := by
      simpa [PartialDFA.eval_eq_evalFrom] using hs_eval i ⟨0, by omega⟩
    have hno : (List.replicate (i.val + 1) a).length * h < n := by
      simp only [List.length_replicate]
      have : (i.val + 1) * h ≤ k * h := Nat.mul_le_mul_right h (by omega)
      have : k * h < k * (k * k + 1) := by
        have hh_le : h < k * k + 1 := by
          have : k ≤ k * k := Nat.le_mul_self k
          omega
        exact Nat.mul_lt_mul_of_pos_left hh_le (by omega)
      omega
    have hle := B.evalFrom_idx_le_of_bandwidth idx hstep hstart0 hno hev
    simp only [List.length_replicate] at hle
    have : (i.val + 1) * h ≤ k * h := Nat.mul_le_mul_right h (by omega)
    omega
  -- Step 5: Each b-path of length k^2 must exit P and therefore crosses the cut after k * h.
  have hcross : ∀ i : Fin k, ∃ t : Fin (k * k + 1),
      k * h + 1 - h ≤ (idx (s (i, t)) : ℕ) ∧ (idx (s (i, t)) : ℕ) ≤ k * h := by
    intro i
    have hex_out : ∃ t : ℕ, ∃ ht : t ≤ k * k, k * h < (idx (s (i, ⟨t, by omega⟩)) : ℕ) := by
      by_contra hall
      push Not at hall
      let g : Fin (k * k + 1) → Fin (k * h + 1) := fun t ↦
        ⟨(idx (s (i, t)) : ℕ), Nat.lt_succ_of_le (hall t.val (by omega))⟩
      have hg_inj : Function.Injective g := by
        intro t₁ t₂ hgt
        have hval : (g t₁).val = (g t₂).val := congrArg Fin.val hgt
        have hseq := idx.injective (Fin.ext hval)
        exact congrArg Prod.snd (hs_inj hseq)
      have hcard := Fintype.card_le_of_injective g hg_inj
      simp only [Fintype.card_fin] at hcard
      have hkh_lt : k * h < k * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    let t_out := Nat.find hex_out
    obtain ⟨ht_out_le, ht_out_gt⟩ := Nat.find_spec hex_out
    have ht_out_pos : 0 < t_out := by
      by_contra h0
      have hz : t_out = 0 := by omega
      have hle0 := hs0_le i
      have hfin0 : (⟨t_out, by omega⟩ : Fin (k * k + 1)) = ⟨0, by omega⟩ := Fin.ext hz
      have hgt0 : k * h < (idx (s (i, ⟨0, by omega⟩)) : ℕ) := by
        rw [← hfin0]
        exact ht_out_gt
      omega
    let t_prev : Fin (k * k + 1) := ⟨t_out - 1, by omega⟩
    let t_curr : Fin (k * k + 1) := ⟨t_out, by omega⟩
    have hprev_le : (idx (s (i, t_prev)) : ℕ) ≤ k * h := by
      have hmin := Nat.find_min hex_out (show t_out - 1 < t_out by omega)
      push Not at hmin
      exact hmin (by omega)
    have hstep_b : B.step (s (i, t_prev)) b = some (s (i, t_curr)) := by
      have h1 := hs_eval i t_prev
      have h2 := hs_eval i t_curr
      have hrep : List.replicate t_curr.val b = List.replicate t_prev.val b ++ [b] := by
        have heq : t_curr.val = t_prev.val + 1 := by simp [t_curr, t_prev]; omega
        rw [heq, List.replicate_succ']
      rw [hrep, ← List.append_assoc, PartialDFA.eval_append, h1, Option.bind_some,
        PartialDFA.evalFrom_singleton] at h2
      exact h2
    have hd := (hstep (s (i, t_prev)) b (s (i, t_curr)) hstep_b).2
    have hlb := cut_crossing_lower_bound hprev_le ht_out_gt (idx (s (i, t_curr))).isLt hd
    exact ⟨t_prev, hlb, hprev_le⟩
  -- Step 6: Inject k distinct crossing sources into the h indices {k*h + 1 - h, ..., k*h}.
  let crossState : Fin k → Fin n := fun i ↦ s (i, (hcross i).choose)
  have hcross_bounds : ∀ i : Fin k,
      k * h + 1 - h ≤ (idx (crossState i) : ℕ) ∧ (idx (crossState i) : ℕ) ≤ k * h :=
    fun i ↦ (hcross i).choose_spec
  let mapIdx : Fin k → Fin h := fun i ↦
    ⟨(idx (crossState i) : ℕ) - (k * h + 1 - h), by
      have ⟨hl, hu⟩ := hcross_bounds i
      have : h ≤ k * h := Nat.le_mul_of_pos_left h (by omega)
      omega⟩
  have hmap_inj : Function.Injective mapIdx := by
    intro i j hij
    have hval : (idx (crossState i) : ℕ) - (k * h + 1 - h) =
        (idx (crossState j) : ℕ) - (k * h + 1 - h) := congrArg Fin.val hij
    have ⟨hli, _⟩ := hcross_bounds i
    have ⟨hlj, _⟩ := hcross_bounds j
    have hidx_eq : idx (crossState i) = idx (crossState j) := Fin.ext (by omega)
    have hs_eq : crossState i = crossState j := idx.injective hidx_eq
    exact congrArg Prod.fst (hs_inj hs_eq)
  have hcard := Fintype.card_le_of_injective mapIdx hmap_inj
  simp only [Fintype.card_fin] at hcard
  omega

/-! ## Main Hierarchy Theorems and Answers to Questions 1 & 3 -/

/-- Proposition 2 (`proposition:dfa-bandwidth-finite-hierarchy`, `main.tex:196-198`):
For every $k \ge 2$ and every alphabet $\Sigma$ containing at least two distinct letters
(in particular any binary alphabet), $\mathcal{L}_{f, k - 1} \subsetneq \mathcal{L}_{f, k}$. -/
theorem finiteDFABandwidthClass_ssubset {α : Type*} {a b : α} (hab : a ≠ b)
    {k : ℕ} (hk : 2 ≤ k) :
    finiteDFABandwidthClass α (k - 1) ⊂ finiteDFABandwidthClass α k := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨finiteDFABandwidthClass_mono α (by omega), ?_⟩
  intro heq
  have hmem : palindromeLang a b k ∈ finiteDFABandwidthClass α (k - 1) := by
    rw [heq]
    exact palindromeLang_mem_finiteDFABandwidthClass hab hk
  exact not_isBandwidthDFALanguage_palindromeLang hab hk
    ((mem_finiteDFABandwidthClass_iff.mp hmem).2)

/-- Binary-alphabet instantiation of Proposition 2 (`main.tex:196-198`). -/
theorem finiteDFABandwidthClass_ssubset_bool {k : ℕ} (hk : 2 ≤ k) :
    finiteDFABandwidthClass Bool (k - 1) ⊂ finiteDFABandwidthClass Bool k :=
  finiteDFABandwidthClass_ssubset (a := false) (b := true) Bool.false_ne_true hk

/-- Corollary (`main.tex:190-192`):
For every $k \ge 2$ and every alphabet $\Sigma$ containing at least two distinct letters
(in particular any binary alphabet), $\mathcal{L}_{d, k - 1} \subsetneq \mathcal{L}_{d, k}$.
Proved directly from Proposition 2 under standard Lean axioms. -/
theorem dfaBandwidthClass_ssubset {α : Type*} {a b : α} (hab : a ≠ b)
    {k : ℕ} (hk : 2 ≤ k) :
    dfaBandwidthClass α (k - 1) ⊂ dfaBandwidthClass α k := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨dfaBandwidthClass_mono α (by omega), ?_⟩
  intro heq
  have hmem : palindromeLang a b k ∈ dfaBandwidthClass α (k - 1) := by
    rw [heq, mem_dfaBandwidthClass_iff]
    exact (mem_finiteDFABandwidthClass_iff.mp
      (palindromeLang_mem_finiteDFABandwidthClass hab hk)).2
  exact not_isBandwidthDFALanguage_palindromeLang hab hk (mem_dfaBandwidthClass_iff.mp hmem)

/-- Binary-alphabet instantiation of the general hierarchy Corollary (`main.tex:190-192`). -/
theorem dfaBandwidthClass_ssubset_bool {k : ℕ} (hk : 2 ≤ k) :
    dfaBandwidthClass Bool (k - 1) ⊂ dfaBandwidthClass Bool k :=
  dfaBandwidthClass_ssubset (a := false) (b := true) Bool.false_ne_true hk

/-- Exact DFA bandwidth of the witness language: $\mathrm{bw}_{\mathrm{DFA}}(L_{f, k}) = k$
for $k \ge 2$ and $a \ne b$. -/
theorem dfaBandwidth_palindromeLang {α : Type*} {a b : α} (hab : a ≠ b)
    {k : ℕ} (hk : 2 ≤ k) :
    dfaBandwidth (palindromeLang a b k) = k := by
  have hmem := (mem_finiteDFABandwidthClass_iff.mp
    (palindromeLang_mem_finiteDFABandwidthClass hab hk)).2
  refine le_antisymm (dfaBandwidth_le_of_isBandwidth hmem) ?_
  refine le_dfaBandwidth ⟨k, hmem⟩ ?_
  intro m hm
  by_contra hlt
  push Not at hlt
  exact not_isBandwidthDFALanguage_palindromeLang hab hk (hm.mono (by omega))

/-- Negative answer to Question 1 (`main.tex:156-160`):
Over any alphabet with at least two letters, there is no constant $k$ such that every finite
language is accepted by a $k$-BW-DFA. -/
theorem no_uniform_finite_dfa_bandwidth {α : Type*} {a b : α} (hab : a ≠ b) :
    ¬ ∃ k : ℕ, ∀ L : Language α, L.Finite → IsBandwidthDFALanguage k L := by
  rintro ⟨k, hk⟩
  have h2 : 2 ≤ k + 1 := by
    by_cases h0 : k = 0
    · subst h0
      have hbw := hk (0 : Language α) Set.finite_empty
      exact absurd hbw.pos (Nat.lt_irrefl 0)
    · omega
  have hbw := hk (palindromeLang a b (k + 1)) (palindromeLang_finite a b (k + 1))
  exact not_isBandwidthDFALanguage_palindromeLang hab h2 (by simpa using hbw)

/-- Affirmative answer to Question 3 (`main.tex:178-180`):
For every positive integer $k \ge 1$ and every alphabet with at least two letters, there exists a
finite language with minimum DFA bandwidth exactly $k$. -/
theorem exists_finite_language_dfaBandwidth_eq {α : Type*} {a b : α} (hab : a ≠ b)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ L : Language α, L.Finite ∧ dfaBandwidth L = k := by
  by_cases h1 : k = 1
  · subst h1
    exact ⟨(1 : Language α), by simp [Language.one_def], dfaBandwidth_one α⟩
  · exact ⟨palindromeLang a b k, palindromeLang_finite a b k,
      dfaBandwidth_palindromeLang hab (by omega)⟩

end Papers.arxiv_2608_24246
