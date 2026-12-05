module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiao, Miaomiao Ren, "The finite basis
   problem for matrix semirings $\mathbf{M}_n(S_7)$", arXiv:2607.09677,
   https://arxiv.org/abs/2607.09677v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09677.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Directed Walks and Periodicity in Boolean Matrix Semirings (`arXiv:2607.09677`, Section 2)

This module develops combinatorial walk decompositions, cycle-pumping arguments, and Frobenius
periodicity bounds for `n × n` matrices over the two-element distributive-lattice ai-semiring
`AddIdempSemiring.D2`, supporting Proposition 2.7 of Jun Jiao and
Miaomiao Ren, *"The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$"*
(`arXiv:2607.09677v2`), under standard Lean axioms:

- `lcmIcc`: the least common multiple $[n] = \mathrm{lcm}(1, 2, \dots, n)$;
- `IsWalk` and walk-surgery combinatorics (`isWalk_append`, `isWalk_take`, `isWalk_drop`,
  `isWalk_subwalk`, `isWalk_excise`, `isWalk_repeatClosed`, `isWalk_spliceAt`,
  `isWalk_rotate_closed`);
- `powSucc_apply_eq_one_iff`: entry `(i, j)` of $A^{m+1}$ in $\mathbf{M}_n(D_2)$ equals `1` if and
  only if there is a directed walk of length `m + 1` from `i` to `j`;
- `exists_walk_pump_lcmIcc`: any walk of length $(n-1)^2 + 1$ can be pumped to length
  $(n-1)^2 + 1 + [n]$;
- `reachSet_periodic`, `exists_simple_isWalk`, `nat_frob_lin_comb`, and `g_gen_gcd`: reachability
  periodicity and Frobenius linear combination bounds used to contract walks modulo `[n]`.
-/

public section

open scoped AddIdempMatrix

namespace Papers.arxiv_2607_09677

/-! ### Least Common Multiple `[n] = lcm(1, 2, …, n)` -/

/-- Least common multiple $[n] = \mathrm{lcm}(1, 2, \dots, n)$. -/
@[expose] def lcmIcc (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

/-- Definitional equality for `lcmIcc`. -/
theorem lcmIcc_def (n : ℕ) : lcmIcc n = (Finset.Icc 1 n).lcm id := rfl

/-- Every `c ∈ [1, n]` divides `lcmIcc n`. -/
theorem dvd_lcmIcc {c n : ℕ} (hc1 : 1 ≤ c) (hcn : c ≤ n) : c ∣ lcmIcc n := by
  rw [lcmIcc_def]; exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hc1, hcn⟩)

/-- `lcmIcc n` is strictly positive for every `n : ℕ`. -/
theorem lcmIcc_pos (n : ℕ) : 0 < lcmIcc n := by
  rw [lcmIcc_def, Nat.pos_iff_ne_zero, ne_eq, Finset.lcm_eq_zero_iff]
  rintro ⟨c, hc, hc0⟩; rw [Finset.mem_Icc] at hc; simp only [id_eq] at hc0; omega

/-- For `n ≥ 3`, `n * (n - 1)` is bounded above by `lcmIcc n`. -/
theorem mul_pred_le_lcmIcc {n : ℕ} (hn : 3 ≤ n) : n * (n - 1) ≤ lcmIcc n := by
  have hcop : Nat.Coprime n (n - 1) := by
    rw [Nat.coprime_self_sub_right (by omega)]; exact Nat.coprime_one_right n
  exact Nat.le_of_dvd (lcmIcc_pos n) (hcop.mul_dvd_of_dvd_of_dvd
    (dvd_lcmIcc (by omega) le_rfl) (dvd_lcmIcc (by omega) (by omega)))

/-! ### List-Based Directed Walks over `D2` -/

private lemma d2_finsetSum_eq_one_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → AddIdempSemiring.D2} :
    AddIdempSemiring.finsetSum s hs f = AddIdempSemiring.D2.one ↔
      ∃ k ∈ s, f k = AddIdempSemiring.D2.one := by
  refine ⟨fun hsum ↦ ?_, fun ⟨k, hk, hfk⟩ ↦ ?_⟩
  · by_contra hnone; push Not at hnone
    have hle := (AddIdempSemiring.finsetSum_natLE_iff hs f).mpr fun k hk ↦ by
      cases hfk : f k with
      | zero => exact AddIdempSemiring.natLE_refl _
      | one => exact (hnone k hk hfk).elim
    rw [hsum, AddIdempSemiring.natLE_iff] at hle; exact AddIdempSemiring.D2.noConfusion hle
  · have hle := AddIdempSemiring.natLE_finsetSum hs f hk
    rw [hfk, AddIdempSemiring.natLE_iff, AddIdempSemiring.D2.one_add] at hle; exact hle.symm

/-- Predicate asserting that `w : List (Fin n)` is a directed walk of length `L` from `i` to `j`
in the adjacency matrix `A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2`. -/
def IsWalk {n : ℕ} (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2)
    (L : ℕ) (i j : Fin n) (w : List (Fin n)) : Prop :=
  ∃ hlen : w.length = L + 1, w[0]? = some i ∧ w[L]? = some j ∧
    ∀ (t : ℕ) (_ : t < L), A (w[t]'(by omega)) (w[t + 1]'(by omega)) = AddIdempSemiring.D2.one

/-- The vertex list of a walk of length `L` has length `L + 1`. -/
theorem isWalk_length {n L : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) : w.length = L + 1 :=
  hw.1

/-- Every step `(t, t + 1)` (`t < L`) of a valid walk has edge `1` in `A`. -/
theorem isWalk_step {n L : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) (t : ℕ) (ht : t < L) :
    A (w[t]'(by have := hw.1; omega)) (w[t + 1]'(by have := hw.1; omega)) =
      AddIdempSemiring.D2.one :=
  hw.2.2.2 t ht

/-- The initial vertex of a valid walk `IsWalk A L i j w` is `i`. -/
theorem isWalk_getElem_zero {n L : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) (h0 : 0 < w.length) : w[0] = i :=
  Option.some.inj ((List.getElem?_eq_getElem h0).symm.trans hw.2.1)

/-- The terminal vertex of a valid walk `IsWalk A L i j w` is `j`. -/
theorem isWalk_getElem_last {n L : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) (hL : L < w.length) : w[L] = j :=
  Option.some.inj ((List.getElem?_eq_getElem hL).symm.trans hw.2.2.1)

/-- The initial vertex `i` belongs to `w`. -/
theorem isWalk_mem_zero {n L : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) : i ∈ w :=
  isWalk_getElem_zero hw (by have := hw.1; omega) ▸ List.getElem_mem _

/-- The terminal vertex `j` belongs to `w`. -/
theorem isWalk_mem_last {n L : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) : j ∈ w :=
  isWalk_getElem_last hw (by have := hw.1; omega) ▸ List.getElem_mem _

/-- Trivial walk `[i]` of length `0` from `i` to `i`. -/
theorem isWalk_refl {n : ℕ} (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2) (i : Fin n) :
    IsWalk A 0 i i [i] := ⟨rfl, rfl, rfl, fun _ h ↦ by omega⟩

/-- Single-edge walk `[i, j]` of length `1` from `i` to `j` when `A i j = 1`. -/
theorem isWalk_single {n : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} (h : A i j = AddIdempSemiring.D2.one) : IsWalk A 1 i j [i, j] :=
  ⟨rfl, rfl, rfl, fun t _ ↦ by rcases t with _ | _ <;> [exact h; omega]⟩

/-- Concatenation of two walks `w₁` (from `i` to `k`) and `w₂` (from `k` to `j`). -/
theorem isWalk_append {n L₁ L₂ : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i k j : Fin n} {w₁ w₂ : List (Fin n)}
    (hw₁ : IsWalk A L₁ i k w₁) (hw₂ : IsWalk A L₂ k j w₂) :
    IsWalk A (L₁ + L₂) i j (w₁ ++ w₂.tail) := by
  have h1 := hw₁.1; have h2 := hw₂.1
  refine ⟨by simp [h1, h2]; omega, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [List.getElem?_append_left (by omega)]; exact hw₁.2.1
  · by_cases hL₂ : L₂ = 0
    · subst hL₂; have htail : w₂.tail = [] := List.length_eq_zero_iff.mp (by simp [h2])
      rw [htail, List.append_nil, Nat.add_zero, ← Option.some.inj (hw₂.2.1.symm.trans hw₂.2.2.1)]
      exact hw₁.2.2.1
    · rw [List.getElem?_append_right (by omega), List.getElem?_tail, h1,
        show L₁ + L₂ - (L₁ + 1) + 1 = L₂ by omega]; exact hw₂.2.2.1
  · by_cases hlt1 : t < L₁
    · simp only [List.getElem_append_left (by omega : t < w₁.length),
        List.getElem_append_left (by omega : t + 1 < w₁.length)]; exact hw₁.2.2.2 t hlt1
    · by_cases heq1 : t = L₁
      · subst heq1
        simp only [List.getElem_append_left (by omega : t < w₁.length),
          List.getElem_append_right (by omega : w₁.length ≤ t + 1), List.getElem_tail,
          isWalk_getElem_last hw₁ (by omega), ← isWalk_getElem_zero hw₂ (by omega),
          show t + 1 - w₁.length + 1 = 1 by omega]; exact hw₂.2.2.2 0 (by omega)
      · simp only [List.getElem_append_right (by omega : w₁.length ≤ t),
          List.getElem_append_right (by omega : w₁.length ≤ t + 1), List.getElem_tail,
          show t - w₁.length + 1 = t - L₁ by omega,
          show t + 1 - w₁.length + 1 = (t - L₁) + 1 by omega]; exact hw₂.2.2.2 (t - L₁) (by omega)

/-- Predicate preservation under walk concatenation `w₁ ++ w₂.tail`. -/
theorem isWalk_mem_append {n : ℕ} {P : Fin n → Prop} {w₁ w₂ : List (Fin n)}
    (h₁ : ∀ x ∈ w₁, P x) (h₂ : ∀ x ∈ w₂, P x) : ∀ x ∈ w₁ ++ w₂.tail, P x :=
  fun x hx ↦ (List.mem_append.mp hx).elim (h₁ x) (fun h ↦ h₂ x (List.mem_of_mem_tail h))

/-- Prefix subwalk of length `a` of a walk `w` of length `L`. -/
theorem isWalk_take {n L : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) (a : ℕ) (ha : a ≤ L) :
    IsWalk A a i (w[a]'(by have := hw.1; omega)) (w.take (a + 1)) := by
  have h1 := hw.1; refine ⟨List.length_take_of_le (by omega), ?_, ?_, fun t ht ↦ ?_⟩
  · rw [List.getElem?_take_of_lt (by omega)]; exact hw.2.1
  · rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)]
  · simp only [List.getElem_take]; exact hw.2.2.2 t (by omega)

/-- Suffix subwalk of length `L - a` of a walk `w` of length `L`. -/
theorem isWalk_drop {n L : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) (a : ℕ) (ha : a ≤ L) :
    IsWalk A (L - a) (w[a]'(by have := hw.1; omega)) j (w.drop a) := by
  have h1 := hw.1; refine ⟨by rw [List.length_drop]; omega, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem (by omega)]
  · rw [List.getElem?_drop, show a + (L - a) = L by omega]; exact hw.2.2.1
  · simp only [List.getElem_drop, show a + (t + 1) = (a + t) + 1 by omega]
    exact hw.2.2.2 (a + t) (by omega)

/-- Contiguous subwalk from index `a` to index `b` (`a ≤ b ≤ L`). -/
theorem isWalk_subwalk {n L : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L) :
    IsWalk A (b - a) (w[a]'(by have := hw.1; omega)) (w[b]'(by have := hw.1; omega))
      ((w.drop a).take (b - a + 1)) := by
  simpa only [List.getElem_drop, Nat.add_sub_of_le hab] using
    isWalk_take (isWalk_drop hw a (le_trans hab hb)) (b - a) (by omega)

/-- Excise a closed segment `[a, b]` (`w[a] = w[b]`) from a walk `w`. -/
theorem isWalk_excise {n L : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L)
    (heq : w[a]'(by have := hw.1; omega) = w[b]'(by have := hw.1; omega)) :
    IsWalk A (L - (b - a)) i j (w.take (a + 1) ++ w.drop (b + 1)) := by
  have h2 := isWalk_drop hw b hb; rw [← heq] at h2
  have happ := isWalk_append (isWalk_take hw a (le_trans hab hb)) h2
  have hdt : (w.drop b).tail = w.drop (b + 1) := by
    rw [← List.drop_one, List.drop_drop, Nat.add_comm]
  rw [hdt] at happ; rwa [show a + (L - b) = L - (b - a) by omega] at happ

/-- Predicate preservation under closed-segment excision. -/
theorem isWalk_mem_excise {n : ℕ} {P : Fin n → Prop} {w : List (Fin n)} (a b : ℕ)
    (hw : ∀ x ∈ w, P x) : ∀ x ∈ w.take (a + 1) ++ w.drop (b + 1), P x :=
  fun x hx ↦ (List.mem_append.mp hx).elim
    (fun h ↦ hw x (List.mem_of_mem_take h)) (fun h ↦ hw x (List.mem_of_mem_drop h))

/-- Repeat a closed walk `c` of length `C` `q` times to obtain a closed walk of length `q * C`. -/
theorem isWalk_repeatClosed {n C : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {v : Fin n} {c : List (Fin n)} (hc : IsWalk A C v v c) :
    ∀ q : ℕ, ∃ wq : List (Fin n), IsWalk A (q * C) v v wq ∧ ∀ x ∈ wq, x ∈ c
  | 0 => ⟨[v], by simpa using isWalk_refl A v, fun x hx ↦ by
      simp only [List.mem_singleton] at hx; subst hx; exact isWalk_mem_zero hc⟩
  | q + 1 => by
    obtain ⟨wq, hwq, hmem⟩ := isWalk_repeatClosed hc q
    exact ⟨wq ++ c.tail, by rw [show (q + 1) * C = q * C + C by ring]; exact isWalk_append hwq hc,
      isWalk_mem_append hmem (fun _ h ↦ h)⟩

/-- Splice `q` copies of a closed walk `c` at position `a` (`a ≤ L`) into a walk `w`. -/
theorem isWalk_spliceAt {n L C : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) (a : ℕ) (ha : a ≤ L)
    {c : List (Fin n)}
    (hc : IsWalk A C (w[a]'(by have := hw.1; omega)) (w[a]'(by have := hw.1; omega)) c) (q : ℕ) :
    ∃ w' : List (Fin n), IsWalk A (L + q * C) i j w' ∧ ∀ x ∈ w', x ∈ w ∨ x ∈ c := by
  obtain ⟨cq, hcq, hcq_mem⟩ := isWalk_repeatClosed hc q
  have hfull := isWalk_append (isWalk_take hw a ha) (isWalk_append hcq (isWalk_drop hw a ha))
  rw [show a + (q * C + (L - a)) = L + q * C by omega] at hfull
  exact ⟨_, hfull, isWalk_mem_append (fun _ h ↦ Or.inl (List.mem_of_mem_take h))
    (isWalk_mem_append (fun x h ↦ Or.inr (hcq_mem x h))
      (fun _ h ↦ Or.inl (List.mem_of_mem_drop h)))⟩

/-- Every vertex of a closed walk `c` belongs to its cyclic rotation
`c.drop r ++ (c.take (r + 1)).tail`. -/
theorem isWalk_mem_rotate_closed {n C : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {v : Fin n} {c : List (Fin n)} (hc : IsWalk A C v v c) (r : ℕ) (hr : r ≤ C) :
    ∀ x ∈ c, x ∈ c.drop r ++ (c.take (r + 1)).tail := by
  intro x hx
  have h_app := List.take_append_drop r c; rw [← h_app] at hx
  rcases List.mem_append.mp hx with h1 | h2
  · have h0eq : c[0]'(by have := hc.1; omega) = c[C]'(by have := hc.1; omega) :=
      (isWalk_getElem_zero hc (by have := hc.1; omega)).trans
        (isWalk_getElem_last hc (by have := hc.1; omega)).symm
    have hCr : c[C]'(by have := hc.1; omega) ∈ c.drop r := by
      have : c[C]'(by have := hc.1; omega) = (c.drop r)[C - r]'(by
          rw [List.length_drop]; have := hc.1; omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [this]; exact List.getElem_mem _
    have h_take := List.take_append_drop r (c.take (r + 1))
    simp only [List.take_take, Nat.min_eq_left (by omega : r ≤ r + 1)] at h_take
    have h1' : x ∈ List.take r c ++ List.drop r (List.take (r + 1) c) :=
      List.mem_append_left _ h1
    rcases List.mem_append.mp h1' with h1a | h1b
    · have hmem_take : x ∈ c.take (r + 1) := h_take ▸ List.mem_append_left _ h1a
      rcases h : c.take (r + 1) with _ | ⟨hd, tl⟩
      · rw [h] at hmem_take; cases hmem_take
      · have h_head : hd = c[0]'(by have := hc.1; omega) := by
          have h0 := congrArg (fun l : List (Fin n) ↦ l[0]?) h
          rw [List.getElem?_take_of_lt (by omega),
            List.getElem?_eq_getElem (by have := hc.1; omega),
            List.getElem?_cons_zero, Option.some.injEq] at h0
          exact h0.symm
        rw [h, List.mem_cons] at hmem_take
        rcases hmem_take with rfl | hmem_tl
        · rw [h_head, h0eq]; exact List.mem_append_left _ hCr
        · exact List.mem_append_right _ (by simp [hmem_tl])
    · have hdrop_eq : (c.take (r + 1)).drop r = [c[r]'(by have := hc.1; omega)] := by
        apply List.ext_getElem
        · simp; have := hc.1; omega
        · intro i hi1 hi2; simp only [List.length_singleton, Nat.lt_one_iff] at hi2; subst hi2; simp
      rw [hdrop_eq, List.mem_singleton] at h1b; subst h1b
      have hcr_drop : c[r]'(by have := hc.1; omega) ∈ c.drop r := by
        have : c[r]'(by have := hc.1; omega) = (c.drop r)[0]'(by
            rw [List.length_drop]; have := hc.1; omega) := by
          rw [List.getElem_drop]; rfl
        rw [this]; exact List.getElem_mem _
      exact List.mem_append_left _ hcr_drop
  · exact List.mem_append_left _ h2

/-- Cyclic rotation of a closed walk `c` of length `C` to start at `c[r]` (`r ≤ C`). -/
theorem isWalk_rotate_closed {n C : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {v : Fin n} {c : List (Fin n)} (hc : IsWalk A C v v c) (r : ℕ) (hr : r ≤ C) :
    ∃ c' : List (Fin n), IsWalk A C (c[r]'(by have := hc.1; omega))
      (c[r]'(by have := hc.1; omega)) c' ∧ (∀ x ∈ c', x ∈ c) ∧ (∀ x ∈ c, x ∈ c') := by
  have happ := isWalk_append (isWalk_drop hc r hr) (isWalk_take hc r hr)
  rw [show C - r + r = C by omega] at happ
  exact ⟨_, happ, isWalk_mem_append (fun _ h ↦ List.mem_of_mem_drop h)
    (fun _ h ↦ List.mem_of_mem_take h), isWalk_mem_rotate_closed hc r hr⟩

/-- Entry `(i, j)` of `powSucc A m` (`A^{m+1}`) over `D2` equals `1` iff there exists a directed
walk of length `m + 1` from `i` to `j`. -/
theorem powSucc_apply_eq_one_iff {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2) (m : ℕ) (i j : Fin n) :
    (AddIdempSemiring.powSucc A m) i j = AddIdempSemiring.D2.one ↔
      ∃ w : List (Fin n), IsWalk A (m + 1) i j w := by
  induction m generalizing i j with
  | zero =>
    rw [AddIdempSemiring.powSucc_zero]
    refine ⟨fun h ↦ ⟨[i, j], isWalk_single h⟩, ?_⟩
    rintro ⟨w, hlen, hh, hl, hch⟩
    rcases w with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [List.length_nil, List.length_cons] at hlen
    · omega
    · omega
    · simp only [List.getElem?_cons_zero, Nat.zero_add, List.getElem?_cons_succ,
        Option.some.injEq] at hh hl
      subst hh hl; exact hch 0 (by omega)
    · omega
  | succ m ih =>
    rw [AddIdempSemiring.powSucc_succ, AddIdempSemiring.matrix_mul_apply,
      d2_finsetSum_eq_one_iff Finset.univ_nonempty]
    refine ⟨fun ⟨k, _, hmul⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have h1 : (AddIdempSemiring.powSucc A m) i k = AddIdempSemiring.D2.one := by
        cases h : (AddIdempSemiring.powSucc A m) i k <;> simp_all
      have h2 : A k j = AddIdempSemiring.D2.one := by cases h : A k j <;> simp_all
      obtain ⟨w₁, hw₁⟩ := (ih i k).mp h1
      exact ⟨w₁ ++ [k, j].tail, isWalk_append hw₁ (isWalk_single h2)⟩
    · have hlen := hw.1; let k := w[m + 1]'(by omega)
      have hkj : A k j = AddIdempSemiring.D2.one := by
        simpa only [k, isWalk_getElem_last hw (by omega)] using hw.2.2.2 (m + 1) (by omega)
      refine ⟨k, Finset.mem_univ k, ?_⟩
      rw [(ih i k).mpr ⟨w.take (m + 2), isWalk_take hw (m + 1) (by omega)⟩, hkj]; rfl

/-- Any walk with repeated vertices contains a closed subwalk of length
`1 ≤ c ≤ w.toFinset.card`. -/
theorem exists_cycle_of_not_nodup {n L : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) (hnd : ¬ w.Nodup) :
    ∃ (c : ℕ) (v : Fin n) (cyc : List (Fin n)),
      1 ≤ c ∧ c ≤ w.toFinset.card ∧ IsWalk A c v v cyc ∧ ∀ x ∈ cyc, x ∈ w := by
  classical
  rw [List.nodup_iff_injective_getElem] at hnd
  unfold Function.Injective at hnd; push Not at hnd
  obtain ⟨t₁, t₂, heq, htne⟩ := hnd
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ (a b : Fin w.length), a < b ∧ b.1 - a.1 = d ∧ w[a] = w[b] := by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact ⟨t₂.1 - t₁.1, by omega, t₁, t₂, hlt, rfl, heq⟩
    · exact (htne rfl).elim
    · exact ⟨t₁.1 - t₂.1, by omega, t₂, t₁, hgt, rfl, heq.symm⟩
  let c := Nat.find hex
  obtain ⟨hc1, a, b, hab, hc_eq, hab_eq⟩ := Nat.find_spec hex
  have ha_lt := a.isLt; have hb_lt := b.isLt
  have hcle : c ≤ w.toFinset.card := by
    by_contra hgt; push Not at hgt
    let f : Fin (w.toFinset.card + 1) → w.toFinset := fun t ↦
      ⟨w[a.1 + t.1]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
    obtain ⟨s₁, s₂, hsne, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
      (by simp only [Fintype.card_fin, Fintype.card_coe]; omega)
    have hveq : w[a.1 + s₁.1]'(by omega) = w[a.1 + s₂.1]'(by omega) := Subtype.ext_iff.mp hseq
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt'
    · exact Nat.find_min hex (m := s₂.1 - s₁.1) (by omega) ⟨by omega,
        ⟨a.1 + s₁.1, by omega⟩, ⟨a.1 + s₂.1, by omega⟩,
        Fin.lt_def.mpr (by simp; omega), by simp; omega, hveq⟩
    · exact (hsne rfl).elim
    · exact Nat.find_min hex (m := s₁.1 - s₂.1) (by omega) ⟨by omega,
        ⟨a.1 + s₂.1, by omega⟩, ⟨a.1 + s₁.1, by omega⟩,
        Fin.lt_def.mpr (by simp; omega), by simp; omega, hveq.symm⟩
  have hsub := isWalk_subwalk hw a.1 b.1 (le_of_lt hab) (by have := hw.1; omega)
  have hab_eq' : w[a.1]'(by omega) = w[b.1]'(by omega) := hab_eq
  rw [← hab_eq', hc_eq] at hsub
  exact ⟨c, w[a], _, hc1, hcle, hsub, fun x hx ↦ List.mem_of_mem_drop (List.mem_of_mem_take hx)⟩

/-- Any walk with repeated vertices contains a simple closed subwalk (`tail.Nodup`). -/
theorem exists_simple_cycle_in_walk {n L : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {i j : Fin n} {w : List (Fin n)} (hw : IsWalk A L i j w) (hnd : ¬ w.Nodup) :
    ∃ (a b : ℕ) (hab : a < b) (hb : b ≤ L),
      w[a]'(by have := hw.1; omega) = w[b]'(by have := hw.1; omega) ∧
      ((w.drop a).take (b - a + 1)).tail.Nodup ∧
      IsWalk A (b - a) (w[a]'(by have := hw.1; omega)) (w[a]'(by have := hw.1; omega))
        ((w.drop a).take (b - a + 1)) := by
  classical
  have hlen := hw.1
  rw [List.nodup_iff_injective_getElem] at hnd
  unfold Function.Injective at hnd; push Not at hnd
  obtain ⟨t₁, t₂, heq, htne⟩ := hnd
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ (a b : Fin w.length), a < b ∧ b.1 - a.1 = d ∧ w[a] = w[b] := by
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact ⟨t₂.1 - t₁.1, by omega, t₁, t₂, hlt, rfl, heq⟩
    · exact (htne rfl).elim
    · exact ⟨t₁.1 - t₂.1, by omega, t₂, t₁, hgt, rfl, heq.symm⟩
  let c := Nat.find hex
  obtain ⟨hc1, a, b, hab, hc_eq, hab_eq⟩ := Nat.find_spec hex
  have ha_lt := a.isLt; have hb_lt := b.isLt
  have hsub := isWalk_subwalk hw a.1 b.1 (le_of_lt hab) (by omega)
  have hab_eq' : w[a.1]'(by omega) = w[b.1]'(by omega) := hab_eq
  rw [← hab_eq'] at hsub
  have htail_nd : ((w.drop a.1).take (b.1 - a.1 + 1)).tail.Nodup := by
    rw [List.nodup_iff_injective_getElem]; intro s₁ s₂ heq_s; by_contra hsne
    have hsub_len := hsub.1
    have hget : ∀ (s : ℕ) (hs : s < ((w.drop a.1).take (b.1 - a.1 + 1)).tail.length),
        ((w.drop a.1).take (b.1 - a.1 + 1)).tail[s]'hs =
          w[a.1 + s + 1]'(by rw [List.length_tail, hsub_len] at hs; omega) := by
      intro s hs
      rw [List.getElem_tail, List.getElem_take, List.getElem_drop]; rfl
    have hs1 : s₁.1 < b.1 - a.1 :=
      Nat.lt_of_lt_of_eq s₁.isLt (by rw [List.length_tail, hsub_len]; omega)
    have hs2 : s₂.1 < b.1 - a.1 :=
      Nat.lt_of_lt_of_eq s₂.isLt (by rw [List.length_tail, hsub_len]; omega)
    dsimp only at heq_s; rw [hget s₁.1 s₁.isLt, hget s₂.1 s₂.isLt] at heq_s
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact Nat.find_min hex (m := s₂.1 - s₁.1) (by omega)
        ⟨by omega,
         ⟨a.1 + s₁.1 + 1, by omega⟩,
         ⟨a.1 + s₂.1 + 1, by omega⟩,
         Fin.lt_def.mpr (by simp; omega), by simp; omega, heq_s⟩
    · exact hsne rfl
    · exact Nat.find_min hex (m := s₁.1 - s₂.1) (by omega)
        ⟨by omega,
         ⟨a.1 + s₂.1 + 1, by omega⟩,
         ⟨a.1 + s₁.1 + 1, by omega⟩,
         Fin.lt_def.mpr (by simp; omega), by simp; omega, heq_s.symm⟩
  exact ⟨a.1, b.1, hab, by omega, hab_eq', htail_nd, hsub⟩

/-- Pumping lemma: any walk of length `(n - 1)^2 + 1` in an `n`-vertex Boolean digraph yields a
walk of length `(n - 1)^2 + 1 + lcmIcc n` between the same endpoints. -/
theorem exists_walk_pump_lcmIcc {n : ℕ}
    (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2) (hn : 2 ≤ n) {i j : Fin n}
    {w : List (Fin n)} (hw : IsWalk A ((n - 1) ^ 2 + 1) i j w) :
    ∃ w' : List (Fin n), IsWalk A ((n - 1) ^ 2 + 1 + lcmIcc n) i j w' := by
  have hnd : ¬ w.Nodup := by
    intro hnd; have hcard := List.Nodup.length_le_card hnd
    simp only [Fintype.card_fin, hw.1] at hcard
    have : n < (n - 1) ^ 2 + 1 + 1 := by zify [show 1 ≤ n by omega]; nlinarith
    omega
  obtain ⟨c, v, cyc, hc1, hcle, hcyc, hcyc_w⟩ := exists_cycle_of_not_nodup hw hnd
  obtain ⟨q, hq⟩ := dvd_lcmIcc hc1 (le_trans hcle (by simpa using Finset.card_le_univ w.toFinset))
  obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp (hcyc_w v (isWalk_mem_zero hcyc))
  have hcyc_at : IsWalk A c (w[r]'hr) (w[r]'hr) cyc := by rwa [hr_eq]
  obtain ⟨w'', hw'', _⟩ := isWalk_spliceAt hw r (by have := hw.1; omega) hcyc_at q
  rw [mul_comm, ← hq] at hw''; exact ⟨w'', hw''⟩

/-! ### Reachability Periodicity and Frobenius Linear Combinations -/

/-- Reachability inside a vertex subset `U` in the presence of a closed walk of length `c` at `u`
is periodic with period `c` once `t ≥ (U.card - 1) * c`. -/
theorem reachSet_periodic {n c : ℕ}
    (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2) (U : Finset (Fin n))
    {u : Fin n} (hu : u ∈ U)
    {cyc : List (Fin n)} (hcyc : IsWalk A c u u cyc) (hcycU : ∀ x ∈ cyc, x ∈ U) :
    ∀ (t q : ℕ), (U.card - 1) * c ≤ t → ∀ v : Fin n,
      (∃ w, IsWalk A (t + q * c) u v w ∧ ∀ x ∈ w, x ∈ U) ↔
        (∃ w, IsWalk A t u v w ∧ ∀ x ∈ w, x ∈ U) := by
  classical
  let R : ℕ → Finset (Fin n) := fun t ↦ U.filter fun v ↦ ∃ w, IsWalk A t u v w ∧ ∀ x ∈ w, x ∈ U
  have hR0 : R 0 = {u} := by
    ext v; simp only [R, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, w, hw, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · exact (isWalk_getElem_last hw (by have := hw.1; omega)).symm.trans
        (isWalk_getElem_zero hw (by have := hw.1; omega))
    · subst h; exact ⟨hu, [v], isWalk_refl A v, fun x hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx; exact hu⟩
  have hR_step : ∀ t, R t ⊆ R (t + c) := by
    intro t v hv; simp only [R, Finset.mem_filter] at hv ⊢; rcases hv with ⟨hvU, w, hw, hwU⟩
    have happ := isWalk_append hcyc hw; rw [Nat.add_comm c t] at happ
    exact ⟨hvU, cyc ++ w.tail, happ, isWalk_mem_append hcycU hwU⟩
  have hR_succ : ∀ t₁ t₂, R t₁ = R t₂ → R (t₁ + 1) = R (t₂ + 1) := by
    intro t₁ t₂ heq
    have hchar : ∀ t v, v ∈ R (t + 1) ↔ v ∈ U ∧ ∃ x ∈ R t, A x v = AddIdempSemiring.D2.one := by
      intro t v; simp only [R, Finset.mem_filter]
      refine ⟨fun ⟨hvU, w, hw, hwU⟩ ↦ ?_, fun ⟨hvU, x, ⟨hxU, wx, hwx, hwxU⟩, hxv⟩ ↦ ?_⟩
      · have hlen := hw.1; let x := w[t]'(by omega)
        refine ⟨hvU, x, ⟨hwU x (List.getElem_mem _), w.take (t + 1), isWalk_take hw t (by omega),
          fun z hz ↦ hwU z (List.mem_of_mem_take hz)⟩, ?_⟩
        simpa only [x, isWalk_getElem_last hw (by omega)] using hw.2.2.2 t (by omega)
      · exact ⟨hvU, wx ++ [x, v].tail, isWalk_append hwx (isWalk_single hxv),
          isWalk_mem_append hwxU fun z hz ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> [exact hxU; exact hvU]⟩
    ext v; rw [hchar t₁ v, hchar t₂ v, heq]
  have hR_shift : ∀ t₀, R t₀ = R (t₀ + c) → ∀ d, R (t₀ + d) = R (t₀ + d + c) := by
    intro t₀ h0 d; induction d with
    | zero => simpa using h0
    | succ d ih => simpa only [Nat.add_assoc, Nat.add_right_comm d 1 c] using hR_succ _ _ ih
  have hex_eq : ∃ s ≤ U.card - 1, R (s * c) = R ((s + 1) * c) := by
    by_contra hnone; push Not at hnone
    have hgrow : ∀ s ≤ U.card, 1 + s ≤ (R (s * c)).card := by
      intro s hs; induction s with
      | zero => simp [hR0]
      | succ s ih =>
        have hsub : R (s * c) ⊆ R ((s + 1) * c) := by
          simpa only [Nat.add_mul, Nat.one_mul] using hR_step (s * c)
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hnone s (by omega)⟩)
        have := ih (by omega); omega
    have hUc := hgrow U.card le_rfl
    have hsubU : (R (U.card * c)).card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ U)
    omega
  obtain ⟨s₀, hs₀, heq₀⟩ := hex_eq
  have hper : ∀ t, (U.card - 1) * c ≤ t → R t = R (t + c) := by
    intro t ht; have : s₀ * c ≤ (U.card - 1) * c := Nat.mul_le_mul_right c hs₀
    rw [show t = s₀ * c + (t - s₀ * c) by omega]
    exact hR_shift _ (by simpa only [Nat.add_mul, Nat.one_mul] using heq₀) _
  intro t q ht v
  have hRq : R (t + q * c) = R t := by
    induction q with
    | zero => simp
    | succ q ih => rw [show t + (q + 1) * c = (t + q * c) + c by ring, ← hper _ (by omega), ih]
  have hv_iff : v ∈ R (t + q * c) ↔ v ∈ R t := by rw [hRq]
  simp only [R, Finset.mem_filter] at hv_iff
  exact ⟨fun ⟨w, hw, hwU⟩ ↦ (hv_iff.mp ⟨hwU v (isWalk_mem_last hw), w, hw, hwU⟩).2,
    fun ⟨w, hw, hwU⟩ ↦ (hv_iff.mpr ⟨hwU v (isWalk_mem_last hw), w, hw, hwU⟩).2⟩

/-- Every walk inside `U` reduces by cycle excision to a simple walk of length `≤ U.card - 1`. -/
theorem exists_simple_isWalk {n : ℕ}
    (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2) (U : Finset (Fin n)) :
    ∀ (L : ℕ) {i j : Fin n} {w : List (Fin n)},
      IsWalk A L i j w → (∀ x ∈ w, x ∈ U) →
      ∃ (d : ℕ) (p : List (Fin n)), d ≤ U.card - 1 ∧ IsWalk A d i j p ∧ ∀ x ∈ p, x ∈ U := by
  intro L; induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro i j w hw hwU
    by_cases hnd : w.Nodup
    · have hcard := Finset.card_le_card (fun x hx ↦ hwU x (List.mem_toFinset.mp hx))
      rw [List.toFinset_card_of_nodup hnd, hw.1] at hcard; exact ⟨L, w, by omega, hw, hwU⟩
    · rw [List.nodup_iff_injective_getElem] at hnd
      unfold Function.Injective at hnd; push Not at hnd
      obtain ⟨t₁, t₂, heq, htne⟩ := hnd
      have h1 := t₁.isLt; have h2 := t₂.isLt; have hlen := hw.1
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact ih (L - (t₂.1 - t₁.1)) (by omega)
          (isWalk_excise hw t₁.1 t₂.1 (le_of_lt hlt) (by omega) heq)
          (isWalk_mem_excise t₁.1 t₂.1 hwU)
      · exact (htne rfl).elim
      · exact ih (L - (t₁.1 - t₂.1)) (by omega)
          (isWalk_excise hw t₂.1 t₁.1 (le_of_lt hgt) (by omega) heq.symm)
          (isWalk_mem_excise t₂.1 t₁.1 hwU)

/-- Frobenius number bound: every multiple `m` of `d = gcd(a, b)` with
`m ≥ (a / d - 1) * (b / d - 1) * d` is a nonnegative integer linear combination `x * a + y * b`. -/
theorem nat_frob_lin_comb {d a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : d = Nat.gcd a b) (hd_dvd : d ∣ m)
    (hm_ge : (a / d - 1) * (b / d - 1) * d ≤ m) :
    ∃ x y : ℕ, x * a + y * b = m := by
  have hd_pos : 0 < d := by rw [hd]; exact Nat.gcd_pos_of_pos_left b (by omega)
  have had : d ∣ a := hd ▸ Nat.gcd_dvd_left a b
  have hbd : d ∣ b := hd ▸ Nat.gcd_dvd_right a b
  let a' := a / d; let b' := b / d; let m' := m / d
  have ha'_eq : a' * d = a := Nat.div_mul_cancel had
  have hb'_eq : b' * d = b := Nat.div_mul_cancel hbd
  have hm'_eq : m' * d = m := Nat.div_mul_cancel hd_dvd
  have ha'1 : 1 ≤ a' := Nat.div_pos (Nat.le_of_dvd (by omega) had) hd_pos
  have hb'1 : 1 ≤ b' := Nat.div_pos (Nat.le_of_dvd (by omega) hbd) hd_pos
  have hcop : Nat.Coprime a' b' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg : Nat.gcd (a' * d) (b' * d) = Nat.gcd a' b' * d := Nat.gcd_mul_right a' d b'
    rw [ha'_eq, hb'_eq, ← hd] at hg
    exact Nat.eq_of_mul_eq_mul_right hd_pos (hg.symm.trans (Nat.one_mul d).symm)
  have hm'_ge : (a' - 1) * (b' - 1) ≤ m' :=
    Nat.le_of_mul_le_mul_right (by rwa [hm'_eq]) hd_pos
  by_cases hb'_eq1 : b' = 1
  · exact ⟨0, m', by rw [Nat.zero_mul, Nat.zero_add, ← hb'_eq, hb'_eq1, Nat.one_mul, hm'_eq]⟩
  · let f : Fin b' → Fin b' := fun x ↦ ⟨(x.1 * a') % b', Nat.mod_lt _ (by omega)⟩
    have hinj : Function.Injective f := by
      intro x₁ x₂ heq; have hmod : (x₁.1 * a') % b' = (x₂.1 * a') % b' := Fin.ext_iff.mp heq
      have hx1 := x₁.isLt; have hx2 := x₂.isLt
      rcases le_total x₁.1 x₂.1 with hle | hle
      · have hdvd : b' ∣ (x₂.1 * a' - x₁.1 * a') :=
          (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right a' hle)).mp hmod
        rw [← Nat.sub_mul] at hdvd
        have h0 := Nat.eq_zero_of_dvd_of_lt
          (hcop.symm.dvd_of_dvd_mul_right hdvd) (by omega : x₂.1 - x₁.1 < b')
        ext; omega
      · have hdvd : b' ∣ (x₁.1 * a' - x₂.1 * a') :=
          (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right a' hle)).mp hmod.symm
        rw [← Nat.sub_mul] at hdvd
        have h0 := Nat.eq_zero_of_dvd_of_lt
          (hcop.symm.dvd_of_dvd_mul_right hdvd) (by omega : x₁.1 - x₂.1 < b')
        ext; omega
    obtain ⟨x₀, hx₀⟩ := (Finite.injective_iff_surjective.mp hinj)
      ⟨m' % b', Nat.mod_lt _ (by omega)⟩
    have hx₀_mod : (x₀.1 * a') % b' = m' % b' := Fin.ext_iff.mp hx₀
    have hx₀_le : x₀.1 * a' ≤ m' := by
      by_contra hgt; push Not at hgt
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hx₀_mod.symm
      have hq1 : 1 ≤ q := by rcases q with _ | _ <;> omega
      have hx_ub : x₀.1 ≤ b' - 1 := by have := x₀.isLt; omega
      have hmul_ub := Nat.mul_le_mul_right a' hx_ub
      have hb_le_qb : b' ≤ b' * q := Nat.le_mul_of_pos_right b' hq1
      zify [ha'1, hb'1, le_of_lt hgt] at hm'_ge hmul_ub hq hb_le_qb; nlinarith
    obtain ⟨y₀, hy₀⟩ := (Nat.modEq_iff_dvd' hx₀_le).mp hx₀_mod
    rw [mul_comm b' y₀] at hy₀
    have hm'_comb : x₀.1 * a' + y₀ * b' = m' := by omega
    exact ⟨x₀.1, y₀, by calc
      x₀.1 * a + y₀ * b = (x₀.1 * a' + y₀ * b') * d := by rw [← ha'_eq, ← hb'_eq]; ring
      _ = m := by rw [hm'_comb, hm'_eq]⟩

/-- If closed walks at `u₀` inside `S` exist for all sufficiently large multiples of `a` and of
`b`, then they exist for all sufficiently large multiples of `Nat.gcd a b`. -/
theorem g_gen_gcd {n a b : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {S : Finset (Fin n)} {u₀ : Fin n} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (Ta : ℕ) (ha_gen : ∀ m ≥ Ta, a ∣ m → ∃ wm, IsWalk A m u₀ u₀ wm ∧ ∀ z ∈ wm, z ∈ S)
    (Tb : ℕ) (hb_gen : ∀ m ≥ Tb, b ∣ m → ∃ wm, IsWalk A m u₀ u₀ wm ∧ ∀ z ∈ wm, z ∈ S) :
    ∃ T, ∀ m ≥ T, Nat.gcd a b ∣ m → ∃ wm, IsWalk A m u₀ u₀ wm ∧ ∀ z ∈ wm, z ∈ S := by
  let Ka := (Nat.max Ta 1) * a; let Kb := (Nat.max Tb 1) * b
  have hKa1 : 1 ≤ Ka := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right Ta 1)) ha
  have hKb1 : 1 ≤ Kb := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right Tb 1)) hb
  obtain ⟨wKa, hwKa, hwKaS⟩ := ha_gen Ka
    (le_trans (le_max_left Ta 1) (Nat.le_mul_of_pos_right _ ha)) (dvd_mul_left a _)
  obtain ⟨wKb, hwKb, hwKbS⟩ := hb_gen Kb
    (le_trans (le_max_left Tb 1) (Nat.le_mul_of_pos_right _ hb)) (dvd_mul_left b _)
  let d := Nat.gcd a b; let D := Nat.gcd Ka Kb
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hD_pos : 0 < D := Nat.gcd_pos_of_pos_left Kb hKa1
  let F := (Ka / D - 1) * (Kb / D - 1) * D
  have hD_gen : ∀ m ≥ F, D ∣ m → ∃ wm, IsWalk A m u₀ u₀ wm ∧ ∀ z ∈ wm, z ∈ S := by
    intro m hm hDm
    obtain ⟨x, y, hxy⟩ := nat_frob_lin_comb hKa1 hKb1 rfl hDm hm
    obtain ⟨wx, hwx, hwx_in⟩ := isWalk_repeatClosed hwKa x
    obtain ⟨wy, hwy, hwy_in⟩ := isWalk_repeatClosed hwKb y
    have happ := isWalk_append hwx hwy; rw [hxy] at happ
    exact ⟨_, happ, isWalk_mem_append (fun z h ↦ hwKaS z (hwx_in z h))
      (fun z h ↦ hwKbS z (hwy_in z h))⟩
  let M₀ := (Nat.max (F + D * (a + b)) 1) * D
  have hM₀_ge : F + D * (a + b) ≤ M₀ :=
    le_trans (le_max_left _ 1) (Nat.le_mul_of_pos_right _ hD_pos)
  refine ⟨M₀ + Ka + Kb, fun m hm ⟨r, hr⟩ ↦ ?_⟩
  have hbez := Nat.gcd_eq_gcd_ab a b
  have hD_int_pos : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD_pos
  let qa := Int.toNat ((r : ℤ) * Nat.gcdA a b % (D : ℤ))
  let qb := Int.toNat ((r : ℤ) * Nat.gcdB a b % (D : ℤ))
  have hqa_lt : qa < D := by
    have h0 := Int.emod_nonneg ((r : ℤ) * Nat.gcdA a b) (ne_of_gt hD_int_pos)
    have h1 := Int.emod_lt_of_pos ((r : ℤ) * Nat.gcdA a b) hD_int_pos
    dsimp only [qa]; omega
  have hqb_lt : qb < D := by
    have h0 := Int.emod_nonneg ((r : ℤ) * Nat.gcdB a b) (ne_of_gt hD_int_pos)
    have h1 := Int.emod_lt_of_pos ((r : ℤ) * Nat.gcdB a b) hD_int_pos
    dsimp only [qb]; omega
  have hqa_cast : (qa : ℤ) = (r : ℤ) * Nat.gcdA a b % (D : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hD_int_pos))
  have hqb_cast : (qb : ℤ) = (r : ℤ) * Nat.gcdB a b % (D : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hD_int_pos))
  let Sa := Ka + qa * a; let Sb := Kb + qb * b
  obtain ⟨wSa, hwSa, hwSaS⟩ := ha_gen Sa
    (le_trans (le_trans (le_max_left Ta 1) (Nat.le_mul_of_pos_right _ ha)) (Nat.le_add_right _ _))
    (Nat.dvd_add (dvd_mul_left a _) (dvd_mul_left a _))
  obtain ⟨wSb, hwSb, hwSbS⟩ := hb_gen Sb
    (le_trans (le_trans (le_max_left Tb 1) (Nat.le_mul_of_pos_right _ hb)) (Nat.le_add_right _ _))
    (Nat.dvd_add (dvd_mul_left b _) (dvd_mul_left b _))
  have hSaSb_le : F + (Sa + Sb) ≤ m := by
    have hqa_a : qa * a ≤ D * a := Nat.mul_le_mul_right a (le_of_lt hqa_lt)
    have hqb_b : qb * b ≤ D * b := Nat.mul_le_mul_right b (le_of_lt hqb_lt)
    dsimp only [Sa, Sb]; zify at hM₀_ge hm hqa_a hqb_b ⊢; linarith
  have hD_dvd_rem : D ∣ (m - (Sa + Sb)) := by
    rw [← Int.natCast_dvd_natCast, Int.ofNat_sub (by omega : Sa + Sb ≤ m)]
    have hDKa : (D : ℤ) ∣ (Ka : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left Ka Kb)
    have hDKb : (D : ℤ) ∣ (Kb : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right Ka Kb)
    have hm_int : (m : ℤ) = (r : ℤ) * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by
      rw [← hbez, hr]; push_cast; ring
    have hmod_a := Int.mul_ediv_add_emod ((r : ℤ) * Nat.gcdA a b) (D : ℤ)
    have hmod_b := Int.mul_ediv_add_emod ((r : ℤ) * Nat.gcdB a b) (D : ℤ)
    rw [← hqa_cast] at hmod_a; rw [← hqb_cast] at hmod_b
    obtain ⟨k₁, hk₁⟩ := hDKa; obtain ⟨k₂, hk₂⟩ := hDKb
    refine ⟨(a : ℤ) * (((r : ℤ) * Nat.gcdA a b) / (D : ℤ)) +
      (b : ℤ) * (((r : ℤ) * Nat.gcdB a b) / (D : ℤ)) - k₁ - k₂, ?_⟩
    dsimp only [Sa, Sb]; push_cast
    rw [hm_int, hk₁, hk₂]
    linear_combination (a : ℤ) * hmod_a.symm + (b : ℤ) * hmod_b.symm
  obtain ⟨wD, hwD, hwDS⟩ := hD_gen (m - (Sa + Sb)) (by omega) hD_dvd_rem
  have happ := isWalk_append hwD (isWalk_append hwSa hwSb)
  rw [show m - (Sa + Sb) + (Sa + Sb) = m by omega] at happ
  exact ⟨_, happ, isWalk_mem_append hwDS (isWalk_mem_append hwSaS hwSbS)⟩

/-- Inductive multi-variable Frobenius linear-combination lemma over a list of positive
step sizes bounded above by `M`. -/
theorem multi_frob_list (M : ℕ) : ∀ (l : List ℕ) (d N : ℕ),
    1 ≤ d → (∀ a ∈ l, 1 ≤ a ∧ a ≤ M) →
    l.foldl Nat.gcd d ∣ N → (d - 1) * (M - 1) ≤ N →
    ∃ (x : ℕ) (q : Fin l.length → ℕ), x * d + ∑ i, q i * l[i] = N
  | [], d, N, hd, _, hdvd, _ => ⟨N / d, fun i ↦ Fin.elim0 i, by
      simp only [List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
      exact Nat.div_mul_cancel (by simpa using hdvd)⟩
  | a :: l', d, N, hd, hbounds, hdvd, hN => by
    have ha1 : 1 ≤ a := (hbounds a List.mem_cons_self).1
    have haM : a ≤ M := (hbounds a List.mem_cons_self).2
    have hM1 : 1 ≤ M := le_trans ha1 haM
    let d' := Nat.gcd d a
    have hd'1 : 1 ≤ d' := Nat.gcd_pos_of_pos_left a hd
    have hd'_d : d' ∣ d := Nat.gcd_dvd_left d a
    let K := (d / d' - 1) * (a / d' - 1) * d'
    have hdvd_fold : l'.foldl Nat.gcd d' ∣ d' := by
      have : ∀ (ls : List ℕ) (acc : ℕ), ls.foldl Nat.gcd acc ∣ acc := by
        intro ls; induction ls with
        | nil => intro acc; exact dvd_rfl
        | cons x xs ih =>
          intro acc; exact dvd_trans (ih (Nat.gcd acc x)) (Nat.gcd_dvd_left acc x)
      exact this l' d'
    have hg_dvd_K : l'.foldl Nat.gcd d' ∣ K := dvd_mul_of_dvd_right hdvd_fold _
    have hd'_dvd_K : d' ∣ K := dvd_mul_left d' _
    have hK_le : K + (d' - 1) * (M - 1) ≤ (d - 1) * (M - 1) := by
      have hd_mul : d / d' * d' = d := Nat.div_mul_cancel hd'_d
      have hdd' : (d / d' - 1) * d' = d - d' := by rw [Nat.sub_mul, Nat.one_mul, hd_mul]
      have ha_le : a / d' - 1 ≤ M - 1 :=
        Nat.sub_le_sub_right (le_trans (Nat.div_le_self a d') haM) 1
      have hd'_le_d : d' ≤ d := Nat.le_of_dvd hd hd'_d
      have hrhs : (d - d') * (M - 1) + (d' - 1) * (M - 1) = (d - 1) * (M - 1) := by
        zify [hd, hd'1, hd'_le_d, hM1]; ring
      calc K + (d' - 1) * (M - 1)
          = (d / d' - 1) * d' * (a / d' - 1) + (d' - 1) * (M - 1) := by dsimp only [K]; ring
        _ = (d - d') * (a / d' - 1) + (d' - 1) * (M - 1) := by rw [hdd']
        _ ≤ (d - d') * (M - 1) + (d' - 1) * (M - 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ ha_le) _
        _ = (d - 1) * (M - 1) := hrhs
    have hdvd_N_sub : l'.foldl Nat.gcd d' ∣ (N - K) := by
      have hfold : l'.foldl Nat.gcd d' ∣ N := by simpa [List.foldl_cons, d'] using hdvd
      exact Nat.dvd_sub hfold hg_dvd_K
    have hN_sub : (d' - 1) * (M - 1) ≤ N - K := by omega
    obtain ⟨y, q', hih⟩ := multi_frob_list M l' d' (N - K) hd'1
      (fun z hz ↦ hbounds z (List.mem_cons_of_mem a hz)) hdvd_N_sub hN_sub
    have hKy_dvd : d' ∣ (K + y * d') := dvd_add hd'_dvd_K (dvd_mul_left d' y)
    obtain ⟨x, q0, hxy⟩ := nat_frob_lin_comb hd ha1 rfl hKy_dvd (Nat.le_add_right K (y * d'))
    refine ⟨x, Fin.cases q0 (fun i ↦ q' i), ?_⟩
    have hsum_split : ∑ i : Fin (l'.length + 1), (Fin.cases q0 q' i) * (a :: l')[i] =
        q0 * a + ∑ i : Fin l'.length, q' i * l'[i] := by
      rw [Fin.univ_succ, Finset.sum_cons, Finset.sum_map]
      simp [Fin.cases_zero, Fin.cases_succ]
    dsimp only [List.length_cons]
    rw [hsum_split]
    have h1 : x * d + q0 * a = K + y * d' := hxy
    have h2 : y * d' + ∑ i : Fin l'.length, q' i * l'[i] = N - K := hih
    omega

/-- Multi-variable Frobenius linear-combination lemma over a nonempty `Finset`. -/
theorem multi_frob_finset {α : Type*} (s : Finset α)
    (g : α → ℕ) (hg1 : ∀ a ∈ s, 1 ≤ g a) (s₀ : α) (hs₀ : s₀ ∈ s)
    (M : ℕ) (hM : ∀ a ∈ s, g a ≤ M) (N : ℕ) (hdvd : (s.gcd g) ∣ N)
    (hN : (g s₀ - 1) * (M - 1) ≤ N) :
    ∃ q : α → ℕ, ∑ a ∈ s, q a * g a = N := by
  classical
  let s' := s.erase s₀
  let l := s'.toList.map g
  have hfold_dvd : l.foldl Nat.gcd (g s₀) ∣ s.gcd g := by
    have hgen : ∀ (ls : List ℕ) (acc : ℕ),
        ls.foldl Nat.gcd acc ∣ acc ∧ ∀ x ∈ ls, ls.foldl Nat.gcd acc ∣ x := by
      intro ls; induction ls with
      | nil => intro acc; exact ⟨dvd_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
      | cons x xs ih =>
        intro acc
        obtain ⟨hacc, hxs⟩ := ih (Nat.gcd acc x)
        refine ⟨dvd_trans hacc (Nat.gcd_dvd_left acc x), fun y hy ↦ ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact dvd_trans hacc (Nat.gcd_dvd_right acc y)
        · exact hxs y hy
    obtain ⟨hacc, hls⟩ := hgen l (g s₀)
    refine Finset.dvd_gcd fun b hb ↦ ?_
    by_cases hbe : b = s₀
    · rw [hbe]; exact hacc
    · exact hls (g b) (List.mem_map.mpr
        ⟨b, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hbe, hb⟩), rfl⟩)
  have hbounds : ∀ a ∈ l, 1 ≤ a ∧ a ≤ M := by
    intro a ha; rw [List.mem_map] at ha; obtain ⟨b, hb, rfl⟩ := ha
    have hbs := Finset.mem_of_mem_erase (Finset.mem_toList.mp hb)
    exact ⟨hg1 b hbs, hM b hbs⟩
  obtain ⟨x, q', hsum⟩ := multi_frob_list M l (g s₀) N (hg1 s₀ hs₀) hbounds
    (dvd_trans hfold_dvd hdvd) hN
  have hnd : s'.toList.Nodup := Finset.nodup_toList s'
  let qFin : α → ℕ := fun b ↦
    if hb : b ∈ s' then
      q' ⟨s'.toList.idxOf b, by
        rw [List.length_map]
        exact List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hb)⟩
    else 0
  have hsum_range_list : ∀ (L : List α) (f : α → ℕ), L.Nodup →
      ∑ i ∈ Finset.range L.length, (if h : i < L.length then f (L[i]'h) else 0) =
        (L.map f).sum := by
    intro L f hndL
    induction L with
    | nil => simp
    | cons a t ih =>
      have hndt : t.Nodup := (List.nodup_cons.mp hndL).2
      have hlen1 : (a :: t).length = t.length + 1 := List.length_cons
      rw [Finset.sum_congr (congrArg Finset.range hlen1) fun _ _ ↦ rfl]
      rw [Finset.sum_range_succ']
      simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
        List.map_cons, List.sum_cons, add_comm]
      congr 1
      rw [← ih hndt]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hilt : i < t.length := Finset.mem_range.mp hi
      simp [hilt, Nat.succ_lt_succ hilt]
  have hsum_list : ∑ i : Fin l.length, q' i * l[i.1] = ∑ b ∈ s', qFin b * g b := by
    have hs'_eq : s' = s'.toList.toFinset := by ext b; simp
    rw [hs'_eq, List.sum_toFinset _ hnd, ← hsum_range_list s'.toList (fun b ↦ qFin b * g b) hnd]
    rw [Finset.sum_fin_eq_sum_range]
    have hlen_l : l.length = s'.toList.length := List.length_map g
    rw [Finset.sum_congr (congrArg Finset.range hlen_l) fun _ _ ↦ rfl]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hilt : i < s'.toList.length := Finset.mem_range.mp hi
    have hil : i < l.length := by rw [hlen_l]; exact hilt
    have hi_mem : s'.toList[i]'hilt ∈ s' := Finset.mem_toList.mp (List.getElem_mem hilt)
    have hidx : s'.toList.idxOf (s'.toList[i]'hilt) = i :=
      List.Nodup.idxOf_getElem hnd i hilt
    simp only [hilt, hil, ↓reduceDIte, qFin, hi_mem, l, List.getElem_map]
    congr 2; exact Fin.ext hidx.symm
  refine ⟨fun a ↦ if a = s₀ then x else qFin a, ?_⟩
  rw [← Finset.add_sum_erase s _ hs₀]
  simp only [↓reduceIte]
  have hsum_er : ∑ a ∈ s', (if a = s₀ then x else qFin a) * g a = ∑ a ∈ s', qFin a * g a := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne : a ≠ s₀ := (Finset.mem_erase.mp ha).1
    simp [hne]
  rw [hsum_er, ← hsum_list]
  exact hsum

/-- Quadratic slack bound for multiple strongly connected components of size `≥ 2`. -/
theorem multi_scc_slack_bound {α : Type*} (C₁ C₂ : Finset α)
    (c : α → ℕ) (hc2 : ∀ a ∈ C₂, 2 ≤ c a)
    (n : ℕ) (hsum_le : ∑ a ∈ C₂, c a + C₁.card ≤ n)
    (hm2 : 2 ≤ C₂.card) (a b : α) (ha : a ∈ C₂) (hb : b ∈ C₂) (hab : a ≠ b) :
    (c a - 1) * (c b - 1) + ∑ x ∈ C₂, ((c x - 1) ^ 2 + c x) ≤
      (n - 1) ^ 2 + 1 - (C₂.card + C₁.card - 1) := by
  classical
  let m := C₂.card
  let s := C₁.card
  let D := ∑ x ∈ C₂, (c x - 1)
  have hn_ge : 2 * m + s ≤ n := by
    have h1 : 2 * m ≤ ∑ x ∈ C₂, c x := by
      have : 2 * m = ∑ _ ∈ C₂, 2 := by simp [m, mul_comm]
      rw [this]; exact Finset.sum_le_sum fun x hx ↦ hc2 x hx
    omega
  have hD_add : D + m + s ≤ n := by
    have h1 : D + m = ∑ x ∈ C₂, c x := by
      have hm_sum : m = ∑ _ ∈ C₂, 1 := by simp [m]
      rw [hm_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x hx ↦ by have := hc2 x hx; omega
    omega
  have hsum_sq_cross : ∑ x ∈ C₂, (c x - 1) ^ 2 + 2 * ((c a - 1) * (c b - 1)) ≤ D ^ 2 := by
    let C₂' := C₂.erase a
    let C₂'' := C₂'.erase b
    have hb' : b ∈ C₂' := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hD_split : D = (c a - 1) + (c b - 1) + ∑ x ∈ C₂'', (c x - 1) := by
      dsimp only [D]
      rw [← Finset.add_sum_erase C₂ (fun x ↦ c x - 1) ha,
        ← Finset.add_sum_erase C₂' (fun x ↦ c x - 1) hb', add_assoc]
    have hsq_split : ∑ x ∈ C₂, (c x - 1) ^ 2 =
        (c a - 1) ^ 2 + (c b - 1) ^ 2 + ∑ x ∈ C₂'', (c x - 1) ^ 2 := by
      rw [← Finset.add_sum_erase C₂ (fun x ↦ (c x - 1) ^ 2) ha,
        ← Finset.add_sum_erase C₂' (fun x ↦ (c x - 1) ^ 2) hb', add_assoc]
    have hR_sq : ∑ x ∈ C₂'', (c x - 1) ^ 2 ≤ (∑ x ∈ C₂'', (c x - 1)) ^ 2 := by
      induction C₂'' using Finset.induction_on with
      | empty => simp
      | @insert z t hz ih =>
        rw [Finset.sum_insert hz, Finset.sum_insert hz, add_sq]
        linarith [Nat.zero_le (2 * (c z - 1) * ∑ y ∈ t, (c y - 1)), ih]
    rw [hD_split, hsq_split]
    let R := ∑ x ∈ C₂'', (c x - 1)
    have hexp : ((c a - 1) + (c b - 1) + R) ^ 2 = (c a - 1) ^ 2 + (c b - 1) ^ 2 + R ^ 2 +
        2 * ((c a - 1) * (c b - 1)) + 2 * ((c a - 1) * R + (c b - 1) * R) := by ring
    change ∑ x ∈ C₂'', (c x - 1) ^ 2 ≤ R ^ 2 at hR_sq
    change _ ≤ ((c a - 1) + (c b - 1) + R) ^ 2
    rw [hexp]
    linarith [Nat.zero_le (2 * ((c a - 1) * R + (c b - 1) * R)), hR_sq]
  let u := m + s - 1
  have hu1 : 1 ≤ u := by omega
  have hD_le : D ≤ n - 1 - u := by omega
  have hn_lb : u + m ≤ n - 1 := by omega
  have h1 : (2 * u - 1) * (n - 1) ≥ u ^ 2 + m - 1 := by
    have hmul : (2 * u - 1) * (u + m) ≤ (2 * u - 1) * (n - 1) := Nat.mul_le_mul_left _ hn_lb
    have hu2 : 1 ≤ 2 * u := by omega
    have hum : 1 ≤ u ^ 2 + m := by
      have : 1 ≤ u ^ 2 := Nat.one_le_pow 2 u hu1
      omega
    zify [hu1, hu2, hum, show 1 ≤ n by omega] at hmul ⊢; nlinarith
  have hD_sq : D ^ 2 ≤ (n - 1 - u) ^ 2 := Nat.pow_le_pow_left hD_le 2
  have hsum_c : ∑ x ∈ C₂, c x = D + m := by
    have hm_sum : m = ∑ _ ∈ C₂, 1 := by simp [m]
    rw [hm_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ by have := hc2 x hx; omega
  rw [Finset.sum_add_distrib, hsum_c]
  have hcross1 : (c a - 1) * (c b - 1) ≤ 2 * ((c a - 1) * (c b - 1)) := by omega
  have hfinal : D ^ 2 + D + m ≤ (n - 1) ^ 2 + 1 - u := by
    have hu_n : u ≤ n - 1 := by omega
    have hn1 : 1 ≤ n := by omega
    have hu_sq : u ≤ (n - 1) ^ 2 + 1 := by
      calc u ≤ n - 1 := hu_n
        _ ≤ (n - 1) ^ 2 := Nat.le_self_pow (by omega) _
        _ ≤ (n - 1) ^ 2 + 1 := Nat.le_succ _
    have hu2 : 1 ≤ 2 * u := by omega
    have hum : 1 ≤ u ^ 2 + m := by
      have : 1 ≤ u ^ 2 := Nat.one_le_pow 2 u hu1
      omega
    zify [hu1, hu2, hum, hu_n, hn1, hu_sq] at hD_sq hD_le h1 ⊢
    nlinarith
  have hu_eq : C₂.card + C₁.card - 1 = u := rfl
  rw [hu_eq]
  omega

/-- Reachability relation induced by directed `IsWalk` over `D2`. -/
def CanReach {n : ℕ} (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2)
    (x y : Fin n) : Prop :=
  ∃ L w, IsWalk A L x y w

/-- Equivalence between `CanReach A x y` and existence of a directed walk. -/
theorem canReach_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2)
    (x y : Fin n) : CanReach A x y ↔ ∃ L w, IsWalk A L x y w :=
  Iff.rfl

/-- Mutual reachability (strong connectivity) relation over `D2`. -/
def InSameSCC {n : ℕ} (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2)
    (x y : Fin n) : Prop :=
  CanReach A x y ∧ CanReach A y x

/-- Strongly connected component containing `x` in the directed graph of `A`. -/
noncomputable def sccOf {n : ℕ} (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2)
    (x : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun y ↦ InSameSCC A x y

/-- Every vertex belongs to its own strongly connected component. -/
theorem mem_sccOf_self {n : ℕ} (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2)
    (x : Fin n) : x ∈ sccOf A x := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨0, [x], isWalk_refl A x⟩,
    ⟨0, [x], isWalk_refl A x⟩⟩

/-- Strongly connected components are invariant under membership. -/
theorem sccOf_eq_of_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2)
    {x y : Fin n} (hy : y ∈ sccOf A x) : sccOf A y = sccOf A x := by
  classical
  simp only [sccOf, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨L1, w1, hw1⟩, ⟨L2, w2, hw2⟩⟩ ↦ ?_, fun ⟨⟨L1, w1, hw1⟩, ⟨L2, w2, hw2⟩⟩ ↦ ?_⟩
  · obtain ⟨La, wa, hwa⟩ := hy.1; obtain ⟨Lb, wb, hwb⟩ := hy.2
    exact ⟨⟨La + L1, _, isWalk_append hwa hw1⟩, ⟨L2 + Lb, _, isWalk_append hw2 hwb⟩⟩
  · obtain ⟨La, wa, hwa⟩ := hy.1; obtain ⟨Lb, wb, hwb⟩ := hy.2
    exact ⟨⟨Lb + L1, _, isWalk_append hwb hw1⟩, ⟨L2 + La, _, isWalk_append hw2 hwa⟩⟩

/-- Membership in `sccOf A x` is equivalent to mutual reachability `InSameSCC A x y`. -/
@[simp] theorem mem_sccOf_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2)
    (x y : Fin n) : y ∈ sccOf A x ↔ InSameSCC A x y := by
  classical
  simp [sccOf]

/-- Characterization of `InSameSCC` as mutual `CanReach`. -/
theorem inSameSCC_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2)
    (x y : Fin n) : InSameSCC A x y ↔ CanReach A x y ∧ CanReach A y x :=
  Iff.rfl

/-- If `sccOf A x = S`, then `x ∈ S`. -/
theorem mem_of_sccOf_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2}
    {x : Fin n} {S : Finset (Fin n)} (h : sccOf A x = S) : x ∈ S :=
  h ▸ mem_sccOf_self A x

/-- Cycle extraction within a strongly connected component `S` when `cmin = |S| - 1`. -/
theorem scc_extract_S_cycles {n cmin : ℕ}
    (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2) (S : Finset (Fin n))
    {u v v_m : Fin n} (hu : u ∈ S)
    {wcm : List (Fin n)} (hwcm : IsWalk A cmin v_m v_m wcm) (hwcmS : ∀ z ∈ wcm, z ∈ S)
    (hcmin_sub1 : cmin = S.card - 1)
    (hex_simple_len : ∀ {L'} {w : List (Fin n)} (hw : IsWalk A L' u v w), (∀ z ∈ w, z ∈ S) →
      ¬ w.Nodup →
      ∃ (x y : ℕ) (hxy : x < y) (hy : y ≤ L')
        (hveq : w[x]'(by have := isWalk_length hw; omega) =
          w[y]'(by have := isWalk_length hw; omega)),
        cmin ≤ y - x ∧ y - x ≤ S.card ∧
        ((w.drop x).take (y - x + 1)).tail.Nodup ∧
        IsWalk A (y - x) (w[x]'(by have := isWalk_length hw; omega))
          (w[x]'(by have := isWalk_length hw; omega)) ((w.drop x).take (y - x + 1)))
    (L' M : ℕ) (hM : M ≤ S.card) (hL' : (M - 1) * S.card + S.card ≤ L')
    (hw0_ex : ∃ w, IsWalk A L' u v w ∧ ∀ z ∈ w, z ∈ S) :
    (∃ w, IsWalk A (L' - cmin) u v w ∧ ∀ z ∈ w, z ∈ S) ∨
    (∃ (wm cyc_m : List (Fin n)),
      (M = 0 ∨ (IsWalk A S.card v_m v_m cyc_m ∧ (∀ z ∈ cyc_m, z ∈ S) ∧ u ∈ cyc_m)) ∧
      IsWalk A (L' - M * S.card) u v wm ∧ ∀ z ∈ wm, z ∈ S) := by
  obtain ⟨w0, hw0, hw0S⟩ := hw0_ex
  have hcyc_all : ∀ {cyc : List (Fin n)}, cyc.tail.Nodup → cyc.length = S.card + 1 →
      (∀ z ∈ cyc, z ∈ S) → ∀ x ∈ S, x ∈ cyc := by
    intro cyc hnd_t hlen_c hcycS x hx
    have hsub_t : cyc.tail.toFinset ⊆ S := fun z hz ↦
      hcycS z (List.mem_of_mem_tail (List.mem_toFinset.mp hz))
    have hcard_t : cyc.tail.toFinset.card = S.card := by
      rw [List.toFinset_card_of_nodup hnd_t, List.length_tail, hlen_c]; omega
    have heq_S : cyc.tail.toFinset = S := Finset.eq_of_subset_of_card_le hsub_t (by omega)
    exact List.mem_of_mem_tail (List.mem_toFinset.mp (heq_S ▸ hx))
  have hind : ∀ k ≤ M,
      (∃ w, IsWalk A (L' - cmin) u v w ∧ ∀ z ∈ w, z ∈ S) ∨
      (∃ (wk cyc_m : List (Fin n)),
        (k = 0 ∨ (IsWalk A S.card v_m v_m cyc_m ∧ (∀ z ∈ cyc_m, z ∈ S) ∧ u ∈ cyc_m)) ∧
        IsWalk A (L' - k * S.card) u v wk ∧ ∀ z ∈ wk, z ∈ S) := by
    intro k; induction k with
    | zero => intro _; exact Or.inr ⟨w0, wcm, Or.inl rfl, by simpa using hw0, hw0S⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with hdone | ⟨wk, cyc_m, hopt, hwk, hwkS⟩
      · exact Or.inl hdone
      · have hk_le : k ≤ M - 1 := by omega
        have hsub_k : k * S.card + S.card ≤ L' := by
          have : k * S.card ≤ (M - 1) * S.card := Nat.mul_le_mul_right _ hk_le
          omega
        have hnd_k : ¬ wk.Nodup := by
          intro hnd
          have hc := Finset.card_le_card (fun x hx ↦ hwkS x (List.mem_toFinset.mp hx))
          rw [List.toFinset_card_of_nodup hnd, isWalk_length hwk] at hc; omega
        obtain ⟨x, y, hxy, hy, hveq, hc_ge, hc_le, htail_nd, hsub⟩ :=
          hex_simple_len hwk hwkS hnd_k
        have hex_wk := isWalk_excise hwk x y (le_of_lt hxy) hy hveq
        have hex_wkS := isWalk_mem_excise x y hwkS
        by_cases hc_cmin : y - x = cmin
        · rw [hc_cmin] at hex_wk
          have hlen_ok : k * S.card + (L' - k * S.card - cmin) = L' - cmin := by omega
          rcases hopt with rfl | ⟨hcycm, hcycmS, hu_cycm⟩
          · have h0_ok : L' - 0 * S.card - cmin = L' - cmin := by simp
            exact Or.inl ⟨_, by rwa [h0_ok] at hex_wk, hex_wkS⟩
          · obtain ⟨ru, hru, hru_eq⟩ := List.mem_iff_getElem.mp hu_cycm
            have hru_le : ru ≤ S.card := by have := isWalk_length hcycm; omega
            obtain ⟨cyc_u, hcyc_u, hcyc_u_mem, _⟩ := isWalk_rotate_closed hcycm ru hru_le
            rw [hru_eq] at hcyc_u
            obtain ⟨cyc_uk, hcyc_uk, hcyc_uk_mem⟩ := isWalk_repeatClosed hcyc_u k
            have happ := isWalk_append hcyc_uk hex_wk; rw [hlen_ok] at happ
            exact Or.inl ⟨_, happ,
              isWalk_mem_append (fun z h ↦ hcycmS z (hcyc_u_mem z (hcyc_uk_mem z h))) hex_wkS⟩
        · have hc_eqS : y - x = S.card := by omega
          have hsub0 : IsWalk A S.card (wk[x]'(by have := isWalk_length hwk; omega))
              (wk[x]'(by have := isWalk_length hwk; omega)) ((wk.drop x).take (y - x + 1)) := by
            convert hsub using 1; exact hc_eqS.symm
          rw [hc_eqS] at hex_wk
          rw [show L' - k * S.card - S.card = L' - (k + 1) * S.card by
            rw [Nat.add_mul, Nat.one_mul]; omega] at hex_wk
          have hsubS : ∀ z ∈ (wk.drop x).take (y - x + 1), z ∈ S := fun z hz ↦
            hwkS z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
          have hvm_in : v_m ∈ (wk.drop x).take (y - x + 1) :=
            hcyc_all htail_nd (isWalk_length hsub0) hsubS v_m (hwcmS v_m (isWalk_mem_zero hwcm))
          have hu_in : u ∈ (wk.drop x).take (y - x + 1) :=
            hcyc_all htail_nd (isWalk_length hsub0) hsubS u hu
          obtain ⟨rvm, hrvm, hrvm_eq⟩ := List.mem_iff_getElem.mp hvm_in
          have hrvm_le : rvm ≤ S.card := by have := isWalk_length hsub0; omega
          obtain ⟨cyc_vm, hcyc_vm, hcyc_vm_mem, hcyc_vm_mem'⟩ :=
            isWalk_rotate_closed hsub0 rvm hrvm_le
          rw [hrvm_eq] at hcyc_vm
          have hu_cyc_vm : u ∈ cyc_vm := hcyc_vm_mem' u hu_in
          exact Or.inr ⟨_, cyc_vm, Or.inr ⟨hcyc_vm, fun z hz ↦ hsubS z (hcyc_vm_mem z hz),
            hu_cyc_vm⟩, hex_wk, hex_wkS⟩
  exact hind M le_rfl

/-- Single-step contraction by `cmin = |S| - 1` from walks of length
`≥ (|S| - 1)^2 + 1 + |S| * cmin`. -/
theorem scc_step_sub1 {n cmin : ℕ}
    (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2) (S : Finset (Fin n))
    {u v v_m : Fin n} (hu : u ∈ S)
    {wcm : List (Fin n)} (hwcm : IsWalk A cmin v_m v_m wcm) (hwcmS : ∀ z ∈ wcm, z ∈ S)
    (hcmin_sub1 : cmin = S.card - 1)
    (hex_simple_len : ∀ {L'} {w : List (Fin n)} (hw : IsWalk A L' u v w), (∀ z ∈ w, z ∈ S) →
      ¬ w.Nodup →
      ∃ (x y : ℕ) (hxy : x < y) (hy : y ≤ L')
        (hveq : w[x]'(by have := isWalk_length hw; omega) =
          w[y]'(by have := isWalk_length hw; omega)),
        cmin ≤ y - x ∧ y - x ≤ S.card ∧
        ((w.drop x).take (y - x + 1)).tail.Nodup ∧
        IsWalk A (y - x) (w[x]'(by have := isWalk_length hw; omega))
          (w[x]'(by have := isWalk_length hw; omega)) ((w.drop x).take (y - x + 1)))
    (L' : ℕ) (hL' : (S.card - 1) ^ 2 + 1 + S.card * cmin ≤ L')
    (hw0_ex : ∃ w, IsWalk A L' u v w ∧ ∀ z ∈ w, z ∈ S) :
    ∃ w, IsWalk A (L' - cmin) u v w ∧ ∀ z ∈ w, z ∈ S := by
  have hScard1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, hu⟩
  have hL_M : (S.card - 1) * S.card + S.card ≤ L' := by
    rw [hcmin_sub1] at hL'; zify [hScard1] at hL' ⊢; nlinarith
  rcases scc_extract_S_cycles A S hu hwcm hwcmS hcmin_sub1 hex_simple_len
    L' S.card le_rfl hL_M hw0_ex with hdone | ⟨wm, cyc_m, hopt, hwm, hwmS⟩
  · exact hdone
  · rcases hopt with h0 | ⟨hcycm, hcycmS, hu_cycm⟩
    · exact absurd h0 (by omega)
    · obtain ⟨ru, hru, hru_eq⟩ := List.mem_iff_getElem.mp hu_cycm
      have hru_le : ru ≤ S.card := by have := isWalk_length hcycm; omega
      obtain ⟨cyc_u, hcyc_u, hcyc_u_mem, hcyc_u_mem'⟩ := isWalk_rotate_closed hcycm ru hru_le
      rw [hru_eq] at hcyc_u
      have hvm_cycu : v_m ∈ cyc_u := hcyc_u_mem' v_m (isWalk_mem_zero hcycm)
      obtain ⟨rv, hrv, hrv_eq⟩ := List.mem_iff_getElem.mp hvm_cycu
      have hrv_le : rv ≤ S.card := by have := isWalk_length hcyc_u; omega
      have hp1 := isWalk_take hcyc_u rv hrv_le
      have hp2 := isWalk_drop hcyc_u rv hrv_le
      rw [hrv_eq] at hp1 hp2
      obtain ⟨wrep, hwrep, hwrepS⟩ := isWalk_repeatClosed hwcm (S.card - 1)
      have hloop := isWalk_append (isWalk_append hp1 hwrep) hp2
      have hfull := isWalk_append hloop hwm
      have hlen_exact : (rv + (S.card - 1) * cmin + (S.card - rv)) +
          (L' - S.card * S.card) = L' - cmin := by
        have hsub_sq : S.card * S.card ≤ L' := by
          rw [hcmin_sub1] at hL'; zify [hScard1] at hL' ⊢; nlinarith
        have hsub_cm : cmin ≤ L' := by
          rw [hcmin_sub1] at hL' ⊢; zify [hScard1] at hL' ⊢; nlinarith
        rw [hcmin_sub1] at hL' hsub_cm ⊢
        zify [hScard1, hrv_le, hsub_sq, hsub_cm] at hL' ⊢; nlinarith
      rw [hlen_exact] at hfull
      exact ⟨_, hfull, isWalk_mem_append
        (isWalk_mem_append
          (isWalk_mem_append (fun z h ↦ hcycmS z (hcyc_u_mem z (List.mem_of_mem_take h)))
            (fun z h ↦ hwcmS z (hwrepS z h)))
          (fun z h ↦ hcycmS z (hcyc_u_mem z (List.mem_of_mem_drop h)))) hwmS⟩

/-- Downward contraction of `q ≤ |S|` steps of `cmin = |S| - 1` above `(S.card - 1)^2 + 1`. -/
theorem scc_down_small {n cmin : ℕ}
    (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2) (S : Finset (Fin n))
    {u v v_m : Fin n} (hu : u ∈ S) (hv : v ∈ S) (hcmin1 : 1 ≤ cmin)
    {wcm : List (Fin n)} (hwcm : IsWalk A cmin v_m v_m wcm) (hwcmS : ∀ z ∈ wcm, z ∈ S)
    (hwcm_tail_nd : wcm.tail.Nodup)
    (hm3 : 3 ≤ S.card) (hcmin_sub1 : cmin = S.card - 1)
    (hcmin_min : ∀ {c} {x : Fin n} {wc : List (Fin n)},
      1 ≤ c → IsWalk A c x x wc → (∀ z ∈ wc, z ∈ S) → cmin ≤ c)
    (hex_simple_len : ∀ {L'} {w : List (Fin n)} (hw : IsWalk A L' u v w), (∀ z ∈ w, z ∈ S) →
      ¬ w.Nodup →
      ∃ (x y : ℕ) (hxy : x < y) (hy : y ≤ L')
        (hveq : w[x]'(by have := isWalk_length hw; omega) =
          w[y]'(by have := isWalk_length hw; omega)),
        cmin ≤ y - x ∧ y - x ≤ S.card ∧
        ((w.drop x).take (y - x + 1)).tail.Nodup ∧
        IsWalk A (y - x) (w[x]'(by have := isWalk_length hw; omega))
          (w[x]'(by have := isWalk_length hw; omega)) ((w.drop x).take (y - x + 1)))
    (b : ℕ) (hb : (S.card - 1) ^ 2 + 1 ≤ b) :
    ∀ q ≤ S.card,
      (∃ w, IsWalk A (b + q * cmin) u v w ∧ ∀ z ∈ w, z ∈ S) →
      ∃ w, IsWalk A b u v w ∧ ∀ z ∈ w, z ∈ S := by
  classical
  have hsplice_cmin : ∀ {L_w} (m_rep : ℕ) {w : List (Fin n)},
      1 ≤ L_w → IsWalk A L_w u v w → (∀ z ∈ w, z ∈ S) →
      ∃ w', IsWalk A (L_w + m_rep * cmin) u v w' ∧ ∀ z ∈ w', z ∈ S := by
    intro L_w m_rep w hLw1 hw hwS
    by_cases hvm : v_m ∈ w
    · obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hvm
      have hidx_le : idx ≤ L_w := by have := isWalk_length hw; omega
      have hwcm_at : IsWalk A cmin (w[idx]'hidx) (w[idx]'hidx) wcm := by rwa [hidx_eq]
      obtain ⟨w', hw', hw'S⟩ := isWalk_spliceAt hw idx hidx_le hwcm_at m_rep
      exact ⟨w', hw', fun z hz ↦ (hw'S z hz).elim (hwS z) (hwcmS z)⟩
    · by_cases hLw_cmin : cmin ≤ L_w
      · have hnd_w : ¬ w.Nodup := by
          intro hnd
          have hsub_er : w.toFinset ⊆ S.erase v_m := fun z hz ↦
            Finset.mem_erase.mpr ⟨fun heq ↦ hvm (heq ▸ List.mem_toFinset.mp hz),
              hwS z (List.mem_toFinset.mp hz)⟩
          have hc := Finset.card_le_card hsub_er
          rw [List.toFinset_card_of_nodup hnd, isWalk_length hw,
            Finset.card_erase_of_mem (hwcmS v_m (isWalk_mem_zero hwcm))] at hc
          omega
        obtain ⟨x, y, hxy, hy, hveq, hc_ge, _, htail_nd, hsub⟩ := hex_simple_len hw hwS hnd_w
        have hc_eq : y - x = cmin := by
          have hsub_er : ((w.drop x).take (y - x + 1)).tail.toFinset ⊆ S.erase v_m := fun z hz ↦
            have hzm : z ∈ w := List.mem_of_mem_drop (List.mem_of_mem_take
              (List.mem_of_mem_tail (List.mem_toFinset.mp hz)))
            Finset.mem_erase.mpr ⟨fun heq ↦ hvm (heq ▸ hzm), hwS z hzm⟩
          have hc := Finset.card_le_card hsub_er
          rw [List.toFinset_card_of_nodup htail_nd, List.length_tail, isWalk_length hsub,
            Finset.card_erase_of_mem (hwcmS v_m (isWalk_mem_zero hwcm))] at hc
          omega
        rw [hc_eq] at hsub
        obtain ⟨w', hw', hw'S⟩ := isWalk_spliceAt hw x (by omega) hsub m_rep
        exact ⟨w', hw', fun z hz ↦ (hw'S z hz).elim (hwS z) fun hz2 ↦
          hwS z (List.mem_of_mem_drop (List.mem_of_mem_take hz2))⟩
      · by_cases huv : u = v
        · subst huv
          have := hcmin_min hLw1 hw hwS; omega
        · have hsub_wcm : wcm.tail.toFinset ⊆ S := fun z hz ↦
            hwcmS z (List.mem_of_mem_tail (List.mem_toFinset.mp hz))
          have hcard_diff : (S \ wcm.tail.toFinset).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub_wcm,
              List.toFinset_card_of_nodup hwcm_tail_nd, List.length_tail,
              isWalk_length hwcm]
            omega
          have hu_or_v : u ∈ wcm ∨ v ∈ wcm := by
            by_contra hnone; push Not at hnone
            have hu_d : u ∈ S \ wcm.tail.toFinset := Finset.mem_sdiff.mpr ⟨hu, fun h ↦
              hnone.1 (List.mem_of_mem_tail (List.mem_toFinset.mp h))⟩
            have hv_d : v ∈ S \ wcm.tail.toFinset := Finset.mem_sdiff.mpr ⟨hv, fun h ↦
              hnone.2 (List.mem_of_mem_tail (List.mem_toFinset.mp h))⟩
            exact huv (Finset.card_le_one.mp (by omega) u hu_d v hv_d)
          rcases hu_or_v with hu_wcm | hv_wcm
          · obtain ⟨ru, hru, hru_eq⟩ := List.mem_iff_getElem.mp hu_wcm
            have hru_le : ru ≤ cmin := by have := isWalk_length hwcm; omega
            obtain ⟨cycu, hcycu, hcycuS, _⟩ := isWalk_rotate_closed hwcm ru hru_le
            rw [hru_eq] at hcycu
            obtain ⟨wrep, hwrep, hwrepS⟩ := isWalk_repeatClosed hcycu m_rep
            have happ := isWalk_append hwrep hw; rw [Nat.add_comm] at happ
            exact ⟨_, happ, isWalk_mem_append (fun z h ↦ hwcmS z (hcycuS z (hwrepS z h))) hwS⟩
          · obtain ⟨rv, hrv, hrv_eq⟩ := List.mem_iff_getElem.mp hv_wcm
            have hrv_le : rv ≤ cmin := by have := isWalk_length hwcm; omega
            obtain ⟨cycv, hcycv, hcycvS, _⟩ := isWalk_rotate_closed hwcm rv hrv_le
            rw [hrv_eq] at hcycv
            obtain ⟨wrep, hwrep, hwrepS⟩ := isWalk_repeatClosed hcycv m_rep
            exact ⟨_, isWalk_append hw hwrep,
              isWalk_mem_append hwS (fun z h ↦ hwcmS z (hcycvS z (hwrepS z h)))⟩
  intro q; induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq ⟨w0, hw0, hw0S⟩
    rcases q with _ | q
    · simp only [Nat.zero_mul, Nat.add_zero] at hw0; exact ⟨w0, hw0, hw0S⟩
    · let L' := b + (q + 1) * cmin
      have hL_M : (cmin - 1) * S.card + S.card ≤ L' := by
        dsimp only [L']; rw [hcmin_sub1, Nat.sub_sub]
        zify [show 1 ≤ S.card by omega, show 2 ≤ S.card by omega] at hb ⊢; nlinarith
      rcases scc_extract_S_cycles A S hu hwcm hwcmS hcmin_sub1 hex_simple_len
        L' cmin (by omega) hL_M ⟨w0, hw0, hw0S⟩ with hdone | ⟨wm, _, _, hwm, hwmS⟩
      · have hLsub : L' - cmin = b + q * cmin := by
          dsimp only [L']; rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hLsub] at hdone; exact ih q (by omega) (by omega) hdone
      · have hsub_cm : cmin * S.card ≤ L' := by
          dsimp only [L']; rw [hcmin_sub1]
          zify [show 1 ≤ S.card by omega] at hb ⊢; nlinarith
        have hLwm1 : 1 ≤ L' - cmin * S.card := by
          dsimp only [L', hsub_cm] at hsub_cm ⊢; rw [hcmin_sub1] at hsub_cm ⊢
          zify [show 1 ≤ S.card by omega, hsub_cm] at hb ⊢; nlinarith
        obtain ⟨wb, hwb, hwbS⟩ := hsplice_cmin (S.card - (q + 1)) hLwm1 hwm hwmS
        have hlen_b : (L' - cmin * S.card) + (S.card - (q + 1)) * cmin = b := by
          dsimp only [L'] at hsub_cm ⊢; rw [hcmin_sub1] at hsub_cm ⊢
          zify [show 1 ≤ S.card by omega, show q + 1 ≤ S.card by omega, hsub_cm] at hb ⊢
          nlinarith
        rw [hlen_b] at hwb; exact ⟨wb, hwb, hwbS⟩

end Papers.arxiv_2607_09677
