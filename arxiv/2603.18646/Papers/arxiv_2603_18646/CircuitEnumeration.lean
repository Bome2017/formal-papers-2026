module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Constructing orientable and negative orientable sequences with asymptotically optimal
   period", arXiv:2603.18646, https://arxiv.org/abs/2603.18646. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2603_18646.CircuitPartition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negasymmetric Circuit Enumeration and Cardinality Lower Bound for `X_k(n - 1)`

Formalizes Section 4 of Chris J. Mitchell and Peter R. Wild, *"Constructing orientable and negative
orientable sequences with asymptotically optimal period"* (`arXiv:2603.18646v2`,
`Adding_tuples_260814_w_bbl.tex:766–1209`): stratification `N_i(n, k)`, edge bounds on
non-negasymmetric middle edges, odd- and even-`n` enumerations, and the enlarged edge-set bound
`s_k(n - 1)`.

Formalization note (`arXiv:2603.18646v2`, `Adding_tuples_260814_w_bbl.tex:1172, 1182`):
`sBound_of_odd` proves the repaired `+ 1` sign inside `\delta (n (k^{(n - 1) / 2} - 1) + 1)`
(`erratum_sBound_odd_sign_typo` refutes `- 1` at `k = 3, n = 3`), and
`sBound_le_ncard_of_isEnlargedEdgeSet` holds for all `t ≥ 0`.
-/

public section

namespace Papers.arxiv_2603_18646

open Finset Function

/-! ### Private periodicity, modular-symmetry, and cardinality helpers -/

section Helpers

private lemma cyclicShift_comm {α : Type*} {n : ℕ} (r₁ r₂ : ℕ) (a : Fin n → α) :
    cyclicShift r₁ (cyclicShift r₂ a) = cyclicShift r₂ (cyclicShift r₁ a) := by
  rw [← cyclicShift_add, ← cyclicShift_add, add_comm]

private lemma cyclicShift_neg_tupleReverse_cyclicShift {k n : ℕ} (t : ℕ) (a : Fin n → ZMod k) :
    cyclicShift t (-tupleReverse (cyclicShift t a)) = -tupleReverse a := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show t + 1 = 1 + t by omega, cyclicShift_add 1 t a, add_comm 1 t, cyclicShift_add t 1,
      cyclicShift_one_neg_tupleReverse_cyclicShift_one, ih]

private lemma apply_eq_mod_of_cyclicShift_eq {α : Type*} {n c : ℕ}
    {a : Fin n → α} (ha : cyclicShift c a = a) (j : Fin n) :
    a j = a ⟨j.1 % c, Nat.lt_of_le_of_lt (Nat.mod_le j.1 c) j.2⟩ := by
  have : NeZero n := ⟨fun h0 ↦ Fin.elim0 (h0 ▸ j)⟩
  suffices ∀ q (hq : j.1 % c + c * q < n),
      a ⟨j.1 % c, Nat.lt_of_le_of_lt (Nat.mod_le j.1 c) j.2⟩ = a ⟨j.1 % c + c * q, hq⟩ from
    (congrArg a (Fin.ext (Nat.mod_add_div j.1 c).symm)).trans
      (this (j.1 / c) ((Nat.mod_add_div j.1 c).symm ▸ j.2)).symm
  intro q; induction q with
  | zero => intro _; exact congrArg a (Fin.ext (by simp))
  | succ q ih =>
    intro hq; have hq' : j.1 % c + c * q < n := by rw [Nat.mul_succ] at hq; omega
    have hsh := congrFun ha ⟨j.1 % c + c * q, hq'⟩; rw [cyclicShift_apply_mod] at hsh
    exact (ih hq').trans (hsh.symm.trans (congrArg a (Fin.ext (by
      dsimp only; rw [Nat.mul_succ] at hq ⊢; rw [Nat.add_assoc, Nat.mod_eq_of_lt hq]))))

private lemma finite_circuitEdges {α : Type*} {n : ℕ} (C : Necklace α n) :
    (circuitEdges C).Finite :=
  Set.finite_of_ncard_ne_zero (by rw [ncard_circuitEdges]; exact (circuitPeriod_pos C).ne')

private lemma tuplePeriod_prefix_eq {α : Type*} {n c : ℕ} (hn : 0 < n) (a : Fin n → α)
    (hc : tuplePeriod a = c) :
    tuplePeriod (fun i : Fin c ↦
      a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_dvd hn (hc ▸ tuplePeriod_dvd_len a))⟩) = c := by
  subst hc; set c := tuplePeriod a
  have hc_pos : 0 < c := tuplePeriod_pos a; have hcn : c ∣ n := tuplePeriod_dvd_len a
  have : NeZero n := ⟨hn.ne'⟩; have : NeZero c := ⟨hc_pos.ne'⟩
  let ac : Fin c → α := fun i ↦ a ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_dvd hn hcn)⟩
  have hmod : ∀ j : Fin n, a j = ac ⟨j.1 % c, Nat.mod_lt j.1 hc_pos⟩ := fun j ↦
    apply_eq_mod_of_cyclicShift_eq ((tuplePeriod_dvd_iff a c).mp dvd_rfl) j
  refine Nat.dvd_antisymm (tuplePeriod_dvd_len ac) ((tuplePeriod_dvd_iff a _).mpr ?_)
  ext j; rw [cyclicShift_apply_mod, hmod, hmod j]
  have h1 := congrFun ((tuplePeriod_dvd_iff ac _).mp dvd_rfl) ⟨j.1 % c, Nat.mod_lt j.1 hc_pos⟩
  rw [cyclicShift_apply_mod] at h1
  exact (congrArg ac (Fin.ext (by
    dsimp only; rw [Nat.mod_mod_of_dvd _ hcn, Nat.mod_add_mod]))).trans h1

private lemma odd_dvd_of_dvd_pow_two_mul {d t m : ℕ} (hd : Odd d) (hdvd : d ∣ 2 ^ t * m) : d ∣ m :=
  ((Nat.coprime_two_right.mpr hd).pow_right t).dvd_of_dvd_mul_left hdvd

private lemma mod_eq_of_add_mod_eq {c x y z : ℕ} (h : (x + y) % c = (x + z) % c) :
    y % c = z % c := Nat.ModEq.add_left_cancel' x h

private lemma exists_add_mod_eq {c r x : ℕ} (hc : 0 < c) : ∃ j < c, (r + j) % c = x % c := by
  refine ⟨(x + (c - r % c)) % c, Nat.mod_lt _ hc, ?_⟩
  have := Nat.mod_add_div r c; have := Nat.mod_lt r hc
  rw [Nat.add_mod_mod, show r + (x + (c - r % c)) = x + c * (r / c + 1) by
    rw [Nat.mul_succ]; omega, Nat.add_mul_mod_self_left]

private lemma cyclicShift_eq_of_two_neg_syms {k c : ℕ} [NeZero c] {f : Fin c → ZMod k}
    {A B d : ℕ} (hd : (A + d) % c = B % c)
    (hA : ∀ x y : ℕ, (x + y) % c = A % c →
      f ⟨x % c, Nat.mod_lt _ (NeZero.pos c)⟩ = -f ⟨y % c, Nat.mod_lt _ (NeZero.pos c)⟩)
    (hB : ∀ x y : ℕ, (x + y) % c = B % c →
      f ⟨x % c, Nat.mod_lt _ (NeZero.pos c)⟩ = -f ⟨y % c, Nat.mod_lt _ (NeZero.pos c)⟩) :
    cyclicShift d f = f := by
  ext i; rw [cyclicShift_apply_mod]
  obtain ⟨y, _, hy⟩ := exists_add_mod_eq (r := i.1) (x := A) (NeZero.pos c)
  rw [hB (i.1 + d) y (by rw [show i.1 + d + y = i.1 + y + d by omega, Nat.add_mod, hy,
    ← Nat.add_mod, hd]), ← hA i.1 y hy]
  exact congrArg f (Fin.ext (Nat.mod_eq_of_lt i.2))

private lemma mod_rev_index_eq {c r M j₀ x y A : ℕ} (hj₀ : j₀ < M)
    (hrj : (r + j₀) % c = x % c) (hA : (2 * r + M - 1) % c = A % c)
    (hxy : (x + y) % c = A % c) : (r + (M - 1 - j₀)) % c = y % c := by
  have hm1 := mod_eq_of_add_mod_eq (c := c) (x := x % c) (y := (r + (M - 1 - j₀)) % c)
    (z := y % c) (by rw [← hrj, Nat.mod_add_mod, Nat.add_mod_mod,
      show r + j₀ + (r + (M - 1 - j₀)) = 2 * r + M - 1 by omega,
      hA, ← hxy, hrj, Nat.mod_add_mod, Nat.add_mod_mod])
  rwa [Nat.mod_mod, Nat.mod_mod] at hm1

private lemma mod_sym_of_isNegasymmetricTuple_le {k c len : ℕ} (hc : 0 < c) (hcle : c ≤ len)
    {g : Fin c → ZMod k} {r A : ℕ}
    (hf : IsNegasymmetricTuple (fun j : Fin len ↦ g ⟨(r + j.1) % c, Nat.mod_lt _ hc⟩))
    (hA : (2 * r + len - 1) % c = A % c) (x y : ℕ) (hxy : (x + y) % c = A % c) :
    g ⟨x % c, Nat.mod_lt _ hc⟩ = -g ⟨y % c, Nat.mod_lt _ hc⟩ := by
  obtain ⟨j₀, hj₀_lt, hrj⟩ := exists_add_mod_eq (r := r) (x := x) hc
  have h1 := isNegasymmetricTuple_iff_forall.mp hf ⟨j₀, Nat.lt_of_lt_of_le hj₀_lt hcle⟩
  have hy := mod_rev_index_eq (Nat.lt_of_lt_of_le hj₀_lt hcle) hrj hA hxy
  refine (congrArg g (Fin.ext hrj.symm)).trans
    (h1.trans (congrArg Neg.neg (congrArg g (Fin.ext ?_))))
  simp only [Fin.val_rev]; simpa [show len - (j₀ + 1) = len - 1 - j₀ by omega] using hy

private lemma mod_sym_of_isNegasymmetricTuple_pred {k c : ℕ} (hc : 2 ≤ c)
    {g : Fin c → ZMod k} {r : ℕ}
    (hf : IsNegasymmetricTuple (fun j : Fin (c - 1) ↦ g ⟨(r + j.1) % c, Nat.mod_lt _ (by omega)⟩))
    (hlast : g ⟨(r + (c - 1)) % c, Nat.mod_lt _ (by omega)⟩ =
      -g ⟨(r + (c - 1)) % c, Nat.mod_lt _ (by omega)⟩) (x y : ℕ)
    (hxy : (x + y) % c = (2 * r + c - 2) % c) :
    g ⟨x % c, Nat.mod_lt _ (by omega)⟩ = -g ⟨y % c, Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨j₀, hj₀_lt, hrj⟩ := exists_add_mod_eq (r := r) (x := x) (by omega : 0 < c)
  by_cases hlt : j₀ < c - 1
  · have h1 := isNegasymmetricTuple_iff_forall.mp hf ⟨j₀, hlt⟩
    have hy := mod_rev_index_eq hlt hrj (congrArg (· % c) (by omega : 2 * r + (c - 1) - 1 =
      2 * r + c - 2)) hxy
    exact (congrArg g (Fin.ext hrj.symm)).trans (h1.trans (congrArg Neg.neg (congrArg g (Fin.ext (by
      dsimp only; rw [Fin.val_rev, show c - 1 - (j₀ + 1) = c - 1 - 1 - j₀ by omega]; exact hy)))))
  · have hx_eq : x % c = (r + (c - 1)) % c := by rw [← hrj, show j₀ = c - 1 by omega]
    have hy_eq : y % c = (r + (c - 1)) % c := by
      have hm1 := mod_eq_of_add_mod_eq (c := c) (x := (r + (c - 1)) % c)
        (y := y % c) (z := (r + (c - 1)) % c) (by
          rw [← hx_eq, Nat.mod_add_mod, Nat.add_mod_mod, hxy, hx_eq, Nat.mod_add_mod,
            Nat.add_mod_mod, show r + (c - 1) + (r + (c - 1)) = (2 * r + c - 2) + c by omega,
            Nat.add_mod_right])
      rwa [Nat.mod_mod, Nat.mod_mod] at hm1
    exact (congrArg g (Fin.ext hx_eq)).trans (hlast.trans (congrArg Neg.neg (congrArg g
      (Fin.ext hy_eq.symm))))

private lemma pseudoweight_split_last {k c : ℕ} (hc : 0 < c) (f : Fin c → ZMod k) (r : ℕ) :
    pseudoweight (cyclicShift r f) =
      pseudoweight (fun j : Fin (c - 1) ↦ f ⟨(r + j.1) % c, Nat.mod_lt _ hc⟩) +
        symbolPseudoweight k (f ⟨(r + (c - 1)) % c, Nat.mod_lt _ hc⟩) := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have : NeZero (c' + 1) := ⟨by omega⟩
  rw [pseudoweight_def, pseudoweight_def, Fin.sum_univ_castSucc]
  exact congrArg₂ (· + symbolPseudoweight k ·) (Finset.sum_congr rfl fun j _ ↦ by
    rw [cyclicShift_apply_mod]
    exact congrArg (symbolPseudoweight k ∘ f) (Fin.ext (by simp [Nat.add_comm])))
    (by rw [cyclicShift_apply_mod]; exact congrArg f (Fin.ext (by simp [Nat.add_comm])))

private lemma disjoint_toFinset_of_disjoint {α : Type*} {s t : Set α}
    (hs : s.Finite) (ht : t.Finite) (hd : Disjoint s t) : Disjoint hs.toFinset ht.toFinset :=
  Finset.disjoint_left.mpr fun _ hx hy ↦
    Set.disjoint_left.mp hd ((Set.Finite.mem_toFinset _).mp hx) ((Set.Finite.mem_toFinset _).mp hy)

private lemma mul_sub_one_add_self {c q : ℕ} (hq : 0 < q) : c + c * (q - 1) = c * q := by
  cases q with | zero => omega | succ q => simp [Nat.mul_succ]; ring

private lemma ncard_eq_card_toFinset {α : Type*} [Finite α] (s : Set α) :
    s.ncard = s.toFinite.toFinset.card := Set.ncard_eq_toFinset_card s s.toFinite

private lemma ncard_image_of_injOn' {α β : Type*} {f : α → β} {s : Set α}
    (hs : s.Finite) (hinj : Set.InjOn f s) : (f '' s).ncard = s.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card _ (hs.image f), Set.ncard_eq_toFinset_card _ hs,
    show (hs.image f).toFinset = hs.toFinset.image f by ext b; simp]
  exact Finset.card_image_of_injOn fun x hx y hy hxy ↦
    hinj ((Set.Finite.mem_toFinset _).mp hx) ((Set.Finite.mem_toFinset _).mp hy) hxy

private lemma ncard_biUnion_disjoint {α β : Type*} (S : Finset α) (f : α → Set β)
    (hfin : ∀ x, (f x).Finite) (hdisj : (S : Set α).PairwiseDisjoint f) :
    (⋃ x ∈ (S : Set α), f x).ncard = ∑ x ∈ S, (f x).ncard := by
  classical
  have hfinU : (⋃ x ∈ (S : Set α), f x).Finite := S.finite_toSet.biUnion fun x _ ↦ hfin x
  rw [Set.ncard_eq_toFinset_card _ hfinU,
    show hfinU.toFinset = S.biUnion (fun x ↦ (hfin x).toFinset) by ext a; simp,
    Finset.card_biUnion fun x hx y hy hne ↦ disjoint_toFinset_of_disjoint _ _ (hdisj hx hy hne)]
  exact Finset.sum_congr rfl fun x _ ↦ (Set.ncard_eq_toFinset_card _ (hfin x)).symm

private lemma ncard_biUnion_circuitEdges {α : Type*} {n : ℕ} (S : Finset (Necklace α n)) :
    (⋃ C ∈ (S : Set (Necklace α n)), circuitEdges C).ncard = ∑ C ∈ S, circuitPeriod C := by
  rw [ncard_biUnion_disjoint S circuitEdges finite_circuitEdges
    (fun _ _ _ _ hne ↦ disjoint_circuitEdges_of_ne hne)]
  exact Finset.sum_congr rfl fun C _ ↦ ncard_circuitEdges C

private lemma ncard_biUnion_sep_circuitEdges {α : Type*} {n : ℕ}
    (S : Finset (Necklace α n)) (P : (Fin n → α) → Prop) :
    (⋃ C ∈ (S : Set (Necklace α n)), {a ∈ circuitEdges C | P a}).ncard =
      ∑ C ∈ S, {a ∈ circuitEdges C | P a}.ncard :=
  ncard_biUnion_disjoint S (fun C ↦ {a ∈ circuitEdges C | P a})
    (fun C ↦ (finite_circuitEdges C).subset (Set.sep_subset _ _))
    (fun _ _ _ _ hne ↦ (disjoint_circuitEdges_of_ne hne).mono
      (Set.sep_subset _ _) (Set.sep_subset _ _))

private lemma even_and_odd_ite_eq_parityFactor {k m : ℕ} (hm : Odd m) :
    (if Even k ∧ Odd m then 2 else 1) = parityFactor k := by
  rw [parityFactor_def]; rcases Nat.even_or_odd k with hev | hod
  · simp [hev, hm, Nat.not_odd_iff_even.mpr hev]
  · simp [Nat.not_even_iff_odd.mpr hod, hod]

private lemma sum_const_card_mul {α : Type*} (S : Finset α) (f : α → ℕ) (m : ℕ)
    (hf : ∀ x ∈ S, f x = m) : (∑ x ∈ S, f x) = m * S.card :=
  (Finset.sum_congr rfl hf).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])

private lemma disjoint_negaFinset {i j n k : ℕ} [NeZero k] (hij : i ≠ j) :
    Disjoint (negaCircuitSet i n k).toFinite.toFinset (negaCircuitSet j n k).toFinite.toFinset :=
  disjoint_toFinset_of_disjoint _ _ (Set.disjoint_left.mpr fun _ hCi hCj ↦
    hij ((mem_negaCircuitSet_iff.mp hCi).2.2.symm.trans (mem_negaCircuitSet_iff.mp hCj).2.2))

end Helpers

/-! ### Negasymmetric circuit strata and half-period pairing -/

section StrataAndHalfPeriod

/-- Distinct strata `N_i(n, k)` and `N_j(n, k)` (`i ≠ j`) are disjoint. -/
theorem disjoint_negaCircuitSet_of_ne {i j n k : ℕ} (hij : i ≠ j) :
    Disjoint (negaCircuitSet i n k) (negaCircuitSet j n k) :=
  Set.disjoint_left.mpr fun _ hCi hCj ↦
    hij ((mem_negaCircuitSet_iff.mp hCi).2.2.symm.trans (mem_negaCircuitSet_iff.mp hCj).2.2)

/-- For odd `n` and `i ≠ 1`, the stratum `N_i(n, k)` is empty. -/
theorem negaCircuitSet_eq_empty_of_odd_of_ne_one {i n k : ℕ} (hn : Odd n) (hi : i ≠ 1) :
    negaCircuitSet i n k = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun C hC ↦
    hi ((mem_negaCircuitSet_iff.mp hC).2.2.symm.trans
      (ncard_isNegasymmetricTuple_of_odd_circuitPeriod (mem_negaCircuitSet_iff.mp hC).2.1
        (hn.of_dvd_nat (circuitPeriod_dvd_len C))))

/-- For odd `n` and `i ≠ 1`, `|N_i(n, k)| = 0`. -/
theorem ncard_negaCircuitSet_eq_zero_of_odd_of_ne_one {i n k : ℕ} (hn : Odd n) (hi : i ≠ 1) :
    (negaCircuitSet i n k).ncard = 0 :=
  (negaCircuitSet_eq_empty_of_odd_of_ne_one hn hi).symm ▸ Set.ncard_empty _

/-- For `i > 2`, the stratum `N_i(n, k)` is empty. -/
theorem negaCircuitSet_eq_empty_of_two_lt {i n k : ℕ} (hi : 2 < i) : negaCircuitSet i n k = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun C hC ↦ by
    have := (mem_negaCircuitSet_iff.mp hC).2.2
    have := ncard_isNegasymmetricTuple_circuitEdges_le_two C; omega

/-- For `i > 2`, `|N_i(n, k)| = 0`. -/
theorem ncard_negaCircuitSet_eq_zero_of_two_lt {i n k : ℕ} (hi : 2 < i) :
    (negaCircuitSet i n k).ncard = 0 :=
  (negaCircuitSet_eq_empty_of_two_lt hi).symm ▸ Set.ncard_empty _

/-- Every negasymmetric circuit in `\mathcal{C}_k(n - 1)` lies in
`N_0(n, k) ∪ N_1(n, k) ∪ N_2(n, k)`. -/
theorem negaCircuits_eq_union_zero_one_two (n k : ℕ) :
    {C ∈ middleCircuits k n | IsNegasymmetricCircuit C} =
      negaCircuitSet 0 n k ∪ negaCircuitSet 1 n k ∪ negaCircuitSet 2 n k := by
  ext C; simp only [Set.mem_ofPred_eq, Set.mem_union, mem_negaCircuitSet_iff]
  refine ⟨fun ⟨hC, hnega⟩ ↦ ?_, ?_⟩
  · have hle := ncard_isNegasymmetricTuple_circuitEdges_le_two C
    set d := {a ∈ circuitEdges C | IsNegasymmetricTuple a}.ncard
    interval_cases d
    exacts [.inl (.inl ⟨hC, hnega, rfl⟩), .inl (.inr ⟨hC, hnega, rfl⟩), .inr ⟨hC, hnega, rfl⟩]
  · rintro ((⟨hC, hnega, _⟩ | ⟨hC, hnega, _⟩) | ⟨hC, hnega, _⟩) <;> exact ⟨hC, hnega⟩

/-- If a circuit `C` has even period `c` and contains a negasymmetric `n`-tuple `u`, then its
half-period shift `cyclicShift (c / 2) u` is a distinct negasymmetric `n`-tuple and `C` contains
precisely these two negasymmetric `n`-tuples. -/
theorem isNegasymmetricTuple_halfShift_circuitPeriod_of_even {k n : ℕ}
    {C : Necklace (ZMod k) n} {u : Fin n → ZMod k}
    (huC : u ∈ circuitEdges C) (heven : Even (circuitPeriod C)) (hu : IsNegasymmetricTuple u) :
    cyclicShift (circuitPeriod C / 2) u ≠ u ∧
      IsNegasymmetricTuple (cyclicShift (circuitPeriod C / 2) u) ∧
      {a ∈ circuitEdges C | IsNegasymmetricTuple a} = {u, cyclicShift (circuitPeriod C / 2) u} ∧
      {a ∈ circuitEdges C | IsNegasymmetricTuple a}.ncard = 2 := by
  rw [mem_circuitEdges_iff] at huC; subst huC; rw [circuitPeriod_mk] at heven ⊢
  set c := tuplePeriod u; have hc_pos : 0 < c := tuplePeriod_pos u
  have hcn : c ∣ n := tuplePeriod_dvd_len u
  have hn_pos : 0 < n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact (Nat.not_even_one
        (Nat.dvd_one.mp ((tuplePeriod_dvd_iff u 1).mpr (Subsingleton.elim _ _)) ▸ heven)).elim
    · exact Nat.pos_of_ne_zero hn0
  have hle : c ≤ n := Nat.le_of_dvd hn_pos hcn
  have : NeZero n := ⟨hn_pos.ne'⟩; have : NeZero c := ⟨hc_pos.ne'⟩
  have hcu : cyclicShift c u = u := (tuplePeriod_dvd_iff u c).mp dvd_rfl
  let v : Fin n → ZMod k := cyclicShift (c / 2) u
  have hv_nega : IsNegasymmetricTuple v := by
    rw [isNegasymmetricTuple_iff_prefix_of_cyclicShift_eq hc_pos hn_pos hcn
      (by dsimp only [v]; rw [cyclicShift_comm, hcu]),
      show (fun i : Fin c ↦ v ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩) =
        cyclicShift (c / 2) (fun i : Fin c ↦ u ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩) by
        ext i; dsimp only [v]; rw [cyclicShift_apply_mod, cyclicShift_apply_mod,
          apply_eq_mod_of_cyclicShift_eq hcu]
        exact congrArg u (Fin.ext (by dsimp only; rw [Nat.mod_mod_of_dvd _ hcn]))]
    exact isNegasymmetricTuple_halfShift_even heven
      ((isNegasymmetricTuple_iff_prefix_of_cyclicShift_eq hc_pos hn_pos hcn hcu).mp hu)
  have hne : v ≠ u := fun heq ↦ by
    obtain ⟨r, hr⟩ := heven
    have := Nat.le_of_dvd (by omega) ((tuplePeriod_dvd_iff u (c / 2)).mpr heq); omega
  have hset := (even_circuitPeriod_and_eq_halfShift_of_ne (mem_circuitEdges_iff.mpr rfl)
    (mem_circuitEdges_iff.mpr (necklace_mk_cyclicShift _ u)) hu hv_nega hne.symm).2.2
  exact ⟨hne, hv_nega, hset, by rw [hset, Set.ncard_pair hne.symm]⟩

/-- Any circuit of even period containing at least one negasymmetric `n`-tuple contains precisely
two negasymmetric `n`-tuples. -/
theorem ncard_isNegasymmetricTuple_eq_two_of_even_circuitPeriod {k n : ℕ}
    {C : Necklace (ZMod k) n} (heven : Even (circuitPeriod C))
    (hex : ∃ a ∈ circuitEdges C, IsNegasymmetricTuple a) :
    {a ∈ circuitEdges C | IsNegasymmetricTuple a}.ncard = 2 := by
  obtain ⟨u, huC, hu⟩ := hex
  exact (isNegasymmetricTuple_halfShift_circuitPeriod_of_even huC heven hu).2.2.2

/-- Every circuit in `N_1(n, k)` has odd period. -/
theorem odd_circuitPeriod_of_mem_negaCircuitSet_one {n k : ℕ} {C : Necklace (ZMod k) n}
    (hC : C ∈ negaCircuitSet 1 n k) : Odd (circuitPeriod C) := by
  have hcard := (mem_negaCircuitSet_iff.mp hC).2.2; by_contra hnot
  obtain ⟨a, haC, ha⟩ :=
    (Set.ncard_pos ((finite_circuitEdges C).subset (Set.sep_subset _ _))).mp (hcard ▸ Nat.one_pos)
  have := ncard_isNegasymmetricTuple_eq_two_of_even_circuitPeriod
    (Nat.not_odd_iff_even.mp hnot) ⟨a, haC, ha⟩; omega

/-- A negasymmetric circuit `C ∈ \mathcal{C}_k(n - 1)` lies in `N_1(n, k)` if and only if its
period is odd. -/
theorem mem_negaCircuitSet_one_iff_odd_circuitPeriod {n k : ℕ} {C : Necklace (ZMod k) n}
    (hC : C ∈ middleCircuits k n) (hnega : IsNegasymmetricCircuit C) :
    C ∈ negaCircuitSet 1 n k ↔ Odd (circuitPeriod C) :=
  ⟨odd_circuitPeriod_of_mem_negaCircuitSet_one,
    mem_negaCircuitSet_one_of_odd_circuitPeriod hC hnega⟩

private lemma even_circuitPeriod_of_mem_negaCircuitSet_ne_one {i n k : ℕ} (hi : i ≠ 1)
    {C : Necklace (ZMod k) n} (hC : C ∈ negaCircuitSet i n k) : Even (circuitPeriod C) := by
  obtain ⟨_, hnega, hcard⟩ := mem_negaCircuitSet_iff.mp hC; by_contra hnot
  have := ncard_isNegasymmetricTuple_of_odd_circuitPeriod hnega (Nat.not_even_iff_odd.mp hnot)
  omega

/-- Every circuit in `N_0(n, k)` has even period. -/
theorem even_circuitPeriod_of_mem_negaCircuitSet_zero {n k : ℕ} {C : Necklace (ZMod k) n}
    (hC : C ∈ negaCircuitSet 0 n k) : Even (circuitPeriod C) :=
  even_circuitPeriod_of_mem_negaCircuitSet_ne_one (by omega) hC

/-- Every circuit in `N_2(n, k)` has even period. -/
theorem even_circuitPeriod_of_mem_negaCircuitSet_two {n k : ℕ} {C : Necklace (ZMod k) n}
    (hC : C ∈ negaCircuitSet 2 n k) : Even (circuitPeriod C) :=
  even_circuitPeriod_of_mem_negaCircuitSet_ne_one (by omega) hC

end StrataAndHalfPeriod

/-! ### Non-negasymmetric middle edges and odd-`n` enumeration -/

section EdgeBoundsAndOddN

/-- Set of `n`-tuples in `H_k(n - 1)` belonging to non-negasymmetric circuits in
`\mathcal{C}_k(n - 1)`. -/
def nonNegasymmetricMiddleEdges (k n : ℕ) : Set (Fin n → ZMod k) :=
  {a ∈ middlePseudoweightEdges k n | ¬ IsNegasymmetricCircuit (Necklace.mk a)}

lemma nonNegasymmetricMiddleEdges_def (k n : ℕ) :
    nonNegasymmetricMiddleEdges k n =
      {a ∈ middlePseudoweightEdges k n | ¬ IsNegasymmetricCircuit (Necklace.mk a)} := by rfl

@[simp, grind =]
lemma mem_nonNegasymmetricMiddleEdges_iff {k n : ℕ} {a : Fin n → ZMod k} :
    a ∈ nonNegasymmetricMiddleEdges k n ↔
      a ∈ middlePseudoweightEdges k n ∧ ¬ IsNegasymmetricCircuit (Necklace.mk a) := by rfl

private lemma const_tuple_period_one {α : Type*} {n : ℕ} (x : α) :
    tuplePeriod (fun _ : Fin n ↦ x) = 1 :=
  Nat.dvd_one.mp ((tuplePeriod_dvd_iff _ 1).mpr (by ext i; rw [cyclicShift_apply]))

private lemma eq_const_of_tuplePeriod_eq_one {α : Type*} {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → α} (h1 : tuplePeriod a = 1) : a = fun _ ↦ a ⟨0, by omega⟩ := by
  ext i; exact (apply_eq_mod_of_cyclicShift_eq ((tuplePeriod_dvd_iff a 1).mp (h1 ▸ dvd_rfl))
    i).trans (congrArg a (Fin.ext (Nat.mod_one i.1)))

private lemma ncard_negaCircuitSet_one_period_one {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    {C ∈ negaCircuitSet 1 n k | circuitPeriod C = 1}.ncard = parityFactor k := by
  have : NeZero k := ⟨by omega⟩
  let f : ZMod k → Necklace (ZMod k) n := fun x ↦ Necklace.mk (fun _ ↦ x)
  have hf_inj : Injective f := fun x y hxy ↦ by
    obtain ⟨r, hr⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp hxy
    have h0 := congrFun hr ⟨0, by omega⟩; rwa [cyclicShift_apply] at h0
  have hset : {C ∈ negaCircuitSet 1 n k | circuitPeriod C = 1} =
      f '' {x : ZMod k | IsHalfSymbol k x} := by
    ext C; simp only [Set.mem_ofPred_eq, Set.mem_image, mem_negaCircuitSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hC, _, _⟩, hper⟩; obtain ⟨a, rfl⟩ := necklace_exists_rep C
      have hconst := eq_const_of_tuplePeriod_eq_one hn (circuitPeriod_mk a ▸ hper)
      obtain ⟨b, hb, hba⟩ := mem_middleCircuits_iff.mp hC
      have ha_mid :=
        (circuitEdges_subset_middlePseudoweightEdges hb).1 (mem_circuitEdges_iff.mpr hba.symm)
      rw [mem_middlePseudoweightEdges_iff, hconst, pseudoweight_def] at ha_mid
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ha_mid
      exact ⟨a ⟨0, by omega⟩, (symbolPseudoweight_eq_half_iff hk _).mp
        (mul_left_cancel₀ (by positivity : (n : ℚ) ≠ 0) (by linarith)),
        congrArg Necklace.mk hconst.symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hper : circuitPeriod (f x) = 1 :=
        (circuitPeriod_mk (fun _ : Fin n ↦ x)).trans (const_tuple_period_one x)
      have hnega_t : IsNegasymmetricTuple (fun _ : Fin n ↦ x) :=
        isNegasymmetricTuple_iff_forall.mpr fun _ ↦ (isHalfSymbol_iff_eq_neg hk).mp hx
      have hnega_c : IsNegasymmetricCircuit (f x) := isNegasymmetricCircuit_iff.mpr
        ⟨_, mem_circuitEdges_iff.mpr rfl, _, mem_circuitEdges_iff.mpr rfl,
          isNegasymmetricTuple_iff.mp hnega_t⟩
      exact ⟨⟨mem_middleCircuits_iff.mpr
        ⟨_, mem_middlePseudoweightEdges_iff.mpr (hnega_t.pseudoweight_eq hk), rfl⟩,
        hnega_c, ncard_isNegasymmetricTuple_of_odd_circuitPeriod hnega_c (hper ▸ odd_one)⟩, hper⟩
  rw [hset, Set.ncard_image_of_injective _ hf_inj, ncard_isHalfSymbol hk]

/-- The number of circuits in `N_1(n, k)` is at least `parityFactor k` (`2 ≤ k`, `1 ≤ n`). -/
theorem parityFactor_le_ncard_negaCircuitSet_one {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    parityFactor k ≤ (negaCircuitSet 1 n k).ncard := by
  have : NeZero k := ⟨by omega⟩; rw [← ncard_negaCircuitSet_one_period_one hk hn]
  exact Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _)

private lemma nonNegasymmetric_add_nega_circuits_sum {k n : ℕ} [NeZero k] :
    (nonNegasymmetricMiddleEdges k n).ncard +
        ((∑ C ∈ (negaCircuitSet 0 n k).toFinite.toFinset, circuitPeriod C) +
         (∑ C ∈ (negaCircuitSet 2 n k).toFinite.toFinset, circuitPeriod C) +
         (∑ C ∈ (negaCircuitSet 1 n k).toFinite.toFinset, circuitPeriod C)) =
      pseudoweightCount k n ((k : ℚ) * n / 2) := by
  set M := middlePseudoweightEdges k n; set A := nonNegasymmetricMiddleEdges k n
  set S_all := {C ∈ middleCircuits k n | IsNegasymmetricCircuit C}
  set B := ⋃ C ∈ S_all, circuitEdges C
  have hdisj_AB : Disjoint A B := Set.disjoint_left.mpr fun a haA haB ↦ by
    obtain ⟨C, ⟨_, hnega⟩, haC⟩ := Set.mem_iUnion₂.mp haB
    exact (mem_nonNegasymmetricMiddleEdges_iff.mp haA).2 (mem_circuitEdges_iff.mp haC ▸ hnega)
  have hunion_AB : A ∪ B = M := by
    ext a; simp only [A, B, S_all, M, Set.mem_union, mem_nonNegasymmetricMiddleEdges_iff,
      Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, mem_circuitEdges_iff]
    refine ⟨?_, fun haM ↦ ?_⟩
    · rintro (⟨haM, _⟩ | ⟨C, ⟨hC, _⟩, haC⟩)
      · exact haM
      · obtain ⟨b, hb, hba⟩ := mem_middleCircuits_iff.mp hC
        exact (circuitEdges_subset_middlePseudoweightEdges hb).1
          (mem_circuitEdges_iff.mpr (haC.trans hba.symm))
    · by_cases hnega : IsNegasymmetricCircuit (Necklace.mk a)
      · exact .inr ⟨Necklace.mk a, ⟨mem_middleCircuits_iff.mpr ⟨a, haM, rfl⟩, hnega⟩, rfl⟩
      · exact .inl ⟨haM, hnega⟩
  have hB_sum : B.ncard =
      (∑ C ∈ (negaCircuitSet 0 n k).toFinite.toFinset, circuitPeriod C) +
      (∑ C ∈ (negaCircuitSet 2 n k).toFinite.toFinset, circuitPeriod C) +
      (∑ C ∈ (negaCircuitSet 1 n k).toFinite.toFinset, circuitPeriod C) := by
    classical
    rw [show B = ⋃ C ∈ (S_all.toFinite.toFinset : Set (Necklace (ZMod k) n)), circuitEdges C by
      ext a; simp only [B, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset],
      ncard_biUnion_circuitEdges,
      show S_all.toFinite.toFinset = ((negaCircuitSet 0 n k).toFinite.toFinset ∪
        (negaCircuitSet 2 n k).toFinite.toFinset) ∪ (negaCircuitSet 1 n k).toFinite.toFinset by
        ext C; simp only [S_all, Set.Finite.mem_toFinset, Finset.mem_union,
          negaCircuits_eq_union_zero_one_two, Set.mem_union]; tauto,
      Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨disjoint_negaFinset (n := n) (k := k) (by omega : 0 ≠ 1),
         disjoint_negaFinset (n := n) (k := k) (by omega : 2 ≠ 1)⟩),
      Finset.sum_union (disjoint_negaFinset (n := n) (k := k) (by omega : 0 ≠ 2))]
  rw [← hB_sum, ← Set.ncard_union_eq hdisj_AB (Set.toFinite _) (Set.toFinite _), hunion_AB,
    pseudoweightCount_def, ← middlePseudoweightEdges_def]

private lemma sum_circuitPeriod_negaCircuitSet_one_split {k n : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hn : 1 ≤ n) :
    let S₁ := (negaCircuitSet 1 n k).toFinite.toFinset
    let S₁_gt := S₁.filter (fun C ↦ circuitPeriod C ≠ 1)
    (∑ C ∈ S₁, circuitPeriod C) = parityFactor k + ∑ C ∈ S₁_gt, circuitPeriod C ∧
      S₁_gt.card = (negaCircuitSet 1 n k).ncard - parityFactor k := by
  classical
  intro S₁ S₁_gt; set S₁_one := S₁.filter (fun C ↦ circuitPeriod C = 1)
  have hS₁_one_card : S₁_one.card = parityFactor k := by
    rw [show S₁_one = {C ∈ negaCircuitSet 1 n k | circuitPeriod C = 1}.toFinite.toFinset by
      ext C; simp [S₁_one, S₁], ← ncard_eq_card_toFinset, ncard_negaCircuitSet_one_period_one hk hn]
  have hcard : S₁_one.card + S₁_gt.card = (negaCircuitSet 1 n k).ncard := by
    have h := Finset.sum_filter_add_sum_filter_not S₁ (fun C ↦ circuitPeriod C = 1) (fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    simpa only [S₁_one, S₁_gt, ncard_eq_card_toFinset] using h
  have hsum1 : (∑ C ∈ S₁_one, circuitPeriod C) = parityFactor k :=
    (sum_const_card_mul S₁_one _ 1 fun _ hC ↦ (Finset.mem_filter.mp hC).2).trans
      (by rw [one_mul, hS₁_one_card])
  exact ⟨(Finset.sum_filter_add_sum_filter_not S₁ (fun C ↦ circuitPeriod C = 1)
    circuitPeriod).symm.trans (congrArg (· + ∑ C ∈ S₁_gt, circuitPeriod C) hsum1), by omega⟩

/-- Lower bound on the number of edges in `H_k(n - 1)` lying in non-negasymmetric circuits,
stated over `ℤ`. -/
theorem lower_bound_ncard_nonNegasymmetricMiddleEdges {k n t m : ℕ} (hk : 2 ≤ k)
    (hm : Odd m) (hn_eq : n = 2 ^ t * m) :
    ((pseudoweightCount k n ((k : ℚ) * n / 2) : ℤ) -
        (n : ℤ) * (((negaCircuitSet 0 n k).ncard : ℤ) + ((negaCircuitSet 2 n k).ncard : ℤ)) -
        (m : ℤ) * (((negaCircuitSet 1 n k).ncard : ℤ) - (parityFactor k : ℤ)) -
        (parityFactor k : ℤ)) ≤
      ((nonNegasymmetricMiddleEdges k n).ncard : ℤ) := by
  have : NeZero k := ⟨by omega⟩; have hn_pos : 0 < n := hm.pos |> fun _ ↦ by rw [hn_eq]; positivity
  classical
  have hle_sum : ∀ i : ℕ, (∑ C ∈ (negaCircuitSet i n k).toFinite.toFinset, circuitPeriod C) ≤
      n * (negaCircuitSet i n k).ncard := fun i ↦
    (Finset.sum_le_sum fun C _ ↦ Nat.le_of_dvd hn_pos (circuitPeriod_dvd_len C)).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm, ← ncard_eq_card_toFinset])
  obtain ⟨h1_split, h1_card⟩ := sum_circuitPeriod_negaCircuitSet_one_split (n := n) hk hn_pos
  have h1_gt_le : (∑ C ∈ (negaCircuitSet 1 n k).toFinite.toFinset.filter
        (fun C ↦ circuitPeriod C ≠ 1), circuitPeriod C) ≤
      m * ((negaCircuitSet 1 n k).ncard - parityFactor k) :=
    (Finset.sum_le_sum fun C hC ↦ Nat.le_of_dvd hm.pos (odd_dvd_of_dvd_pow_two_mul
      (odd_circuitPeriod_of_mem_negaCircuitSet_one
        ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hC).1))
      (by rw [← hn_eq]; exact circuitPeriod_dvd_len C))).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm, h1_card])
  have htot := nonNegasymmetric_add_nega_circuits_sum (k := k) (n := n)
  have h0 := hle_sum 0; have h2 := hle_sum 2
  have hle_nat : pseudoweightCount k n ((k : ℚ) * n / 2) ≤
      (nonNegasymmetricMiddleEdges k n).ncard +
        (n * ((negaCircuitSet 0 n k).ncard + (negaCircuitSet 2 n k).ncard) +
          m * ((negaCircuitSet 1 n k).ncard - parityFactor k) + parityFactor k) := by
    rw [mul_add]; omega
  zify [parityFactor_le_ncard_negaCircuitSet_one hk hn_pos] at hle_nat; linarith

/-- Prime equality case of Lemma 4.1 (`Adding_tuples_260814_w_bbl.tex:789–795`): when `n` is
prime, the lower bound on the number of edges in non-negasymmetric circuits is exact. -/
theorem ncard_nonNegasymmetricMiddleEdges_eq_of_prime {k n t m : ℕ} (hk : 2 ≤ k)
    (hn_eq : n = 2 ^ t * m) (hprime : n.Prime) :
    ((nonNegasymmetricMiddleEdges k n).ncard : ℤ) =
      (pseudoweightCount k n ((k : ℚ) * n / 2) : ℤ) -
        (n : ℤ) * (((negaCircuitSet 0 n k).ncard : ℤ) + ((negaCircuitSet 2 n k).ncard : ℤ)) -
        (m : ℤ) * (((negaCircuitSet 1 n k).ncard : ℤ) - (parityFactor k : ℤ)) -
        (parityFactor k : ℤ) := by
  have : NeZero k := ⟨by omega⟩; have hn_pos : 0 < n := hprime.pos; classical
  have hev_sum : ∀ i : ℕ, (∀ C ∈ negaCircuitSet i n k, Even (circuitPeriod C)) →
      (∑ C ∈ (negaCircuitSet i n k).toFinite.toFinset, circuitPeriod C) =
        n * (negaCircuitSet i n k).ncard := fun i hi ↦
    (sum_const_card_mul _ _ n fun C hC ↦
      (hprime.eq_one_or_self_of_dvd _ (circuitPeriod_dvd_len C)).resolve_left fun h1 ↦
        Nat.not_even_one (h1 ▸ hi C ((Set.Finite.mem_toFinset _).mp hC))).trans
      (by rw [← ncard_eq_card_toFinset])
  have h0 := hev_sum 0 fun _ ↦ even_circuitPeriod_of_mem_negaCircuitSet_zero
  have h2 := hev_sum 2 fun _ ↦ even_circuitPeriod_of_mem_negaCircuitSet_two
  obtain ⟨h1_split, h1_card⟩ := sum_circuitPeriod_negaCircuitSet_one_split (n := n) hk hn_pos
  have h1_gt_eq : (∑ C ∈ (negaCircuitSet 1 n k).toFinite.toFinset.filter
        (fun C ↦ circuitPeriod C ≠ 1), circuitPeriod C) =
      m * ((negaCircuitSet 1 n k).ncard - parityFactor k) :=
    (sum_const_card_mul _ _ m fun C hC ↦ by
      have hC1 := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hC).1
      have hper_eq := (hprime.eq_one_or_self_of_dvd _ (circuitPeriod_dvd_len C)).resolve_left
        (Finset.mem_filter.mp hC).2
      exact hper_eq.trans (Nat.dvd_antisymm (hper_eq ▸ odd_dvd_of_dvd_pow_two_mul
        (odd_circuitPeriod_of_mem_negaCircuitSet_one hC1)
        (by rw [← hn_eq]; exact circuitPeriod_dvd_len C))
        ⟨2 ^ t, by rw [hn_eq, mul_comm]⟩)).trans (by rw [h1_card])
  have htot := nonNegasymmetric_add_nega_circuits_sum (k := k) (n := n)
  have heq_nat : (nonNegasymmetricMiddleEdges k n).ncard +
      (n * ((negaCircuitSet 0 n k).ncard + (negaCircuitSet 2 n k).ncard) +
        m * ((negaCircuitSet 1 n k).ncard - parityFactor k) + parityFactor k) =
      pseudoweightCount k n ((k : ℚ) * n / 2) := by rw [mul_add]; omega
  zify [parityFactor_le_ncard_negaCircuitSet_one hk hn_pos] at heq_nat; linarith

/-- Odd-`n` specialization of the edge lower bound, with
equality when `n` is prime. -/
theorem lower_bound_ncard_nonNegasymmetricMiddleEdges_of_odd {k n : ℕ} (hk : 2 ≤ k)
    (hn : Odd n) :
    ((pseudoweightCount k n ((k : ℚ) * n / 2) : ℤ) -
        (n : ℤ) * (((negaCircuitSet 1 n k).ncard : ℤ) - (parityFactor k : ℤ)) -
        (parityFactor k : ℤ)) ≤
      ((nonNegasymmetricMiddleEdges k n).ncard : ℤ) ∧
    (n.Prime →
      ((nonNegasymmetricMiddleEdges k n).ncard : ℤ) =
        (pseudoweightCount k n ((k : ℚ) * n / 2) : ℤ) -
          (n : ℤ) * (((negaCircuitSet 1 n k).ncard : ℤ) - (parityFactor k : ℤ)) -
          (parityFactor k : ℤ)) := by
  have h0 := ncard_negaCircuitSet_eq_zero_of_odd_of_ne_one (k := k) hn (by omega : 0 ≠ 1)
  have h2 := ncard_negaCircuitSet_eq_zero_of_odd_of_ne_one (k := k) hn (by omega : 2 ≠ 1)
  have hle := lower_bound_ncard_nonNegasymmetricMiddleEdges (n := n) (t := 0) (m := n) hk hn
    (by simp)
  rw [h0, h2] at hle
  exact ⟨by simpa using hle, fun hp ↦ by
    have h := ncard_nonNegasymmetricMiddleEdges_eq_of_prime (n := n) (t := 0) (m := n) hk
      (by simp) hp
    rw [h0, h2] at h; simpa using h⟩

private lemma ncard_negaCircuitSet_one_pow_two_mul_odd {k n t m : ℕ} (hk : 2 ≤ k) (hm : Odd m)
    (hn_eq : n = 2 ^ t * m) :
    (negaCircuitSet 1 n k).ncard = parityFactor k * k ^ ((m - 1) / 2) ∧
      ∀ C ∈ negaCircuitSet 1 n k, circuitPeriod C ∣ m := by
  have : NeZero k := ⟨by omega⟩; have hmn : m ∣ n := ⟨2 ^ t, by rw [hn_eq, mul_comm]⟩
  have hn_pos : 0 < n := by rw [hn_eq]; exact mul_pos (by positivity) hm.pos
  have hle : m ≤ n := Nat.le_of_dvd hn_pos hmn
  have hdvd_m : ∀ C ∈ negaCircuitSet 1 n k, circuitPeriod C ∣ m := fun C hC ↦
    odd_dvd_of_dvd_pow_two_mul (odd_circuitPeriod_of_mem_negaCircuitSet_one hC)
      (by rw [← hn_eq]; exact circuitPeriod_dvd_len C)
  refine ⟨?_, hdvd_m⟩
  let f : (Fin m → ZMod k) → Necklace (ZMod k) n :=
    fun d ↦ Necklace.mk (fun i ↦ d ⟨i.1 % m, Nat.mod_lt _ hm.pos⟩)
  have hf_props : ∀ d : Fin m → ZMod k, IsNegasymmetricTuple d →
      IsNegasymmetricTuple (fun i : Fin n ↦ d ⟨i.1 % m, Nat.mod_lt _ hm.pos⟩) ∧
      f d ∈ negaCircuitSet 1 n k := fun d hd ↦ by
    set b : Fin n → ZMod k := fun i ↦ d ⟨i.1 % m, Nat.mod_lt _ hm.pos⟩
    have hmb : cyclicShift m b = b := by
      have : NeZero n := ⟨hn_pos.ne'⟩; ext i; rw [cyclicShift_apply_mod]
      exact congrArg d (Fin.ext (by simp [Nat.mod_mod_of_dvd _ hmn, Nat.add_mod_right]))
    have hb_nega : IsNegasymmetricTuple b :=
      (isNegasymmetricTuple_iff_prefix_of_cyclicShift_eq hm.pos hn_pos hmn hmb).mpr
        (by convert hd using 1; ext j; exact congrArg d (Fin.ext (Nat.mod_eq_of_lt j.2)))
    have hmid : Necklace.mk b ∈ middleCircuits k n := mem_middleCircuits_iff.mpr
      ⟨b, mem_middlePseudoweightEdges_iff.mpr (hb_nega.pseudoweight_eq hk), rfl⟩
    have hnega : IsNegasymmetricCircuit (Necklace.mk b) := isNegasymmetricCircuit_iff.mpr
      ⟨b, mem_circuitEdges_iff.mpr rfl, b, mem_circuitEdges_iff.mpr rfl,
        isNegasymmetricTuple_iff.mp hb_nega⟩
    exact ⟨hb_nega, mem_negaCircuitSet_one_of_odd_circuitPeriod hmid hnega
      (hm.of_dvd_nat ((circuitPeriod_mk b).symm ▸ (tuplePeriod_dvd_iff b m).mpr hmb))⟩
  have himg : negaCircuitSet 1 n k = f '' {d : Fin m → ZMod k | IsNegasymmetricTuple d} := by
    ext C; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun hC ↦ ?_, fun ⟨d, hd, hCd⟩ ↦ hCd ▸ (hf_props d hd).2⟩
    obtain ⟨b, ⟨hbC, hb_nega⟩, _⟩ := existsUnique_isNegasymmetricTuple_of_odd_circuitPeriod
      (mem_negaCircuitSet_iff.mp hC).2.1 (odd_circuitPeriod_of_mem_negaCircuitSet_one hC)
    have hmb : cyclicShift m b = b := (tuplePeriod_dvd_iff b m).mp
      (circuitPeriod_mk b ▸ mem_circuitEdges_iff.mp hbC ▸ hdvd_m C hC)
    refine ⟨fun j ↦ b ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩,
      (isNegasymmetricTuple_iff_prefix_of_cyclicShift_eq hm.pos hn_pos hmn hmb).mp hb_nega,
      (congrArg Necklace.mk (funext fun i ↦
        (apply_eq_mod_of_cyclicShift_eq hmb i).symm)).trans (mem_circuitEdges_iff.mp hbC)⟩
  have hinj : Set.InjOn f {d : Fin m → ZMod k | IsNegasymmetricTuple d} :=
    fun d₁ hd₁ d₂ hd₂ h12 ↦ by
      obtain ⟨hb₁, hC₁⟩ := hf_props d₁ hd₁; obtain ⟨hb₂, _⟩ := hf_props d₂ hd₂
      obtain ⟨u, _, huniq⟩ := existsUnique_isNegasymmetricTuple_of_odd_circuitPeriod
        (mem_negaCircuitSet_iff.mp hC₁).2.1 (odd_circuitPeriod_of_mem_negaCircuitSet_one hC₁)
      have hfn := (huniq _ ⟨mem_circuitEdges_iff.mpr rfl, hb₁⟩).trans
        (huniq _ ⟨mem_circuitEdges_iff.mpr h12.symm, hb₂⟩).symm
      ext j; have hj := congrFun hfn ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩
      exact (congrArg d₁ (Fin.ext (Nat.mod_eq_of_lt j.2).symm)).trans
        (hj.trans (congrArg d₂ (Fin.ext (Nat.mod_eq_of_lt j.2))))
  rw [himg, ncard_image_of_injOn' (Set.toFinite _) hinj, card_negasymmetricTuples hk,
    even_and_odd_ite_eq_parityFactor hm, show m / 2 = (m - 1) / 2 by obtain ⟨r, rfl⟩ := hm; omega]

/-- For odd `n` and `k ≥ 2`, `|N_1(n, k)| = \delta k^{(n - 1) / 2}`. -/
theorem ncard_negaCircuitSet_one_of_odd {k n : ℕ} (hk : 2 ≤ k) (hn : Odd n) :
    (negaCircuitSet 1 n k).ncard = parityFactor k * k ^ ((n - 1) / 2) :=
  (ncard_negaCircuitSet_one_pow_two_mul_odd (t := 0) hk hn (by simp)).1

end EdgeBoundsAndOddN

/-! ### Even-`n` structure: negasymmetric `(n - 1)`-tuples and symbol-appending converse -/

section EvenCaseStructure

/-- Appends a single symbol `x` to an `m`-tuple `u : Fin m → α`, producing an `(m + 1)`-tuple. -/
def snocTuple {α : Type*} {m : ℕ} (u : Fin m → α) (x : α) : Fin (m + 1) → α :=
  fun i ↦ if hi : i.1 < m then u ⟨i.1, hi⟩ else x

lemma snocTuple_def {α : Type*} {m : ℕ} (u : Fin m → α) (x : α) :
    snocTuple u x = fun i ↦ if hi : i.1 < m then u ⟨i.1, hi⟩ else x := by rfl

@[simp, grind =]
lemma snocTuple_apply_of_lt {α : Type*} {m : ℕ} (u : Fin m → α) (x : α) (i : Fin (m + 1))
    (hi : i.1 < m) : snocTuple u x i = u ⟨i.1, hi⟩ := by rw [snocTuple_def]; simp [hi]

@[simp, grind =]
lemma snocTuple_apply_last {α : Type*} {m : ℕ} (u : Fin m → α) (x : α) :
    snocTuple u x ⟨m, Nat.lt_succ_self m⟩ = x := by rw [snocTuple_def]; simp

private lemma pseudoweight_snocTuple {k m : ℕ} (u : Fin m → ZMod k) (x : ZMod k) :
    pseudoweight (snocTuple u x) = pseudoweight u + symbolPseudoweight k x := by
  rw [pseudoweight_def, pseudoweight_def, Fin.sum_univ_castSucc]
  exact congrArg₂ (· + symbolPseudoweight k ·) (Finset.sum_congr rfl fun i _ ↦
    congrArg (symbolPseudoweight k) (snocTuple_apply_of_lt u x i.castSucc i.2))
    (snocTuple_apply_last u x)

private lemma vertex_mem_circuitVertices_iff_exists_shift {α : Type*} {n : ℕ} [NeZero n]
    {a : Fin n → α} {v : Fin (n - 1) → α} :
    v ∈ circuitVertices (Necklace.mk a) ↔
      ∃ r : ℕ, v = fun j : Fin (n - 1) ↦ a ⟨(r + j.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  rw [mem_circuitVertices_iff]; constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨r, rfl⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp (mem_circuitEdges_iff.mp hb).symm
    exact ⟨r, funext fun j ↦ by
      rw [cyclicShift_apply_mod]; exact congrArg a (Fin.ext (by simp [Nat.add_comm]))⟩
  · rintro ⟨r, rfl⟩
    exact ⟨cyclicShift r a, mem_circuitEdges_iff.mpr (necklace_mk_cyclicShift r a),
      funext fun j ↦ by
        rw [cyclicShift_apply_mod]; exact congrArg a (Fin.ext (by simp [Nat.add_comm]))⟩

private lemma two_mul_eq_mod_implies_half_cases {c m s r : ℕ} (hc_pos : 0 < c)
    (hc_eq : c = m + m) (hs : s < m) (h2r : (2 * r) % c = (2 * (s + 1)) % c) :
    r % c = (s + 1) % c ∨ r % c = (s + c / 2 + 1) % c := by
  have hm_pos : 0 < m := by omega
  have hrm_eq : (r % c) % m = (s + 1) % m := by
    have h2 : (2 * (r % c)) % (2 * m) = (2 * (s + 1)) % (2 * m) := by
      rw [show 2 * m = c by omega, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h2r]
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h2
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2
  have hr_lt : r % c < 2 * m := by rw [show 2 * m = c by omega]; exact Nat.mod_lt r hc_pos
  have := Nat.mod_add_div (r % c) m; have hq_r : (r % c) / m < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hc2 : c / 2 = m := by omega
  rw [Nat.mod_eq_of_lt (by omega : s + 1 < c)]
  by_cases hsm : s + 1 < m
  · rw [Nat.mod_eq_of_lt hsm] at hrm_eq; rw [hc2, Nat.mod_eq_of_lt (by omega : s + m + 1 < c)]
    interval_cases hq : (r % c) / m <;> [left; right] <;> omega
  · rw [show s + 1 = m by omega, Nat.mod_self] at hrm_eq
    rw [show s + c / 2 + 1 = c by omega, Nat.mod_self]
    interval_cases hq : (r % c) / m <;> [right; left] <;> omega

/-- Structural characterization of zero-tuple negasymmetric circuits `N_0(n, k)`. -/
theorem negaCircuitSet_zero_structure {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n)
    {a : Fin n → ZMod k} (hC : Necklace.mk a ∈ negaCircuitSet 0 n k) :
    let c := circuitPeriod (Necklace.mk a)
    Even n ∧ Even c ∧ c ∣ n ∧
      ∃ s : ℕ, ∃ _hs : s < c / 2,
        have hle : c ≤ n := Nat.le_of_dvd (by omega) (circuitPeriod_dvd_len _)
        have hc_pos : 0 < c := circuitPeriod_pos _
        let ac : Fin c → ZMod k := fun j ↦ a ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩
        let u₁ : Fin (c - 1) → ZMod k :=
          fun j ↦ a ⟨(s + 1 + j.1) % c, Nat.lt_of_lt_of_le (Nat.mod_lt _ hc_pos) hle⟩
        let u₂ : Fin (c - 1) → ZMod k :=
          fun j ↦ a ⟨(s + c / 2 + 1 + j.1) % c, Nat.lt_of_lt_of_le (Nat.mod_lt _ hc_pos) hle⟩
        let w₁ : Fin (n - 1) → ZMod k :=
          fun j ↦ a ⟨(s + 1 + j.1) % n, Nat.mod_lt _ (by omega)⟩
        let w₂ : Fin (n - 1) → ZMod k :=
          fun j ↦ a ⟨(s + c / 2 + 1 + j.1) % n, Nat.mod_lt _ (by omega)⟩
        IsHalfSymbol k (a ⟨s, by omega⟩) ∧
        IsHalfSymbol k (a ⟨s + c / 2, by omega⟩) ∧
        IsNegasymmetricTuple u₁ ∧
        IsNegasymmetricTuple u₂ ∧
        u₁ ≠ u₂ ∧
        {v ∈ circuitVertices (Necklace.mk ac) | IsNegasymmetricTuple v} = {u₁, u₂} ∧
        IsNegasymmetricTuple w₁ ∧
        IsNegasymmetricTuple w₂ ∧
        w₁ ≠ w₂ ∧
        {v ∈ circuitVertices (Necklace.mk a) | IsNegasymmetricTuple v} = {w₁, w₂} ∧
        (fun j : Fin (n - 1) ↦ a ⟨(s + n / 2 + 1 + j.1) % n, Nat.mod_lt _ (by omega)⟩) =
          if Even (n / c) then w₁ else w₂ := by
  intro c; have : NeZero n := ⟨by omega⟩
  obtain ⟨hmid, hnega, hcard0⟩ := mem_negaCircuitSet_iff.mp hC
  have hc_eq : tuplePeriod a = c := (circuitPeriod_mk a).symm
  have hc_pos : 0 < c := circuitPeriod_pos _; have hcn : c ∣ n := circuitPeriod_dvd_len _
  have hle : c ≤ n := Nat.le_of_dvd (by omega) hcn
  have hc_even : Even c := even_circuitPeriod_of_mem_negaCircuitSet_zero hC
  have hn_even : Even n := by
    obtain ⟨m₀, hm₀⟩ := hc_even; obtain ⟨q₀, hq₀⟩ := hcn; exact ⟨m₀ * q₀, by rw [hq₀, hm₀]; ring⟩
  have : NeZero c := ⟨hc_pos.ne'⟩
  have hca : cyclicShift c a = a := (tuplePeriod_dvd_iff a c).mp (hc_eq ▸ dvd_rfl)
  let ac : Fin c → ZMod k := fun j ↦ a ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩
  have hmod_n : ∀ x : ℕ, a ⟨x % n, Nat.mod_lt _ (by omega)⟩ =
      ac ⟨x % c, Nat.mod_lt _ hc_pos⟩ := fun x ↦
    (apply_eq_mod_of_cyclicShift_eq hca ⟨x % n, Nat.mod_lt _ (by omega)⟩).trans
      (congrArg a (Fin.ext (Nat.mod_mod_of_dvd x hcn)))
  have hac_per : tuplePeriod ac = c := tuplePeriod_prefix_eq (by omega) a hc_eq
  have hac_mid : Necklace.mk ac ∈ middleCircuits k c :=
    (mem_middleCircuits_mk_iff_prefix hc_pos (by omega) hcn (hc_eq ▸ dvd_rfl)).mp hmid
  have hac_nega : IsNegasymmetricCircuit (Necklace.mk ac) :=
    (isNegasymmetricCircuit_mk_iff_prefix hc_pos (by omega) hcn (hc_eq ▸ dvd_rfl)).mp hnega
  obtain ⟨t₀, ht₀⟩ := (isNegasymmetricCircuit_iff_exists_cyclicShift ac).mp hac_nega
  let t := t₀ % c; have ht_sh : cyclicShift t ac = -tupleReverse ac := by rw [cyclicShift_mod, ht₀]
  have ht_odd : Odd t := by
    by_contra hnot; obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hnot
    have hr_nega_a : IsNegasymmetricTuple (cyclicShift r a) := by
      rw [isNegasymmetricTuple_iff_prefix_of_cyclicShift_eq hc_pos (by omega) hcn
        (by rw [cyclicShift_comm, hca]),
        show (fun i : Fin c ↦ (cyclicShift r a) ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩) =
          cyclicShift r ac by ext i; rw [cyclicShift_apply_mod, hmod_n, cyclicShift_apply_mod]]
      rw [isNegasymmetricTuple_iff]; apply cyclicShift_injective r
      rw [← cyclicShift_add, ← hr, ht_sh, ← cyclicShift_neg_tupleReverse_cyclicShift r ac]
    have := (Set.ncard_pos ((finite_circuitEdges _).subset (Set.sep_subset _ _))).mpr
      ⟨cyclicShift r a, mem_circuitEdges_iff.mpr (necklace_mk_cyclicShift r a), hr_nega_a⟩; omega
  obtain ⟨m, hm_eq⟩ := hc_even; have hc2 : c / 2 = m := by omega
  have hm_pos : 0 < m := by omega
  let s₀ := ((c - 1 + t) / 2) % c; let s := s₀ % m
  have hs_lt : s < c / 2 := by rw [hc2]; exact Nat.mod_lt s₀ hm_pos
  have h2s : (2 * s) % c = (c - 1 + t) % c := by
    obtain ⟨r, hr⟩ := ht_odd
    have h2s₀ : (2 * s₀) % c = (c - 1 + t) % c := by
      dsimp only [s₀]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
        show 2 * ((c - 1 + t) / 2) = c - 1 + t by omega]
    rw [← h2s₀, (Nat.mod_add_div s₀ m).symm,
      show 2 * (s + m * (s₀ / m)) = 2 * s + c * (s₀ / m) by rw [hm_eq]; ring,
      Nat.add_mul_mod_self_left]
  have hsym : ∀ x y : ℕ, (x + y) % c = (2 * s) % c →
      ac ⟨x % c, Nat.mod_lt _ hc_pos⟩ = -ac ⟨y % c, Nat.mod_lt _ hc_pos⟩ := fun x y hxy ↦ by
    have hy_lt : y % c < c := Nat.mod_lt y hc_pos
    have h1 := congrFun ht_sh ⟨c - 1 - y % c, by omega⟩
    rw [cyclicShift_apply_mod] at h1; simp only [Pi.neg_apply, tupleReverse_apply] at h1
    rw [show (⟨c - 1 - y % c, by omega⟩ : Fin c).rev = ⟨y % c, hy_lt⟩ by
      ext; simp [Fin.val_rev]; omega] at h1
    refine (congrArg ac (Fin.ext ?_)).trans h1
    have hmod_eq := mod_eq_of_add_mod_eq (c := c) (x := y % c)
      (y := (c - 1 - y % c + t) % c) (z := x % c) (by
        rw [Nat.add_mod_mod, show y % c + (c - 1 - y % c + t) = c - 1 + t by omega,
          ← hxy.trans h2s, Nat.add_comm, Nat.mod_add_mod, Nat.add_mod_mod])
    rwa [Nat.mod_mod, Nat.mod_mod, eq_comm] at hmod_eq
  have hhalf_s : IsHalfSymbol k (a ⟨s, by omega⟩) := (isHalfSymbol_iff_eq_neg hk).mpr
    (by simpa [ac, Nat.mod_eq_of_lt (by omega : s < c)] using hsym s s (by congr 1; omega))
  have hhalf_sm : IsHalfSymbol k (a ⟨s + c / 2, by omega⟩) := (isHalfSymbol_iff_eq_neg hk).mpr (by
    simpa [ac, hc2, Nat.mod_eq_of_lt (by omega : s + m < c)] using
      hsym (s + m) (s + m) (by rw [show s + m + (s + m) = 2 * s + c by omega, Nat.add_mod_right]))
  let u₁ : Fin (c - 1) → ZMod k :=
    fun j ↦ a ⟨(s + 1 + j.1) % c, Nat.lt_of_lt_of_le (Nat.mod_lt _ hc_pos) hle⟩
  let u₂ : Fin (c - 1) → ZMod k :=
    fun j ↦ a ⟨(s + c / 2 + 1 + j.1) % c, Nat.lt_of_lt_of_le (Nat.mod_lt _ hc_pos) hle⟩
  let w₁ : Fin (n - 1) → ZMod k := fun j ↦ a ⟨(s + 1 + j.1) % n, Nat.mod_lt _ (by omega)⟩
  let w₂ : Fin (n - 1) → ZMod k := fun j ↦ a ⟨(s + c / 2 + 1 + j.1) % n, Nat.mod_lt _ (by omega)⟩
  have hu₁_nega : IsNegasymmetricTuple u₁ := isNegasymmetricTuple_iff_forall.mpr fun j ↦
    hsym (s + 1 + j.1) (s + 1 + j.rev.1) (by
      rw [Fin.val_rev, show s + 1 + j.1 + (s + 1 + (c - 1 - (j.1 + 1))) = 2 * s + c by
        have := j.2; omega, Nat.add_mod_right])
  have hu₂_nega : IsNegasymmetricTuple u₂ := isNegasymmetricTuple_iff_forall.mpr fun j ↦
    hsym (s + c / 2 + 1 + j.1) (s + c / 2 + 1 + j.rev.1) (by
      rw [Fin.val_rev, show s + c / 2 + 1 + j.1 + (s + c / 2 + 1 + (c - 1 - (j.1 + 1))) =
        2 * s + c * 2 by have := j.2; omega, Nat.add_mul_mod_self_left])
  have hw₁_nega : IsNegasymmetricTuple w₁ := isNegasymmetricTuple_iff_forall.mpr fun j ↦ by
    dsimp only [w₁]; rw [hmod_n, hmod_n]; obtain ⟨q, hq⟩ := hcn
    exact hsym (s + 1 + j.1) (s + 1 + j.rev.1) (by
      rw [Fin.val_rev, show s + 1 + j.1 + (s + 1 + (n - 1 - (j.1 + 1))) = 2 * s + c * q by
        have := j.2; omega, Nat.add_mul_mod_self_left])
  have hw₂_nega : IsNegasymmetricTuple w₂ := isNegasymmetricTuple_iff_forall.mpr fun j ↦ by
    dsimp only [w₂]; rw [hmod_n, hmod_n]; obtain ⟨q, hq⟩ := hcn
    exact hsym (s + c / 2 + 1 + j.1) (s + c / 2 + 1 + j.rev.1) (by
      rw [Fin.val_rev, show s + c / 2 + 1 + j.1 + (s + c / 2 + 1 + (n - 1 - (j.1 + 1))) =
        2 * s + c * (q + 1) by have := j.2; rw [Nat.mul_succ]; omega, Nat.add_mul_mod_self_left])
  have huniq_c : ∀ r : ℕ,
      IsNegasymmetricTuple (fun j : Fin (c - 1) ↦ ac ⟨(r + j.1) % c, Nat.mod_lt _ hc_pos⟩) →
      r % c = (s + 1) % c ∨ r % c = (s + c / 2 + 1) % c := fun r hr ↦ by
    have hsh_mid : pseudoweight (cyclicShift r ac) = (k : ℚ) * c / 2 := by
      obtain ⟨b, hb, hba⟩ := mem_middleCircuits_iff.mp hac_mid
      rw [pseudoweight_cyclicShift, mem_middlePseudoweightEdges_iff.mp
        ((circuitEdges_subset_middlePseudoweightEdges hb).1 (mem_circuitEdges_iff.mpr hba.symm))]
    have hlast_pw : symbolPseudoweight k (ac ⟨(r + (c - 1)) % c, Nat.mod_lt _ hc_pos⟩) =
        (k : ℚ) / 2 := by
      rw [pseudoweight_split_last hc_pos ac r, hr.pseudoweight_eq hk,
        Nat.cast_sub (by omega : 1 ≤ c)] at hsh_mid; simp only [Nat.cast_one] at hsh_mid; linarith
    have hsym_r := mod_sym_of_isNegasymmetricTuple_pred (by omega : 2 ≤ c) (g := ac) hr
      ((isHalfSymbol_iff_eq_neg hk).mp ((symbolPseudoweight_eq_half_iff hk _).mp hlast_pw))
    obtain ⟨d, hd_lt, hd_mod⟩ := exists_add_mod_eq (r := 2 * s) (x := 2 * r + c - 2) hc_pos
    have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt (by
      rw [← hac_per, tuplePeriod_dvd_iff]; exact cyclicShift_eq_of_two_neg_syms hd_mod hsym hsym_r)
      hd_lt
    rw [hd0, add_zero] at hd_mod
    have h2r_eq : (2 * r) % c = (2 * (s + 1)) % c := by
      have h3 : (2 * s + 2) % c = (2 * r + c - 2 + 2) % c := by
        rw [Nat.add_mod, hd_mod, ← Nat.add_mod]
      rw [show 2 * r + c - 2 + 2 = 2 * r + c by omega, Nat.add_mod_right] at h3
      exact h3.symm.trans (congrArg (· % c) (by omega))
    exact two_mul_eq_mod_implies_half_cases hc_pos hm_eq (by omega) h2r_eq
  have hu_ne : u₁ ≠ u₂ := fun heq ↦ by
    have hsh : cyclicShift m ac = ac := by
      ext i; rw [cyclicShift_apply_mod]
      obtain ⟨j₀, hj₀_lt, hs1j⟩ := exists_add_mod_eq (r := s + 1) (x := i.1) hc_pos
      have hsm1j : (s + c / 2 + 1 + j₀) % c = (i.1 + m) % c := by
        rw [show s + c / 2 + 1 + j₀ = (s + 1 + j₀) + m by omega, Nat.add_mod, hs1j, ← Nat.add_mod]
      by_cases hlt : j₀ < c - 1
      · have hcon' : ac ⟨(s + 1 + j₀) % c, Nat.mod_lt _ hc_pos⟩ =
            ac ⟨(s + c / 2 + 1 + j₀) % c, Nat.mod_lt _ hc_pos⟩ := congrFun heq ⟨j₀, hlt⟩
        exact (congrArg ac (Fin.ext hsm1j.symm)).trans
          (hcon'.symm.trans (congrArg ac (Fin.ext (hs1j.trans (Nat.mod_eq_of_lt i.2)))))
      · have hi_eq : i.1 = s := by
          rw [show j₀ = c - 1 by omega, show s + 1 + (c - 1) = s + c by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt i.2] at hs1j
          exact hs1j.symm
        have hcon' : ac ⟨(s + 1 + (m - 1)) % c, Nat.mod_lt _ hc_pos⟩ =
            ac ⟨(s + c / 2 + 1 + (m - 1)) % c, Nat.mod_lt _ hc_pos⟩ :=
          congrFun heq ⟨m - 1, by omega⟩
        have h1 : (s + 1 + (m - 1)) % c = (i.1 + m) % c := congrArg (· % c) (by omega)
        have h2 : (s + c / 2 + 1 + (m - 1)) % c = i.1 := by
          rw [show s + c / 2 + 1 + (m - 1) = s + c by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), hi_eq]
        exact (congrArg ac (Fin.ext h1.symm)).trans (hcon'.trans (congrArg ac (Fin.ext h2)))
    have := Nat.le_of_dvd hm_pos ((hac_per ▸ tuplePeriod_dvd_iff ac m).mpr hsh); omega
  have hw_ne : w₁ ≠ w₂ := fun heq ↦ hu_ne <| funext fun j ↦ by
    have h1 := congrFun heq ⟨j.1, by omega⟩; dsimp only [w₁, w₂] at h1; rwa [hmod_n, hmod_n] at h1
  have hset_c : {v ∈ circuitVertices (Necklace.mk ac) | IsNegasymmetricTuple v} = {u₁, u₂} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      vertex_mem_circuitVertices_iff_exists_shift]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨r, rfl⟩, hv⟩; rcases huniq_c r hv with hr1 | hr2
      · left; ext j; exact congrArg a (Fin.ext (by simp [Nat.add_mod, hr1]))
      · right; ext j; exact congrArg a (Fin.ext (by simp [Nat.add_mod, hr2]))
    · rintro (rfl | rfl); exacts [⟨⟨s + 1, rfl⟩, hu₁_nega⟩, ⟨⟨s + c / 2 + 1, rfl⟩, hu₂_nega⟩]
  have hset_n : {v ∈ circuitVertices (Necklace.mk a) | IsNegasymmetricTuple v} = {w₁, w₂} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      vertex_mem_circuitVertices_iff_exists_shift]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨r, rfl⟩, hv⟩
      have hrc_nega : IsNegasymmetricTuple
          (fun j : Fin (c - 1) ↦ ac ⟨(r + j.1) % c, Nat.mod_lt _ hc_pos⟩) := by
        rw [isNegasymmetricTuple_iff_forall]; intro j
        have h1 := isNegasymmetricTuple_iff_forall.mp hv ⟨j.1, by have := j.2; omega⟩
        dsimp only at h1; rw [hmod_n, hmod_n] at h1
        obtain ⟨q, hq⟩ := hcn; have hmul := mul_sub_one_add_self (c := c) (by nlinarith : 0 < q)
        exact h1.trans (congrArg Neg.neg (congrArg ac (Fin.ext (by
          simp only [Fin.val_rev]; rw [show r + (n - 1 - (j.1 + 1)) = (r + (c - 1 - (j.1 + 1))) +
            c * (q - 1) by have := j.2; omega, Nat.add_mul_mod_self_left]))))
      rcases huniq_c r hrc_nega with hr1 | hr2
      · left; ext j; dsimp only [w₁]; rw [hmod_n, hmod_n]
        exact congrArg ac (Fin.ext (by simp [Nat.add_mod, hr1]))
      · right; ext j; dsimp only [w₂]; rw [hmod_n, hmod_n]
        exact congrArg ac (Fin.ext (by simp [Nat.add_mod, hr2]))
    · rintro (rfl | rfl); exacts [⟨⟨s + 1, rfl⟩, hw₁_nega⟩, ⟨⟨s + c / 2 + 1, rfl⟩, hw₂_nega⟩]
  have hhalf_n : (fun j : Fin (n - 1) ↦ a ⟨(s + n / 2 + 1 + j.1) % n, Nat.mod_lt _ (by omega)⟩) =
      if Even (n / c) then w₁ else w₂ := by
    obtain ⟨q, hq⟩ := hcn; have hn_2mq : n = 2 * (m * q) := by rw [hq, hm_eq]; ring
    have hhalf_eq : n / 2 = m * q := by omega
    rw [show n / c = q by rw [hq, Nat.mul_div_cancel_left q hc_pos]]
    split_ifs with hq_ev
    · obtain ⟨p, hp⟩ := hq_ev; ext j; dsimp only [w₁]; rw [hmod_n, hmod_n]
      have hmq : m * q = c * p := by rw [hm_eq, hp]; ring
      exact congrArg ac (Fin.ext (by
        dsimp only; rw [show s + n / 2 + 1 + j.1 = (s + 1 + j.1) + c * p by omega,
          Nat.add_mul_mod_self_left]))
    · obtain ⟨p, hp⟩ := Nat.not_even_iff_odd.mp hq_ev; ext j; dsimp only [w₂]; rw [hmod_n, hmod_n]
      have hmq : m * q = m + c * p := by rw [hm_eq, hp]; ring
      exact congrArg ac (Fin.ext (by
        dsimp only; rw [show s + n / 2 + 1 + j.1 = (s + c / 2 + 1 + j.1) + c * p by omega,
          Nat.add_mul_mod_self_left]))
  exact ⟨hn_even, ⟨m, hm_eq⟩, hcn, s, hs_lt, hhalf_s, hhalf_sm, hu₁_nega, hu₂_nega, hu_ne,
    hset_c, hw₁_nega, hw₂_nega, hw_ne, hset_n, hhalf_n⟩

/-- Every circuit in `N_0(n, k)` (`k ≥ 2`, `n ≥ 3`) contains precisely two negasymmetric
`(n - 1)`-tuples. -/
theorem ncard_isNegasymmetricTuple_circuitVertices_of_mem_negaCircuitSet_zero {k n : ℕ}
    (hk : 2 ≤ k) (hn : 3 ≤ n) {C : Necklace (ZMod k) n} (hC : C ∈ negaCircuitSet 0 n k) :
    {v ∈ circuitVertices C | IsNegasymmetricTuple v}.ncard = 2 := by
  obtain ⟨a, rfl⟩ := necklace_exists_rep C
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw_ne, hset, _⟩ :=
    negaCircuitSet_zero_structure hk hn hC
  rw [hset, Set.ncard_pair hw_ne]

/-- Every odd-period negasymmetric circuit in `\mathcal{C}_k(n - 1)` for even `n ≥ 4` contains a
unique negasymmetric `(n - 1)`-tuple. -/
theorem existsUnique_isNegasymmetricTuple_circuitVertices_of_odd {k n : ℕ} (hn : 4 ≤ n)
    (heven : Even n) {C : Necklace (ZMod k) n} (hnega : IsNegasymmetricCircuit C)
    (hodd : Odd (circuitPeriod C)) :
    (∃! v : Fin (n - 1) → ZMod k, v ∈ circuitVertices C ∧ IsNegasymmetricTuple v) ∧
      {v ∈ circuitVertices C | IsNegasymmetricTuple v}.ncard = 1 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨b, ⟨hbC, hb_nega⟩, _⟩ := existsUnique_isNegasymmetricTuple_of_odd_circuitPeriod hnega hodd
  rw [mem_circuitEdges_iff] at hbC; subst hbC; rw [circuitPeriod_mk] at hodd; set m := tuplePeriod b
  have hm_pos : 0 < m := hodd.pos; have hmn : m ∣ n := tuplePeriod_dvd_len b
  have hle : m ≤ n := Nat.le_of_dvd (by omega) hmn; have : NeZero m := ⟨hm_pos.ne'⟩
  have h2m_le : 2 * m ≤ n := by
    obtain ⟨p, hp⟩ := heven
    have := Nat.le_of_dvd (by omega : 0 < p) ((Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left
      (by rw [two_mul, ← hp]; exact hmn)); omega
  have hmb : cyclicShift m b = b := (tuplePeriod_dvd_iff b m).mp dvd_rfl
  let bm : Fin m → ZMod k := fun j ↦ b ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩
  have hbm_per : tuplePeriod bm = m := tuplePeriod_prefix_eq (by omega) b rfl
  have hbm_nega : IsNegasymmetricTuple bm :=
    (isNegasymmetricTuple_iff_prefix_of_cyclicShift_eq hm_pos (by omega) hmn hmb).mp hb_nega
  have hmod_n : ∀ x : ℕ, b ⟨x % n, Nat.mod_lt _ (by omega)⟩ =
      bm ⟨x % m, Nat.mod_lt _ hm_pos⟩ := fun x ↦
    (apply_eq_mod_of_cyclicShift_eq hmb ⟨x % n, Nat.mod_lt _ (by omega)⟩).trans
      (congrArg b (Fin.ext (Nat.mod_mod_of_dvd x hmn)))
  have hsym := mod_sym_of_isNegasymmetricTuple_le hm_pos (le_refl m)
    (by convert hbm_nega using 1; ext j
        exact congrArg bm (Fin.ext (by dsimp only; rw [zero_add, Nat.mod_eq_of_lt j.2])))
    (by simp : (2 * 0 + m - 1) % m = (m - 1) % m)
  let s₀ := (m + 1) / 2; have h2s₀ : 2 * s₀ = m + 1 := by obtain ⟨r, hr⟩ := hodd; omega
  let v₀ : Fin (n - 1) → ZMod k := fun j ↦ b ⟨(s₀ + j.1) % n, Nat.mod_lt _ (by omega)⟩
  have hv₀_mem : v₀ ∈ circuitVertices (Necklace.mk b) :=
    vertex_mem_circuitVertices_iff_exists_shift.mpr ⟨s₀, rfl⟩
  have hv₀_nega : IsNegasymmetricTuple v₀ := isNegasymmetricTuple_iff_forall.mpr fun j ↦ by
    dsimp only [v₀]; rw [hmod_n, hmod_n]; obtain ⟨q, hq⟩ := hmn; have : 2 ≤ q := by nlinarith
    exact hsym (s₀ + j.1) (s₀ + j.rev.1) (by
      rw [Fin.val_rev, show s₀ + j.1 + (s₀ + (n - 1 - (j.1 + 1))) = (m - 1) + m * q by
        have := j.2; omega, Nat.add_mul_mod_self_left])
  have huniq : ∀ v : Fin (n - 1) → ZMod k,
      v ∈ circuitVertices (Necklace.mk b) ∧ IsNegasymmetricTuple v → v = v₀ := by
    rintro v ⟨hvC, hv_nega⟩; obtain ⟨r, rfl⟩ := vertex_mem_circuitVertices_iff_exists_shift.mp hvC
    have hsym_r : ∀ x y : ℕ, (x + y) % m = (2 * r + m + m - 2) % m →
        bm ⟨x % m, Nat.mod_lt _ hm_pos⟩ = -bm ⟨y % m, Nat.mod_lt _ hm_pos⟩ :=
      mod_sym_of_isNegasymmetricTuple_le hm_pos (by omega : m ≤ n - 1)
        (by convert hv_nega using 1; ext j; exact (hmod_n (r + j.1)).symm)
        (by obtain ⟨q, hq⟩ := hmn; have hq_ge : 2 ≤ q := by nlinarith
            have hmul : m * (q - 2) + 2 * m = m * q := by
              rw [show m * (q - 2) + 2 * m = m * (q - 2 + 2) by ring, show q - 2 + 2 = q by omega]
            rw [show 2 * r + (n - 1) - 1 = (2 * r + m + m - 2) + m * (q - 2) by omega,
              Nat.add_mul_mod_self_left])
    obtain ⟨d, hd_lt, hd_mod⟩ := exists_add_mod_eq (r := m - 1) (x := 2 * r + m + m - 2) hm_pos
    have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt (by
      rw [← hbm_per, tuplePeriod_dvd_iff]; exact cyclicShift_eq_of_two_neg_syms hd_mod hsym hsym_r)
      hd_lt
    rw [hd0, add_zero] at hd_mod
    have hr_mod : r % m = s₀ % m := by
      refine Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr hodd) ?_; rw [Nat.ModEq]
      have h3 : (m - 1 + 2) % m = (2 * r + m + m - 2 + 2) % m := by
        rw [Nat.add_mod, hd_mod, ← Nat.add_mod]
      rw [show m - 1 + 2 = 1 + m by omega, Nat.add_mod_right,
        show 2 * r + m + m - 2 + 2 = 2 * r + m * 2 by omega, Nat.add_mul_mod_self_left] at h3
      rw [← h3, h2s₀, Nat.add_comm, Nat.add_mod_right]
    ext j; dsimp only [v₀]; rw [hmod_n, hmod_n]
    exact congrArg bm (Fin.ext (by dsimp only; rw [Nat.add_mod, hr_mod, ← Nat.add_mod]))
  exact ⟨⟨v₀, ⟨hv₀_mem, hv₀_nega⟩, huniq⟩, by
    rw [show {v ∈ circuitVertices (Necklace.mk b) | IsNegasymmetricTuple v} = {v₀} by
      ext v; exact ⟨fun hv ↦ Set.mem_singleton_iff.mpr (huniq v hv),
        fun hv ↦ Set.mem_singleton_iff.mp hv ▸ ⟨hv₀_mem, hv₀_nega⟩⟩, Set.ncard_singleton]⟩

/-- Appending a negation-fixed symbol `x` (`0` or `k / 2`) to a negasymmetric `m`-tuple `u`
yields a negasymmetric circuit `[snocTuple u x]` in `\mathcal{C}_k(m)`. -/
theorem snocTuple_mem_middleCircuits_and_isNegasymmetricCircuit {k m : ℕ} (hk : 2 ≤ k)
    {u : Fin m → ZMod k} (hu : IsNegasymmetricTuple u) {x : ZMod k} (hx : IsHalfSymbol k x) :
    Necklace.mk (snocTuple u x) ∈ middleCircuits k (m + 1) ∧
      IsNegasymmetricCircuit (Necklace.mk (snocTuple u x)) := by
  have hpw : pseudoweight (snocTuple u x) = (k : ℚ) * (m + 1 : ℕ) / 2 := by
    rw [pseudoweight_snocTuple, hu.pseudoweight_eq hk, (symbolPseudoweight_eq_half_iff hk x).mpr hx]
    push_cast; ring
  refine ⟨mem_middleCircuits_iff.mpr ⟨snocTuple u x, mem_middlePseudoweightEdges_iff.mpr hpw, rfl⟩,
    (isNegasymmetricCircuit_iff_exists_cyclicShift (snocTuple u x)).mpr ⟨m, ?_⟩⟩
  have : NeZero (m + 1) := ⟨by omega⟩
  ext i; rw [cyclicShift_apply_mod, Pi.neg_apply, tupleReverse_apply]
  by_cases hi : i.1 = 0
  · rw [show (⟨(i.1 + m) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
        ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by simp [hi, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]),
      show i.rev = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext (by simp [Fin.val_rev, hi]),
      snocTuple_apply_last]; exact (isHalfSymbol_iff_eq_neg hk).mp hx
  · have hlt1 : i.1 - 1 < m := by have := i.2; omega
    have hmod : (i.1 + m) % (m + 1) = i.1 - 1 := by
      rw [show i.1 + m = (i.1 - 1) + (m + 1) by have := i.2; omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [snocTuple_apply_of_lt _ _ _ (by dsimp only; omega),
      snocTuple_apply_of_lt _ _ _ (by rw [Fin.val_rev]; have := i.2; omega)]
    exact (congrArg u (Fin.ext hmod)).trans ((isNegasymmetricTuple_iff_forall.mp hu
      ⟨i.1 - 1, hlt1⟩).trans (congrArg Neg.neg (congrArg u (Fin.ext (by
        simp only [Fin.val_rev]; have := i.2; omega)))))

/-- Appending distinct symbols to the same tuple produces distinct cyclic-shift circuits. -/
theorem snocTuple_eq_of_necklace_eq {α : Type*} {m : ℕ}
    {u : Fin m → α} {x₁ x₂ : α} (h : Necklace.mk (snocTuple u x₁) = Necklace.mk (snocTuple u x₂)) :
    x₁ = x₂ := by
  classical
  obtain ⟨r, hr⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp h
  have hcount : ∀ y : α,
      (∑ i : Fin (m + 1), if snocTuple u y i = x₁ then (1 : ℕ) else 0) =
        (∑ i : Fin m, if u i = x₁ then 1 else 0) + (if y = x₁ then 1 else 0) := fun y ↦ by
    rw [Fin.sum_univ_castSucc, show snocTuple u y (Fin.last m) = y from snocTuple_apply_last u y]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by
      rw [snocTuple_apply_of_lt u y i.castSucc i.2]; rfl)
  have hshift_sum :
      (∑ i : Fin (m + 1), if cyclicShift r (snocTuple u x₁) i = x₁ then (1 : ℕ) else 0) =
        ∑ i : Fin (m + 1), if snocTuple u x₁ i = x₁ then 1 else 0 := by
    simp_rw [cyclicShift_apply]
    exact Equiv.sum_comp ((TauCeti.cyclicShiftPerm (m + 1)) ^ r)
      (fun i : Fin (m + 1) ↦ if snocTuple u x₁ i = x₁ then 1 else 0)
  rw [hr, hcount x₂, hcount x₁] at hshift_sum
  by_cases hxx : x₂ = x₁; · exact hxx.symm
  · simp only [hxx, ↓reduceIte] at hshift_sum; omega

/-- Converse characterization: if `u` is
a negasymmetric `(n - 1)`-tuple (`n = 2^t * c` with `t > 0`, `Odd c`, `n ≥ 4`), `x` is a
negation-fixed symbol, and `[snocTuple u x]` contains a negasymmetric `n`-tuple, then:
(i) `[snocTuple u x]` has odd period dividing `c`; (ii) `[snocTuple u x]` contains precisely one
negasymmetric tuple; (iii) the `(c - 1)`-th entry of `snocTuple u x` is `x`, `snocTuple u x` is
`c`-periodic, and its length-`c` prefix circuit belongs to `N_1(c, k)`. -/
theorem snocTuple_circuit_props_of_exists_negasymmetric {k n t c : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (ht : 0 < t) (hc : Odd c) (hn_eq : n = 2 ^ t * c)
    {u : Fin (n - 1) → ZMod k} (hu : IsNegasymmetricTuple u) {x : ZMod k} (hx : IsHalfSymbol k x)
    (hex : ∃ b ∈ circuitEdges (Necklace.mk (snocTuple u x)), IsNegasymmetricTuple b) :
    let a : Fin n → ZMod k := fun i ↦ snocTuple u x ⟨i.1, by omega⟩
    let C := Necklace.mk a
    have hcn : c ≤ n := Nat.le_of_dvd (by omega) ⟨2 ^ t, by rw [hn_eq, mul_comm]⟩
    Odd (circuitPeriod C) ∧
      circuitPeriod C ∣ c ∧
      {b ∈ circuitEdges C | IsNegasymmetricTuple b}.ncard = 1 ∧
      a ⟨c - 1, by have := hc.pos; omega⟩ = x ∧
      (∀ i : Fin n, a i = a ⟨i.1 % c, by have := Nat.mod_lt i.1 hc.pos; omega⟩) ∧
      Necklace.mk (fun j : Fin c ↦ a ⟨j.1, by have := j.2; omega⟩) ∈ negaCircuitSet 1 c k := by
  intro a C _hcn_le; have hc_pos : 0 < c := hc.pos
  have h2t_ge : 2 ≤ 2 ^ t := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) ht)
  have hcn : c ∣ n := ⟨2 ^ t, by rw [hn_eq, mul_comm]⟩; have hle_c : c < n := by nlinarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have : NeZero (m + 1) := ⟨by omega⟩; have ha_eq : a = snocTuple u x := rfl
  have ha_mid_nega := snocTuple_mem_middleCircuits_and_isNegasymmetricCircuit hk hu hx
  obtain ⟨b, hbC, hb_nega⟩ := hex
  obtain ⟨r, rfl⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp (mem_circuitEdges_iff.mp hbC).symm
  have hsym1 : ∀ p q : ℕ, (p + q) % (m + 1) = (m - 1) % (m + 1) →
      a ⟨p % (m + 1), Nat.mod_lt _ (by omega)⟩ = -a ⟨q % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
    have hlast : a ⟨(0 + (m + 1 - 1)) % (m + 1), Nat.mod_lt _ (by omega)⟩ =
        -a ⟨(0 + (m + 1 - 1)) % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
      have hm_mod : (0 + (m + 1 - 1)) % (m + 1) = m := by
        rw [zero_add, Nat.add_sub_cancel, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
      have hidx : a ⟨(0 + (m + 1 - 1)) % (m + 1), Nat.mod_lt _ (by omega)⟩ = x :=
        (congrArg (snocTuple u x) (Fin.ext hm_mod)).trans (snocTuple_apply_last u x)
      rw [hidx]; exact (isHalfSymbol_iff_eq_neg hk).mp hx
    have hpre : IsNegasymmetricTuple
        (fun j : Fin (m + 1 - 1) ↦ a ⟨(0 + j.1) % (m + 1), Nat.mod_lt _ (by omega)⟩) := by
      rw [isNegasymmetricTuple_iff_forall]; intro j
      have hj_lt : j.1 < m := by have := j.2; omega
      have hrv_lt : m - 1 - j.1 < m := by omega
      have h1 : a ⟨(0 + j.1) % (m + 1), Nat.mod_lt _ (by omega)⟩ = u ⟨j.1, hj_lt⟩ :=
        (congrArg (snocTuple u x) (Fin.ext (by
          dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega : j.1 < m + 1)]))).trans
          (snocTuple_apply_of_lt u x ⟨j.1, by omega⟩ hj_lt)
      have h2 : a ⟨(0 + j.rev.1) % (m + 1), Nat.mod_lt _ (by omega)⟩ =
          u ⟨m - 1 - j.1, hrv_lt⟩ :=
        (congrArg (snocTuple u x) (Fin.ext (by
          dsimp only; rw [zero_add, Fin.val_rev, Nat.mod_eq_of_lt (by have := j.2; omega)]
          have := j.2; omega))).trans (snocTuple_apply_of_lt u x ⟨m - 1 - j.1, by omega⟩ hrv_lt)
      rw [h1, h2]
      exact (isNegasymmetricTuple_iff_forall.mp hu ⟨j.1, hj_lt⟩).trans
        (congrArg Neg.neg (congrArg u (Fin.ext (by simp only [Fin.val_rev]; omega))))
    exact fun p q hpq ↦ mod_sym_of_isNegasymmetricTuple_pred (by omega : 2 ≤ m + 1) (g := a)
      (r := 0) hpre hlast p q (hpq.trans (congrArg (· % (m + 1)) (by omega)))
  have hsym2 : ∀ p q : ℕ, (p + q) % (m + 1) = (2 * r + m) % (m + 1) →
      a ⟨p % (m + 1), Nat.mod_lt _ (by omega)⟩ = -a ⟨q % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
    have hb_nega' : IsNegasymmetricTuple
        (fun j : Fin (m + 1) ↦ a ⟨(r + j.1) % (m + 1), Nat.mod_lt _ (by omega)⟩) := by
      rw [isNegasymmetricTuple_iff_forall]; intro j
      have h1 := isNegasymmetricTuple_iff_forall.mp hb_nega ⟨j.1, by omega⟩
      rw [← ha_eq, cyclicShift_apply_mod, cyclicShift_apply_mod] at h1
      exact (congrArg a (Fin.ext (by dsimp only; rw [Nat.add_comm]; rfl))).trans
        (h1.trans (congrArg Neg.neg (congrArg a (Fin.ext (by
          dsimp only; rw [Fin.val_rev, Fin.val_rev, Nat.add_comm]; rfl)))))
    exact mod_sym_of_isNegasymmetricTuple_le (by omega : 0 < m + 1) (le_refl (m + 1)) (r := r)
      hb_nega' (congrArg (· % (m + 1)) (by omega))
  have hodd_per : Odd (circuitPeriod C) := Odd.of_dvd_nat (⟨r, rfl⟩ : Odd (2 * r + 1))
    (by dsimp only [C]; rw [circuitPeriod_mk, tuplePeriod_dvd_iff]
        exact cyclicShift_eq_of_two_neg_syms (A := m - 1) (B := 2 * r + m)
          (congrArg (· % (m + 1)) (by omega)) hsym1 hsym2)
  have hdvd_c : circuitPeriod C ∣ c :=
    odd_dvd_of_dvd_pow_two_mul hodd_per (by rw [← hn_eq]; exact circuitPeriod_dvd_len C)
  have hper_mod : ∀ i : Fin (m + 1), a i = a ⟨i.1 % c, by have := Nat.mod_lt i.1 hc_pos; omega⟩ :=
    fun i ↦ apply_eq_mod_of_cyclicShift_eq ((tuplePeriod_dvd_iff a c).mp
      (circuitPeriod_mk a ▸ hdvd_c)) i
  have hac1 : a ⟨c - 1, by omega⟩ = x := by
    have h1 := hper_mod ⟨m, by omega⟩
    have hmod : m % c = c - 1 := by
      obtain ⟨q, hq⟩ := hcn; have hmul := mul_sub_one_add_self (c := c) (by nlinarith : 0 < q)
      rw [show m = (c - 1) + c * (q - 1) by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [show a ⟨m, by omega⟩ = x from snocTuple_apply_last u x] at h1
    exact (congrArg a (Fin.ext hmod)).symm.trans h1.symm
  have hpair := (mem_middleCircuits_and_isNegasymmetricCircuit_mk_iff_prefix hc_pos (by omega)
    hcn (circuitPeriod_mk a ▸ hdvd_c)).mp ha_mid_nega
  exact ⟨hodd_per, hdvd_c, ncard_isNegasymmetricTuple_of_odd_circuitPeriod ha_mid_nega.2 hodd_per,
    hac1, hper_mod, mem_negaCircuitSet_one_of_odd_circuitPeriod hpair.1 hpair.2
      (hc.of_dvd_nat (circuitPeriod_dvd_len _))⟩

end EvenCaseStructure

/-! ### Exact enumeration of `|N_0(n, k)|`, `|N_1(n, k)|`, and `|N_2(n, k)|` for even `n` -/

section EvenCaseEnumeration

private lemma even_of_pow_two_mul_pos {n t m : ℕ} (ht : 0 < t) (hn_eq : n = 2 ^ t * m) :
    Even n := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  exact ⟨2 ^ t' * m, by rw [hn_eq, pow_succ']; ring⟩

/-- For `k ≥ 2` and `n = 2^t * m` (`Odd m`), `|N_1(n, k)| = \delta k^{(m - 1) / 2}` and every
circuit in `N_1(n, k)` has period dividing `m`
(Lemma 4.8(ii), `Adding_tuples_260814_w_bbl.tex:1096–1097`). -/
theorem ncard_negaCircuitSet_one_of_even {k n t m : ℕ} (hk : 2 ≤ k) (hm : Odd m)
    (hn_eq : n = 2 ^ t * m) :
    (negaCircuitSet 1 n k).ncard = parityFactor k * k ^ ((m - 1) / 2) ∧
      ∀ C ∈ negaCircuitSet 1 n k, circuitPeriod C ∣ m :=
  ncard_negaCircuitSet_one_pow_two_mul_odd hk hm hn_eq

/-- For `k ≥ 2` and `n = 2^t * m` (`t > 0`, `Odd m`), `2 |N_2(n, k)| + |N_1(n, k)| = k^{n / 2}` and
`|N_2(n, k)| = (k^{n / 2} - \delta k^{(m - 1) / 2}) / 2`
(Lemma 4.8(iii), `Adding_tuples_260814_w_bbl.tex:1098`). -/
theorem ncard_negaCircuitSet_two_of_even {k n t m : ℕ} (hk : 2 ≤ k) (ht : 0 < t) (hm : Odd m)
    (hn_eq : n = 2 ^ t * m) :
    2 * (negaCircuitSet 2 n k).ncard + (negaCircuitSet 1 n k).ncard = k ^ (n / 2) ∧
      (negaCircuitSet 2 n k).ncard = (k ^ (n / 2) - parityFactor k * k ^ ((m - 1) / 2)) / 2 := by
  have : NeZero k := ⟨by omega⟩; have hn_even := even_of_pow_two_mul_pos ht hn_eq
  classical
  let S₁ := (negaCircuitSet 1 n k).toFinite.toFinset
  let S₂ := (negaCircuitSet 2 n k).toFinite.toFinset
  have hpart : {a : Fin n → ZMod k | IsNegasymmetricTuple a} =
      ⋃ C ∈ ((S₁ ∪ S₂ : Finset (Necklace (ZMod k) n)) : Set (Necklace (ZMod k) n)),
        {a ∈ circuitEdges C | IsNegasymmetricTuple a} := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_union,
      S₁, S₂, Set.Finite.mem_toFinset, mem_circuitEdges_iff, exists_prop]
    refine ⟨fun ha ↦ ⟨Necklace.mk a, ?_, rfl, ha⟩, fun ⟨_, _, _, ha⟩ ↦ ha⟩
    have hmem : Necklace.mk a ∈ {C ∈ middleCircuits k n | IsNegasymmetricCircuit C} :=
      ⟨mem_middleCircuits_iff.mpr
        ⟨a, mem_middlePseudoweightEdges_iff.mpr (ha.pseudoweight_eq hk), rfl⟩,
       isNegasymmetricCircuit_iff.mpr ⟨a, mem_circuitEdges_iff.mpr rfl,
        a, mem_circuitEdges_iff.mpr rfl, isNegasymmetricTuple_iff.mp ha⟩⟩
    rw [negaCircuits_eq_union_zero_one_two] at hmem
    rcases hmem with (h0 | h1) | h2
    · have := (Set.ncard_pos ((finite_circuitEdges _).subset (Set.sep_subset _ _))).mpr
        ⟨a, mem_circuitEdges_iff.mpr rfl, ha⟩
      have := (mem_negaCircuitSet_iff.mp h0).2.2; omega
    exacts [.inl h1, .inr h2]
  have hsum := congrArg Set.ncard hpart
  have hsum_i : ∀ i : ℕ, (∑ C ∈ (negaCircuitSet i n k).toFinite.toFinset,
        {a ∈ circuitEdges C | IsNegasymmetricTuple a}.ncard) = i * (negaCircuitSet i n k).ncard :=
    fun i ↦ (sum_const_card_mul _ _ i fun C hC ↦
      (mem_negaCircuitSet_iff.mp ((Set.Finite.mem_toFinset _).mp hC)).2.2).trans
      (by rw [← ncard_eq_card_toFinset])
  rw [card_negasymmetricTuples hk,
    show (if Even k ∧ Odd n then 2 else 1) = 1 by simp [Nat.not_odd_iff_even.mpr hn_even],
    one_mul, ncard_biUnion_sep_circuitEdges,
    Finset.sum_union (disjoint_negaFinset (by omega : 1 ≠ 2)), hsum_i 1, hsum_i 2] at hsum
  have hN1 := (ncard_negaCircuitSet_one_of_even hk hm hn_eq).1; exact ⟨by omega, by omega⟩

/-- For `k ≥ 2` and `n = 2^t * m` (`n ≥ 4`, `t > 0`, `Odd m`),
`2 |N_0(n, k)| + |N_1(n, k)| = \delta^2 k^{(n - 2) / 2}` and
`|N_0(n, k)| = \delta (\delta k^{(n - 2) / 2} - k^{(m - 1) / 2}) / 2`
(Lemma 4.8(i), `Adding_tuples_260814_w_bbl.tex:1094–1095`). -/
theorem ncard_negaCircuitSet_zero_of_even {k n t m : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) (ht : 0 < t)
    (hm : Odd m) (hn_eq : n = 2 ^ t * m) :
    2 * (negaCircuitSet 0 n k).ncard + (negaCircuitSet 1 n k).ncard =
        parityFactor k ^ 2 * k ^ ((n - 2) / 2) ∧
      (negaCircuitSet 0 n k).ncard =
        parityFactor k * (parityFactor k * k ^ ((n - 2) / 2) - k ^ ((m - 1) / 2)) / 2 := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hn_even := even_of_pow_two_mul_pos ht (by simpa using hn_eq)
  have hn1_odd : Odd m' := by obtain ⟨r, hr⟩ := hn_even; exact ⟨r - 1, by omega⟩
  classical
  let U := {u : Fin m' → ZMod k | IsNegasymmetricTuple u}.toFinite.toFinset
  let S₀ := (negaCircuitSet 0 (m' + 1) k).toFinite.toFinset
  let S₁ := (negaCircuitSet 1 (m' + 1) k).toFinite.toFinset
  have hd01 : Disjoint S₀ S₁ := disjoint_negaFinset (by omega : 0 ≠ 1)
  have hU_card : U.card = parityFactor k * k ^ ((m' + 1 - 2) / 2) := by
    rw [← ncard_eq_card_toFinset, card_negasymmetricTuples hk,
      even_and_odd_ite_eq_parityFactor hn1_odd,
      show m' / 2 = (m' + 1 - 2) / 2 by obtain ⟨r, hr⟩ := hn_even; omega]
  have hfiber_U : ∀ u ∈ U, ((S₀ ∪ S₁).filter (fun C ↦
      ∃ b ∈ circuitEdges C, (fun i : Fin m' ↦ b ⟨i.1, by omega⟩) = u)).card = parityFactor k := by
    intro u huU; have hu : IsNegasymmetricTuple u := (Set.Finite.mem_toFinset _).mp huU
    have hset : (((S₀ ∪ S₁).filter (fun C ↦ ∃ b ∈ circuitEdges C,
          (fun i : Fin m' ↦ b ⟨i.1, by omega⟩) = u)) : Set (Necklace (ZMod k) (m' + 1))) =
        (fun x ↦ Necklace.mk (snocTuple u x)) '' {x : ZMod k | IsHalfSymbol k x} := by
      ext C; simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_image, Set.mem_ofPred_eq,
        Finset.mem_union, S₀, S₁, Set.Finite.mem_toFinset]
      refine ⟨?_, ?_⟩
      · rintro ⟨hC01, b, hbC, rfl⟩
        obtain ⟨d, hd, hdb⟩ := mem_middleCircuits_iff.mp
          (hC01.elim (fun h ↦ (mem_negaCircuitSet_iff.mp h).1)
            (fun h ↦ (mem_negaCircuitSet_iff.mp h).1))
        have hb_mid := mem_middlePseudoweightEdges_iff.mp
          ((circuitEdges_subset_middlePseudoweightEdges hd).1 (hdb ▸ hbC))
        have hsnoc : b = snocTuple (fun i : Fin m' ↦ b ⟨i.1, by omega⟩) (b ⟨m', by omega⟩) := by
          ext i; rw [snocTuple_def]; by_cases hi : i.1 < m'
          · simp [hi]
          · have hi_eq : i.1 = m' := by have := i.2; omega
            simp only [hi, ↓reduceDIte]; exact congrArg b (Fin.ext hi_eq)
        refine ⟨b ⟨m', by omega⟩, ?_, (congrArg Necklace.mk hsnoc.symm).trans
          (mem_circuitEdges_iff.mp hbC)⟩
        have hpw := congrArg pseudoweight hsnoc
        rw [hb_mid, pseudoweight_snocTuple, hu.pseudoweight_eq hk] at hpw
        exact (symbolPseudoweight_eq_half_iff hk _).mp (by push_cast at hpw; linarith)
      · rintro ⟨x, hx, rfl⟩
        refine ⟨?_, ⟨snocTuple u x, mem_circuitEdges_iff.mpr rfl,
          funext fun j ↦ snocTuple_apply_of_lt u x ⟨j.1, by omega⟩ j.2⟩⟩
        have hmn := snocTuple_mem_middleCircuits_and_isNegasymmetricCircuit hk hu hx
        by_cases hex : ∃ b ∈ circuitEdges (Necklace.mk (snocTuple u x)), IsNegasymmetricTuple b
        · exact .inr (mem_negaCircuitSet_iff.mpr ⟨hmn.1, hmn.2,
            (snocTuple_circuit_props_of_exists_negasymmetric hk hn ht hm hn_eq hu hx hex).2.2.1⟩)
        · push Not at hex
          have hemp : {b ∈ circuitEdges (Necklace.mk (snocTuple u x)) | IsNegasymmetricTuple b} =
              ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ hex b hb.1 hb.2
          exact .inl (mem_negaCircuitSet_iff.mpr ⟨hmn.1, hmn.2, by rw [hemp, Set.ncard_empty]⟩)
    rw [← Set.ncard_coe_finset, hset,
      ncard_image_of_injOn' (Set.toFinite _) (fun _ _ _ _ h12 ↦ snocTuple_eq_of_necklace_eq h12),
      ncard_isHalfSymbol hk]
  have hfiber_C : ∀ C ∈ S₀ ∪ S₁,
      (U.filter (fun u ↦ ∃ b ∈ circuitEdges C, (fun i : Fin m' ↦ b ⟨i.1, by omega⟩) = u)).card =
        if C ∈ S₀ then 2 else 1 := fun C hCS ↦ by
    rw [show (U.filter (fun u ↦ ∃ b ∈ circuitEdges C,
          (fun i : Fin m' ↦ b ⟨i.1, by omega⟩) = u)).card =
        {v ∈ circuitVertices C | IsNegasymmetricTuple v}.ncard by
      rw [← Set.ncard_coe_finset]; refine congrArg Set.ncard (Set.ext fun v ↦ ?_)
      simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, U,
        and_comm, mem_circuitVertices_iff]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨b, hb, hbu⟩ ↦ ⟨b, hbu, hb⟩, fun ⟨b, hbu, hb⟩ ↦ ⟨b, hb, hbu⟩⟩]
    by_cases hC0 : C ∈ S₀
    · simp only [hC0, ↓reduceIte]
      exact ncard_isNegasymmetricTuple_circuitVertices_of_mem_negaCircuitSet_zero hk (by omega)
        ((Set.Finite.mem_toFinset _).mp hC0)
    · simp only [hC0, ↓reduceIte]
      have hC1 := (Set.Finite.mem_toFinset _).mp ((Finset.mem_union.mp hCS).resolve_left hC0)
      exact (existsUnique_isNegasymmetricTuple_circuitVertices_of_odd hn hn_even
        (mem_negaCircuitSet_iff.mp hC1).2.1 (odd_circuitPeriod_of_mem_negaCircuitSet_one hC1)).2
  have hrel : 2 * (negaCircuitSet 0 (m' + 1) k).ncard + (negaCircuitSet 1 (m' + 1) k).ncard =
      parityFactor k ^ 2 * k ^ ((m' + 1 - 2) / 2) := by
    have hdouble : (∑ u ∈ U, ((S₀ ∪ S₁).filter (fun C ↦
        ∃ b ∈ circuitEdges C, (fun i : Fin m' ↦ b ⟨i.1, by omega⟩) = u)).card) =
        ∑ C ∈ S₀ ∪ S₁, (U.filter (fun u ↦
          ∃ b ∈ circuitEdges C, (fun i : Fin m' ↦ b ⟨i.1, by omega⟩) = u)).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
    rw [Finset.sum_congr rfl hfiber_U, Finset.sum_const, smul_eq_mul, hU_card,
      Finset.sum_congr rfl hfiber_C, Finset.sum_union hd01,
      sum_const_card_mul S₀ _ 2 (fun C hC ↦ by simp [hC]),
      sum_const_card_mul S₁ _ 1 (fun C hC ↦ by simp [Finset.disjoint_right.mp hd01 hC]),
      one_mul, ← ncard_eq_card_toFinset, ← ncard_eq_card_toFinset] at hdouble
    exact hdouble.symm.trans (by ring)
  have hN1 := (ncard_negaCircuitSet_one_of_even hk hm hn_eq).1
  change (negaCircuitSet 1 (m' + 1) k).ncard = parityFactor k * k ^ ((m - 1) / 2) at hN1
  have hmul : parityFactor k * (parityFactor k * k ^ ((m' + 1 - 2) / 2) - k ^ ((m - 1) / 2)) =
      parityFactor k ^ 2 * k ^ ((m' + 1 - 2) / 2) - parityFactor k * k ^ ((m - 1) / 2) := by
    rw [Nat.mul_sub, sq, mul_assoc]
  exact ⟨hrel, by
    change (negaCircuitSet 0 (m' + 1) k).ncard =
      parityFactor k * (parityFactor k * k ^ ((m' + 1 - 2) / 2) - k ^ ((m - 1) / 2)) / 2; omega⟩

end EvenCaseEnumeration

/-! ### Cardinality lower bound for `X_k(n - 1)`, closed forms, and counterexample witness -/

section MainBound

private lemma circuitPeriod_circuitNegReverse {k n : ℕ} (C : Necklace (ZMod k) n) :
    circuitPeriod (circuitNegReverse C) = circuitPeriod C := by
  obtain ⟨a, rfl⟩ := necklace_exists_rep C
  rw [circuitNegReverse_mk, circuitPeriod_mk, circuitPeriod_mk]
  refine Nat.dvd_antisymm ?_ ?_ <;> rw [tuplePeriod_dvd_iff]
  · have h := cyclicShift_neg_tupleReverse_cyclicShift (tuplePeriod a) a
    rwa [(tuplePeriod_dvd_iff a _).mp dvd_rfl] at h
  · have hr : cyclicShift (tuplePeriod (-tupleReverse a)) (-tupleReverse a) = -tupleReverse a :=
      (tuplePeriod_dvd_iff _ _).mp dvd_rfl
    have h := cyclicShift_neg_tupleReverse_cyclicShift (tuplePeriod (-tupleReverse a))
      (-tupleReverse a)
    rwa [hr, tupleReverse_neg, neg_neg, tupleReverse_tupleReverse] at h

/-- For `k ≥ 2`, twice the cardinality of any enlarged edge set `X` equals twice `|E_k(n - 1)|`
plus the number of edges in non-negasymmetric circuits of `\mathcal{C}_k(n - 1)`. -/
theorem two_mul_ncard_of_isEnlargedEdgeSet {k n : ℕ} (hk : 2 ≤ k)
    {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    2 * X.ncard =
      2 * (lowerPseudoweightEdges k n).ncard + (nonNegasymmetricMiddleEdges k n).ncard := by
  have : NeZero k := ⟨by omega⟩; rw [isEnlargedEdgeSet_def] at hX
  obtain ⟨T, hT_sub, hT_pair, rfl⟩ := hX; classical
  set E₀ := lowerPseudoweightEdges k n; set U := ⋃ C ∈ T, circuitEdges C
  let TF := T.toFinite.toFinset; let TF' := (circuitNegReverse '' T).toFinite.toFinset
  have hdisj_E0U : Disjoint E₀ U := Set.disjoint_left.mpr fun b hb0 hbU ↦ by
    obtain ⟨C, hCT, hbC⟩ := Set.mem_iUnion₂.mp hbU
    obtain ⟨a, ha, hba⟩ := mem_middleCircuits_iff.mp (hT_sub C hCT).1
    linarith [mem_lowerPseudoweightEdges_iff.mp hb0, mem_middlePseudoweightEdges_iff.mp
      ((circuitEdges_subset_middlePseudoweightEdges ha).1 (hba ▸ hbC))]
  have hdisj_TT' : Disjoint TF TF' := Finset.disjoint_left.mpr fun C h1 h2 ↦ by
    rw [Set.Finite.mem_toFinset] at h1 h2; obtain ⟨D, hDT, rfl⟩ := h2
    exact (hT_pair D (hT_sub D hDT).1 (hT_sub D hDT).2).mp hDT h1
  have hsum_TF' : (∑ C ∈ TF', circuitPeriod C) = ∑ C ∈ TF, circuitPeriod C := by
    rw [show TF' = TF.image circuitNegReverse by
      ext C; simp only [TF', TF, Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_image],
      Finset.sum_image fun C₁ _ C₂ _ h12 ↦ by
        have := congrArg circuitNegReverse h12
        rwa [circuitNegReverse_circuitNegReverse, circuitNegReverse_circuitNegReverse] at this]
    exact Finset.sum_congr rfl fun C _ ↦ circuitPeriod_circuitNegReverse C
  have hnon_eq : nonNegasymmetricMiddleEdges k n =
      ⋃ C ∈ ((TF ∪ TF' : Finset (Necklace (ZMod k) n)) : Set (Necklace (ZMod k) n)),
        circuitEdges C := by
    ext b; simp only [mem_nonNegasymmetricMiddleEdges_iff, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_union, TF, TF', Set.Finite.mem_toFinset, Set.mem_image, mem_circuitEdges_iff]
    refine ⟨fun ⟨hb_mid, hb_nn⟩ ↦ ?_, ?_⟩
    · have hmc : Necklace.mk b ∈ middleCircuits k n := mem_middleCircuits_iff.mpr ⟨b, hb_mid, rfl⟩
      by_cases hbT : Necklace.mk b ∈ T
      · exact ⟨Necklace.mk b, .inl hbT, rfl⟩
      · exact ⟨Necklace.mk b, .inr ⟨circuitNegReverse (Necklace.mk b), by
          by_contra hnot; exact hbT ((hT_pair _ hmc hb_nn).mpr hnot),
          circuitNegReverse_circuitNegReverse _⟩, rfl⟩
    · rintro ⟨C, hCT | ⟨D, hDT, hDC⟩, hbC⟩
      · obtain ⟨a, ha, hab⟩ := mem_middleCircuits_iff.mp (hT_sub C hCT).1
        exact ⟨(circuitEdges_subset_middlePseudoweightEdges ha).1
          (mem_circuitEdges_iff.mpr (hbC.trans hab.symm)), hbC ▸ (hT_sub C hCT).2⟩
      · obtain ⟨a, ha, hab⟩ :=
          mem_middleCircuits_iff.mp (circuitNegReverse_mem_middleCircuits hk (hT_sub D hDT).1)
        exact ⟨(circuitEdges_subset_middlePseudoweightEdges ha).1
          (mem_circuitEdges_iff.mpr (hbC.trans (hDC.symm.trans hab.symm))),
          hbC ▸ hDC ▸ (disjoint_circuitEdges_circuitNegReverse (hT_sub D hDT).2).1⟩
  rw [Set.ncard_union_eq hdisj_E0U (Set.toFinite _) (Set.toFinite _),
    show (nonNegasymmetricMiddleEdges k n).ncard = 2 * U.ncard by
      rw [hnon_eq, ncard_biUnion_circuitEdges, Finset.sum_union hdisj_TT', hsum_TF',
        show U.ncard = ∑ C ∈ TF, circuitPeriod C by
          rw [show U = ⋃ C ∈ (TF : Set (Necklace (ZMod k) n)), circuitEdges C by
            ext b; simp [U, TF], ncard_biUnion_circuitEdges], two_mul]]; ring

/-- Lower bound on the cardinality of any enlarged edge set `X`, valid
for all `k ≥ 2` and `n = 2^t * m` (`t ≥ 0`, `Odd m`). -/
theorem sBound_le_ncard_of_isEnlargedEdgeSet {k n t m : ℕ} (hk : 2 ≤ k) (hm : Odd m)
    (hn_eq : n = 2 ^ t * m) {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    max (((k : ℤ) ^ n - (pseudoweightCount k n ((k : ℚ) * n / 2) : ℤ)) / 2) (sBound k n) ≤
      (X.ncard : ℤ) := by
  have h2X : 2 * (X.ncard : ℤ) = 2 * ((lowerPseudoweightEdges k n).ncard : ℤ) +
      ((nonNegasymmetricMiddleEdges k n).ncard : ℤ) :=
    mod_cast two_mul_ncard_of_isEnlargedEdgeSet hk hX
  have h2E : 2 * ((lowerPseudoweightEdges k n).ncard : ℤ) +
      (pseudoweightCount k n ((k : ℚ) * n / 2) : ℤ) = (k : ℤ) ^ n :=
    mod_cast two_mul_ncard_lowerPseudoweightEdges_add hk (n := n)
  have hw := lower_bound_ncard_nonNegasymmetricMiddleEdges hk hm hn_eq
  refine max_le (by omega) ?_; rw [sBound_def, oddPart_eq_of_pow_two_mul_odd hm hn_eq]; omega

/-- Specialization of `sBound_le_ncard_of_isEnlargedEdgeSet` to the canonical `enlargedEdgeSet k
n`. -/
theorem sBound_le_ncard_enlargedEdgeSet {k n t m : ℕ} (hk : 2 ≤ k) (hm : Odd m)
    (hn_eq : n = 2 ^ t * m) :
    max (((k : ℤ) ^ n - (pseudoweightCount k n ((k : ℚ) * n / 2) : ℤ)) / 2) (sBound k n) ≤
      ((enlargedEdgeSet k n).ncard : ℤ) :=
  sBound_le_ncard_of_isEnlargedEdgeSet hk hm hn_eq (isEnlargedEdgeSet_enlargedEdgeSet (by omega))

/-- When `n` is prime, the cardinality of any enlarged edge set `X` equals `sBound k n`. -/
theorem ncard_eq_sBound_of_prime {k n : ℕ} (hk : 2 ≤ k) (hprime : n.Prime)
    {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    (X.ncard : ℤ) = sBound k n := by
  obtain ⟨hm, t, hn_eq⟩ := exists_pow_two_mul_oddPart hprime.pos
  have h2X : 2 * (X.ncard : ℤ) = 2 * ((lowerPseudoweightEdges k n).ncard : ℤ) +
      ((nonNegasymmetricMiddleEdges k n).ncard : ℤ) :=
    mod_cast two_mul_ncard_of_isEnlargedEdgeSet hk hX
  have h2E : 2 * ((lowerPseudoweightEdges k n).ncard : ℤ) +
      (pseudoweightCount k n ((k : ℚ) * n / 2) : ℤ) = (k : ℤ) ^ n :=
    mod_cast two_mul_ncard_lowerPseudoweightEdges_add hk (n := n)
  have hw := ncard_nonNegasymmetricMiddleEdges_eq_of_prime (k := k) hk hn_eq hprime
  rw [sBound_def]; omega

/-- Closed-form expression for `s_k(n - 1)` when `n` is odd, with the
repaired `+ 1` sign inside `\delta (n (k^{(n - 1) / 2} - 1) + 1)`. -/
theorem sBound_of_odd {k n : ℕ} (hk : 2 ≤ k) (hn : Odd n) :
    sBound k n =
      ((k : ℤ) ^ n - (parityFactor k : ℤ) * ((n : ℤ) * ((k : ℤ) ^ ((n - 1) / 2) - 1) + 1)) / 2 := by
  rw [sBound_def, oddPart_eq_of_pow_two_mul_odd hn (t := 0) (by simp),
    ncard_negaCircuitSet_eq_zero_of_odd_of_ne_one hn (by omega : 0 ≠ 1),
    ncard_negaCircuitSet_eq_zero_of_odd_of_ne_one hn (by omega : 2 ≠ 1),
    ncard_negaCircuitSet_one_of_odd hk hn]; push_cast; congr 1; ring

/-- Closed-form expression for `s_k(n - 1)` when `n = 2^t * m` is even (`n ≥ 4`, `t > 0`, `Odd
m`). -/
theorem sBound_of_even {k n t m : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) (ht : 0 < t) (hm : Odd m)
    (hn_eq : n = 2 ^ t * m) :
    sBound k n =
      ((k : ℤ) ^ n - (n : ℤ) * (k : ℤ) ^ ((n - 2) / 2) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ)) / 2 +
        (n : ℤ) * (parityFactor k : ℤ) * (k : ℤ) ^ ((m - 1) / 2) -
        (m : ℤ) * (parityFactor k : ℤ) * ((k : ℤ) ^ ((m - 1) / 2) - 1) -
        (parityFactor k : ℤ)) / 2 := by
  have hn_even := even_of_pow_two_mul_pos ht hn_eq
  obtain ⟨h2N0, _⟩ := ncard_negaCircuitSet_zero_of_even hk hn ht hm hn_eq
  obtain ⟨hN1, _⟩ := ncard_negaCircuitSet_one_of_even hk hm hn_eq
  obtain ⟨h2N2, _⟩ := ncard_negaCircuitSet_two_of_even hk ht hm hn_eq
  have h2sum : 2 * ((negaCircuitSet 0 n k).ncard + (negaCircuitSet 2 n k).ncard) +
      2 * (parityFactor k * k ^ ((m - 1) / 2)) = k ^ ((n - 2) / 2) * (parityFactor k ^ 2 + k) := by
    have := congrArg₂ (· + ·) h2N0 h2N2
    rw [hN1, show k ^ (n / 2) = k * k ^ ((n - 2) / 2) by
      rw [← pow_succ', show (n - 2) / 2 + 1 = n / 2 by obtain ⟨r, hr⟩ := hn_even; omega]] at this
    linarith
  obtain ⟨r, hr⟩ := hn_even; have hr_z : (n : ℤ) = 2 * (r : ℤ) := by omega
  let Q : ℤ := (k : ℤ) ^ ((n - 2) / 2) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ))
  have hr_sum := congrArg ((r : ℤ) * ·) (by dsimp only [Q]; exact_mod_cast h2sum :
    2 * (((negaCircuitSet 0 n k).ncard : ℤ) + ((negaCircuitSet 2 n k).ncard : ℤ)) +
      2 * ((parityFactor k : ℤ) * (k : ℤ) ^ ((m - 1) / 2)) = Q)
  have hdiv : (n : ℤ) * (k : ℤ) ^ ((n - 2) / 2) * ((parityFactor k : ℤ) ^ 2 + (k : ℤ)) / 2 =
      (r : ℤ) * Q := by
    rw [hr_z]; dsimp only [Q]; rw [mul_assoc, mul_assoc, Int.mul_ediv_cancel_left _ (by omega)]
  rw [sBound_def, oddPart_eq_of_pow_two_mul_odd hm hn_eq, hN1]; push_cast; congr 1
  rw [hdiv, hr_z]; linarith

/-- Counterexample refuting the printed `- 1` sign in the odd-`n` closed form of
Theorem 4.9 (`arXiv:2603.18646v2`, `Adding_tuples_260814_w_bbl.tex:1182`) at `k = 3, n = 3`:
`sBound 3 3 = 10` and `|X_3(2)| = 10`, whereas the printed formula evaluates to `11`. -/
theorem erratum_sBound_odd_sign_typo :
    sBound 3 3 = 10 ∧
      (enlargedEdgeSet 3 3).ncard = 10 ∧
      (((3 : ℤ) ^ 3 - 1 * (3 * (3 ^ ((3 - 1) / 2) - 1) - 1)) / 2) = 11 := by
  have hs : sBound 3 3 = 10 := by
    rw [sBound_of_odd (by omega) ⟨1, by omega⟩, parityFactor_of_odd ⟨1, by omega⟩]; norm_num
  have hX_z : ((enlargedEdgeSet 3 3).ncard : ℤ) = 10 :=
    (ncard_eq_sBound_of_prime (by omega) Nat.prime_three
      (isEnlargedEdgeSet_enlargedEdgeSet (by omega))).trans hs
  exact ⟨hs, mod_cast hX_z, by norm_num⟩

end MainBound

end Papers.arxiv_2603_18646
