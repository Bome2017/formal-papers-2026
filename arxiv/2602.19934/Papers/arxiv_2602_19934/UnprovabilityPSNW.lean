module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.UnprovabilityPSBase
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nisan--Wigderson Trace Lemma and Substitution-Encoded Co-Nondeterministic Circuits

This module proves `Lemma \ref{lem:trace}` (`unprovability.tex:137-139`) and constructs the
fixed-length, substitution-encoded Nisan--Wigderson co-nondeterministic circuits `D_w`
(`exists_nwCoNondetCircuit`) used in the Pich--Santhanam unprovability proof (`UnprovabilityPS`).
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Crypto.PRG.NisanWigderson
open Turing Turing.MultiTapeTM

/-! ### `Lemma \ref{lem:trace}` (`unprovability.tex:137-139`) -/

/-- Double-counting identity for `Design.extend`: summing `F (D.extend i y a)` over all
`(a, y)` counts every `w : Fin m' → Bool` exactly `2 ^ N` times. -/
private theorem sum_design_extend {m' N a' M : ℕ} (D : Design m' N a' M) (i : Fin M)
    (F : (Fin m' → Bool) → ℕ) :
    ∑ a : Fin m' → Bool, ∑ y : Fin N → Bool, F (D.extend i y a) =
      2 ^ N * ∑ w : Fin m' → Bool, F w := by
  classical
  -- Bijection `(a, y) ↦ (D.extend i y a, D.restrict i a)`.
  let fwd : (Fin m' → Bool) × (Fin N → Bool) → (Fin m' → Bool) × (Fin N → Bool) :=
    fun p => (D.extend i p.2 p.1, D.restrict i p.1)
  let bwd : (Fin m' → Bool) × (Fin N → Bool) → (Fin m' → Bool) × (Fin N → Bool) :=
    fun q => (D.extend i q.2 q.1, D.restrict i q.1)
  have hfb : ∀ p, bwd (fwd p) = p := by
    rintro ⟨a, y⟩
    simp only [fwd, bwd, Prod.mk.injEq, Design.restrict_extend, and_true]
    ext k
    by_cases hk : k ∈ D.block i
    · have h1 := D.extend_apply_orderEmbOfFin i (D.restrict i a) (D.extend i y a)
        (((D.block i).orderIsoOfFin (D.card_block i)).symm ⟨k, hk⟩)
      have h2 : (D.block i).orderEmbOfFin (D.card_block i)
          (((D.block i).orderIsoOfFin (D.card_block i)).symm ⟨k, hk⟩) = k := by
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      rw [h2] at h1
      rw [h1, Design.restrict_apply, h2]
    · rw [D.extend_apply_of_notMem i _ _ hk, D.extend_apply_of_notMem i _ _ hk]
  have hbf : ∀ q, fwd (bwd q) = q := by
    rintro ⟨w, z⟩
    simp only [fwd, bwd, Prod.mk.injEq, Design.restrict_extend, and_true]
    ext k
    by_cases hk : k ∈ D.block i
    · have h1 := D.extend_apply_orderEmbOfFin i (D.restrict i w) (D.extend i z w)
        (((D.block i).orderIsoOfFin (D.card_block i)).symm ⟨k, hk⟩)
      have h2 : (D.block i).orderEmbOfFin (D.card_block i)
          (((D.block i).orderIsoOfFin (D.card_block i)).symm ⟨k, hk⟩) = k := by
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      rw [h2] at h1
      rw [h1, Design.restrict_apply, h2]
    · rw [D.extend_apply_of_notMem i _ _ hk, D.extend_apply_of_notMem i _ _ hk]
  have hsum : ∑ p : (Fin m' → Bool) × (Fin N → Bool), F (D.extend i p.2 p.1) =
      ∑ q : (Fin m' → Bool) × (Fin N → Bool), F q.1 := by
    refine Finset.sum_nbij' (fun p => fwd p) (fun q => bwd q)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun p _ => hfb p) (fun q _ => hbf q) (fun _ _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  rw [hsum]
  simp [Finset.sum_const, mul_comm, Finset.mul_sum]

/-- **Claim 1 of `Lemma \ref{lem:trace}` (prefix-tree walk)**: Given `tr : {0,1}^{m'} → List [2^n]`
with `1 ≤ |tr w| ≤ r`, there exists a nonempty prefix `T` (`1 ≤ |T| ≤ r`) such that at least
`2^{m'} / (3^{|T|-1} * 2^{n*|T|})` seeds start with `T` and at least a `2/3` fraction of those
have trace equal to `T`. -/
private theorem trace_tree_walk {n m' r : ℕ} (hr : 1 ≤ r)
    (tr : (Fin m' → Bool) → List (Fin (2 ^ n)))
    (htr_ne : ∀ w, 1 ≤ (tr w).length) (htr_le : ∀ w, (tr w).length ≤ r) :
    ∃ (T : List (Fin (2 ^ n))), 1 ≤ T.length ∧ T.length ≤ r ∧
      2 ^ m' ≤ Finset.card (Finset.univ.filter fun w => T <+: tr w) *
        (3 ^ (T.length - 1) * 2 ^ (n * T.length)) ∧
      2 * Finset.card (Finset.univ.filter fun w => T <+: tr w) ≤
        3 * Finset.card (Finset.univ.filter fun w => tr w = T) := by
  classical
  -- Induct on `d = r - T.length` starting from a heavy length-1 prefix.
  have hwalk : ∀ d : ℕ, ∀ T : List (Fin (2 ^ n)),
      1 ≤ T.length → T.length ≤ r → r - T.length ≤ d →
      2 ^ m' ≤ Finset.card (Finset.univ.filter fun w => T <+: tr w) *
        (3 ^ (T.length - 1) * 2 ^ (n * T.length)) →
      ∃ T' : List (Fin (2 ^ n)), 1 ≤ T'.length ∧ T'.length ≤ r ∧
        2 ^ m' ≤ Finset.card (Finset.univ.filter fun w => T' <+: tr w) *
          (3 ^ (T'.length - 1) * 2 ^ (n * T'.length)) ∧
        2 * Finset.card (Finset.univ.filter fun w => T' <+: tr w) ≤
          3 * Finset.card (Finset.univ.filter fun w => tr w = T') := by
    intro d
    induction d with
    | zero =>
      intro T hT1 hTr hd hheavy
      have hTeq : T.length = r := by omega
      refine ⟨T, hT1, hTr, hheavy, ?_⟩
      have hsub : (Finset.univ.filter fun w => T <+: tr w) ⊆
          (Finset.univ.filter fun w => tr w = T) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        obtain ⟨s, hs⟩ := hw
        have hlen := htr_le w
        have hsl : s.length = 0 := by
          have := congrArg List.length hs
          simp only [List.length_append, hTeq] at this; omega
        rw [List.eq_nil_of_length_eq_zero hsl, List.append_nil] at hs
        exact hs.symm
      have hc := Finset.card_le_card hsub
      omega
    | succ d ih =>
      intro T hT1 hTr hd hheavy
      set Pset := Finset.univ.filter fun w => T <+: tr w
      set Eset := Finset.univ.filter fun w => tr w = T
      by_cases hgood : 2 * Pset.card ≤ 3 * Eset.card
      · exact ⟨T, hT1, hTr, hheavy, hgood⟩
      · -- More than `1/3` of `Pset` strictly extends `T`; by pigeonhole some `x : Fin (2^n)`
        -- gets at least `(Pset.card - Eset.card) / 2^n ≥ Pset.card / (3 * 2^n)`.
        set Sset := Pset.filter fun w => tr w ≠ T
        have hES : Eset.card + Sset.card = Pset.card := by
          have hdisj : Disjoint Eset Sset := Finset.disjoint_left.mpr fun w h1 h2 => by
            simp only [Eset, Sset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact h2.2 h1
          have hunion : Eset ∪ Sset = Pset := by
            ext w
            simp only [Finset.mem_union, Eset, Sset, Pset, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro (h | ⟨h, _⟩)
              · rw [h]
              · exact h
            · intro h
              by_cases heq : tr w = T
              · exact Or.inl heq
              · exact Or.inr ⟨h, heq⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have h3S : Pset.card ≤ 3 * Sset.card := by omega
        -- Every `w ∈ Sset` has `T ++ [x] <+: tr w` for some `x : Fin (2^n)`.
        have hcov : Sset.card ≤ ∑ x : Fin (2 ^ n),
            Finset.card (Finset.univ.filter fun w => T ++ [x] <+: tr w) := by
          have hsub : Sset ⊆ Finset.univ.biUnion
              (fun x : Fin (2 ^ n) => Finset.univ.filter fun w => T ++ [x] <+: tr w) := by
            intro w hw
            simp only [Sset, Pset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            obtain ⟨⟨s, hs⟩, hne⟩ := hw
            cases s with
            | nil =>
              rw [List.append_nil] at hs
              exact absurd hs.symm hne
            | cons x rest =>
              refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨rest, by simpa [List.append_assoc] using hs⟩
          exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hmax : ∃ x : Fin (2 ^ n),
            Sset.card ≤ 2 ^ n * Finset.card (Finset.univ.filter fun w => T ++ [x] <+: tr w) := by
          by_contra hall
          push Not at hall
          have hsum_lt : ∑ x : Fin (2 ^ n),
              2 ^ n * Finset.card (Finset.univ.filter fun w => T ++ [x] <+: tr w) <
              ∑ _x : Fin (2 ^ n), Sset.card :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hall x)
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_lt
          have := Nat.mul_le_mul_left (2 ^ n) hcov
          omega
        obtain ⟨x, hx⟩ := hmax
        have hTlt : T.length < r := by
          by_contra hge
          have hTeq : T.length = r := by omega
          have hSempty : Sset.card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw
            simp only [Sset, Pset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            obtain ⟨⟨s, hs⟩, hne⟩ := hw
            have hlen := htr_le w
            have hsl : s.length = 0 := by
              have := congrArg List.length hs
              simp only [List.length_append, hTeq] at this; omega
            rw [List.eq_nil_of_length_eq_zero hsl, List.append_nil] at hs
            exact hne hs.symm
          have hP0 : Pset.card = 0 := by omega
          rw [hP0, zero_mul] at hheavy
          have : 0 < 2 ^ m' := Nat.pos_of_ne_zero (by positivity)
          omega
        refine ih (T ++ [x]) (by simp) (by simp; omega) (by simp; omega) ?_
        have hlen1 : (T ++ [x]).length = T.length + 1 := by simp
        rw [hlen1]
        have hpow1 : 3 ^ (T.length + 1 - 1) = 3 * 3 ^ (T.length - 1) := by
          have : T.length + 1 - 1 = (T.length - 1) + 1 := by omega
          rw [this, pow_succ, mul_comm]
        have hpow2 : 2 ^ (n * (T.length + 1)) = 2 ^ n * 2 ^ (n * T.length) := by
          rw [mul_add, mul_one, pow_add, mul_comm]
        rw [hpow1, hpow2]
        have hP_le : Pset.card ≤
            3 * (2 ^ n * Finset.card (Finset.univ.filter fun w => T ++ [x] <+: tr w)) :=
          h3S.trans (Nat.mul_le_mul_left 3 hx)
        calc 2 ^ m' ≤ Pset.card * (3 ^ (T.length - 1) * 2 ^ (n * T.length)) := hheavy
          _ ≤ (3 * (2 ^ n * Finset.card (Finset.univ.filter fun w => T ++ [x] <+: tr w))) *
                (3 ^ (T.length - 1) * 2 ^ (n * T.length)) :=
              Nat.mul_le_mul_right _ hP_le
          _ = Finset.card (Finset.univ.filter fun w => T ++ [x] <+: tr w) *
                (3 * 3 ^ (T.length - 1) * (2 ^ n * 2 ^ (n * T.length))) := by ring
  -- Base step: pigeonhole on the first element `(tr w)[0]` (`|tr w| ≥ 1`).
  have hcov0 : 2 ^ m' ≤ ∑ x : Fin (2 ^ n),
      Finset.card (Finset.univ.filter fun w => [x] <+: tr w) := by
    have hsub : (Finset.univ : Finset (Fin m' → Bool)) ⊆ Finset.univ.biUnion
        (fun x : Fin (2 ^ n) => Finset.univ.filter fun w => [x] <+: tr w) := by
      intro w _
      cases h : tr w with
      | nil => have := htr_ne w; rw [h] at this; simp at this
      | cons x rest =>
        refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨rest, by simp [h]⟩
    calc 2 ^ m' = (Finset.univ : Finset (Fin m' → Bool)).card := by simp
      _ ≤ _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hmax0 : ∃ x : Fin (2 ^ n),
      2 ^ m' ≤ Finset.card (Finset.univ.filter fun w => [x] <+: tr w) * 2 ^ n := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ x : Fin (2 ^ n),
        Finset.card (Finset.univ.filter fun w => [x] <+: tr w) * 2 ^ n <
        ∑ _x : Fin (2 ^ n), 2 ^ m' :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => hall x)
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_lt
    have := Nat.mul_le_mul_right (2 ^ n) hcov0
    linarith
  obtain ⟨x0, hx0⟩ := hmax0
  exact hwalk r [x0] (by simp) (by simpa using hr) (by simp) (by simpa using hx0)

/-- **`Lemma \ref{lem:trace}` (`unprovability.tex:137-139`)**: For every `n ≥ 2`, `r ≥ 1`, design
`D : Design m' N (n - 1) (2 ^ n)`, and trace map `tr : {0,1}^{m'} → List (Fin (2 ^ n))` with
`1 ≤ |tr w| ≤ r`, there exist a nonempty trace `T` (`|T| ≤ r`) and a background assignment
`a : Fin m' → Bool` such that on inputs `y : Fin N → Bool` (setting `w = D.extend xLast y a`):
1. `P ≥ 2 ^ N / (n * 3 ^ (|T| - 1) * 2 ^ (n * |T|))`, and
2. `E ≥ (2 / 3 - 1 / n) * P` (exact integer form `(2 * n - 3) * P ≤ 3 * n * E`). -/
theorem lemma_trace {n N m' r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (D : Design m' N (n - 1) (2 ^ n))
    (tr : (Fin m' → Bool) → List (Fin (2 ^ n)))
    (htr_ne : ∀ w, 1 ≤ (tr w).length) (htr_le : ∀ w, (tr w).length ≤ r) :
    ∃ (T : List (Fin (2 ^ n))) (hTne : T ≠ []) (a : Fin m' → Bool),
      T.length ≤ r ∧
      let xLast := T.getLast hTne
      let P := Finset.card (Finset.univ.filter fun y : Fin N → Bool =>
        T <+: tr (D.extend xLast y a))
      let E := Finset.card (Finset.univ.filter fun y : Fin N → Bool =>
        tr (D.extend xLast y a) = T)
      2 ^ N ≤ P * (n * 3 ^ (T.length - 1) * 2 ^ (n * T.length)) ∧
      (2 * n - 3) * P ≤ 3 * n * E := by
  classical
  obtain ⟨T, hT1, hTr, hP_all, hE_all⟩ := trace_tree_walk hr tr htr_ne htr_le
  have hTne : T ≠ [] := List.ne_nil_of_length_pos (by omega)
  let xLast := T.getLast hTne
  let K := 3 ^ (T.length - 1) * 2 ^ (n * T.length)
  have hKpos : 1 ≤ K := Nat.mul_pos (Nat.pow_pos (by norm_num)) Nat.one_le_two_pow
  let Pfn (a : Fin m' → Bool) : ℕ :=
    Finset.card (Finset.univ.filter fun y : Fin N → Bool => T <+: tr (D.extend xLast y a))
  let Efn (a : Fin m' → Bool) : ℕ :=
    Finset.card (Finset.univ.filter fun y : Fin N → Bool => tr (D.extend xLast y a) = T)
  have hE_le_P : ∀ a, Efn a ≤ Pfn a := fun a =>
    Finset.card_le_card fun y hy => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hy]
  have hsumP : ∑ a : Fin m' → Bool, Pfn a =
      2 ^ N * Finset.card (Finset.univ.filter fun w => T <+: tr w) := by
    have h := sum_design_extend D xLast (fun w => if T <+: tr w then 1 else 0)
    simp only [Finset.card_filter, Pfn]
    exact h
  have hsumE : ∑ a : Fin m' → Bool, Efn a =
      2 ^ N * Finset.card (Finset.univ.filter fun w => tr w = T) := by
    have h := sum_design_extend D xLast (fun w => if tr w = T then 1 else 0)
    simp only [Finset.card_filter, Efn]
    exact h
  -- Averaging over `a : Fin m' → Bool`.
  suffices ∃ a : Fin m' → Bool,
      2 ^ N ≤ Pfn a * (n * K) ∧ (2 * n - 3) * Pfn a ≤ 3 * n * Efn a by
    obtain ⟨a, h1, h2⟩ := this
    exact ⟨T, hTne, a, hTr, by simpa [K, mul_assoc] using h1, h2⟩
  by_contra hall
  push Not at hall
  have hpt : ∀ a : Fin m' → Bool,
      3 * n * Efn a * K < (2 * n - 3) * Pfn a * K + 3 * 2 ^ N := by
    intro a
    by_cases h1 : 2 ^ N ≤ Pfn a * (n * K)
    · have h2 : 3 * n * Efn a < (2 * n - 3) * Pfn a := hall a h1
      have h3 : 3 * n * Efn a * K < (2 * n - 3) * Pfn a * K := Nat.mul_lt_mul_of_pos_right h2 hKpos
      omega
    · have hlt : Pfn a * (n * K) < 2 ^ N := by omega
      have hE : Efn a ≤ Pfn a := hE_le_P a
      have h3 : 3 * n * Efn a * K ≤ 3 * (Pfn a * (n * K)) := by
        calc 3 * n * Efn a * K = 3 * (Efn a * (n * K)) := by ring
          _ ≤ 3 * (Pfn a * (n * K)) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hE)
      omega
  have hsum_lt : ∑ a : Fin m' → Bool, 3 * n * Efn a * K <
      ∑ a : Fin m' → Bool, ((2 * n - 3) * Pfn a * K + 3 * 2 ^ N) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => hpt a)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, smul_eq_mul] at hsum_lt
  have hLHS : ∑ a : Fin m' → Bool, 3 * n * Efn a * K =
      (3 * n * K) * (∑ a : Fin m' → Bool, Efn a) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  have hRHS1 : ∑ a : Fin m' → Bool, (2 * n - 3) * Pfn a * K =
      ((2 * n - 3) * K) * (∑ a : Fin m' → Bool, Pfn a) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [hLHS, hRHS1, hsumE, hsumP] at hsum_lt
  set Pall := Finset.card (Finset.univ.filter fun w => T <+: tr w)
  set Eall := Finset.card (Finset.univ.filter fun w => tr w = T)
  have hLge : 2 * n * K * (2 ^ N * Pall) ≤ 3 * n * K * (2 ^ N * Eall) := by
    calc 2 * n * K * (2 ^ N * Pall) = n * K * 2 ^ N * (2 * Pall) := by ring
      _ ≤ n * K * 2 ^ N * (3 * Eall) := Nat.mul_le_mul_left _ hE_all
      _ = 3 * n * K * (2 ^ N * Eall) := by ring
  have hRle : (2 * n - 3) * K * (2 ^ N * Pall) + 2 ^ m' * (3 * 2 ^ N) ≤
      2 * n * K * (2 ^ N * Pall) := by
    have h2m : 2 ^ m' * (3 * 2 ^ N) ≤ (Pall * K) * (3 * 2 ^ N) :=
      Nat.mul_le_mul_right _ hP_all
    have h2n : (2 * n - 3) + 3 = 2 * n := by omega
    calc (2 * n - 3) * K * (2 ^ N * Pall) + 2 ^ m' * (3 * 2 ^ N)
        ≤ (2 * n - 3) * K * (2 ^ N * Pall) + (Pall * K) * (3 * 2 ^ N) := Nat.add_le_add_left h2m _
      _ = ((2 * n - 3) + 3) * K * (2 ^ N * Pall) := by ring
      _ = 2 * n * K * (2 ^ N * Pall) := by rw [h2n]
  omega

/-! ### Substitution-Encoded Nisan--Wigderson Co-Nondeterministic Circuits `D_w` -/

/-- A bit-string function `f : (Fin m' → Bool) → List Bool` is a *substitution encoding* if it has
constant length `M` and every output bit is a constant `Bool` or a coordinate `w p`. -/
@[expose] def IsSubstitutionBits {m' : ℕ} (f : (Fin m' → Bool) → List Bool) : Prop :=
  ∃ (M : ℕ) (ρ : Fin M → Fin m' ⊕ Bool), ∀ w, f w = List.ofFn (substitute ρ w)

theorem isSubstitutionBits_const {m' : ℕ} (c : List Bool) :
    IsSubstitutionBits (m' := m') (fun _ => c) := by
  refine ⟨c.length, fun j => .inr c[j.1], fun w => ?_⟩
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [substitute]

theorem isSubstitutionBits_singleVar {m' : ℕ} (p : Fin m') :
    IsSubstitutionBits (fun w : Fin m' → Bool => [w p]) := by
  refine ⟨1, fun _ => .inl p, fun w => ?_⟩
  simp [substitute]

theorem isSubstitutionBits_append {m' : ℕ} {f g : (Fin m' → Bool) → List Bool}
    (hf : IsSubstitutionBits f) (hg : IsSubstitutionBits g) :
    IsSubstitutionBits (fun w => f w ++ g w) := by
  obtain ⟨M₁, ρ₁, h₁⟩ := hf
  obtain ⟨M₂, ρ₂, h₂⟩ := hg
  refine ⟨M₁ + M₂, Fin.append ρ₁ ρ₂, fun w => ?_⟩
  dsimp only
  rw [h₁ w, h₂ w]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_ofFn] at h2
  simp only [List.getElem_ofFn]
  by_cases hj : j < M₁
  · rw [List.getElem_append_left (by simpa using hj), List.getElem_ofFn]
    have hidx : (⟨j, h2⟩ : Fin (M₁ + M₂)) = Fin.castAdd M₂ ⟨j, hj⟩ := rfl
    simp only [substitute, hidx, Fin.append_left]
  · rw [List.getElem_append_right (by simpa using hj)]
    simp only [List.length_ofFn, List.getElem_ofFn]
    have hidx : (⟨j, h2⟩ : Fin (M₁ + M₂)) = Fin.natAdd M₁ ⟨j - M₁, by omega⟩ := by
      ext; simp [Fin.natAdd]; omega
    simp only [substitute, hidx, Fin.append_right]

theorem isSubstitutionBits_frame {m' : ℕ} {f : (Fin m' → Bool) → List Bool}
    (hf : IsSubstitutionBits f) : IsSubstitutionBits (fun w => frame (f w)) := by
  obtain ⟨M, ρ, h⟩ := hf
  let ρ' : Fin (2 * M + 1) → Fin m' ⊕ Bool := fun j =>
    if h1 : j.1 < 2 * M then
      if j.1 % 2 = 0 then .inr true else ρ ⟨j.1 / 2, by omega⟩
    else .inr false
  refine ⟨2 * M + 1, ρ', fun w => ?_⟩
  dsimp only
  rw [h w]
  apply List.ext_getElem (by simp [length_frame])
  intro j h1 h2
  simp only [List.length_ofFn] at h2
  rw [getElem_frame]
  simp only [List.length_ofFn, List.getElem_ofFn, substitute, ρ']
  by_cases hj : j < 2 * M
  · simp only [hj, ↓reduceDIte]
    split_ifs with hev
    · simp
    · simp
  · have hjeq : j = 2 * M := by omega
    simp [hjeq]

private theorem isSubstitutionBits_flatten_list {m' : ℕ}
    (fs : List ((Fin m' → Bool) → List Bool)) (hfs : ∀ f ∈ fs, IsSubstitutionBits f) :
    IsSubstitutionBits (fun w => (fs.map fun f => f w).flatten) := by
  induction fs with
  | nil => simpa using isSubstitutionBits_const ([] : List Bool)
  | cons f tl ih =>
    have hf := hfs f (List.mem_cons_self ..)
    have htl := ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    simpa using isSubstitutionBits_append hf htl

private theorem encNat_two_mul_add_bit {k : ℕ} (hk : 1 ≤ k) (b : Bool) :
    encNat (2 * k + if b then 1 else 0) = b :: encNat k := by
  have hne : k ≠ 0 := by omega
  simp only [encNat_apply]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [show 2 * k = Nat.bit false k by simp [two_mul],
      Nat.bits_append_bit k false (fun h0 => absurd h0 hne)]
  · simp only [↓reduceIte]
    rw [show 2 * k + 1 = Nat.bit true k by simp [two_mul],
      Nat.bits_append_bit k true (fun _ => rfl)]

/-- Helper: evaluate a relocated circuit gate list appended to an existing well-formed gate list
whose wire values on the relocated inputs match `inVals`. -/
private theorem evalOutput_append_relocated {n₀ n₁ m : ℕ}
    (pref : List (Op × List ℕ)) (hpref : Program.IsCodeFrom Boolean.signature n₀ 0 pref)
    (C : Circuit Boolean.signature n₁ m)
    (inWire : Fin n₁ → ℕ) (hin_lt : ∀ a, inWire a < n₀ + pref.length)
    (x₀ : List Bool) (hx₀ : x₀.length = n₀) :
    let base := n₀ + pref.length
    let remap (w : ℕ) : ℕ :=
      if h : w < n₁ then inWire ⟨w, h⟩ else base + (w - n₁)
    let relocGates := C.code.1.map fun g => (g.1, g.2.map remap)
    let inVals : Fin n₁ → Bool := fun a => Boolean.evalOutput x₀ pref (inWire a)
    Program.IsCodeFrom Boolean.signature n₀ pref.length relocGates ∧
    (∀ w (hw : w < n₁ + C.size),
      Boolean.evalOutput x₀ (pref ++ relocGates) (remap w) =
        C.program.trace interpretation inVals (Wire.ofNat w hw)) := by
  intro base remap relocGates inVals
  have hCvalid := (Circuit.isSome_ofCode_iff (σ := Boolean.signature) (n := n₁) (m := m)
    (code := C.code)).mp (by rw [Circuit.ofCode_code]; rfl)
  have hlenC : C.code.1.length = C.size := Circuit.length_code_fst C
  have hremap_lt : ∀ j w, w < n₁ + j → remap w < base + j := by
    intro j w hw
    dsimp only [remap]
    split_ifs with h1
    · exact lt_of_lt_of_le (hin_lt ⟨w, h1⟩) (Nat.le_add_right base j)
    · omega
  have hcode : Program.IsCodeFrom Boolean.signature n₀ pref.length relocGates := by
    refine Program.isCodeFrom_of_getElem fun j hj => ?_
    simp only [relocGates, List.length_map] at hj
    simp only [relocGates, List.getElem_map, List.length_map]
    obtain ⟨har, hlt⟩ := hCvalid.1.getElem j hj
    refine ⟨har, fun w hw => ?_⟩
    rcases List.mem_map.mp hw with ⟨w', hw', rfl⟩
    exact hremap_lt j w' (hlt w' hw')
  have hcode_all : Program.IsCodeFrom Boolean.signature x₀.length 0 (pref ++ relocGates) := by
    rw [hx₀, Program.isCodeFrom_append]
    exact ⟨hpref, by simpa using hcode⟩
  refine ⟨hcode, ?_⟩
  have htrace_eq_eval : ∀ w (hw : w < n₁ + C.size),
      C.program.trace interpretation inVals (Wire.ofNat w hw) =
        Boolean.evalOutput (List.ofFn inVals) C.code.1 w := by
    intro w hw
    let Cw : Circuit Boolean.signature n₁ 1 := ⟨C.program, fun _ => Wire.ofNat w hw⟩
    have h1 := Circuit.eval_eq_evalOutput Cw inVals 0
    simpa [Circuit.eval, Cw, Circuit.code, Wire.toNat_ofNat] using h1
  intro w hw
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases h1 : w < n₁
    · have hrem : remap w = inWire ⟨w, h1⟩ := by simp [remap, h1]
      rw [hrem]
      have hstab : Boolean.evalOutput x₀ (pref ++ relocGates) (inWire ⟨w, h1⟩) =
          Boolean.evalOutput x₀ pref (inWire ⟨w, h1⟩) := by
        unfold Boolean.evalOutput
        rw [evalCode_append, getD_evalCode_of_lt]
        rw [length_evalCode, hx₀]
        exact hin_lt ⟨w, h1⟩
      rw [hstab]
      have hof : Wire.ofNat (n := n₁) (k := C.size) w hw = Wire.input ⟨w, h1⟩ := by
        apply (Wire.equivFin n₁ C.size).injective
        apply Fin.ext
        change (Wire.ofNat w hw).toNat = (Wire.input (gateCount := C.size) ⟨w, h1⟩).toNat
        rw [Wire.toNat_ofNat, Wire.toNat_input]
      rw [hof, Program.trace_input]
    · set j := w - n₁
      have hj : j < C.size := by omega
      have hjC : j < C.code.1.length := by omega
      have hrem : remap w = x₀.length + (pref.length + j) := by
        simp [remap, h1, j, base, hx₀]; omega
      have hidx_lt : pref.length + j < (pref ++ relocGates).length := by
        simp [relocGates, hlenC, hj]
      have hget : (pref ++ relocGates)[pref.length + j]? =
          some ((C.code.1[j]'hjC).1, (C.code.1[j]'hjC).2.map remap) := by
        rw [List.getElem?_eq_getElem hidx_lt, List.getElem_append_right (Nat.le_add_right _ _)]
        simp [relocGates]
      have hC_isCode :
          Program.IsCodeFrom Boolean.signature (List.ofFn inVals).length 0 C.code.1 := by
        simpa [List.length_ofFn] using hCvalid.1
      rw [hrem, htrace_eq_eval w hw, show w = (List.ofFn inVals).length + j by simp [j]; omega]
      unfold Boolean.evalOutput
      rw [getD_evalCode interpretation false x₀ hcode_all hget,
        getD_evalCode interpretation false (List.ofFn inVals) hC_isCode
          (List.getElem?_eq_getElem hjC)]
      congr 1
      funext a
      obtain ⟨har, hlt_args⟩ := hCvalid.1.getElem j hjC
      have ha_lt : a.val < (C.code.1[j]'hjC).2.length := by rw [har]; exact a.isLt
      have hget1 : ((C.code.1[j]'hjC).2.map remap)[a.val]? =
          some (remap ((C.code.1[j]'hjC).2[a.val]'ha_lt)) := by
        rw [List.getElem?_eq_getElem (by simpa using ha_lt), List.getElem_map]
      have hget2 : (C.code.1[j]'hjC).2[a.val]? = some ((C.code.1[j]'hjC).2[a.val]'ha_lt) :=
        List.getElem?_eq_getElem ha_lt
      rw [hget1, hget2]
      dsimp only [Option.elim]
      set u := (C.code.1[j]'hjC).2[a.val]'ha_lt
      have hu_lt : u < n₁ + j := hlt_args u (List.getElem_mem ha_lt)
      have hih := ih u (by omega) (by omega)
      rw [htrace_eq_eval u (by omega)] at hih
      exact hih

/-- **Fixed-length substitution-encoded NW co-nondeterministic circuits `D_w`**:
Given a De Morgan circuit `C_negV` on `N + L` inputs computing `¬V(a, z)`, there is a family
`nwCirc : (Fin (N * 2 ^ binaryFieldDegree N) → Bool) → Circuit Boolean.signature (n + L) 1`
such that:
1. `(nwCirc w).eval interpretation (Fin.append x z) 0 =
    C_negV.eval interpretation (Fin.append (D.restrict (BitString.equivFin n x) w) z) 0`,
2. `(nwCirc w).size ≤ (2100 * 8) ^ 2 * (n + N * 2 ^ binaryFieldDegree N + 5 * N ^ 2 + 1) ^ 8 +
    C_negV.size + N * 2 ^ binaryFieldDegree N + 4`, and
3. `w ↦ encCircuit 1 ⟨n + L, nwCirc w⟩` satisfies `IsSubstitutionBits` (constant length, every
   bit is a constant or a coordinate of `w`)! -/
theorem exists_nwCoNondetCircuit {n L N : ℕ}
    (C_negV : Circuit Boolean.signature (N + L) 1) :
    let m' := N * 2 ^ binaryFieldDegree N
    ∃ nwCirc : (Fin m' → Bool) → Circuit Boolean.signature (n + L) 1,
      (∀ (w : Fin m' → Bool) (x : Fin n → Bool) (z : Fin L → Bool),
        (nwCirc w).eval interpretation (Fin.append x z) 0 =
          C_negV.eval interpretation
            (Fin.append ((Design.binaryPolynomial N n).restrict (BitString.equivFin n x) w) z) 0) ∧
      (∀ w, (nwCirc w).size ≤
        (2100 * 8) ^ 2 * (n + m' + 5 * N ^ 2 + 1) ^ 8 + C_negV.size + m' + 4) ∧
      IsSubstitutionBits (fun w => encCircuit 1 ⟨n + L, nwCirc w⟩) := by
  intro m'
  -- Step 1: De Morgan simulation of `mxCircuit N n` (independent of `w`).
  obtain ⟨S_mx, hS_eval, hS_sz⟩ := Unbounded.exists_deMorgan_simulation_modGate 2 (mxCircuit N n)
  have hS_sz_le : S_mx.size ≤ (2100 * 8) ^ 2 * (n + m' + 5 * N ^ 2 + 1) ^ 8 := by
    have h1 := size_mxCircuit_le N n
    have h8 : max 2 1 ^ 3 = 8 := rfl
    rw [h8] at hS_sz
    exact hS_sz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8))
  -- Step 2: Padding so wire `2 * k` holds `false` and `2 * k + 1` holds `true` (`k ≥ 1`).
  let k := (n + L) / 2 + 1
  have hk1 : 1 ≤ k := by omega
  let padLen := 2 * k - (n + L)
  have hpad : n + L + padLen = 2 * k := by omega
  have hpad_le : padLen ≤ 2 := by omega
  let padGates : List (Op × List ℕ) :=
    List.replicate padLen (.const false, []) ++ [(.const false, []), (.const true, [])]
  let seedGates (w : Fin m' → Bool) : List (Op × List ℕ) :=
    (List.finRange m').map fun p =>
      (.and, [2 * k + (if w p then 1 else 0), 2 * k + 1])
  let prefGates (w : Fin m' → Bool) : List (Op × List ℕ) := padGates ++ seedGates w
  have hpref_len : ∀ w, (prefGates w).length = padLen + 2 + m' := fun w => by
    simp [prefGates, padGates, seedGates]; omega
  have hbase_mx : ∀ w, n + L + (prefGates w).length = 2 * k + 2 + m' := fun w => by
    rw [hpref_len w]; omega
  -- Wire maps for `S_mx` and `C_negV` (completely independent of `w`!).
  let inMx : Fin (n + m') → ℕ :=
    Fin.addCases (fun i : Fin n => i.1) (fun p : Fin m' => 2 * k + 2 + p.1)
  let baseMx := 2 * k + 2 + m'
  let remapMx (u : ℕ) : ℕ := if h : u < n + m' then inMx ⟨u, h⟩ else baseMx + (u - (n + m'))
  let mxGates : List (Op × List ℕ) := S_mx.code.1.map fun g => (g.1, g.2.map remapMx)
  let inV : Fin (N + L) → ℕ :=
    Fin.addCases (fun j : Fin N => remapMx (S_mx.outputs j).toNat) (fun j : Fin L => n + j.1)
  let baseV := baseMx + S_mx.size
  let remapV (u : ℕ) : ℕ := if h : u < N + L then inV ⟨u, h⟩ else baseV + (u - (N + L))
  let vGates : List (Op × List ℕ) := C_negV.code.1.map fun g => (g.1, g.2.map remapV)
  let outWire : ℕ := remapV (C_negV.outputs 0).toNat
  let allGates (w : Fin m' → Bool) : List (Op × List ℕ) := prefGates w ++ mxGates ++ vGates
  -- Check `Program.IsCodeFrom` for `prefGates w`, `mxGates`, `vGates`.
  have hpref_code : ∀ w, Program.IsCodeFrom Boolean.signature (n + L) 0 (prefGates w) := by
    intro w
    refine Program.isCodeFrom_of_getElem fun j hj => ?_
    simp only [prefGates, padGates, seedGates, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, List.length_map, List.length_finRange] at hj
    simp only [prefGates, padGates, seedGates]
    by_cases h1 : j < padLen
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
      exact ⟨rfl, by simp⟩
    · by_cases h2 : j = padLen
      · subst h2
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · by_cases h3 : j = padLen + 1
        · subst h3
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
            List.getElem_map, List.getElem_finRange]
          refine ⟨trivial, fun u hu => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · split_ifs <;> omega
          · omega
  have hinMx_lt : ∀ w (a : Fin (n + m')), inMx a < n + L + (prefGates w).length := by
    intro w a
    rw [hbase_mx w]
    refine Fin.addCases (fun i => ?_) (fun p => ?_) a
    · simp only [inMx, Fin.addCases_left]; omega
    · simp only [inMx, Fin.addCases_right]; omega
  have hmx_code_len : mxGates.length = S_mx.size := by
    rw [List.length_map, Circuit.length_code_fst]
  have hinV_lt : ∀ w (a : Fin (N + L)), inV a < n + L + (prefGates w ++ mxGates).length := by
    intro w a
    rw [List.length_append, hmx_code_len, ← Nat.add_assoc, hbase_mx w]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · simp only [inV, Fin.addCases_left, remapMx]
      split_ifs with hlt
      · have := hinMx_lt w ⟨(S_mx.outputs j).toNat, hlt⟩
        rw [hbase_mx w] at this; omega
      · have := Wire.toNat_lt (S_mx.outputs j); omega
    · simp only [inV, Fin.addCases_right]; omega
  have hvalid : ∀ w,
      (Circuit.ofCode (σ := Boolean.signature) (n + L) 1 (allGates w, [outWire])).isSome := by
    intro w
    rw [Circuit.isSome_ofCode_iff]
    have h1 := hpref_code w
    have h2 := (evalOutput_append_relocated (prefGates w) h1 S_mx inMx (hinMx_lt w)
      (List.replicate (n + L) false) (List.length_replicate)).1
    have hmx_eq : (S_mx.code.1.map fun g => (g.1, g.2.map fun u =>
        if h : u < n + m' then inMx ⟨u, h⟩
        else n + L + (prefGates w).length + (u - (n + m')))) = mxGates := by
      simp only [hbase_mx w, mxGates, remapMx, baseMx]
    rw [hmx_eq] at h2
    have h12 : Program.IsCodeFrom Boolean.signature (n + L) 0 (prefGates w ++ mxGates) :=
      (Program.isCodeFrom_append 0 _ _).mpr ⟨h1, by simpa using h2⟩
    have h3 := (evalOutput_append_relocated (prefGates w ++ mxGates) h12 C_negV inV (hinV_lt w)
      (List.replicate (n + L) false) (List.length_replicate)).1
    have hv_eq : (C_negV.code.1.map fun g => (g.1, g.2.map fun u =>
        if h : u < N + L then inV ⟨u, h⟩
        else n + L + (prefGates w ++ mxGates).length + (u - (N + L)))) = vGates := by
      have hlen : n + L + (prefGates w ++ mxGates).length = baseV := by
        rw [List.length_append, hmx_code_len, ← Nat.add_assoc, hbase_mx w]
      simp only [hlen, vGates, remapV, baseV]
    rw [hv_eq] at h3
    have h123 : Program.IsCodeFrom Boolean.signature (n + L) 0 (allGates w) :=
      (Program.isCodeFrom_append 0 _ _).mpr ⟨h12, by simpa using h3⟩
    refine ⟨h123, rfl, fun u hu => ?_⟩
    simp only [List.mem_singleton] at hu; subst hu
    have hv_len : vGates.length = C_negV.size := by rw [List.length_map, Circuit.length_code_fst]
    have hlen_all : n + L + (allGates w).length = baseV + C_negV.size := by
      simp only [allGates, List.length_append, hmx_code_len, hv_len, ← Nat.add_assoc, hbase_mx w,
        baseV, baseMx]
    rw [hlen_all]
    dsimp only [outWire, remapV]
    split_ifs with hlt
    · have := hinV_lt w ⟨(C_negV.outputs 0).toNat, hlt⟩
      rw [List.length_append, hmx_code_len, ← Nat.add_assoc, hbase_mx w] at this
      omega
    · have := Wire.toNat_lt (C_negV.outputs 0); omega
  -- Extract `nwCirc w` via `Option.get`.
  let nwCirc (w : Fin m' → Bool) : Circuit Boolean.signature (n + L) 1 :=
    (Circuit.ofCode (σ := Boolean.signature) (n + L) 1 (allGates w, [outWire])).get (hvalid w)
  have hcode_nw : ∀ w, (nwCirc w).code = (allGates w, [outWire]) := fun w =>
    Circuit.code_of_ofCode_eq_some (Option.some_get (hvalid w)).symm
  refine ⟨nwCirc, ?_, ?_, ?_⟩
  · -- 1. Semantics
    intro w x z
    let xz := List.ofFn x ++ List.ofFn z
    have hxz_len : xz.length = n + L := by simp [xz]
    have h0 : (nwCirc w).eval interpretation (Fin.append x z) 0 =
        evalCircuitBits (encCircuit 1 ⟨n + L, nwCirc w⟩) xz := by
      rw [evalCircuitBits_encCircuit (nwCirc w) xz hxz_len]
      congr 1
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.append_left, BitString.ofList, Fin.val_castAdd, xz]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp),
          List.getElem_ofFn]
      · simp only [Fin.append_right, BitString.ofList, Fin.val_natAdd, xz]
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
        simp
    rw [h0]
    have hEv : evalCircuitBits (encCircuit 1 ⟨n + L, nwCirc w⟩) xz =
        Boolean.evalOutput xz (allGates w) outWire := by
      rw [evalCircuitBits_encCircuit (nwCirc w) xz hxz_len]
      have h1 := Circuit.eval_ofList_eq_evalOutput (nwCirc w) xz 0
      have hpad' : (xz ++ List.replicate (n + L) false).take (n + L) = xz := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      rw [hpad', hcode_nw w] at h1
      simpa [Fin.val_zero] using h1
    rw [hEv]
    have hpref_code_xz : Program.IsCodeFrom Boolean.signature xz.length 0 (prefGates w) := by
      rw [hxz_len]; exact hpref_code w
    have hpref_in : ∀ (a : Fin (n + L)),
        Boolean.evalOutput xz (prefGates w) a.1 = xz[a.1]'(by omega) := by
      intro a
      unfold Boolean.evalOutput
      rw [getD_evalCode_of_lt _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have hpref_const : Boolean.evalOutput xz (prefGates w) (2 * k) = false ∧
        Boolean.evalOutput xz (prefGates w) (2 * k + 1) = true := by
      have h2k : 2 * k = xz.length + padLen := by omega
      have h2k1 : 2 * k + 1 = xz.length + (padLen + 1) := by omega
      have hget0 : (prefGates w)[padLen]? = some (.const false, []) := by
        rw [List.getElem?_eq_getElem (by rw [hpref_len]; omega)]
        simp only [prefGates, padGates]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      have hget1 : (prefGates w)[padLen + 1]? = some (.const true, []) := by
        rw [List.getElem?_eq_getElem (by rw [hpref_len]; omega)]
        simp only [prefGates, padGates]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      constructor
      · unfold Boolean.evalOutput
        rw [h2k, getD_evalCode interpretation false xz hpref_code_xz hget0]
        rfl
      · unfold Boolean.evalOutput
        rw [h2k1, getD_evalCode interpretation false xz hpref_code_xz hget1]
        rfl
    have hpref_seed : ∀ p : Fin m',
        Boolean.evalOutput xz (prefGates w) (2 * k + 2 + p.1) = w p := by
      intro p
      have hidx : 2 * k + 2 + p.1 = xz.length + (padLen + 2 + p.1) := by omega
      have hlt : padLen + 2 + p.1 < (prefGates w).length := by rw [hpref_len]; omega
      have hget : (prefGates w)[padLen + 2 + p.1]? =
          some (.and, [2 * k + (if w p then 1 else 0), 2 * k + 1]) := by
        rw [List.getElem?_eq_getElem hlt]
        simp only [prefGates, padGates, seedGates]
        rw [List.getElem_append_right (by simp)]
        simp
      unfold Boolean.evalOutput
      rw [hidx, getD_evalCode interpretation false xz hpref_code_xz hget]
      change (Boolean.evalOutput xz (prefGates w) (2 * k + if w p then 1 else 0) &&
        Boolean.evalOutput xz (prefGates w) (2 * k + 1)) = w p
      rw [hpref_const.2]
      cases hwp : w p <;> simp [hpref_const.1, hpref_const.2]
    -- Apply `evalOutput_append_relocated` to `S_mx` then `C_negV`!
    have hmx_all := evalOutput_append_relocated (prefGates w) (hpref_code w) S_mx inMx
      (hinMx_lt w) xz hxz_len
    have hmx_ev := hmx_all.2
    have hmx_in : (fun a : Fin (n + m') => Boolean.evalOutput xz (prefGates w) (inMx a)) =
        Fin.append x w := by
      funext a
      refine Fin.addCases (fun i => ?_) (fun p => ?_) a
      · simp only [inMx, Fin.addCases_left, Fin.append_left]
        rw [hpref_in ⟨i.1, by omega⟩]
        simp [xz, List.getElem_append_left]
      · simp only [inMx, Fin.addCases_right, Fin.append_right]
        exact hpref_seed p
    have hmx_eq : (S_mx.code.1.map fun g => (g.1, g.2.map fun u =>
        if h : u < n + m' then inMx ⟨u, h⟩
        else n + L + (prefGates w).length + (u - (n + m')))) = mxGates := by
      simp only [hbase_mx w, mxGates, remapMx, baseMx]
    have h12 : Program.IsCodeFrom Boolean.signature (n + L) 0 (prefGates w ++ mxGates) := by
      have h2 := hmx_all.1
      rw [hmx_eq] at h2
      exact (Program.isCodeFrom_append 0 _ _).mpr ⟨hpref_code w, by simpa using h2⟩
    have hV_ev := (evalOutput_append_relocated (prefGates w ++ mxGates) h12 C_negV inV
      (hinV_lt w) xz hxz_len).2
    have hlenV : n + L + (prefGates w ++ mxGates).length = baseV := by
      rw [List.length_append, hmx_code_len, ← Nat.add_assoc, hbase_mx w]
    have hV_out := hV_ev (C_negV.outputs 0).toNat (Wire.toNat_lt _)
    simp only [hlenV] at hV_out
    have hV_in : (fun a : Fin (N + L) =>
        Boolean.evalOutput xz (prefGates w ++ mxGates) (inV a)) =
        Fin.append ((Design.binaryPolynomial N n).restrict (BitString.equivFin n x) w) z := by
      funext a
      refine Fin.addCases (fun j => ?_) (fun j => ?_) a
      · simp only [inV, Fin.addCases_left, Fin.append_left]
        have h1 := hmx_ev (S_mx.outputs j).toNat (Wire.toNat_lt _)
        simp only [hbase_mx w] at h1
        rw [h1, hmx_in, Wire.ofNat_toNat]
        have h2 : S_mx.program.trace interpretation (Fin.append x w) (S_mx.outputs j) =
            S_mx.eval interpretation (Fin.append x w) j := rfl
        rw [h2, congrFun (congrFun hS_eval (Fin.append x w)) j, eval_mxCircuit]
      · simp only [inV, Fin.addCases_right, Fin.append_right]
        unfold Boolean.evalOutput
        rw [getD_evalCode_of_lt _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        simp only [xz, List.getElem_append_right (by simp : (List.ofFn x).length ≤ n + j.1)]
        simp
    change Boolean.evalOutput xz ((prefGates w ++ mxGates) ++ vGates)
        (remapV (C_negV.outputs 0).toNat) = _
    rw [hV_out, hV_in, Wire.ofNat_toNat]
    rfl
  · -- 2. Size bound
    intro w
    have hsz : (nwCirc w).size = (allGates w).length := by
      rw [← Circuit.length_code_fst, hcode_nw w]
    have hv_len : vGates.length = C_negV.size := by rw [List.length_map, Circuit.length_code_fst]
    rw [hsz]
    simp only [allGates, List.length_append, hpref_len w, hmx_code_len, hv_len]
    omega
  · -- 3. `IsSubstitutionBits` for `w ↦ encCircuit 1 ⟨n + L, nwCirc w⟩`
    have h_eq : (fun w => encCircuit 1 ⟨n + L, nwCirc w⟩) = fun w =>
        frame (encUnary (n + L)) ++
        (frame (encList encGate (padGates) ++
          ((List.finRange m').map fun p =>
            frame (frame (encOp .and) ++
              (frame (encNat (2 * k + if w p then 1 else 0)) ++
                frame (encNat (2 * k + 1))))).flatten ++
          encList encGate (mxGates ++ vGates)) ++
        encList encNat [outWire]) := by
      funext w
      rw [encCircuit_apply, hcode_nw w, encPair_apply, encPair_apply]
      congr 1; congr 1
      have h_app : ∀ l₁ l₂ : List (Op × List ℕ),
          encList encGate (l₁ ++ l₂) = encList encGate l₁ ++ encList encGate l₂ := by
        intro l₁ l₂; induction l₁ with
        | nil => simp
        | cons g tl ih => simp [encList_cons, ih, List.append_assoc]
      have h_seed : encList encGate (seedGates w) =
          ((List.finRange m').map fun p =>
            frame (frame (encOp .and) ++
              (frame (encNat (2 * k + if w p then 1 else 0)) ++
                frame (encNat (2 * k + 1))))).flatten := by
        simp only [seedGates]
        suffices ∀ ps : List (Fin m'),
            encList encGate (ps.map fun p => (.and, [2 * k + if w p then 1 else 0, 2 * k + 1])) =
              (ps.map fun p => frame (frame (encOp .and) ++
                (frame (encNat (2 * k + if w p then 1 else 0)) ++
                  frame (encNat (2 * k + 1))))).flatten from this _
        intro ps; induction ps with
        | nil => simp
        | cons p tl ih =>
          simp only [List.map_cons, encList_cons, List.flatten_cons, ih]
          congr 1
          simp [encPair_apply, encList_cons, encList_nil]
      simp only [allGates, prefGates, List.append_assoc, h_app, h_seed]
    rw [h_eq]
    have hseed_sub : IsSubstitutionBits (fun w : Fin m' → Bool =>
        ((List.finRange m').map fun p =>
          frame (frame (encOp .and) ++
            (frame (encNat (2 * k + if w p then 1 else 0)) ++
              frame (encNat (2 * k + 1))))).flatten) := by
      have hlist := isSubstitutionBits_flatten_list
        ((List.finRange m').map fun p => fun w : Fin m' → Bool =>
          frame (frame (encOp .and) ++
            (frame (encNat (2 * k + if w p then 1 else 0)) ++
              frame (encNat (2 * k + 1)))))
        (by
          intro f hf
          rcases List.mem_map.mp hf with ⟨p, _, rfl⟩
          have hbit : IsSubstitutionBits (fun w : Fin m' → Bool =>
              encNat (2 * k + if w p then 1 else 0)) := by
            have hrew : (fun w : Fin m' → Bool => encNat (2 * k + if w p then 1 else 0)) =
                fun w => [w p] ++ encNat k := by
              funext w; exact encNat_two_mul_add_bit hk1 (w p)
            rw [hrew]
            exact isSubstitutionBits_append (isSubstitutionBits_singleVar p)
              (isSubstitutionBits_const _)
          exact isSubstitutionBits_frame (isSubstitutionBits_append (isSubstitutionBits_const _)
            (isSubstitutionBits_append (isSubstitutionBits_frame hbit)
              (isSubstitutionBits_const _))))
      simpa only [List.map_map, Function.comp_def] using hlist
    exact isSubstitutionBits_append (isSubstitutionBits_const _)
      (isSubstitutionBits_append
        (isSubstitutionBits_frame (isSubstitutionBits_append
          (isSubstitutionBits_append (isSubstitutionBits_const _) hseed_sub)
          (isSubstitutionBits_const _)))
        (isSubstitutionBits_const _))

end Papers.arxiv_2602_19934
