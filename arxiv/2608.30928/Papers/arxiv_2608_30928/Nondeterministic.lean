module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, "Further Remarks on Separating
   Words", arXiv:2608.30928, https://arxiv.org/abs/2608.30928. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30928.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nondeterministic Separation Asymmetry

Formalization of Section 4.1 of John W. Nicol, "Further Remarks on Separating Words"
(`arXiv:2608.30928`), resolving Open Problem 2 of Demaine, Eisenstat, Shallit, and Wilson.

## Main results

* `thm_nsep_asymmetry` (`thm:nsep-asymmetry`, `main.tex:312-321`): for every `s ≥ 2`, there exist
  equal-length binary words `u_s, v_s` differing in two positions with `nsep u_s v_s > s ^ 2` and
  `nsep v_s u_s ≤ s + 1`.
* `nsep_diff_unbounded`, `nsep_ratio_unbounded`: both the difference and ratio between the two
  orientations of `nsep` are unbounded.
* `A_bounds` (`main.tex:436`): for every `q ≥ 3`, `(q - 1) ^ 2 + 1 ≤ A q ≤ 2 ^ q`.
-/

public section

namespace Papers.arxiv_2608_30928

/-! ### Path and iterate helpers for unary blocks in an NFA -/

/-- Reachability along `k` copies of symbol `a` is equivalent to a state sequence of length `k + 1`.
-/
private theorem nfa_mem_evalFrom_replicate_iff {α σ : Type*} (M : NFA α σ) (s t : σ) (a : α)
    (k : ℕ) :
    t ∈ M.evalFrom {s} (List.replicate k a) ↔
      ∃ f : ℕ → σ, f 0 = s ∧ f k = t ∧ ∀ j < k, f (j + 1) ∈ M.step (f j) a := by
  induction k generalizing s with
  | zero =>
    simp only [List.replicate_zero, NFA.evalFrom_nil, Set.mem_singleton_iff, Nat.not_lt_zero,
      IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · rintro rfl
      exact ⟨fun _ ↦ t, rfl, rfl⟩
    · rintro ⟨f, h0, hk⟩
      exact hk.symm.trans h0
  | succ k ih =>
    rw [List.replicate_succ, NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨s', hs', hreach⟩
      obtain ⟨f, h0, hk, hstep⟩ := (ih s').mp hreach
      refine ⟨fun j ↦ match j with | 0 => s | j + 1 => f j, rfl, hk, ?_⟩
      intro j hj
      cases j with
      | zero => simpa [h0] using hs'
      | succ j => exact hstep j (by omega)
    · rintro ⟨f, h0, hk, hstep⟩
      refine ⟨f 1, h0 ▸ hstep 0 (Nat.succ_pos k), (ih (f 1)).mpr ?_⟩
      refine ⟨fun j ↦ f (j + 1), rfl, hk, fun j hj ↦ hstep (j + 1) (by omega)⟩

/-- Iterating `stepSet` on a `List.replicate k a` word matches `Function.iterate`. -/
private theorem nfa_evalFrom_replicate_eq_iterate {α σ : Type*} (M : NFA α σ) (S : Set σ) (a : α)
    (k : ℕ) :
    M.evalFrom S (List.replicate k a) = (fun X ↦ M.stepSet X a)^[k] S := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, NFA.evalFrom_cons, ih, Function.iterate_succ_apply]

/-- Iterating any endomap `F` on a finite type of cardinality `≤ T` is periodic with period
dividing `Nat.lcmUpto T` once the index reaches `T`. -/
private theorem iterate_add_lcmUpto_eq {β : Type*} [Fintype β] {T : ℕ} (hcard : Fintype.card β ≤ T)
    (F : β → β) (x : β) :
    F^[T + Nat.lcmUpto T] x = F^[T] x := by
  have hlt : Fintype.card β < Fintype.card (Fin (T + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (T + 1) ↦ F^[k.val] x) hlt
  have hordered : ∃ a b : ℕ, a < b ∧ b ≤ T ∧ F^[a] x = F^[b] x := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i.val, j.val, h, by omega, heq⟩
    · exact ⟨j.val, i.val, h, by omega, heq.symm⟩
  rcases hordered with ⟨a, b, hab, hbT, hloop⟩
  let c := b - a
  have hc_pos : 0 < c := by omega
  have hc_le : c ≤ T := by omega
  have hc_dvd : c ∣ Nat.lcmUpto T := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hc_pos, hc_le⟩)
  have hstep : ∀ n ≥ a, F^[n + c] x = F^[n] x := by
    intro n hn
    have h1 : n + c = (n - a) + b := by omega
    have h2 : n = (n - a) + a := by omega
    rw [h1, Function.iterate_add_apply, ← hloop, ← Function.iterate_add_apply, ← h2]
  have hmul : ∀ q : ℕ, F^[T + q * c] x = F^[T] x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← add_assoc, hstep (T + q * c) (by omega), ih]
  rcases hc_dvd with ⟨q, hq⟩
  rw [hq, mul_comm]
  exact hmul q

/-- Pumping a unary path of length `M ≥ Fintype.card σ` by `P = Nat.lcmUpto T` (with `M ≤ T`). -/
private theorem nfa_evalFrom_replicate_pump {α σ : Type*} [Fintype σ] (M : NFA α σ) {s t : σ}
    {a : α} {K T : ℕ} (hcard : Fintype.card σ ≤ K) (hKT : K ≤ T)
    (hreach : t ∈ M.evalFrom {s} (List.replicate K a)) :
    t ∈ M.evalFrom {s} (List.replicate (K + Nat.lcmUpto T) a) := by
  obtain ⟨f, h0, hK, hstep⟩ := (nfa_mem_evalFrom_replicate_iff M s t a K).mp hreach
  have hlt : Fintype.card σ < Fintype.card (Fin (K + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (K + 1) ↦ f k.val) hlt
  have hordered : ∃ x y : ℕ, x < y ∧ y ≤ K ∧ f x = f y := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i.val, j.val, h, by omega, heq⟩
    · exact ⟨j.val, i.val, h, by omega, heq.symm⟩
  rcases hordered with ⟨x, y, hxy, hyK, hloop⟩
  let d := y - x
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ T := by omega
  let P := Nat.lcmUpto T
  have hP_pos : 0 < P := Nat.lcmUpto_pos T
  have hd_dvd : d ∣ P := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩)
  let g : ℕ → σ := fun n ↦
    if n < x then f n
    else if n < x + P then f (x + (n - x) % d)
    else f (n - P)
  apply (nfa_mem_evalFrom_replicate_iff M s t a (K + P)).mpr
  refine ⟨g, ?_, ?_, ?_⟩
  · dsimp only [g]
    split_ifs with h1 h2
    · exact h0
    · have hx0 : x = 0 := by omega
      simp [hx0, h0]
    · omega
  · dsimp only [g]
    have h1 : ¬ (K + P < x) := by omega
    have h2 : ¬ (K + P < x + P) := by omega
    simp [h1, h2, hK]
  · intro n hn
    dsimp only [g]
    by_cases hnx : n + 1 < x
    · have hn1 : n < x := by omega
      simp only [hnx, hn1, ↓reduceIte]
      exact hstep n (by omega)
    · by_cases hnx_eq : n + 1 = x
      · have hn1 : n < x := by omega
        have h1 : ¬ (n + 1 < x) := by omega
        have h2 : n + 1 < x + P := by omega
        simp only [hn1, h1, h2, ↓reduceIte]
        rw [hnx_eq, Nat.sub_self, Nat.zero_mod, add_zero]
        exact hnx_eq ▸ hstep n (by omega)
      · have hx_le_n : x ≤ n := by omega
        by_cases hnP : n + 1 < x + P
        · have hn1 : ¬ (n < x) := by omega
          have hn2 : n < x + P := by omega
          have hn3 : ¬ (n + 1 < x) := by omega
          simp only [hn1, hn2, hn3, hnP, ↓reduceIte]
          have hsub : n + 1 - x = (n - x) + 1 := by omega
          rw [hsub]
          by_cases hwrap : (n - x) % d + 1 < d
          · have hmod : ((n - x) + 1) % d = (n - x) % d + 1 := by
              have hdiv := Nat.div_add_mod (n - x) d
              have h1 : (n - x) + 1 = d * ((n - x) / d) + ((n - x) % d + 1) := by omega
              rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
            rw [hmod, ← add_assoc]
            exact hstep (x + (n - x) % d) (by omega)
          · have hrm : (n - x) % d + 1 = d := by
              have := Nat.mod_lt (n - x) hd_pos
              omega
            have hmod : ((n - x) + 1) % d = 0 := by
              have hdiv := Nat.div_add_mod (n - x) d
              have h1 : (n - x) + 1 = ((n - x) / d + 1) * d := by nlinarith
              rw [h1, Nat.mul_mod_left]
            rw [hmod, add_zero, hloop]
            have hy_eq : y = x + (n - x) % d + 1 := by omega
            rw [hy_eq]
            exact hstep (x + (n - x) % d) (by omega)
        · by_cases hnP_eq : n + 1 = x + P
          · have hn1 : ¬ (n < x) := by omega
            have hn2 : n < x + P := by omega
            have hn3 : ¬ (n + 1 < x) := by omega
            have hn4 : ¬ (n + 1 < x + P) := by omega
            simp only [hn1, hn2, hn3, hn4, ↓reduceIte]
            have hsub1 : n + 1 - P = x := by omega
            have hsub2 : n - x = P - 1 := by omega
            have hmod : (P - 1) % d = d - 1 := by
              rcases hd_dvd with ⟨q, hq⟩
              have hq_pos : 0 < q := by nlinarith
              have h1 : P - 1 = (q - 1) * d + (d - 1) := by
                have : d * q = (q - 1) * d + d := by
                  have hq1 : q = (q - 1) + 1 := by omega
                  conv_lhs => rw [hq1]
                  ring
                omega
              rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub1, hsub2, hmod, hloop]
            have hy_eq : y = (x + (d - 1)) + 1 := by omega
            rw [hy_eq]
            exact hstep (x + (d - 1)) (by omega)
          · have hn1 : ¬ (n < x) := by omega
            have hn2 : ¬ (n < x + P) := by omega
            have hn3 : ¬ (n + 1 < x) := by omega
            have hn4 : ¬ (n + 1 < x + P) := by omega
            simp only [hn1, hn2, hn3, hn4, ↓reduceIte]
            have hsub : n + 1 - P = (n - P) + 1 := by omega
            rw [hsub]
            exact hstep (n - P) (by omega)

/-! ### The `(s + 1)`-state NFA of Figure 1 (`fig:asymmetry-nfa`, `main.tex:365-395`) -/

/-- The `(s + 1)`-state NFA separating `v_s` from `u_s` (`fig:asymmetry-nfa`). -/
private def asymNFA (s : ℕ) (hs : 2 ≤ s) : NFA Bool (Fin (s + 1)) where
  step q b :=
    match b with
    | true => if q.val = 0 then {⟨0, by omega⟩} else ∅
    | false =>
      if h : q.val < s then {⟨q.val + 1, by omega⟩}
      else {⟨0, by omega⟩, ⟨1, by omega⟩}
  start := {⟨0, by omega⟩}
  accept := {⟨0, by omega⟩}

private theorem asymNFA_evalFrom_zeros (s : ℕ) (hs : 2 ≤ s) (l : ℕ) (q : Fin (s + 1)) :
    q ∈ (asymNFA s hs).evalFrom {⟨0, by omega⟩} (List.replicate l false) ↔
      if q.val = 0 then
        ∃ a b : ℕ, l = a * s + b * (s + 1) ∧ (0 < a → 0 < b)
      else
        ∃ a b : ℕ, l = q.val + a * s + b * (s + 1) := by
  induction l generalizing q with
  | zero =>
    simp only [List.replicate_zero, NFA.evalFrom_nil, Set.mem_singleton_iff]
    split_ifs with hq0
    · constructor
      · intro _
        exact ⟨0, 0, by simp, by omega⟩
      · intro _
        exact Fin.ext hq0
    · constructor
      · intro h
        exfalso
        exact hq0 (congrArg Fin.val h)
      · rintro ⟨a, b, h⟩
        omega
  | succ l ih =>
    have hrep : List.replicate (l + 1) false = List.replicate l false ++ [false] :=
      List.replicate_succ'
    rw [hrep, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
    by_cases hq0 : q.val = 0
    · simp only [hq0, ↓reduceIte]
      constructor
      · rintro ⟨p, hp, hstep⟩
        have hps : p.val = s := by
          have hp_lt := p.isLt
          dsimp only [asymNFA] at hstep
          split_ifs at hstep with hlt
          · rw [Set.mem_singleton_iff] at hstep
            have := congrArg Fin.val hstep
            dsimp at this
            omega
          · omega
        have hp_iff := (ih p).mp hp
        have hps_ne : p.val ≠ 0 := by omega
        simp only [hps_ne, ↓reduceIte] at hp_iff
        rw [hps] at hp_iff
        rcases hp_iff with ⟨a, b, hl⟩
        exact ⟨a, b + 1, by nlinarith, fun _ ↦ Nat.succ_pos b⟩
      · rintro ⟨a, b, hl, hab⟩
        have hb_pos : 0 < b := by
          rcases Nat.eq_zero_or_pos a with rfl | ha
          · rcases Nat.eq_zero_or_pos b with rfl | hb
            · simp at hl
            · exact hb
          · exact hab ha
        refine ⟨⟨s, by omega⟩, (ih ⟨s, by omega⟩).mpr ?_, ?_⟩
        · have hs_ne : (⟨s, by omega⟩ : Fin (s + 1)).val ≠ 0 := by dsimp; omega
          simp only [hs_ne, ↓reduceIte]
          refine ⟨a, b - 1, ?_⟩
          have hb1 : b = (b - 1) + 1 := by omega
          rw [hb1] at hl
          linarith
        · dsimp only [asymNFA]
          have hnot : ¬ (s < s) := lt_irrefl s
          simp only [hnot, ↓reduceDIte, Set.mem_insert_iff, Set.mem_singleton_iff]
          left
          exact Fin.ext hq0
    · simp only [hq0, ↓reduceIte]
      by_cases hq1 : q.val = 1
      · constructor
        · rintro ⟨p, hp, hstep⟩
          dsimp only [asymNFA] at hstep
          split_ifs at hstep with hlt
          · rw [Set.mem_singleton_iff] at hstep
            have hp0 : p.val = 0 := by
              have := congrArg Fin.val hstep
              dsimp at this
              omega
            have hp_iff := (ih p).mp hp
            simp only [hp0, ↓reduceIte] at hp_iff
            rcases hp_iff with ⟨a, b, hl, _⟩
            exact ⟨a, b, by omega⟩
          · have hp_lt := p.isLt
            have hps : p.val = s := by omega
            have hp_iff := (ih p).mp hp
            have hps_ne : p.val ≠ 0 := by omega
            simp only [hps_ne, ↓reduceIte] at hp_iff
            rw [hps] at hp_iff
            rcases hp_iff with ⟨a, b, hl⟩
            exact ⟨a + 1, b, by nlinarith⟩
        · rintro ⟨a, b, hl⟩
          rcases Nat.eq_zero_or_pos a with rfl | ha
          · refine ⟨⟨0, by omega⟩, (ih ⟨0, by omega⟩).mpr ?_, ?_⟩
            · simp only [↓reduceIte]
              exact ⟨0, b, by omega, by omega⟩
            · dsimp only [asymNFA]
              have h0s : 0 < s := by omega
              simp only [h0s, ↓reduceDIte, Set.mem_singleton_iff]
              exact Fin.ext hq1
          · refine ⟨⟨s, by omega⟩, (ih ⟨s, by omega⟩).mpr ?_, ?_⟩
            · have hs_ne : (⟨s, by omega⟩ : Fin (s + 1)).val ≠ 0 := by dsimp; omega
              simp only [hs_ne, ↓reduceIte]
              refine ⟨a - 1, b, ?_⟩
              have ha1 : a = (a - 1) + 1 := by omega
              rw [ha1] at hl
              nlinarith
            · dsimp only [asymNFA]
              have hnot : ¬ (s < s) := lt_irrefl s
              simp only [hnot, ↓reduceDIte, Set.mem_insert_iff, Set.mem_singleton_iff]
              right
              exact Fin.ext hq1
      · have hq_ge2 : 2 ≤ q.val := by omega
        constructor
        · rintro ⟨p, hp, hstep⟩
          dsimp only [asymNFA] at hstep
          split_ifs at hstep with hlt
          · rw [Set.mem_singleton_iff] at hstep
            have hpv : p.val = q.val - 1 := by
              have := congrArg Fin.val hstep
              dsimp at this
              omega
            have hp_ne : p.val ≠ 0 := by omega
            have hp_iff := (ih p).mp hp
            simp only [hp_ne, ↓reduceIte] at hp_iff
            rw [hpv] at hp_iff
            rcases hp_iff with ⟨a, b, hl⟩
            exact ⟨a, b, by omega⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hstep
            rcases hstep with h | h
            · have := congrArg Fin.val h
              dsimp at this
              omega
            · have := congrArg Fin.val h
              dsimp at this
              omega
        · rintro ⟨a, b, hl⟩
          refine ⟨⟨q.val - 1, by omega⟩, (ih ⟨q.val - 1, by omega⟩).mpr ?_, ?_⟩
          · have hp_ne : (⟨q.val - 1, by omega⟩ : Fin (s + 1)).val ≠ 0 := by dsimp; omega
            simp only [hp_ne, ↓reduceIte]
            exact ⟨a, b, by omega⟩
          · dsimp only [asymNFA]
            have hlt : q.val - 1 < s := by omega
            simp only [hlt, ↓reduceDIte, Set.mem_singleton_iff]
            exact Fin.ext (by dsimp; omega)

private theorem asymNFA_return_zero_of_gt_sq (s : ℕ) (hs : 2 ≤ s) {l : ℕ} (hl : s ^ 2 < l) :
    (⟨0, by omega⟩ : Fin (s + 1)) ∈
      (asymNFA s hs).evalFrom {⟨0, by omega⟩} (List.replicate l false) := by
  rw [asymNFA_evalFrom_zeros]
  simp only [↓reduceIte]
  let r := l % s
  let b := if r = 0 then s else r
  have hb_pos : 0 < b := by
    dsimp only [b]
    split_ifs with hr
    · omega
    · omega
  have hb_le : b ≤ s := by
    dsimp only [b]
    split_ifs with hr
    · exact le_refl s
    · exact le_of_lt (Nat.mod_lt l (by omega))
  have hb_mod : l % s = b % s := by
    dsimp only [b, r]
    split_ifs with hr
    · simp [hr]
    · exact (Nat.mod_eq_of_lt (Nat.mod_lt l (by omega))).symm
  have hle : b * (s + 1) ≤ l := by
    dsimp only [b, r] at *
    split_ifs with hr
    · have hdvd : s ∣ l := Nat.dvd_of_mod_eq_zero hr
      rcases hdvd with ⟨q, hq⟩
      have hq_gt : s < q := by nlinarith
      nlinarith
    · have hr_lt : l % s < s := Nat.mod_lt l (by omega)
      have hr_le : l % s ≤ s - 1 := by omega
      have hmul : (l % s) * (s + 1) ≤ (s - 1) * (s + 1) := Nat.mul_le_mul_right (s + 1) hr_le
      have hsq : (s - 1) * (s + 1) ≤ s ^ 2 := by
        have h1 : s = (s - 1) + 1 := by omega
        nlinarith
      omega
  have hdvd_diff : s ∣ l - b * (s + 1) := by
    have hmod_b : (b * (s + 1)) % s = l % s := by
      have : b * (s + 1) = b * s + b := by ring
      rw [this, Nat.mul_add_mod_self_right, ← hb_mod]
    have hdiv1 := Nat.div_add_mod l s
    have hdiv2 := Nat.div_add_mod (b * (s + 1)) s
    refine ⟨l / s - (b * (s + 1)) / s, ?_⟩
    have hq_le : (b * (s + 1)) / s ≤ l / s := Nat.div_le_div_right hle
    have : s * (l / s - (b * (s + 1)) / s) = s * (l / s) - s * ((b * (s + 1)) / s) :=
      Nat.mul_sub_left_distrib _ _ _
    omega
  rcases hdvd_diff with ⟨a, ha⟩
  refine ⟨a, b, ?_, fun _ ↦ hb_pos⟩
  linarith [Nat.sub_add_cancel hle]

private theorem asymNFA_not_return_zero_sq (s : ℕ) (hs : 2 ≤ s) :
    (⟨0, by omega⟩ : Fin (s + 1)) ∉
      (asymNFA s hs).evalFrom {⟨0, by omega⟩} (List.replicate (s ^ 2) false) := by
  rw [asymNFA_evalFrom_zeros]
  simp only [↓reduceIte, not_exists, not_and]
  intro a b hsq hab
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · nlinarith
      · exact hb
    · exact hab ha
  have hs_dvd_b : s ∣ b := by
    have hmod : (a * s + b * (s + 1)) % s = b % s := by
      have : a * s + b * (s + 1) = (a + b) * s + b := by ring
      rw [this, Nat.mul_add_mod_self_right]
    have hsq_mod : (s ^ 2) % s = 0 := by
      rw [sq]
      exact Nat.mul_mod_right s s
    rw [hsq, hmod] at hsq_mod
    exact Nat.dvd_of_mod_eq_zero hsq_mod
  have hs_le_b : s ≤ b := Nat.le_of_dvd hb_pos hs_dvd_b
  nlinarith

private theorem asymNFA_accepts_block_one_block (s : ℕ) (hs : 2 ≤ s) (k₁ k₂ : ℕ) :
    (List.replicate k₁ false ++ [true] ++ List.replicate k₂ false) ∈ (asymNFA s hs).accepts ↔
      (⟨0, by omega⟩ : Fin (s + 1)) ∈
          (asymNFA s hs).evalFrom {⟨0, by omega⟩} (List.replicate k₁ false) ∧
      (⟨0, by omega⟩ : Fin (s + 1)) ∈
          (asymNFA s hs).evalFrom {⟨0, by omega⟩} (List.replicate k₂ false) := by
  classical
  rw [NFA.mem_accepts]
  change (∃ q ∈ ({⟨0, by omega⟩} : Set (Fin (s + 1))),
    q ∈ (asymNFA s hs).evalFrom {⟨0, by omega⟩}
      (List.replicate k₁ false ++ [true] ++ List.replicate k₂ false)) ↔ _
  simp only [Set.mem_singleton_iff, exists_eq_left, NFA.evalFrom_append, NFA.evalFrom_singleton]
  have hstep_true : ∀ S : Set (Fin (s + 1)),
      (asymNFA s hs).stepSet S true =
        if (⟨0, by omega⟩ : Fin (s + 1)) ∈ S then {⟨0, by omega⟩} else ∅ := by
    intro S
    ext q
    simp only [NFA.mem_stepSet]
    split_ifs with h0
    · simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨p, _, hpq⟩
        dsimp only [asymNFA] at hpq
        split_ifs at hpq with hp0
        · exact Set.mem_singleton_iff.mp hpq
        · exact False.elim hpq
      · rintro rfl
        exact ⟨⟨0, by omega⟩, h0, by simp [asymNFA]⟩
    · simp only [Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro p hp hpq
      dsimp only [asymNFA] at hpq
      split_ifs at hpq with hp0
      · have hp_eq : p = ⟨0, by omega⟩ := Fin.ext hp0
        exact h0 (hp_eq ▸ hp)
      · exact hpq
  rw [hstep_true]
  split_ifs with h1
  · exact ⟨fun h2 ↦ ⟨h1, h2⟩, fun h ↦ h.2⟩
  · simp only [h1, false_and, iff_false]
    have hempty : ∀ u : List Bool, (asymNFA s hs).evalFrom ∅ u = ∅ := by
      intro u
      induction u with
      | nil => rfl
      | cons a u ih => simp [ih]
    rw [hempty]
    simp

/-- The explicit witness word `u_s = 0^{s^2} 1 0^{2^{s^2} + lcm(1..2^{s^2})}` (`main.tex:334`). -/
def asymWordU (s : ℕ) : List Bool :=
  let M := s ^ 2
  let T := 2 ^ M
  let P := Nat.lcmUpto T
  List.replicate M false ++ [true] ++ List.replicate (T + P) false

/-- The explicit witness word `v_s = 0^{s^2 + lcm(1..2^{s^2})} 1 0^{2^{s^2}}` (`main.tex:336`). -/
def asymWordV (s : ℕ) : List Bool :=
  let M := s ^ 2
  let T := 2 ^ M
  let P := Nat.lcmUpto T
  List.replicate (M + P) false ++ [true] ++ List.replicate T false

theorem asymWords_length_eq (s : ℕ) : (asymWordU s).length = (asymWordV s).length := by
  simp only [asymWordU, asymWordV, List.length_append, List.length_replicate, List.length_singleton]
  omega

private theorem block_one_block_getElem? (k₁ k₂ i : ℕ) (hi : i < k₁ + 1 + k₂) :
    (List.replicate k₁ false ++ [true] ++ List.replicate k₂ false)[i]?.getD false =
      decide (i = k₁) := by
  by_cases h1 : i < k₁
  · have hne : i ≠ k₁ := by omega
    rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [h1, hne]
  · by_cases h2 : i = k₁
    · subst h2
      rw [List.getElem?_append_left (by simp), List.getElem?_append_right (by simp)]
      simp
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
      have hlt : i - (List.replicate k₁ false ++ [true]).length < k₂ := by
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hlt ⊢
      simp [hlt, h2]

theorem asymWords_hammingDist_eq_two (s : ℕ) :
    listHammingDist (asymWordU s) (asymWordV s) = 2 := by
  set M := s ^ 2
  set T := 2 ^ M
  set P := Nat.lcmUpto T
  have hP_pos : 0 < P := Nat.lcmUpto_pos T
  have hlen : (asymWordU s).length = M + 1 + (T + P) := by
    simp only [asymWordU, M, T, P, List.length_append, List.length_replicate, List.length_singleton]
  have hlenV : (asymWordV s).length = M + 1 + (T + P) := by
    simp only [asymWordV, M, T, P, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have hu_get : ∀ i < M + 1 + (T + P),
      (asymWordU s)[i]?.getD false = decide (i = M) := fun i hi ↦
    block_one_block_getElem? M (T + P) i hi
  have hv_get : ∀ i < M + 1 + (T + P),
      (asymWordV s)[i]?.getD false = decide (i = M + P) := fun i hi ↦
    block_one_block_getElem? (M + P) T i (by omega)
  rw [listHammingDist_eq_card]
  have hfilt :
      (Finset.range (diffWord (asymWordU s) (asymWordV s)).length).filter
        (fun i ↦ (diffWord (asymWordU s) (asymWordV s))[i]?.getD false = true) =
      {M, M + P} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      diffWord_length, hlen, hlenV, min_self]
    constructor
    · rintro ⟨hi, htrue⟩
      have hd : i < (diffWord (asymWordU s) (asymWordV s)).length := by
        rw [diffWord_length, hlen, hlenV, min_self]; exact hi
      rw [List.getElem?_eq_getElem hd, Option.getD_some, diffWord_getElem hd] at htrue
      have hiu : i < (asymWordU s).length := hlen ▸ hi
      have hiv : i < (asymWordV s).length := hlenV ▸ hi
      have hu := hu_get i hi
      have hv := hv_get i hi
      rw [List.getElem?_eq_getElem hiu, Option.getD_some] at hu
      rw [List.getElem?_eq_getElem hiv, Option.getD_some] at hv
      rw [hu, hv] at htrue
      by_cases h1 : i = M
      · left; exact h1
      · by_cases h2 : i = M + P
        · right; exact h2
        · simp [h1, h2] at htrue
    · rintro (rfl | rfl)
      · have hi : M < M + 1 + (T + P) := by linarith
        refine ⟨hi, ?_⟩
        have hd : M < (diffWord (asymWordU s) (asymWordV s)).length := by
          rw [diffWord_length, hlen, hlenV, min_self]; exact hi
        rw [List.getElem?_eq_getElem hd, Option.getD_some, diffWord_getElem hd]
        have hu := hu_get M hi
        have hv := hv_get M hi
        rw [List.getElem?_eq_getElem (hlen ▸ hi), Option.getD_some] at hu
        rw [List.getElem?_eq_getElem (hlenV ▸ hi), Option.getD_some] at hv
        rw [hu, hv]
        have hP_ne : P ≠ 0 := hP_pos.ne'
        simp [hP_ne]
      · have hi : M + P < M + 1 + (T + P) := by linarith
        refine ⟨hi, ?_⟩
        have hd : M + P < (diffWord (asymWordU s) (asymWordV s)).length := by
          rw [diffWord_length, hlen, hlenV, min_self]; exact hi
        rw [List.getElem?_eq_getElem hd, Option.getD_some, diffWord_getElem hd]
        have hu := hu_get (M + P) hi
        have hv := hv_get (M + P) hi
        rw [List.getElem?_eq_getElem (hlen ▸ hi), Option.getD_some] at hu
        rw [List.getElem?_eq_getElem (hlenV ▸ hi), Option.getD_some] at hv
        rw [hu, hv]
        have hP_ne : P ≠ 0 := hP_pos.ne'
        simp [hP_ne]
  rw [hfilt, Finset.card_pair (by omega)]

theorem asymWords_ne (s : ℕ) : asymWordU s ≠ asymWordV s := by
  intro heq
  have h := asymWords_hammingDist_eq_two s
  rw [heq, listHammingDist_self] at h
  omega

private theorem nfa_accepts_asymWordV_of_accepts_asymWordU {σ : Type*} [Fintype σ]
    (s : ℕ) (A : NFA Bool σ) (hcard : Fintype.card σ ≤ s ^ 2)
    (q₀ : σ) (hstart : A.start = {q₀}) (hu : asymWordU s ∈ A.accepts) :
    asymWordV s ∈ A.accepts := by
  classical
  set M := s ^ 2
  set T := 2 ^ M
  set P := Nat.lcmUpto T
  rw [NFA.mem_accepts] at hu
  rcases hu with ⟨f, hf, hreach⟩
  change f ∈ A.evalFrom A.start (asymWordU s) at hreach
  rw [hstart] at hreach
  dsimp only [asymWordU] at hreach
  rw [NFA.evalFrom_append, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hreach
  rcases hreach with ⟨q, hq, hq_to_f⟩
  rw [NFA.evalFrom_singleton, NFA.mem_stepSet] at hq
  rcases hq with ⟨p, hp, hp_to_q⟩
  have hp_pump : p ∈ A.evalFrom {q₀} (List.replicate (M + P) false) :=
    nfa_evalFrom_replicate_pump A hcard Nat.lt_two_pow_self.le hp
  have hf_short : f ∈ A.evalFrom {q} (List.replicate T false) := by
    rw [nfa_evalFrom_replicate_eq_iterate] at hq_to_f ⊢
    have hcard_set : Fintype.card (Set σ) ≤ T := by
      rw [Fintype.card_set]
      exact Nat.pow_le_pow_right (by omega) hcard
    have hper := iterate_add_lcmUpto_eq hcard_set (fun X ↦ A.stepSet X false) {q}
    rwa [hper] at hq_to_f
  refine ⟨f, hf, ?_⟩
  change f ∈ A.evalFrom A.start (asymWordV s)
  rw [hstart]
  dsimp only [asymWordV]
  rw [NFA.evalFrom_append, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
  refine ⟨q, ?_, hf_short⟩
  rw [NFA.evalFrom_singleton, NFA.mem_stepSet]
  exact ⟨p, hp_pump, hp_to_q⟩

theorem asymWord_nsep_gt (s : ℕ) : s ^ 2 < nsep (asymWordU s) (asymWordV s) := by
  have hne : asymWordU s ≠ asymWordV s := asymWords_ne s
  obtain ⟨A, hA⟩ := exists_nfa_separating hne
  obtain ⟨⟨q₀, hstart⟩, hu, hv⟩ := nfaSeparates_iff.mp hA
  by_contra hle
  push Not at hle
  exact hv (nfa_accepts_asymWordV_of_accepts_asymWordU s A (by simpa using hle) q₀ hstart hu)

theorem asymWord_nsep_le (s : ℕ) (hs : 2 ≤ s) : nsep (asymWordV s) (asymWordU s) ≤ s + 1 := by
  set M := s ^ 2
  set T := 2 ^ M
  set P := Nat.lcmUpto T
  have hP_pos : 0 < P := Nat.lcmUpto_pos T
  have hT_gt : M < T := Nat.lt_two_pow_self
  have hsep : NFASeparates (asymNFA s hs) (asymWordV s) (asymWordU s) := by
    rw [nfaSeparates_iff]
    refine ⟨⟨⟨0, by omega⟩, rfl⟩, ?_, ?_⟩
    · rw [asymWordV, asymNFA_accepts_block_one_block]
      exact ⟨asymNFA_return_zero_of_gt_sq s hs (Nat.lt_add_of_pos_right hP_pos),
        asymNFA_return_zero_of_gt_sq s hs hT_gt⟩
    · rw [asymWordU, asymNFA_accepts_block_one_block]
      rintro ⟨hbad, _⟩
      exact asymNFA_not_return_zero_sq s hs hbad
  simpa using nsep_le_card hsep

/-- **Theorem 6** (`thm:nsep-asymmetry`, `main.tex:312-321`): for every `s ≥ 2`, there are
equal-length binary words `u_s, v_s` (differing in only two positions) with
`nsep u_s v_s > s ^ 2` and `nsep v_s u_s ≤ s + 1`. -/
theorem thm_nsep_asymmetry (s : ℕ) (hs : 2 ≤ s) :
    ∃ u v : List Bool,
      u.length = v.length ∧
      listHammingDist u v = 2 ∧
      s ^ 2 < nsep u v ∧
      nsep v u ≤ s + 1 :=
  ⟨asymWordU s, asymWordV s, asymWords_length_eq s, asymWords_hammingDist_eq_two s,
    asymWord_nsep_gt s, asymWord_nsep_le s hs⟩

/-- The difference `nsep u v - nsep v u` is unbounded even on equal-length binary words
differing in two positions (`main.tex:320`). -/
theorem nsep_diff_unbounded (K : ℕ) :
    ∃ u v : List Bool,
      u.length = v.length ∧ listHammingDist u v = 2 ∧ K < nsep u v - nsep v u := by
  let s := K + 3
  obtain ⟨u, v, hlen, hham, hgt, hle⟩ := thm_nsep_asymmetry s (by omega)
  refine ⟨u, v, hlen, hham, ?_⟩
  have : K + (s + 1) < s ^ 2 := by dsimp only [s]; nlinarith
  omega

/-- The ratio `nsep u v / nsep v u` is unbounded even on equal-length binary words
differing in two positions (`main.tex:320`). -/
theorem nsep_ratio_unbounded (K : ℝ) :
    ∃ u v : List Bool,
      u.length = v.length ∧ listHammingDist u v = 2 ∧
      K < (nsep u v : ℝ) / (nsep v u : ℝ) := by
  let s := max 2 (Nat.ceil (max K 0) + 2)
  have hs : 2 ≤ s := le_max_left _ _
  obtain ⟨u, v, hlen, hham, hgt, hle⟩ := thm_nsep_asymmetry s hs
  refine ⟨u, v, hlen, hham, ?_⟩
  have hne : v ≠ u := by
    intro heq
    rw [heq] at hgt
    simp [nsep_eq_zero_of_eq] at hgt
  have hpos : (0 : ℝ) < (nsep v u : ℝ) := by exact_mod_cast one_le_nsep hne
  rw [lt_div_iff₀ hpos]
  have hle_r : (nsep v u : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hle
  have hgt_r : (s : ℝ) ^ 2 < (nsep u v : ℝ) := by exact_mod_cast hgt
  have hK_le : K ≤ (s : ℝ) - 2 := by
    have h1 : Nat.ceil (max K 0) + 2 ≤ s := le_max_right _ _
    have h2 : K ≤ max K 0 := le_max_left _ _
    have h3 : max K 0 ≤ (Nat.ceil (max K 0) : ℝ) := Nat.le_ceil _
    have h4 : (Nat.ceil (max K 0) : ℝ) + 2 ≤ (s : ℝ) := by exact_mod_cast h1
    linarith
  have hs_ge : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  nlinarith

/-- Bounds on the asymmetry function `A(q)` (`main.tex:436`): for every `q ≥ 3`,
`(q - 1) ^ 2 + 1 ≤ A q ≤ 2 ^ q`. -/
theorem A_bounds {q : ℕ} (hq : 3 ≤ q) :
    (q - 1) ^ 2 + 1 ≤ A q ∧ A q ≤ 2 ^ q := by
  refine ⟨?_, A_le_two_pow q⟩
  obtain ⟨u, v, hlen, _, hgt, hle⟩ := thm_nsep_asymmetry (q - 1) (by omega)
  have hne : u ≠ v := by
    intro heq
    rw [heq] at hgt
    simp [nsep_eq_zero_of_eq] at hgt
  have hq' : nsep v u ≤ q := by omega
  have hleA : nsep u v ≤ A q := nsep_le_A hlen hne hq'
  omega

end Papers.arxiv_2608_30928

end
