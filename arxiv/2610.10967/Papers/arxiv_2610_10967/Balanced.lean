module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingying Zhu, Serge Richard, "Elementary
   cellular automata: spectral properties of Koopman operator for finite periodic realizations",
   arXiv:2610.10967, https://arxiv.org/abs/2610.10967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2610_10967.Basic
public import Papers.arxiv_2610_10967.KoopmanSpectrum
public import Papers.arxiv_2610_10967.Unitarity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Balanced Elementary Cellular Automata and Zero Eigenvalue Ratios of Rules 60 and 90

Formalizes Section 4.3 (second half) of Zhu and Richard (`arXiv:2610.10967`):
1. The balancedness predicate (`4` ones and `4` zeros in the rule table) verified for Family
   `IV_2` (`60, 90, 105, 150, 154`).
2. Exact periodic-state counts `2^{n - 2^{v_2(n)}}`, non-unitarity for every `n ≥ 4`, and exact
   zero eigenvalue ratios `1 - 2^{-2^{v_2(n)}}` for Rules `60` and `90` for all `n ≥ 4`, including
   the observed numerical patterns on `n ∈ {13, ..., 24}`.

## Main declarations

- `Papers.«arxiv-2610.10967».isBalancedRule`,
  `Papers.«arxiv-2610.10967».balanced_rules_60_90_105_150_154`: Balanced local rules.
- `Papers.«arxiv-2610.10967».card_periodicPts_globalRule_60`,
  `Papers.«arxiv-2610.10967».zeroEigenvalueRatio_60`,
  `Papers.«arxiv-2610.10967».not_unitary_koopmanRealization_60`: Rule 60 periodic-state count,
  zero eigenvalue ratio, and non-unitarity.
- `Papers.«arxiv-2610.10967».card_periodicPts_globalRule_90`,
  `Papers.«arxiv-2610.10967».zeroEigenvalueRatio_90`,
  `Papers.«arxiv-2610.10967».not_unitary_koopmanRealization_90`: Rule 90 periodic-state count,
  zero eigenvalue ratio, and non-unitarity.
- `Papers.«arxiv-2610.10967».zeroEigenvalueRatio_60_90_range_13_24`: Exact zero eigenvalue
  ratios for Rules 60 and 90 across `n ∈ {13, ..., 24}`.

## Source correspondence

- `ECA.tex`, Section 4.3 (`ECA.tex:986-993`).
-/

public section

namespace Papers.arxiv_2610_10967

open Function

private def constState (n : ℕ) (b : Bool) : State n := fun _ ↦ b

private def xorState {n : ℕ} (u v : State n) : State n := fun j ↦ u j ^^ v j

private lemma iterate_xorState {n : ℕ} (T : State n → State n)
    (hadd : ∀ u v : State n, T (xorState u v) = xorState (T u) (T v))
    (k : ℕ) (a b : State n) :
    (T^[k]) (xorState a b) = xorState ((T^[k]) a) ((T^[k]) b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, hadd]

private lemma iterate_constState_false {n : ℕ} (T : State n → State n)
    (h0 : T (constState n false) = constState n false) (k : ℕ) :
    (T^[k]) (constState n false) = constState n false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h0]

private lemma rightNeighbor_iterate_val {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    ((rightNeighbor^[k]) j).val = (j.val + k) % n := by
  induction k generalizing j with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, rightNeighbor_def]
    simp only [Nat.mod_add_mod]; congr 1; omega

private lemma leftNeighbor_iterate_val {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    ((leftNeighbor^[k]) j).val = (j.val + k * (n - 1)) % n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  induction k generalizing j with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, leftNeighbor_def]
    simp only [Nat.mod_add_mod]; congr 1
    have : k + 1 = 1 + k := by omega
    rw [this, Nat.add_mul, one_mul]; omega

private lemma leftNeighbor_iterate_rightNeighbor_iterate {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    (leftNeighbor^[k]) ((rightNeighbor^[k]) j) = j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply rightNeighbor, Function.iterate_succ_apply' leftNeighbor,
      ih, leftNeighbor_rightNeighbor]

private lemma rightNeighbor_iterate_leftNeighbor_iterate {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    (rightNeighbor^[k]) ((leftNeighbor^[k]) j) = j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply leftNeighbor, Function.iterate_succ_apply' rightNeighbor,
      ih, rightNeighbor_leftNeighbor]

private lemma rightNeighbor_iterate_self {n : ℕ} [NeZero n] (x : Fin n) :
    (rightNeighbor^[n]) x = x := by
  ext; rw [rightNeighbor_iterate_val]; simp [Nat.mod_eq_of_lt x.isLt]

private lemma leftNeighbor_iterate_diff {n : ℕ} [NeZero n] (j i : Fin n) :
    (leftNeighbor^[(j.val + n - i.val) % n]) j = i := by
  ext; rw [leftNeighbor_iterate_val]
  have hmod : (j.val + (j.val + n - i.val) % n * (n - 1)) % n =
      (j.val + (j.val + n - i.val) * (n - 1)) % n := by simp [Nat.add_mod, Nat.mul_mod]
  rw [hmod]
  have h1 : (j.val + (j.val + n - i.val) * (n - 1)) % n =
      (j.val + (j.val + n - i.val) * n - (j.val + n - i.val)) % n := by
    congr 1
    have : j.val + n - i.val ≤ (j.val + n - i.val) * n :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne n))
    rw [Nat.mul_sub, mul_one]; omega
  rw [h1]
  have h2 : j.val + (j.val + n - i.val) * n - (j.val + n - i.val) =
      i.val + (j.val + n - i.val - 1) * n := by
    have := i.isLt; have := j.isLt
    let k := j.val + n - i.val
    have hkn : k * n = (k - 1) * n + n := by
      calc k * n = ((k - 1) + 1) * n := by rw [Nat.sub_add_cancel (by omega)]
        _ = (k - 1) * n + n := by rw [Nat.add_mul, one_mul]
    change j.val + k * n - k = i.val + (k - 1) * n; rw [hkn]; omega
  rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

private lemma leftNeighbor_rightNeighbor_comm {n : ℕ} [NeZero n] (q m : ℕ) (j₀ : Fin n) :
    (leftNeighbor^[q]) ((rightNeighbor^[m]) j₀) =
      (rightNeighbor^[m]) ((leftNeighbor^[q]) j₀) := by
  calc (leftNeighbor^[q]) ((rightNeighbor^[m]) j₀)
      = (leftNeighbor^[q]) ((rightNeighbor^[m])
          ((rightNeighbor^[q]) ((leftNeighbor^[q]) j₀))) := by
        rw [rightNeighbor_iterate_leftNeighbor_iterate]
    _ = (leftNeighbor^[q]) ((rightNeighbor^[q])
          ((rightNeighbor^[m]) ((leftNeighbor^[q]) j₀))) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
    _ = (rightNeighbor^[m]) ((leftNeighbor^[q]) j₀) :=
        leftNeighbor_iterate_rightNeighbor_iterate q _

/-! ### Balanced Rules and Rules 60 and 90 -/

/-- A local ECA rule `w : Fin 256` is balanced if its binary rule table contains four `true`s and
four `false`s (`ECA.tex:987`). -/
@[expose] def isBalancedRule (w : Fin 256) : Prop :=
  (Finset.univ.filter fun t : Bool × Bool × Bool ↦ wolframRule w t = true).card = 4

lemma isBalancedRule_def (w : Fin 256) :
    isBalancedRule w =
      ((Finset.univ.filter fun t : Bool × Bool × Bool ↦ wolframRule w t = true).card = 4) :=
  rfl

instance instDecidablePredIsBalancedRule : DecidablePred isBalancedRule := fun w ↦ by
  rw [isBalancedRule_def]
  infer_instance

/-- Family `IV_2` (`60, 90, 105, 150, 154`) consists of balanced local rules. -/
theorem balanced_rules_60_90_105_150_154 :
    isBalancedRule 60 ∧ isBalancedRule 90 ∧ isBalancedRule 105 ∧
    isBalancedRule 150 ∧ isBalancedRule 154 := by
  decide

private lemma card_image_mul_ker_eq_pow {n : ℕ} (f : State n → State n)
    (hadd : ∀ u v : State n, f (xorState u v) = xorState (f u) (f v))
    (_h0 : f (constState n false) = constState n false) :
    (Finset.univ.image f).card *
      (Finset.univ.filter fun v : State n ↦ f v = constState n false).card = 2 ^ n := by
  let K := Finset.univ.filter fun v : State n ↦ f v = constState n false
  have hfib : ∀ y ∈ Finset.univ.image f,
      (Finset.univ.filter fun u : State n ↦ f u = y).card = K.card := by
    intro y hy; rw [Finset.mem_image] at hy; obtain ⟨u₀, _, rfl⟩ := hy
    refine Finset.card_bij (fun v _ ↦ xorState u₀ v) ?_ ?_ ?_
    · intro v hv; simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hadd, hv]; ext j; simp [xorState, constState]
    · intro v₁ _ v₂ _ heq; ext j; have hj := congrFun heq j; simp only [xorState] at hj
      have hbool : ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b = c := by decide
      exact hbool _ _ _ hj
    · intro u hu; have hu' : f u = constState n false := (Finset.mem_filter.mp hu).2
      refine ⟨xorState u₀ u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hadd, hu']
        ext j; simp [xorState, constState]
      · ext j; change (u₀ j ^^ (u₀ j ^^ u j)) = u j; cases u₀ j <;> cases u j <;> rfl
  have htot : (Finset.univ : Finset (State n)).card =
      ∑ y ∈ Finset.univ.image f, (Finset.univ.filter fun u : State n ↦ f u = y).card :=
    Finset.card_eq_sum_card_fiberwise fun u _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ u)
  rw [Finset.card_univ, card_state, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul] at htot
  exact htot.symm

private lemma two_pow_factorization_decomp {n : ℕ} (hn : 4 ≤ n) :
    let q := 2 ^ n.factorization 2
    let m := n / q
    q * m = n ∧ Odd m ∧ 0 < q ∧ 0 < m := by
  intro q m
  have hqm : q * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)
  have hq_pos : 0 < q := Nat.two_pow_pos _
  have hm_pos : 0 < m := by by_contra hm0; push Not at hm0; interval_cases m; simp at hqm; omega
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd]; rintro ⟨r, hr⟩
    have hdvd2 : 2 ^ (n.factorization 2 + 1) ∣ n := by
      refine ⟨r, ?_⟩
      calc n = q * m := hqm.symm
        _ = 2 ^ n.factorization 2 * (r + r) := by rw [hr]
        _ = 2 ^ (n.factorization 2 + 1) * r := by rw [pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hdvd2
    omega
  exact ⟨hqm, hm_odd, hq_pos, hm_pos⟩

private lemma card_periodic_ker_eq_two_pow {n q m : ℕ} [NeZero n] (hqm : q * m = n)
    (hq_pos : 0 < q) :
    (Finset.univ.filter fun u : State n ↦ ∀ j : Fin n, u ((rightNeighbor^[q]) j) = u j).card =
      2 ^ q := by
  have hm_pos : 1 ≤ m := by
    by_contra hm0; push Not at hm0; interval_cases m; simp at hqm; exact NeZero.ne n hqm.symm
  let K := Finset.univ.filter fun u : State n ↦ ∀ j : Fin n, u ((rightNeighbor^[q]) j) = u j
  have hper_mul : ∀ (u : State n), (∀ j : Fin n, u ((rightNeighbor^[q]) j) = u j) →
      ∀ (r : ℕ) (j : Fin n), u ((rightNeighbor^[q * r]) j) = u j := by
    intro u hu r; induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro j; have : q * (r + 1) = q + q * r := by ring
      rw [this, Function.iterate_add_apply, hu, ih]
  have hbij : K.card = (Finset.univ : Finset (Fin q → Bool)).card := by
    refine Finset.card_bij (fun u _ (r : Fin q) ↦ u ⟨r.val, by have := r.isLt; nlinarith⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂; ext j
      let r : Fin q := ⟨j.val % q, Nat.mod_lt j.val hq_pos⟩
      have hidx : (rightNeighbor^[q * (j.val / q)]) ⟨r.val, by have := r.isLt; nlinarith⟩ = j := by
        ext; rw [rightNeighbor_iterate_val]
        rw [Nat.mod_add_div j.val q, Nat.mod_eq_of_lt j.isLt]
      rw [← hidx, hper_mul u₁ hu₁, hper_mul u₂ hu₂]; exact congrFun heq r
    · intro f _
      refine ⟨fun j ↦ f ⟨j.val % q, Nat.mod_lt j.val hq_pos⟩, ?_, ?_⟩
      · simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]; intro j
        congr 1; ext; rw [rightNeighbor_iterate_val]
        calc (j.val + q) % n % q = (j.val + q) % (q * m) % q := by rw [hqm]
          _ = (j.val + q) % q := Nat.mod_mod_of_dvd _ (dvd_mul_right q m)
          _ = j.val % q := Nat.add_mod_right _ _
      · ext r; simp [Nat.mod_eq_of_lt r.isLt]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private def xorCoset (n q : ℕ) [NeZero n] (u : State n) (j₀ : Fin n) : ℕ → Bool
  | 0 => false
  | m + 1 => xorCoset n q u j₀ m ^^ u ((rightNeighbor^[q * m]) j₀)

private lemma xorCoset_const_true (n q : ℕ) [NeZero n] (j₀ : Fin n) (m : ℕ) :
    xorCoset n q (constState n true) j₀ m = decide (Odd m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [xorCoset, constState, ih, Nat.odd_add_one]
    cases hm : decide (Odd m) <;> simp_all

private lemma xorCoset_telescope_left {n q m : ℕ} [NeZero n] (hqm : q * m = n)
    (u : State n) (j₀ : Fin n) :
    xorCoset n q (fun j ↦ u j ^^ u ((leftNeighbor^[q]) j)) j₀ m = false := by
  have hwalk : ∀ r : ℕ, xorCoset n q (fun j ↦ u j ^^ u ((leftNeighbor^[q]) j)) j₀ r =
      (u ((rightNeighbor^[q * r]) ((leftNeighbor^[q]) j₀)) ^^ u ((leftNeighbor^[q]) j₀)) := by
    intro r; induction r with
    | zero => simp [xorCoset]
    | succ r ih =>
      simp only [xorCoset, ih]
      have hidx2 : (rightNeighbor^[q * (r + 1)]) ((leftNeighbor^[q]) j₀) =
          (rightNeighbor^[q * r]) j₀ := by
        have : q * (r + 1) = q * r + q := by ring
        rw [this, Function.iterate_add_apply, rightNeighbor_iterate_leftNeighbor_iterate]
      rw [leftNeighbor_rightNeighbor_comm, hidx2]
      cases u ((rightNeighbor^[q * r]) ((leftNeighbor^[q]) j₀)) <;>
        cases u ((leftNeighbor^[q]) j₀) <;> cases u ((rightNeighbor^[q * r]) j₀) <;> rfl
  rw [hwalk m]
  have hcyc : (rightNeighbor^[q * m]) ((leftNeighbor^[q]) j₀) = (leftNeighbor^[q]) j₀ := by
    rw [hqm, rightNeighbor_iterate_self]
  rw [hcyc, Bool.xor_self]

private lemma xorCoset_telescope_two {n q m : ℕ} [NeZero n] (hqm : q * m = n)
    (u : State n) (j₀ : Fin n) :
    xorCoset n q (fun j ↦ u ((leftNeighbor^[q]) j) ^^ u ((rightNeighbor^[q]) j)) j₀ m =
      false := by
  have hwalk : ∀ r : ℕ,
      xorCoset n q (fun j ↦ u ((leftNeighbor^[q]) j) ^^ u ((rightNeighbor^[q]) j)) j₀ r =
      (u ((rightNeighbor^[q * r]) ((leftNeighbor^[q]) j₀)) ^^ u ((leftNeighbor^[q]) j₀) ^^
        u ((rightNeighbor^[q * r]) j₀) ^^ u j₀) := by
    intro r; induction r with
    | zero =>
      simp only [xorCoset, mul_zero, Function.iterate_zero_apply]
      cases u ((leftNeighbor^[q]) j₀) <;> cases u j₀ <;> rfl
    | succ r ih =>
      simp only [xorCoset, ih]
      have hidx2 : (rightNeighbor^[q * (r + 1)]) ((leftNeighbor^[q]) j₀) =
          (rightNeighbor^[q * r]) j₀ := by
        have : q * (r + 1) = q * r + q := by ring
        rw [this, Function.iterate_add_apply, rightNeighbor_iterate_leftNeighbor_iterate]
      have hidx3 : (rightNeighbor^[q]) ((rightNeighbor^[q * r]) j₀) =
          (rightNeighbor^[q * (r + 1)]) j₀ := by
        have : q * (r + 1) = q + q * r := by ring
        rw [this, Function.iterate_add_apply]
      rw [leftNeighbor_rightNeighbor_comm, hidx2, hidx3]
      cases u ((rightNeighbor^[q * r]) ((leftNeighbor^[q]) j₀)) <;>
        cases u ((leftNeighbor^[q]) j₀) <;> cases u ((rightNeighbor^[q * r]) j₀) <;>
        cases u j₀ <;> cases u ((rightNeighbor^[q * (r + 1)]) j₀) <;> rfl
  rw [hwalk m, hqm, rightNeighbor_iterate_self, rightNeighbor_iterate_self]
  cases u ((leftNeighbor^[q]) j₀) <;> cases u j₀ <;> rfl

private lemma periodicPts_eq_range_of_ker_inter {n q : ℕ} (T : State n → State n)
    (hadd : ∀ u v : State n, T (xorState u v) = xorState (T u) (T v))
    (hker : ∀ u : State n, T ((T^[q]) u) = constState n false → (T^[q]) u = constState n false) :
    Function.periodicPts T = Set.range (T^[q]) := by
  ext u; constructor
  · rintro ⟨d, hd_pos, hd_per⟩
    refine ⟨(T^[q * d - q]) u, ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_mul_of_pos_right q hd_pos)]
    exact hd_per.const_mul q
  · rintro ⟨v, rfl⟩
    let W := Set.range (T^[q])
    let TW : W → W := fun x ↦ ⟨T x.1, let ⟨w, hw⟩ := x.2; ⟨T w, by
      rw [← hw, ← Function.iterate_succ_apply' T, Function.iterate_succ_apply T]⟩⟩
    have hTW_inj : Function.Injective TW := by
      rintro ⟨_, ⟨u₁, rfl⟩⟩ ⟨_, ⟨u₂, rfl⟩⟩ heq
      have hval : T ((T^[q]) u₁) = T ((T^[q]) u₂) := congrArg Subtype.val heq
      have hzero : T ((T^[q]) (xorState u₁ u₂)) = constState n false := by
        rw [iterate_xorState T hadd, hadd, hval]; ext j; simp [xorState, constState]
      have hq0 := hker (xorState u₁ u₂) hzero; rw [iterate_xorState T hadd] at hq0
      apply Subtype.ext; ext j; have hj := congrFun hq0 j; simp only [xorState, constState] at hj
      cases ha : ((T^[q]) u₁) j <;> cases hb : ((T^[q]) u₂) j <;> simp_all
    obtain ⟨m, hm_pos, hm_per⟩ := hTW_inj.mem_periodicPts ⟨(T^[q]) v, ⟨v, rfl⟩⟩
    have hTW_iter : ∀ (k : ℕ) (x : W), ((TW^[k]) x).1 = (T^[k]) x.1 := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro x; simp [Function.iterate_succ_apply', TW, ih]
    refine ⟨m, hm_pos, ?_⟩
    simpa [IsPeriodicPt, IsFixedPt, hTW_iter] using congrArg Subtype.val hm_per

private lemma card_periodicPts_of_ker_two_pow {n : ℕ} [NeZero n] (hn : 4 ≤ n) (R : LocalRule)
    (hadd : ∀ u v : State n,
      globalRule R (xorState u v) = xorState (globalRule R u) (globalRule R v))
    (h0 : globalRule R (constState n false) = constState n false)
    (hker_inter : ∀ u : State n,
      globalRule R (((globalRule R)^[2 ^ n.factorization 2]) u) = constState n false →
        ((globalRule R)^[2 ^ n.factorization 2]) u = constState n false)
    (hker_card : (Finset.univ.filter fun u : State n ↦
      ((globalRule R)^[2 ^ n.factorization 2]) u = constState n false).card =
        2 ^ (2 ^ n.factorization 2)) :
    @Fintype.card {u : State n // u ∈ Function.periodicPts (globalRule R)}
      (by classical infer_instance) = 2 ^ (n - 2 ^ n.factorization 2) := by
  classical
  let T := globalRule R (n := n); let q := 2 ^ n.factorization 2
  have hper_eq := periodicPts_eq_range_of_ker_inter T hadd hker_inter
  have hmul := card_image_mul_ker_eq_pow (T^[q]) (iterate_xorState T hadd q)
    (iterate_constState_false T h0 q)
  rw [hker_card] at hmul
  have hpow_eq : 2 ^ (n - q) * 2 ^ q = 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2))]
  have himg_card : (Finset.univ.image (T^[q])).card = 2 ^ (n - q) :=
    Nat.eq_of_mul_eq_mul_right (by positivity) (hmul.trans hpow_eq.symm)
  rw [Fintype.card_subtype]
  have hfilt_eq : (Finset.univ.filter fun u : State n ↦ u ∈ Function.periodicPts T) =
      Finset.univ.image (T^[q]) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [hper_eq]; rfl
  rw [hfilt_eq, himg_card]

private lemma zeroEigenvalueRatio_of_card_periodicPts {n : ℕ} (hn : 4 ≤ n) (R : LocalRule)
    (hper : have : NeZero n := ⟨by omega⟩
      @Fintype.card {u : State n // u ∈ Function.periodicPts (globalRule R)}
        (by classical infer_instance) = 2 ^ (n - 2 ^ n.factorization 2)) :
    have : NeZero n := ⟨by omega⟩
    zeroEigenvalueRatio R (n := n) = 1 - (2 : ℝ)⁻¹ ^ (2 ^ n.factorization 2) := by
  dsimp only
  classical
  have : NeZero n := ⟨by omega⟩
  rw [zeroEigenvalueRatio_def]; dsimp only at hper; rw [Fintype.card_subtype] at hper
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (State n)))
    (fun u ↦ u ∈ Function.periodicPts (globalRule R))
  rw [Finset.card_univ, card_state] at hpart
  have hnonper : (@Finset.filter (State n) (fun u ↦ u ∉ Function.periodicPts (globalRule R))
      (Classical.decPred _) Finset.univ).card = 2 ^ n - 2 ^ (n - 2 ^ n.factorization 2) := by
    have h1 : (Finset.univ.filter fun u : State n ↦
        u ∈ Function.periodicPts (globalRule R)).card = 2 ^ (n - 2 ^ n.factorization 2) := by
      convert hper
    have h2 : (@Finset.filter (State n) (fun u ↦ u ∉ Function.periodicPts (globalRule R))
        (Classical.decPred _) Finset.univ).card =
        (Finset.univ.filter fun u : State n ↦ u ∉ Function.periodicPts (globalRule R)).card := by
      congr
    omega
  have hq_le : 2 ^ n.factorization 2 ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)
  have hpow_le : 2 ^ (n - 2 ^ n.factorization 2) ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le n _)
  rw [hnonper, Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    sub_div, div_self (pow_ne_zero n (by norm_num))]
  congr 1
  have hsplit : (2 : ℝ) ^ n =
      (2 : ℝ) ^ (n - 2 ^ n.factorization 2) * (2 : ℝ) ^ (2 ^ n.factorization 2) := by
    rw [← pow_add, Nat.sub_add_cancel hq_le]
  have hne : (2 : ℝ) ^ (n - 2 ^ n.factorization 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hsplit, ← mul_one ((2 : ℝ) ^ (n - 2 ^ n.factorization 2)), mul_assoc,
    mul_div_mul_left _ _ hne, one_mul, one_div, inv_pow]

/-- Exact number of periodic states of Rule 60 for all `n ≥ 4`: `2^(n - 2^{v_2(n)})`. -/
theorem card_periodicPts_globalRule_60 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    @Fintype.card {u : State n // u ∈ Function.periodicPts (globalRule (wolframRule 60))}
      (by classical infer_instance) = 2 ^ (n - 2 ^ n.factorization 2) := by
  dsimp only; have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 60) (n := n)
  let k := n.factorization 2; let q := 2 ^ k; let m := n / q
  obtain ⟨hqm, hm_odd, hq_pos, _⟩ := two_pow_factorization_decomp hn
  have hstep : ∀ (u : State n) (j : Fin n), T u j = (u (leftNeighbor j) ^^ u j) := by
    intro u j; simp only [T, globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have hadd : ∀ u v : State n, T (xorState u v) = xorState (T u) (T v) := by
    intro u v; ext j; simp only [hstep, xorState]
    cases u (leftNeighbor j) <;> cases u j <;> cases v (leftNeighbor j) <;> cases v j <;> rfl
  have h0 : T (constState n false) = constState n false := by ext j; simp [hstep, constState]
  have hpow2 : ∀ (r : ℕ) (u : State n) (j : Fin n),
      (T^[2 ^ r]) u j = (u j ^^ u ((leftNeighbor^[2 ^ r]) j)) := by
    intro r; induction r with
    | zero => intro u j; simp [hstep, Bool.xor_comm]
    | succ r ih =>
      intro u j; have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      rw [h2, Function.iterate_add_apply, ih, ih, ih, ← Function.iterate_add_apply]
      cases u j <;> cases u ((leftNeighbor^[2 ^ r]) j) <;>
        cases u ((leftNeighbor^[2 ^ r + 2 ^ r]) j) <;> rfl
  refine card_periodicPts_of_ker_two_pow hn (wolframRule 60) hadd h0 ?_ ?_
  · intro u hT0
    change T ((T^[q]) u) = constState n false at hT0
    have hconst : ∀ j : Fin n, (T^[q]) u j = (T^[q]) u ⟨0, by omega⟩ := by
      intro j
      have hl : ∀ r : ℕ,
          (T^[q]) u ((leftNeighbor^[r]) ⟨0, by omega⟩) = (T^[q]) u ⟨0, by omega⟩ := by
        intro r; induction r with
        | zero => rfl
        | succ r ih =>
          have hj := congrFun hT0 ((leftNeighbor^[r]) ⟨0, by omega⟩)
          rw [hstep, ← Function.iterate_succ_apply' leftNeighbor] at hj
          simp only [constState] at hj; rw [← ih]
          cases a : (T^[q]) u ((leftNeighbor^[r + 1]) ⟨0, by omega⟩) <;>
            cases b : (T^[q]) u ((leftNeighbor^[r]) ⟨0, by omega⟩) <;> simp_all
      rw [← leftNeighbor_iterate_diff ⟨0, by omega⟩ j, hl]
    cases hb : (T^[q]) u ⟨0, by omega⟩
    · ext j; exact (hconst j).trans hb
    · exfalso
      have hTq_eq : (T^[q]) u = constState n true := funext fun j ↦ (hconst j).trans hb
      have hsum1 := xorCoset_const_true n q ⟨0, by omega⟩ m
      have hfn : (T^[q]) u = fun j ↦ u j ^^ u ((leftNeighbor^[q]) j) := funext fun j ↦ hpow2 k u j
      rw [← hTq_eq, hfn, xorCoset_telescope_left hqm] at hsum1
      have hnot_odd : ¬ Odd m := fun ho ↦ by
        rw [decide_eq_true ho] at hsum1; exact absurd hsum1 (by decide)
      exact hnot_odd hm_odd
  · have heq_filt : (Finset.univ.filter fun u : State n ↦ (T^[q]) u = constState n false) =
        (Finset.univ.filter fun u : State n ↦ ∀ j : Fin n, u ((rightNeighbor^[q]) j) = u j) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · intro h j; have hj := congrFun h ((rightNeighbor^[q]) j)
        rw [hpow2 k, leftNeighbor_iterate_rightNeighbor_iterate] at hj; simp only [constState] at hj
        cases ha : u ((rightNeighbor^[q]) j) <;> cases hb : u j <;> simp_all
      · intro h; ext j; rw [show q = 2 ^ k from rfl, hpow2 k]; have hj := h ((leftNeighbor^[q]) j)
        rw [rightNeighbor_iterate_leftNeighbor_iterate] at hj
        simp only [constState, show q = 2 ^ k from rfl] at hj ⊢; rw [hj, Bool.xor_self]
    rw [heq_filt]; exact card_periodic_ker_eq_two_pow hqm hq_pos

/-- Exact zero eigenvalue ratio for Rule 60 for all `n ≥ 4`: `1 - (2 : ℝ)⁻¹ ^ (2 ^ v_2(n))`. -/
theorem zeroEigenvalueRatio_60 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    zeroEigenvalueRatio (wolframRule 60) (n := n) = 1 - (2 : ℝ)⁻¹ ^ (2 ^ n.factorization 2) :=
  zeroEigenvalueRatio_of_card_periodicPts hn (wolframRule 60) (card_periodicPts_globalRule_60 hn)

/-- Rule 60 does not lead to a unitary Koopman operator for any `n ≥ 4`. -/
theorem not_unitary_koopmanRealization_60 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    koopmanRealization (wolframRule 60) (n := n) ∉
      unitary (KoopmanSpace n →L[ℂ] KoopmanSpace n) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  rw [unitary_koopmanRealization_iff_bijective, (bijective_iff_zeroEigenvalueRatio_eq_zero _).1,
    zeroEigenvalueRatio_60 hn, sub_eq_zero]
  have hle : (2 : ℝ)⁻¹ ^ (2 ^ n.factorization 2) ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.one_le_two_pow)
  linarith

/-- Exact number of periodic states of Rule 90 for all `n ≥ 4`: `2^(n - 2^{v_2(n)})`. -/
theorem card_periodicPts_globalRule_90 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    @Fintype.card {u : State n // u ∈ Function.periodicPts (globalRule (wolframRule 90))}
      (by classical infer_instance) = 2 ^ (n - 2 ^ n.factorization 2) := by
  dsimp only; have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 90) (n := n)
  let k := n.factorization 2; let q := 2 ^ k; let m := n / q
  obtain ⟨hqm, hm_odd, hq_pos, _⟩ := two_pow_factorization_decomp hn
  have hstep : ∀ (u : State n) (j : Fin n),
      T u j = (u (leftNeighbor j) ^^ u (rightNeighbor j)) := by
    intro u j; simp only [T, globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have hadd : ∀ u v : State n, T (xorState u v) = xorState (T u) (T v) := by
    intro u v; ext j; simp only [hstep, xorState]
    cases u (leftNeighbor j) <;> cases u (rightNeighbor j) <;>
      cases v (leftNeighbor j) <;> cases v (rightNeighbor j) <;> rfl
  have h0 : T (constState n false) = constState n false := by ext j; simp [hstep, constState]
  have hpow2 : ∀ (r : ℕ) (u : State n) (j : Fin n),
      (T^[2 ^ r]) u j = (u ((leftNeighbor^[2 ^ r]) j) ^^ u ((rightNeighbor^[2 ^ r]) j)) := by
    intro r; induction r with
    | zero => intro u j; simp [hstep]
    | succ r ih =>
      intro u j; have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      rw [h2, Function.iterate_add_apply, ih, ih, ih, ← Function.iterate_add_apply,
        ← Function.iterate_add_apply, rightNeighbor_iterate_leftNeighbor_iterate,
        leftNeighbor_iterate_rightNeighbor_iterate]
      cases u ((leftNeighbor^[2 ^ r + 2 ^ r]) j) <;> cases u j <;>
        cases u ((rightNeighbor^[2 ^ r + 2 ^ r]) j) <;> rfl
  refine card_periodicPts_of_ker_two_pow hn (wolframRule 90) hadd h0 ?_ ?_
  · intro u hT0
    change T ((T^[q]) u) = constState n false at hT0
    have hstep2 : ∀ j : Fin n, (T^[q]) u ((rightNeighbor^[2]) j) = (T^[q]) u j := by
      intro j; have hj := congrFun hT0 (rightNeighbor j)
      rw [hstep, leftNeighbor_rightNeighbor] at hj
      simp only [constState, Function.iterate_succ_apply', Function.iterate_zero_apply] at hj ⊢
      cases a : (T^[q]) u (rightNeighbor (rightNeighbor j)) <;> cases b : (T^[q]) u j <;>
        simp_all
    have hstep2r : ∀ (r : ℕ) (j : Fin n), (T^[q]) u ((rightNeighbor^[2 * r]) j) = (T^[q]) u j := by
      intro r; induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro j; have : 2 * (r + 1) = 2 + 2 * r := by omega
        rw [this, Function.iterate_add_apply, hstep2, ih]
    have hfn : (T^[q]) u = fun j ↦ u ((leftNeighbor^[q]) j) ^^ u ((rightNeighbor^[q]) j) :=
      funext fun j ↦ hpow2 k u j
    by_cases hev : Even n
    · have hk_pos : 1 ≤ k :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp
          (even_iff_two_dvd.mp hev)
      have hq_even : Even q := even_iff_two_dvd.mpr (pow_dvd_pow 2 hk_pos)
      let j0 : Fin n := ⟨0, by omega⟩; let j1 : Fin n := ⟨1, by omega⟩
      have hpar_eq : ∀ j : Fin n, (T^[q]) u j =
          if Even j.val then (T^[q]) u j0 else (T^[q]) u j1 := by
        intro j; split_ifs with hje
        · obtain ⟨r, hr⟩ := hje
          have hidx : (rightNeighbor^[2 * r]) j0 = j := by
            ext; rw [rightNeighbor_iterate_val]
            simp only [j0, zero_add]; rw [two_mul, ← hr, Nat.mod_eq_of_lt j.isLt]
          rw [← hidx, hstep2r]
        · rw [Nat.not_even_iff_odd] at hje; obtain ⟨r, hr⟩ := hje
          have hidx : (rightNeighbor^[2 * r]) j1 = j := by
            ext; rw [rightNeighbor_iterate_val]
            simp only [j1]; rw [show 1 + 2 * r = 2 * r + 1 from by omega, ← hr,
              Nat.mod_eq_of_lt j.isLt]
          rw [← hidx, hstep2r]
      have hcoset_kill : ∀ (jstar : Fin n),
          (∀ r : ℕ, (Even (((rightNeighbor^[q * r]) jstar).val) ↔ Even jstar.val)) →
          (T^[q]) u jstar = false := by
        intro jstar hpar_r; cases hb : (T^[q]) u jstar
        · rfl
        · exfalso
          have hgen : ∀ r : ℕ, xorCoset n q ((T^[q]) u) jstar r =
              xorCoset n q (constState n true) jstar r := by
            intro r; induction r with
            | zero => rfl
            | succ r ih =>
              simp only [xorCoset, ih, constState]; congr 1
              rw [hpar_eq]; have hb' := hb; rw [hpar_eq] at hb'
              by_cases hje0 : Even jstar.val
              · simp only [(hpar_r r).mpr hje0, ↓reduceIte]
                simp only [hje0, ↓reduceIte] at hb'; exact hb'
              · have hr_od : ¬ Even (((rightNeighbor^[q * r]) jstar).val) :=
                  fun h ↦ hje0 ((hpar_r r).mp h)
                simp only [hr_od, ↓reduceIte]
                simp only [hje0, ↓reduceIte] at hb'; exact hb'
          have hcoset := hgen m
          rw [xorCoset_const_true, hfn, xorCoset_telescope_two hqm] at hcoset
          have hnot_odd : ¬ Odd m := fun ho ↦ by
            rw [decide_eq_true ho] at hcoset; exact absurd hcoset (by decide)
          exact hnot_odd hm_odd
      have hb0 := hcoset_kill j0 fun r ↦ by
        rw [rightNeighbor_iterate_val]; simp only [j0, zero_add]
        refine iff_of_true (even_iff_two_dvd.mpr ?_) Even.zero
        exact (Nat.dvd_mod_iff (even_iff_two_dvd.mp hev)).mpr
          (dvd_mul_of_dvd_left (even_iff_two_dvd.mp hq_even) r)
      have hb1 := hcoset_kill j1 fun r ↦ by
        rw [rightNeighbor_iterate_val]; simp only [j1]
        obtain ⟨a, ha⟩ := hq_even; obtain ⟨b, hb_n⟩ := hev
        have hdiv := Nat.div_add_mod (1 + q * r) n
        have hev_lhs : Even (n * ((1 + q * r) / n)) :=
          ⟨b * ((1 + q * r) / n), by rw [hb_n]; ring⟩
        have hodd_rhs : Odd (1 + q * r) := ⟨a * r, by rw [ha]; ring⟩
        have hodd_mod : Odd ((1 + q * r) % n) := by
          rw [← Nat.not_even_iff_odd]; intro hev_mod
          exact (Nat.not_even_iff_odd.mpr hodd_rhs) (by rw [← hdiv]; exact hev_lhs.add hev_mod)
        exact iff_of_false (Nat.not_even_iff_odd.mpr hodd_mod) (by decide)
      ext j; rw [hpar_eq]; split_ifs <;> simp only [hb0, hb1, constState]
    · rw [Nat.not_even_iff_odd] at hev; obtain ⟨s, hs⟩ := hev
      have hconst : ∀ j : Fin n, (T^[q]) u j = (T^[q]) u ⟨0, by omega⟩ := by
        intro j; let r := (j.val * (s + 1)) % n
        have hidx : (rightNeighbor^[2 * r]) ⟨0, by omega⟩ = j := by
          ext; rw [rightNeighbor_iterate_val, zero_add]
          have h2s : (2 * (s + 1)) % n = 1 := by
            have : 2 * (s + 1) = 1 + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          calc (2 * r) % n
              = (2 % n * (r % n)) % n := Nat.mul_mod _ _ _
            _ = (2 * (j.val * (s + 1))) % n := by simp only [r, Nat.mod_mod, ← Nat.mul_mod]
            _ = (j.val * (2 * (s + 1))) % n := by ring_nf
            _ = ((j.val % n) * ((2 * (s + 1)) % n)) % n := Nat.mul_mod _ _ _
            _ = j.val := by rw [h2s, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
        rw [← hidx, hstep2r]
      cases hb : (T^[q]) u ⟨0, by omega⟩
      · ext j; exact (hconst j).trans hb
      · exfalso
        have hTq_eq : (T^[q]) u = constState n true := funext fun j ↦ (hconst j).trans hb
        have hsum1 := xorCoset_const_true n q ⟨0, by omega⟩ m
        rw [← hTq_eq, hfn, xorCoset_telescope_two hqm] at hsum1
        have hnot_odd : ¬ Odd m := fun ho ↦ by
          rw [decide_eq_true ho] at hsum1; exact absurd hsum1 (by decide)
        exact hnot_odd hm_odd
  · have heq_filt : (Finset.univ.filter fun u : State n ↦ (T^[q]) u = constState n false) =
        (Finset.univ.filter fun u : State n ↦ ∀ j : Fin n, u ((rightNeighbor^[q]) j) = u j) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · intro h
        have h2q : ∀ j : Fin n, u ((rightNeighbor^[2 * q]) j) = u j := by
          intro j; have hj := congrFun h ((rightNeighbor^[q]) j)
          change (T^[2 ^ k]) u ((rightNeighbor^[2 ^ k]) j) = constState n false _ at hj
          rw [hpow2 k, leftNeighbor_iterate_rightNeighbor_iterate,
            ← Function.iterate_add_apply, ← two_mul] at hj
          simp only [constState] at hj
          change (u j ^^ u ((rightNeighbor^[2 * q]) j)) = false at hj
          cases ha : u j <;> cases hb : u ((rightNeighbor^[2 * q]) j) <;> simp_all
        have h2qr : ∀ (r : ℕ) (j : Fin n), u ((rightNeighbor^[2 * q * r]) j) = u j := by
          intro r; induction r with
          | zero => intro _; rfl
          | succ r ih =>
            intro j; have : 2 * q * (r + 1) = 2 * q + 2 * q * r := by ring
            rw [this, Function.iterate_add_apply, h2q, ih]
        intro j; obtain ⟨s, hs⟩ := hm_odd
        have hidx : (rightNeighbor^[2 * q * (s + 1)]) j = (rightNeighbor^[q]) j := by
          ext; rw [rightNeighbor_iterate_val, rightNeighbor_iterate_val]
          have hmul_eq : 2 * q * (s + 1) = q + n := by
            have : q * (2 * s + 1) = n := by rw [← hs]; exact hqm
            linarith
          rw [hmul_eq, ← Nat.add_assoc, Nat.add_mod_right]
        rw [← hidx, h2qr]
      · intro h; ext j; change (T^[2 ^ k]) u j = constState n false j; rw [hpow2 k]
        have hj1 := h ((leftNeighbor^[q]) j)
        rw [rightNeighbor_iterate_leftNeighbor_iterate] at hj1
        simp only [constState, show q = 2 ^ k from rfl] at hj1 ⊢; rw [← hj1, h j, Bool.xor_self]
    rw [heq_filt]; exact card_periodic_ker_eq_two_pow hqm hq_pos

/-- Exact zero eigenvalue ratio for Rule 90 for all `n ≥ 4`: `1 - (2 : ℝ)⁻¹ ^ (2 ^ v_2(n))`. -/
theorem zeroEigenvalueRatio_90 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    zeroEigenvalueRatio (wolframRule 90) (n := n) = 1 - (2 : ℝ)⁻¹ ^ (2 ^ n.factorization 2) :=
  zeroEigenvalueRatio_of_card_periodicPts hn (wolframRule 90) (card_periodicPts_globalRule_90 hn)

/-- Rule 90 does not lead to a unitary Koopman operator for any `n ≥ 4`. -/
theorem not_unitary_koopmanRealization_90 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    koopmanRealization (wolframRule 90) (n := n) ∉
      unitary (KoopmanSpace n →L[ℂ] KoopmanSpace n) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  rw [unitary_koopmanRealization_iff_bijective, (bijective_iff_zeroEigenvalueRatio_eq_zero _).1,
    zeroEigenvalueRatio_90 hn, sub_eq_zero]
  have hle : (2 : ℝ)⁻¹ ^ (2 ^ n.factorization 2) ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.one_le_two_pow)
  linarith

/-- Exact zero eigenvalue ratios for Rules 60 and 90 across `n ∈ {13, ..., 24}` (`ECA.tex:991-993`):
`1/2` for odd `n`, `3/4` for `n ∈ {14, 18, 22}`, and strictly greater than `93/100` for
`n ∈ {16, 20, 24}`. -/
theorem zeroEigenvalueRatio_60_90_range_13_24 :
    (∀ (n : ℕ) (hn : n ∈ ({13, 15, 17, 19, 21, 23} : Finset ℕ)),
      have : NeZero n := ⟨by fin_cases hn <;> decide⟩
      zeroEigenvalueRatio (wolframRule 60) (n := n) = 1 / 2 ∧
        zeroEigenvalueRatio (wolframRule 90) (n := n) = 1 / 2) ∧
    (∀ (n : ℕ) (hn : n ∈ ({14, 18, 22} : Finset ℕ)),
      have : NeZero n := ⟨by fin_cases hn <;> decide⟩
      zeroEigenvalueRatio (wolframRule 60) (n := n) = 3 / 4 ∧
        zeroEigenvalueRatio (wolframRule 90) (n := n) = 3 / 4) ∧
    (∀ (n : ℕ) (hn : n ∈ ({16, 20, 24} : Finset ℕ)),
      have : NeZero n := ⟨by fin_cases hn <;> decide⟩
      (93 : ℝ) / 100 < zeroEigenvalueRatio (wolframRule 60) (n := n) ∧
        (93 : ℝ) / 100 < zeroEigenvalueRatio (wolframRule 90) (n := n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    dsimp only
    have hn_ge : 4 ≤ n := by fin_cases hn <;> decide
    have hfac : n.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by fin_cases hn <;> decide)
    rw [zeroEigenvalueRatio_60 hn_ge, zeroEigenvalueRatio_90 hn_ge, hfac]; norm_num
  · intro n hn
    dsimp only
    have hn_ge : 4 ≤ n := by fin_cases hn <;> decide
    have hfac : n.factorization 2 = 1 := by
      have hdvd2 : 2 ^ 1 ∣ n := by fin_cases hn <;> decide
      have hndvd4 : ¬ 2 ^ 2 ∣ n := by fin_cases hn <;> decide
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hdvd2
      have hlt : ¬ 2 ≤ n.factorization 2 := fun h ↦
        hndvd4 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
      omega
    rw [zeroEigenvalueRatio_60 hn_ge, zeroEigenvalueRatio_90 hn_ge, hfac]; norm_num
  · intro n hn
    dsimp only
    have hn_ge : 4 ≤ n := by fin_cases hn <;> decide
    have hle : 2 ≤ n.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp
        (by fin_cases hn <;> decide)
    have hpow4 : 4 ≤ 2 ^ n.factorization 2 := by
      have : 2 ^ 2 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by omega) hle
      simpa using this
    have hsmall : (2 : ℝ)⁻¹ ^ (2 ^ n.factorization 2) ≤ (2 : ℝ)⁻¹ ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow4
    rw [zeroEigenvalueRatio_60 hn_ge, zeroEigenvalueRatio_90 hn_ge]
    constructor <;> linarith [show (2 : ℝ)⁻¹ ^ 4 = 1 / 16 by norm_num]

end Papers.arxiv_2610_10967
