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
public import Papers.arxiv_2610_10967.Basic
public import Papers.arxiv_2610_10967.KoopmanOperator
public import Papers.arxiv_2610_10967.KoopmanSpectrum
public import Papers.arxiv_2610_10967.TransitionNetwork
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unitarity, Bijectivity, and Zero Eigenvalue Ratio

Formalizes Section 4.2 (`\label{sec_unitary}`, `\eqref{eq_ratio}`) of Zhu and Richard
(`arXiv:2610.10967`):
1. The zero eigenvalue ratio `# {0 ∈ σ(K_{R_n})} / 2^n` and its equivalence with bijectivity of
   `R_n`, unitarity of `K_{R_n}`, and absence of Garden of Eden and transient states.
2. Exact bijectivity and Koopman unitarity for Rules `204, 51, 170, 15` (all `n ≥ 4`), exact
   `¬ 3 ∣ n` characterization for Rules `150, 105`, and bijectivity/unitarity for Rules `154, 45`
   (`Odd n`).

## Main declarations

- `Papers.«arxiv-2610.10967».zeroEigenvalueRatio`,
  `Papers.«arxiv-2610.10967».zeroEigenvalueRatio_eq_rootMultiplicity_zero_div`,
  `Papers.«arxiv-2610.10967».bijective_iff_zeroEigenvalueRatio_eq_zero`: Zero eigenvalue ratio
  and equivalence with bijectivity / absence of Garden of Eden and transient states.
- `Papers.«arxiv-2610.10967».bijective_globalRule_204`,
  `Papers.«arxiv-2610.10967».bijective_globalRule_51`,
  `Papers.«arxiv-2610.10967».bijective_globalRule_170`,
  `Papers.«arxiv-2610.10967».bijective_globalRule_15`: Unconditional unitarity rules.
- `Papers.«arxiv-2610.10967».bijective_globalRule_150_iff_not_three_dvd`,
  `Papers.«arxiv-2610.10967».bijective_globalRule_105_iff_not_three_dvd`: Exact `¬ 3 ∣ n`
  unitarity characterization for Rules `150` and `105`.
- `Papers.«arxiv-2610.10967».bijective_globalRule_154_of_odd`,
  `Papers.«arxiv-2610.10967».bijective_globalRule_154_iff_odd`,
  `Papers.«arxiv-2610.10967».bijective_globalRule_45_of_odd`,
  `Papers.«arxiv-2610.10967».bijective_globalRule_45_iff_odd`: Exact odd-size unitarity
  characterization for Rules `154` and `45`.

## Source correspondence

- `ECA.tex`, Section 4.2 (`\label{sec_unitary}`, `\eqref{eq_ratio}`).
-/

public section

namespace Papers.arxiv_2610_10967

open Function Dynamics

private def constState (n : ℕ) (b : Bool) : State n := fun _ ↦ b

private lemma iterate_not_odd (r : ℕ) (b : Bool) : Nat.iterate (! ·) (2 * r + 1) b = !b := by
  induction r with
  | zero => simp
  | succ r ih =>
    have : 2 * (r + 1) + 1 = 2 + (2 * r + 1) := by omega
    rw [this, Function.iterate_add_apply, ih]; simp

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

private lemma rightNeighbor_iterate_self {n : ℕ} [NeZero n] (x : Fin n) :
    (rightNeighbor^[n]) x = x := by
  ext; rw [rightNeighbor_iterate_val]; simp [Nat.mod_eq_of_lt x.isLt]

private lemma leftNeighbor_iterate_self {n : ℕ} [NeZero n] (x : Fin n) :
    (leftNeighbor^[n]) x = x := by
  ext; rw [leftNeighbor_iterate_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]

private lemma rightNeighbor_iterate_diff {n : ℕ} [NeZero n] (j i : Fin n) :
    (rightNeighbor^[(i.val + n - j.val) % n]) j = i := by
  ext; rw [rightNeighbor_iterate_val]; simp only [Nat.add_mod_mod]
  have : j.val + (i.val + n - j.val) = i.val + n := by have := j.isLt; omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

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

/-! ### Zero Eigenvalue Ratio and Unitarity Equivalence -/

/-- Zero eigenvalue ratio (`\eqref{eq_ratio}`): fraction of non-periodic states in `State n`,
which equals the algebraic multiplicity of `0` in `σ(K_{R_n})` divided by `2^n`. -/
@[expose] noncomputable def zeroEigenvalueRatio {n : ℕ} [NeZero n] (R : LocalRule) : ℝ :=
  ((@Finset.filter (State n) (fun u ↦ u ∉ Function.periodicPts (globalRule R))
    (Classical.decPred _) Finset.univ).card : ℝ) / (2 : ℝ) ^ n

lemma zeroEigenvalueRatio_def {n : ℕ} [NeZero n] (R : LocalRule) :
    zeroEigenvalueRatio R (n := n) =
      ((@Finset.filter (State n) (fun u ↦ u ∉ Function.periodicPts (globalRule R))
        (Classical.decPred _) Finset.univ).card : ℝ) / (2 : ℝ) ^ n :=
  rfl

/-- Exact correspondence between `zeroEigenvalueRatio` and the algebraic multiplicity of `0`
in `σ(K_{R_n})` divided by `2^n` (`\eqref{eq_ratio}`). -/
theorem zeroEigenvalueRatio_eq_rootMultiplicity_zero_div {n : ℕ} [NeZero n] (R : LocalRule) :
    zeroEigenvalueRatio R (n := n) =
      ((koopmanRealization R (n := n)).toLinearMap.charpoly.rootMultiplicity 0 : ℝ) /
        (2 : ℝ) ^ n := by
  rw [zeroEigenvalueRatio_def, koopmanRealization_def, toLinearMap_koopmanCLM,
    rootMultiplicity_zero_charpoly_koopmanOp]

/-- Bijectivity of `R_n` (unitarity of `K_{R_n}`) is equivalent to vanishing zero eigenvalue ratio
and to the absence of Garden of Eden and transient vertices (Section 4.2). -/
theorem bijective_iff_zeroEigenvalueRatio_eq_zero {n : ℕ} [NeZero n] (R : LocalRule) :
    (Function.Bijective (globalRule R (n := n)) ↔ zeroEigenvalueRatio R (n := n) = 0) ∧
    (Function.Bijective (globalRule R (n := n)) ↔
      ∀ u : State n, ¬ IsGardenOfEden (globalRule R) u ∧ ¬ IsTransientVertex (globalRule R) u) := by
  classical
  have hbij_per : Function.Bijective (globalRule R (n := n)) ↔
      ∀ u : State n, u ∈ Function.periodicPts (globalRule R) := by
    refine ⟨fun hbij u ↦ hbij.1.mem_periodicPts u, fun hper ↦
      Finite.injective_iff_bijective.mp fun u v huv ↦ ?_⟩
    obtain ⟨m, hm_pos, hm_per⟩ := hper u
    obtain ⟨r, hr_pos, hr_per⟩ := hper v
    have hiter_eq : ∀ k : ℕ, 1 ≤ k →
        ((globalRule R)^[k]) u = ((globalRule R)^[k]) v := fun k hk ↦ by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, huv]
    have hmr_pos : 1 ≤ m * r := Nat.mul_pos hm_pos hr_pos
    rw [← hm_per.const_mul r, ← hr_per.const_mul m, mul_comm r m]
    exact hiter_eq (m * r) hmr_pos
  have hper_ratio : (∀ u : State n, u ∈ Function.periodicPts (globalRule R)) ↔
      zeroEigenvalueRatio R (n := n) = 0 := by
    rw [zeroEigenvalueRatio_def, div_eq_zero_iff,
      or_iff_left (pow_ne_zero n (by norm_num) : (2 : ℝ) ^ n ≠ 0), Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  have hper_gv : (∀ u : State n, u ∈ Function.periodicPts (globalRule R)) ↔
      ∀ u : State n, ¬ IsGardenOfEden (globalRule R) u ∧ ¬ IsTransientVertex (globalRule R) u := by
    refine forall_congr' fun u ↦ ?_
    have h := notMem_periodicPts_iff_gardenOfEden_or_transient (globalRule R (n := n)) u
    tauto
  exact ⟨hbij_per.trans hper_ratio, hbij_per.trans hper_gv⟩

/-! ### Unitary Rules of Section 4.2 -/

/-- Rule 204 (identity) is bijective for all `n ≥ 4`. -/
theorem bijective_globalRule_204 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    Function.Bijective (globalRule (wolframRule 204) (n := n)) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have hid : globalRule (wolframRule 204) (n := n) = id := by
    ext u j; simp only [globalRule_apply, id_eq]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  rw [hid]; exact Function.bijective_id

/-- Rule 51 (bitwise inversion) is bijective for all `n ≥ 4`. -/
theorem bijective_globalRule_51 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    Function.Bijective (globalRule (wolframRule 51) (n := n)) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have hcomp : globalRule (wolframRule 51) (n := n) = compState := by
    ext u j; simp only [globalRule_apply, compState_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  rw [hcomp]; exact Function.Involutive.bijective compState_compState

/-- Rule 170 (cyclic left shift) is bijective for all `n ≥ 4`. -/
theorem bijective_globalRule_170 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    Function.Bijective (globalRule (wolframRule 170) (n := n)) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have h170 : globalRule (wolframRule 170) (n := n) = shiftState := by
    ext u j; simp only [globalRule_apply, shiftState_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  rw [h170]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun u j ↦ u (leftNeighbor j), fun u ↦ by ext j; simp, fun u ↦ by ext j; simp⟩

/-- Rule 15 (right shift with inversion) is bijective for all `n ≥ 4`. -/
theorem bijective_globalRule_15 {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    Function.Bijective (globalRule (wolframRule 15) (n := n)) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have h15 : ∀ (u : State n) (j : Fin n),
      globalRule (wolframRule 15) u j = !(u (leftNeighbor j)) := by
    intro u j; simp only [globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun u j ↦ !(u (rightNeighbor j)),
     fun u ↦ by ext j; simp only [h15, leftNeighbor_rightNeighbor, Bool.not_not],
     fun u ↦ by ext j; simp only [h15, rightNeighbor_leftNeighbor, Bool.not_not]⟩

/-- Rule 150 (`l ⊕ c ⊕ r`) is bijective whenever `n ≥ 4` and `¬ 3 ∣ n` (Section 4.2). -/
theorem bijective_globalRule_150_of_not_three_dvd {n : ℕ} (hn : 4 ≤ n) (h3 : ¬ 3 ∣ n) :
    have : NeZero n := ⟨by omega⟩
    Function.Bijective (globalRule (wolframRule 150) (n := n)) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 150) (n := n)
  have hstep : ∀ (u : State n) (j : Fin n),
      T u j = (u (leftNeighbor j) ^^ u j ^^ u (rightNeighbor j)) := by
    intro u j; simp only [T, globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  refine Finite.injective_iff_bijective.mp fun u v huv ↦ ?_
  let w : State n := fun j ↦ u j ^^ v j
  have hw0 : ∀ j : Fin n, (w (leftNeighbor j) ^^ w j ^^ w (rightNeighbor j)) = false := by
    intro j; have hj : T u j = T v j := congrFun huv j; rw [hstep, hstep] at hj
    have hbool : ∀ a b c d e f : Bool, (a ^^ b ^^ c) = (d ^^ e ^^ f) →
        ((a ^^ d) ^^ (b ^^ e) ^^ (c ^^ f)) = false := by decide
    exact hbool _ _ _ _ _ _ hj
  have hper3 : ∀ j : Fin n, w ((rightNeighbor^[3]) j) = w j := by
    intro j; have h1 := hw0 (rightNeighbor j); have h2 := hw0 (rightNeighbor (rightNeighbor j))
    simp only [leftNeighbor_rightNeighbor] at h1 h2
    change (w j ^^ w (rightNeighbor j) ^^ w (rightNeighbor (rightNeighbor j))) = false at h1
    change (w (rightNeighbor j) ^^ w (rightNeighbor (rightNeighbor j)) ^^
      w ((rightNeighbor^[3]) j)) = false at h2
    cases a : w j <;> rw [a] at h1 <;>
      cases b : w (rightNeighbor j) <;> rw [b] at h1 h2 <;>
      cases c : w (rightNeighbor (rightNeighbor j)) <;> rw [c] at h1 h2 <;>
      cases d : w ((rightNeighbor^[3]) j) <;> rw [d] at h2 <;>
      first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  have hper3m : ∀ (m : ℕ), w ((rightNeighbor^[3 * m]) ⟨0, by omega⟩) = w ⟨0, by omega⟩ := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      have : 3 * (m + 1) = 3 + 3 * m := by omega
      rw [this, Function.iterate_add_apply, hper3, ih]
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (3 * c) % n = 1 := by
    by_cases hm1 : n % 3 = 1
    · refine ⟨(2 * n + 1) / 3, ?_⟩
      have hmul : 3 * ((2 * n + 1) / 3) = 1 + 2 * n := by omega
      rw [hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · refine ⟨(n + 1) / 3, ?_⟩
      have hmul : 3 * ((n + 1) / 3) = 1 + n := by omega
      rw [hmul, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hw_const : ∀ j : Fin n, w j = w ⟨0, by omega⟩ := by
    intro j
    have hidx : (rightNeighbor^[3 * (c * j.val)]) ⟨0, by omega⟩ = j := by
      ext; rw [rightNeighbor_iterate_val]; simp only [zero_add, ← mul_assoc]
      rw [Nat.mul_mod, hc, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
    rw [← hidx, hper3m]
  have hw_false : w ⟨0, by omega⟩ = false := by
    have h0 := hw0 ⟨0, by omega⟩
    rw [hw_const (leftNeighbor ⟨0, by omega⟩), hw_const (rightNeighbor ⟨0, by omega⟩)] at h0
    cases h : w ⟨0, by omega⟩ <;> simp_all
  ext j; have hwij : w j = false := (hw_const j).trans hw_false
  simp only [w] at hwij
  cases huj : u j <;> cases hvj : v j <;> rw [huj, hvj] at hwij <;> simp_all

/-- When `3 ∣ n`, Rule 150 fails to be injective (the period-3 state `011011...` maps to `0...0`),
so `R_{150}` is bijective on `State n` (`n ≥ 4`) if and only if `¬ 3 ∣ n`. -/
theorem bijective_globalRule_150_iff_not_three_dvd {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    Function.Bijective (globalRule (wolframRule 150) (n := n)) ↔ ¬ 3 ∣ n := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun hbij h3 ↦ ?_, bijective_globalRule_150_of_not_three_dvd hn⟩
  obtain ⟨k, rfl⟩ := h3
  let u : State (3 * k) := fun j ↦ decide (j.val % 3 ≠ 0)
  have hstep : ∀ (v : State (3 * k)) (j : Fin (3 * k)),
      globalRule (wolframRule 150) v j = (v (leftNeighbor j) ^^ v j ^^ v (rightNeighbor j)) := by
    intro v j; simp only [globalRule_apply]
    rcases v (leftNeighbor j) with _ | _ <;> rcases v j with _ | _ <;>
      rcases v (rightNeighbor j) with _ | _ <;> rfl
  have hmod_l : ∀ j : Fin (3 * k), (leftNeighbor j).val % 3 = (j.val + 2) % 3 := by
    intro j
    rw [leftNeighbor_def]
    simp only
    have hdiv : 3 ∣ 3 * k := dvd_mul_right 3 k
    rw [Nat.mod_mod_of_dvd _ hdiv]
    have hlt := j.isLt
    have heq : j.val + 3 * k - 1 = j.val + 2 + 3 * (k - 1) := by omega
    rw [heq, Nat.add_mul_mod_self_left]
  have hmod_r : ∀ j : Fin (3 * k), (rightNeighbor j).val % 3 = (j.val + 1) % 3 := by
    intro j
    rw [rightNeighbor_def]
    simp only
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 3 k)]
  have hu0 : globalRule (wolframRule 150) u = constState (3 * k) false := by
    ext j
    rw [hstep]
    simp only [u, hmod_l, hmod_r, constState]
    have hm : j.val % 3 < 3 := Nat.mod_lt _ (by omega)
    have h1 : (j.val + 2) % 3 = (j.val % 3 + 2) % 3 := by simp [Nat.add_mod]
    have h2 : (j.val + 1) % 3 = (j.val % 3 + 1) % 3 := by simp [Nat.add_mod]
    rw [h1, h2]
    generalize j.val % 3 = m at hm ⊢
    interval_cases m <;> rfl
  have h00 :
      globalRule (wolframRule 150) (constState (3 * k) false) = constState (3 * k) false := by
    ext j; simp [constState]
  have heq : u = constState (3 * k) false := hbij.1 (hu0.trans h00.symm)
  have h1 := congrFun heq ⟨1, by omega⟩
  simp [u, constState] at h1

/-- Rule 105 (`¬ (l ⊕ c ⊕ r)`) is bijective whenever `n ≥ 4` and `¬ 3 ∣ n` (Section 4.2). -/
theorem bijective_globalRule_105_of_not_three_dvd {n : ℕ} (hn : 4 ≤ n) (h3 : ¬ 3 ∣ n) :
    have : NeZero n := ⟨by omega⟩
    Function.Bijective (globalRule (wolframRule 105) (n := n)) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have h105 : globalRule (wolframRule 105) (n := n) =
      compState ∘ globalRule (wolframRule 150) (n := n) := by
    ext u j; simp only [globalRule_apply, Function.comp_apply, compState_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  rw [h105]
  exact (Function.Involutive.bijective compState_compState).comp
    (bijective_globalRule_150_of_not_three_dvd hn h3)

/-- Rule 105 is bijective on `State n` (`n ≥ 4`) if and only if `¬ 3 ∣ n`. -/
theorem bijective_globalRule_105_iff_not_three_dvd {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    Function.Bijective (globalRule (wolframRule 105) (n := n)) ↔ ¬ 3 ∣ n := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  have h105 : globalRule (wolframRule 105) (n := n) =
      compState ∘ globalRule (wolframRule 150) (n := n) := by
    ext u j; simp only [globalRule_apply, Function.comp_apply, compState_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have h150 := bijective_globalRule_150_iff_not_three_dvd hn
  dsimp only at h150
  rw [h105, (Function.Involutive.bijective compState_compState).of_comp_iff', h150]

private def inSink (a b c d : Bool) : Bool :=
  !(a && b) && ((!a && !b) || (!c && !d))

private def sinkParity (_a _b c d : Bool) : Bool :=
  c != d

private lemma rule154_no_top (a b c d e f : Bool) :
    !(a == b && c == d) → !(c == d && e == f) →
      ((a && !c) ^^ e) = ((b && !d) ^^ f) → !(c && d) = true := by decide +revert

private lemma rule154_sink_step (a b c d e f g h : Bool) :
    !(a == b && c == d) → !(c == d && e == f) → !(e == f && g == h) →
      ((a && !c) ^^ e) = ((b && !d) ^^ f) → ((c && !e) ^^ g) = ((d && !f) ^^ h) →
      inSink a b c d = true →
      inSink c d e f = true ∧ sinkParity c d e f = !sinkParity a b c d := by decide +revert

private lemma rule154_outside_sink_flip (a b c d e f : Bool) :
    !(a == b && c == d) → !(c == d && e == f) →
      !(a && b) = true → !(c && d) = true → !(e && f) = true →
      ((a && !c) ^^ e) = ((b && !d) ^^ f) →
      inSink a b c d = false → inSink c d e f = false → a = !c := by decide +revert

private lemma rule45_no_top (a b c d e f : Bool) :
    !(a == b && c == d) → !(c == d && e == f) →
      (a ^^ (c || !e)) = (b ^^ (d || !f)) → !(c && d) = true := by decide +revert

private lemma rule45_sink_step (a b c d e f g h : Bool) :
    !(a == b && c == d) → !(c == d && e == f) → !(e == f && g == h) →
      (a ^^ (c || !e)) = (b ^^ (d || !f)) → (c ^^ (e || !g)) = (d ^^ (f || !h)) →
      inSink e f g h = true →
      inSink c d e f = true ∧ sinkParity c d e f = !sinkParity e f g h := by decide +revert

private lemma rule45_outside_sink_flip (a b c d e f : Bool) :
    !(a == b && c == d) → !(c == d && e == f) →
      !(a && b) = true → !(c && d) = true → !(e && f) = true →
      (a ^^ (c || !e)) = (b ^^ (d || !f)) →
      inSink c d e f = false → inSink a b c d = false → c = !e := by decide +revert

private lemma odd_sink_or_flip_contradiction {m : ℕ}
    (nbr : Fin (2 * m + 1) → Fin (2 * m + 1))
    (sink par : Fin (2 * m + 1) → Bool) (val : Fin (2 * m + 1) → Bool)
    (hcyc : ∀ x, (nbr^[2 * m + 1]) x = x)
    (hsink : ∀ j0, sink j0 = true → sink (nbr j0) = true ∧ par (nbr j0) = !par j0)
    (hflip : ∀ j0, sink j0 = false → sink (nbr j0) = false → val (nbr j0) = !val j0) :
    False := by
  have hno_sink : ∀ j0 : Fin (2 * m + 1), sink j0 = false := by
    intro j0; cases hs0 : sink j0
    · rfl
    · exfalso
      have hwalk : ∀ k : ℕ, sink ((nbr^[k]) j0) = true ∧
          par ((nbr^[k]) j0) = Nat.iterate (! ·) k (par j0) := by
        intro k; induction k with
        | zero => exact ⟨hs0, rfl⟩
        | succ k ih =>
          have hst := hsink ((nbr^[k]) j0) ih.1
          rw [← Function.iterate_succ_apply' nbr k j0] at hst
          exact ⟨hst.1, by rw [hst.2, ih.2, Function.iterate_succ_apply']⟩
      have hp := (hwalk (2 * m + 1)).2
      rw [hcyc, iterate_not_odd] at hp
      cases h : par j0 <;> simp [h] at hp
  let j0 : Fin (2 * m + 1) := ⟨0, by omega⟩
  have halt : ∀ k : ℕ, val ((nbr^[k]) j0) = Nat.iterate (! ·) k (val j0) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      have hfl := hflip ((nbr^[k]) j0) (hno_sink ((nbr^[k]) j0)) (hno_sink (nbr ((nbr^[k]) j0)))
      rw [← Function.iterate_succ_apply' nbr k j0] at hfl
      rw [hfl, ih, Function.iterate_succ_apply']
  have hun := halt (2 * m + 1)
  rw [hcyc, iterate_not_odd] at hun
  cases h : val j0 <;> simp [h] at hun

/-- Rule 154 is bijective for every odd `n ≥ 4` (Section 4.2). -/
theorem bijective_globalRule_154_of_odd {n : ℕ} (hn : 4 ≤ n) (hodd : Odd n) :
    have : NeZero n := ⟨by omega⟩
    Function.Bijective (globalRule (wolframRule 154) (n := n)) := by
  dsimp only; have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 154) (n := n)
  have hstep : ∀ (u : State n) (j : Fin n),
      T u j = ((u (leftNeighbor j) && !u j) ^^ u (rightNeighbor j)) := by
    intro u j; simp only [T, globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  refine Finite.injective_iff_bijective.mp fun u v huv ↦ ?_
  have heq_local : ∀ j : Fin n,
      ((u j && !u (rightNeighbor j)) ^^ u (rightNeighbor (rightNeighbor j))) =
      ((v j && !v (rightNeighbor j)) ^^ v (rightNeighbor (rightNeighbor j))) := by
    intro j; have h : T u (rightNeighbor j) = T v (rightNeighbor j) :=
      congrFun huv (rightNeighbor j)
    rw [hstep, hstep, leftNeighbor_rightNeighbor] at h; exact h
  have hprop_eq : ∀ (j₀ : Fin n), u j₀ = v j₀ → u (rightNeighbor j₀) = v (rightNeighbor j₀) →
      ∀ k : ℕ, u ((rightNeighbor^[k]) j₀) = v ((rightNeighbor^[k]) j₀) ∧
        u ((rightNeighbor^[k + 1]) j₀) = v ((rightNeighbor^[k + 1]) j₀) := by
    intro j₀ h0 h1 k; induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩; have hl := heq_local ((rightNeighbor^[k]) j₀)
      rw [← Function.iterate_succ_apply' rightNeighbor k j₀,
        ← Function.iterate_succ_apply' rightNeighbor (k + 1) j₀, ih.1, ih.2] at hl
      cases a : u ((rightNeighbor^[k + 2]) j₀) <;>
        cases b : v ((rightNeighbor^[k + 2]) j₀) <;> simp_all
  by_contra hne
  have hno_dbl : ∀ j : Fin n, !(u j == v j && u (rightNeighbor j) == v (rightNeighbor j)) := by
    intro j; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_contra hboth; push Not at hboth; apply hne; ext i
    rw [← rightNeighbor_iterate_diff j i]; exact (hprop_eq j hboth.1 hboth.2 _).1
  have hno_top : ∀ j : Fin n, !(u j && v j) = true := fun j ↦
    rule154_no_top (u (leftNeighbor j)) (v (leftNeighbor j))
      (u j) (v j) (u (rightNeighbor j)) (v (rightNeighbor j))
      (by simpa only [rightNeighbor_leftNeighbor] using hno_dbl (leftNeighbor j))
      (hno_dbl j) (by simpa only [rightNeighbor_leftNeighbor] using heq_local (leftNeighbor j))
  obtain ⟨m, rfl⟩ := hodd
  refine odd_sink_or_flip_contradiction rightNeighbor
    (fun j0 ↦ inSink (u j0) (v j0) (u (rightNeighbor j0)) (v (rightNeighbor j0)))
    (fun j0 ↦ sinkParity (u j0) (v j0) (u (rightNeighbor j0)) (v (rightNeighbor j0)))
    u rightNeighbor_iterate_self ?_ ?_
  · intro j0 hs0
    exact rule154_sink_step (u j0) (v j0) (u (rightNeighbor j0)) (v (rightNeighbor j0))
      (u (rightNeighbor (rightNeighbor j0))) (v (rightNeighbor (rightNeighbor j0)))
      (u (rightNeighbor (rightNeighbor (rightNeighbor j0))))
      (v (rightNeighbor (rightNeighbor (rightNeighbor j0))))
      (hno_dbl j0) (hno_dbl (rightNeighbor j0)) (hno_dbl (rightNeighbor (rightNeighbor j0)))
      (heq_local j0) (heq_local (rightNeighbor j0)) hs0
  · intro j0 hs0 hs1
    have hfl := rule154_outside_sink_flip
      (u j0) (v j0) (u (rightNeighbor j0)) (v (rightNeighbor j0))
      (u (rightNeighbor (rightNeighbor j0))) (v (rightNeighbor (rightNeighbor j0)))
      (hno_dbl j0) (hno_dbl (rightNeighbor j0))
      (hno_top j0) (hno_top (rightNeighbor j0)) (hno_top (rightNeighbor (rightNeighbor j0)))
      (heq_local j0) hs0 hs1
    cases hc : u j0 <;> cases he : u (rightNeighbor j0) <;> simp_all

/-- Rule 45 is bijective for every odd `n ≥ 4` (Section 4.2). -/
theorem bijective_globalRule_45_of_odd {n : ℕ} (hn : 4 ≤ n) (hodd : Odd n) :
    have : NeZero n := ⟨by omega⟩
    Function.Bijective (globalRule (wolframRule 45) (n := n)) := by
  dsimp only; have : NeZero n := ⟨by omega⟩
  let T := globalRule (wolframRule 45) (n := n)
  have hstep : ∀ (u : State n) (j : Fin n),
      T u j = (u (leftNeighbor j) ^^ (u j || !u (rightNeighbor j))) := by
    intro u j; simp only [T, globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  refine Finite.injective_iff_bijective.mp fun u v huv ↦ ?_
  have heq_local : ∀ j : Fin n,
      (u ((leftNeighbor^[2]) j) ^^ (u (leftNeighbor j) || !u j)) =
      (v ((leftNeighbor^[2]) j) ^^ (v (leftNeighbor j) || !v j)) := by
    intro j; have h : T u (leftNeighbor j) = T v (leftNeighbor j) :=
      congrFun huv (leftNeighbor j)
    rw [hstep, hstep, rightNeighbor_leftNeighbor] at h; exact h
  have hprop_eq : ∀ (j₀ : Fin n), u (leftNeighbor j₀) = v (leftNeighbor j₀) → u j₀ = v j₀ →
      ∀ k : ℕ, u ((leftNeighbor^[k + 1]) j₀) = v ((leftNeighbor^[k + 1]) j₀) ∧
        u ((leftNeighbor^[k]) j₀) = v ((leftNeighbor^[k]) j₀) := by
    intro j₀ h1 h0 k; induction k with
    | zero => exact ⟨h1, h0⟩
    | succ k ih =>
      refine ⟨?_, ih.1⟩; have hl := heq_local ((leftNeighbor^[k]) j₀)
      have hidx2 : (leftNeighbor^[2]) ((leftNeighbor^[k]) j₀) = (leftNeighbor^[k + 2]) j₀ := by
        rw [← Function.iterate_add_apply, Nat.add_comm]
      have hidx1 : leftNeighbor ((leftNeighbor^[k]) j₀) = (leftNeighbor^[k + 1]) j₀ :=
        (Function.iterate_succ_apply' leftNeighbor k j₀).symm
      rw [hidx2, hidx1, ih.1, ih.2] at hl
      cases a : u ((leftNeighbor^[k + 2]) j₀) <;>
        cases b : v ((leftNeighbor^[k + 2]) j₀) <;> simp_all
  by_contra hne
  have hno_dbl : ∀ j : Fin n, !(u (leftNeighbor j) == v (leftNeighbor j) && u j == v j) := by
    intro j; simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_contra hboth; push Not at hboth; apply hne; ext i
    rw [← leftNeighbor_iterate_diff j i]; exact (hprop_eq j hboth.1 hboth.2 _).2
  have hno_top : ∀ j : Fin n, !(u j && v j) = true := fun j ↦
    rule45_no_top (u (leftNeighbor j)) (v (leftNeighbor j))
      (u j) (v j) (u (rightNeighbor j)) (v (rightNeighbor j))
      (hno_dbl j)
      (by simpa only [leftNeighbor_rightNeighbor] using hno_dbl (rightNeighbor j))
      (by
        have hr := heq_local (rightNeighbor j)
        have hidx2 : (leftNeighbor^[2]) (rightNeighbor j) = leftNeighbor j := by
          rw [Function.iterate_succ_apply', Function.iterate_one, leftNeighbor_rightNeighbor]
        rwa [hidx2, leftNeighbor_rightNeighbor] at hr)
  obtain ⟨m, rfl⟩ := hodd
  refine odd_sink_or_flip_contradiction leftNeighbor
    (fun x ↦ inSink (u (leftNeighbor x)) (v (leftNeighbor x)) (u x) (v x))
    (fun x ↦ sinkParity (u (leftNeighbor x)) (v (leftNeighbor x)) (u x) (v x))
    u leftNeighbor_iterate_self ?_ ?_
  · intro x hx
    have he1 := heq_local (leftNeighbor x); have he0 := heq_local x
    simp only [Function.iterate_succ_apply'] at he1 he0
    exact rule45_sink_step
      (u (leftNeighbor (leftNeighbor (leftNeighbor x))))
      (v (leftNeighbor (leftNeighbor (leftNeighbor x))))
      (u (leftNeighbor (leftNeighbor x))) (v (leftNeighbor (leftNeighbor x)))
      (u (leftNeighbor x)) (v (leftNeighbor x)) (u x) (v x)
      (hno_dbl (leftNeighbor (leftNeighbor x))) (hno_dbl (leftNeighbor x)) (hno_dbl x)
      he1 he0 hx
  · intro x hs0 hs1
    have hek := heq_local x; simp only [Function.iterate_succ_apply'] at hek
    have hfl := rule45_outside_sink_flip
      (u (leftNeighbor (leftNeighbor x))) (v (leftNeighbor (leftNeighbor x)))
      (u (leftNeighbor x)) (v (leftNeighbor x)) (u x) (v x)
      (hno_dbl (leftNeighbor x)) (hno_dbl x)
      (hno_top _) (hno_top _) (hno_top _) hek hs0 hs1
    exact hfl

/-- Section 4.2 summary: Koopman operators `K_{R_n}` are unitary for Rules `204, 51, 170, 15`
(all `n ≥ 4`), Rules `150, 105` (when `¬ 3 ∣ n`), and Rules `154, 45` (when `Odd n`). -/
theorem unitary_koopmanRealizations_sec_unitary {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    (koopmanRealization (wolframRule 204) (n := n) ∈
      unitary (KoopmanSpace n →L[ℂ] KoopmanSpace n)) ∧
    (koopmanRealization (wolframRule 51) (n := n) ∈
      unitary (KoopmanSpace n →L[ℂ] KoopmanSpace n)) ∧
    (koopmanRealization (wolframRule 170) (n := n) ∈
      unitary (KoopmanSpace n →L[ℂ] KoopmanSpace n)) ∧
    (koopmanRealization (wolframRule 15) (n := n) ∈
      unitary (KoopmanSpace n →L[ℂ] KoopmanSpace n)) ∧
    (¬ 3 ∣ n → koopmanRealization (wolframRule 150) (n := n) ∈
      unitary (KoopmanSpace n →L[ℂ] KoopmanSpace n)) ∧
    (¬ 3 ∣ n → koopmanRealization (wolframRule 105) (n := n) ∈
      unitary (KoopmanSpace n →L[ℂ] KoopmanSpace n)) ∧
    (Odd n → koopmanRealization (wolframRule 154) (n := n) ∈
      unitary (KoopmanSpace n →L[ℂ] KoopmanSpace n)) ∧
    (Odd n → koopmanRealization (wolframRule 45) (n := n) ∈
      unitary (KoopmanSpace n →L[ℂ] KoopmanSpace n)) := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (unitary_koopmanRealization_iff_bijective _).mpr (bijective_globalRule_204 hn)
  · exact (unitary_koopmanRealization_iff_bijective _).mpr (bijective_globalRule_51 hn)
  · exact (unitary_koopmanRealization_iff_bijective _).mpr (bijective_globalRule_170 hn)
  · exact (unitary_koopmanRealization_iff_bijective _).mpr (bijective_globalRule_15 hn)
  · exact fun h3 ↦ (unitary_koopmanRealization_iff_bijective _).mpr
      (bijective_globalRule_150_of_not_three_dvd hn h3)
  · exact fun h3 ↦ (unitary_koopmanRealization_iff_bijective _).mpr
      (bijective_globalRule_105_of_not_three_dvd hn h3)
  · exact fun hodd ↦ (unitary_koopmanRealization_iff_bijective _).mpr
      (bijective_globalRule_154_of_odd hn hodd)
  · exact fun hodd ↦ (unitary_koopmanRealization_iff_bijective _).mpr
      (bijective_globalRule_45_of_odd hn hodd)

private def altState0 (n : ℕ) : State n := fun j ↦ decide (Odd j.val)

private lemma even_leftNeighbor_twice_iff {m : ℕ} (hm : 0 < m) (j : Fin (m + m)) :
    have : NeZero (m + m) := ⟨by omega⟩
    Even (leftNeighbor j).val ↔ ¬ Even j.val := by
  have : NeZero (m + m) := ⟨by omega⟩
  simp only [leftNeighbor_def]; have hlt := j.isLt
  by_cases hj0 : j.val = 0
  · simp only [hj0, zero_add, Nat.mod_eq_of_lt (by omega : m + m - 1 < m + m),
      Even.zero, not_true_eq_false, iff_false]
    rintro ⟨a, ha⟩; omega
  · have hmod : (j.val + (m + m) - 1) % (m + m) = j.val - 1 := by
      have : j.val + (m + m) - 1 = (j.val - 1) + (m + m) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    by_cases hje : Even j.val
    · obtain ⟨a, ha⟩ := hje
      exact iff_of_false (Nat.not_even_iff_odd.mpr ⟨a - 1, by omega⟩) (not_not.mpr ⟨a, ha⟩)
    · rw [Nat.not_even_iff_odd] at hje; obtain ⟨a, ha⟩ := hje; simp [ha]

private lemma even_rightNeighbor_twice_iff {m : ℕ} (hm : 0 < m) (j : Fin (m + m)) :
    have : NeZero (m + m) := ⟨by omega⟩
    Even (rightNeighbor j).val ↔ ¬ Even j.val := by
  have : NeZero (m + m) := ⟨by omega⟩
  simp only [rightNeighbor_def]; have hlt := j.isLt
  by_cases hlast : j.val + 1 = m + m
  · rw [hlast, Nat.mod_self]; simp only [Even.zero, true_iff, Nat.not_even_iff_odd]
    exact ⟨m - 1, by omega⟩
  · rw [Nat.mod_eq_of_lt (by omega), Nat.even_add_one]

/-- Rule 154 is bijective on `State n` (`n ≥ 4`) if and only if `Odd n` (for even `n`, both
`00...0` and `0101...` map to `00...0`). -/
theorem bijective_globalRule_154_iff_odd {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    Function.Bijective (globalRule (wolframRule 154) (n := n)) ↔ Odd n := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun hbij ↦ ?_, bijective_globalRule_154_of_odd hn⟩
  rw [← Nat.not_even_iff_odd]; rintro ⟨m, rfl⟩
  have hstep : ∀ (u : State (m + m)) (j : Fin (m + m)),
      globalRule (wolframRule 154) u j =
        ((u (leftNeighbor j) && !u j) ^^ u (rightNeighbor j)) := by
    intro u j; simp only [globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have h00 : globalRule (wolframRule 154) (constState (m + m) false) =
      constState (m + m) false := by ext j; simp [constState]
  have halt0 : globalRule (wolframRule 154) (altState0 (m + m)) = constState (m + m) false := by
    ext j; rw [hstep]
    have hl := even_leftNeighbor_twice_iff (by omega : 0 < m) j
    have hr := even_rightNeighbor_twice_iff (by omega : 0 < m) j
    simp only [altState0, constState, Nat.not_even_iff_odd.symm]
    by_cases hje : Even j.val <;> simp_all
  have heq := hbij.1 (halt0.trans h00.symm)
  have h1 := congrFun heq ⟨1, by omega⟩
  simp [altState0, constState] at h1

/-- Rule 45 is bijective on `State n` (`n ≥ 4`) if and only if `Odd n` (for even `n`, both
`00...0` and `0101...` map to `11...1`). -/
theorem bijective_globalRule_45_iff_odd {n : ℕ} (hn : 4 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    Function.Bijective (globalRule (wolframRule 45) (n := n)) ↔ Odd n := by
  dsimp only
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun hbij ↦ ?_, bijective_globalRule_45_of_odd hn⟩
  rw [← Nat.not_even_iff_odd]; rintro ⟨m, rfl⟩
  have hstep : ∀ (u : State (m + m)) (j : Fin (m + m)),
      globalRule (wolframRule 45) u j =
        (u (leftNeighbor j) ^^ (u j || !u (rightNeighbor j))) := by
    intro u j; simp only [globalRule_apply]
    rcases u (leftNeighbor j) with _ | _ <;> rcases u j with _ | _ <;>
      rcases u (rightNeighbor j) with _ | _ <;> rfl
  have h01 : globalRule (wolframRule 45) (constState (m + m) false) =
      constState (m + m) true := by ext j; simp [constState]
  have halt1 : globalRule (wolframRule 45) (altState0 (m + m)) = constState (m + m) true := by
    ext j; rw [hstep]
    have hl := even_leftNeighbor_twice_iff (by omega : 0 < m) j
    have hr := even_rightNeighbor_twice_iff (by omega : 0 < m) j
    simp only [altState0, constState, Nat.not_even_iff_odd.symm]
    by_cases hje : Even j.val <;> simp_all
  have heq := hbij.1 (halt1.trans h01.symm)
  have h1 := congrFun heq ⟨1, by omega⟩
  simp [altState0, constState] at h1

end Papers.arxiv_2610_10967
