module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.GreedyTightnessBase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of Independent-Neighbour Greedy (`ub:thm:greedy-tightness`)

Formalizes Section 4.6 (`k-round-ub.tex:742-862`), proving Theorem `ub:thm:greedy-tightness`:
on a layered dense-random + private-matching graph `G` with `μ(G) ≥ n / 2`, the one-sample
(`q = n`, `t = 1`) independent-neighbour greedy algorithm finds a matching of expected size
at most `O(k * n^{k/(k+1)})`.
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow Cslib.Probability.PMF PMF

/-- Cardinality of `{v : Fin n | v.1 < m}` equals `m` whenever `m ≤ n`. -/
private lemma card_filter_lt_eq (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun v : Fin n ↦ v.1 < m).card = m := by
  trans (Finset.univ : Finset (Fin m)).card
  · refine Finset.card_bij
      (fun (v : Fin n) hv ↦ (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Fin m)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val (n := m)) hab)
    · intro x _
      exact ⟨⟨x.1, lt_of_lt_of_le x.isLt hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, rfl⟩
  · simp

/-- Single-step probability of sampling a neighbour inside a target set `S` when `t = 1`. -/
private lemma step_prob_target_le {n : ℕ} (G : BipartiteGraph n)
    (S : Finset (Fin n)) (st : GreedyState n) (u : Fin n) :
    pmfExpect (pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
      (fun x ↦ if u ∈ st.L ∧ ∃ v ∈ S, sampleNbr G st.Rstart u (x 0) = some v then (1 : ℝ) else 0) ≤
    if (leftNeighborsIn G st.Rstart u).Nonempty then
      (leftDegIn G S u : ℝ) / (leftDegIn G st.Rstart u : ℝ)
    else 0 := by
  classical
  let e1 : (Fin 1 → Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ x 0
      invFun := fun π _ ↦ π
      left_inv := fun x ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]
      right_inv := fun _ ↦ rfl }
  have hpush : pmfExpect (pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
      (fun x ↦ if u ∈ st.L ∧ ∃ v ∈ S, sampleNbr G st.Rstart u (x 0) = some v then (1 : ℝ) else 0) =
    pmfProb (uniformOfFintype (Equiv.Perm (Fin n)))
      {π | u ∈ st.L ∧ ∃ v ∈ S, sampleNbr G st.Rstart u π = some v} := by
    rw [pmfProb_eq_expect, pmfExpect_eq_sum, pmfExpect_eq_sum]
    have hcomp := Equiv.sum_comp e1 (fun π ↦
      ((uniformOfFintype (Equiv.Perm (Fin n))) π).toReal *
        if π ∈ ({π | u ∈ st.L ∧ ∃ v ∈ S, sampleNbr G st.Rstart u π = some v} :
          Set (Equiv.Perm (Fin n))) then (1 : ℝ) else 0)
    rw [← hcomp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [e1, Equiv.coe_fn_mk, Set.mem_ofPred_eq, pi_apply, Fin.prod_univ_one]
  rw [hpush]
  split_ifs with hne
  · calc
      pmfProb (uniformOfFintype (Equiv.Perm (Fin n)))
          {π | u ∈ st.L ∧ ∃ v ∈ S, sampleNbr G st.Rstart u π = some v}
          ≤ pmfProb (uniformOfFintype (Equiv.Perm (Fin n)))
              {π | ∃ v ∈ S, sampleNbr G st.Rstart u π = some v} :=
            pmfProb_mono _ fun _ h ↦ h.2
      _ = ((leftNeighborsIn G st.Rstart u ∩ S).card : ℝ) /
            (leftDegIn G st.Rstart u : ℝ) := prob_sampleNbr_mem G st.Rstart S u hne
      _ ≤ (leftDegIn G S u : ℝ) / (leftDegIn G st.Rstart u : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
            rw [leftDegIn_eq_card]
            exact_mod_cast Finset.card_le_card (s := leftNeighborsIn G st.Rstart u ∩ S)
              (t := leftNeighborsIn G S u) fun v hv ↦ by
                rw [Finset.mem_inter, mem_leftNeighborsIn] at hv
                exact mem_leftNeighborsIn.mpr ⟨hv.2, hv.1.2⟩
  · have hzero : ∀ π, π ∉ ({π | u ∈ st.L ∧ ∃ v ∈ S, sampleNbr G st.Rstart u π = some v} :
        Set (Equiv.Perm (Fin n))) := by
      rintro π ⟨_, v, _, hsn⟩
      exact hne ⟨v, ((sampleNbr_eq_some_iff G st.Rstart u v π).mp hsn).1⟩
    rw [pmfProb_eq_expect]
    have hfun : (fun π : Equiv.Perm (Fin n) ↦
        if π ∈ ({π | u ∈ st.L ∧ ∃ v ∈ S, sampleNbr G st.Rstart u π = some v} :
          Set (Equiv.Perm (Fin n))) then (1 : ℝ) else 0) = fun _ ↦ 0 := by
      funext π; simp [hzero π]
    rw [hfun, pmfExpect_const]

/-- Helper bound for `∑ d : Fin t, (1 / 2) ^ d ≤ 2`. -/
private lemma sum_half_pow_le_two (t : ℕ) : ∑ d : Fin t, ((1 / 2 : ℝ) ^ d.1) ≤ 2 := by
  induction t with
  | zero => simp
  | succ t iht =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
    rw [← Finset.mul_sum]
    linarith

/-- First-failing-layer probability bound on a layered graph `G` with layer sets `T` of size `h`
and densities `pj j = (B * a) ^ (-j)`. -/
private lemma first_fail_layer_prob_le {n k h : ℕ} (hn : 1 ≤ n) (hh1 : 1 ≤ h)
    (G : BipartiteGraph n) (T : Fin k → Finset (Fin n)) (hTcard : ∀ j : Fin k, (T j).card = h)
    (B a D : ℝ) (hB : B = 1024) (hD : D = 64) (ha_pos : 0 < a) (hBa_ge2 : 2 ≤ B * a)
    (hBa_km1 : (B * a) ^ (k - 1) = (n : ℝ) / a ^ 2)
    (hD_le : 4 * D ≤ (1 / 32 : ℝ) * (B * a ^ 2))
    (hh_ge_half : (n : ℝ) / (2 * a) ≤ (h : ℝ))
    (hG_reg : ∀ (j : Fin k) (u : Fin n),
      (leftDegIn G (T j) u : ℝ) ≤ 2 * (h : ℝ) * ((B * a) ^ j.1)⁻¹)
    (hG_rob : ∀ (j : Fin k) (R : Finset (Fin n)),
      (3 : ℝ) / 4 * (h : ℝ) ≤ ((T j ∩ R).card : ℝ) →
      ((Finset.univ.filter fun u : Fin n ↦
        (leftDegIn G (T j ∩ R) u : ℝ) < (h : ℝ) * ((B * a) ^ j.1)⁻¹ / 4).card : ℝ) ≤
        D / ((B * a) ^ j.1)⁻¹)
    (j₀ : Fin k) :
    let failLayer : Fin k → HighTape n k 1 → Prop := fun j ω ↦
      ((T j ∩ (highStateAt hn G ω (j.1 * n) (by nlinarith [j.isLt])).R).card : ℝ) <
        (3 : ℝ) / 4 * (h : ℝ)
    pmfProb (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
      {ω | failLayer j₀ ω ∧ ∀ r : Fin k, r.1 < j₀.1 → ¬ failLayer r ω} ≤
      Real.exp (-(h : ℝ) / 8) := by
  classical
  dsimp only
  set μFull : PMF (HighTape n k 1) :=
    pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n))
  let failLayer : Fin k → HighTape n k 1 → Prop := fun j ω ↦
    ((T j ∩ (highStateAt hn G ω (j.1 * n) (by nlinarith [j.isLt])).R).card : ℝ) <
      (3 : ℝ) / 4 * (h : ℝ)
  have hBa_pos : 0 < B * a := by linarith
  have hpj_pos : ∀ j : Fin k, 0 < ((B * a) ^ j.1)⁻¹ := fun j ↦ inv_pos.mpr (pow_pos hBa_pos j.1)
  by_cases hj0 : j₀.1 = 0
  · have hfalse : ∀ ω, ¬ failLayer j₀ ω := by
      intro ω
      dsimp only [failLayer]
      have hst0 : highStateAt hn G ω (j₀.1 * n) (by nlinarith [j₀.isLt]) =
          GreedyState.init n := by
        have heq : j₀.1 * n = 0 := by rw [hj0, Nat.zero_mul]
        simpa [heq] using highStateAt_zero hn G ω (by omega)
      rw [hst0, GreedyState.init_R, Finset.inter_univ, hTcard j₀, not_lt]
      linarith [Nat.cast_nonneg (α := ℝ) h]
    have h0 : pmfProb μFull
        {ω | failLayer j₀ ω ∧ ∀ r : Fin k, r.1 < j₀.1 → ¬ failLayer r ω} = 0 := by
      rw [pmfProb_eq_expect]
      have hfun : (fun ω : HighTape n k 1 ↦
          if ω ∈ ({ω | failLayer j₀ ω ∧ ∀ r : Fin k, r.1 < j₀.1 → ¬ failLayer r ω} :
            Set (HighTape n k 1)) then (1 : ℝ) else 0) = fun _ ↦ 0 := by
        funext ω; simp [hfalse ω]
      rw [hfun, pmfExpect_const]
    exact h0.le.trans (Real.exp_pos _).le
  · let m := j₀.1 * n
    have hm_le : m ≤ k * n := Nat.mul_le_mul_right n j₀.isLt.le
    let val : ∀ i : Fin m, GreedyState n → (Fin 1 → Equiv.Perm (Fin n)) → ℝ := fun i st x ↦
      let r : Fin k := ⟨i.1 / n, Nat.div_lt_of_lt_mul (by
        rw [mul_comm]; exact lt_of_lt_of_le i.isLt hm_le)⟩
      let u : Fin n := ⟨i.1 % n, Nat.mod_lt i.1 hn⟩
      if (3 : ℝ) / 4 * (h : ℝ) ≤ ((T r ∩ st.Rstart).card : ℝ) ∧
          u ∈ st.L ∧ ∃ v ∈ T j₀, sampleNbr G st.Rstart u (x 0) = some v then 1 else 0
    let pStep : Fin m → PMF (Fin 1 → Equiv.Perm (Fin n)) :=
      fun _ ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n))
    let upd : ∀ i : Fin m, GreedyState n → (Fin 1 → Equiv.Perm (Fin n)) → GreedyState n :=
      fun i ↦ highStepUpd (k := k) hn G ⟨i.1, lt_of_lt_of_le i.isLt hm_le⟩
    have hcomp_le : ∀ ω' : Fin m → (Fin 1 → Equiv.Perm (Fin n)),
        runStepComp pStep upd val (GreedyState.init n) ω' ≤ (h : ℝ) / 16 := by
      intro ω'
      let ω : HighTape n k 1 := fun i ↦
        if hi : i.1 < m then ω' ⟨i.1, hi⟩ else fun _ ↦ Equiv.refl _
      have hω_eq : (fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm_le⟩) = ω' := by
        funext i; simp [ω, i.isLt]
      rw [← hω_eq, (high_runStep_eq_sum hn G m hm_le val ω).2]
      let e : Fin j₀.1 × Fin n ≃ Fin m :=
        { toFun := fun p ↦ ⟨p.1.1 * n + p.2.1, by dsimp only [m]; nlinarith [p.1.isLt, p.2.isLt]⟩
          invFun := fun i ↦ (⟨i.1 / n, Nat.div_lt_of_lt_mul (by
            have hi := i.isLt; dsimp only [m] at hi; nlinarith)⟩,
            ⟨i.1 % n, Nat.mod_lt i.1 hn⟩)
          left_inv := fun ⟨r, u⟩ ↦ by
            ext
            · dsimp only
              rw [mul_comm r.1 n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt u.isLt]
              omega
            · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
          right_inv := fun i ↦ by
            ext; dsimp only; rw [mul_comm]; exact Nat.div_add_mod i.1 n }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hround_bound : ∀ r : Fin j₀.1,
          let rk : Fin k := ⟨r.1, lt_trans r.isLt j₀.isLt⟩
          (∑ u : Fin n, pmfExpect (pStep (e (r, u)))
            (val (e (r, u))
              (highStateAt hn G ω (e (r, u)).1 (le_trans (e (r, u)).isLt.le hm_le)))) ≤
            8 * (n : ℝ) * ((B * a) ^ (j₀.1 - r.1))⁻¹ + D / ((B * a) ^ rk.1)⁻¹ := by
        intro r rk
        set Rr := (highStateAt hn G ω (r.1 * n) (by nlinarith [rk.isLt])).R
        by_cases hgood : (3 : ℝ) / 4 * (h : ℝ) ≤ ((T rk ∩ Rr).card : ℝ)
        · let exc : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦
            (leftDegIn G (T rk ∩ Rr) u : ℝ) < (h : ℝ) * ((B * a) ^ rk.1)⁻¹ / 4
          have hexc_card : (exc.card : ℝ) ≤ D / ((B * a) ^ rk.1)⁻¹ := hG_rob rk Rr hgood
          have hterm : ∀ u : Fin n,
              pmfExpect (pStep (e (r, u)))
                (val (e (r, u))
                  (highStateAt hn G ω (e (r, u)).1 (le_trans (e (r, u)).isLt.le hm_le))) ≤
              (if u ∈ exc then 1 else 8 * ((B * a) ^ (j₀.1 - r.1))⁻¹) := by
            intro u
            have hmod : (e (r, u)).1 % n = u.1 := by
              dsimp only [e, Equiv.coe_fn_mk]
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
            have hu_eq : (⟨(e (r, u)).1 % n, Nat.mod_lt (e (r, u)).1 hn⟩ : Fin n) = u :=
              Fin.ext hmod
            have hRs : (highStateAt hn G ω (e (r, u)).1
                (le_trans (e (r, u)).isLt.le hm_le)).Rstart = Rr :=
              highStateAt_Rstart_eq hn G ω rk u
            by_cases hu_exc : u ∈ exc
            · simp only [hu_exc, ↓reduceIte]
              have hle1 : ∀ x, val (e (r, u))
                  (highStateAt hn G ω (e (r, u)).1 (le_trans (e (r, u)).isLt.le hm_le)) x ≤ 1 := by
                intro x; dsimp only [val]; split_ifs <;> norm_num
              exact (pmfExpect_mono _ hle1).trans (by rw [pmfExpect_const])
            · simp only [hu_exc, ↓reduceIte]
              have hdeg_ge : (h : ℝ) * ((B * a) ^ rk.1)⁻¹ / 4 ≤
                  (leftDegIn G (T rk ∩ Rr) u : ℝ) := by
                simpa [exc] using hu_exc
              have hdeg_Rr : (h : ℝ) * ((B * a) ^ rk.1)⁻¹ / 4 ≤ (leftDegIn G Rr u : ℝ) :=
                hdeg_ge.trans (by exact_mod_cast leftDegIn_mono Finset.inter_subset_right u)
              have hdeg_pos : 0 < (leftDegIn G Rr u : ℝ) := by
                have : 0 < (h : ℝ) * ((B * a) ^ rk.1)⁻¹ / 4 := by have := hpj_pos rk; positivity
                linarith
              have hne_Rr : (leftNeighborsIn G Rr u).Nonempty := by
                rw [leftDegIn_eq_card] at hdeg_pos
                exact Finset.card_pos.mp (by exact_mod_cast hdeg_pos)
              have hval_le : ∀ x,
                  val (e (r, u))
                    (highStateAt hn G ω (e (r, u)).1 (le_trans (e (r, u)).isLt.le hm_le)) x ≤
                  if u ∈ (highStateAt hn G ω (e (r, u)).1
                        (le_trans (e (r, u)).isLt.le hm_le)).L ∧
                      ∃ v ∈ T j₀, sampleNbr G Rr u (x 0) = some v then (1 : ℝ) else 0 := by
                intro x
                dsimp only [val]
                rw [hu_eq, hRs]
                split_ifs with h1 h2
                · exact le_rfl
                · exact absurd h1.2 h2
                · norm_num
                · exact le_rfl
              have h1 := (pmfExpect_mono _ hval_le).trans (by
                have hs := step_prob_target_le G (T j₀)
                  (highStateAt hn G ω (e (r, u)).1 (le_trans (e (r, u)).isLt.le hm_le)) u
                simp only [hRs, hne_Rr, ↓reduceIte] at hs
                exact hs)
              refine h1.trans ?_
              have hnum : (leftDegIn G (T j₀) u : ℝ) ≤ 2 * (h : ℝ) * ((B * a) ^ j₀.1)⁻¹ :=
                hG_reg j₀ u
              have hrat : (leftDegIn G (T j₀) u : ℝ) / (leftDegIn G Rr u : ℝ) ≤
                  (2 * (h : ℝ) * ((B * a) ^ j₀.1)⁻¹) / ((h : ℝ) * ((B * a) ^ rk.1)⁻¹ / 4) := by
                calc
                  (leftDegIn G (T j₀) u : ℝ) / (leftDegIn G Rr u : ℝ)
                      ≤ (2 * (h : ℝ) * ((B * a) ^ j₀.1)⁻¹) / (leftDegIn G Rr u : ℝ) :=
                        div_le_div_of_nonneg_right hnum hdeg_pos.le
                  _ ≤ (2 * (h : ℝ) * ((B * a) ^ j₀.1)⁻¹) / ((h : ℝ) * ((B * a) ^ rk.1)⁻¹ / 4) :=
                        div_le_div_of_nonneg_left (by have := hpj_pos j₀; positivity)
                          (by have := hpj_pos rk; positivity) hdeg_Rr
              refine hrat.trans_eq ?_
              have hpow_eq : (B * a) ^ j₀.1 = (B * a) ^ r.1 * (B * a) ^ (j₀.1 - r.1) := by
                rw [← pow_add]; congr 1; omega
              rw [hpow_eq, mul_inv]
              have hh0 : (h : ℝ) ≠ 0 := by positivity
              have hr0 : (B * a) ^ r.1 ≠ 0 := (pow_pos hBa_pos _).ne'
              have hd0 : (B * a) ^ (j₀.1 - r.1) ≠ 0 := (pow_pos hBa_pos _).ne'
              dsimp only [rk]
              field_simp
              ring
          calc
            ∑ u : Fin n, pmfExpect (pStep (e (r, u))) _
                ≤ ∑ u : Fin n, (if u ∈ exc then (1 : ℝ) else 8 * ((B * a) ^ (j₀.1 - r.1))⁻¹) :=
                  Finset.sum_le_sum fun u _ ↦ hterm u
            _ ≤ ∑ u : Fin n, ((if u ∈ exc then (1 : ℝ) else 0) +
                  8 * ((B * a) ^ (j₀.1 - r.1))⁻¹) := by
                refine Finset.sum_le_sum fun u _ ↦ ?_
                have hnn : 0 ≤ 8 * ((B * a) ^ (j₀.1 - r.1))⁻¹ := by positivity
                split_ifs <;> linarith
            _ = (exc.card : ℝ) + (n : ℝ) * (8 * ((B * a) ^ (j₀.1 - r.1))⁻¹) := by
                rw [Finset.sum_add_distrib, Finset.sum_boole]
                have hfilt : (Finset.univ.filter fun u : Fin n ↦ u ∈ exc) = exc := by ext u; simp
                rw [hfilt]; simp
            _ ≤ 8 * (n : ℝ) * ((B * a) ^ (j₀.1 - r.1))⁻¹ + D / ((B * a) ^ rk.1)⁻¹ := by linarith
        · have hzero : ∀ u : Fin n,
              pmfExpect (pStep (e (r, u)))
                (val (e (r, u))
                  (highStateAt hn G ω (e (r, u)).1 (le_trans (e (r, u)).isLt.le hm_le))) = 0 := by
            intro u
            have hdiv : (e (r, u)).1 / n = r.1 := by
              dsimp only [e, Equiv.coe_fn_mk]
              rw [mul_comm r.1 n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt u.isLt]
              omega
            have hr_eq : (⟨(e (r, u)).1 / n, Nat.div_lt_of_lt_mul (by
                rw [mul_comm]; exact lt_of_lt_of_le (e (r, u)).isLt hm_le)⟩ : Fin k) = rk :=
              Fin.ext hdiv
            have hRs : (highStateAt hn G ω (e (r, u)).1
                (le_trans (e (r, u)).isLt.le hm_le)).Rstart = Rr :=
              highStateAt_Rstart_eq hn G ω rk u
            have hv0 : val (e (r, u))
                (highStateAt hn G ω (e (r, u)).1
                  (le_trans (e (r, u)).isLt.le hm_le)) = fun _ ↦ 0 := by
              funext x
              dsimp only [val]
              rw [hr_eq, hRs]
              have hnot : ¬ ((3 : ℝ) / 4 * (h : ℝ) ≤ ((T rk ∩ Rr).card : ℝ) ∧
                  (⟨(e (r, u)).1 % n, Nat.mod_lt (e (r, u)).1 hn⟩ : Fin n) ∈
                    (highStateAt hn G ω (e (r, u)).1 (le_trans (e (r, u)).isLt.le hm_le)).L ∧
                  ∃ v ∈ T j₀, sampleNbr G Rr ⟨(e (r, u)).1 % n, Nat.mod_lt (e (r, u)).1 hn⟩
                    (x 0) = some v) := fun h' ↦ hgood h'.1
              simp only [hnot, ↓reduceIte]
            rw [hv0, pmfExpect_const]
          simp only [hzero, Finset.sum_const_zero]
          have := hpj_pos rk
          have : 0 ≤ D := by linarith
          positivity
      calc
        ∑ r : Fin j₀.1, ∑ u : Fin n, _
            ≤ ∑ r : Fin j₀.1, (8 * (n : ℝ) * ((B * a) ^ (j₀.1 - r.1))⁻¹ +
                D / ((B * a) ^ r.1)⁻¹) :=
              Finset.sum_le_sum fun r _ ↦ hround_bound r
        _ = 8 * (n : ℝ) * (∑ r : Fin j₀.1, ((B * a) ^ (j₀.1 - r.1))⁻¹) +
              D * (∑ r : Fin j₀.1, (B * a) ^ r.1) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun r _ ↦ by rw [div_inv_eq_mul]
        _ ≤ (h : ℝ) / 32 + (h : ℝ) / 32 := by
              have hgeom1 : ∑ r : Fin j₀.1, ((B * a) ^ (j₀.1 - r.1))⁻¹ ≤ 2 * (B * a)⁻¹ := by
                have hreind : (∑ r : Fin j₀.1, ((B * a) ^ (j₀.1 - r.1))⁻¹) =
                    ∑ d : Fin j₀.1, ((B * a) ^ (d.1 + 1))⁻¹ := by
                  let er : Fin j₀.1 ≃ Fin j₀.1 :=
                    { toFun := fun r ↦ ⟨j₀.1 - 1 - r.1, by omega⟩
                      invFun := fun d ↦ ⟨j₀.1 - 1 - d.1, by omega⟩
                      left_inv := fun r ↦ Fin.ext (by dsimp; omega)
                      right_inv := fun d ↦ Fin.ext (by dsimp; omega) }
                  rw [← Equiv.sum_comp er]
                  refine Finset.sum_congr rfl fun r _ ↦ ?_
                  congr 2; dsimp [er]; omega
                rw [hreind]
                have hhalf : ∀ d : Fin j₀.1, ((B * a) ^ (d.1 + 1))⁻¹ ≤
                    (B * a)⁻¹ * ((1 / 2 : ℝ) ^ d.1) := by
                  intro d
                  rw [pow_succ', mul_inv]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rw [← inv_pow]
                  exact pow_le_pow_left₀ (by positivity)
                    (by rw [inv_eq_one_div, one_div_le_one_div hBa_pos (by norm_num)]; linarith) _
                calc
                  ∑ d : Fin j₀.1, ((B * a) ^ (d.1 + 1))⁻¹
                      ≤ ∑ d : Fin j₀.1, (B * a)⁻¹ * ((1 / 2 : ℝ) ^ d.1) :=
                        Finset.sum_le_sum fun d _ ↦ hhalf d
                  _ = (B * a)⁻¹ * ∑ d : Fin j₀.1, ((1 / 2 : ℝ) ^ d.1) :=
                        (Finset.mul_sum _ _ _).symm
                  _ ≤ (B * a)⁻¹ * 2 :=
                        mul_le_mul_of_nonneg_left (sum_half_pow_le_two j₀.1) (by positivity)
                  _ = 2 * (B * a)⁻¹ := by ring
              have hgeom2 : ∑ r : Fin j₀.1, (B * a) ^ r.1 ≤ 2 * (B * a) ^ (j₀.1 - 1) := by
                have hbound_r : ∀ r : Fin j₀.1, (B * a) ^ r.1 ≤
                    (B * a) ^ (j₀.1 - 1) * ((1 / 2 : ℝ) ^ (j₀.1 - 1 - r.1)) := by
                  intro r
                  have hsplit : (B * a) ^ (j₀.1 - 1) =
                      (B * a) ^ r.1 * (B * a) ^ (j₀.1 - 1 - r.1) := by
                    rw [← pow_add]; congr 1; omega
                  rw [hsplit, mul_assoc]
                  have hge1 : (1 : ℝ) ≤ (B * a) ^ (j₀.1 - 1 - r.1) *
                      ((1 / 2 : ℝ) ^ (j₀.1 - 1 - r.1)) := by
                    rw [← mul_pow]; exact one_le_pow₀ (by linarith)
                  nlinarith [pow_nonneg hBa_pos.le r.1]
                have hsum_rev : (∑ r : Fin j₀.1, ((1 / 2 : ℝ) ^ (j₀.1 - 1 - r.1))) ≤ 2 := by
                  let er : Fin j₀.1 ≃ Fin j₀.1 :=
                    { toFun := fun r ↦ ⟨j₀.1 - 1 - r.1, by omega⟩
                      invFun := fun d ↦ ⟨j₀.1 - 1 - d.1, by omega⟩
                      left_inv := fun r ↦ Fin.ext (by dsimp; omega)
                      right_inv := fun d ↦ Fin.ext (by dsimp; omega) }
                  have hreind : (∑ r : Fin j₀.1, ((1 / 2 : ℝ) ^ (j₀.1 - 1 - r.1))) =
                      ∑ d : Fin j₀.1, ((1 / 2 : ℝ) ^ d.1) :=
                    Equiv.sum_comp er fun d : Fin j₀.1 ↦ ((1 / 2 : ℝ) ^ d.1)
                  rw [hreind]
                  exact sum_half_pow_le_two j₀.1
                calc
                  ∑ r : Fin j₀.1, (B * a) ^ r.1
                      ≤ ∑ r : Fin j₀.1, (B * a) ^ (j₀.1 - 1) * ((1 / 2 : ℝ) ^ (j₀.1 - 1 - r.1)) :=
                        Finset.sum_le_sum fun r _ ↦ hbound_r r
                  _ = (B * a) ^ (j₀.1 - 1) * ∑ r : Fin j₀.1, ((1 / 2 : ℝ) ^ (j₀.1 - 1 - r.1)) :=
                        (Finset.mul_sum _ _ _).symm
                  _ ≤ (B * a) ^ (j₀.1 - 1) * 2 :=
                        mul_le_mul_of_nonneg_left hsum_rev (pow_nonneg hBa_pos.le _)
                  _ = 2 * (B * a) ^ (j₀.1 - 1) := by ring
              apply add_le_add
              · have h1 := mul_le_mul_of_nonneg_left hgeom1 (by positivity : (0 : ℝ) ≤ 8 * n)
                have h2 : 8 * (n : ℝ) * (2 * (B * a)⁻¹) = (32 / B) * ((n : ℝ) / (2 * a)) := by
                  have hB0 : B ≠ 0 := by linarith
                  field_simp; ring
                have h3 : (32 / B) * ((n : ℝ) / (2 * a)) ≤ (h : ℝ) / 32 := by
                  rw [hB]; linarith
                linarith
              · have hpow_le : (B * a) ^ (j₀.1 - 1) * (B * a) ≤ (B * a) ^ (k - 1) := by
                  rw [← pow_succ]
                  exact pow_le_pow_right₀ (by linarith) (by omega)
                rw [hBa_km1] at hpow_le
                have h1 : (B * a) ^ (j₀.1 - 1) ≤ (n : ℝ) / (B * a ^ 3) := by
                  rw [le_div_iff₀ (by positivity)]
                  have hmul := (le_div_iff₀ (pow_pos ha_pos 2)).mp hpow_le
                  linarith
                have h2 : D * (2 * (B * a) ^ (j₀.1 - 1)) ≤ (h : ℝ) / 32 := by
                  have hB0 : B ≠ 0 := by linarith
                  have h3 : (n : ℝ) / (B * a ^ 3) = ((n : ℝ) / (2 * a)) * (2 / (B * a ^ 2)) := by
                    field_simp
                  have h4 : 2 * D * (2 / (B * a ^ 2)) ≤ 1 / 32 := by
                    rw [show 2 * D * (2 / (B * a ^ 2)) = (4 * D) / (B * a ^ 2) by ring,
                      div_le_iff₀ (by positivity)]
                    exact hD_le
                  have h5 : D * (2 * (B * a) ^ (j₀.1 - 1)) ≤
                      (2 * D * (2 / (B * a ^ 2))) * ((n : ℝ) / (2 * a)) := by
                    have hDnn : 0 ≤ 2 * D := by linarith
                    have := mul_le_mul_of_nonneg_left h1 hDnn
                    rw [h3] at this
                    linarith
                  have h6 : (2 * D * (2 / (B * a ^ 2))) * ((n : ℝ) / (2 * a)) ≤
                      (1 / 32) * (h : ℝ) :=
                    mul_le_mul h4 hh_ge_half (by positivity) (by norm_num)
                  linarith
                have h0 := mul_le_mul_of_nonneg_left hgeom2 (show 0 ≤ D by linarith)
                linarith
        _ = (h : ℝ) / 16 := by ring
    have himp : ∀ ω : HighTape n k 1,
        (failLayer j₀ ω ∧ ∀ r : Fin k, r.1 < j₀.1 → ¬ failLayer r ω) →
        (h : ℝ) / 4 ≤ runStepSum upd val (GreedyState.init n)
          (fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm_le⟩) := by
      rintro ω ⟨hfail, hprev⟩
      rw [(high_runStep_eq_sum hn G m hm_le val ω).1]
      have hsdiff_ge : (h : ℝ) / 4 ≤
          ((T j₀ \ (highStateAt hn G ω m hm_le).R).card : ℝ) := by
        have hadd := Finset.card_sdiff_add_card_inter (T j₀) (highStateAt hn G ω m hm_le).R
        rw [hTcard j₀] at hadd
        have hadd_r : ((T j₀ \ (highStateAt hn G ω m hm_le).R).card : ℝ) +
            ((T j₀ ∩ (highStateAt hn G ω m hm_le).R).card : ℝ) = (h : ℝ) := by
          exact_mod_cast hadd
        dsimp only [failLayer] at hfail
        linarith
      refine hsdiff_ge.trans ((card_removed_le_sample_sum hn G ω m hm_le (T j₀)).trans ?_)
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [val]
      set r : Fin k := ⟨i.1 / n, Nat.div_lt_of_lt_mul (by
        rw [mul_comm]; exact lt_of_lt_of_le i.isLt hm_le)⟩
      have hr_lt : r.1 < j₀.1 := Nat.div_lt_of_lt_mul (by
        have hi := i.isLt; dsimp only [m] at hi; rw [mul_comm]; exact hi)
      have hnotfail : ¬ failLayer r ω := hprev r hr_lt
      dsimp only [failLayer] at hnotfail
      push Not at hnotfail
      have hRs : (highStateAt hn G ω i.1 (le_trans i.isLt.le hm_le)).Rstart =
          (highStateAt hn G ω (r.1 * n) (by nlinarith [r.isLt])).R := by
        have hi_eq : i.1 = r.1 * n + i.1 % n := by
          dsimp only [r]; rw [mul_comm]; exact (Nat.div_add_mod i.1 n).symm
        have hcast := highStateAt_Rstart_eq hn G ω r ⟨i.1 % n, Nat.mod_lt i.1 hn⟩
        have hst_eq : highStateAt hn G ω i.1 (le_trans i.isLt.le hm_le) =
            highStateAt hn G ω (r.1 * n + i.1 % n)
              (by have := Nat.mod_lt i.1 hn; nlinarith [r.isLt]) := by
          congr 1
        rw [hst_eq]; exact hcast
      rw [hRs]
      simp only [hnotfail, true_and, le_refl]
    calc
      pmfProb μFull {ω | failLayer j₀ ω ∧ ∀ r : Fin k, r.1 < j₀.1 → ¬ failLayer r ω}
          ≤ pmfProb μFull {ω | (h : ℝ) / 4 ≤ runStepSum upd val (GreedyState.init n)
              (fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm_le⟩)} :=
            pmfProb_mono μFull himp
      _ = pmfProb (pi pStep) {ω' | (h : ℝ) / 4 ≤ runStepSum upd val (GreedyState.init n) ω'} :=
            pmfProb_pi_prefix (pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n))) m hm_le
              {ω' | (h : ℝ) / 4 ≤ runStepSum upd val (GreedyState.init n) ω'}
      _ ≤ Real.exp (-((h : ℝ) / 4 - (Real.exp 1 - 1) * ((h : ℝ) / 16))) :=
            pmfProb_runStepSum_ge_le_exp pStep upd val
              (fun i st x ↦ by dsimp only [val]; split_ifs <;> simp) (GreedyState.init n) hcomp_le
      _ ≤ Real.exp (-(h : ℝ) / 8) := by
            apply Real.exp_le_exp.mpr
            have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            nlinarith [Nat.cast_nonneg (α := ℝ) h]

/-- Compensator bound for the stopped private-edge process across all `k * n` steps. -/
private lemma priv_comp_le {n k h : ℕ} (hn : 1 ≤ n) (hh1 : 1 ≤ h)
    (G : BipartiteGraph n) (T : Fin k → Finset (Fin n)) (P : Finset (Fin n))
    (B a D : ℝ) (ha_pos : 0 < a) (hBa_ge2 : 2 ≤ B * a)
    (hBa_km1 : (B * a) ^ (k - 1) = (n : ℝ) / a ^ 2)
    (hD_le_a : D ≤ a) (hD_nn : 0 ≤ D)
    (hh_ge_half : (n : ℝ) / (2 * a) ≤ (h : ℝ))
    (hG_priv : ∀ u : Fin n, leftDegIn G P u ≤ 1)
    (hG_rob : ∀ (j : Fin k) (R : Finset (Fin n)),
      (3 : ℝ) / 4 * (h : ℝ) ≤ ((T j ∩ R).card : ℝ) →
      ((Finset.univ.filter fun u : Fin n ↦
        (leftDegIn G (T j ∩ R) u : ℝ) < (h : ℝ) * ((B * a) ^ j.1)⁻¹ / 4).card : ℝ) ≤
        D / ((B * a) ^ j.1)⁻¹)
    (ω : HighTape n k 1) :
    let valP : Fin (k * n) → GreedyState n → (Fin 1 → Equiv.Perm (Fin n)) → ℝ := fun i st x ↦
      let r : Fin k := ⟨i.1 / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ i.isLt)⟩
      let u : Fin n := ⟨i.1 % n, Nat.mod_lt i.1 hn⟩
      if (3 : ℝ) / 4 * (h : ℝ) ≤ ((T r ∩ st.Rstart).card : ℝ) ∧
          u ∈ st.L ∧ ∃ v ∈ P, sampleNbr G st.Rstart u (x 0) = some v then 1 else 0
    runStepComp (fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
      (fun i ↦ highStepUpd (k := k) hn G i) valP (GreedyState.init n) ω ≤ 36 * (h : ℝ) := by
  classical
  dsimp only
  have hBa_pos : 0 < B * a := by linarith
  have hpj_pos : ∀ j : Fin k, 0 < ((B * a) ^ j.1)⁻¹ := fun j ↦ inv_pos.mpr (pow_pos hBa_pos j.1)
  let valP : Fin (k * n) → GreedyState n → (Fin 1 → Equiv.Perm (Fin n)) → ℝ := fun i st x ↦
    let r : Fin k := ⟨i.1 / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ i.isLt)⟩
    let u : Fin n := ⟨i.1 % n, Nat.mod_lt i.1 hn⟩
    if (3 : ℝ) / 4 * (h : ℝ) ≤ ((T r ∩ st.Rstart).card : ℝ) ∧
        u ∈ st.L ∧ ∃ v ∈ P, sampleNbr G st.Rstart u (x 0) = some v then 1 else 0
  let pFull : Fin (k * n) → PMF (Fin 1 → Equiv.Perm (Fin n)) :=
    fun _ ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n))
  rw [(high_runStep_eq_sum hn G (k * n) le_rfl valP ω).2]
  let e : Fin k × Fin n ≃ Fin (k * n) :=
    { toFun := fun p ↦ ⟨p.1.1 * n + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
      invFun := fun i ↦ (⟨i.1 / n, Nat.div_lt_of_lt_mul (by nlinarith [i.isLt])⟩,
        ⟨i.1 % n, Nat.mod_lt i.1 hn⟩)
      left_inv := fun ⟨r, u⟩ ↦ by
        ext
        · dsimp only
          rw [mul_comm r.1 n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt u.isLt]; omega
        · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
      right_inv := fun i ↦ by
        ext; dsimp only; rw [mul_comm]; exact Nat.div_add_mod i.1 n }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hroundP : ∀ r : Fin k,
      (∑ u : Fin n, pmfExpect (pFull (e (r, u)))
        (valP (e (r, u)) (highStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le))) ≤
      (4 * (n : ℝ) / (h : ℝ) + D) * (B * a) ^ r.1 := by
    intro r
    set Rr := (highStateAt hn G ω (r.1 * n) (by nlinarith [r.isLt])).R
    by_cases hgood : (3 : ℝ) / 4 * (h : ℝ) ≤ ((T r ∩ Rr).card : ℝ)
    · let exc : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦
        (leftDegIn G (T r ∩ Rr) u : ℝ) < (h : ℝ) * ((B * a) ^ r.1)⁻¹ / 4
      have hexc_card : (exc.card : ℝ) ≤ D / ((B * a) ^ r.1)⁻¹ := hG_rob r Rr hgood
      have hterm : ∀ u : Fin n,
          pmfExpect (pFull (e (r, u)))
            (valP (e (r, u)) (highStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le)) ≤
          if u ∈ exc then 1 else 4 / ((h : ℝ) * ((B * a) ^ r.1)⁻¹) := by
        intro u
        have hmod : (e (r, u)).1 % n = u.1 := by
          dsimp only [e, Equiv.coe_fn_mk]
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
        have hu_eq : (⟨(e (r, u)).1 % n, Nat.mod_lt (e (r, u)).1 hn⟩ : Fin n) = u :=
          Fin.ext hmod
        have hRs : (highStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le).Rstart = Rr :=
          highStateAt_Rstart_eq hn G ω r u
        by_cases hu_exc : u ∈ exc
        · simp only [hu_exc, ↓reduceIte]
          refine (pmfExpect_mono _ fun x ↦ ?_).trans (by rw [pmfExpect_const])
          dsimp only [valP]; split_ifs <;> norm_num
        · simp only [hu_exc, ↓reduceIte]
          have hdeg_ge : (h : ℝ) * ((B * a) ^ r.1)⁻¹ / 4 ≤ (leftDegIn G (T r ∩ Rr) u : ℝ) := by
            simpa [exc] using hu_exc
          have hdeg_Rr : (h : ℝ) * ((B * a) ^ r.1)⁻¹ / 4 ≤ (leftDegIn G Rr u : ℝ) :=
            hdeg_ge.trans (by exact_mod_cast leftDegIn_mono Finset.inter_subset_right u)
          have hdeg_pos : 0 < (leftDegIn G Rr u : ℝ) := by
            have := hpj_pos r; linarith [show 0 < (h : ℝ) * ((B * a) ^ r.1)⁻¹ / 4 by positivity]
          have hne_Rr : (leftNeighborsIn G Rr u).Nonempty := by
            rw [leftDegIn_eq_card] at hdeg_pos
            exact Finset.card_pos.mp (by exact_mod_cast hdeg_pos)
          have hval_le : ∀ x,
              valP (e (r, u)) (highStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le) x ≤
              if u ∈ (highStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le).L ∧
                  ∃ v ∈ P, sampleNbr G Rr u (x 0) = some v then (1 : ℝ) else 0 := by
            intro x; dsimp only [valP]; rw [hu_eq, hRs]
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.2 h2
            · norm_num
            · exact le_rfl
          have h1 := (pmfExpect_mono _ hval_le).trans (by
            have hs := step_prob_target_le G P
              (highStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le) u
            simp only [hRs, hne_Rr, ↓reduceIte] at hs
            exact hs)
          refine h1.trans ?_
          have hnum : (leftDegIn G P u : ℝ) ≤ 1 := by exact_mod_cast hG_priv u
          calc
            (leftDegIn G P u : ℝ) / (leftDegIn G Rr u : ℝ)
                ≤ 1 / (leftDegIn G Rr u : ℝ) := div_le_div_of_nonneg_right hnum hdeg_pos.le
            _ ≤ 1 / ((h : ℝ) * ((B * a) ^ r.1)⁻¹ / 4) :=
                div_le_div_of_nonneg_left (by norm_num)
                  (by have := hpj_pos r; positivity) hdeg_Rr
            _ = 4 / ((h : ℝ) * ((B * a) ^ r.1)⁻¹) := by ring
      calc
        ∑ u : Fin n, pmfExpect (pFull (e (r, u))) _
            ≤ ∑ u : Fin n, (if u ∈ exc then (1 : ℝ) else 4 / ((h : ℝ) * ((B * a) ^ r.1)⁻¹)) :=
              Finset.sum_le_sum fun u _ ↦ hterm u
        _ ≤ ∑ u : Fin n, ((if u ∈ exc then (1 : ℝ) else 0) +
              4 / ((h : ℝ) * ((B * a) ^ r.1)⁻¹)) := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              have hnn : 0 ≤ 4 / ((h : ℝ) * ((B * a) ^ r.1)⁻¹) := by
                have := hpj_pos r; positivity
              split_ifs <;> linarith
        _ = (exc.card : ℝ) + (n : ℝ) * (4 / ((h : ℝ) * ((B * a) ^ r.1)⁻¹)) := by
              rw [Finset.sum_add_distrib, Finset.sum_boole]
              have hfilt : (Finset.univ.filter fun u : Fin n ↦ u ∈ exc) = exc := by ext u; simp
              rw [hfilt]; simp
        _ ≤ D / ((B * a) ^ r.1)⁻¹ + (n : ℝ) * (4 / ((h : ℝ) * ((B * a) ^ r.1)⁻¹)) := by linarith
        _ = (4 * (n : ℝ) / (h : ℝ) + D) * (B * a) ^ r.1 := by
              have hh0 : (h : ℝ) ≠ 0 := by positivity
              have hr0 : (B * a) ^ r.1 ≠ 0 := (pow_pos hBa_pos _).ne'
              field_simp; ring
    · have hzero : ∀ u : Fin n,
          pmfExpect (pFull (e (r, u)))
            (valP (e (r, u)) (highStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le)) = 0 := by
        intro u
        have hdiv : (e (r, u)).1 / n = r.1 := by
          dsimp only [e, Equiv.coe_fn_mk]
          rw [mul_comm r.1 n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt u.isLt]; omega
        have hr_eq : (⟨(e (r, u)).1 / n,
            Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ (e (r, u)).isLt)⟩ : Fin k) = r :=
          Fin.ext hdiv
        have hRs : (highStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le).Rstart = Rr :=
          highStateAt_Rstart_eq hn G ω r u
        have hv0 : valP (e (r, u))
            (highStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le) = fun _ ↦ 0 := by
          funext x; dsimp only [valP]; rw [hr_eq, hRs]
          have hnot : ¬ ((3 : ℝ) / 4 * (h : ℝ) ≤ ((T r ∩ Rr).card : ℝ) ∧
              (⟨(e (r, u)).1 % n, Nat.mod_lt (e (r, u)).1 hn⟩ : Fin n) ∈
                (highStateAt hn G ω (e (r, u)).1 (e (r, u)).isLt.le).L ∧
              ∃ v ∈ P, sampleNbr G Rr ⟨(e (r, u)).1 % n, Nat.mod_lt (e (r, u)).1 hn⟩
                (x 0) = some v) := fun h' ↦ hgood h'.1
          simp only [hnot, ↓reduceIte]
        rw [hv0, pmfExpect_const]
      simp only [hzero, Finset.sum_const_zero]
      positivity
  have hgeom_k : ∑ r : Fin k, (B * a) ^ r.1 ≤ 2 * (B * a) ^ (k - 1) := by
    have hbound_r : ∀ r : Fin k, (B * a) ^ r.1 ≤
        (B * a) ^ (k - 1) * ((1 / 2 : ℝ) ^ (k - 1 - r.1)) := by
      intro r
      have hsplit : (B * a) ^ (k - 1) = (B * a) ^ r.1 * (B * a) ^ (k - 1 - r.1) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit, mul_assoc]
      have hge1 : (1 : ℝ) ≤ (B * a) ^ (k - 1 - r.1) * ((1 / 2 : ℝ) ^ (k - 1 - r.1)) := by
        rw [← mul_pow]; exact one_le_pow₀ (by linarith)
      nlinarith [pow_nonneg hBa_pos.le r.1]
    have hsum_rev : (∑ r : Fin k, ((1 / 2 : ℝ) ^ (k - 1 - r.1))) ≤ 2 := by
      let er : Fin k ≃ Fin k :=
        { toFun := fun r ↦ ⟨k - 1 - r.1, by omega⟩
          invFun := fun d ↦ ⟨k - 1 - d.1, by omega⟩
          left_inv := fun r ↦ Fin.ext (by dsimp; omega)
          right_inv := fun d ↦ Fin.ext (by dsimp; omega) }
      have hreind : (∑ r : Fin k, ((1 / 2 : ℝ) ^ (k - 1 - r.1))) =
          ∑ d : Fin k, ((1 / 2 : ℝ) ^ d.1) :=
        Equiv.sum_comp er fun d : Fin k ↦ ((1 / 2 : ℝ) ^ d.1)
      rw [hreind]
      exact sum_half_pow_le_two k
    calc
      ∑ r : Fin k, (B * a) ^ r.1
          ≤ ∑ r : Fin k, (B * a) ^ (k - 1) * ((1 / 2 : ℝ) ^ (k - 1 - r.1)) :=
            Finset.sum_le_sum fun r _ ↦ hbound_r r
      _ = (B * a) ^ (k - 1) * ∑ r : Fin k, ((1 / 2 : ℝ) ^ (k - 1 - r.1)) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (B * a) ^ (k - 1) * 2 := mul_le_mul_of_nonneg_left hsum_rev (pow_nonneg hBa_pos.le _)
      _ = 2 * (B * a) ^ (k - 1) := by ring
  calc
    ∑ r : Fin k, ∑ u : Fin n, _
        ≤ ∑ r : Fin k, (4 * (n : ℝ) / (h : ℝ) + D) * (B * a) ^ r.1 :=
          Finset.sum_le_sum fun r _ ↦ hroundP r
    _ = (4 * (n : ℝ) / (h : ℝ) + D) * ∑ r : Fin k, (B * a) ^ r.1 := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 * (n : ℝ) / (h : ℝ) + D) * (2 * (B * a) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left hgeom_k (by positivity)
    _ ≤ (9 * a) * (2 * ((n : ℝ) / a ^ 2)) := by
          rw [hBa_km1]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h4nh : 4 * (n : ℝ) / (h : ℝ) ≤ 8 * a := by
            rw [div_le_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_left hh_ge_half (by positivity : (0 : ℝ) ≤ 8 * a)
            have heq : 8 * a * ((n : ℝ) / (2 * a)) = 4 * (n : ℝ) := by field_simp; ring
            linarith
          linarith
    _ = 36 * ((n : ℝ) / (2 * a)) := by field_simp; ring
    _ ≤ 36 * (h : ℝ) := by linarith

/-- Expected matching size bound on a constructed layered tightness graph `G`. -/
private lemma greedy_expect_le_on_layered {n k h : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hh1 : 1 ≤ h)
    (G : BipartiteGraph n) (T : Fin k → Finset (Fin n)) (P : Finset (Fin n))
    (hP_def : P = Finset.univ.filter fun v : Fin n ↦ k * h ≤ v.1)
    (hkh_le_n : k * h ≤ n)
    (hTcard_all : ∀ j : Fin k, (T j).card = h)
    (B a D : ℝ) (hB : B = 1024) (hD : D = 64)
    (ha_pos : 0 < a) (hBa_ge : 128 ≤ B * a) (hBa_km1 : (B * a) ^ (k - 1) = (n : ℝ) / a ^ 2)
    (hD_le_a : D ≤ a) (hD_nn : 0 ≤ D)
    (hh_le : (h : ℝ) ≤ (n : ℝ) / a) (hh_ge_half : (n : ℝ) / (2 * a) ≤ (h : ℝ))
    (hh_ge_sum : 64 * ((k : ℝ) + Real.log (n : ℝ)) ≤ (h : ℝ))
    (ha_def : a = ((n : ℝ) / B ^ (k - 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)))
    (hG_reg : ∀ (j : Fin k) (u : Fin n),
      (leftDegIn G (T j) u : ℝ) ≤ 2 * (h : ℝ) * ((B * a) ^ j.1)⁻¹)
    (hG_rob : ∀ (j : Fin k) (R : Finset (Fin n)),
      (3 : ℝ) / 4 * (h : ℝ) ≤ ((T j ∩ R).card : ℝ) →
      ((Finset.univ.filter fun u : Fin n ↦
        (leftDegIn G (T j ∩ R) u : ℝ) < (h : ℝ) * ((B * a) ^ j.1)⁻¹ / 4).card : ℝ) ≤
        D / ((B * a) ^ j.1)⁻¹)
    (hG_priv : ∀ u : Fin n, leftDegIn G P u ≤ 1) :
    pmfExpect (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n)))
      (fun ω ↦ ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ)) ≤
      131072 * (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hB_pos : 0 < B := by linarith
  have hB_ge1 : (1 : ℝ) ≤ B := by linarith
  have hlogn_pos : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  set μFull : PMF (HighTape n k 1) :=
    pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n))
  -- Define the stopping event: some layer `j : Fin k` has `< 3h/4` remaining vertices at round `j`.
  let failLayer : Fin k → HighTape n k 1 → Prop := fun j ω ↦
    ((T j ∩ (highStateAt hn G ω (j.1 * n) (by nlinarith [j.isLt])).R).card : ℝ) <
      (3 : ℝ) / 4 * (h : ℝ)
  let badExec : Set (HighTape n k 1) := {ω | ∃ j : Fin k, failLayer j ω}
  have hD_le : 4 * D ≤ (1 / 32 : ℝ) * (B * a ^ 2) := by
    have ha1 : 64 ≤ a := by linarith only [hD_le_a, hD]
    rw [hB, hD]; nlinarith only [ha1]
  have hfirst_fail : ∀ j₀ : Fin k,
      pmfProb μFull {ω | failLayer j₀ ω ∧ ∀ r : Fin k, r.1 < j₀.1 → ¬ failLayer r ω} ≤
        Real.exp (-(h : ℝ) / 8) := fun j₀ ↦
    first_fail_layer_prob_le hn hh1 G T hTcard_all B a D hB hD ha_pos (by linarith) hBa_km1 hD_le
      hh_ge_half hG_reg hG_rob j₀
  -- Union bound: `Pr[badExec] ≤ k * exp(-h / 8)`.
  have hbadExec_prob : pmfProb μFull badExec ≤ (k : ℝ) * Real.exp (-(h : ℝ) / 8) := by
    have himp : ∀ ω ∈ badExec,
        ∃ j₀ : Fin k, failLayer j₀ ω ∧ ∀ r : Fin k, r.1 < j₀.1 → ¬ failLayer r ω := by
      intro ω ⟨j, hj⟩
      let S : Finset ℕ := (Finset.univ.filter fun r : Fin k ↦ failLayer r ω).image Fin.val
      have hSne : S.Nonempty := ⟨j.1, Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩⟩
      let m0 := S.min' hSne
      have hm0_mem := Finset.min'_mem S hSne
      rcases Finset.mem_image.mp hm0_mem with ⟨j₀, hj₀, hval⟩
      refine ⟨j₀, (Finset.mem_filter.mp hj₀).2, fun r hr hfr ↦ ?_⟩
      have hrS : r.1 ∈ S := Finset.mem_image.mpr
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfr⟩, rfl⟩
      have hle := Finset.min'_le S r.1 hrS
      omega
    calc
      pmfProb μFull badExec
          ≤ pmfProb μFull (⋃ j₀ ∈ (Finset.univ : Finset (Fin k)),
              {ω | failLayer j₀ ω ∧ ∀ r : Fin k, r.1 < j₀.1 → ¬ failLayer r ω}) := by
            refine pmfProb_mono μFull fun ω hω ↦ ?_
            obtain ⟨j₀, hj₀⟩ := himp ω hω
            exact Set.mem_biUnion (Finset.mem_univ j₀) hj₀
      _ ≤ ∑ j₀ : Fin k,
            pmfProb μFull {ω | failLayer j₀ ω ∧ ∀ r : Fin k, r.1 < j₀.1 → ¬ failLayer r ω} :=
            pmfProb_biUnion_le μFull Finset.univ _
      _ ≤ ∑ _j₀ : Fin k, Real.exp (-(h : ℝ) / 8) :=
            Finset.sum_le_sum fun j₀ _ ↦ hfirst_fail j₀
      _ = (k : ℝ) * Real.exp (-(h : ℝ) / 8) := by simp
  -- Stopped private-edge process over all `k * n` steps.
  let valP : ∀ i : Fin (k * n), GreedyState n → (Fin 1 → Equiv.Perm (Fin n)) → ℝ := fun i st x ↦
    let r : Fin k := ⟨i.1 / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ i.isLt)⟩
    let u : Fin n := ⟨i.1 % n, Nat.mod_lt i.1 hn⟩
    if (3 : ℝ) / 4 * (h : ℝ) ≤ ((T r ∩ st.Rstart).card : ℝ) ∧
        u ∈ st.L ∧ ∃ v ∈ P, sampleNbr G st.Rstart u (x 0) = some v then 1 else 0
  let pFull : Fin (k * n) → PMF (Fin 1 → Equiv.Perm (Fin n)) :=
    fun _ ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n))
  let updFull : ∀ i : Fin (k * n), GreedyState n → (Fin 1 → Equiv.Perm (Fin n)) → GreedyState n :=
    fun i ↦ highStepUpd (k := k) hn G i
  have hcompP_le : ∀ ω : HighTape n k 1,
      runStepComp pFull updFull valP (GreedyState.init n) ω ≤ 36 * (h : ℝ) := fun ω ↦
    priv_comp_le hn hh1 G T P B a D ha_pos (by linarith) hBa_km1 hD_le_a
      hD_nn hh_ge_half hG_priv hG_rob ω
  -- Pointwise bound: on `ω ∉ badExec`, `|M| ≤ k * h + runStepSum`; on `badExec`, `|M| ≤ n`.
  have hM_pointwise : ∀ ω : HighTape n k 1,
      ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ) ≤
        ((k * h : ℕ) : ℝ) + runStepSum updFull valP (GreedyState.init n) ω +
          (if ω ∈ badExec then (n : ℝ) else 0) := by
    intro ω
    by_cases hbad : ω ∈ badExec
    · simp only [hbad, ↓reduceIte]
      have hM_le_n : ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ) ≤ (n : ℝ) := by
        have hM := (highStateAt_inv hn G ω (k * n) le_rfl).1
        have h1 : (highStateAt hn G ω (k * n) le_rfl).M.card ≤ n := by
          have := (card_le_maxMatchingSize_of_isMatching hM).trans (maxMatchingSize_le_n G)
          exact this
        exact_mod_cast h1
      have hsum_nn : 0 ≤ runStepSum updFull valP (GreedyState.init n) ω := by
        rw [(high_runStep_eq_sum hn G (k * n) le_rfl valP ω).1]
        exact Finset.sum_nonneg fun i _ ↦ by dsimp only [valP]; split_ifs <;> norm_num
      linarith [Nat.cast_nonneg (α := ℝ) (k * h)]
    · simp only [hbad, ↓reduceIte, add_zero]
      -- Every matched right vertex is either in `< k * h` (at most `k * h`) or in `P \ R_final`.
      set stFin := highStateAt hn G ω (k * n) le_rfl
      have hinv := highStateAt_inv hn G ω (k * n) le_rfl
      have hM_eq_img : stFin.M.card = (stFin.M.image Prod.snd).card := by
        symm
        refine Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦ ?_
        exact Prod.ext (hinv.1.2.2 e₁.1 e₂.1 e₁.2 h₁ (heq ▸ h₂)) heq
      have hsub : stFin.M.image Prod.snd ⊆
          (Finset.univ.filter fun v : Fin n ↦ v.1 < k * h) ∪ (P \ stFin.R) := by
        intro v hv
        rw [Finset.mem_union]
        by_cases hvlt : v.1 < k * h
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvlt⟩)
        · right
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · rw [hP_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          · rw [hinv.2.2.1, Finset.mem_sdiff]; intro h'; exact h'.2 hv
      have hcard_le : stFin.M.card ≤ k * h + (P \ stFin.R).card := by
        rw [hM_eq_img]
        calc
          (stFin.M.image Prod.snd).card
              ≤ ((Finset.univ.filter fun v : Fin n ↦ v.1 < k * h) ∪ (P \ stFin.R)).card :=
                Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter fun v : Fin n ↦ v.1 < k * h).card + (P \ stFin.R).card :=
                Finset.card_union_le _ _
          _ = k * h + (P \ stFin.R).card := by rw [card_filter_lt_eq n (k * h) hkh_le_n]
      have hcard_r : (stFin.M.card : ℝ) ≤ ((k * h : ℕ) : ℝ) + ((P \ stFin.R).card : ℝ) := by
        exact_mod_cast hcard_le
      refine hcard_r.trans (add_le_add le_rfl ?_)
      rw [(high_runStep_eq_sum hn G (k * n) le_rfl valP ω).1]
      refine (card_removed_le_sample_sum hn G ω (k * n) le_rfl P).trans ?_
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [valP]
      set r : Fin k := ⟨i.1 / n, Nat.div_lt_of_lt_mul (Nat.mul_comm k n ▸ i.isLt)⟩
      have hnotfail : ¬ failLayer r ω := fun hf ↦ hbad ⟨r, hf⟩
      dsimp only [failLayer] at hnotfail; push Not at hnotfail
      have hRs : (highStateAt hn G ω i.1 i.isLt.le).Rstart =
          (highStateAt hn G ω (r.1 * n) (Nat.mul_le_mul_right n r.isLt.le)).R := by
        have hi_eq : i.1 = r.1 * n + i.1 % n := by
          dsimp only [r]; rw [Nat.mul_comm (i.1 / n) n]; exact (Nat.div_add_mod i.1 n).symm
        have hcast := highStateAt_Rstart_eq hn G ω r ⟨i.1 % n, Nat.mod_lt i.1 hn⟩
        have hst_eq : highStateAt hn G ω i.1 i.isLt.le =
            highStateAt hn G ω (r.1 * n + i.1 % n) (hi_eq ▸ i.isLt.le) := by congr 1
        rw [hst_eq]; exact hcast
      rw [hRs]
      simp only [hnotfail, true_and, le_refl]
  -- Take expectations and finish the algebra!
  have hexp_le : pmfExpect μFull (fun ω ↦ ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ)) ≤
      ((k * h : ℕ) : ℝ) + 36 * (h : ℝ) + (n : ℝ) * ((k : ℝ) * Real.exp (-(h : ℝ) / 8)) := by
    have h1 := pmfExpect_mono μFull hM_pointwise
    have hsplit : pmfExpect μFull (fun ω ↦
        ((k * h : ℕ) : ℝ) + runStepSum updFull valP (GreedyState.init n) ω +
          (if ω ∈ badExec then (n : ℝ) else 0)) =
        ((k * h : ℕ) : ℝ) + pmfExpect μFull (runStepSum updFull valP (GreedyState.init n)) +
          (n : ℝ) * pmfProb μFull badExec := by
      rw [pmfExpect_add, pmfExpect_add, pmfExpect_const, pmfProb_eq_expect, ← pmfExpect_smul]
      congr 1; refine pmfExpect_congr_fun _ fun ω ↦ ?_; split_ifs <;> ring
    rw [hsplit] at h1
    have hP_exp : pmfExpect μFull
        (runStepSum updFull valP (GreedyState.init n)) ≤ 36 * (h : ℝ) := by
      rw [pmfExpect_runStepSum_eq_comp pFull updFull valP]
      exact (pmfExpect_mono μFull hcompP_le).trans (by rw [pmfExpect_const])
    have hbad_mul : (n : ℝ) * pmfProb μFull badExec ≤
        (n : ℝ) * ((k : ℝ) * Real.exp (-(h : ℝ) / 8)) :=
      mul_le_mul_of_nonneg_left hbadExec_prob hn_pos.le
    linarith only [h1, hP_exp, hbad_mul]
  -- Bound `n * k * exp(-h / 8) ≤ h`.
  have htail_le : (n : ℝ) * ((k : ℝ) * Real.exp (-(h : ℝ) / 8)) ≤ (h : ℝ) := by
    have hk_le_exp : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith only [Real.add_one_le_exp (k : ℝ)]
    have hn_eq_exp : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
    have hprod_le : (n : ℝ) * ((k : ℝ) * Real.exp (-(h : ℝ) / 8)) ≤ 1 := by
      calc
        (n : ℝ) * ((k : ℝ) * Real.exp (-(h : ℝ) / 8))
            ≤ Real.exp (Real.log (n : ℝ)) * (Real.exp (k : ℝ) * Real.exp (-(h : ℝ) / 8)) := by
              rw [← hn_eq_exp]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hk_le_exp (Real.exp_pos _).le) hn_pos.le
        _ = Real.exp (Real.log (n : ℝ) + (k : ℝ) - (h : ℝ) / 8) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hh_ge_sum, hk_pos, hlogn_pos])
        _ = 1 := Real.exp_zero
    have hh1_r : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    linarith only [hprod_le, hh1_r]
  -- Bound `h ≤ B * n^{k / (k + 1)}`.
  have hh_ub : (h : ℝ) ≤ B * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
    refine hh_le.trans ?_
    have hsplit : a = (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) /
        (B ^ (k - 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by
      rw [ha_def]; exact Real.div_rpow hn_pos.le (pow_nonneg hB_pos.le _) _
    have hnum_le : (B ^ (k - 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) ≤ B := by
      rw [← Real.rpow_natCast B (k - 1), ← Real.rpow_mul hB_pos.le]
      conv_rhs => rw [← Real.rpow_one B]
      refine Real.rpow_le_rpow_of_exponent_le hB_ge1 ?_
      have hkm : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
        have hsub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        linarith only [hsub]
      rw [mul_one_div, div_le_one hk1_pos]; exact hkm
    have hna_eq : (n : ℝ) / a =
        (B ^ (k - 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
      rw [hsplit, div_div_eq_mul_div, mul_comm, mul_div_assoc]
      congr 1
      rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]
      have hexp : (k : ℝ) / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 1 := by field_simp
      rw [hexp, Real.rpow_one]
    rw [hna_eq]
    exact mul_le_mul_of_nonneg_right hnum_le (Real.rpow_nonneg hn_pos.le _)
  -- Combine: `E[|M|] ≤ (k + 37) h ≤ 38 k h ≤ 38 * 1024 k n^{k/(k+1)} ≤ 131072 k n^{k/(k+1)}`.
  have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hcast_kh : ((k * h : ℕ) : ℝ) = (k : ℝ) * (h : ℝ) := by push_cast; rfl
  have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  calc
    pmfExpect μFull (fun ω ↦ ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ))
        ≤ (k : ℝ) * (h : ℝ) + 37 * (h : ℝ) := by linarith only [hexp_le, htail_le, hcast_kh]
    _ ≤ 38 * (k : ℝ) * (h : ℝ) := by nlinarith only [hk1_r, hh_nn]
    _ ≤ 38 * (k : ℝ) * (B * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hh_ub (by positivity)
    _ ≤ 131072 * (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
        have hkn_nn : 0 ≤ (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) :=
          mul_nonneg hk_pos.le (Real.rpow_nonneg hn_pos.le _)
        nlinarith only [hkn_nn, hB]

/-- **Theorem `ub:thm:greedy-tightness`** (`k-round-ub.tex:742`):
There is an absolute constant `C > 0` (`C = 131072`) such that whenever `k ≥ 1`, `n ≥ 1`, and
`n^{1/(k+1)} ≥ C (k + log n)`, there is a bipartite graph `G` with `μ(G) ≥ n / 2` on which the
one-sample (`t = 1`) independent-neighbour greedy algorithm satisfies
`E[|M|] ≤ C * k * n^{k/(k+1)}`. -/
theorem greedy_tightness :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (hn : 1 ≤ n), 1 ≤ k →
      C * ((k : ℝ) + Real.log (n : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) →
      ∃ G : BipartiteGraph n,
        (n : ℝ) / 2 ≤ (maxMatchingSize G : ℝ) ∧
        (indepNbrGreedyHigh (n := n) (k := k) (q := n) hn le_rfl).expectedMatchingSize G ≤
          C * (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
  classical
  refine ⟨131072, by norm_num, fun n k hn hk hcond ↦ ?_⟩
  -- Params: `B = 1024`, `D = 64`, `a = (n / B^{k-1})^{1/(k+1)}`, `h = ⌊n/a⌋`, `p_j = (Ba)^{-j}`.
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hn4 : 4 ≤ n := by
    by_contra hlt
    push Not at hlt
    have hn_le3 : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hrpow : (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) ≤ 3 := by
      have h1 : (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
          (div_le_one_of_le₀ (by linarith) hk1_pos.le)
      rw [Real.rpow_one] at h1
      linarith
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_pos : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (he4.trans h4)
  set B : ℝ := 1024
  set D : ℝ := 64
  set a : ℝ := ((n : ℝ) / B ^ (k - 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1))
  have hB_pos : 0 < B := by dsimp only [B]; norm_num
  have hB_ge1 : (1 : ℝ) ≤ B := by dsimp only [B]; norm_num
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (div_pos hn_pos (pow_pos hB_pos _)) _
  -- Lower bound `a ≥ 128 (k + log n)`.
  have ha_ge : 128 * ((k : ℝ) + Real.log (n : ℝ)) ≤ a := by
    have hsplit : a = (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) /
        (B ^ (k - 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) :=
      Real.div_rpow hn_pos.le (pow_nonneg hB_pos.le _) _
    have hden_le : (B ^ (k - 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) ≤ B := by
      rw [← Real.rpow_natCast B (k - 1), ← Real.rpow_mul hB_pos.le]
      conv_rhs => rw [← Real.rpow_one B]
      refine Real.rpow_le_rpow_of_exponent_le hB_ge1 ?_
      have hkm : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
        have : k - 1 ≤ k := Nat.sub_le k 1
        have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      rw [mul_one_div, div_le_one hk1_pos]
      exact hkm
    rw [hsplit]
    have h1 := div_le_div_of_nonneg_left
      (Real.rpow_nonneg hn_pos.le ((1 : ℝ) / ((k : ℝ) + 1)))
      (Real.rpow_pos_of_pos (pow_pos hB_pos _) _) hden_le
    have h2 : 128 * ((k : ℝ) + Real.log (n : ℝ)) ≤ (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) / B := by
      rw [le_div_iff₀ hB_pos]; dsimp only [B]; linarith
    exact h2.trans h1
  have ha_ge_128k : 128 * (k : ℝ) ≤ a := by linarith
  have ha_ge_128log : 128 * Real.log (n : ℝ) ≤ a := by linarith
  have ha_ge_128 : 128 ≤ a := by
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hBa_ge : 128 ≤ B * a := by dsimp only [B]; nlinarith
  -- Key algebraic identity: `(B * a) ^ (k - 1) = n / a ^ 2` and `n / a = B^{k-1} * a^k`.
  have ha_pow : a ^ (k + 1) = (n : ℝ) / B ^ (k - 1) := by
    rw [← Real.rpow_natCast a (k + 1)]
    dsimp only [a]
    rw [← Real.rpow_mul (div_nonneg hn_pos.le (pow_nonneg hB_pos.le _))]
    have hexp : (1 : ℝ) / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = 1 := by
      push_cast; field_simp
    rw [hexp, Real.rpow_one]
  have hBa_km1 : (B * a) ^ (k - 1) = (n : ℝ) / a ^ 2 := by
    rw [mul_pow]
    have hsplit_pow : a ^ (k + 1) = a ^ (k - 1) * a ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit_pow] at ha_pow
    have hB0 : B ^ (k - 1) ≠ 0 := (pow_pos hB_pos _).ne'
    have ha20 : a ^ 2 ≠ 0 := (pow_pos ha_pos 2).ne'
    rw [eq_div_iff ha20]
    have h1 := (eq_div_iff hB0).mp ha_pow
    linarith
  have hna_ge_a : a ≤ (n : ℝ) / a := by
    have h1 : (1 : ℝ) ≤ (B * a) ^ (k - 1) := one_le_pow₀ (by linarith)
    rw [hBa_km1, one_le_div (pow_pos ha_pos 2)] at h1
    rw [le_div_iff₀ ha_pos]; nlinarith
  -- Layer size `h = ⌊n / a⌋`.
  set h : ℕ := ⌊(n : ℝ) / a⌋₊
  have hh_le : (h : ℝ) ≤ (n : ℝ) / a := Nat.floor_le (by positivity)
  have hh_ge_sub : (n : ℝ) / a - 1 ≤ (h : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) / a)]
  have hh_ge_half : (n : ℝ) / (2 * a) ≤ (h : ℝ) := by
    have hna128 : 128 ≤ (n : ℝ) / a := by linarith
    have : (n : ℝ) / (2 * a) = (n : ℝ) / a / 2 := by ring
    linarith
  have hh_ge_64 : 64 ≤ h := by
    have h64 : (64 : ℝ) ≤ (h : ℝ) := by
      have : (64 : ℝ) ≤ (n : ℝ) / (2 * a) := by
        have hna128 : 128 ≤ (n : ℝ) / a := by linarith
        have : (n : ℝ) / (2 * a) = (n : ℝ) / a / 2 := by ring
        linarith
      linarith
    exact_mod_cast h64
  have hh1 : 1 ≤ h := by omega
  have hkh_le : k * h ≤ n / 2 := by
    have h1 : (k : ℝ) * (h : ℝ) ≤ (n : ℝ) / 128 := by
      calc
        (k : ℝ) * (h : ℝ) ≤ (k : ℝ) * ((n : ℝ) / a) :=
          mul_le_mul_of_nonneg_left hh_le (Nat.cast_nonneg k)
        _ = (n : ℝ) * ((k : ℝ) / a) := by ring
        _ ≤ (n : ℝ) * (1 / 128) := by
              refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
              rw [div_le_div_iff₀ ha_pos (by norm_num)]; linarith
        _ = (n : ℝ) / 128 := by ring
    have h2 : (k * h : ℕ) * 2 ≤ n := by
      have : ((k * h : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  -- Layer probabilities `p j = (B * a) ^ (-j)`.
  let pj : Fin k → ℝ := fun j ↦ ((B * a) ^ j.1)⁻¹
  have hpj_pos : ∀ j : Fin k, 0 < pj j := fun j ↦ inv_pos.mpr (pow_pos (by linarith) _)
  have hpj_le1 : ∀ j : Fin k, pj j ≤ 1 := fun j ↦
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hpj_ge_last : ∀ j : Fin k, ((B * a) ^ (k - 1))⁻¹ ≤ pj j := by
    intro j
    refine inv_anti₀ (pow_pos (by linarith) _) ?_
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hhpj_ge : ∀ j : Fin k, 64 * ((k : ℝ) + Real.log (n : ℝ)) ≤ (h : ℝ) * pj j := by
    intro j
    have hlast : (h : ℝ) * ((B * a) ^ (k - 1))⁻¹ ≥ a / 2 := by
      rw [hBa_km1]
      have heq : (n : ℝ) / (2 * a) * ((n : ℝ) / a ^ 2)⁻¹ = a / 2 := by field_simp
      calc
        a / 2 = (n : ℝ) / (2 * a) * ((n : ℝ) / a ^ 2)⁻¹ := heq.symm
        _ ≤ (h : ℝ) * ((n : ℝ) / a ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hh_ge_half (inv_nonneg.mpr (by positivity))
    have hmono : (h : ℝ) * ((B * a) ^ (k - 1))⁻¹ ≤ (h : ℝ) * pj j :=
      mul_le_mul_of_nonneg_left (hpj_ge_last j) (Nat.cast_nonneg h)
    linarith
  -- Construct good adjacency matrices `E j : Fin n × Fin h → Bool` for each `j : Fin k`.
  have hex_layers : ∀ j : Fin k, ∃ E : Fin n × Fin h → Bool,
      (∀ u : Fin n, ((Finset.univ.filter fun w : Fin h ↦ E (u, w) = true).card : ℝ) ≤
        2 * (h : ℝ) * pj j) ∧
      (∀ W : Finset (Fin h), (3 : ℝ) / 4 * (h : ℝ) ≤ (W.card : ℝ) →
        ((Finset.univ.filter fun u : Fin n ↦
          ((W.filter fun w ↦ E (u, w) = true).card : ℝ) < (h : ℝ) * pj j / 4).card : ℝ) ≤
          D / pj j) := fun j ↦
    exists_good_layer hn4 hh1 (hpj_pos j) (hpj_le1 j) (by linarith [hhpj_ge j])
  let E : Fin k → Fin n × Fin h → Bool := fun j ↦ (hex_layers j).choose
  have hE_reg : ∀ (j : Fin k) (u : Fin n),
      ((Finset.univ.filter fun w : Fin h ↦ E j (u, w) = true).card : ℝ) ≤ 2 * (h : ℝ) * pj j :=
    fun j ↦ (hex_layers j).choose_spec.1
  have hE_rob : ∀ (j : Fin k) (W : Finset (Fin h)), (3 : ℝ) / 4 * (h : ℝ) ≤ (W.card : ℝ) →
      ((Finset.univ.filter fun u : Fin n ↦
        ((W.filter fun w ↦ E j (u, w) = true).card : ℝ) < (h : ℝ) * pj j / 4).card : ℝ) ≤
        D / pj j :=
    fun j ↦ (hex_layers j).choose_spec.2
  -- Partition `Fin n` (right side) into layers `T j` (`j*h .. (j+1)*h - 1`) and private set `P`.
  have hkh_le_n : k * h ≤ n := hkh_le.trans (Nat.div_le_self n 2)
  let T : Fin k → Finset (Fin n) := fun j ↦
    Finset.univ.filter fun v : Fin n ↦ j.1 * h ≤ v.1 ∧ v.1 < (j.1 + 1) * h
  let P : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ k * h ≤ v.1
  -- Define `G`: dense layers `E j` on `L × T j`, and private matching `(v, v)` on `P`.
  let G : BipartiteGraph n := fun e ↦
    if hv : e.2.1 < k * h then
      E ⟨e.2.1 / h, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hv)⟩
        (e.1, ⟨e.2.1 % h, Nat.mod_lt e.2.1 hh1⟩)
    else
      decide (e.1 = e.2)
  -- Helper: mapping `Fin h ≃ T j` via `w ↦ j * h + w`.
  let embT : ∀ j : Fin k, Fin h → Fin n := fun j w ↦
    ⟨j.1 * h + w.1, by
      have : j.1 * h + w.1 < (j.1 + 1) * h := by nlinarith [w.isLt]
      exact lt_of_lt_of_le this (le_trans (Nat.mul_le_mul_right h j.isLt) hkh_le_n)⟩
  have hembT_mem : ∀ (j : Fin k) (w : Fin h), embT j w ∈ T j := fun j w ↦ by
    simp only [T, embT, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · omega
    · nlinarith [w.isLt]
  have hembT_G : ∀ (j : Fin k) (u : Fin n) (w : Fin h), G (u, embT j w) = E j (u, w) := by
    intro j u w
    have hlt : (embT j w).1 < k * h := by
      dsimp only [embT]
      have : j.1 * h + w.1 < (j.1 + 1) * h := by nlinarith [w.isLt]
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right h j.isLt)
    simp only [G, hlt, ↓reduceDIte]
    have hdiv : (j.1 * h + w.1) / h = j.1 := by
      rw [mul_comm j.1 h, Nat.mul_add_div (by omega : 0 < h), Nat.div_eq_of_lt w.isLt]; omega
    have hmod : (j.1 * h + w.1) % h = w.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt w.isLt]
    have hj_eq : (⟨(embT j w).1 / h, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)⟩ : Fin k) =
        j := Fin.ext hdiv
    have hw_eq : (⟨(embT j w).1 % h, Nat.mod_lt (embT j w).1 hh1⟩ : Fin h) = w := Fin.ext hmod
    rw [hj_eq, hw_eq]
  -- Translate regularity & robustness to `leftDegIn G`.
  have hG_reg : ∀ (j : Fin k) (u : Fin n), (leftDegIn G (T j) u : ℝ) ≤ 2 * (h : ℝ) * pj j := by
    intro j u
    have hcard : (leftNeighborsIn G (T j) u).card =
        (Finset.univ.filter fun w : Fin h ↦ E j (u, w) = true).card := by
      refine Finset.card_bij (fun v _ ↦ ⟨v.1 % h, Nat.mod_lt v.1 hh1⟩) ?_ ?_ ?_
      · intro v hv
        rw [mem_leftNeighborsIn] at hv
        have hvT := (Finset.mem_filter.mp hv.1).2
        have hveq : embT j ⟨v.1 % h, Nat.mod_lt v.1 hh1⟩ = v := by
          ext; dsimp only [embT]
          have hdiv : v.1 / h = j.1 := Nat.div_eq_of_lt_le hvT.1 hvT.2
          have hda := Nat.div_add_mod v.1 h
          rw [hdiv, mul_comm] at hda; exact hda
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hembT_G, hveq]
        exact hv.2
      · intro v₁ hv₁ v₂ hv₂ heq
        have hv₁T := (Finset.mem_filter.mp (mem_leftNeighborsIn.mp hv₁).1).2
        have hv₂T := (Finset.mem_filter.mp (mem_leftNeighborsIn.mp hv₂).1).2
        have hmod : v₁.1 % h = v₂.1 % h := congrArg Fin.val heq
        have hd₁ : v₁.1 / h = j.1 := Nat.div_eq_of_lt_le hv₁T.1 hv₁T.2
        have hd₂ : v₂.1 / h = j.1 := Nat.div_eq_of_lt_le hv₂T.1 hv₂T.2
        have ha₁ := Nat.div_add_mod v₁.1 h
        have ha₂ := Nat.div_add_mod v₂.1 h
        rw [hd₁] at ha₁; rw [hd₂] at ha₂
        ext; omega
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine ⟨embT j w, mem_leftNeighborsIn.mpr ⟨hembT_mem j w, by rw [hembT_G]; exact hw.2⟩, ?_⟩
        ext; dsimp only [embT]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt w.isLt]
    rw [leftDegIn_eq_card, hcard]
    exact hE_reg j u
  have hG_rob : ∀ (j : Fin k) (R : Finset (Fin n)),
      (3 : ℝ) / 4 * (h : ℝ) ≤ ((T j ∩ R).card : ℝ) →
      ((Finset.univ.filter fun u : Fin n ↦
        (leftDegIn G (T j ∩ R) u : ℝ) < (h : ℝ) * pj j / 4).card : ℝ) ≤ D / pj j := by
    intro j R hR
    let W : Finset (Fin h) := Finset.univ.filter fun w : Fin h ↦ embT j w ∈ R
    have hW_card : W.card = (T j ∩ R).card := by
      refine Finset.card_bij (fun w _ ↦ embT j w) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_inter.mpr ⟨hembT_mem j w, (Finset.mem_filter.mp hw).2⟩
      · intro w₁ _ w₂ _ heq
        have hval := congrArg Fin.val heq; dsimp only [embT] at hval; ext; omega
      · intro v hv
        rw [Finset.mem_inter] at hv
        have hvT := (Finset.mem_filter.mp hv.1).2
        have hveq : embT j ⟨v.1 % h, Nat.mod_lt v.1 hh1⟩ = v := by
          ext; dsimp only [embT]
          have hdiv : v.1 / h = j.1 := Nat.div_eq_of_lt_le hvT.1 hvT.2
          have hda := Nat.div_add_mod v.1 h
          rw [hdiv, mul_comm] at hda; exact hda
        exact ⟨⟨v.1 % h, Nat.mod_lt v.1 hh1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hveq.symm ▸ hv.2⟩, hveq⟩
    have hdeg_eq : ∀ u : Fin n,
        leftDegIn G (T j ∩ R) u = (W.filter fun w ↦ E j (u, w) = true).card := by
      intro u
      rw [leftDegIn_eq_card]
      refine Finset.card_bij (fun v _ ↦ ⟨v.1 % h, Nat.mod_lt v.1 hh1⟩) ?_ ?_ ?_
      · intro v hv
        rw [mem_leftNeighborsIn, Finset.mem_inter] at hv
        have hvT := (Finset.mem_filter.mp hv.1.1).2
        have hveq : embT j ⟨v.1 % h, Nat.mod_lt v.1 hh1⟩ = v := by
          ext; dsimp only [embT]
          have hdiv : v.1 / h = j.1 := Nat.div_eq_of_lt_le hvT.1 hvT.2
          have hda := Nat.div_add_mod v.1 h
          rw [hdiv, mul_comm] at hda; exact hda
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hveq.symm ▸ hv.1.2⟩, ?_⟩
        rw [← hembT_G, hveq]; exact hv.2
      · intro v₁ hv₁ v₂ hv₂ heq
        have hv₁T := (Finset.mem_filter.mp (Finset.mem_inter.mp
          (mem_leftNeighborsIn.mp hv₁).1).1).2
        have hv₂T := (Finset.mem_filter.mp (Finset.mem_inter.mp
          (mem_leftNeighborsIn.mp hv₂).1).1).2
        have hmod : v₁.1 % h = v₂.1 % h := congrArg Fin.val heq
        have hd₁ : v₁.1 / h = j.1 := Nat.div_eq_of_lt_le hv₁T.1 hv₁T.2
        have hd₂ : v₂.1 / h = j.1 := Nat.div_eq_of_lt_le hv₂T.1 hv₂T.2
        have ha₁ := Nat.div_add_mod v₁.1 h
        have ha₂ := Nat.div_add_mod v₂.1 h
        rw [hd₁] at ha₁; rw [hd₂] at ha₂
        ext; omega
      · intro w hw
        rw [Finset.mem_filter] at hw
        have hwR : embT j w ∈ R := (Finset.mem_filter.mp hw.1).2
        refine ⟨embT j w, mem_leftNeighborsIn.mpr
          ⟨Finset.mem_inter.mpr ⟨hembT_mem j w, hwR⟩, by rw [hembT_G]; exact hw.2⟩, ?_⟩
        ext; dsimp only [embT]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt w.isLt]
    simp_rw [hdeg_eq]
    exact hE_rob j W (by rw [hW_card]; exact hR)
  have hG_priv : ∀ u : Fin n, leftDegIn G P u ≤ 1 := by
    intro u
    rw [leftDegIn_eq_card]
    refine (Finset.card_le_card (t := ({u} : Finset (Fin n))) ?_).trans (by simp)
    intro v hv
    rw [mem_leftNeighborsIn] at hv
    have hge : k * h ≤ v.1 := (Finset.mem_filter.mp hv.1).2
    have hnot : ¬ (v.1 < k * h) := by omega
    have huv := hv.2
    simp only [G, hnot, ↓reduceDIte, decide_eq_true_eq] at huv
    simp [huv]
  -- Part 1: `μ(G) ≥ n / 2` via the private matching `{(v, v) | v ∈ P}`.
  have hmu_ge : (n : ℝ) / 2 ≤ (maxMatchingSize G : ℝ) := by
    let MP : Finset (Fin n × Fin n) := P.image fun v ↦ (v, v)
    have hMP : IsMatching G MP := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨v, hvP, rfl⟩
        have hnot : ¬ (v.1 < k * h) := by have := (Finset.mem_filter.mp hvP).2; omega
        simp [G, hnot]
      · intro u v₁ v₂ h₁ h₂
        rcases Finset.mem_image.mp h₁ with ⟨w₁, _, heq₁⟩
        rcases Finset.mem_image.mp h₂ with ⟨w₂, _, heq₂⟩
        have e1 := Prod.mk.inj heq₁; have e2 := Prod.mk.inj heq₂
        rw [← e1.2, e1.1, ← e2.1, e2.2]
      · intro u₁ u₂ v h₁ h₂
        rcases Finset.mem_image.mp h₁ with ⟨w₁, _, heq₁⟩
        rcases Finset.mem_image.mp h₂ with ⟨w₂, _, heq₂⟩
        have e1 := Prod.mk.inj heq₁; have e2 := Prod.mk.inj heq₂
        rw [← e1.1, e1.2, ← e2.2, e2.1]
    have hMP_card : MP.card = n - k * h := by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ (Prod.mk.inj hab).1)]
      have hP_card : P.card = n - k * h := by
        have hcomp : P = Finset.univ \ (Finset.univ.filter fun v : Fin n ↦ v.1 < k * h) := by
          ext v; simp [P]
        rw [hcomp, Finset.card_sdiff]
        have hsub : (Finset.univ.filter fun v : Fin n ↦ v.1 < k * h) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin]
        rw [card_filter_lt_eq n (k * h) hkh_le_n]
      exact hP_card
    have hle := card_le_maxMatchingSize_of_isMatching hMP
    rw [hMP_card] at hle
    have hhalf : n ≤ 2 * (n - k * h) := by omega
    have hhalf_r : (n : ℝ) ≤ 2 * ((n - k * h : ℕ) : ℝ) := by exact_mod_cast hhalf
    have hle_r : ((n - k * h : ℕ) : ℝ) ≤ (maxMatchingSize G : ℝ) := by exact_mod_cast hle
    linarith
  refine ⟨G, hmu_ge, ?_⟩
  -- Part 2: Bound `expectedSize` of `indepNbrGreedyHigh` (`t = 1`) on `G`.
  set μFull : PMF (HighTape n k 1) :=
    pi fun _ : Fin (k * n) ↦ pi fun _ : Fin 1 ↦ uniformOfFintype (Equiv.Perm (Fin n))
  have hexp_eq :
      (indepNbrGreedyHigh (n := n) (k := k) (q := n) hn le_rfl).expectedMatchingSize G =
        pmfExpect μFull (fun ω ↦ ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ)) := by
    rw [RandDemandAlg.expectedMatchingSize_eq, indepNbrGreedyHigh_dist]
    have h1 : pmfExpect (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin (n / n) ↦
          uniformOfFintype (Equiv.Perm (Fin n)))
          (fun ω ↦ (validMatchingSize G
            (((indepNbrGreedyHigh (n := n) (k := k) (q := n) hn le_rfl).alg ω).eval G) : ℝ)) =
        pmfExpect (pi fun _ : Fin (k * n) ↦ pi fun _ : Fin (n / n) ↦
          uniformOfFintype (Equiv.Perm (Fin n)))
          (fun ω ↦ ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ)) := by
      congr 1; funext ω
      rw [indepNbrGreedyHigh_alg, DetDemandAlg.eval_weakenBudget]
      have h0 : highStateAt hn G ω (0 * n) (by omega) = GreedyState.init n := by
        simpa using highStateAt_zero hn G ω (by omega)
      rw [← h0, highDetAlgCore_eval_eq_highStateAt hn G ω k 0 (Nat.zero_add k),
        validMatchingSize_eq_card (highStateAt_inv hn G ω (k * n) le_rfl).1]
    rw [h1]
    have ht1 : n / n = 1 := Nat.div_self hn
    generalize n / n = t at ht1 ⊢
    subst ht1
    rfl
  rw [hexp_eq]
  have hTcard_all : ∀ j : Fin k, (T j).card = h := by
    intro j
    trans (Finset.univ : Finset (Fin h)).card
    · refine Finset.card_bij (fun v _ ↦ ⟨v.1 % h, Nat.mod_lt v.1 hh1⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        have hv₁T := (Finset.mem_filter.mp hv₁).2
        have hv₂T := (Finset.mem_filter.mp hv₂).2
        have hmod : v₁.1 % h = v₂.1 % h := congrArg Fin.val heq
        have hd₁ : v₁.1 / h = j.1 := Nat.div_eq_of_lt_le hv₁T.1 (by nlinarith [hv₁T.2])
        have hd₂ : v₂.1 / h = j.1 := Nat.div_eq_of_lt_le hv₂T.1 (by nlinarith [hv₂T.2])
        have ha₁ := Nat.div_add_mod v₁.1 h
        have ha₂ := Nat.div_add_mod v₂.1 h
        rw [hd₁] at ha₁; rw [hd₂] at ha₂
        ext; omega
      · intro w _
        exact ⟨embT j w, hembT_mem j w, by
          ext; dsimp only [embT]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt w.isLt]⟩
    · simp
  have hh_ge_sum : 64 * ((k : ℝ) + Real.log (n : ℝ)) ≤ (h : ℝ) := by
    have h1 := hhpj_ge ⟨0, hk⟩
    have hp0 : pj ⟨0, hk⟩ = 1 := by dsimp only [pj]; rw [pow_zero, inv_one]
    rw [hp0, mul_one] at h1
    exact h1
  exact greedy_expect_le_on_layered hn hk hh1 G T P rfl hkh_le_n hTcard_all B a D rfl rfl
    ha_pos hBa_ge hBa_km1 (by dsimp only [D]; linarith) (by dsimp only [D]; positivity)
    hh_le hh_ge_half hh_ge_sum rfl hG_reg hG_rob hG_priv

end Papers.arxiv_2610_18777
