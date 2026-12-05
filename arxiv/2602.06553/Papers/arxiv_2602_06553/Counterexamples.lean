module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Bérczi, "Evolving Ranking
   Functions for Canonical Blow-Ups in Positive Characteristic", arXiv:2602.06553 (v1),
   https://arxiv.org/abs/2602.06553v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2602_06553.Features
/-! # Section 7 Counterexamples: Clean Lexicographic Tuple and Discretized Ranker
Formalizes Sections 7.1–7.2 and Appendix B.1–B.2 of
Gergely Bérczi, *Evolving Ranking Functions for Canonical Blow-Ups in Positive Characteristic*
(`arXiv:2602.06553v1`). -/
public section
noncomputable section
namespace Papers.arxiv_2602_06553
open MvPolynomial

/-- Two-argument arctangent $\mathrm{atan2}(y, x) \in (-\pi, \pi]$ via `Complex.arg`. -/
def atan2Real (y x : ℝ) : ℝ := Complex.arg ⟨x, y⟩
theorem atan2Real_def (y x : ℝ) : atan2Real y x = Complex.arg ⟨x, y⟩ := (rfl)
@[simp] theorem atan2Real_zero_zero : atan2Real 0 0 = 0 := Complex.arg_zero
theorem atan2Real_pos_right {y x : ℝ} (hx : 0 < x) :
    atan2Real y x = Real.arcsin (y / √(x ^ 2 + y ^ 2)) := by
  rw [atan2Real_def, Complex.arg_of_re_nonneg (by simpa using hx.le)]; congr 1
  simp [Complex.norm_def, Complex.normSq_apply, sq]
/-- Five-component evolved vector `(c_1, c_2, c_3, c_4, c_5)` of Section 7.1 / Appendix B.1. -/
def rLexRaw (f : Fin 26 → ℝ) : Fin 5 → ℝ := fun i ↦ match i.val with
  | 0 => if f 9 = 1 then 0 else f 0 + 0.25 | 1 => f 14
  | 2 => 50 * Real.tanh ((f 21 + 0.1 * f 19 + 0.05 * f 20 + f 10 -
      (1 - f 23) * (1 + f 22 / 5) + (-5 * atan2Real (f 24 / 10) (f 21 / 25))) / 5)
  | 3 => 0.15 * f 1 - 1.5 * f 7 - Real.exp (0.1 * f 25) + 0.2 * f 8
  | _ => 0.5 * f 5 + 0.5 * f 18 - 0.1 * f 4
@[simp] theorem rLexRaw_0 (f : Fin 26 → ℝ) :
    rLexRaw f 0 = if f 9 = 1 then 0 else f 0 + 0.25 := (rfl)
@[simp] theorem rLexRaw_1 (f : Fin 26 → ℝ) : rLexRaw f 1 = f 14 := (rfl)
@[simp] theorem rLexRaw_2 (f : Fin 26 → ℝ) : rLexRaw f 2 = let J := (1 - f 23) * (1 + f 22 / 5)
    50 * Real.tanh ((f 21 + 0.1 * f 19 + 0.05 * f 20 + f 10 - J +
      (-5 * atan2Real (f 24 / 10) (f 21 / 25))) / 5) := (rfl)
@[simp] theorem rLexRaw_3 (f : Fin 26 → ℝ) :
    rLexRaw f 3 = 0.15 * f 1 - 1.5 * f 7 - Real.exp (0.1 * f 25) + 0.2 * f 8 := (rfl)
@[simp] theorem rLexRaw_4 (f : Fin 26 → ℝ) :
    rLexRaw f 4 = 0.5 * f 5 + 0.5 * f 18 - 0.1 * f 4 := (rfl)
/-- Scalarized two-component ranker $\mathcal{R}(x) = (c_1(x), c_{\mathrm{combined}}(x))$. -/
def rCombined (f : Fin 26 → ℝ) : Lex (Fin 2 → ℝ) := toLex ![rLexRaw f 0,
  284669250 * rLexRaw f 1 + 5581750 * rLexRaw f 2 + 250 * rLexRaw f 3 + rLexRaw f 4]
theorem rCombined_def (f : Fin 26 → ℝ) : rCombined f = toLex ![rLexRaw f 0,
    284669250 * rLexRaw f 1 + 5581750 * rLexRaw f 2 + 250 * rLexRaw f 3 + rLexRaw f 4] := (rfl)
@[simp] theorem ofLex_rCombined_0 (f : Fin 26 → ℝ) : rCombined f 0 = rLexRaw f 0 := (rfl)
@[simp] theorem ofLex_rCombined_1 (f : Fin 26 → ℝ) : rCombined f 1 =
    284669250 * rLexRaw f 1 + 5581750 * rLexRaw f 2 + 250 * rLexRaw f 3 + rLexRaw f 4 := (rfl)
/-- Five-component lexicographic ranker $\mathcal{R}_{\mathrm{lex}}$ (`\eqref{rlex}`). -/
def rLex (f : Fin 26 → ℝ) : Lex (Fin 5 → ℝ) := toLex (rLexRaw f)
theorem rLex_def (f : Fin 26 → ℝ) : rLex f = toLex (rLexRaw f) := (rfl)
@[simp] theorem ofLex_rLex (f : Fin 26 → ℝ) (i : Fin 5) : rLex f i = rLexRaw f i := (rfl)
private theorem pos_add_quarter (n : ℕ) : (0 : ℝ) < n + 0.25 := by positivity
/-- Monomial-phase leading-rank normalization for `rCombined` on simulator states. -/
theorem rCombined_monomial_norm (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) :
    (featureVec p S 9 = 1 → ofLex (rCombined (featureVec p S)) 0 = 0) ∧
      (featureVec p S 9 = 0 → 0 < ofLex (rCombined (featureVec p S)) 0) :=
  ⟨fun h ↦ by simp [h], fun h ↦ by simp [h, featureVec_0, pos_add_quarter]⟩
/-- Monomial-phase leading-rank normalization for `rLex` on simulator states. -/
theorem rLex_monomial_norm (p : ℕ) {n : ℕ} (S : TaggedHypersurface n) :
    (featureVec p S 9 = 1 → ofLex (rLex (featureVec p S)) 0 = 0) ∧
      (featureVec p S 9 = 0 → 0 < ofLex (rLex (featureVec p S)) 0) :=
  ⟨fun h ↦ by simp [h], fun h ↦ by simp [h, featureVec_0, pos_add_quarter]⟩

private abbrev PermBnd {n : ℕ} (S₁ S₂ : TaggedHypersurface n) : Prop :=
  S₁.monomials.Perm S₂.monomials ∧ S₁.boundary = S₂.boundary
private abbrev z3 : String × (Fin 4 →₀ ℕ) := (tagPureZ, mkExp4 0 0 0 3)
private abbrev pb4 (a b c : ℕ) : String × (Fin 4 →₀ ℕ) := (tagPureBase, mkExp4 a b c 0)
private abbrev mx4 (a b c d : ℕ) : String × (Fin 4 →₀ ℕ) := (tagMixed, mkExp4 a b c d)
private theorem lex_lt_01 {m : ℕ} {α : Type*} [LinearOrder α] {x y : Lex (Fin (m + 2) → α)}
    (h0 : ofLex x 0 = ofLex y 0) (h1 : ofLex x 1 < ofLex y 1) : x < y :=
  ⟨1, fun j hj ↦ (Fin.ext (Nat.lt_one_iff.mp hj) : j = 0) ▸ h0, h1⟩
private def lMin {β : Type*} [LinearOrder β] (d : β) : List β → β
  | [] => d | b :: bs => bs.foldr min b
private theorem foldr_min_eq_inf' {α β : Type*} [DecidableEq α] [LinearOrder β] (g : α → β)
    (x : α) : ∀ xs : List α, (xs.map g).foldr min (g x) =
      (x :: xs).toFinset.inf' ⟨x, List.mem_toFinset.mpr List.mem_cons_self⟩ g
  | [] => by simp
  | y :: ys => by
    have h1 : (x :: y :: ys).toFinset = insert y (x :: ys).toFinset := by
      ext z; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]; tauto
    rw [List.map_cons, List.foldr_cons, foldr_min_eq_inf' g x ys,
      Finset.inf'_congr (by simp) h1 fun _ _ ↦ rfl, Finset.inf'_insert]; simp
private theorem dite_inf'_eq_lMin {α β : Type*} [DecidableEq α] [LinearOrder β] (s : Finset α)
    (g : α → β) (d : β) (l : List α) (hs : l.toFinset = s) :
    (if h : s.Nonempty then s.inf' h g else d) = lMin d (l.map g) := by
  subst hs; cases l with | nil => simp [lMin] | cons x xs =>
    simp only [show (x :: xs).toFinset.Nonempty by simp, ↓reduceDIte, lMin]
    exact (foldr_min_eq_inf' g x xs).symm
private theorem exc_list {n : ℕ} (S : TaggedHypersurface n) : excExponent S =
    if S.monomials.any (fun p ↦ isPureZExponent p.2) then
      lMin 0 ((S.monomials.filter fun p ↦ isPureZExponent p.2).map fun p ↦ p.2 (Fin.last n))
    else lMin 0 (S.monomials.map (expDeg ∘ Prod.snd)) := by
  rw [excExponent_eq_ite_any, ordZ_eq_foldr, ordProxy_eq_foldr]; split_ifs
  · cases (S.monomials.filter fun p ↦ isPureZExponent p.2).map fun p ↦ p.2 (Fin.last n) <;> rfl
  · cases S.monomials.map (expDeg ∘ Prod.snd) <;> rfl
private theorem f1_list {n : ℕ} (S : TaggedHypersurface n) : feat1ElimOrder S = lMin 0
    (((S.monomials.map Prod.snd).filter fun e ↦ decide (e (Fin.last n) = 0)).map expDeg) :=
  (feat1ElimOrder_def S).trans
    (dite_inf'_eq_lMin _ _ 0 _ (by ext e; simp [baseExponentSet_def, exponentSet_def]))
private def ts3 (b : Fin 4 → ℕ) (e : Fin 4 →₀ ℕ) : ℝ :=
  (((e 0 - b 0) + (e 1 - b 1) + (e 2 - b 2) : ℕ) : ℝ) / (if 0 < e 3 then (e 3 : ℝ) else 3)
private theorem mk4_z3_iff (a b c d : ℕ) : mkExp4 a b c d = Finsupp.single 3 3 ↔
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 3 := by simp [Finsupp.ext_iff, Fin.forall_fin_succ]
private theorem f14_of3 {S : TaggedHypersurface 3} (hf0 : feat0MaxOrder S = 3) :
    feat14WeightedOrder S = lMin 0 (((S.monomials.map Prod.snd).filter
      fun e ↦ decide (e ≠ mkExp4 0 0 0 3)).map (ts3 S.boundary)) := by
  rw [feat14WeightedOrder_def, hf0, show Finsupp.single (Fin.last 3) 3 = mkExp4 0 0 0 3 from
    ((mk4_z3_iff 0 0 0 3).mpr ⟨rfl, rfl, rfl, rfl⟩).symm, show weightedTermScore S =
    ts3 S.boundary from funext fun e ↦ by
      rw [weightedTermScore_def, hf0, residualBaseDeg_def, Fin.sum_univ_three]
      simp only [ts3, show (Fin.last 3 : Fin 4) = 3 from rfl, Nat.zero_lt_succ, ↓reduceIte]
      split_ifs <;> simp]
  exact dite_inf'_eq_lMin _ _ 0 _ (by ext e; simp [exponentSet_def, and_comm])
private theorem minBase_card {n : ℕ} {S : TaggedHypersurface n}
    (hnodup : (S.monomials.map Prod.snd).Nodup) : (minBaseExponentSet S).card =
      ((S.monomials.map Prod.snd).filter
        fun e ↦ decide (e (Fin.last n) = 0 ∧ expDeg e = feat1ElimOrder S)).length := by
  rw [← List.toFinset_card_of_nodup (hnodup.filter _)]; congr 1; ext e
  simp [minBaseExponentSet_def, baseExponentSet_def, exponentSet_def, and_assoc]
private theorem not_mono_z3 {S : TaggedHypersurface 3} (hp : z3 ∈ S.monomials) :
    ¬ IsMonomialPhase S := fun h ↦ absurd ((isMonomialPhase_iff S).mp h |>.1 _ hp) (by simp)
private theorem not_mono_of_feat_eq {S R : TaggedHypersurface 3}
    (h : featureVec 3 S = featureVec 3 R) (hn : ¬ IsMonomialPhase R) : ¬ IsMonomialPhase S := by
  rw [← feat9MonomialPhase_eq_zero_iff, ← Nat.cast_eq_zero (R := ℝ), ← featureVec_9 3, h,
    featureVec_9, Nat.cast_eq_zero, feat9MonomialPhase_eq_zero_iff]; exact hn
private theorem exc_perm {n : ℕ} {S₁ S₂ : TaggedHypersurface n}
    (hperm : S₁.monomials.Perm S₂.monomials) : excExponent S₁ = excExponent S₂ := by
  have h : exponentSet S₁ = exponentSet S₂ := by ext e; simp [mem_exponentSet_iff, hperm.mem_iff]
  simp only [excExponent_def, ordZ_def, ordProxy_def, pureZExponentSet_def, h]
private theorem step_perm {n : ℕ} {S₁ S₂ : TaggedHypersurface n} (hSR : PermBnd S₁ S₂)
    (hcen : selectCenter S₁ = selectCenter S₂) : PermBnd (simulatorStep S₁) (simulatorStep S₂) :=
  ⟨by simpa only [simulatorStep_def, rewriteMonomials_def, hcen, exc_perm hSR.1] using
    hSR.1.filterMap _, by simp [simulatorStep_def, hcen, exc_perm hSR.1, hSR.2]⟩
private theorem cen_congr_pb {S₁ S₂ : TaggedHypersurface 3}
    (hperm : S₁.monomials.Perm S₂.monomials) {t₀ : String} {e₀ : Fin 4 →₀ ℕ} {j : Fin 3}
    (hmem : (t₀, e₀) ∈ S₂.monomials) (hp : isPureBaseExponent e₀ = true := by simp)
    (hj : 0 < e₀ j.castSucc := by simp) (hmax : ∀ p ∈ S₂.monomials,
      isPureBaseExponent p.2 = true → p.2 ≠ e₀ → expDeg p.2 < e₀ j.castSucc) :
    selectCenter S₁ = selectCenter S₂ := by
  have h1 {R : TaggedHypersurface 3} (hR : R.monomials.Perm S₂.monomials) :=
    selectCenter_of_pureBase (mem_exponentSet_iff.mpr ⟨t₀, hR.mem_iff.mpr hmem⟩) hp hj
      fun e he hq hne ↦ (mem_exponentSet_iff.mp he).elim fun t ht ↦
        hmax (t, e) (hR.mem_iff.mp ht) hq hne
  rw [h1 hperm, h1 List.Perm.rfl]
private theorem step_cen {S S' : TaggedHypersurface 3} {j : Fin 3} (hexc : excExponent S = 3)
    (hcen : selectCenter S = .baseElim j) (hms : rewriteMonomials j.castSucc 3 S.monomials =
      S'.monomials) (hbnd : ∀ u : Fin 4, updateBoundary S.boundary (.baseElim j) 3 u =
      S'.boundary u) : simulatorStep S = S' := by
  rw [simulatorStep_def, hcen, hexc, BlowupCenter.chartVar_baseElim]
  exact TaggedHypersurface.ext hms (funext hbnd)
private theorem rb_congr {Γ : Type*} [LinearOrder Γ] {S₁ S₂ : TaggedHypersurface 3}
    (R : (Fin 26 → ℝ) → Γ) {N k : ℕ} (hk : k ≤ N) (hfeat : ∀ j ≤ N,
      featureVec 3 (simulatorTrajectory S₁ j) = featureVec 3 (simulatorTrajectory S₂ j)) :
    runningBest R (fun j ↦ featureVec 3 (simulatorTrajectory S₁ j)) k =
      runningBest R (fun j ↦ featureVec 3 (simulatorTrajectory S₂ j)) k := le_antisymm
  (le_runningBest_iff.mpr fun i hi ↦ (hfeat i (hi.trans hk)) ▸ runningBest_le_apply hi)
  (le_runningBest_iff.mpr fun i hi ↦ (hfeat i (hi.trans hk)).symm ▸ runningBest_le_apply hi)
private theorem rb_comp {Γ : Type*} [LinearOrder Γ] {p n : ℕ} (R : (Fin 26 → ℝ) → Γ)
    (S : TaggedHypersurface n) (k : ℕ) : runningBest (fun T ↦ R (featureVec p T))
      (simulatorTrajectory S) k = runningBest R
      (fun j ↦ featureVec p (simulatorTrajectory S j)) k := by simp [runningBest_def]
private def cleanLexSeq : ℕ → TaggedHypersurface 3
  | 0 => cleanLexCounterexampleInput
  | 1 => ⟨[z3, pb4 4 0 0, mx4 2 2 0 5, mx4 2 6 4 3, mx4 2 3 6 3, mx4 1 5 6 4], ![3, 0, 0, 0]⟩
  | 2 => ⟨[z3, pb4 1 0 0, mx4 4 2 0 5, mx4 2 6 4 3, mx4 2 3 6 3, mx4 2 5 6 4], ![6, 0, 0, 0]⟩
  | 3 => ⟨[z3, mx4 6 2 0 5, mx4 2 6 4 3, mx4 2 3 6 3, mx4 3 5 6 4], ![9, 0, 0, 0]⟩
  | d + 4 => ⟨[z3, mx4 6 2 0 (3 + 2 ^ (d + 2)), mx4 2 6 4 3, mx4 2 3 6 3,
      mx4 3 5 6 (3 + 2 ^ (d + 1))], ![0, 0, 0, 3 * (d + 1)]⟩
private theorem cleanLex_baseEmpty {k : ℕ} (hk : 3 ≤ k) :
    baseExponentSet (cleanLexSeq k) = ∅ := by
  ext e; simp only [baseExponentSet_def, exponentSet_def, Finset.mem_filter, List.mem_toFinset,
    List.mem_map, Prod.exists, Finset.notMem_empty, iff_false, not_and]; rintro ⟨t, f, ht, rfl⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; revert t f ht
  cases d <;> simp [cleanLexSeq, or_imp, and_imp, forall_and]
private theorem exc_cleanLex (k : ℕ) : excExponent (cleanLexSeq k) = 3 := by
  rw [exc_list]; rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k <;> simp [cleanLexSeq, cleanLexCounterexampleInput_def, lMin]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [cleanLexSeq, lMin]
private theorem cleanLex_traj_eq (k : ℕ) :
    simulatorTrajectory cleanLexCounterexampleInput k = cleanLexSeq k := by
  induction k with | zero => exact simulatorTrajectory_zero _ | succ k ih =>
    rw [simulatorTrajectory_succ, ih]; rcases Nat.lt_or_ge k 3 with hk | hk
    · exact step_cen (j := 0) (exc_cleanLex k) (by interval_cases k <;> rw [selectCenter_def] <;>
        simp [cleanLexSeq, cleanLexCounterexampleInput_def]) (by interval_cases k <;>
        simp [cleanLexSeq, cleanLexCounterexampleInput_def]) fun u ↦ by interval_cases k <;>
        fin_cases u <;> simp [updateBoundary_def, cleanLexSeq, cleanLexCounterexampleInput_def]
    · rw [simulatorStep_def, selectCenter_eq_elimDivisor_of_baseExponentSet_empty
        (cleanLex_baseEmpty hk), exc_cleanLex]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; rcases d with _ | d
      · exact TaggedHypersurface.ext (by simp [cleanLexSeq])
          (funext fun u ↦ by fin_cases u <;> simp [updateBoundary_def, cleanLexSeq])
      · have hp (m : ℕ) : 3 + 2 ^ m + (3 + 2 ^ m) - 3 = 3 + 2 ^ (m + 1) := by rw [pow_succ]; omega
        rw [show d + 1 + 3 + 1 = (d + 1) + 4 by omega, show d + 1 + 3 = d + 4 by omega]
        exact TaggedHypersurface.ext (by simp [cleanLexSeq, show d + 1 + 2 = (d + 2) + 1 from rfl,
          hp]) (funext fun u ↦ by fin_cases u <;> simp [updateBoundary_def, cleanLexSeq]; omega)
private theorem cleanLex_not_mono :
    ∀ k : ℕ, ¬ IsMonomialPhase (simulatorTrajectory cleanLexCounterexampleInput k)
  | 0 | 1 | 2 | 3 => cleanLex_traj_eq _ ▸
      not_mono_z3 (by simp [cleanLexSeq, cleanLexCounterexampleInput_def])
  | d + 4 => cleanLex_traj_eq _ ▸ not_mono_z3 (by simp [cleanLexSeq])
private theorem cleanLex_rb_eq2 {k : ℕ} (hk : 2 ≤ k) : runningBest rLex
    (fun j ↦ featureVec 3 (simulatorTrajectory cleanLexCounterexampleInput j)) k =
      rLex (featureVec 3 (simulatorTrajectory cleanLexCounterexampleInput 2)) := by
  let T := simulatorTrajectory cleanLexCounterexampleInput
  have hc0 (j : ℕ) : rLexRaw (featureVec 3 (T j)) 0 = 3.25 := by
    have h9 := feat9MonomialPhase_eq_zero_iff.mpr (cleanLex_not_mono j); dsimp [T]
    rw [cleanLex_traj_eq] at h9 ⊢
    simp [h9, (feat0MaxOrder_def _).trans (exc_cleanLex j)]; norm_num
  have h2_1 : rLexRaw (featureVec 3 (T 2)) 1 = 0 := by
    dsimp [T]; rw [cleanLex_traj_eq]
    simp [feat14WeightedOrder_eq_zero_of_residualBaseDeg_eq_zero (e := mkExp4 1 0 0 0) (by
      rw [(feat0MaxOrder_def _).trans (exc_cleanLex 2)]; simp [cleanLexSeq, exponentSet_def,
        mk4_z3_iff]) (by simp [residualBaseDeg_def, cleanLexSeq, Fin.sum_univ_three])]
  refine le_antisymm (runningBest_le_apply hk) (le_runningBest_iff.mpr fun i _ ↦ ?_)
  rcases eq_or_ne i 2 with rfl | hi; · exact le_rfl
  refine le_of_lt (lex_lt_01 ((hc0 2).trans (hc0 i).symm) ?_)
  rw [rLex_def, rLex_def, ofLex_toLex, ofLex_toLex, h2_1, cleanLex_traj_eq, rLexRaw_1,
    featureVec_14, f14_of3 ((feat0MaxOrder_def _).trans (exc_cleanLex i))]
  rcases Nat.lt_or_ge i 4 with hi4 | hi4
  · interval_cases i <;> first | exact absurd rfl hi | simp [cleanLexSeq,
      cleanLexCounterexampleInput_def, ts3, lMin]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hi4
    simpa [cleanLexSeq, ts3, lMin, lt_min_iff] using
      (⟨by positivity, by positivity⟩ : (0 : ℝ) < 3 + 2 ^ (d + 1) ∧ (0 : ℝ) < 3 + 2 ^ (d + 2))
/-- Lemma 1, window $m = 5$: `rLex` violates
`IsHarnessBoundedDelay` on `cleanLexCounterexampleInput` within horizon $K = 30$. -/
theorem clean_lex_counterexample_violates_m5 :
    ¬ IsHarnessBoundedDelay 3 rLex cleanLexCounterexampleInput 30 5 :=
  not_isHarnessBoundedDelay_of_window (t := 2) (by decide) (fun j _ ↦ cleanLex_not_mono j)
    (by rw [cleanLex_rb_eq2 le_rfl, cleanLex_rb_eq2 (by decide)])
/-- Lemma 1, window $m = 10$: `rLex` violates
`IsHarnessBoundedDelay` on `cleanLexCounterexampleInput` within horizon $K = 30$. -/
theorem clean_lex_counterexample_violates_m10 :
    ¬ IsHarnessBoundedDelay 3 rLex cleanLexCounterexampleInput 30 10 :=
  not_isHarnessBoundedDelay_of_window (t := 2) (by decide) (fun j _ ↦ cleanLex_not_mono j)
    (by rw [cleanLex_rb_eq2 le_rfl, cleanLex_rb_eq2 (by decide)])
/-- Lemma 1, all windows $m \in \mathbb{N}$: `rLex`
exhibits an unbounded frozen plateau starting at step $2$. -/
theorem clean_lex_counterexample_violates_all_windows (m : ℕ) :
    ¬ IsBoundedDelayBefore IsMonomialPhase (fun S ↦ rLex (featureVec 3 S))
      (simulatorTrajectory cleanLexCounterexampleInput) m := by
  rw [isBoundedDelayBefore_iff]; intro hBD; have hlt := hBD 2 fun j _ ↦ cleanLex_not_mono j
  rw [rb_comp, rb_comp, cleanLex_rb_eq2 (Nat.le_add_right 2 m), cleanLex_rb_eq2 le_rfl] at hlt
  exact lt_irrefl _ hlt
private theorem cleanLex_perm_traj {K : Type*} [Field K]
    {S : TaggedHypersurface 3} (hS : IsPolynomialPresentation S (cleanLexCounterexamplePoly K))
    (k : ℕ) : PermBnd (simulatorTrajectory S k)
      (simulatorTrajectory cleanLexCounterexampleInput k) := by
  induction k with
  | zero =>
    simpa only [simulatorTrajectory_zero] using perm_monomials_of_isPolynomialPresentation hS
      (isPolynomialPresentation_cleanLexCounterexampleInput K)
  | succ k ih =>
    rw [simulatorTrajectory_succ, simulatorTrajectory_succ]; refine step_perm ih ?_
    rcases Nat.lt_or_ge k 3 with hk | hk
    · rw [cleanLex_traj_eq] at ih ⊢
      refine cen_congr_pb ih.1 (t₀ := tagPureBase) (e₀ := if k = 0 then mkExp4 7 0 0 0
        else if k = 1 then mkExp4 4 0 0 0 else mkExp4 1 0 0 0) (j := 0) ?_ ?_ ?_ ?_
      all_goals interval_cases k <;>
        simp [-isPureBaseExponent_eq_true_iff, cleanLexSeq, cleanLexCounterexampleInput_def]
    · have hr := cleanLex_traj_eq k ▸ cleanLex_baseEmpty hk
      rw [selectCenter_eq_elimDivisor_of_baseExponentSet_empty (by ext e; simpa
        [baseExponentSet_def, exponentSet_def, ih.1.mem_iff] using Finset.ext_iff.mp hr e),
        selectCenter_eq_elimDivisor_of_baseExponentSet_empty hr]
/-- Polynomial-presentation universality for Lemma 1. -/
theorem clean_lex_counterexample_poly_violates {K : Type*} [Field K]
    {S : TaggedHypersurface 3} (hS : IsPolynomialPresentation S (cleanLexCounterexamplePoly K)) :
    ¬ IsHarnessBoundedDelay 3 rLex S 30 5 ∧ ¬ IsHarnessBoundedDelay 3 rLex S 30 10 := by
  let p := cleanLex_perm_traj hS; have hf (k : ℕ) := featureVec_congr_perm 3 (p k).1 (p k).2
  have hn (k : ℕ) := not_mono_of_feat_eq (hf k) (cleanLex_not_mono k)
  have hr (k : ℕ) := rb_congr rLex (N := k) le_rfl fun j _ ↦ hf j
  exact ⟨not_isHarnessBoundedDelay_of_window (t := 2) (by decide) (fun j _ ↦ hn j)
      (by rw [hr 2, hr 7, cleanLex_rb_eq2 le_rfl, cleanLex_rb_eq2 (by decide)]),
    not_isHarnessBoundedDelay_of_window (t := 2) (by decide) (fun j _ ↦ hn j)
      (by rw [hr 2, hr 12, cleanLex_rb_eq2 le_rfl, cleanLex_rb_eq2 (by decide)])⟩

/-- Focused monic Weierstrass family $z^3 + g(x, y, w) + z^2 h(x, y, w)$ in characteristic $3$
with plateau/cross base competition. -/
def IsMonicWeierstrassFamilyPoly {K : Type*} [Field K] [CharP K 3]
    (f : MvPolynomial (Fin 4) K) : Prop := ∃ g h : MvPolynomial (Fin 3) K,
  f = frobenius (MvPolynomial (Fin 4) K) 3 (X 3) + rename Fin.castSucc g +
    X 3 ^ 2 * rename Fin.castSucc h ∧ g ≠ 0 ∧ (∀ b ∈ g.support, 3 ≤ b.degree) ∧
    (∃ j : Fin 3, ∃ a ≥ 2, Finsupp.single j (3 * a) ∈ g.support) ∧
    (∀ b ∈ h.support, 1 ≤ b.degree)
theorem isMonicWeierstrassFamilyPoly_def {K : Type*} [Field K] [CharP K 3]
    (f : MvPolynomial (Fin 4) K) : IsMonicWeierstrassFamilyPoly f = (∃ g h :
      MvPolynomial (Fin 3) K, f = frobenius (MvPolynomial (Fin 4) K) 3 (X 3) +
      rename Fin.castSucc g + X 3 ^ 2 * rename Fin.castSucc h ∧ g ≠ 0 ∧
      (∀ b ∈ g.support, 3 ≤ b.degree) ∧ (∃ j : Fin 3, ∃ a ≥ 2,
      Finsupp.single j (3 * a) ∈ g.support) ∧ (∀ b ∈ h.support, 1 ≤ b.degree)) := (rfl)
@[simp] theorem isMonicWeierstrassFamilyPoly_iff {K : Type*} [Field K] [CharP K 3]
    {f : MvPolynomial (Fin 4) K} : IsMonicWeierstrassFamilyPoly f ↔
      ∃ g h : MvPolynomial (Fin 3) K, f = X 3 ^ 3 + rename Fin.castSucc g + X 3 ^ 2 *
        rename Fin.castSucc h ∧ g ≠ 0 ∧ (∀ b ∈ g.support, 3 ≤ b.degree) ∧
        (∃ j : Fin 3, ∃ a ≥ 2, Finsupp.single j (3 * a) ∈ g.support) ∧
        (∀ b ∈ h.support, 1 ≤ b.degree) := by
  simp only [isMonicWeierstrassFamilyPoly_def, frobenius_def]
/-- Conjecture 1: bounded delay for `rLex` on
`IsMonicWeierstrassFamilyPoly`. -/
def CleanLexWeierstrassConjecture (K : Type*) [Field K] [CharP K 3] : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ (f : MvPolynomial (Fin 4) K), IsMonicWeierstrassFamilyPoly f →
    ∀ (S : TaggedHypersurface 3), IsPolynomialPresentation S f → IsBoundedDelayBefore
      IsMonomialPhase (fun T ↦ rLex (featureVec 3 T)) (simulatorTrajectory S) m
theorem cleanLexWeierstrassConjecture_def (K : Type*) [Field K] [CharP K 3] :
    CleanLexWeierstrassConjecture K = (∃ m : ℕ, 1 ≤ m ∧ ∀ (f : MvPolynomial (Fin 4) K),
      IsMonicWeierstrassFamilyPoly f → ∀ (S : TaggedHypersurface 3),
        IsPolynomialPresentation S f → IsBoundedDelayBefore IsMonomialPhase
          (fun T ↦ rLex (featureVec 3 T)) (simulatorTrajectory S) m) := (rfl)
@[simp] theorem cleanLexWeierstrassConjecture_iff (K : Type*) [Field K] [CharP K 3] :
    CleanLexWeierstrassConjecture K ↔ ∃ m : ℕ, 1 ≤ m ∧ ∀ (f : MvPolynomial (Fin 4) K),
      IsMonicWeierstrassFamilyPoly f → ∀ (S : TaggedHypersurface 3),
        IsPolynomialPresentation S f → IsBoundedDelayBefore IsMonomialPhase
          (fun T ↦ rLex (featureVec 3 T)) (simulatorTrajectory S) m := Iff.rfl
/-- Non-vacuity witness on $\mathbb{F}_3$: benchmark case `p3_A4_z2_initial_perturb_1`
($z^3 + z^2 x + x^9 + y^6 + w^6$) lies in `IsMonicWeierstrassFamilyPoly`. -/
theorem isMonicWeierstrassFamilyPoly_z2_initial_perturb_1 : IsMonicWeierstrassFamilyPoly
    (X 3 ^ 3 + X 3 ^ 2 * X 0 + X 0 ^ 9 + X 1 ^ 6 + X 2 ^ 6 : MvPolynomial (Fin 4) (ZMod 3)) := by
  have hm : Finsupp.single (0 : Fin 3) 9 ∈ (X 0 ^ 9 + X 1 ^ 6 + X 2 ^ 6 :
      MvPolynomial (Fin 3) (ZMod 3)).support := by
    simp [mem_support_iff, X_pow_eq_monomial, Finsupp.single_eq_single_iff]
  have hd {v : Fin 3} {c m : ℕ} (hm : c ≤ m) {b : Fin 3 →₀ ℕ} (h : b ∈ (X v ^ m :
      MvPolynomial (Fin 3) (ZMod 3)).support) : c ≤ b.degree := by
    rw [X_pow_eq_monomial] at h; simpa [Finset.mem_singleton.mp (support_monomial_subset h)]
      using hm
  rw [isMonicWeierstrassFamilyPoly_iff]; refine ⟨X 0 ^ 9 + X 1 ^ 6 + X 2 ^ 6, X 0,
    by simp [map_add, map_pow, rename_X]; ring, fun h0 ↦ by simp [h0] at hm,
    fun b hb ↦ (Finset.mem_union.mp (support_add hb)).elim
      (fun h ↦ (Finset.mem_union.mp (support_add h)).elim (hd (by decide)) (hd (by decide)))
      (hd (by decide)), ⟨0, 3, by decide, hm⟩, fun b hb ↦ hd le_rfl (by simpa using hb)⟩

/-- Five-component pre-discretization vector `(c_1, c_2, c_3, c_4, c_5)` of Section 7.2 /
Appendix B.2. -/
def rDiscRaw (f : Fin 26 → ℝ) : Fin 5 → ℝ := fun i ↦ match i.val with
  | 0 => if f 9 = 1 then 0 else f 0
  | 1 => 0.5 * f 14 + 0.5 * f 21 + 0.05 * f 1 + 0.01 * f 5 | 2 => f 10 + f 19 + 0.1 * f 20
  | 3 => -(4 * f 24 ^ 3 + f 25 + 5 * (1 - f 23) * f 24 + 10 * f 10 * f 24 * (1 - f 23))
  | _ => f 18 + 0.5 * f 8
@[simp] theorem rDiscRaw_0 (f : Fin 26 → ℝ) : rDiscRaw f 0 = if f 9 = 1 then 0 else f 0 := (rfl)
@[simp] theorem rDiscRaw_1 (f : Fin 26 → ℝ) :
    rDiscRaw f 1 = 0.5 * f 14 + 0.5 * f 21 + 0.05 * f 1 + 0.01 * f 5 := (rfl)
@[simp] theorem rDiscRaw_2 (f : Fin 26 → ℝ) : rDiscRaw f 2 = f 10 + f 19 + 0.1 * f 20 := (rfl)
@[simp] theorem rDiscRaw_3 (f : Fin 26 → ℝ) : rDiscRaw f 3 =
    -(4 * f 24 ^ 3 + f 25 + 5 * (1 - f 23) * f 24 + 10 * f 10 * f 24 * (1 - f 23)) := (rfl)
@[simp] theorem rDiscRaw_4 (f : Fin 26 → ℝ) : rDiscRaw f 4 = f 18 + 0.5 * f 8 := (rfl)
/-- Discretized natural-number lexicographic ranker $\mathcal{R}_{\mathrm{disc}} = \Pi \circ
(c_1, \dots, c_5)$. -/
def rDisc (f : Fin 26 → ℝ) : Lex (Fin 5 → ℕ) := discretize (rDiscRaw f)
theorem rDisc_def (f : Fin 26 → ℝ) : rDisc f = discretize (rDiscRaw f) := (rfl)
/-- Integer-valued discretized lexicographic ranker $\Pi_{\mathbb{Z}} \circ (c_1, \dots, c_5)$. -/
def rDiscInt (f : Fin 26 → ℝ) : Lex (Fin 5 → ℤ) := discretizeInt (rDiscRaw f)
theorem rDiscInt_def (f : Fin 26 → ℝ) : rDiscInt f = discretizeInt (rDiscRaw f) := (rfl)
/-- Logarithmic bound $\lfloor 100 \log 10 \rfloor = 230$ used at step $9$ of Lemma 2. -/
theorem floor_hundred_mul_log_ten : ⌊(100 : ℝ) * Real.log 10⌋ = 230 := by
  have hlo : Real.exp (23 / 10) ≤ 10 := le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by norm_num)
    (by rw [← Real.exp_nat_mul, show (10 : ℕ) * (23 / 10 : ℝ) = (23 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]; exact (pow_le_pow_left₀ (Real.exp_pos 1).le
        Real.exp_one_lt_d9.le 23).trans (by norm_num))
  have hhi : 10 < Real.exp (30 / 13) := lt_of_pow_lt_pow_left₀ 13 (Real.exp_pos _).le (by
    rw [← Real.exp_nat_mul, show (13 : ℕ) * (30 / 13 : ℝ) = (30 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]; exact (by norm_num : (10 : ℝ) ^ 13 < (2.718 : ℝ) ^ 30).trans
        (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)))
  rw [Int.floor_eq_iff]; norm_num only
  exact ⟨by linarith [(Real.le_log_iff_exp_le (by norm_num)).mpr hlo],
    by linarith [(Real.log_lt_iff_lt_exp (by norm_num)).mpr hhi]⟩

private theorem padic3_val {m k : ℕ} (hm : m ≠ 0) (hd : 3 ^ k ∣ m) (hnd : ¬ 3 ^ (k + 1) ∣ m) :
    padicValNat 3 m = k := by
  have h1 := (Nat.pow_dvd_iff_le_multiplicity (by decide) hm).mp hd
  have h2 := mt (Nat.pow_dvd_iff_le_multiplicity (by decide) hm).mpr hnd
  rw [← Nat.padicValNat_def] at h1 h2; omega
private theorem padic3_1 : padicValNat 3 1 = 0 := padic3_val (by decide) (by decide) (by decide)
private theorem padic3_2 : padicValNat 3 2 = 0 := padic3_val (by decide) (by decide) (by decide)
private theorem padic3_3 : padicValNat 3 3 = 1 := padic3_val (by decide) (by decide) (by decide)
private theorem fr3_eq : List.finRange 3 = [0, 1, 2] := by decide
private theorem fr4_eq : List.finRange 4 = [0, 1, 2, 3] := by decide
private theorem choose_6_3 : Nat.choose 6 3 = 20 := by decide
private theorem disc_lt_lbs {S0 R : TaggedHypersurface 3}
    (hs0 : ofLex (rDisc (featureVec 3 S0)) 0 = 3 ∧ ofLex (rDisc (featureVec 3 S0)) 1 = 915)
    (hz : z3 ∈ R.monomials) (hnd : (R.monomials.map Prod.snd).Nodup) (f1 f20 : ℕ)
    (he : excExponent R = 3) (hf1 : feat1ElimOrder R = f1) (hf20 : ((R.monomials.map
      Prod.snd).filter fun e ↦ decide (e (Fin.last 3) = 0 ∧ expDeg e = f1)).length = f20)
    (f14_num f5_lb : ℕ := 0) (hf14 : (f14_num : ℝ) / 3 ≤ feat14WeightedOrder R := by
      simpa using feat14WeightedOrder_nonneg _)
    (hf5 : f5_lb ≤ feat5ShadePenalty 3 R := by exact Nat.zero_le _) (hgt : 2748 ≤ 50 * f14_num +
      3 * (50 * ((f1 + 3).choose 3 - f20) + 5 * f1 + f5_lb) := by decide) :
    rDisc (featureVec 3 S0) < rDisc (featureVec 3 R) := by
  refine lex_lt_01 (by rw [hs0.1]; simp [rDisc_def, rDiscRaw_0,
    feat9MonomialPhase_eq_zero_iff.mpr (not_mono_z3 hz), feat0MaxOrder_def, he]) ?_
  rw [hs0.2]; change 915 < discretize (rDiscRaw (featureVec 3 R)) 1
  rw [ofLex_discretize_1, rDiscRaw_1, featureVec_14, featureVec_21, featureVec_1, featureVec_5,
    feat21HilbertSamuelBase_eq_choose_sub_card, minBase_card hnd, hf1, hf20, Int.lt_toNat]
  have hgt_r : (2748 : ℝ) ≤ 50 * f14_num + 3 * ((50 * ((f1 + 3).choose 3 - f20) +
    5 * f1 + f5_lb : ℕ) : ℝ) := by exact_mod_cast hgt
  exact Int.lt_of_add_one_le (Int.le_floor.mpr (by
    push_cast at hgt_r ⊢; linarith [Nat.cast_le (α := ℝ).mpr hf5]))
private theorem f24_list {S : TaggedHypersurface 3} (he : excExponent S = 3) :
    feat24PadicDepth 3 S = lMin 0 (((((S.monomials.map Prod.snd).filter
      fun e ↦ decide (expDeg e = 3)) ×ˢ [0, 1, 2, 3]).filter
        fun ev ↦ decide (0 < ev.1 ev.2)).map fun ev ↦ padicValNat 3 (ev.1 ev.2)) := by
  rw [feat24PadicDepth_def]; dsimp only; exact dite_inf'_eq_lMin _ _ 0 _
    (by ext ⟨e, v⟩; simp [initialExponentSet_def, exponentSet_def, he, fr4_eq.symm])
private def discFeats3 (S : TaggedHypersurface 3) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let ms := S.monomials; let exps := ms.map Prod.snd
  let init := exps.filter (decide <| expDeg · = 3)
  let f1 := lMin 0 ((exps.filter fun e ↦ decide (e 3 = 0)).map expDeg)
  let mb := exps.filter fun e ↦ decide (e 3 = 0 ∧ expDeg e = f1)
  (f1, (ms.filter fun pe ↦ isMixedOrObliqueTag pe.1 &&
      decide (3 ≤ expDeg pe.2 ∧ expDeg pe.2 < 6)).length, lMin 0 (init.map fun e ↦
      min (e 0) (S.boundary 0) + min (e 1) (S.boundary 1) + min (e 2) (S.boundary 2)),
    if init.all (fun e ↦ [0, 1, 2, 3].all fun v ↦ decide (0 < e v → 3 ∣ e v)) then 1 else 0,
    (ms.filter fun pe ↦ isMixedOrObliqueTag pe.1 && (decide (3 ≤ expDeg pe.2) &&
      [0, 1, 2, 3].any fun v ↦ decide (0 < pe.2 v ∧ ¬ 3 ∣ pe.2 v))).length,
    ([0, 1, 2].filter fun j : Fin 3 ↦ mb.all fun e ↦ e j.castSucc == 0).length, mb.length,
    (f1 + 3).choose 3 - mb.length,
    ((exps ×ˢ [0, 1, 2, 3]).filter fun ev ↦ decide (0 < ev.1 ev.2 ∧ ¬ 3 ∣ ev.1 ev.2)).length,
    lMin 0 (((init ×ˢ [0, 1, 2, 3]).filter fun ev ↦ decide (0 < ev.1 ev.2)).map fun ev ↦
      padicValNat 3 (ev.1 ev.2)), S.boundary 0 + S.boundary 1 + S.boundary 2 + S.boundary 3)
private theorem rDisc_eval {S : TaggedHypersurface 3} (hz : z3 ∈ S.monomials)
    (hnd : (S.monomials.map Prod.snd).Nodup) (he : excExponent S = 3)
    (f1 f5 f8 f10 f18 f19 f20 f21 f23 f24 f25 d1 d2 d3 d4 : ℕ) (f14 : ℝ)
    (hf : discFeats3 S = (f1, f5, f8, f10, f18, f19, f20, f21, f23, f24, f25))
    (hf14 : feat14WeightedOrder S = f14) (hd :
      (⌊100 * (0.5 * f14 + 0.5 * (f21 : ℝ) + 0.05 * (f1 : ℝ) + 0.01 * (f5 : ℝ))⌋).toNat = d1 ∧
      (⌊10 * ((f10 : ℝ) + (f19 : ℝ) + 0.1 * (f20 : ℝ) + 50)⌋).toNat = d2 ∧
      (5000 - ⌊100 * Real.log (1 + max 0 ((4 * (f24 : ℝ) ^ 3 + (f25 : ℝ) + 5 * (1 - (f23 : ℝ))
        * (f24 : ℝ) + 10 * (f10 : ℝ) * (f24 : ℝ) * (1 - (f23 : ℝ)))))⌋).toNat = d3 ∧
      (⌊10 * ((f18 : ℝ) + 0.5 * (f8 : ℝ) + 20)⌋).toNat = d4) :
    rDisc (featureVec 3 S) = toLex ![3, d1, d2, d3, d4] := by
  simp only [discFeats3, Prod.mk.injEq] at hf
  rcases hf with ⟨h1, h5, h8, h10, h18, h19, h20, h21, h23, h24, h25⟩; rw [h1] at h19 h20 h21
  rw [h20] at h21; have hf1 : feat1ElimOrder S = f1 := (f1_list S).trans h1
  have hf8 : feat8EOrderBoundary S = f8 := by
    rw [feat8EOrderBoundary_def, dite_inf'_eq_lMin (initialExponentSet S) _ 0 ((S.monomials.map
      Prod.snd).filter (decide <| expDeg · = 3)) (by ext e; simp [initialExponentSet_def,
        exponentSet_def, he])]; simpa [Fin.sum_univ_three] using h8
  have hf10 : feat10InsepInitial 3 S = f10 := by
    rw [feat10InsepInitial_def, ← h10]; congr 1; apply propext
    suffices (∀ e x, (x, e) ∈ S.monomials → expDeg e = 3 → ∀ v, ¬e v = 0 → 3 ∣ e v) ↔
        ∀ a b, (a, b) ∈ S.monomials → ¬expDeg b = 3 ∨ ∀ v, b v = 0 ∨ 3 ∣ b v by
      simpa [initialExponentSet_def, exponentSet_def, he, fr4_eq.symm, Nat.pos_iff_ne_zero]
    exact ⟨fun H a b hab ↦ by_cases (fun hb ↦ .inr fun v ↦ by have := H b a hab hb v; tauto)
      .inl, fun H e x hx he3 v ↦ (H x e hx).elim (absurd he3) fun h ↦ by have := h v; tauto⟩
  have hf18 : feat18WildnessIndex 3 S = f18 := by
    rw [feat18WildnessIndex_def, ← h18]; congr 2; ext pe
    rw [Bool.eq_iff_iff]; simp [fr4_eq.symm, List.any_eq_true]
  have hf19 : feat19BaseDimMaxLocus S = f19 := by
    rw [feat19BaseDimMaxLocus_def, ← h19, ← List.toFinset_card_of_nodup
      ((fr3_eq ▸ List.nodup_finRange 3).filter _)]; congr 1; ext j
    suffices (∀ e x, (x, e) ∈ S.monomials → e 3 = 0 → expDeg e = f1 → e j.castSucc = 0) ↔
        ∀ a b, (a, b) ∈ S.monomials → (¬b 3 = 0 ∨ ¬expDeg b = f1) ∨ b j.castSucc = 0 by
      simpa [minBaseExponentSet_def, baseExponentSet_def, exponentSet_def, fr3_eq.symm, hf1]
    exact ⟨fun H a b hab ↦ by have := H b a hab; tauto, fun H e x hx ↦ by have := H x e hx; tauto⟩
  have hf20 : feat20BaseCompMaxLocus S = f20 := by
    rw [feat20BaseCompMaxLocus_def, minBase_card hnd, hf1]; exact h20
  have hf21 : feat21HilbertSamuelBase S = f21 := by
    rw [feat21HilbertSamuelBase_eq_choose_sub_card, ← feat20BaseCompMaxLocus_def, hf1, hf20, h21]
  have hf23 : feat23JacNonzero 3 S = f23 := by
    rw [feat23JacNonzero_def, ← h23, ← List.toFinset_card_of_nodup
      ((hnd.product (fr4_eq ▸ List.nodup_finRange 4)).filter _)]
    congr 1; ext ⟨e, v⟩; simp [exponentSet_def, fr4_eq.symm]
  rw [rDisc_def, discretize_def]; congr 1; ext i; fin_cases i; exacts
    [by simp [feat0MaxOrder_def, he, feat9MonomialPhase_eq_zero_iff.mpr (not_mono_z3 hz)],
    by simpa [hf1, (feat5ShadePenalty_def 3 S).trans h5, hf14, hf21] using hd.1,
    by simpa [hf10, hf19, hf20] using hd.2.1, by simpa [hf10, hf23, (f24_list he).trans h24,
      feat25BoundaryMultSum_def, Fin.sum_univ_four, h25] using hd.2.2.1,
    by simpa [hf8, hf18] using hd.2.2.2]

private def discSeq : ℕ → TaggedHypersurface 3
  | 0 => discCounterexampleInput
  | 1 => ⟨[z3, pb4 9 0 0, pb4 0 6 0, mx4 0 4 9 0, mx4 6 8 10 0], ![3, 0, 0, 0]⟩
  | 2 => ⟨[z3, pb4 6 0 0, pb4 0 6 0, mx4 0 4 9 0, mx4 3 8 10 0], ![6, 0, 0, 0]⟩
  | 3 => ⟨[z3, pb4 3 0 0, pb4 0 6 0, mx4 0 4 9 0, mx4 0 8 10 0], ![9, 0, 0, 0]⟩
  | 4 => ⟨[z3, pb4 3 0 0, pb4 0 3 0, mx4 0 1 9 0, mx4 0 5 10 0], ![0, 3, 0, 0]⟩
  | 5 => ⟨[z3, pb4 0 3 0, mx4 0 1 9 0, mx4 0 5 10 0], ![3, 0, 0, 0]⟩
  | 6 => ⟨[z3, mx4 0 0 9 0, mx4 0 2 10 0], ![0, 3, 0, 0]⟩
  | 7 => ⟨[z3, mx4 0 0 6 0, mx4 0 2 7 0], ![0, 0, 3, 0]⟩
  | 8 => ⟨[z3, mx4 0 0 3 0, mx4 0 2 4 0], ![0, 0, 6, 0]⟩ | _ => ⟨[z3, mx4 0 2 1 0], ![0, 0, 9, 0]⟩
private theorem exc_discSeq {k : ℕ} (hk : k ≤ 9 := by decide) : excExponent (discSeq k) = 3 := by
  interval_cases k <;> rw [exc_list] <;> simp [discSeq, discCounterexampleInput_def, lMin]
private theorem discSeq_step {k : ℕ} (hk : k ≤ 8 := by decide) :
    simulatorStep (discSeq k) = discSeq (k + 1) :=
  step_cen (j := if k = 3 ∨ k = 5 then 1 else if 6 ≤ k then 2 else 0) (exc_discSeq (by omega))
    (by interval_cases k <;> rw [selectCenter_def] <;> simp [discSeq,
      discCounterexampleInput_def])
    (by interval_cases k <;> simp [discSeq, discCounterexampleInput_def]) fun u ↦ by
      interval_cases k <;> fin_cases u <;> simp [updateBoundary_def, discSeq,
        discCounterexampleInput_def]
private theorem disc_traj_eq {k : ℕ} (hk : k ≤ 9 := by decide) :
    simulatorTrajectory discCounterexampleInput k = discSeq k := by
  induction k with | zero => exact simulatorTrajectory_zero _ | succ k ih =>
    rw [simulatorTrajectory_succ, ih (by omega), discSeq_step (by omega)]
private theorem disc_not_mono_le9 {j : ℕ} (hj : j ≤ 9) :
    ¬ IsMonomialPhase (simulatorTrajectory discCounterexampleInput j) := by
  rw [disc_traj_eq hj]; interval_cases j <;>
    exact not_mono_z3 (by simp [discSeq, discCounterexampleInput_def])

/-- Explicit rank tuples of `rDisc` at steps $0, 1, 2, 3, 4$ of Lemma 2. -/
theorem discCounterexample_ranks_0_to_4 :
    rDisc (featureVec 3 (simulatorTrajectory discCounterexampleInput 0)) =
        toLex ![3, 4280, 531, 5000, 220] ∧
      rDisc (featureVec 3 (simulatorTrajectory discCounterexampleInput 1)) =
        toLex ![3, 4280, 531, 5000, 220] ∧
      rDisc (featureVec 3 (simulatorTrajectory discCounterexampleInput 2)) =
        toLex ![3, 4130, 522, 5000, 220] ∧
      rDisc (featureVec 3 (simulatorTrajectory discCounterexampleInput 3)) =
        toLex ![3, 965, 531, 5000, 220] ∧
      rDisc (featureVec 3 (simulatorTrajectory discCounterexampleInput 4)) =
        toLex ![3, 915, 522, 5000, 220] := by
  have hm : ∀ k ≤ 4, z3 ∈ (discSeq k).monomials ∧ ((discSeq k).monomials.map Prod.snd).Nodup :=
    fun k hk ↦ by interval_cases k <;> simp [discSeq, discCounterexampleInput_def]
  have ev (k f1 f19 f20 f21 f25 d1 d2 : ℕ) (f14 : ℝ) (hk : k ≤ 4 := by decide)
      (hf25 : f25 ≤ 26 := by decide) (hf : discFeats3 (discSeq k) = (f1, 0, 0, 1, 2, f19, f20,
        f21, 3, 1, f25) := by
        simp [discFeats3, discSeq, discCounterexampleInput_def, padic3_3, lMin]; decide)
      (hf14 : feat14WeightedOrder (discSeq k) = f14 := by
        rw [f14_of3 ((feat0MaxOrder_def _).trans (exc_discSeq (by omega)))]
        simp [discSeq, discCounterexampleInput_def, ts3, lMin]; norm_num)
      (hd : (⌊100 * (0.5 * f14 + 0.5 * f21 + 0.05 * f1 + 0.01 * (0 : ℕ))⌋).toNat = d1 ∧
        (⌊10 * ((1 : ℕ) + (f19 : ℝ) + 0.1 * f20 + 50)⌋).toNat = d2 := by norm_num) :=
    rDisc_eval (hm k hk).1 (hm k hk).2 (exc_discSeq (by omega)) f1 0 0 1 2 f19 f20 f21 3 1 f25
      d1 d2 5000 220 f14 hf hf14 ⟨hd.1, hd.2, by
        rw [max_eq_left (by norm_num; linarith [show (f25 : ℝ) ≤ 26 by exact_mod_cast hf25]),
          add_zero, Real.log_one]; norm_num, by norm_num⟩
  (iterate 5 rw [disc_traj_eq]); exact ⟨ev 0 6 2 1 83 0 4280 531 2, ev 1 6 2 1 83 3 4280 531 2,
    ev 2 6 1 2 82 6 4130 522 0, ev 3 3 2 1 19 9 965 531 0, ev 4 3 1 2 18 3 915 522 0⟩

/-- Explicit rank tuple `(3, 999, 511, 4770, 210)` at step $9$ of Lemma 2. -/
theorem discCounterexample_rank_9 : rDisc (featureVec 3 (simulatorTrajectory
    discCounterexampleInput 9)) = toLex ![3, 999, 511, 4770, 210] := by
  rw [disc_traj_eq]; exact rDisc_eval (by simp [discSeq]) (by simp [discSeq]) exc_discSeq 3 1 0 0
    1 1 1 19 2 0 9 999 511 4770 210 (2 / 3)
    (by simp [discFeats3, discSeq, padic3_1, padic3_2, padic3_3, lMin, choose_6_3])
    (by rw [f14_of3 (by rw [feat0MaxOrder_def, exc_discSeq])]; simp [discSeq, ts3, lMin])
    ⟨by norm_num, by norm_num, by rw [show (1 : ℝ) + max 0 _ = 10 by norm_num,
      floor_hundred_mul_log_ten]; decide, by norm_num⟩

private theorem rDiscInt_eq_natCast_of_le {S : TaggedHypersurface 3}
    (h24 : feat24PadicDepth 3 S ≤ 2) (h25 : feat25BoundaryMultSum S ≤ 20) :
    rDiscInt (featureVec 3 S) =
      toLex (fun i : Fin 5 ↦ (ofLex (rDisc (featureVec 3 S)) i : ℤ)) := by
  set c := rDiscRaw (featureVec 3 S); have hc3 : ⌊100 * Real.log (1 + max 0 (-c 3))⌋ ≤ 5000 := by
    let term : ℝ := (5 + 10 * feat10InsepInitial 3 S) * feat24PadicDepth 3 S
    have h10 : (feat10InsepInitial 3 S : ℝ) ≤ 1 := by
      simp only [feat10InsepInitial_def]; split_ifs <;> norm_num
    have h24r : (feat24PadicDepth 3 S : ℝ) ≤ 2 := Nat.cast_le.mpr h24
    have h13 : (1 - (feat23JacNonzero 3 S : ℝ)) * term ≤ 30 := (mul_le_of_le_one_left
      (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (feat23JacNonzero 3 S)])).trans
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (feat10InsepInitial 3 S),
        Nat.cast_nonneg (α := ℝ) (feat24PadicDepth 3 S)]); have hle : -c 3 ≤ 82 := by
      have heq : -c 3 = 4 * (feat24PadicDepth 3 S : ℝ) ^ 3 + feat25BoundaryMultSum S +
          (1 - feat23JacNonzero 3 S) * term := by simp [c, term]; ring
      have h24p : (feat24PadicDepth 3 S : ℝ) ^ 3 ≤ 8 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) h24r 3).trans (by norm_num)
      rw [heq]; exact le_trans (add_le_add (add_le_add (by linarith :
        4 * (feat24PadicDepth 3 S : ℝ) ^ 3 ≤ 32) (by exact_mod_cast h25 :
          (feat25BoundaryMultSum S : ℝ) ≤ 20)) h13) (by norm_num)
    refine Int.floor_le_iff.mpr ?_; have hlt : 1 + max 0 (-c 3) < Real.exp 5 :=
      (by linarith [max_le (by norm_num : (0 : ℝ) ≤ 82) hle] : 1 + max 0 (-c 3) ≤ 83).trans_lt
        ((by norm_num : (83 : ℝ) < (2.718 : ℝ) ^ 5).trans (by
          rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)))
    push_cast; linarith [(Real.log_lt_iff_lt_exp (by positivity)).mpr hlt]
  have hc1 : 0 ≤ c 1 := by have := feat14WeightedOrder_nonneg S; simp only [c, rDiscRaw_1,
    featureVec_14, featureVec_21, featureVec_1, featureVec_5]; positivity
  have hc2 : 0 ≤ c 2 := by
    simp only [c, rDiscRaw_2, featureVec_10, featureVec_19, featureVec_20]; positivity
  have hc4 : 0 ≤ c 4 := by simp only [c, rDiscRaw_4, featureVec_18, featureVec_8]; positivity
  rw [rDiscInt_def, rDisc_def]; exact toLex.injective (funext fun i ↦
    (natCast_ofLex_discretize_eq_discretizeInt
      (by simp only [c, rDiscRaw_0, featureVec_0]; split_ifs <;> positivity)
      hc1 (by linarith) hc3 (by linarith) i).symm)
private theorem disc_rb_4_le_9 : runningBest rDisc (fun j ↦ featureVec 3
    (simulatorTrajectory discCounterexampleInput j)) 4 ≤ runningBest rDisc (fun j ↦
      featureVec 3 (simulatorTrajectory discCounterexampleInput j)) 9 := by
  have hs4 : ofLex (rDisc (featureVec 3 (simulatorTrajectory discCounterexampleInput 4))) 0 = 3 ∧
      ofLex (rDisc (featureVec 3 (simulatorTrajectory discCounterexampleInput 4))) 1 = 915 :=
    discCounterexample_ranks_0_to_4.2.2.2.2 ▸ ⟨rfl, rfl⟩
  refine le_runningBest_iff.mpr fun i hi ↦ ?_
  rcases le_or_gt i 4 with hi4 | hi4; · exact runningBest_le_apply hi4
  refine (runningBest_le_apply le_rfl).trans (le_of_lt ?_)
  rcases eq_or_lt_of_le hi with rfl | hi9
  · rw [discCounterexample_ranks_0_to_4.2.2.2.2, discCounterexample_rank_9]
    exact lex_lt_01 rfl (by decide)
  · rw [disc_traj_eq hi]; exact disc_lt_lbs hs4 (by interval_cases i <;> simp [discSeq])
      (by interval_cases i <;> simp [discSeq]) (if i = 6 then 9 else if i = 7 then 6 else 3) 1
      (exc_discSeq hi) (by interval_cases i <;> rw [f1_list] <;> simp [discSeq, lMin])
      (by interval_cases i <;> simp [discSeq]) (hgt := by interval_cases i <;> decide)

/-- Lemma 2: `rDisc` violates `IsHarnessBoundedDelay` on
`discCounterexampleInput` with window $m = 5$ and horizon $K = 30$. -/
theorem disc_counterexample_violates_m5 :
    ¬ IsHarnessBoundedDelay 3 rDisc discCounterexampleInput 30 5 :=
  not_isHarnessBoundedDelay_of_window (t := 4) (by decide) (fun _ hj ↦ disc_not_mono_le9 hj)
    disc_rb_4_le_9
/-- Lemma 2, integer-valued ranker `rDiscInt`: violates
`IsHarnessBoundedDelay` on `discCounterexampleInput` with window $m = 5$ and horizon $K = 30$. -/
theorem disc_counterexample_int_violates_m5 :
    ¬ IsHarnessBoundedDelay 3 rDiscInt discCounterexampleInput 30 5 := by
  refine not_isHarnessBoundedDelay_of_window (t := 4) (by decide)
    (fun _ hj ↦ disc_not_mono_le9 hj) ?_
  have hcast (k : ℕ) (hk : k ≤ 9) : rDiscInt (featureVec 3 (simulatorTrajectory
      discCounterexampleInput k)) = toLex (fun i ↦ (ofLex (rDisc (featureVec 3
      (simulatorTrajectory discCounterexampleInput k))) i : ℤ)) := by
    rw [disc_traj_eq hk]; interval_cases k <;> exact rDiscInt_eq_natCast_of_le
      ((f24_list exc_discSeq).le.trans (by simp [discSeq, discCounterexampleInput_def, lMin,
        padic3_1, padic3_2, padic3_3])) (by simp [feat25BoundaryMultSum_def, discSeq,
        discCounterexampleInput_def, Fin.sum_univ_four])
  refine le_runningBest_iff.mpr fun i hi ↦ ?_
  obtain ⟨j, hj4, hj_eq⟩ := exists_le_eq_runningBest rDisc
    (fun l ↦ featureVec 3 (simulatorTrajectory discCounterexampleInput l)) 4
  refine (runningBest_le_apply hj4).trans ?_; rw [hcast j (by omega), hcast i hi]
  rcases eq_or_lt_of_le (hj_eq ▸ disc_rb_4_le_9.trans (runningBest_le_apply hi)) with
    heq | ⟨idx, hpre, hlt_idx⟩; · rw [heq]
  exact le_of_lt ⟨idx, fun m hm ↦ congrArg Nat.cast (hpre m hm), Int.ofNat_lt.mpr hlt_idx⟩
/-- Lemma 2, unbounded trajectory formulation: `rDisc` violates
`IsBoundedDelayBefore IsMonomialPhase` on `discCounterexampleInput` with window $m = 5$. -/
theorem disc_counterexample_not_boundedDelay_m5 :
    ¬ IsBoundedDelayBefore IsMonomialPhase (fun S ↦ rDisc (featureVec 3 S))
      (simulatorTrajectory discCounterexampleInput) 5 := by
  rw [isBoundedDelayBefore_iff]; intro hBD; have hlt := hBD 4 fun _ hj ↦ disc_not_mono_le9 hj
  rw [rb_comp, rb_comp] at hlt; exact not_lt_of_ge disc_rb_4_le_9 hlt

private def discAltSeq : ℕ → TaggedHypersurface 3
  | 0 => ⟨[z3, pb4 0 6 0, pb4 6 0 0, mx4 0 4 9 0, mx4 3 8 10 0], ![6, 0, 0, 0]⟩
  | 1 => ⟨[z3, pb4 0 3 0, pb4 6 0 0, mx4 0 1 9 0, mx4 3 5 10 0], ![0, 3, 0, 0]⟩
  | 2 => ⟨[z3, pb4 0 3 0, pb4 3 0 0, mx4 0 1 9 0, mx4 0 5 10 0], ![3, 0, 0, 0]⟩
  | 3 => ⟨[z3, pb4 3 0 0, mx4 0 0 9 0, mx4 0 2 10 0], ![0, 3, 0, 0]⟩
  | 4 => ⟨[z3, pb4 3 0 0, mx4 0 0 6 0, mx4 0 2 7 0], ![0, 0, 3, 0]⟩
  | 5 => ⟨[z3, pb4 3 0 0, mx4 0 0 3 0, mx4 0 2 4 0], ![0, 0, 6, 0]⟩
  | 6 => ⟨[z3, mx4 0 0 3 0, mx4 0 2 4 0], ![3, 0, 0, 0]⟩ | _ => ⟨[z3, mx4 0 2 1 0], ![0, 0, 3, 0]⟩
private theorem exc_discAlt {k : ℕ} (hk : k ≤ 7 := by decide) :
    excExponent (discAltSeq k) = 3 := by
  interval_cases k <;> rw [exc_list] <;> simp [discAltSeq, lMin]
private theorem discAltSeq_step {k : ℕ} (hk : k ≤ 6 := by decide) :
    simulatorStep (discAltSeq k) = discAltSeq (k + 1) :=
  step_cen (j := if k = 0 ∨ k = 2 then 1 else if k = 3 ∨ k = 4 ∨ k = 6 then 2 else 0)
    (exc_discAlt (by omega)) (by interval_cases k <;> rw [selectCenter_def] <;> simp [discAltSeq])
    (by interval_cases k <;> simp [discAltSeq])
    fun u ↦ by interval_cases k <;> fin_cases u <;> simp [updateBoundary_def, discAltSeq]
private abbrev filt2 {α : Type*} [DecidableEq α] (l : List α) (p₁ p₂ : α) : List α :=
  l.filter fun x ↦ decide (x = p₁ ∨ x = p₂)
private theorem filt2_comm {α : Type*} [DecidableEq α] (l : List α) (a b : α) :
    filt2 l a b = filt2 l b a := by simp only [filt2, or_comm]
private theorem pstep_pb {S R R' : TaggedHypersurface 3} {k : ℕ}
    (hSR : PermBnd (simulatorTrajectory S k) R) (hstep : simulatorStep R = R') (t₀ : String)
    (e₀ : Fin 4 →₀ ℕ) (j : Fin 3) (hm : (t₀, e₀) ∈ R.monomials ∧ ∀ p ∈ R.monomials,
      isPureBaseExponent p.2 = true → p.2 ≠ e₀ → expDeg p.2 < e₀ j.castSucc := by
      simp [-isPureBaseExponent_eq_true_iff, discSeq, discAltSeq, discCounterexampleInput_def])
    (hpj : isPureBaseExponent e₀ = true ∧ 0 < e₀ j.castSucc := by simp) :
    PermBnd (simulatorTrajectory S (k + 1)) R' := (simulatorTrajectory_succ S k).symm ▸ hstep ▸
  step_perm hSR (cen_congr_pb hSR.1 hm.1 hpj.1 hpj.2 hm.2)
private theorem filter2_rwm {n : ℕ} (v : Fin (n + 1)) (exc : ℕ)
    {p₁ p₂ q₁ q₂ : String × (Fin (n + 1) →₀ ℕ)}
    (hq₁ : rewriteExponent v exc p₁.2 = q₁.2 ∧ q₁.1 = p₁.1 ∧ q₁.2 ≠ 0)
    (hq₂ : rewriteExponent v exc p₂.2 = q₂.2 ∧ q₂.1 = p₂.1 ∧ q₂.2 ≠ 0)
    {ms : List (String × (Fin (n + 1) →₀ ℕ))}
    (huniq : ∀ p ∈ ms, (rewriteExponent v exc p.2 = q₁.2 → p = p₁) ∧
      (rewriteExponent v exc p.2 = q₂.2 → p = p₂)) : filt2 (rewriteMonomials v exc ms) q₁ q₂ =
      (filt2 ms p₁ p₂).map fun p ↦ (p.1, rewriteExponent v exc p.2) := by
  dsimp only [filt2]; induction ms with | nil => rw [rewriteMonomials_nil]; rfl | cons p ps ih =>
    have ih' := ih fun r hr ↦ huniq r (List.mem_cons_of_mem _ hr); rw [rewriteMonomials_cons]
    by_cases hz : rewriteExponent v exc p.2 = 0
    · have hnp : ¬ (p = p₁ ∨ p = p₂) :=
        fun h ↦ h.elim (fun h ↦ hq₁.2.2 (hq₁.1 ▸ h ▸ hz)) (fun h ↦ hq₂.2.2 (hq₂.1 ▸ h ▸ hz))
      simp only [hz, ↓reduceIte, List.filter_cons, decide_eq_false hnp, Bool.false_eq_true, ih']
    · simp only [hz, ↓reduceIte, List.filter_cons]; by_cases hp : p = p₁ ∨ p = p₂
      · simp only [decide_eq_true hp, ↓reduceIte, List.map_cons, ih']
        rcases hp with rfl | rfl <;> simp [Prod.ext_iff, hq₁.2.1, hq₁.1, hq₂.2.1, hq₂.1]
      · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte, ih']
        exact ite_eq_right fun h ↦ hp ((of_decide_eq_true h).elim (fun h ↦ .inl ((huniq p
          List.mem_cons_self).1 (congrArg Prod.snd h))) (fun h ↦ .inr ((huniq p
          List.mem_cons_self).2 (congrArg Prod.snd h))))
private theorem cen_pair {S₁ S₂ : TaggedHypersurface 3} {p₁ p₂ : String × (Fin 4 →₀ ℕ)}
    (hperm : S₁.monomials.Perm S₂.monomials)
    (hpair : filt2 S₁.monomials p₁ p₂ = filt2 S₂.monomials p₁ p₂)
    (honly : ∀ p ∈ S₂.monomials, isPureBaseExponent p.2 = true → p = p₁ ∨ p = p₂ := by
      simp [-isPureBaseExponent_eq_true_iff, discSeq, discAltSeq])
    (hne : (S₂.monomials.filterMap fun p ↦ pureBaseEntry? p.2) ≠ [] := by
      simp [discSeq, discAltSeq]) : selectCenter S₁ = selectCenter S₂ := by
  have hfm {ms : List (String × (Fin 4 →₀ ℕ))} (hms : ∀ p ∈ ms,
      isPureBaseExponent p.2 = true → p = p₁ ∨ p = p₂) : ms.filterMap (fun p ↦
      pureBaseEntry? p.2) = (filt2 ms p₁ p₂).filterMap fun p ↦ pureBaseEntry? p.2 := by
    dsimp only [filt2]; induction ms with | nil => rfl | cons p ps ih =>
      have ih' := ih fun r hr ↦ hms r (List.mem_cons_of_mem _ hr)
      simp only [List.filterMap_cons, List.filter_cons]; by_cases hp : p = p₁ ∨ p = p₂
      · simp only [decide_eq_true hp, ↓reduceIte, List.filterMap_cons, ih']
      · have hnone : pureBaseEntry? p.2 = none := by
          rw [pureBaseEntry?_def]; split_ifs with hpb
          exacts [absurd (hms p List.mem_cons_self hpb) hp, rfl]
        simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte, hnone, ih']
  cases h2 : S₂.monomials.filterMap (fun p ↦ pureBaseEntry? p.2) with
  | nil => exact absurd h2 hne | cons _ _ => rw [selectCenter_def, selectCenter_def,
      hfm fun p hp ↦ honly p (hperm.mem_iff.mp hp), hpair, ← hfm honly, h2]
private theorem pstep_pair {S R R' : TaggedHypersurface 3} {k : ℕ}
    (p₁ p₂ : String × (Fin 4 →₀ ℕ)) (hSR : PermBnd (simulatorTrajectory S k) R)
    (hstep : simulatorStep R = R') (hpair : filt2 (simulatorTrajectory S k).monomials p₁ p₂ =
      filt2 R.monomials p₁ p₂) (honly : ∀ p ∈ R.monomials, isPureBaseExponent p.2 = true →
      p = p₁ ∨ p = p₂ := by simp [-isPureBaseExponent_eq_true_iff, discSeq, discAltSeq])
    (hne : (R.monomials.filterMap fun p ↦ pureBaseEntry? p.2) ≠ [] := by
      simp [discSeq, discAltSeq]) : PermBnd (simulatorTrajectory S (k + 1)) R' :=
  (simulatorTrajectory_succ S k).symm ▸ hstep ▸ step_perm hSR (cen_pair hSR.1 hpair honly hne)
private theorem pair_dichot {α : Type*} [DecidableEq α] {p₁ p₂ : α} (hne : p₁ ≠ p₂)
    {l r : List α} (hperm : l.Perm r) (hnd : r.Nodup) (h1 : p₁ ∈ r) (h2 : p₂ ∈ r) :
    filt2 l p₁ p₂ = [p₁, p₂] ∨ filt2 l p₁ p₂ = [p₂, p₁] := by
  set fl := filt2 l p₁ p₂; have hnd_fl : fl.Nodup := (hperm.nodup_iff.mpr hnd).filter _
  have hm1 : p₁ ∈ fl := List.mem_filter.mpr ⟨hperm.mem_iff.mpr h1, by simp⟩
  have hm2 : p₂ ∈ fl := List.mem_filter.mpr ⟨hperm.mem_iff.mpr h2, by simp⟩
  have hsub : ∀ x ∈ fl, x = p₁ ∨ x = p₂ := fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2
  rcases fl with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩; · cases hm1
  · exact absurd ((List.mem_singleton.mp hm1).trans (List.mem_singleton.mp hm2).symm) hne
  · rcases hsub a (by simp) with rfl | rfl <;> rcases hsub b (by simp) with rfl | rfl
    exacts [by simp at hnd_fl, Or.inl rfl, Or.inr rfl, by simp at hnd_fl]
  · rcases hsub a (by simp) with rfl | rfl <;> rcases hsub b (by simp) with rfl | rfl <;>
      rcases hsub c (by simp) with rfl | rfl <;> simp at hnd_fl
private theorem pstep_track {S R R' : TaggedHypersurface 3} {k : ℕ} (j : Fin 3)
    {p₁ p₂ : String × (Fin 4 →₀ ℕ)} (q₁ q₂ : String × (Fin 4 →₀ ℕ))
    (hSR : PermBnd (simulatorTrajectory S k) R) (hstep : simulatorStep R = R')
    (hcen : selectCenter (simulatorTrajectory S k) = selectCenter R)
    (hpairS : filt2 (simulatorTrajectory S k).monomials p₁ p₂ = [p₁, p₂])
    (hcenR : selectCenter R = .baseElim j := by rw [selectCenter_def]; simp [discSeq, discAltSeq])
    (hexc : excExponent R = 3 := by rw [exc_list]; simp [discSeq, discAltSeq, lMin])
    (huniq : ∀ p ∈ R.monomials, (rewriteExponent j.castSucc 3 p.2 = q₁.2 → p = p₁) ∧
      (rewriteExponent j.castSucc 3 p.2 = q₂.2 → p = p₂) := by simp [discSeq, discAltSeq])
    (hq₁ : rewriteExponent j.castSucc 3 p₁.2 = q₁.2 ∧ q₁.1 = p₁.1 ∧ q₁.2 ≠ 0 := by simp)
    (hq₂ : rewriteExponent j.castSucc 3 p₂.2 = q₂.2 ∧ q₂.1 = p₂.1 ∧ q₂.2 ≠ 0 := by simp) :
    PermBnd (simulatorTrajectory S (k + 1)) R' ∧
      filt2 (simulatorTrajectory S (k + 1)).monomials q₁ q₂ = [q₁, q₂] := by
  refine ⟨by simpa only [simulatorTrajectory_succ, hstep] using step_perm hSR hcen, ?_⟩
  rw [simulatorTrajectory_succ, simulatorStep_def, hcen, hcenR, BlowupCenter.chartVar_baseElim,
    (exc_perm hSR.1).trans hexc]; dsimp only
  rw [filter2_rwm j.castSucc 3 hq₁ hq₂ (fun p hp ↦ huniq p (hSR.1.mem_iff.mp hp)), hpairS]
  simp [Prod.ext_iff, hq₁.2.1, hq₁.1, hq₂.2.1, hq₂.1]

/-- Polynomial-presentation universality for Lemma 2:
over any field (in particular of characteristic $3$), every canonical `TaggedHypersurface 3`
presentation of `discCounterexamplePoly K` violates `IsHarnessBoundedDelay` for window $m = 5$. -/
theorem disc_counterexample_poly_violates_m5 {K : Type*} [Field K]
    {S : TaggedHypersurface 3} (hS : IsPolynomialPresentation S (discCounterexamplePoly K)) :
    ¬ IsHarnessBoundedDelay 3 rDisc S 30 5 := by
  let T := simulatorTrajectory S; have hs0 : PermBnd (T 0) (discSeq 0) := by
    simpa only [T, simulatorTrajectory_zero, discSeq] using
      perm_monomials_of_isPolynomialPresentation hS
        (isPolynomialPresentation_discCounterexampleInput K)
  have hs1 := pstep_pb hs0 discSeq_step tagPureBase (mkExp4 12 0 0 0) 0
  have hs2 := pstep_pb hs1 discSeq_step tagPureBase (mkExp4 9 0 0 0) 0
  have fv {U R : TaggedHypersurface 3} (h : PermBnd U R) := featureVec_congr_perm 3 h.1 h.2
  rcases pair_dichot (p₁ := pb4 6 0 0) (p₂ := pb4 0 6 0) (by simp) hs2.1
      (by simp [discSeq]) (by simp [discSeq]) (by simp [discSeq]) with hxy2 | hyx2
  · obtain ⟨hs3, hpair3⟩ := pstep_track 0 (pb4 3 0 0) (pb4 0 6 0) hs2 discSeq_step
      (cen_pair hs2.1 (by rw [hxy2]; simp [discSeq])) hxy2
    obtain ⟨hs4, hpair4⟩ := pstep_track 1 (pb4 3 0 0) (pb4 0 3 0) hs3 discSeq_step
      (cen_congr_pb hs3.1 (t₀ := tagPureBase) (e₀ := mkExp4 0 6 0 0) (j := 1) (by simp [discSeq])
        (hmax := by simp [-isPureBaseExponent_eq_true_iff, discSeq])) hpair3
    have hs5 := pstep_pair (pb4 3 0 0) (pb4 0 3 0) hs4 discSeq_step
      (by simpa [discSeq] using hpair4)
    have hs6 := pstep_pb hs5 discSeq_step tagPureBase (mkExp4 0 3 0 0) 1
    have hs7 := pstep_pb hs6 discSeq_step tagMixed (mkExp4 0 0 9 0) 2
    have hs8 := pstep_pb hs7 discSeq_step tagMixed (mkExp4 0 0 6 0) 2
    have hs9 := pstep_pb hs8 discSeq_step tagMixed (mkExp4 0 0 3 0) 2
    have hfeat : ∀ j ≤ 9, featureVec 3 (T j) =
        featureVec 3 (simulatorTrajectory discCounterexampleInput j) := by
      intro j hj; rw [disc_traj_eq hj]; interval_cases j
      exacts [fv hs0, fv hs1, fv hs2, fv hs3, fv hs4, fv hs5, fv hs6, fv hs7, fv hs8, fv hs9]
    refine not_isHarnessBoundedDelay_of_window (t := 4) (by decide) (fun j hj ↦
      not_mono_of_feat_eq (hfeat j hj) (disc_not_mono_le9 hj)) ?_
    rw [rb_congr rDisc (by decide) hfeat, rb_congr rDisc le_rfl hfeat]; exact disc_rb_4_le_9
  · have ha2 : PermBnd (T 2) (discAltSeq 0) :=
      ⟨hs2.1.trans (List.Perm.cons _ (List.Perm.swap _ _ _)), hs2.2⟩
    obtain ⟨ha3, hpair3⟩ := pstep_track 1 (pb4 0 3 0) (pb4 6 0 0) ha2 discAltSeq_step
      (cen_pair ha2.1 (by rw [filt2_comm, hyx2]; simp [discAltSeq]))
      ((filt2_comm _ _ _).trans hyx2)
    obtain ⟨ha4, hpair4⟩ := pstep_track 0 (pb4 0 3 0) (pb4 3 0 0) ha3 discAltSeq_step
      (cen_congr_pb ha3.1 (t₀ := tagPureBase) (e₀ := mkExp4 6 0 0 0) (j := 0)
        (by simp [discAltSeq]) (hmax := by simp [-isPureBaseExponent_eq_true_iff, discAltSeq]))
      hpair3; have ha5 := pstep_pair (pb4 0 3 0) (pb4 3 0 0) ha4 discAltSeq_step
      (by simpa [discAltSeq] using hpair4)
    have ha6 := pstep_pb ha5 discAltSeq_step tagMixed (mkExp4 0 0 9 0) 2
    have ha7 := pstep_pb ha6 discAltSeq_step tagMixed (mkExp4 0 0 6 0) 2
    have h4r : rDisc (featureVec 3 (discAltSeq 2)) = toLex ![3, 915, 522, 5000, 220] :=
      rDisc_eval (by simp [discAltSeq]) (by simp [discAltSeq]) exc_discAlt 3 0 0 1 2 1 2 18 3 1 3
        915 522 5000 220 0 (by simp [discFeats3, discAltSeq, padic3_3, lMin, choose_6_3]) (by
          rw [f14_of3 (by rw [feat0MaxOrder_def, exc_discAlt])]; simp [discAltSeq, ts3, lMin]
          norm_num) ⟨by norm_num, by norm_num,
          by rw [max_eq_left (by norm_num), add_zero, Real.log_one]; norm_num, by norm_num⟩
    have h4val : ofLex (rDisc (featureVec 3 (T 4))) 0 = 3 ∧
        ofLex (rDisc (featureVec 3 (T 4))) 1 = 915 := by rw [fv ha4, h4r]; exact ⟨rfl, rfl⟩
    have d31 {U R : TaggedHypersurface 3} (hTR : PermBnd U R)
        (he : excExponent R = 3 := by rw [exc_list]; simp [discAltSeq, lMin])
        (hf1 : feat1ElimOrder R = 3 := by rw [f1_list]; simp [discAltSeq, lMin])
        (hr : z3 ∈ R.monomials ∧ (R.monomials.map Prod.snd).Nodup ∧ ((R.monomials.map
          Prod.snd).filter fun e ↦ decide (e 3 = 0 ∧ expDeg e = 3)).length = 1 := by
          simp [discAltSeq]) := (fv hTR).symm ▸ disc_lt_lbs h4val hr.1 hr.2.1 3 1 he hf1 hr.2.2
    have nm {k : ℕ} {R : TaggedHypersurface 3} (h : PermBnd (T k) R) (hz : z3 ∈ R.monomials := by
      simp [discSeq, discAltSeq, discCounterexampleInput_def]) := not_mono_z3 (h.1.mem_iff.mpr hz)
    have finishTail (h8m : ¬ IsMonomialPhase (T 8)) (h9m : ¬ IsMonomialPhase (T 9))
        (h8lt : rDisc (featureVec 3 (T 4)) < rDisc (featureVec 3 (T 8)))
        (h9lt : rDisc (featureVec 3 (T 4)) < rDisc (featureVec 3 (T 9))) :
        ¬ IsHarnessBoundedDelay 3 rDisc S 30 5 := by
      refine not_isHarnessBoundedDelay_of_window (t := 4) (by decide) (fun j hj ↦ ?_)
        (le_runningBest_iff.mpr fun i hi ↦ ?_)
      · interval_cases j
        exacts [nm hs0, nm hs1, nm hs2, nm ha3, nm ha4, nm ha5, nm ha6, nm ha7, h8m, h9m]
      · rcases le_or_gt i 4 with hi4 | hi4; · exact runningBest_le_apply hi4
        refine (runningBest_le_apply le_rfl).trans (le_of_lt ?_); interval_cases i
        exacts [d31 ha5, d31 ha6, (by
          rw [fv ha7]; exact disc_lt_lbs h4val (by simp [discAltSeq]) (by simp [discAltSeq]) 3 2
            exc_discAlt (by rw [f1_list]; simp [discAltSeq, lMin]) (by simp [discAltSeq])
            (f5_lb := 1) (hf5 := by simp [feat5ShadePenalty_def, discAltSeq])), h8lt, h9lt]
    rcases pair_dichot (p₁ := pb4 3 0 0) (p₂ := mx4 0 0 3 0) (by simp) ha7.1
        (by simp [discAltSeq]) (by simp [discAltSeq]) (by simp [discAltSeq]) with h7xw | h7wx
    · have ha8 := pstep_pair (pb4 3 0 0) (mx4 0 0 3 0) ha7 discAltSeq_step
        (by simpa [discAltSeq] using h7xw)
      have ha9 := pstep_pb ha8 discAltSeq_step tagMixed (mkExp4 0 0 3 0) 2
      exact finishTail (nm ha8) (nm ha9) (d31 ha8) (d31 ha9)
    · set B7 : TaggedHypersurface 3 := ⟨[z3, mx4 0 0 3 0, pb4 3 0 0, mx4 0 2 4 0], ![0, 0, 6, 0]⟩
      set B8 : TaggedHypersurface 3 := ⟨[z3, pb4 3 0 0, mx4 0 2 1 0], ![0, 0, 9, 0]⟩
      set B9 : TaggedHypersurface 3 := ⟨[z3, mx4 0 2 1 0], ![3, 0, 0, 0]⟩
      have hb7 : PermBnd (T 7) B7 := ⟨ha7.1.trans (.cons _ (.swap _ _ _)), ha7.2⟩
      have hb8 := pstep_pair (mx4 0 0 3 0) (pb4 3 0 0) hb7 (R' := B8) (step_cen (j := 2)
        (by rw [exc_list]; simp [B7, lMin]) (by rw [selectCenter_def]; simp [B7])
        (by simp [B7, B8]) fun u ↦ by fin_cases u <;> simp [updateBoundary_def, B7, B8])
        (by rw [filt2_comm, h7wx]; simp [B7]) (by simp [-isPureBaseExponent_eq_true_iff, B7])
        (by simp [B7]); have he8 : excExponent B8 = 3 := by rw [exc_list]; simp [B8, lMin]
      have hb9 := pstep_pb hb8 (R' := B9) (step_cen (j := 0) he8
        (by rw [selectCenter_def]; simp [B8]) (by simp [B8, B9]) fun u ↦ by
          fin_cases u <;> simp [updateBoundary_def, B8, B9]) tagPureBase (mkExp4 3 0 0 0) 0
        (by simp [-isPureBaseExponent_eq_true_iff, B8])
      refine finishTail (nm hb8 (by simp [B8])) (nm hb9 (by simp [B9])) (by
        rw [fv hb8]; exact disc_lt_lbs h4val (by simp [B8]) (by simp [B8]) 3 2 he8
          (by rw [f1_list]; simp [B8, lMin]) (by simp [B8]) (f14_num := 2) (hf14 := by
            rw [f14_of3 (by rw [feat0MaxOrder_def, he8])]; simp [B8, ts3, lMin, le_min_iff]
            norm_num)) (d31 hb9 (by rw [exc_list]; simp [B9, lMin])
        (by rw [f1_list]; simp [B9, lMin]) (by simp [B9]))

end Papers.arxiv_2602_06553
