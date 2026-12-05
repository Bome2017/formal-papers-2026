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
public import Papers.arxiv_2602_06553.Features

/-!
# Evolved Robust Ranker $\mathcal{R}_{100}$, Counterexample Repair, and Conjecture 2

Formalizes Section 7.3, Appendix B.3, and Conjecture 2 of Gergely Bérczi, *Evolving Ranking
Functions for Canonical
Blow-Ups in Positive Characteristic* (`arXiv:2602.06553v1`): `tanh_nonneg_of_nonneg`,
`tanh_lt_one`, `abs_tanh_lt_one`, `saturatedScore` and
`saturatedScore_solve_dominates_penalty_reduction`, `r100BaselineAcc` through `r100PathologyTerm`,
`r100Raw`, `r100`, `r100_monomial_norm`, `stoppingIndex_discCounterexampleInput_30`,
`r100_repairs_disc_counterexample_m5`, `IsMonicPurelyInseparableDim4P3Poly`,
`DiscretizedRankingConjecture`, `IsHeavyTailMixedExtension`, `R100HeavyTailConjecture`, and
intended-domain non-vacuity over `ZMod 3`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_06553
open MvPolynomial

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### 1. Hyperbolic Tangent Bounds and Saturated Curriculum Objective -/

private lemma tanh_eq_one_sub_two_div (x : ℝ) : Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  have hexp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hden2 : Real.exp (2 * x) + 1 ≠ 0 := by positivity
  have h2x : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add, two_mul]
  have hneg : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.tanh_eq, ← mul_div_mul_right _ _ hexp, sub_mul, add_mul, h2x, hneg, sub_div' hden2]; ring
private lemma strictMono_tanh : StrictMono Real.tanh := fun x y hxy ↦ by
  rw [tanh_eq_one_sub_two_div, tanh_eq_one_sub_two_div]
  have hlt : Real.exp (2 * x) + 1 < Real.exp (2 * y) + 1 := by
    linarith [Real.exp_lt_exp.mpr (show 2 * x < 2 * y by linarith)]
  linarith [div_lt_div_of_pos_left two_pos (by positivity) hlt]
private lemma monotone_tanh : Monotone Real.tanh := strictMono_tanh.monotone
private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  simpa using strictMono_tanh hx
/-- Nonnegativity of `Real.tanh x` for $x \ge 0$. -/
theorem tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  simpa using monotone_tanh hx
/-- Upper bound $\tanh x < 1$ on $\mathbb{R}$. -/
theorem tanh_lt_one (x : ℝ) : Real.tanh x < 1 := Real.tanh_lt_one x
/-- Absolute-value bound $|\tanh x| < 1$ on $\mathbb{R}$. -/
theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := Real.abs_tanh_lt_one x
private lemma tanh_two_fifths_lt_half : Real.tanh (2 / 5 : ℝ) < 1 / 2 := by
  rw [tanh_eq_one_sub_two_div]
  have hexp : Real.exp (2 * (2 / 5 : ℝ)) < 3 :=
    (Real.exp_lt_exp.mpr (by norm_num)).trans Real.exp_one_lt_three
  have hdiv : (1 / 2 : ℝ) < 2 / (Real.exp (2 * (2 / 5 : ℝ)) + 1) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  linarith
/-- Saturated stage-level curriculum score $2 N_{\mathrm{solved}} - \sum_i \tanh(v_i / 10)$. -/
def saturatedScore (violations : List ℕ) : ℝ :=
  2 * ((violations.filter (· == 0)).length : ℝ) -
    (violations.map fun v : ℕ ↦ Real.tanh ((v : ℝ) / 10)).sum
theorem saturatedScore_def (violations : List ℕ) : saturatedScore violations =
    2 * ((violations.filter (· == 0)).length : ℝ) -
      (violations.map fun v : ℕ ↦ Real.tanh ((v : ℝ) / 10)).sum := (rfl)
private lemma saturatedScore_append_cons (pre suf : List ℕ) (v : ℕ) :
    saturatedScore (pre ++ v :: suf) =
      2 * (((pre.filter (· == 0)).length + (suf.filter (· == 0)).length : ℕ) : ℝ) -
        ((pre.map fun u : ℕ ↦ Real.tanh ((u : ℝ) / 10)).sum +
          (suf.map fun u : ℕ ↦ Real.tanh ((u : ℝ) / 10)).sum) +
        ((if v = 0 then (2 : ℝ) else 0) - Real.tanh ((v : ℝ) / 10)) := by
  rw [saturatedScore_def, List.filter_append, List.filter_cons, List.length_append,
    List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  by_cases hv : v = 0 <;> simp [hv] <;> ring
/-- Solving an unsolved case ($v_0 > 0 \mapsto 0$) increases `saturatedScore` by $> 2$. -/
theorem saturatedScore_solve_gain (pre suf : List ℕ) {v₀ : ℕ} (hv₀ : 0 < v₀) :
    2 < saturatedScore (pre ++ 0 :: suf) - saturatedScore (pre ++ v₀ :: suf) := by
  rw [saturatedScore_append_cons, saturatedScore_append_cons]
  have htanh : 0 < Real.tanh ((v₀ : ℝ) / 10) := tanh_pos_of_pos (by positivity)
  simp only [↓reduceIte, hv₀.ne', Nat.cast_zero, zero_div, Real.tanh_zero]; linarith
/-- Any nonzero-to-nonzero violation change ($v_1, v_2 > 0$) alters `saturatedScore` by $< 1$. -/
theorem saturatedScore_nonzero_change_abs_lt_one (pre suf : List ℕ) {v₁ v₂ : ℕ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    |saturatedScore (pre ++ v₁ :: suf) - saturatedScore (pre ++ v₂ :: suf)| < 1 := by
  rw [saturatedScore_append_cons, saturatedScore_append_cons]
  have ht1 : 0 < Real.tanh ((v₁ : ℝ) / 10) := tanh_pos_of_pos (by positivity)
  have ht2 : 0 < Real.tanh ((v₂ : ℝ) / 10) := tanh_pos_of_pos (by positivity)
  simp only [hv₁.ne', hv₂.ne', ↓reduceIte]
  exact abs_lt.mpr ⟨by linarith [tanh_lt_one ((v₁ : ℝ) / 10)],
    by linarith [tanh_lt_one ((v₂ : ℝ) / 10)]⟩
/-- Dominance property of `saturatedScore` (Section 7.3): solving any failing case ($v_0 \mapsto 0$,
gain $> 2$) strictly dominates every nonzero penalty reduction ($v_1 \mapsto v_2$, gain $< 1$). -/
theorem saturatedScore_solve_dominates_penalty_reduction (pre suf : List ℕ)
    {v₀ v₁ v₂ : ℕ} (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    saturatedScore (pre ++ v₁ :: suf) - saturatedScore (pre ++ v₂ :: suf) < 1 ∧
      saturatedScore (pre ++ v₂ :: suf) - saturatedScore (pre ++ v₁ :: suf) < 1 ∧
      2 < saturatedScore (pre ++ 0 :: suf) - saturatedScore (pre ++ v₀ :: suf) ∧
      saturatedScore (pre ++ v₂ :: suf) < saturatedScore (pre ++ 0 :: suf) := by
  have habs := abs_lt.mp (saturatedScore_nonzero_change_abs_lt_one pre suf hv₁ hv₂)
  exact ⟨habs.2, by linarith [habs.1], saturatedScore_solve_gain pre suf hv₀,
    by linarith [saturatedScore_solve_gain pre suf hv₂]⟩

/-! ### 2. Final Robust Ranker $\mathcal{R}_{100}$ and Monomial Normalization -/

/-- Baseline Frobenius-depth and boundary accumulator $A = 10 f_{24}^2 + 5 f_{25}$ in $c_4$. -/
def r100BaselineAcc (f : Fin 26 → ℝ) : ℝ := 10.0 * f 24 ^ 2 + 5.0 * f 25
theorem r100BaselineAcc_def (f : Fin 26 → ℝ) :
    r100BaselineAcc f = 10.0 * f 24 ^ 2 + 5.0 * f 25 := (rfl)
/-- Jacobian pathology signal $J = f_6 + (1 - f_{23}) + f_{12} + f_{13}$ in $c_4$. -/
def r100JacSignal (f : Fin 26 → ℝ) : ℝ := f 6 + (1.0 - f 23) + f 12 + f 13
theorem r100JacSignal_def (f : Fin 26 → ℝ) :
    r100JacSignal f = f 6 + (1.0 - f 23) + f 12 + f 13 := (rfl)
/-- Clamped Jacobian pathology activation $\alpha = \max(0, \tanh(J + f_{21}/(1 + f_{22})))$. -/
def r100JacActivation (f : Fin 26 → ℝ) : ℝ :=
  max 0 (Real.tanh (r100JacSignal f + f 21 / (1.0 + f 22)))
theorem r100JacActivation_def (f : Fin 26 → ℝ) :
    r100JacActivation f = max 0 (Real.tanh (r100JacSignal f + f 21 / (1.0 + f 22))) := (rfl)
/-- Inseparability and wildness signal $W = f_{10} + f_{18} + f_5 + f_{19} f_{20} + f_4$. -/
def r100WildSignal (f : Fin 26 → ℝ) : ℝ := f 10 + f 18 + f 5 + f 19 * f 20 + f 4
theorem r100WildSignal_def (f : Fin 26 → ℝ) :
    r100WildSignal f = f 10 + f 18 + f 5 + f 19 * f 20 + f 4 := (rfl)
/-- Clamped inseparability/wildness activation $\beta = \max(0, \tanh(W / 5))$. -/
def r100WildActivation (f : Fin 26 → ℝ) : ℝ := max 0 (Real.tanh (r100WildSignal f / 5.0))
theorem r100WildActivation_def (f : Fin 26 → ℝ) :
    r100WildActivation f = max 0 (Real.tanh (r100WildSignal f / 5.0)) := (rfl)
/-- Clamped effort pressure $\gamma = \max(0, \tanh((f_{24} + f_{25} + f_4) / 10))$. -/
def r100EffortPressure (f : Fin 26 → ℝ) : ℝ := max 0 (Real.tanh ((f 24 + f 25 + f 4) / 10.0))
theorem r100EffortPressure_def (f : Fin 26 → ℝ) :
    r100EffortPressure f = max 0 (Real.tanh ((f 24 + f 25 + f 4) / 10.0)) := (rfl)
/-- Catastrophe magnitude coefficient $\kappa = 1000 (1 + \tanh((A + f_4 + f_5 + f_{18})/100))$. -/
def r100CatastropheCoeff (f : Fin 26 → ℝ) : ℝ :=
  1000.0 * (1.0 + Real.tanh ((r100BaselineAcc f + f 4 + f 5 + f 18) / 100.0))
theorem r100CatastropheCoeff_def (f : Fin 26 → ℝ) : r100CatastropheCoeff f =
    1000.0 * (1.0 + Real.tanh ((r100BaselineAcc f + f 4 + f 5 + f 18) / 100.0)) := (rfl)
/-- Blended pathology activation $\sigma = 0.01 + 0.5\alpha + 0.5\beta + 0.1\gamma$. -/
def r100ActivationStrength (f : Fin 26 → ℝ) : ℝ :=
  0.01 + 0.5 * r100JacActivation f + 0.5 * r100WildActivation f + 0.1 * r100EffortPressure f
theorem r100ActivationStrength_def (f : Fin 26 → ℝ) : r100ActivationStrength f =
    0.01 + 0.5 * r100JacActivation f + 0.5 * r100WildActivation f + 0.1 * r100EffortPressure f :=
  (rfl)
/-- Contextual pathology interaction term $P = \kappa \exp(\sigma)$ in $c_4$. -/
def r100PathologyTerm (f : Fin 26 → ℝ) : ℝ :=
  r100CatastropheCoeff f * Real.exp (r100ActivationStrength f)
theorem r100PathologyTerm_def (f : Fin 26 → ℝ) :
    r100PathologyTerm f = r100CatastropheCoeff f * Real.exp (r100ActivationStrength f) := (rfl)
/-- Five-component pre-discretization rank vector $(c_1, c_2, c_3, c_4, c_5)$ of
$\mathcal{R}_{100}$ (Section 7.3 and Appendix B.3). -/
def r100Raw (f : Fin 26 → ℝ) : Fin 5 → ℝ :=
  ![if f 9 = 1 then 0 else f 0,
    1.0 * f 14 + 0.1 * f 21 + 0.1 * f 1 + 0.8 * f 23 + 0.5 * f 7 + 0.2 * f 17,
    f 10 + 2.0 * f 19 + 0.5 * f 20 + 0.1 * f 4 + 0.2 * f 12 + 0.1 * f 13,
    -(r100BaselineAcc f + r100PathologyTerm f),
    f 18 + f 5 + 0.5 * f 8 + 2.0 * f 6 + 0.1 * f 15 - 0.1 * f 22]
theorem r100Raw_def (f : Fin 26 → ℝ) : r100Raw f =
    ![if f 9 = 1 then 0 else f 0,
      1.0 * f 14 + 0.1 * f 21 + 0.1 * f 1 + 0.8 * f 23 + 0.5 * f 7 + 0.2 * f 17,
      f 10 + 2.0 * f 19 + 0.5 * f 20 + 0.1 * f 4 + 0.2 * f 12 + 0.1 * f 13,
      -(r100BaselineAcc f + r100PathologyTerm f),
      f 18 + f 5 + 0.5 * f 8 + 2.0 * f 6 + 0.1 * f 15 - 0.1 * f 22] := (rfl)
section R100RawSimp
variable (f : Fin 26 → ℝ)
@[simp] theorem r100Raw_0 : r100Raw f 0 = if f 9 = 1 then 0 else f 0 := (rfl)
@[simp] theorem r100Raw_1 : r100Raw f 1 =
    1.0 * f 14 + 0.1 * f 21 + 0.1 * f 1 + 0.8 * f 23 + 0.5 * f 7 + 0.2 * f 17 := (rfl)
@[simp] theorem r100Raw_2 :
    r100Raw f 2 = f 10 + 2.0 * f 19 + 0.5 * f 20 + 0.1 * f 4 + 0.2 * f 12 + 0.1 * f 13 := (rfl)
@[simp] theorem r100Raw_3 : r100Raw f 3 = -(r100BaselineAcc f + r100PathologyTerm f) := (rfl)
@[simp] theorem r100Raw_4 :
    r100Raw f 4 = f 18 + f 5 + 0.5 * f 8 + 2.0 * f 6 + 0.1 * f 15 - 0.1 * f 22 := (rfl)
end R100RawSimp
/-- Evolved discretized ranking function $\mathcal{R}_{100} = \Pi \circ \mathrm{r100Raw}$ valued in
$\mathrm{Lex}(\mathrm{Fin}\,5 \to \mathbb{N})$. -/
def r100 (f : Fin 26 → ℝ) : Lex (Fin 5 → ℕ) := discretize (r100Raw f)
theorem r100_def (f : Fin 26 → ℝ) : r100 f = discretize (r100Raw f) := (rfl)
/-- Monomial-phase leading-rank normalization for `r100` at parameter `p` when `1 ≤ f_0`. -/
theorem r100_monomial_norm_param (p : ℕ) {n : ℕ} {S : TaggedHypersurface n}
    (h0 : 1 ≤ feat0MaxOrder S) :
    (feat9MonomialPhase S = 1 → ofLex (r100 (featureVec p S)) 0 = 0) ∧
      (feat9MonomialPhase S = 0 → 0 < ofLex (r100 (featureVec p S)) 0) := by
  rw [r100_def]; refine ⟨fun h1 ↦ ?_, fun hne ↦ ?_⟩
  · change discretize (r100Raw (featureVec p S)) 0 = 0; simp [h1]
  · change 0 < discretize (r100Raw (featureVec p S)) 0
    simp only [ofLex_discretize_0, r100Raw_0, featureVec_9, featureVec_0, hne, Nat.cast_zero,
      zero_ne_one, ↓reduceIte, Int.floor_natCast, Int.toNat_natCast]; omega
/-- Monomial-phase leading-rank normalization for `r100` in characteristic $p = 3$. -/
theorem r100_monomial_norm {n : ℕ} {S : TaggedHypersurface n} (h0 : 1 ≤ feat0MaxOrder S) :
    (feat9MonomialPhase S = 1 → ofLex (r100 (featureVec 3 S)) 0 = 0) ∧
      (feat9MonomialPhase S = 0 → 0 < ofLex (r100 (featureVec 3 S)) 0) :=
  r100_monomial_norm_param 3 h0

/-! ### 3. Repair of the Lemma 2 Counterexample (`r100_repairs_disc_counterexample_m5`) -/

private lemma single_last_three_eq_mkExp4 :
    (Finsupp.single (Fin.last 3) 3 : Fin 4 →₀ ℕ) = mkExp4 0 0 0 3 := by ext v; fin_cases v <;> simp
private lemma choose_add_three_eq (d : ℕ) : (d + 3).choose 3 = (d + 1) * (d + 2) * (d + 3) / 6 := by
  have h2 (k : ℕ) : 2 * (k + 2).choose 2 = (k + 1) * (k + 2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
      linarith
  have h3 : 6 * (d + 3).choose 3 = (d + 1) * (d + 2) * (d + 3) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show d + 1 + 3 = (d + 3) + 1 by omega, Nat.choose_succ_succ, mul_add]
      have h2d := h2 (d + 1); rw [show d + 1 + 2 = d + 3 by omega] at h2d
      linear_combination ih + 3 * h2d
  exact (Nat.div_eq_of_eq_mul_right (by decide) h3.symm).symm
private lemma foldr_min_le_of_mem {α : Type*} (f : α → ℕ) :
    ∀ (x : α) (xs : List α) {z : α}, z ∈ x :: xs → xs.foldr (fun y a ↦ min (f y) a) (f x) ≤ f z
  | _, [], _, hz => by rcases List.mem_singleton.mp hz with rfl; exact le_rfl
  | x, y :: xs, z, hz => by
    simp only [List.foldr_cons]; rcases List.mem_cons.mp hz with rfl | h1
    · exact le_trans (Nat.min_le_right _ _) (foldr_min_le_of_mem f z xs List.mem_cons_self)
    · rcases List.mem_cons.mp h1 with rfl | h2
      exacts [Nat.min_le_left _ _, le_trans (Nat.min_le_right _ _)
        (foldr_min_le_of_mem f x xs (List.mem_cons_of_mem _ h2))]
private lemma exists_mem_eq_foldr_min {α : Type*} (f : α → ℕ) :
    ∀ (x : α) (xs : List α), ∃ z ∈ x :: xs, f z = xs.foldr (fun y a ↦ min (f y) a) (f x)
  | x, [] => ⟨x, List.mem_cons_self, rfl⟩
  | x, y :: xs => by
    obtain ⟨z, hz, hfz⟩ := exists_mem_eq_foldr_min f x xs; simp only [List.foldr_cons, ← hfz]
    rcases min_cases (f y) (f z) with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, hm.symm⟩
    · rcases List.mem_cons.mp hz with rfl | hxs
      exacts [⟨z, List.mem_cons_self, hm.symm⟩,
        ⟨z, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxs), hm.symm⟩]
private lemma inf'_toFinset_cons_eq_foldr {α : Type*} [DecidableEq α] (f : α → ℕ)
    (x : α) (xs : List α) (hne : (x :: xs).toFinset.Nonempty) :
    (x :: xs).toFinset.inf' hne f = xs.foldr (fun y a ↦ min (f y) a) (f x) :=
  le_antisymm (by obtain ⟨z, hz, hfz⟩ := exists_mem_eq_foldr_min f x xs
                  exact hfz ▸ Finset.inf'_le f (List.mem_toFinset.mpr hz))
    (Finset.le_inf' hne f fun _ hz ↦ foldr_min_le_of_mem f x xs (List.mem_toFinset.mp hz))
private def jacCount3 (e : Fin 4 →₀ ℕ) : ℕ :=
  (if 0 < e 0 ∧ ¬ 3 ∣ e 0 then 1 else 0) + (if 0 < e 1 ∧ ¬ 3 ∣ e 1 then 1 else 0) +
    (if 0 < e 2 ∧ ¬ 3 ∣ e 2 then 1 else 0)
private def resDeg3 (bnd : Fin 4 → ℕ) (e : Fin 4 →₀ ℕ) : ℕ :=
  (e 0 - bnd 0) + (e 1 - bnd 1) + (e 2 - bnd 2)
private lemma pureZ_head_sets {rest : List (String × (Fin 4 →₀ ℕ))} {bnd : Fin 4 → ℕ}
    (hz : ∀ p ∈ rest, p.2 3 = 0) :
    let S : TaggedHypersurface 3 := ⟨(tagPureZ, mkExp4 0 0 0 3) :: rest, bnd⟩
    ¬ IsMonomialPhase S ∧ pureZExponentSet S = {mkExp4 0 0 0 3} ∧ feat0MaxOrder S = 3 ∧
      baseExponentSet S = (rest.map Prod.snd).toFinset ∧
      (exponentSet S).erase (Finsupp.single (Fin.last 3) (feat0MaxOrder S)) =
        (rest.map Prod.snd).toFinset := by
  intro S
  have hnotMono : ¬ IsMonomialPhase S := by
    rw [isMonomialPhase_iff]; intro ⟨h, _⟩; have := h _ List.mem_cons_self; simp at this
  have hpz : pureZExponentSet S = {mkExp4 0 0 0 3} := by
    ext e; simp only [S, mem_pureZExponentSet_iff, List.mem_cons, Finset.mem_singleton]; constructor
    · rintro ⟨⟨t, heq | hm⟩, hlast, _⟩
      exacts [(Prod.mk.inj heq).2, absurd (hz (t, e) hm) (Nat.pos_iff_ne_zero.mp hlast)]
    · rintro rfl; exact ⟨⟨tagPureZ, Or.inl rfl⟩, by simp, fun j ↦ by fin_cases j <;> simp⟩
  have hf0 : feat0MaxOrder S = 3 := by
    rw [feat0MaxOrder_def, excExponent_eq_of_unique_pureZ (e₀ := mkExp4 0 0 0 3)
      (hpz ▸ Finset.mem_singleton_self _) fun e he ↦ by
        rw [hpz, Finset.mem_singleton] at he; subst he; exact le_rfl]; simp
  have hbase : baseExponentSet S = (rest.map Prod.snd).toFinset := by
    ext e; simp only [S, mem_baseExponentSet_iff, List.mem_cons, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨⟨t, heq | hm⟩, h0⟩; · cases heq; simp at h0
      exact ⟨(t, e), hm, rfl⟩
    · rintro ⟨⟨t, d⟩, hm, rfl⟩; exact ⟨⟨t, Or.inr hm⟩, hz (t, d) hm⟩
  have herase : (exponentSet S).erase (Finsupp.single (Fin.last 3) (feat0MaxOrder S)) =
      (rest.map Prod.snd).toFinset := by
    rw [hf0, single_last_three_eq_mkExp4]; ext e
    simp only [S, Finset.mem_erase, mem_exponentSet_iff, List.mem_cons, List.mem_toFinset,
      List.mem_map]; constructor
    · rintro ⟨hne, t, heq | hm⟩; exacts [absurd (Prod.mk.inj heq).2 hne, ⟨(t, e), hm, rfl⟩]
    · rintro ⟨⟨t, d⟩, hm, rfl⟩; refine ⟨fun h ↦ ?_, t, Or.inr hm⟩
      have h3 := hz (t, d) hm; rw [h] at h3; simp at h3
  exact ⟨hnotMono, hpz, hf0, hbase, herase⟩
private lemma pureZ_head_d1_and_c2 {rest : List (String × (Fin 4 →₀ ℕ))} {bnd : Fin 4 → ℕ}
    (hz : ∀ p ∈ rest, p.2 3 = 0) (hnodup : (rest.map Prod.snd).Nodup) :
    let S : TaggedHypersurface 3 := ⟨(tagPureZ, mkExp4 0 0 0 3) :: rest, bnd⟩
    let es := rest.map Prod.snd
    let f1 : ℕ := match es with
      | [] => 0 | e0 :: es' => es'.foldr (fun e a ↦ min (expDeg e) a) (expDeg e0)
    let f21 : ℕ := (f1 + 1) * (f1 + 2) * (f1 + 3) / 6 - (es.filter fun e ↦ expDeg e == f1).length
    let f7 : ℝ := if f1 = 0 then 3 else 3 / (f1 : ℝ)
    let f14 : ℝ := match es with
      | [] => 0
      | e0 :: es' => ((es'.foldr (fun e a ↦ min (resDeg3 bnd e) a) (resDeg3 bnd e0) : ℕ) : ℝ) / 3
    let f17 : ℕ := (if es.any fun e ↦ decide (0 < e 0) then 1 else 0) +
      (if es.any fun e ↦ decide (0 < e 1) then 1 else 0) +
      (if es.any fun e ↦ decide (0 < e 2) then 1 else 0) + 1
    let f23 : ℕ := (es.map jacCount3).sum
    ¬ IsMonomialPhase S ∧ discretize (r100Raw (featureVec 3 S)) 0 = 3 ∧
      r100Raw (featureVec 3 S) 1 = 1.0 * f14 + 0.1 * (f21 : ℝ) + 0.1 * (f1 : ℝ) +
        0.8 * (f23 : ℝ) + 0.5 * f7 + 0.2 * (f17 : ℝ) := by
  intro S es f1 f21 f7 f14 f17 f23
  obtain ⟨hnotMono, hpz, hf0, hbase, herase⟩ := pureZ_head_sets (bnd := bnd) hz
  have hf0S : feat0MaxOrder S = 3 := hf0
  have hf9 : feat9MonomialPhase S = 0 := feat9MonomialPhase_eq_zero_iff.mpr hnotMono
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have hf1_eq : feat1ElimOrder S = f1 := by
    rw [feat1ElimOrder_def, hbase]
    change (if h : es.toFinset.Nonempty then es.toFinset.inf' h expDeg else 0) = f1
    dsimp only [f1]; cases hes : es with
    | nil => simp
    | cons e0 es' =>
      have hne : (e0 :: es').toFinset.Nonempty := ⟨e0, List.mem_toFinset.mpr List.mem_cons_self⟩
      simp only [hne, ↓reduceDIte, inf'_toFinset_cons_eq_foldr]
  have hf21_eq : feat21HilbertSamuelBase S = f21 := by
    rw [feat21HilbertSamuelBase_eq_choose_sub_card, hf1_eq, choose_add_three_eq,
      minBaseExponentSet_def, hbase, hf1_eq]
    have hfilt : (es.toFinset.filter fun e ↦ expDeg e = f1) =
        (es.filter fun e ↦ expDeg e == f1).toFinset := by ext e; simp
    rw [hfilt, List.toFinset_card_of_nodup (hnodup.filter _)]
  have hf7_eq : feat7NewtonSlope S = f7 := by
    rw [feat7NewtonSlope_def, hf0S, single_last_three_eq_mkExp4, hpz, hf1_eq]; simp [f7]
  have hf14_eq : feat14WeightedOrder S = f14 := by
    rw [feat14WeightedOrder_def, herase]
    change (if h : es.toFinset.Nonempty then es.toFinset.inf' h (weightedTermScore S) else 0) = f14
    dsimp only [f14]; cases hes : es with
    | nil => simp
    | cons e0 es' =>
      have hne : (e0 :: es').toFinset.Nonempty := ⟨e0, List.mem_toFinset.mpr List.mem_cons_self⟩
      simp only [hne, ↓reduceDIte]
      have hwts (e : Fin 4 →₀ ℕ) (he : e ∈ (e0 :: es').toFinset) :
          weightedTermScore S e = (resDeg3 bnd e : ℝ) / 3 := by
        rcases List.mem_map.mp (hes ▸ List.mem_toFinset.mp he) with ⟨p, hp, rfl⟩
        rw [weightedTermScore_def, show p.2 (Fin.last 3) = 0 from hz p hp, hf0S,
          residualBaseDeg_def, Fin.sum_univ_three]; dsimp only [S, resDeg3]; norm_num
      refine le_antisymm ?_ (Finset.le_inf' hne _ fun e he ↦ ?_)
      · obtain ⟨z, hz_mem, hfz⟩ := exists_mem_eq_foldr_min (resDeg3 bnd) e0 es'
        have hz_fin : z ∈ (e0 :: es').toFinset := List.mem_toFinset.mpr hz_mem
        exact (Finset.inf'_le (weightedTermScore S) hz_fin).trans_eq (by rw [hwts z hz_fin, hfz])
      · rw [hwts e he]; exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (foldr_min_le_of_mem (resDeg3 bnd) e0 es' (List.mem_toFinset.mp he)))
          (by positivity)
  have hf17_eq : feat17EmbeddingDim S = f17 := by
    rw [feat17EmbeddingDim_def, huniv]
    have hexp_mem (v : Fin 4) : (∃ e ∈ exponentSet S, 0 < e v) ↔
        (v = 3 ∨ es.any (fun e ↦ decide (0 < e v)) = true) := by
      simp only [S, mem_exponentSet_iff, List.mem_cons, List.any_eq_true, decide_eq_true_eq,
        es, List.mem_map]; constructor
      · rintro ⟨e, ⟨t, heq | hm⟩, hpos⟩
        · rw [(Prod.mk.inj heq).2] at hpos; fin_cases v <;> simp at hpos ⊢
        · exact Or.inr ⟨e, ⟨(t, e), hm, rfl⟩, hpos⟩
      · rintro (rfl | ⟨e, ⟨⟨t, d⟩, hm, rfl⟩, hpos⟩)
        exacts [⟨mkExp4 0 0 0 3, ⟨tagPureZ, Or.inl rfl⟩, by simp⟩, ⟨d, ⟨t, Or.inr hm⟩, hpos⟩]
    have hcard_iff (j : Fin 4) (hj : j ≠ 3) :
        (∃ e ∈ exponentSet S, 0 < e j) ↔ es.any (fun e ↦ decide (0 < e j)) = true := by
      rw [hexp_mem j]; simp [hj]
    have h3 : ∃ e ∈ exponentSet S, 0 < e 3 := (hexp_mem 3).mpr (Or.inl rfl)
    simp only [Finset.filter_insert, Finset.filter_singleton, h3, ↓reduceIte,
      hcard_iff 0 (by decide), hcard_iff 1 (by decide), hcard_iff 2 (by decide)]; dsimp only [f17]
    by_cases b0 : es.any (fun e ↦ decide (0 < e 0)) = true <;>
      by_cases b1 : es.any (fun e ↦ decide (0 < e 1)) = true <;>
      by_cases b2 : es.any (fun e ↦ decide (0 < e 2)) = true <;> simp [b0, b1, b2]
  have hf23_eq : feat23JacNonzero 3 S = f23 := by
    rw [feat23JacNonzero_def]
    have hexp_union : exponentSet S = insert (mkExp4 0 0 0 3) es.toFinset := by
      ext e; simp only [S, es, mem_exponentSet_iff, List.mem_cons, Finset.mem_insert,
        List.mem_toFinset, List.mem_map, Prod.exists]
      exact ⟨fun ⟨t, h⟩ ↦ h.imp (fun heq ↦ (Prod.mk.inj heq).2) (fun hm ↦ ⟨t, e, hm, rfl⟩),
        fun h ↦ h.elim (fun he ↦ he ▸ ⟨tagPureZ, Or.inl rfl⟩) fun ⟨t, d, hm, hd⟩ ↦
          hd ▸ ⟨t, Or.inr hm⟩⟩
    have hnotMem : mkExp4 0 0 0 3 ∉ es.toFinset := fun hm ↦ by
      rcases List.mem_map.mp (List.mem_toFinset.mp hm) with ⟨p, hp, heq⟩
      have := hz p hp; rw [heq] at this; simp at this
    have hprod_card (A : Finset (Fin 4 →₀ ℕ)) :
        ((A ×ˢ (Finset.univ : Finset (Fin 4))).filter
          fun ev ↦ 0 < ev.1 ev.2 ∧ ¬ 3 ∣ ev.1 ev.2).card =
        ∑ e ∈ A, ((Finset.univ : Finset (Fin 4)).filter fun v ↦ 0 < e v ∧ ¬ 3 ∣ e v).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    have hjac_z : ((Finset.univ : Finset (Fin 4)).filter
        fun v ↦ 0 < mkExp4 0 0 0 3 v ∧ ¬ 3 ∣ mkExp4 0 0 0 3 v).card = 0 := by
      rw [huniv]; simp [Finset.filter_insert, Finset.filter_singleton]
    have hjac_e (e : Fin 4 →₀ ℕ) (he : e ∈ es.toFinset) :
        ((Finset.univ : Finset (Fin 4)).filter fun v ↦ 0 < e v ∧ ¬ 3 ∣ e v).card = jacCount3 e := by
      rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨p, hp, rfl⟩; rw [huniv]
      by_cases c0 : 0 < p.2 0 ∧ ¬ 3 ∣ p.2 0 <;> by_cases c1 : 0 < p.2 1 ∧ ¬ 3 ∣ p.2 1 <;>
        by_cases c2 : 0 < p.2 2 ∧ ¬ 3 ∣ p.2 2 <;>
        simp [Finset.filter_insert, Finset.filter_singleton, hz p hp, c0, c1, c2, jacCount3]
    rw [hprod_card, hexp_union, Finset.sum_insert hnotMem, hjac_z, zero_add,
      Finset.sum_congr rfl hjac_e, List.sum_toFinset _ hnodup]
  refine ⟨hnotMono, by simp [hf9, hf0S], ?_⟩
  simp only [r100Raw_1, featureVec_14, featureVec_21, featureVec_1, featureVec_23, featureVec_7,
    featureVec_17, hf14_eq, hf21_eq, hf1_eq, hf23_eq, hf7_eq, hf17_eq]
private def pureZTail (bnd : Fin 4 → ℕ) : TaggedHypersurface 3 :=
  ⟨[(tagPureZ, mkExp4 0 0 0 3)], bnd⟩
private def discRest : Fin 11 → List (String × (Fin 4 →₀ ℕ))
  | 0 => [(tagPureBase, mkExp4 12 0 0 0), (tagPureBase, mkExp4 0 6 0 0),
          (tagMixed, mkExp4 0 4 9 0), (tagMixed, mkExp4 9 8 10 0)]
  | 1 => [(tagPureBase, mkExp4 9 0 0 0), (tagPureBase, mkExp4 0 6 0 0),
          (tagMixed, mkExp4 0 4 9 0), (tagMixed, mkExp4 6 8 10 0)]
  | 2 => [(tagPureBase, mkExp4 6 0 0 0), (tagPureBase, mkExp4 0 6 0 0),
          (tagMixed, mkExp4 0 4 9 0), (tagMixed, mkExp4 3 8 10 0)]
  | 3 => [(tagPureBase, mkExp4 3 0 0 0), (tagPureBase, mkExp4 0 6 0 0),
          (tagMixed, mkExp4 0 4 9 0), (tagMixed, mkExp4 0 8 10 0)]
  | 4 => [(tagPureBase, mkExp4 3 0 0 0), (tagPureBase, mkExp4 0 3 0 0),
          (tagMixed, mkExp4 0 1 9 0), (tagMixed, mkExp4 0 5 10 0)]
  | 5 => [(tagPureBase, mkExp4 0 3 0 0), (tagMixed, mkExp4 0 1 9 0), (tagMixed, mkExp4 0 5 10 0)]
  | 6 => [(tagMixed, mkExp4 0 0 9 0), (tagMixed, mkExp4 0 2 10 0)]
  | 7 => [(tagMixed, mkExp4 0 0 6 0), (tagMixed, mkExp4 0 2 7 0)]
  | 8 => [(tagMixed, mkExp4 0 0 3 0), (tagMixed, mkExp4 0 2 4 0)]
  | 9 => [(tagMixed, mkExp4 0 2 1 0)] | 10 => [(tagMixed, mkExp4 0 0 1 0)]
private def discBnd : Fin 11 → (Fin 4 → ℕ)
  | 0 => 0 | 1 => ![3, 0, 0, 0] | 2 => ![6, 0, 0, 0] | 3 => ![9, 0, 0, 0]
  | 4 => ![0, 3, 0, 0] | 5 => ![3, 0, 0, 0] | 6 => ![0, 3, 0, 0] | 7 => ![0, 0, 3, 0]
  | 8 => ![0, 0, 6, 0] | 9 => ![0, 0, 9, 0] | 10 => ![0, 3, 0, 0]
private def discCenter : Fin 10 → BlowupCenter 3
  | 0 | 1 | 2 | 4 => .baseElim 0 | 3 | 5 | 9 => .baseElim 1 | 6 | 7 | 8 => .baseElim 2
private def discStage (k : Fin 11) : TaggedHypersurface 3 :=
  ⟨(tagPureZ, mkExp4 0 0 0 3) :: discRest k, discBnd k⟩
private lemma discRest_last_zero (k : Fin 11) : ∀ p ∈ discRest k, p.2 3 = 0 := by
  fin_cases k <;> simp [discRest]
private lemma step_pureZ_cons {rest : List (String × (Fin 4 →₀ ℕ))} {bnd : Fin 4 → ℕ}
    {c : BlowupCenter 3} {ms' : List (String × (Fin 4 →₀ ℕ))} {bnd' : Fin 4 → ℕ}
    (hz : ∀ p ∈ rest, p.2 3 = 0) (hcen : selectCenter ⟨(tagPureZ, mkExp4 0 0 0 3) :: rest, bnd⟩ = c)
    (hms : rewriteMonomials c.chartVar 3 ((tagPureZ, mkExp4 0 0 0 3) :: rest) = ms')
    (hbnd : ∀ u : Fin 4, updateBoundary bnd c 3 u = bnd' u) :
    simulatorStep ⟨(tagPureZ, mkExp4 0 0 0 3) :: rest, bnd⟩ = ⟨ms', bnd'⟩ := by
  have hexc : excExponent ⟨(tagPureZ, mkExp4 0 0 0 3) :: rest, bnd⟩ = 3 := by
    rw [← feat0MaxOrder_def]; exact (pureZ_head_sets (bnd := bnd) hz).2.2.1
  rw [simulatorStep_def, hexc, hcen, hms]; exact congrArg (TaggedHypersurface.mk ms') (funext hbnd)
private lemma simulatorStep_pureZTail (bnd : Fin 4 → ℕ) :
    simulatorStep (pureZTail bnd) = pureZTail ![0, 0, 0, bnd 3 + 3] := by
  refine step_pureZ_cons (c := .elimDivisor) (by simp) ?_ (by simp)
    (fun u ↦ by fin_cases u <;> simp [updateBoundary_def])
  exact selectCenter_eq_elimDivisor_of_baseExponentSet_empty
    (by simpa using (pureZ_head_sets (rest := []) (bnd := bnd) (by simp)).2.2.2.1)
private lemma disc_traj_le_10 (k : Fin 11) :
    simulatorTrajectory discCounterexampleInput k.val = discStage k := by
  have hfr3 : List.finRange 3 = [0, 1, 2] := by decide
  have hc2 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl
  have step_succ (j : Fin 10) : simulatorStep (discStage j.castSucc) = discStage j.succ := by
    refine step_pureZ_cons (c := discCenter j) (discRest_last_zero j.castSucc) ?_
      (by fin_cases j <;> simp [discRest, discCenter])
      (fun u ↦ by fin_cases j <;> fin_cases u <;> simp [discBnd, discCenter, updateBoundary_def])
    fin_cases j <;> rw [selectCenter_def] <;>
      first | (simp [discRest, discCenter]; done) | simp [discRest, discCenter, hfr3, hc2]
  refine Fin.induction ?_ (fun j ih ↦ ?_) k
  · rw [Fin.val_zero, simulatorTrajectory_zero, discCounterexampleInput_def]; rfl
  · rw [Fin.val_castSucc] at ih; rw [Fin.val_succ, simulatorTrajectory_succ, ih, step_succ j]
private lemma disc_traj_11 :
    simulatorTrajectory discCounterexampleInput 11 = pureZTail ![0, 0, 3, 0] := by
  rw [show (11 : ℕ) = (10 : Fin 11).val + 1 from rfl, simulatorTrajectory_succ, disc_traj_le_10 10]
  exact step_pureZ_cons (c := .baseElim 2) (discRest_last_zero 10)
    (by rw [selectCenter_def]; simp [discRest]) (by simp [discRest])
    (fun u ↦ by fin_cases u <;> simp [discBnd, updateBoundary_def])
private lemma disc_traj_ge_12 {u : ℕ} (hu : 12 ≤ u) :
    simulatorTrajectory discCounterexampleInput u = pureZTail ![0, 0, 0, 3 * (u - 11)] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu; induction k with
  | zero =>
    rw [Nat.add_zero, show (12 : ℕ) = 11 + 1 from rfl, simulatorTrajectory_succ, disc_traj_11,
      simulatorStep_pureZTail]; rfl
  | succ k ih =>
    rw [show 12 + (k + 1) = (12 + k) + 1 by omega, simulatorTrajectory_succ,
      ih (Nat.le_add_right 12 k), simulatorStep_pureZTail]
    congr 1; ext v; (fin_cases v <;> simp); omega
/-- On `discCounterexampleInput`, the pure-$z$ term $z^3$ persists forever, so monomial phase is
not reached within horizon $K = 30$ (`stoppingIndex discCounterexampleInput 30 = 31`). -/
theorem stoppingIndex_discCounterexampleInput_30 :
    stoppingIndex discCounterexampleInput 30 = 31 := by
  refine stoppingIndex_eq_succ_of_forall_not fun t _ ↦ ?_; by_cases h10 : t ≤ 10
  · rw [show t = (⟨t, by omega⟩ : Fin 11).val from rfl, disc_traj_le_10 ⟨t, by omega⟩, discStage]
    exact (pureZ_head_sets (discRest_last_zero ⟨t, by omega⟩)).1
  · by_cases h11 : t = 11
    · subst h11; rw [disc_traj_11, pureZTail]; exact (pureZ_head_sets (by simp)).1
    · rw [disc_traj_ge_12 (by omega), pureZTail]; exact (pureZ_head_sets (by simp)).1
private lemma floor_toNat_eq {y : ℝ} {n : ℕ} (hlo : (n : ℝ) ≤ y) (hhi : y < (n : ℝ) + 1) :
    (⌊y⌋).toNat = n := by
  rw [Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩]; simp
private def discD2Val : Fin 11 → ℕ
  | 0 => 1435 | 1 => 1435 | 2 => 1225 | 3 => 590 | 4 => 580 | 5 => 670
  | 6 => 2816 | 7 => 1235 | 8 => 490 | 9 => 556 | 10 => 343
private lemma disc_stage_d1_d2 (k : Fin 11) :
    discretize (r100Raw (featureVec 3 (discStage k))) 0 = 3 ∧
      discretize (r100Raw (featureVec 3 (discStage k))) 1 = discD2Val k := by
  have hnd : ((discRest k).map Prod.snd).Nodup := by fin_cases k <;> simp [discRest]
  have he := pureZ_head_d1_and_c2 (bnd := discBnd k) (discRest_last_zero k) hnd
  refine ⟨he.2.1, ?_⟩; rw [discStage, ofLex_discretize_1, he.2.2]
  fin_cases k <;>
    exact floor_toNat_eq (by simp [discRest, discBnd, discD2Val, resDeg3, jacCount3]; norm_num)
      (by simp [discRest, discBnd, discD2Val, resDeg3, jacCount3]; norm_num)
private def r100TailKappa (B : ℝ) : ℝ := 1000.0 * (1.0 + Real.tanh ((11.0 + 5.0 * B) / 100.0))
private def r100TailSigma (B : ℝ) : ℝ :=
  0.01 + 0.5 * max 0 (Real.tanh (3.0 + 1.0 / 101.0)) +
    0.5 * max 0 (Real.tanh (2.0 / 5.0)) + 0.1 * max 0 (Real.tanh ((2.0 + B) / 10.0))
private def r100TailNegC4 (B : ℝ) : ℝ :=
  (10.0 + 5.0 * B) + r100TailKappa B * Real.exp (r100TailSigma B)
private lemma pureZTail_features_and_coords {bnd : Fin 4 → ℕ}
    (hbnd1 : (Finset.univ.filter fun v : Fin 4 ↦ 0 < bnd v).card = 1) :
    let S := pureZTail bnd; let B : ℝ := (∑ v : Fin 4, bnd v : ℕ)
    discretize (r100Raw (featureVec 3 S)) 0 = 3 ∧ discretize (r100Raw (featureVec 3 S)) 1 = 180 ∧
      discretize (r100Raw (featureVec 3 S)) 2 = 573 ∧
      r100Raw (featureVec 3 S) 3 = -r100TailNegC4 B := by
  intro S B; have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have he := pureZ_head_d1_and_c2 (rest := []) (bnd := bnd) (by simp) (by simp)
  have hsets := pureZ_head_sets (rest := []) (bnd := bnd) (by simp)
  have hexc : excExponent S = 3 := by rw [← feat0MaxOrder_def]; exact hsets.2.2.1
  have hbase0 : baseExponentSet S = ∅ := by simpa [S, pureZTail] using hsets.2.2.2.1
  have hexp : exponentSet S = {mkExp4 0 0 0 3} := by ext e; simp [S, pureZTail, mem_exponentSet_iff]
  have hinit : initialExponentSet S = {mkExp4 0 0 0 3} := by
    ext e; simp only [initialExponentSet_def, Finset.mem_filter, hexp, Finset.mem_singleton, hexc]
    exact ⟨And.left, fun h ↦ ⟨h, by subst h; simp⟩⟩
  have hmbase : minBaseExponentSet S = ∅ := by rw [minBaseExponentSet_def, hbase0]; simp
  have hf1 : feat1ElimOrder S = 0 := by rw [feat1ElimOrder_def, hbase0]; simp
  have hf4 : feat4BoundaryCount S = 1 := by rw [feat4BoundaryCount_def]; exact hbnd1
  have hf5 : feat5ShadePenalty 3 S = 0 := by simp [feat5ShadePenalty_def, S, pureZTail]
  have hf6 : feat6JacVanish 3 S = 1 := by rw [feat6JacVanish_def, hexp]; simp [Fin.forall_fin_succ]
  have hf10 : feat10InsepInitial 3 S = 1 := by
    rw [feat10InsepInitial_def, hinit]; simp [Fin.forall_fin_succ]
  have hf12 : feat12FrobeniusDefect 3 S = 1 := by
    rw [feat12FrobeniusDefect_def, hexp, huniv]
    simp [Finset.filter_insert, Finset.filter_singleton]
  have hf13 : feat13CenterComplexity S = 0 := by rw [feat13CenterComplexity_def, hbase0]; simp
  have hf18 : feat18WildnessIndex 3 S = 0 := by simp [feat18WildnessIndex_def, S, pureZTail]
  have hf19 : feat19BaseDimMaxLocus S = 3 := by simp [feat19BaseDimMaxLocus_def, hmbase]
  have hf20 : feat20BaseCompMaxLocus S = 0 := by simp [feat20BaseCompMaxLocus_def, hmbase]
  have hf21 : feat21HilbertSamuelBase S = 1 := by
    rw [feat21HilbertSamuelBase_eq_choose_sub_card, hf1, hmbase]; rfl
  have hjac_empty : (((({mkExp4 0 0 0 3} : Finset _) ×ˢ (Finset.univ : Finset (Fin 4)))).filter
      fun ev ↦ 0 < ev.1 ev.2 ∧ ¬ 3 ∣ ev.1 ev.2) = ∅ := by
    ext ⟨e, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_and]
    rintro rfl; fin_cases v <;> simp
  have hf22 : feat22JacMinOrd 3 S = 100 := by
    rw [feat22JacMinOrd_def, hexp, hjac_empty]; simp [defaultJacSentinel_def]
  have hf23 : feat23JacNonzero 3 S = 0 := by rw [feat23JacNonzero_def, hexp, hjac_empty]; rfl
  have hf24 : feat24PadicDepth 3 S = 1 := by
    rw [feat24PadicDepth_def, hinit]
    have hpairs : (((({mkExp4 0 0 0 3} : Finset _) ×ˢ (Finset.univ : Finset (Fin 4)))).filter
        fun ev ↦ 0 < ev.1 ev.2) = {(mkExp4 0 0 0 3, 3)} := by
      ext ⟨e, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_univ, and_true, Prod.mk.injEq]
      exact ⟨fun ⟨h, hpos⟩ ↦ ⟨h, by subst h; fin_cases v <;> simp at hpos ⊢⟩,
        fun ⟨h1, h2⟩ ↦ by subst h1 h2; simp⟩
    simp only [hpairs, Finset.singleton_nonempty, ↓reduceDIte, Finset.inf'_singleton]
    rw [mkExp4_three_idx, Nat.padicValNat_def]
    have h1 : 1 ≤ multiplicity 3 3 :=
      (Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mp (by decide)
    have h2 : ¬ 2 ≤ multiplicity 3 3 :=
      mt (Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mpr (by decide)
    omega
  have hf25 : feat25BoundaryMultSum S = ∑ v : Fin 4, bnd v := feat25BoundaryMultSum_def S
  have hd1 : discretize (r100Raw (featureVec 3 S)) 1 = 180 := by
    dsimp only [S, pureZTail]; rw [ofLex_discretize_1, he.2.2]
    exact floor_toNat_eq (by simp; norm_num) (by simp; norm_num)
  have hd2 : discretize (r100Raw (featureVec 3 S)) 2 = 573 := by
    rw [ofLex_discretize_2, r100Raw_2]; simp only [featureVec_10, featureVec_19, featureVec_20,
      featureVec_4, featureVec_12, featureVec_13, hf10, hf19, hf20, hf4, hf12, hf13]
    exact floor_toNat_eq (by norm_num) (by norm_num)
  refine ⟨he.2.1, hd1, hd2, ?_⟩
  simp only [r100Raw_3, r100BaselineAcc_def, r100PathologyTerm_def, r100CatastropheCoeff_def,
    r100ActivationStrength_def, r100JacActivation_def, r100JacSignal_def, r100WildActivation_def,
    r100WildSignal_def, r100EffortPressure_def, featureVec_4, featureVec_5, featureVec_6,
    featureVec_10, featureVec_12, featureVec_13, featureVec_18, featureVec_19, featureVec_20,
    featureVec_21, featureVec_22, featureVec_23, featureVec_24, featureVec_25,
    hf4, hf5, hf6, hf10, hf12, hf13, hf18, hf19, hf20, hf21, hf22, hf23, hf24, hf25,
    r100TailNegC4, r100TailKappa, r100TailSigma, B]; norm_num; ring_nf
private lemma r100TailNegC4_pos_and_mono :
    (∀ B : ℝ, 0 ≤ B → 0 < r100TailNegC4 B) ∧
      (∀ B₁ B₂ : ℝ, 0 ≤ B₁ → B₁ ≤ B₂ → r100TailNegC4 B₁ ≤ r100TailNegC4 B₂) ∧
      (∀ B₁ B₂ : ℝ, 0 ≤ B₁ → B₁ + 12 ≤ B₂ → r100TailNegC4 B₁ + 60 ≤ r100TailNegC4 B₂) ∧
      (∀ B : ℝ, 0 ≤ B → B ≤ 90 → 1 + r100TailNegC4 B < 5920) := by
  have hκ_pos (B : ℝ) : 0 < r100TailKappa B := by
    unfold r100TailKappa; linarith [Real.neg_one_lt_tanh ((11.0 + 5.0 * B) / 100.0)]
  have hP_mono {B₁ B₂ : ℝ} (hle : B₁ ≤ B₂) :
      r100TailKappa B₁ * Real.exp (r100TailSigma B₁) ≤
        r100TailKappa B₂ * Real.exp (r100TailSigma B₂) := by
    have ht1 : r100TailKappa B₁ ≤ r100TailKappa B₂ := by
      unfold r100TailKappa; linarith [monotone_tanh
        (show (11.0 + 5.0 * B₁) / 100.0 ≤ (11.0 + 5.0 * B₂) / 100.0 by linarith)]
    have ht2 : r100TailSigma B₁ ≤ r100TailSigma B₂ := by
      unfold r100TailSigma; linarith [max_le_max (le_refl (0 : ℝ))
        (monotone_tanh (show (2.0 + B₁) / 10.0 ≤ (2.0 + B₂) / 10.0 by linarith))]
    exact mul_le_mul ht1 (Real.exp_le_exp.mpr ht2) (Real.exp_pos _).le (hκ_pos B₂).le
  refine ⟨fun B _ ↦ ?_, fun _ _ _ hle ↦ ?_, fun B₁ B₂ _ hstep ↦ ?_, fun B _ hB90 ↦ ?_⟩
  · unfold r100TailNegC4; linarith [mul_pos (hκ_pos B) (Real.exp_pos (r100TailSigma B))]
  · unfold r100TailNegC4; linarith [hP_mono hle]
  · unfold r100TailNegC4; linarith [hP_mono (show B₁ ≤ B₂ by linarith)]
  · unfold r100TailNegC4
    have hα : max 0 (Real.tanh (3.0 + 1.0 / 101.0)) < 1 := max_lt zero_lt_one (tanh_lt_one _)
    have hβ : max 0 (Real.tanh (2.0 / 5.0)) < 1 / 2 := max_lt (by norm_num)
      (by simpa [show (2.0 / 5.0 : ℝ) = 2 / 5 by norm_num] using tanh_two_fifths_lt_half)
    have hγ : max 0 (Real.tanh ((2.0 + B) / 10.0)) < 1 := max_lt zero_lt_one (tanh_lt_one _)
    have hσ : r100TailSigma B < 1 := by unfold r100TailSigma; linarith
    have hexp : Real.exp (r100TailSigma B) < 2.72 :=
      (Real.exp_lt_exp.mpr hσ).trans (Real.exp_one_lt_d9.trans (by norm_num))
    have hκ : r100TailKappa B < 2000 := by
      unfold r100TailKappa; linarith [tanh_lt_one ((11.0 + 5.0 * B) / 100.0)]
    linarith [mul_lt_mul'' hκ hexp (hκ_pos B).le (Real.exp_pos _).le]
private lemma log_discretize_strict_drop {c₁ c₂ c₃ : ℝ}
    (h12 : c₁ ≤ c₂) (hpos : 0 < c₁) (hstep : c₂ + 60 ≤ c₃) (hcap : 1 + c₃ < 5920) :
    (5000 - ⌊100 * Real.log (1 + max 0 c₃)⌋).toNat <
      (5000 - ⌊100 * Real.log (1 + max 0 c₁)⌋).toNat := by
  have hx0 : 0 < 1 + c₂ := by linarith
  have hy0 : 0 < 1 + c₃ := by linarith
  rw [max_eq_right hpos.le, max_eq_right (by linarith : 0 ≤ c₃)]
  have hexp100 : Real.exp (1 / 100 : ℝ) < 100 / 99 := by
    refine lt_of_pow_lt_pow_left₀ 100 (by norm_num) ?_
    rw [← Real.exp_nat_mul, show (100 : ℕ) * (1 / 100 : ℝ) = 1 by norm_num]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hlog_step : 100 * Real.log (1 + c₂) + 1 < 100 * Real.log (1 + c₃) := by
    have hmul : Real.exp (1 / 100 + Real.log (1 + c₂)) < 1 + c₃ := by
      rw [Real.exp_add, Real.exp_log hx0]; linarith [mul_lt_mul_of_pos_right hexp100 hx0]
    have hlt := Real.log_lt_log (by positivity) hmul; rw [Real.log_exp] at hlt; linarith
  have hfl_mono : ⌊100 * Real.log (1 + c₁)⌋ ≤ ⌊100 * Real.log (1 + c₂)⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
      (by norm_num))
  have hfl_step : ⌊100 * Real.log (1 + c₂)⌋ + 1 ≤ ⌊100 * Real.log (1 + c₃)⌋ := by
    rw [← Int.floor_add_one]; exact Int.floor_mono hlog_step.le
  have hfl_lt_5000 : ⌊100 * Real.log (1 + c₃)⌋ < 5000 := by
    have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h5920_lt : (5920 : ℝ) < Real.exp 50 := calc
      (5920 : ℝ) < 2 ^ 50 := by norm_num
      _ ≤ (Real.exp 1) ^ 50 := pow_le_pow_left₀ (by norm_num) h2_le 50
      _ = Real.exp 50 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog50 : Real.log (1 + c₃) < 50 := by simpa using Real.log_lt_log hy0 (hcap.trans h5920_lt)
    exact Int.cast_lt.mp ((Int.floor_le _).trans_lt (by norm_num; linarith))
  omega
private lemma runningBest_lt_of_witness {α Γ : Type*} [LinearOrder Γ]
    {R : α → Γ} {traj : ℕ → α} {k m s : ℕ} (hs : s ≤ k + m)
    (hlt : ∀ i ≤ k, R (traj s) < R (traj i)) :
    runningBest R traj (k + m) < runningBest R traj k := by
  obtain ⟨i, hi, heq⟩ := exists_le_eq_runningBest R traj k
  exact (runningBest_le_apply hs).trans_lt (heq ▸ hlt i hi)
private lemma r100_lt_coord1 {u v : Fin 26 → ℝ}
    (h0 : discretize (r100Raw u) 0 = discretize (r100Raw v) 0)
    (h1 : discretize (r100Raw u) 1 < discretize (r100Raw v) 1) : r100 u < r100 v :=
  ⟨1, fun j hj ↦ match j with
    | ⟨0, _⟩ => h0
    | ⟨_ + 1, _⟩ => by change _ + 1 < 1 at hj; omega, h1⟩
private lemma r100_lt_coord3 {u v : Fin 26 → ℝ}
    (h0 : discretize (r100Raw u) 0 = discretize (r100Raw v) 0)
    (h1 : discretize (r100Raw u) 1 = discretize (r100Raw v) 1)
    (h2 : discretize (r100Raw u) 2 = discretize (r100Raw v) 2)
    (h3 : discretize (r100Raw u) 3 < discretize (r100Raw v) 3) : r100 u < r100 v :=
  ⟨3, fun j hj ↦ match j with
    | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2
    | ⟨_ + 3, _⟩ => by change _ + 3 < 3 at hj; omega, h3⟩
private lemma eval_pureZTail_traj {S : TaggedHypersurface 3} {t₀ u : ℕ} (hu : t₀ ≤ u)
    {b₀ : Fin 4 → ℕ} (hb₀1 : (Finset.univ.filter fun v : Fin 4 ↦ 0 < b₀ v).card = 1)
    (hb₀s : ∑ v : Fin 4, b₀ v = 3) (ht0 : simulatorTrajectory S t₀ = pureZTail b₀)
    (htge : ∀ w, t₀ < w → simulatorTrajectory S w = pureZTail ![0, 0, 0, 3 * (w - t₀)]) :
    let fv := featureVec 3 (simulatorTrajectory S u); let B : ℝ := ((3 * max 1 (u - t₀) : ℕ) : ℝ)
    discretize (r100Raw fv) 0 = 3 ∧ discretize (r100Raw fv) 1 = 180 ∧
      discretize (r100Raw fv) 2 = 573 ∧ r100Raw fv 3 = -r100TailNegC4 B := by
  rcases eq_or_lt_of_le hu with rfl | hgt
  · have hs : ∑ v : Fin 4, b₀ v = 3 * max 1 (t₀ - t₀) := by simp [hb₀s]
    dsimp only; rw [ht0]; simpa only [hs] using pureZTail_features_and_coords hb₀1
  · have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    have hc1 : (Finset.univ.filter fun v : Fin 4 ↦
        0 < (![0, 0, 0, 3 * (u - t₀)] : Fin 4 → ℕ) v).card = 1 := by
      rw [huniv]
      simp [Finset.filter_insert, Finset.filter_singleton, show 0 < 3 * (u - t₀) by omega]
    have hs : (∑ v : Fin 4, (![0, 0, 0, 3 * (u - t₀)] : Fin 4 → ℕ) v) = 3 * max 1 (u - t₀) := by
      rw [Fin.sum_univ_four]; simp [Nat.max_eq_right (show 1 ≤ u - t₀ by omega)]
    dsimp only; rw [htge u hgt]; simpa only [hs] using pureZTail_features_and_coords hc1
private lemma tail_step_lt {S : TaggedHypersurface 3} {t₀ t i : ℕ} {b₀ : Fin 4 → ℕ}
    (ht₀_le : t₀ ≤ t) (ht25 : t + 5 ≤ 30) (ht₀_1 : 1 ≤ t₀) (hi_le : i ≤ t)
    (hb₀1 : (Finset.univ.filter fun v : Fin 4 ↦ 0 < b₀ v).card = 1) (hb₀s : ∑ v : Fin 4, b₀ v = 3)
    (ht0 : simulatorTrajectory S t₀ = pureZTail b₀)
    (htge : ∀ w, t₀ < w → simulatorTrajectory S w = pureZTail ![0, 0, 0, 3 * (w - t₀)])
    (hpre : ∀ j < t₀, discretize (r100Raw (featureVec 3 (simulatorTrajectory S j))) 0 = 3 ∧
      180 < discretize (r100Raw (featureVec 3 (simulatorTrajectory S j))) 1) :
    r100 (featureVec 3 (simulatorTrajectory S (t + 5))) <
      r100 (featureVec 3 (simulatorTrajectory S i)) := by
  have hu := eval_pureZTail_traj (by omega : t₀ ≤ t + 5) hb₀1 hb₀s ht0 htge
  by_cases hi_lt : i < t₀
  · exact r100_lt_coord1 (hu.1.trans (hpre i hi_lt).1.symm) (hu.2.1.symm ▸ (hpre i hi_lt).2)
  · have hi_t := eval_pureZTail_traj (by omega : t₀ ≤ i) hb₀1 hb₀s ht0 htge
    refine r100_lt_coord3 (hu.1.trans hi_t.1.symm) (hu.2.1.trans hi_t.2.1.symm)
      (hu.2.2.1.trans hi_t.2.2.1.symm) ?_
    simp only [ofLex_discretize_3, hu.2.2.2, hi_t.2.2.2, neg_neg]
    let Bi : ℝ := ((3 * max 1 (i - t₀) : ℕ) : ℝ); let Bt : ℝ := ((3 * max 1 (t - t₀) : ℕ) : ℝ)
    let Bu : ℝ := ((3 * max 1 (t + 5 - t₀) : ℕ) : ℝ)
    obtain ⟨hpos, hmono, hstep, hcap⟩ := r100TailNegC4_pos_and_mono
    have hBiBt : Bi ≤ Bt :=
      Nat.cast_le.mpr (Nat.mul_le_mul_left 3 (max_le_max le_rfl (Nat.sub_le_sub_right hi_le t₀)))
    exact log_discretize_strict_drop (hmono Bi Bt (by positivity) hBiBt) (hpos Bi (by positivity))
      (hstep Bt Bu (by positivity) (by dsimp only [Bt, Bu]; norm_cast; omega))
      (hcap Bu (by positivity) (by dsimp only [Bu]; norm_cast; omega))
private lemma discD2Val_bounds :
    discD2Val 4 = 580 ∧ discD2Val 8 = 490 ∧ (∀ k : Fin 11, k.val ≤ 3 → 590 ≤ discD2Val k) ∧
      (∀ k : Fin 11, k.val ≤ 7 → 580 ≤ discD2Val k) ∧ (∀ k : Fin 11, 343 ≤ discD2Val k) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> intro k <;> fin_cases k <;> decide
/-- Headline counterexample-repair theorem (Section 7.3, line 1516): the evolved ranker `r100`
satisfies the bounded-delay criterion with window $m = 5$ on Lemma 2's counterexample
`discCounterexampleInput` up to the evaluation horizon $K = 30$. -/
theorem r100_repairs_disc_counterexample_m5 :
    IsHarnessBoundedDelay 3 r100 discCounterexampleInput 30 5 := by
  rw [isHarnessBoundedDelay_iff, stoppingIndex_discCounterexampleInput_30]
  let traj := fun j ↦ featureVec 3 (simulatorTrajectory discCounterexampleInput j)
  obtain ⟨hval4, hval8, hbnd3, hbnd7, hbnd10⟩ := discD2Val_bounds
  have hd_le10 (k : Fin 11) : discretize (r100Raw (traj k.val)) 0 = 3 ∧
      discretize (r100Raw (traj k.val)) 1 = discD2Val k := by
    dsimp only [traj]; rw [disc_traj_le_10 k]; exact disc_stage_d1_d2 k
  have h11 := eval_pureZTail_traj le_rfl (by decide) (by decide) disc_traj_11
    fun _ hw ↦ disc_traj_ge_12 hw
  have hwit {s t : ℕ} (hs : s ≤ t + 5) (ht10 : t ≤ 10)
      (h0 : discretize (r100Raw (traj s)) 0 = 3)
      (h1 : ∀ k : Fin 11, k.val ≤ t → discretize (r100Raw (traj s)) 1 < discD2Val k) :
      runningBest r100 traj (t + 5) < runningBest r100 traj t :=
    runningBest_lt_of_witness hs fun i hi ↦ r100_lt_coord1
      (h0.trans (hd_le10 ⟨i, by omega⟩).1.symm)
      ((hd_le10 ⟨i, by omega⟩).2.symm ▸ h1 ⟨i, by omega⟩ hi)
  intro t htK _; by_cases ht3 : t ≤ 3
  · exact hwit (s := 4) (by omega) (by omega) (hd_le10 4).1 fun k hk ↦
      ((hd_le10 4).2.trans hval4).symm ▸ Nat.lt_of_lt_of_le (by decide) (hbnd3 k (hk.trans ht3))
  · by_cases ht7 : t ≤ 7
    · exact hwit (s := 8) (by omega) (by omega) (hd_le10 8).1 fun k hk ↦
        ((hd_le10 8).2.trans hval8).symm ▸ Nat.lt_of_lt_of_le (by decide) (hbnd7 k (hk.trans ht7))
    · by_cases ht10 : t ≤ 10
      · exact hwit (s := 11) (by omega) ht10 h11.1 fun k _ ↦
          h11.2.1.symm ▸ Nat.lt_of_lt_of_le (by decide) (hbnd10 k)
      · exact runningBest_lt_of_witness (s := t + 5) le_rfl fun i hi ↦
          tail_step_lt (by omega) htK (by decide) hi (by decide) (by decide) disc_traj_11
            (fun _ hw ↦ disc_traj_ge_12 hw) fun j hj ↦ ⟨(hd_le10 ⟨j, by omega⟩).1,
              (hd_le10 ⟨j, by omega⟩).2.symm ▸
                Nat.lt_of_lt_of_le (by decide) (hbnd10 ⟨j, by omega⟩)⟩

/-! ### 4. Conjecture 2 and Intended-Domain Non-Vacuity -/

/-- Class of $\mathrm{dim} = 4$, $p = 3$ monic purely inseparable hypersurface singularities at the
origin: vanishing order $3$ at `originPrime (Fin 4) K`, monic Frobenius leading term
$\mathrm{Frob}_3(X_3) = X_3^3$, and nontrivial base support in $K[X_0, X_1, X_2]$. -/
def IsMonicPurelyInseparableDim4P3Poly {K : Type*} [Field K] [CharP K 3]
    (f : MvPolynomial (Fin 4) K) : Prop :=
  (Ideal.span {f}).orderAt (originPrime (Fin 4) K) = 3 ∧
    (f - frobenius (MvPolynomial (Fin 4) K) 3 (X 3)).coeff (mkExp4 0 0 0 3) = 0 ∧
    ∃ e ∈ f.support, e 3 = 0
theorem isMonicPurelyInseparableDim4P3Poly_def {K : Type*} [Field K] [CharP K 3]
    (f : MvPolynomial (Fin 4) K) : IsMonicPurelyInseparableDim4P3Poly f =
      ((Ideal.span {f}).orderAt (originPrime (Fin 4) K) = 3 ∧
        (f - frobenius (MvPolynomial (Fin 4) K) 3 (X 3)).coeff (mkExp4 0 0 0 3) = 0 ∧
        ∃ e ∈ f.support, e 3 = 0) := (rfl)
/-- Support-and-coefficient characterization of `IsMonicPurelyInseparableDim4P3Poly`. -/
@[simp] theorem isMonicPurelyInseparableDim4P3Poly_iff {K : Type*} [Field K] [CharP K 3]
    {f : MvPolynomial (Fin 4) K} : IsMonicPurelyInseparableDim4P3Poly f ↔
      f.coeff (mkExp4 0 0 0 3) = 1 ∧ mkExp4 0 0 0 3 ∈ f.support ∧
        (∀ e ∈ f.support, e ≠ mkExp4 0 0 0 3 → 3 ≤ expDeg e) ∧ ∃ e ∈ f.support, e 3 = 0 := by
  rw [isMonicPurelyInseparableDim4P3Poly_def]
  have hsingle : mkExp4 0 0 0 3 = Finsupp.single 3 3 := by ext v; fin_cases v <;> simp
  have hfrob : (frobenius (MvPolynomial (Fin 4) K) 3 (X 3)).coeff (mkExp4 0 0 0 3) = 1 := by
    change (X 3 ^ 3 : MvPolynomial (Fin 4) K).coeff (mkExp4 0 0 0 3) = 1
    rw [X_pow_eq_monomial, hsingle]; classical simp
  constructor
  · rintro ⟨hord, hsub, hbase⟩; rw [coeff_sub, hfrob, sub_eq_zero] at hsub
    refine ⟨hsub, mem_support_iff.mpr (hsub ▸ one_ne_zero), fun e he _ ↦ ?_, hbase⟩
    have hle : ((3 : ℕ) : ℕ∞) ≤ (Ideal.span {f}).orderAt (originPrime (Fin 4) K) := by simp [hord]
    by_contra! hlt; rw [expDeg_def] at hlt
    exact mem_support_iff.mp he (natCast_le_orderAt_originPrime_iff.mp hle e hlt)
  · rintro ⟨hc, _, hdeg, hbase⟩
    have hdeg3 : (mkExp4 0 0 0 3).degree = 3 := by rw [← expDeg_def]; simp
    refine ⟨?_, by rw [coeff_sub, hfrob, hc, sub_self], hbase⟩
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl]
    refine orderAt_span_singleton_originPrime_eq (fun e hlt ↦ ?_)
      ⟨mkExp4 0 0 0 3, hdeg3, hc ▸ one_ne_zero⟩
    by_contra hne; have he_ne : e ≠ mkExp4 0 0 0 3 := by rintro rfl; omega
    have := hdeg e (mem_support_iff.mpr hne) he_ne; rw [expDeg_def] at this; omega
/-- Conjecture 2, Part 1 (`\label{conj:disc-robust}`, Section 7.3): existence of a five-component
raw rank function $R$ whose $\Pi$-discretization is monomial normalized (when `1 ≤ feat0MaxOrder S`)
and satisfies bounded-delay descent with window $m = 5$ up to harness horizon $K = 30$ on
$\mathrm{dim} = 4$, $p = 3$ monic purely inseparable hypersurface singularities. -/
def DiscretizedRankingConjecture (K : Type*) [Field K] [CharP K 3] : Prop :=
  ∃ R : (Fin 26 → ℝ) → Fin 5 → ℝ,
    (∀ S : TaggedHypersurface 3, 1 ≤ feat0MaxOrder S →
      (feat9MonomialPhase S = 1 → ofLex (discretize (R (featureVec 3 S))) 0 = 0) ∧
        (feat9MonomialPhase S = 0 → 0 < ofLex (discretize (R (featureVec 3 S))) 0)) ∧
    ∀ f : MvPolynomial (Fin 4) K, IsMonicPurelyInseparableDim4P3Poly f →
      ∀ S : TaggedHypersurface 3, IsPolynomialPresentation S f →
        IsHarnessBoundedDelay 3 (discretize ∘ R) S 30 5
theorem discretizedRankingConjecture_def (K : Type*) [Field K] [CharP K 3] :
    DiscretizedRankingConjecture K = ∃ R : (Fin 26 → ℝ) → Fin 5 → ℝ,
      (∀ S : TaggedHypersurface 3, 1 ≤ feat0MaxOrder S →
        (feat9MonomialPhase S = 1 → ofLex (discretize (R (featureVec 3 S))) 0 = 0) ∧
          (feat9MonomialPhase S = 0 → 0 < ofLex (discretize (R (featureVec 3 S))) 0)) ∧
      ∀ f : MvPolynomial (Fin 4) K, IsMonicPurelyInseparableDim4P3Poly f →
        ∀ S : TaggedHypersurface 3, IsPolynomialPresentation S f →
          IsHarnessBoundedDelay 3 (discretize ∘ R) S 30 5 := (rfl)
@[simp] theorem discretizedRankingConjecture_iff (K : Type*) [Field K] [CharP K 3] :
    DiscretizedRankingConjecture K ↔ ∃ R : (Fin 26 → ℝ) → Fin 5 → ℝ,
      (∀ S : TaggedHypersurface 3, 1 ≤ feat0MaxOrder S →
        (feat9MonomialPhase S = 1 → ofLex (discretize (R (featureVec 3 S))) 0 = 0) ∧
          (feat9MonomialPhase S = 0 → 0 < ofLex (discretize (R (featureVec 3 S))) 0)) ∧
      ∀ f : MvPolynomial (Fin 4) K, IsMonicPurelyInseparableDim4P3Poly f →
        ∀ S : TaggedHypersurface 3, IsPolynomialPresentation S f →
          IsHarnessBoundedDelay 3 (discretize ∘ R) S 30 5 := Iff.rfl
/-- Relation expressing that `f` extends a $\mathrm{dim} = 4$, $p = 3$ monic purely inseparable
polynomial `f₀` by additional genuinely mixed terms of degree $\ge 3$. -/
def IsHeavyTailMixedExtension {K : Type*} [Field K] [CharP K 3]
    (f₀ f : MvPolynomial (Fin 4) K) : Prop :=
  IsMonicPurelyInseparableDim4P3Poly f₀ ∧ f₀.support ⊆ f.support ∧
    ∀ e ∈ f.support \ f₀.support, 3 ≤ expDeg e ∧ ¬ isPureZExponent e ∧ ¬ isPureBaseExponent e
theorem isHeavyTailMixedExtension_def {K : Type*} [Field K] [CharP K 3]
    (f₀ f : MvPolynomial (Fin 4) K) : IsHeavyTailMixedExtension f₀ f =
      (IsMonicPurelyInseparableDim4P3Poly f₀ ∧ f₀.support ⊆ f.support ∧
        ∀ e ∈ f.support \ f₀.support,
          3 ≤ expDeg e ∧ ¬ isPureZExponent e ∧ ¬ isPureBaseExponent e) := (rfl)
@[simp] theorem isHeavyTailMixedExtension_iff {K : Type*} [Field K] [CharP K 3]
    {f₀ f : MvPolynomial (Fin 4) K} : IsHeavyTailMixedExtension f₀ f ↔
      IsMonicPurelyInseparableDim4P3Poly f₀ ∧ f₀.support ⊆ f.support ∧
        ∀ e ∈ f.support \ f₀.support,
          3 ≤ expDeg e ∧ ¬ isPureZExponent e ∧ ¬ isPureBaseExponent e := Iff.rfl
/-- Conjecture 2, Part 2 (`\label{conj:disc-robust}`, Section 7.3): stability of the explicit
evolved ranker `r100` (with window $m = 5$) under arbitrary high-degree mixed-term extensions. -/
def R100HeavyTailConjecture (K : Type*) [Field K] [CharP K 3] : Prop :=
  ∀ f₀ f : MvPolynomial (Fin 4) K, IsHeavyTailMixedExtension f₀ f →
    (∀ S₀ : TaggedHypersurface 3, IsPolynomialPresentation S₀ f₀ →
      IsHarnessBoundedDelay 3 r100 S₀ 30 5) →
    ∀ S : TaggedHypersurface 3, IsPolynomialPresentation S f → IsHarnessBoundedDelay 3 r100 S 30 5
theorem r100HeavyTailConjecture_def (K : Type*) [Field K] [CharP K 3] :
    R100HeavyTailConjecture K = ∀ f₀ f : MvPolynomial (Fin 4) K, IsHeavyTailMixedExtension f₀ f →
      (∀ S₀ : TaggedHypersurface 3, IsPolynomialPresentation S₀ f₀ →
        IsHarnessBoundedDelay 3 r100 S₀ 30 5) →
      ∀ S : TaggedHypersurface 3, IsPolynomialPresentation S f →
        IsHarnessBoundedDelay 3 r100 S 30 5 := (rfl)
@[simp] theorem r100HeavyTailConjecture_iff (K : Type*) [Field K] [CharP K 3] :
    R100HeavyTailConjecture K ↔ ∀ f₀ f : MvPolynomial (Fin 4) K, IsHeavyTailMixedExtension f₀ f →
      (∀ S₀ : TaggedHypersurface 3, IsPolynomialPresentation S₀ f₀ →
        IsHarnessBoundedDelay 3 r100 S₀ 30 5) →
      ∀ S : TaggedHypersurface 3, IsPolynomialPresentation S f →
        IsHarnessBoundedDelay 3 r100 S 30 5 := Iff.rfl
private lemma monomial_mkExp4_one_eq {R : Type*} [CommSemiring R] (ex ey ew ez : ℕ) :
    MvPolynomial.monomial (mkExp4 ex ey ew ez) (1 : R) =
      X 0 ^ ex * X 1 ^ ey * X 2 ^ ew * X 3 ^ ez := by
  have heq : mkExp4 ex ey ew ez =
      Finsupp.single 0 ex + Finsupp.single 1 ey + Finsupp.single 2 ew + Finsupp.single 3 ez := by
    ext v; fin_cases v <;> simp
  rw [heq]; simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
private lemma support_add_monomial_one_of_notMem {K : Type*} [Field K]
    {g : MvPolynomial (Fin 4) K} {d : Fin 4 →₀ ℕ} (hd : d ∉ g.support) :
    (g + MvPolynomial.monomial d (1 : K)).support = insert d g.support := by
  ext e; have hc : (g + monomial d (1 : K)).coeff e = g.coeff e + (monomial d (1 : K)).coeff e :=
    by simp
  rw [mem_support_iff, hc, coeff_monomial]; by_cases he : d = e
  · subst he; rw [notMem_support_iff.mp hd, zero_add]; simp
  · simp [he, Ne.symm he, mem_support_iff]
private lemma support_discCounterexamplePoly (K : Type*) [Field K] :
    (discCounterexamplePoly K).support =
      {mkExp4 0 0 0 3, mkExp4 12 0 0 0, mkExp4 0 6 0 0, mkExp4 0 4 9 0, mkExp4 9 8 10 0} := by
  have hp := (isPolynomialPresentation_iff _ _).mp
    (isPolynomialPresentation_discCounterexampleInput K)
  rw [← hp.2.1, discCounterexampleInput_def]; simp
/-- `discCounterexamplePoly K` satisfies `IsMonicPurelyInseparableDim4P3Poly` in char $3$. -/
theorem isMonicPurelyInseparableDim4P3Poly_discCounterexamplePoly
    (K : Type*) [Field K] [CharP K 3] :
    IsMonicPurelyInseparableDim4P3Poly (discCounterexamplePoly K) := by
  rw [isMonicPurelyInseparableDim4P3Poly_iff, support_discCounterexamplePoly]
  have hcoeff : (discCounterexamplePoly K).coeff (mkExp4 0 0 0 3) = 1 := by
    have m0 : (X 3 ^ 3 : MvPolynomial (Fin 4) K) = monomial (mkExp4 0 0 0 3) 1 := by
      simpa using (monomial_mkExp4_one_eq 0 0 0 3).symm
    have m1 : (X 0 ^ 12 : MvPolynomial (Fin 4) K) = monomial (mkExp4 12 0 0 0) 1 := by
      simpa using (monomial_mkExp4_one_eq 12 0 0 0).symm
    have m2 : (X 1 ^ 6 : MvPolynomial (Fin 4) K) = monomial (mkExp4 0 6 0 0) 1 := by
      simpa using (monomial_mkExp4_one_eq 0 6 0 0).symm
    have m3 : (X 2 ^ 9 * X 1 ^ 4 : MvPolynomial (Fin 4) K) = monomial (mkExp4 0 4 9 0) 1 := by
      rw [mul_comm]; simpa using (monomial_mkExp4_one_eq 0 4 9 0).symm
    have m4 : (X 0 ^ 9 * X 1 ^ 8 * X 2 ^ 10 : MvPolynomial (Fin 4) K) =
        monomial (mkExp4 9 8 10 0) 1 := by simpa using (monomial_mkExp4_one_eq 9 8 10 0).symm
    rw [discCounterexamplePoly_def, m0, m1, m2, m3, m4]; classical simp
  refine ⟨hcoeff, by simp, fun e he _ ↦ ?_, mkExp4 12 0 0 0, by simp, by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp
/-- Degree-$30$ heavy-tail perturbation $f_0 + X_0^{10} X_1^{10} X_2^{10}$ of Lemma 2's
counterexample polynomial. -/
def discHeavyTailPoly (R : Type*) [CommSemiring R] : MvPolynomial (Fin 4) R :=
  discCounterexamplePoly R + X 0 ^ 10 * X 1 ^ 10 * X 2 ^ 10
theorem discHeavyTailPoly_def (R : Type*) [CommSemiring R] :
    discHeavyTailPoly R = discCounterexamplePoly R + X 0 ^ 10 * X 1 ^ 10 * X 2 ^ 10 := (rfl)
/-- `discHeavyTailPoly K` is a strict `IsHeavyTailMixedExtension` of `discCounterexamplePoly K`. -/
theorem isHeavyTailMixedExtension_discHeavyTailPoly (K : Type*) [Field K] [CharP K 3] :
    IsHeavyTailMixedExtension (discCounterexamplePoly K) (discHeavyTailPoly K) ∧
      mkExp4 10 10 10 0 ∈ (discHeavyTailPoly K).support \ (discCounterexamplePoly K).support := by
  have hnot0 : mkExp4 10 10 10 0 ∉ (discCounterexamplePoly K).support := by
    simp [support_discCounterexamplePoly]
  have hsupp : (discHeavyTailPoly K).support =
      insert (mkExp4 10 10 10 0) (discCounterexamplePoly K).support := by
    rw [discHeavyTailPoly_def, show (X 0 ^ 10 * X 1 ^ 10 * X 2 ^ 10 : MvPolynomial (Fin 4) K) =
      monomial (mkExp4 10 10 10 0) 1 by simpa using (monomial_mkExp4_one_eq 10 10 10 0).symm]
    exact support_add_monomial_one_of_notMem hnot0
  have hsdiff : (discHeavyTailPoly K).support \ (discCounterexamplePoly K).support =
      {mkExp4 10 10 10 0} := by
    rw [hsupp, Finset.insert_sdiff_of_notMem _ hnot0, Finset.sdiff_self]; rfl
  refine ⟨⟨isMonicPurelyInseparableDim4P3Poly_discCounterexamplePoly K,
    hsupp ▸ Finset.subset_insert _ _, ?_⟩, by rw [hsdiff]; simp⟩
  rw [hsdiff]; intro e he; rw [Finset.mem_singleton] at he; subst he; simp
/-- Intended-domain non-vacuity over `ZMod 3` for Conjecture 2 on `discCounterexamplePoly` and its
degree-$30$ mixed extension `discHeavyTailPoly`. -/
theorem conjecture2_discCounterexample_nonvacuous_zmod3 :
    IsMonicPurelyInseparableDim4P3Poly (discCounterexamplePoly (ZMod 3)) ∧
      IsHeavyTailMixedExtension (discCounterexamplePoly (ZMod 3)) (discHeavyTailPoly (ZMod 3)) ∧
      discCounterexamplePoly (ZMod 3) ≠ discHeavyTailPoly (ZMod 3) ∧
      IsPolynomialPresentation discCounterexampleInput (discCounterexamplePoly (ZMod 3)) ∧
      IsHarnessBoundedDelay 3 r100 discCounterexampleInput 30 5 ∧
      ∃ S : TaggedHypersurface 3, IsPolynomialPresentation S (discHeavyTailPoly (ZMod 3)) := by
  obtain ⟨hext, hmem⟩ := isHeavyTailMixedExtension_discHeavyTailPoly (ZMod 3)
  refine ⟨isMonicPurelyInseparableDim4P3Poly_discCounterexamplePoly (ZMod 3), hext, fun heq ↦ ?_,
    isPolynomialPresentation_discCounterexampleInput (ZMod 3), r100_repairs_disc_counterexample_m5,
    exists_isPolynomialPresentation (discHeavyTailPoly (ZMod 3))⟩
  rw [← heq, Finset.sdiff_self] at hmem; exact Finset.notMem_empty _ hmem
/-- Purely inseparable cubic $X_3^3 + X_0^3$ whose presentation trajectories coincide across all
`IsPolynomialPresentation` orderings. -/
def cubicPureBasePoly (R : Type*) [CommSemiring R] : MvPolynomial (Fin 4) R := X 3 ^ 3 + X 0 ^ 3
theorem cubicPureBasePoly_def (R : Type*) [CommSemiring R] :
    cubicPureBasePoly R = X 3 ^ 3 + X 0 ^ 3 := (rfl)
/-- Joint non-vacuity over `ZMod 3` of all premises of `R100HeavyTailConjecture`, including
universal presentation-invariance `∀ S₀, IsPolynomialPresentation S₀ f₀ → IsHarnessBoundedDelay`. -/
theorem r100HeavyTailConjecture_premises_nonvacuous_zmod3 :
    ∃ f₀ f : MvPolynomial (Fin 4) (ZMod 3),
      IsHeavyTailMixedExtension f₀ f ∧ f₀ ≠ f ∧
        (∀ S₀ : TaggedHypersurface 3, IsPolynomialPresentation S₀ f₀ →
          IsHarnessBoundedDelay 3 r100 S₀ 30 5) ∧
        ∃ S : TaggedHypersurface 3, IsPolynomialPresentation S f := by
  let f₀ : MvPolynomial (Fin 4) (ZMod 3) := cubicPureBasePoly (ZMod 3)
  let f : MvPolynomial (Fin 4) (ZMod 3) := f₀ + X 0 ^ 10 * X 1 ^ 10 * X 2 ^ 10
  have hf0_eq : f₀ = monomial (mkExp4 0 0 0 3) 1 + monomial (mkExp4 3 0 0 0) 1 := by
    dsimp only [f₀]; rw [cubicPureBasePoly_def,
      show (X 3 ^ 3 : MvPolynomial (Fin 4) (ZMod 3)) = monomial (mkExp4 0 0 0 3) 1 by
        simpa using (monomial_mkExp4_one_eq 0 0 0 3).symm,
      show (X 0 ^ 3 : MvPolynomial (Fin 4) (ZMod 3)) = monomial (mkExp4 3 0 0 0) 1 by
        simpa using (monomial_mkExp4_one_eq 3 0 0 0).symm]
  have hsupp0 : f₀.support = {mkExp4 0 0 0 3, mkExp4 3 0 0 0} := by
    have h0 : (monomial (mkExp4 0 0 0 3) (1 : ZMod 3)).support = {mkExp4 0 0 0 3} := by
      ext e; simp [mem_support_iff, coeff_monomial, eq_comm]
    rw [hf0_eq, support_add_monomial_one_of_notMem (by simp [h0]), h0]; ext e; simp [or_comm]
  have hf0_monic : IsMonicPurelyInseparableDim4P3Poly f₀ := by
    rw [isMonicPurelyInseparableDim4P3Poly_iff, hsupp0]
    refine ⟨by rw [hf0_eq]; classical simp, by simp, fun e he _ ↦ ?_, mkExp4 3 0 0 0, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> simp
  have hnot0 : mkExp4 10 10 10 0 ∉ f₀.support := by simp [hsupp0]
  have hsupp : f.support = insert (mkExp4 10 10 10 0) f₀.support := by
    dsimp only [f]; rw [show (X 0 ^ 10 * X 1 ^ 10 * X 2 ^ 10 : MvPolynomial (Fin 4) (ZMod 3)) =
      monomial (mkExp4 10 10 10 0) 1 by simpa using (monomial_mkExp4_one_eq 10 10 10 0).symm]
    exact support_add_monomial_one_of_notMem hnot0
  have hsdiff : f.support \ f₀.support = {mkExp4 10 10 10 0} := by
    rw [hsupp, Finset.insert_sdiff_of_notMem _ hnot0, Finset.sdiff_self]; rfl
  refine ⟨f₀, f, ⟨hf0_monic, hsupp ▸ Finset.subset_insert _ _,
      by rw [hsdiff]; intro e he; rw [Finset.mem_singleton] at he; subst he; simp⟩,
    fun heq ↦ Finset.notMem_empty (mkExp4 10 10 10 0)
      (by rw [← Finset.sdiff_self f₀.support]; nth_rw 1 [heq]; simp [hsdiff]),
    fun S₀ hS₀ ↦ ?_, exists_isPolynomialPresentation f⟩
  let refS : TaggedHypersurface 3 :=
    ⟨[(tagPureZ, mkExp4 0 0 0 3), (tagPureBase, mkExp4 3 0 0 0)], 0⟩
  have href : IsPolynomialPresentation refS f₀ := (isPolynomialPresentation_iff _ _).mpr
    ⟨by simp [refS], by simp [refS, hsupp0], rfl, by simp [refS]⟩
  obtain ⟨hperm, hbnd0⟩ := perm_monomials_of_isPolynomialPresentation hS₀ href
  have hfvec0 : featureVec 3 S₀ = featureVec 3 refS := featureVec_congr_perm 3 hperm hbnd0
  have hS0_cases : S₀ = refS ∨
      S₀ = ⟨[(tagPureBase, mkExp4 3 0 0 0), (tagPureZ, mkExp4 0 0 0 3)], 0⟩ := by
    have hlen : S₀.monomials.length = 2 := by simpa [refS] using hperm.length_eq
    match hm : S₀.monomials with
    | [p1, p2] =>
      rw [hm] at hperm; have hnd := hperm.nodup_iff.mpr (by simp [refS])
      have hne12 : p1 ≠ p2 := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      have h1 : p1 = (tagPureZ, mkExp4 0 0 0 3) ∨ p1 = (tagPureBase, mkExp4 3 0 0 0) := by
        simpa [refS] using hperm.subset List.mem_cons_self
      have h2 : p2 = (tagPureZ, mkExp4 0 0 0 3) ∨ p2 = (tagPureBase, mkExp4 3 0 0 0) := by
        simpa [refS] using hperm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      exacts [absurd rfl hne12, Or.inl (TaggedHypersurface.ext hm hbnd0),
        Or.inr (TaggedHypersurface.ext hm hbnd0), absurd rfl hne12]
    | [] | [_] | _ :: _ :: _ :: _ => rw [hm] at hlen; simp at hlen
  have hs1 : simulatorStep S₀ = pureZTail ![3, 0, 0, 0] := by
    have hexc0 : excExponent S₀ = 3 := by
      have h0 : (featureVec 3 S₀ 0 : ℝ) = ((3 : ℕ) : ℝ) := by
        rw [hfvec0, featureVec_0]; exact congrArg Nat.cast
          (pureZ_head_sets (rest := [(tagPureBase, mkExp4 3 0 0 0)]) (bnd := 0) (by simp)).2.2.1
      rw [featureVec_0, Nat.cast_inj] at h0; rwa [← feat0MaxOrder_def]
    have hcen : selectCenter S₀ = .baseElim (0 : Fin 3) := by
      rcases hS0_cases with rfl | rfl
      · dsimp only [refS]; rw [selectCenter_def]; simp
      · rw [selectCenter_def]; simp
    rw [simulatorStep_def, hexc0, hcen, BlowupCenter.chartVar_baseElim, Fin.castSucc_zero]
    rcases hS0_cases with rfl | rfl
    · dsimp only [refS, pureZTail]
      exact congrArg₂ TaggedHypersurface.mk (by simp)
        (funext fun u ↦ by fin_cases u <;> simp [updateBoundary_def])
    · dsimp only [pureZTail]
      exact congrArg₂ TaggedHypersurface.mk (by simp)
        (funext fun u ↦ by fin_cases u <;> simp [updateBoundary_def])
  have htraj1 : simulatorTrajectory S₀ 1 = pureZTail ![3, 0, 0, 0] := by
    rw [simulatorTrajectory_succ, simulatorTrajectory_zero, hs1]
  have htraj_ge2 : ∀ u > 1, simulatorTrajectory S₀ u = pureZTail ![0, 0, 0, 3 * (u - 1)] := by
    intro u hu; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hu)
    induction k with
    | zero => rw [Nat.add_zero, simulatorTrajectory_succ S₀ 1, htraj1, simulatorStep_pureZTail]; rfl
    | succ k ih =>
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega, simulatorTrajectory_succ,
        ih (by omega), simulatorStep_pureZTail]; congr 1; ext v; (fin_cases v <;> simp); omega
  have hstop : stoppingIndex S₀ 30 = 31 := by
    refine stoppingIndex_eq_succ_of_forall_not fun t _ ↦ ?_; rcases t with _ | _ | t
    · rw [simulatorTrajectory_zero]; rcases hS0_cases with rfl | rfl
      · simp [isMonomialPhase_iff, refS]
      · simp [isMonomialPhase_iff]
    · rw [htraj1, pureZTail]; exact (pureZ_head_sets (by simp)).1
    · rw [htraj_ge2 (t + 2) (by omega), pureZTail]; exact (pureZ_head_sets (by simp)).1
  rw [isHarnessBoundedDelay_iff, hstop]
  have href_eval := pureZ_head_d1_and_c2 (rest := [(tagPureBase, mkExp4 3 0 0 0)]) (bnd := 0)
    (by simp) (by simp)
  have hd0_0 : discretize (r100Raw (featureVec 3 (simulatorTrajectory S₀ 0))) 0 = 3 := by
    rw [simulatorTrajectory_zero, hfvec0]; exact href_eval.2.1
  have hd0_1 : discretize (r100Raw (featureVec 3 (simulatorTrajectory S₀ 0))) 1 = 410 := by
    rw [simulatorTrajectory_zero, hfvec0]; dsimp only [refS]; rw [ofLex_discretize_1, href_eval.2.2]
    exact floor_toNat_eq (by simp [resDeg3, jacCount3]; norm_num)
      (by simp [resDeg3, jacCount3]; norm_num)
  have h1 := eval_pureZTail_traj le_rfl (by decide) (by decide) htraj1 htraj_ge2
  intro t htK _; rcases eq_or_ne t 0 with rfl | ht0
  · refine runningBest_lt_of_witness (s := 1) (by omega) fun i hi ↦ ?_
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    exact r100_lt_coord1 (h1.1.trans hd0_0.symm)
      (h1.2.1.symm ▸ hd0_1.symm ▸ (by decide : 180 < 410))
  · exact runningBest_lt_of_witness (s := t + 5) le_rfl fun i hi ↦
      tail_step_lt (Nat.pos_of_ne_zero ht0) htK le_rfl hi (by decide) (by decide) htraj1 htraj_ge2
        fun j hj ↦ (Nat.lt_one_iff.mp hj).symm ▸ ⟨hd0_0, hd0_1.symm ▸ (by decide : 180 < 410)⟩

end Papers.arxiv_2602_06553
