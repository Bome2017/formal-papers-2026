module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Cong, Kangyi Tian, "A Note on
   Interdiction of Linear Minimization Problems", arXiv:2604.23334,
   https://arxiv.org/abs/2604.23334. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23334.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lagrangian Duality and the Strict 2-Approximation Witness

Formalizes the main analytical results of Yu Cong and Kangyi Tian, *A Note on Interdiction of
Linear Minimization Problems* (`arXiv:2604.23334`):

* **Lemma 2.1** (`lem:lagrangian-lower-bound`, `main.tex:643-653`): weak Lagrangian duality
  `Φ(λ) ≤ OPT` for all `λ ≥ 0` and `Λ ≤ OPT`.
* **Lemma 2.2** (`lem:feasible-active`, `main.tex:655-680`): at any finite maximizer `λ*` of
  `Φ`, some attaining pair `(S^{LD}, R^{LD})` of `L(λ*)` satisfies `c(R^{LD}) ≤ b`, hence
  `L(λ*) ≥ OPT`.
* **Theorem 3.1** (`thm:two-approx-witness`, `main.tex:684-720`): when `Λ > 0`, any optimal
  solution `(S*, R*)` to `(1)` satisfies
  `L(λ*) ≤ w_{λ*}(S*) ≤ L(λ*) + b * λ* < 2 * L(λ*)`.
* **Remark 3.1** (`main.tex:722-727`): the exact generalization of all three results to
  arbitrary non-negative set-function objectives `f : Finset E → ℝ`.
* Exact concave-maximizer directional oracle `maximizerCompare` supporting parametric search
  in Section 4.

## Main definitions

* `Papers.arxiv_2604_23334.activePairs`: pairs `(S, R)` attaining `L(r)` at multiplier `r`.
* `Papers.arxiv_2604_23334.maximizerCompare`: exact comparison of a query `r` against the
  maximizer set of `Φ` on `[0, ∞)`.

## Main results

* `Papers.arxiv_2604_23334.lagrangianRelaxation_le_opt`,
  `Papers.arxiv_2604_23334.lagrangianDual_le_opt` (Lemma 2.1, general set functions).
* `Papers.arxiv_2604_23334.exists_feasible_active_pair`,
  `Papers.arxiv_2604_23334.opt_le_innerMin_of_isLagrangianMaximizer` (Lemma 2.2, general).
* `Papers.arxiv_2604_23334.setFn_two_approx_witness` (Remark 3.1, non-negative set functions).
* `Papers.arxiv_2604_23334.two_approx_witness`,
  `Papers.arxiv_2604_23334.optimal_solution_strict_two_approx` (Theorem 3.1, linear case).
* `Papers.arxiv_2604_23334.nat_two_approx_witness`: literal `ℤ₊`-valued (`ℕ`) specialization.
* `Papers.arxiv_2604_23334.maximizerCompare_eq`,
  `Papers.arxiv_2604_23334.maximizerCompare_gt`,
  `Papers.arxiv_2604_23334.maximizerCompare_lt`: three-way specification of the directional
  oracle for `Φ`.
-/

public section

namespace Papers.arxiv_2604_23334

open Finset

universe u

variable {E : Type u}

/-! ### Lemma 2.1: Lagrangian lower bound (`lem:lagrangian-lower-bound`) -/

/-- **Lemma 2.1** (`lem:lagrangian-lower-bound`, `main.tex:643-653`, general set functions):
for every `λ ≥ 0`, `Φ(λ) ≤ OPT`. -/
theorem lagrangianRelaxation_le_opt [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f : Finset E → ℝ) {c : Finset E → ℝ} {b lam : ℝ} (hc0 : c ∅ ≤ b) (hlam : 0 ≤ lam) :
    lagrangianRelaxation F f c b lam ≤ interdictionOpt F f c b := by
  rw [le_interdictionOpt_iff hF hc0]
  rintro S R ⟨hS, hRS, hRcost⟩
  calc lagrangianRelaxation F f c b lam
      ≤ f (S \ R) + lam * (c R - b) := lagrangianRelaxation_le f c b lam hS hRS
    _ ≤ f (S \ R) := by nlinarith

/-- **Lemma 2.1, second assertion** (`lem:lagrangian-lower-bound`, `main.tex:644-645`):
`Λ = max_{λ ≥ 0} Φ(λ) ≤ OPT`. -/
theorem lagrangianDual_le_opt [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f : Finset E → ℝ) {c : Finset E → ℝ} {b : ℝ} (hc0 : c ∅ ≤ b) :
    lagrangianDual F f c b ≤ interdictionOpt F f c b :=
  lagrangianDual_le_of_forall F f c b (interdictionOpt F f c b) fun _ hlam ↦
    lagrangianRelaxation_le_opt hF f hc0 hlam

/-! ### Active pairs and directional perturbations -/

/-- The finite set of pairs `(S, R)` with `S ∈ F` and `R ⊆ S` attaining `L(r)` at multiplier `r`. -/
noncomputable def activePairs [DecidableEq E] (F : Finset (Finset E)) (f c : Finset E → ℝ)
    (r : ℝ) : Finset (Finset E × Finset E) :=
  by classical exact (pairs F).filter fun p ↦ f (p.1 \ p.2) + r * c p.2 = innerMin F f c r

theorem mem_activePairs [DecidableEq E] {F : Finset (Finset E)} {f c : Finset E → ℝ} {r : ℝ}
    {p : Finset E × Finset E} :
    p ∈ activePairs F f c r ↔
      p.1 ∈ F ∧ p.2 ⊆ p.1 ∧ f (p.1 \ p.2) + r * c p.2 = innerMin F f c r := by
  classical
  simp [activePairs, mem_pairs, and_assoc]

theorem activePairs_nonempty [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) (r : ℝ) : (activePairs F f c r).Nonempty := by
  obtain ⟨S, hS, R, hRS, hval⟩ := exists_innerMin_attainer hF f c r
  exact ⟨(S, R), mem_activePairs.mpr ⟨hS, hRS, hval⟩⟩

/-- If every active pair at `r` has `c(R) > b`, then `Φ(r + δ) > Φ(r)` for some `δ > 0`
(the key perturbation argument in the proof of Lemma 2.2, `main.tex:665-669`). -/
theorem exists_pos_lagrangianRelaxation_add_gt [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (f c : Finset E → ℝ) (b r : ℝ)
    (hall : ∀ p ∈ activePairs F f c r, b < c p.2) :
    ∃ δ : ℝ, 0 < δ ∧ lagrangianRelaxation F f c b r < lagrangianRelaxation F f c b (r + δ) := by
  classical
  set Φr := lagrangianRelaxation F f c b r
  set bad : Finset (Finset E × Finset E) :=
    (pairs F).filter fun p ↦ Φr < f (p.1 \ p.2) + r * (c p.2 - b) ∧ c p.2 < b
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ bad, δ * (b - c p.2) < (f (p.1 \ p.2) + r * (c p.2 - b)) - Φr := by
    by_cases hbad : bad.Nonempty
    · set m := bad.inf' hbad fun p ↦ ((f (p.1 \ p.2) + r * (c p.2 - b)) - Φr) / (b - c p.2)
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        have hmem := (Finset.mem_filter.mp hp).2
        exact div_pos (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2)
      refine ⟨m / 2, half_pos hm_pos, fun p hp ↦ ?_⟩
      have hmem := (Finset.mem_filter.mp hp).2
      have hbc_pos : 0 < b - c p.2 := sub_pos.mpr hmem.2
      have hle : m ≤ ((f (p.1 \ p.2) + r * (c p.2 - b)) - Φr) / (b - c p.2) :=
        Finset.inf'_le (f := fun q : Finset E × Finset E ↦
          ((f (q.1 \ q.2) + r * (c q.2 - b)) - Φr) / (b - c q.2)) hp
      have hm2 : m / 2 < ((f (p.1 \ p.2) + r * (c p.2 - b)) - Φr) / (b - c p.2) :=
        lt_of_lt_of_le (half_lt_self hm_pos) hle
      exact (lt_div_iff₀ hbc_pos).mp hm2
    · exact ⟨1, zero_lt_one, fun p hp ↦ absurd ⟨p, hp⟩ hbad⟩
  obtain ⟨δ, hδ_pos, hδ_bad⟩ := hex_δ
  refine ⟨δ, hδ_pos, ?_⟩
  obtain ⟨S, hS, R, hRS, hval⟩ := exists_innerMin_attainer hF f c (r + δ)
  rw [lagrangianRelaxation_eq_innerMin_sub hF, ← hval]
  have hrew : f (S \ R) + (r + δ) * c R - (r + δ) * b =
      (f (S \ R) + r * (c R - b)) + δ * (c R - b) := by ring
  rw [hrew]
  have hle_r : Φr ≤ f (S \ R) + r * (c R - b) := lagrangianRelaxation_le f c b r hS hRS
  rcases eq_or_lt_of_le hle_r with heq | hgt
  · have hact : (S, R) ∈ activePairs F f c r := by
      refine mem_activePairs.mpr ⟨hS, hRS, ?_⟩
      have hPhi : Φr = innerMin F f c r - r * b := lagrangianRelaxation_eq_innerMin_sub hF f c b r
      linarith
    have hcgt : b < c R := hall (S, R) hact
    nlinarith
  · rcases lt_or_ge (c R) b with hclt | hcge
    · have hmem : (S, R) ∈ bad :=
        Finset.mem_filter.mpr ⟨mem_pairs.mpr ⟨hS, hRS⟩, hgt, hclt⟩
      have hbound := hδ_bad (S, R) hmem
      linarith
    · nlinarith

/-- Symmetric left perturbation: if `r > 0` and every active pair at `r` has `c(R) < b`,
then `Φ(r - δ) > Φ(r)` for some `δ ∈ (0, r]`. -/
theorem exists_pos_lagrangianRelaxation_sub_gt [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (f c : Finset E → ℝ) (b r : ℝ) (hr : 0 < r)
    (hall : ∀ p ∈ activePairs F f c r, c p.2 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      lagrangianRelaxation F f c b r < lagrangianRelaxation F f c b (r - δ) := by
  classical
  set Φr := lagrangianRelaxation F f c b r
  set bad : Finset (Finset E × Finset E) :=
    (pairs F).filter fun p ↦ Φr < f (p.1 \ p.2) + r * (c p.2 - b) ∧ b < c p.2
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      ∀ p ∈ bad, δ * (c p.2 - b) < (f (p.1 \ p.2) + r * (c p.2 - b)) - Φr := by
    by_cases hbad : bad.Nonempty
    · set m := bad.inf' hbad fun p ↦ ((f (p.1 \ p.2) + r * (c p.2 - b)) - Φr) / (c p.2 - b)
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        have hmem := (Finset.mem_filter.mp hp).2
        exact div_pos (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2)
      refine ⟨min r (m / 2), lt_min hr (half_pos hm_pos), min_le_left _ _, fun p hp ↦ ?_⟩
      have hmem := (Finset.mem_filter.mp hp).2
      have hcb_pos : 0 < c p.2 - b := sub_pos.mpr hmem.2
      have hle : m ≤ ((f (p.1 \ p.2) + r * (c p.2 - b)) - Φr) / (c p.2 - b) :=
        Finset.inf'_le (f := fun q : Finset E × Finset E ↦
          ((f (q.1 \ q.2) + r * (c q.2 - b)) - Φr) / (c q.2 - b)) hp
      have hmin_lt : min r (m / 2) < ((f (p.1 \ p.2) + r * (c p.2 - b)) - Φr) / (c p.2 - b) :=
        lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le (half_lt_self hm_pos) hle)
      exact (lt_div_iff₀ hcb_pos).mp hmin_lt
    · exact ⟨r, hr, le_rfl, fun p hp ↦ absurd ⟨p, hp⟩ hbad⟩
  obtain ⟨δ, hδ_pos, hδ_le, hδ_bad⟩ := hex_δ
  refine ⟨δ, hδ_pos, hδ_le, ?_⟩
  obtain ⟨S, hS, R, hRS, hval⟩ := exists_innerMin_attainer hF f c (r - δ)
  rw [lagrangianRelaxation_eq_innerMin_sub hF, ← hval]
  have hrew : f (S \ R) + (r - δ) * c R - (r - δ) * b =
      (f (S \ R) + r * (c R - b)) - δ * (c R - b) := by ring
  rw [hrew]
  have hle_r : Φr ≤ f (S \ R) + r * (c R - b) := lagrangianRelaxation_le f c b r hS hRS
  rcases eq_or_lt_of_le hle_r with heq | hgt
  · have hact : (S, R) ∈ activePairs F f c r := by
      refine mem_activePairs.mpr ⟨hS, hRS, ?_⟩
      have hPhi : Φr = innerMin F f c r - r * b := lagrangianRelaxation_eq_innerMin_sub hF f c b r
      linarith
    have hclt : c R < b := hall (S, R) hact
    nlinarith
  · rcases lt_or_ge b (c R) with hcgt | hcle
    · have hmem : (S, R) ∈ bad :=
        Finset.mem_filter.mpr ⟨mem_pairs.mpr ⟨hS, hRS⟩, hgt, hcgt⟩
      have hbound := hδ_bad (S, R) hmem
      linarith
    · nlinarith

/-! ### Lemma 2.2: Feasible active pair at a maximizer (`lem:feasible-active`) -/

/-- **Lemma 2.2, first assertion** (`lem:feasible-active`, `main.tex:655-657`):
at any finite maximizer `λ*` of `Φ`, there exists an active pair `(S^{LD}, R^{LD})` attaining
`L(λ*)` with `c(R^{LD}) ≤ b`. -/
theorem exists_feasible_active_pair [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) {b lam : ℝ} (hmax : IsLagrangianMaximizer F f c b lam) :
    ∃ S R, S ∈ F ∧ R ⊆ S ∧ f (S \ R) + lam * c R = innerMin F f c lam ∧ c R ≤ b := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ p ∈ activePairs F f c lam, b < c p.2 := by
    intro p hp
    obtain ⟨hS, hRS, hval⟩ := mem_activePairs.mp hp
    exact hnone p.1 p.2 hS hRS hval
  obtain ⟨δ, hδ_pos, hgt⟩ := exists_pos_lagrangianRelaxation_add_gt hF f c b lam hall
  have hle := hmax.le_of_nonneg (lam + δ) (by linarith [hmax.nonneg])
  linarith

/-- **Lemma 2.2, second assertion** (`lem:feasible-active`, `main.tex:658-661`):
at any finite maximizer `λ*` of `Φ` (with `c ≥ 0`), `L(λ*) ≥ OPT`. -/
theorem opt_le_innerMin_of_isLagrangianMaximizer [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (f : Finset E → ℝ) {c : Finset E → ℝ} (hc : ∀ A, 0 ≤ c A)
    {b lam : ℝ} (hmax : IsLagrangianMaximizer F f c b lam) :
    interdictionOpt F f c b ≤ innerMin F f c lam := by
  obtain ⟨S, R, hS, hRS, hval, hcost⟩ := exists_feasible_active_pair hF f c hmax
  have hopt : interdictionOpt F f c b ≤ f (S \ R) :=
    interdictionOpt_le ⟨hS, hRS, hcost⟩
  have hmul : 0 ≤ lam * c R := mul_nonneg hmax.nonneg (hc R)
  linarith

/-! ### Theorem 3.1 (`thm:two-approx-witness`) and Remark 3.1 -/

/-- **Remark 3.1** (`main.tex:722-727`, general non-negative set-function objectives):
for any optimal solution `(S*, R*)` to `(1)` and any finite maximizer `λ*` of `Φ`, if `Λ > 0`
then `L(λ*) ≤ f_{λ*}(S*) ≤ L(λ*) + b * λ* < 2 * L(λ*)`. -/
theorem setFn_two_approx_witness [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f : Finset E → ℝ) {c : Finset E → ℝ} (hc : ∀ A, 0 ≤ c A) {b lam : ℝ}
    (hmax : IsLagrangianMaximizer F f c b lam)
    (hΛ : 0 < lagrangianDual F f c b)
    {S R : Finset E} (hopt : IsOptimalSolution F f c b S R) :
    innerMin F f c lam ≤ truncatedSetFn f c lam S ∧
      truncatedSetFn f c lam S ≤ innerMin F f c lam + b * lam ∧
      innerMin F f c lam + b * lam < 2 * innerMin F f c lam := by
  have hlb : innerMin F f c lam ≤ truncatedSetFn f c lam S :=
    innerMin_le_truncatedSetFn hF f c lam hopt.feasible.mem_feasible
  have hopt_le_L : interdictionOpt F f c b ≤ innerMin F f c lam :=
    opt_le_innerMin_of_isLagrangianMaximizer hF f hc hmax
  have hub : truncatedSetFn f c lam S ≤ innerMin F f c lam + b * lam := by
    calc truncatedSetFn f c lam S
        ≤ f (S \ R) + lam * c R := truncatedSetFn_le f c lam hopt.feasible.subset
      _ = interdictionOpt F f c b + lam * c R := by rw [hopt.eq_opt]
      _ ≤ interdictionOpt F f c b + lam * b := by nlinarith [hmax.nonneg, hopt.feasible.cost_le]
      _ ≤ innerMin F f c lam + b * lam := by linarith
  have hstrict : innerMin F f c lam + b * lam < 2 * innerMin F f c lam := by
    have hPhi : lagrangianRelaxation F f c b lam = innerMin F f c lam - lam * b :=
      lagrangianRelaxation_eq_innerMin_sub hF f c b lam
    have hPhi_pos : 0 < lagrangianRelaxation F f c b lam := by
      rwa [hmax.eq_lagrangianDual]
    linarith
  exact ⟨hlb, hub, hstrict⟩

/-- **Theorem 3.1** (`thm:two-approx-witness`, `main.tex:684-720`):
let `(S*, R*)` be an optimal solution to `(1)` for linear weights `w` and interdiction costs `c`,
and let `λ*` be a finite maximizer of `Φ`. If `Λ > 0`, then
`L(λ*) ≤ w_{λ*}(S*) ≤ L(λ*) + b * λ* < 2 * L(λ*)`. -/
theorem two_approx_witness [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (w : E → ℝ) {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {b lam : ℝ}
    (hmax : IsLagrangianMaximizer F (setSum w) (setSum c) b lam)
    (hΛ : 0 < lagrangianDual F (setSum w) (setSum c) b)
    {S R : Finset E} (hopt : IsOptimalSolution F (setSum w) (setSum c) b S R) :
    innerMin F (setSum w) (setSum c) lam ≤ setSum (truncatedWeight w c lam) S ∧
      setSum (truncatedWeight w c lam) S ≤ innerMin F (setSum w) (setSum c) lam + b * lam ∧
      innerMin F (setSum w) (setSum c) lam + b * lam <
        2 * innerMin F (setSum w) (setSum c) lam := by
  simpa only [truncatedSetFn_linear] using
    setFn_two_approx_witness hF (setSum w) (setSum_nonneg hc) hmax hΛ hopt

/-- Corollary of **Theorem 3.1** (`main.tex:696-697`): `S*` is a strict `2`-approximate
minimizer of `min_{S ∈ F} w_{λ*}(S)`. -/
theorem optimal_solution_strict_two_approx [DecidableEq E] {F : Finset (Finset E)}
    (hF : F.Nonempty) (w : E → ℝ) {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {b lam : ℝ}
    (hmax : IsLagrangianMaximizer F (setSum w) (setSum c) b lam)
    (hΛ : 0 < lagrangianDual F (setSum w) (setSum c) b)
    {S R : Finset E} (hopt : IsOptimalSolution F (setSum w) (setSum c) b S R) :
    S ∈ strictTwoApproxFamily F (setSum w) (setSum c) lam := by
  have ⟨_, hub, hstrict⟩ := two_approx_witness hF w hc hmax hΛ hopt
  exact mem_strictTwoApproxFamily_linear.mpr
    ⟨hopt.feasible.mem_feasible, lt_of_le_of_lt hub hstrict⟩

/-- Literal `ℤ₊`-valued (`ℕ`) specialization of **Theorem 3.1** matching `w, c : E → ℤ₊`,
`b ∈ ℤ₊` in `main.tex:576-577`. -/
theorem nat_two_approx_witness [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (w c : E → ℕ) (b : ℕ) {lam : ℝ}
    (hmax : IsLagrangianMaximizer F (setSum fun e ↦ (w e : ℝ))
      (setSum fun e ↦ (c e : ℝ)) (b : ℝ) lam)
    (hΛ : 0 < lagrangianDual F (setSum fun e ↦ (w e : ℝ))
      (setSum fun e ↦ (c e : ℝ)) (b : ℝ))
    {S R : Finset E}
    (hopt : IsOptimalSolution F (setSum fun e ↦ (w e : ℝ))
      (setSum fun e ↦ (c e : ℝ)) (b : ℝ) S R) :
    innerMin F (setSum fun e ↦ (w e : ℝ)) (setSum fun e ↦ (c e : ℝ)) lam ≤
        setSum (truncatedWeight (fun e ↦ (w e : ℝ)) (fun e ↦ (c e : ℝ)) lam) S ∧
      setSum (truncatedWeight (fun e ↦ (w e : ℝ)) (fun e ↦ (c e : ℝ)) lam) S ≤
        innerMin F (setSum fun e ↦ (w e : ℝ)) (setSum fun e ↦ (c e : ℝ)) lam + (b : ℝ) * lam ∧
      innerMin F (setSum fun e ↦ (w e : ℝ)) (setSum fun e ↦ (c e : ℝ)) lam + (b : ℝ) * lam <
        2 * innerMin F (setSum fun e ↦ (w e : ℝ)) (setSum fun e ↦ (c e : ℝ)) lam :=
  two_approx_witness hF (fun e ↦ (w e : ℝ)) (fun e ↦ Nat.cast_nonneg (c e)) hmax hΛ hopt

/-! ### Concave-maximizer comparison oracle for parametric search -/

/-- Exact directional oracle comparing a query multiplier `r : ℝ` against the maximizers of
`Φ(λ)` on `[0, ∞)`:
* `.gt` means every maximizer `λ*` satisfies `r < λ*`;
* `.lt` means every maximizer `λ*` satisfies `λ* < r`;
* `.eq` means `r` itself is a maximizer of `Φ` on `[0, ∞)`. -/
noncomputable def maximizerCompare [DecidableEq E] (F : Finset (Finset E)) (f c : Finset E → ℝ)
    (b r : ℝ) : Ordering := by
  classical
  exact
    if r < 0 then .gt
    else if ∀ p ∈ activePairs F f c r, b < c p.2 then .gt
    else if 0 < r ∧ ∀ p ∈ activePairs F f c r, c p.2 < b then .lt
    else .eq

/-- When `maximizerCompare` returns `.eq`, `r` is an exact maximizer of `Φ` on `[0, ∞)`. -/
theorem maximizerCompare_eq [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) (b r : ℝ) (heq : maximizerCompare F f c b r = .eq) :
    IsLagrangianMaximizer F f c b r := by
  classical
  unfold maximizerCompare at heq
  split_ifs at heq with hr0 hgt hlt
  have hr_nonneg : 0 ≤ r := not_lt.mp hr0
  push Not at hgt hlt
  obtain ⟨p₁, hp₁_act, hp₁_le⟩ := hgt
  obtain ⟨hS₁, hR₁, hval₁⟩ := mem_activePairs.mp hp₁_act
  have hPhi_eq₁ : lagrangianRelaxation F f c b r = f (p₁.1 \ p₁.2) + r * (c p₁.2 - b) := by
    rw [lagrangianRelaxation_eq_innerMin_sub hF, ← hval₁]
    ring
  refine ⟨hr_nonneg, fun μ hμ ↦ ?_⟩
  rcases le_or_gt r μ with hrμ | hμr
  · calc lagrangianRelaxation F f c b μ
        ≤ f (p₁.1 \ p₁.2) + μ * (c p₁.2 - b) := lagrangianRelaxation_le f c b μ hS₁ hR₁
      _ = lagrangianRelaxation F f c b r + (μ - r) * (c p₁.2 - b) := by
          rw [hPhi_eq₁]; ring
      _ ≤ lagrangianRelaxation F f c b r := by nlinarith
  · have hr_pos : 0 < r := lt_of_le_of_lt hμ hμr
    obtain ⟨p₂, hp₂_act, hp₂_ge⟩ := hlt hr_pos
    obtain ⟨hS₂, hR₂, hval₂⟩ := mem_activePairs.mp hp₂_act
    have hPhi_eq₂ : lagrangianRelaxation F f c b r = f (p₂.1 \ p₂.2) + r * (c p₂.2 - b) := by
      rw [lagrangianRelaxation_eq_innerMin_sub hF, ← hval₂]
      ring
    calc lagrangianRelaxation F f c b μ
        ≤ f (p₂.1 \ p₂.2) + μ * (c p₂.2 - b) := lagrangianRelaxation_le f c b μ hS₂ hR₂
      _ = lagrangianRelaxation F f c b r + (μ - r) * (c p₂.2 - b) := by
          rw [hPhi_eq₂]; ring
      _ ≤ lagrangianRelaxation F f c b r := by nlinarith

/-- When `maximizerCompare` returns `.gt`, every maximizer `λ*` of `Φ` satisfies `r < λ*`. -/
theorem maximizerCompare_gt [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) (b r : ℝ) (hgt : maximizerCompare F f c b r = .gt)
    {lam : ℝ} (hmax : IsLagrangianMaximizer F f c b lam) :
    r < lam := by
  classical
  unfold maximizerCompare at hgt
  split_ifs at hgt with hr0 hall hlt
  · exact lt_of_lt_of_le hr0 hmax.nonneg
  · have hr_nonneg : 0 ≤ r := not_lt.mp hr0
    obtain ⟨δ, hδ_pos, hPhi_lt⟩ := exists_pos_lagrangianRelaxation_add_gt hF f c b r hall
    by_contra hle
    have hlam_le : lam ≤ r := not_lt.mp hle
    have hPhi_max : lagrangianRelaxation F f c b (r + δ) ≤ lagrangianRelaxation F f c b lam :=
      hmax.le_of_nonneg (r + δ) (by linarith)
    rcases eq_or_lt_of_le hlam_le with rfl | hlam_lt
    · linarith
    · have hconc := concaveOn_lagrangianRelaxation hF f c b
      set d : ℝ := (r + δ) - lam
      have hd_pos : 0 < d := by linarith
      set t : ℝ := (r - lam) / d
      have ht_pos : 0 < t := div_pos (by linarith) hd_pos
      have h1mt_pos : 0 < 1 - t := by
        have : t < 1 := (div_lt_one hd_pos).mpr (by linarith)
        linarith
      have hcomb : (1 - t) • lam + t • (r + δ) = r := by
        simp only [smul_eq_mul]
        have hstep : (1 - t) * lam + t * (r + δ) = lam + t * d := by
          simp only [d]; ring
        rw [hstep, show t * d = r - lam from div_mul_cancel₀ (r - lam) hd_pos.ne']
        ring
      have hineq := hconc.2 (Set.mem_univ lam) (Set.mem_univ (r + δ))
        h1mt_pos.le ht_pos.le (by ring)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
      have hPhi_r_lt_lam : lagrangianRelaxation F f c b r < lagrangianRelaxation F f c b lam :=
        lt_of_lt_of_le hPhi_lt hPhi_max
      nlinarith

/-- When `maximizerCompare` returns `.lt`, every maximizer `λ*` of `Φ` satisfies `λ* < r`. -/
theorem maximizerCompare_lt [DecidableEq E] {F : Finset (Finset E)} (hF : F.Nonempty)
    (f c : Finset E → ℝ) (b r : ℝ) (hlt : maximizerCompare F f c b r = .lt)
    {lam : ℝ} (hmax : IsLagrangianMaximizer F f c b lam) :
    lam < r := by
  classical
  unfold maximizerCompare at hlt
  split_ifs at hlt with hr0 hall hlt'
  obtain ⟨hr_pos, hall_lt⟩ := hlt'
  obtain ⟨δ, hδ_pos, hδ_le, hPhi_lt⟩ :=
    exists_pos_lagrangianRelaxation_sub_gt hF f c b r hr_pos hall_lt
  by_contra hge
  have hr_le : r ≤ lam := not_lt.mp hge
  have hPhi_max : lagrangianRelaxation F f c b (r - δ) ≤ lagrangianRelaxation F f c b lam :=
    hmax.le_of_nonneg (r - δ) (by linarith)
  rcases eq_or_lt_of_le hr_le with rfl | hr_lt
  · linarith
  · have hconc := concaveOn_lagrangianRelaxation hF f c b
    set d : ℝ := lam - (r - δ)
    have hd_pos : 0 < d := by linarith
    set t : ℝ := δ / d
    have ht_pos : 0 < t := div_pos hδ_pos hd_pos
    have h1mt_pos : 0 < 1 - t := by
      have : t < 1 := (div_lt_one hd_pos).mpr (by linarith)
      linarith
    have hcomb : (1 - t) • (r - δ) + t • lam = r := by
      simp only [smul_eq_mul]
      have hstep : (1 - t) * (r - δ) + t * lam = (r - δ) + t * d := by
        simp only [d]; ring
      rw [hstep, show t * d = δ from div_mul_cancel₀ δ hd_pos.ne']
      ring
    have hineq := hconc.2 (Set.mem_univ (r - δ)) (Set.mem_univ lam)
      h1mt_pos.le ht_pos.le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
    have hPhi_r_lt_lam : lagrangianRelaxation F f c b r < lagrangianRelaxation F f c b lam :=
      lt_of_lt_of_le hPhi_lt hPhi_max
    nlinarith

end Papers.arxiv_2604_23334
