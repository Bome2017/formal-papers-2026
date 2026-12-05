module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod Ivanov Ivanov, "Optimality
   conditions via exact penalty functions", arXiv:2602.17795, https://arxiv.org/abs/2602.17795v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17795.ExactPenalty

import Mathlib.Data.Fintype.Card

/-!
# Fritz John Optimality Conditions for Local and Isolated Local Minimizers

Formalization of Sections 3 and 4 of Vsevolod Ivanov Ivanov,
*Optimality conditions via exact penalty functions* (`arXiv:2602.17795`):

1. **Theorem 3.1 (`fritzJohn_necessary_of_isLocalMinimizer`, Section 3)**: Fritz John necessary
   optimality condition in terms of the lower Hadamard derivative of the objective and the
   Hadamard directional derivatives of active inequality constraints at a local minimizer $\bar x$.
2. **Theorem 4.1 (`isIsolatedLocalMinimizer_of_strictFritzJohn_penalty`,
   `isIsolatedLocalMinimizer_of_strictFritzJohn`, Section 4)**: Strict Fritz John sufficient
   optimality conditions guaranteeing that $\bar x$ is an isolated local minimizer, proved first
   for the exact-penalty objective $F(\cdot, \gamma)$ and deduced for the original objective $f$.
3. **Lemma 4.1 (`\label{lema1}`, `ereal_strict_separation_iff`, Section 4)**: Extended-real
   strict separation lemma with $0 \cdot (-\infty) = 0$.
4. **Theorem 4.3 (`strictFritzJohn_necessary_of_isIsolatedLocalMinimizer`, Section 4)**: Strict
   Fritz John necessary optimality condition at an isolated local minimizer under Hadamard
   differentiability of $f, g, h$, the generalized Abadie constraint qualification
   $T(G, \bar x) = C(\bar x)$, and the exact-penalty hypotheses of Theorem 4.2.

Concrete intended-domain joint-satisfiability witnesses and formal counterexample disproofs live
in `Papers.arxiv_2602_17795.Witnesses`.

## Main declarations

- `Papers.arxiv_2602_17795.fritzJohn_necessary_of_isLocalMinimizer` and
  `Papers.arxiv_2602_17795.fritzJohn_necessary_of_isLocalMinimizer_penalty` (Theorem 3.1).
- `Papers.arxiv_2602_17795.isIsolatedLocalMinimizer_of_strictFritzJohn_penalty` (Theorem 4.1,
  penalty-objective formulation).
- `Papers.arxiv_2602_17795.isIsolatedLocalMinimizer_of_strictFritzJohn` (Theorem 4.1,
  objective-derivative formulation).
- `Papers.arxiv_2602_17795.isIsolatedLocalMinimizer_of_uniformStrictFritzJohn_penalty` and
  `Papers.arxiv_2602_17795.isIsolatedLocalMinimizer_of_uniformStrictFritzJohn` (Theorem 4.1,
  uniform-multiplier formulations).
- `Papers.arxiv_2602_17795.ereal_strict_separation_iff` (Lemma 4.1).
- `Papers.arxiv_2602_17795.strictFritzJohn_necessary_of_isIsolatedLocalMinimizer` and
  `Papers.arxiv_2602_17795.strictFritzJohn_necessary_of_isIsolatedLocalMinimizer_penalty`
  (Theorem 4.3).

## Source correspondence

Anchored to `PENALTY_NEW.tex`:
- Section 3, Theorem 3.1 (lines 393–476): `fritzJohn_necessary_of_isLocalMinimizer` and
  `fritzJohn_necessary_of_isLocalMinimizer_penalty`.
- Section 4, Theorem 4.1 (lines 492–552): `isIsolatedLocalMinimizer_of_strictFritzJohn_penalty`,
  `isIsolatedLocalMinimizer_of_strictFritzJohn`,
  `isIsolatedLocalMinimizer_of_uniformStrictFritzJohn_penalty`, and
  `isIsolatedLocalMinimizer_of_uniformStrictFritzJohn`.
- Section 4, Lemma 4.1 (`\label{lema1}`, lines 597–640): `ereal_strict_separation_iff`.
- Section 4, Theorem 4.3 (lines 653–698): `strictFritzJohn_necessary_of_isIsolatedLocalMinimizer`
  and `strictFritzJohn_necessary_of_isIsolatedLocalMinimizer_penalty`.

## Formalization notes

See `Papers/arxiv_2602_17795/README.md` (`## Formalization Notes`) for the nonnegativity
hypothesis $\lambda_i \ge 0$ in Theorem 4.1, the nonzero-direction restriction $u \ne 0$ in
Theorems 4.1 and 4.3, and the explicit inclusion of the standing exact-penalty hypotheses from
Theorem 4.2 in Theorem 4.3.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2602_17795

private lemma mem_posTangentConeAt_iff_exists_seq_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x u : E} :
    u ∈ posTangentConeAt S x ↔
      ∃ (t : ℕ → ℝ) (w : ℕ → E), (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto w atTop (𝓝 u) ∧ ∀ n, x + t n • w n ∈ S := by
  constructor
  · intro hu
    have : (hadamardWithinFilter S x u).NeBot := neBot_hadamardWithinFilter_iff.mpr hu
    have h0 : lowerHadamardDeriv (fun _ : E ↦ (0 : ℝ)) S x u < ⊤ := by
      rw [lowerHadamardDeriv_def]
      have hq : hadamardQuotient (fun _ : E ↦ (0 : ℝ)) x = fun _ ↦ (0 : EReal) := by
        ext p
        simp [hadamardQuotient_apply]
      rw [hq, (tendsto_const_nhds (x := (0 : EReal))).liminf_eq]
      exact EReal.zero_lt_top
    obtain ⟨t, w, ht_pos, ht0, hw, hS, _⟩ := exists_seq_tendsto_of_lowerHadamardDeriv_lt h0
    exact ⟨t, w, ht_pos, ht0, hw, hS⟩
  · rintro ⟨t, w, ht_pos, ht0, hw, hS⟩
    have hle := lowerHadamardDeriv_le_of_tendsto (fun _ : E ↦ (0 : ℝ)) ht_pos ht0 hw
      (Eventually.of_forall hS) (L := 0) (by simp)
    exact mem_posTangentConeAt_of_lowerHadamardDeriv_lt_top (hle.trans_lt EReal.zero_lt_top)

private lemma isClosed_ineqSet_of_continuousOn {l m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin l))} {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ}
    (hX : IsClosed X) (hg : ∀ i : Fin m, ContinuousOn (g i) X) : IsClosed (ineqSet X g) := by
  have heq : ineqSet X g = X ∩ ⋂ i : Fin m, (X ∩ {x | g i x ≤ 0}) := by
    ext x
    simp only [mem_ineqSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨hxX, hgi⟩
      exact ⟨hxX, fun i ↦ ⟨hxX, hgi i⟩⟩
    · rintro ⟨hxX, hgi⟩
      exact ⟨hxX, fun i ↦ (hgi i).2⟩
  rw [heq]
  refine hX.inter (isClosed_iInter fun i ↦ ?_)
  exact (hg i).preimage_isClosed_of_isClosed hX isClosed_Iic

/-! ### 1. Necessary Optimality Condition for a Local Minimum (Section 3) -/

/-- **Theorem 3.1** (Section 3, lines 393–416 of `arXiv:2602.17795`): Necessary Fritz John
optimality condition at a local minimizer $\bar x$ of `(P)` under the exact-penalty constraint
qualification. -/
theorem fritzJohn_necessary_of_isLocalMinimizer {l m q : ℕ}
    {f : EuclideanSpace ℝ (Fin l) → ℝ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} (hX : IsClosed X)
    (hmin : IsLocalMinimizer f X g h xBar) {δ : ℝ} (hδ : 0 < δ) {L : NNReal}
    (hfLip : LipschitzOnWith L f (normBall xBar δ ∩ X))
    (hh : ∀ j : Fin q, HadamardDifferentiableOn (h j) X)
    (hg_active : ∀ i ∈ activeSet g xBar,
      HadamardDifferentiableOn (g i) X ∧ LowerSemicontinuous (g i))
    (hg_inactive : ∀ i ∉ activeSet g xBar, Continuous (g i))
    (hcq : SatisfiesPenaltyCQ X g h xBar δ)
    (u : EuclideanSpace ℝ (Fin l)) :
    ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
      0 ≤ lam0 ∧
      (∀ i : activeSet g xBar, 0 ≤ lam i) ∧
      (lam0 ≠ 0 ∨ ∃ i : activeSet g xBar, lam i ≠ 0) ∧
      (lowerHadamardDeriv f X xBar u = ⊥ → lam0 = 0) ∧
      (∀ i : activeSet g xBar, hadamardDeriv (g i.1) X xBar u = ⊥ → lam i = 0) ∧
      0 ≤ erealScalarMul lam0 (lowerHadamardDeriv f X xBar u) +
        ∑ i : activeSet g xBar, erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u) := by
  have hg_lsc : ∀ i : Fin m, LowerSemicontinuous (g i) := by
    intro i
    by_cases hi : i ∈ activeSet g xBar
    · exact (hg_active i hi).2
    · exact (hg_inactive i hi).lowerSemicontinuous
  obtain ⟨s, hs⟩ := exists_int_isLocalMinOn_penaltyObj hX hmin hδ hfLip hg_lsc hh hcq
  let γ : ℝ := (s : ℝ) + 1
  have hF_min : IsLocalMinOn (fun x ↦ penaltyObj f h xBar x γ) (ineqSet X g) xBar :=
    hs γ (by simp [γ])
  have hxBar_mem := mem_feasibleSet_iff.mp hmin.1
  have h_incompat : ¬ (lowerHadamardDeriv f X xBar u < 0 ∧
      ∀ i : activeSet g xBar, hadamardDeriv (g i.1) X xBar u < 0) := by
    rintro ⟨hf_lt, hg_lt⟩
    have hu_tanX : u ∈ posTangentConeAt X xBar :=
      mem_posTangentConeAt_of_lowerHadamardDeriv_lt_top (hf_lt.trans EReal.zero_lt_top)
    have hF_lt : lowerHadamardDeriv (fun x ↦ penaltyObj f h xBar x γ) X xBar u < 0 := by
      rwa [lowerHadamardDeriv_penaltyObj_eq f hxBar_mem.1 hh hxBar_mem.2.2 γ u]
    obtain ⟨t, w, ht_pos, ht0, hw, hX_seq, hF_seq⟩ :=
      exists_seq_tendsto_of_lowerHadamardDeriv_lt hF_lt
    have hex_dg : ∀ i : activeSet g xBar,
        ∃ d : ℝ, HasHadamardDerivWithinAt (g i.1) X xBar u d ∧ d < 0 := by
      intro i
      obtain ⟨d, hd⟩ := (hg_active i.1 i.2).1 xBar hxBar_mem.1 u hu_tanX
      have hd_lt : d < 0 := by
        have hlt := hg_lt i
        rw [hd.hadamardDeriv_eq hu_tanX, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
        exact hlt
      exact ⟨d, hd, hd_lt⟩
    choose dg hdg_deriv hdg_neg using hex_dg
    have hact_ev : ∀ᶠ n in atTop, ∀ i : activeSet g xBar, g i.1 (xBar + t n • w n) ≤ 0 := by
      rw [eventually_all]
      intro i
      have hq_lim := (hdg_deriv i).tendsto_seq ht_pos ht0 hw (Eventually.of_forall hX_seq)
      have hev : ∀ᶠ n in atTop,
          (t n)⁻¹ * (g i.1 (xBar + t n • w n) - g i.1 xBar) < 0 :=
        (tendsto_order.mp hq_lim).2 0 (hdg_neg i)
      filter_upwards [hev] with n hn
      have hgi0 : g i.1 xBar = 0 := mem_activeSet_iff.mp i.2
      have hmul := mul_lt_mul_of_pos_left hn (ht_pos n)
      rw [← mul_assoc, mul_inv_cancel₀ (ht_pos n).ne', one_mul, mul_zero, hgi0, sub_zero] at hmul
      exact hmul.le
    have hstep_lim : Tendsto (fun n ↦ xBar + t n • w n) atTop (𝓝 xBar) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht0.smul hw)
    have hinact_ev : ∀ᶠ n in atTop, ∀ i : Fin m, i ∉ activeSet g xBar →
        g i (xBar + t n • w n) ≤ 0 := by
      rw [eventually_all]
      intro i
      by_cases hi : i ∈ activeSet g xBar
      · exact Eventually.of_forall fun _ hnot ↦ absurd hi hnot
      · have hlt0 : g i xBar < 0 :=
          lt_of_le_of_ne (hxBar_mem.2.1 i) (by simpa [mem_activeSet_iff] using hi)
        have hcont : Tendsto (fun n ↦ g i (xBar + t n • w n)) atTop (𝓝 (g i xBar)) :=
          ((hg_inactive i hi).tendsto xBar).comp hstep_lim
        exact ((tendsto_order.mp hcont).2 0 hlt0).mono fun _ h _ ↦ h.le
    have hG_ev : ∀ᶠ n in atTop, xBar + t n • w n ∈ ineqSet X g := by
      filter_upwards [hact_ev, hinact_ev] with n hact hinact
      refine ⟨hX_seq n, fun i ↦ ?_⟩
      by_cases hi : i ∈ activeSet g xBar
      · exact hact ⟨i, hi⟩
      · exact hinact i hi
    obtain ⟨δ_min, hδ_min, hmin_ball⟩ := isLocalMinOn_iff_ball.mp hF_min
    have hball_ev : ∀ᶠ n in atTop, dist (xBar + t n • w n) xBar < δ_min := by
      rw [Filter.eventually_atTop]
      exact Metric.tendsto_atTop.mp hstep_lim δ_min hδ_min
    obtain ⟨n, hnG, hndist⟩ := (hG_ev.and hball_ev).exists
    have hF_le : penaltyObj f h xBar xBar γ ≤ penaltyObj f h xBar (xBar + t n • w n) γ :=
      hmin_ball (xBar + t n • w n) hnG hndist
    have hF_lt_n := EReal.coe_lt_coe_iff.mp (hF_seq n)
    have hmul := mul_lt_mul_of_pos_left hF_lt_n (ht_pos n)
    rw [← mul_assoc, mul_inv_cancel₀ (ht_pos n).ne', one_mul, mul_zero] at hmul
    linarith
  by_cases hf0 : 0 ≤ lowerHadamardDeriv f X xBar u
  · refine ⟨1, fun _ ↦ 0, zero_le_one, fun _ ↦ le_rfl, Or.inl one_ne_zero, ?_, fun _ _ ↦ rfl, ?_⟩
    · intro hbot
      rw [hbot] at hf0
      exact False.elim (not_lt_of_ge hf0 EReal.bot_lt_zero)
    · simp only [erealScalarMul_zero_left, Finset.sum_const_zero, add_zero]
      exact erealScalarMul_nonneg_of_nonneg zero_le_one hf0
  · push Not at hf0
    have hex_i : ∃ i : activeSet g xBar, 0 ≤ hadamardDeriv (g i.1) X xBar u := by
      by_contra! hall
      exact h_incompat ⟨hf0, hall⟩
    obtain ⟨i₀, hi₀⟩ := hex_i
    classical
    refine ⟨0, fun i ↦ if i = i₀ then 1 else 0, le_rfl, ?_, Or.inr ⟨i₀, by simp⟩,
      fun _ ↦ rfl, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs <;> norm_num
    · intro i hbot
      by_cases hi : i = i₀
      · subst hi
        rw [hbot] at hi₀
        exact False.elim (not_lt_of_ge hi₀ EReal.bot_lt_zero)
      · simp [hi]
    · simp only [erealScalarMul_zero_left, zero_add]
      rw [Fintype.sum_eq_single i₀ (fun i hne ↦ by simp [hne])]
      simp only [↓reduceIte]
      exact erealScalarMul_nonneg_of_nonneg zero_le_one hi₀

/-- **Theorem 3.1** (Section 3, equation (9), lines 393–416 of `arXiv:2602.17795v1`,
penalty-objective form): necessary Fritz John optimality condition expressed directly in terms
of the exact penalty function $F(\cdot, \gamma)$ for any $\gamma \in \mathbb{R}$. -/
theorem fritzJohn_necessary_of_isLocalMinimizer_penalty {l m q : ℕ}
    {f : EuclideanSpace ℝ (Fin l) → ℝ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} (hX : IsClosed X)
    (hmin : IsLocalMinimizer f X g h xBar) {δ : ℝ} (hδ : 0 < δ) {L : NNReal}
    (hfLip : LipschitzOnWith L f (normBall xBar δ ∩ X))
    (hh : ∀ j : Fin q, HadamardDifferentiableOn (h j) X)
    (hg_active : ∀ i ∈ activeSet g xBar,
      HadamardDifferentiableOn (g i) X ∧ LowerSemicontinuous (g i))
    (hg_inactive : ∀ i ∉ activeSet g xBar, Continuous (g i))
    (hcq : SatisfiesPenaltyCQ X g h xBar δ)
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin l)) :
    ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
      0 ≤ lam0 ∧
      (∀ i : activeSet g xBar, 0 ≤ lam i) ∧
      (lam0 ≠ 0 ∨ ∃ i : activeSet g xBar, lam i ≠ 0) ∧
      (lowerHadamardDeriv (fun x ↦ penaltyObj f h xBar x γ) X xBar u = ⊥ → lam0 = 0) ∧
      (∀ i : activeSet g xBar, hadamardDeriv (g i.1) X xBar u = ⊥ → lam i = 0) ∧
      0 ≤ erealScalarMul lam0
          (lowerHadamardDeriv (fun x ↦ penaltyObj f h xBar x γ) X xBar u) +
        ∑ i : activeSet g xBar, erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u) := by
  have hxBar_mem := mem_feasibleSet_iff.mp hmin.1
  rw [lowerHadamardDeriv_penaltyObj_eq f hxBar_mem.1 hh hxBar_mem.2.2 γ u]
  exact fritzJohn_necessary_of_isLocalMinimizer hX hmin hδ hfLip hh hg_active hg_inactive hcq u

/-! ### 2. Strict Optimality Conditions and Extended-Real Separation (Section 4) -/

private lemma erealScalarMul_mono_of_nonneg {c : ℝ} (hc : 0 ≤ c) {z₁ z₂ : EReal}
    (hz : z₁ ≤ z₂) : erealScalarMul c z₁ ≤ erealScalarMul c z₂ := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · induction z₁ with
    | bot => simp [erealScalarMul_bot_of_pos hpos]
    | top =>
      rw [top_le_iff] at hz
      subst hz
      rfl
    | coe r₁ =>
      induction z₂ with
      | bot => exact False.elim (not_lt_of_ge hz (EReal.bot_lt_coe r₁))
      | top => simp [erealScalarMul_top_of_pos hpos]
      | coe r₂ =>
        rw [erealScalarMul_coe, erealScalarMul_coe, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hz) hpos.le

private lemma lowerHadamardDeriv_le_of_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {φ₁ φ₂ : E → ℝ} {S : Set E} {x u : E}
    (hx : φ₁ x = φ₂ x) (hφ : ∀ y ∈ S, φ₁ y ≤ φ₂ y) :
    lowerHadamardDeriv φ₁ S x u ≤ lowerHadamardDeriv φ₂ S x u := by
  rw [lowerHadamardDeriv_def, lowerHadamardDeriv_def]
  refine liminf_le_liminf ?_
  have hpos : ∀ᶠ p : ℝ × E in hadamardWithinFilter S x u, 0 < p.1 :=
    (tendsto_fst.eventually (eventually_nhdsWithin_of_forall fun _ ht ↦ ht)).filter_mono
      inf_le_left
  have hmemS : ∀ᶠ p : ℝ × E in hadamardWithinFilter S x u, x + p.1 • p.2 ∈ S :=
    Filter.Eventually.filter_mono inf_le_right (mem_principal_self _)
  filter_upwards [hpos, hmemS] with p hp1 hpS
  simp only [hadamardQuotient_apply, EReal.coe_le_coe_iff]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hp1.le)
  rw [hx]
  exact sub_le_sub_right (hφ (x + p.1 • p.2) hpS) (φ₂ x)

/-- **Theorem 4.1** (Section 4, lines 492–552 of `arXiv:2602.17795`, penalty-objective form):
sufficient condition for $\bar x$ to be an isolated local minimizer of `(P)` via strict Fritz
John multipliers $(\lambda_0, \lambda) \ge 0$ in every nonzero direction $u \ne 0$ using the
lower Hadamard derivative of $F(\cdot, \gamma)$ at $\bar x$. -/
theorem isIsolatedLocalMinimizer_of_strictFritzJohn_penalty {l m q : ℕ}
    {f : EuclideanSpace ℝ (Fin l) → ℝ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} {γ : ℝ}
    (hxBar : xBar ∈ feasibleSet X g h)
    (hg_active : ∀ i ∈ activeSet g xBar, ∀ u ∈ posTangentConeAt X xBar,
      HadamardDifferentiableWithinAt (g i) X xBar u)
    (hstrict : ∀ u : EuclideanSpace ℝ (Fin l), u ≠ 0 →
      ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
        0 ≤ lam0 ∧
        (∀ i : activeSet g xBar, 0 ≤ lam i) ∧
        0 < erealScalarMul lam0
            (lowerHadamardDeriv (fun x ↦ penaltyObj f h xBar x γ) X xBar u) +
          ∑ i : activeSet g xBar, erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u)) :
    IsIsolatedLocalMinimizer f X g h xBar := by
  have hxBar_mem := mem_feasibleSet_iff.mp hxBar
  have hstep1 : ∃ A : ℝ, 0 < A ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ ineqSet X g ∩ normBall xBar δ,
        penaltyObj f h xBar xBar γ + A * ‖x - xBar‖ ≤ penaltyObj f h xBar x γ := by
    by_contra! hcontra
    have hex : ∀ k : ℕ, ∃ x ∈ ineqSet X g ∩ normBall xBar (1 / ((k : ℝ) + 1)),
        penaltyObj f h xBar x γ <
          penaltyObj f h xBar xBar γ + (1 / ((k : ℝ) + 1)) * ‖x - xBar‖ :=
      fun k ↦ hcontra (1 / ((k : ℝ) + 1)) (by positivity) (1 / ((k : ℝ) + 1)) (by positivity)
    choose x hx_mem hx_lt using hex
    have hx_ne : ∀ k : ℕ, x k ≠ xBar := by
      intro k heq
      have hlt := hx_lt k
      rw [heq, sub_self, norm_zero, mul_zero, add_zero] at hlt
      exact lt_irrefl _ hlt
    let t : ℕ → ℝ := fun k ↦ ‖x k - xBar‖
    let w : ℕ → EuclideanSpace ℝ (Fin l) := fun k ↦ (t k)⁻¹ • (x k - xBar)
    have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hx_ne k))
    have ht0 : Tendsto t atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ (ht_pos k).le) ?_
      intro k
      exact mem_normBall_iff.mp (hx_mem k).2
    have hw_sphere : ∀ k : ℕ, w k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin l)) 1 := by
      intro k
      rw [mem_sphere_zero_iff_norm]
      simp only [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
      dsimp only [t]
      exact inv_mul_cancel₀ (ht_pos k).ne'
    obtain ⟨u, hu_sphere, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin l)) 1).tendsto_subseq hw_sphere
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sphere
    have hu_ne : u ≠ 0 := by
      intro heq
      rw [heq, norm_zero] at hu_norm
      norm_num at hu_norm
    have hstep_eq : ∀ m : ℕ, xBar + t (φ m) • w (φ m) = x (φ m) := by
      intro m
      simp only [w, smul_smul, mul_inv_cancel₀ (ht_pos (φ m)).ne', one_smul, add_sub_cancel]
    have hX_sub : ∀ m : ℕ, xBar + t (φ m) • w (φ m) ∈ X := fun m ↦ by
      rw [hstep_eq m]
      exact (hx_mem (φ m)).1.1
    have hu_tanX : u ∈ posTangentConeAt X xBar :=
      mem_posTangentConeAt_iff_exists_seq_pos.mpr
        ⟨fun m ↦ t (φ m), fun m ↦ w (φ m), fun m ↦ ht_pos (φ m),
          ht0.comp hφ_mono.tendsto_atTop, hφ_lim, hX_sub⟩
    have hF_deriv_le :
        lowerHadamardDeriv (fun z ↦ penaltyObj f h xBar z γ) X xBar u ≤ 0 := by
      have hquot_le : ∀ m : ℕ,
          (((t (φ m))⁻¹ *
              (penaltyObj f h xBar (xBar + t (φ m) • w (φ m)) γ -
                penaltyObj f h xBar xBar γ) : ℝ) : EReal) ≤
            ((1 / ((φ m : ℝ) + 1) : ℝ) : EReal) := by
        intro m
        rw [EReal.coe_le_coe_iff, hstep_eq m]
        have hlt_m := hx_lt (φ m)
        have hdiff : penaltyObj f h xBar (x (φ m)) γ - penaltyObj f h xBar xBar γ ≤
            (1 / ((φ m : ℝ) + 1)) * t (φ m) := by
          dsimp only [t]
          linarith
        calc
          (t (φ m))⁻¹ * (penaltyObj f h xBar (x (φ m)) γ - penaltyObj f h xBar xBar γ)
            ≤ (t (φ m))⁻¹ * ((1 / ((φ m : ℝ) + 1)) * t (φ m)) :=
              mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (ht_pos (φ m)).le)
          _ = 1 / ((φ m : ℝ) + 1) := by
              rw [mul_left_comm, inv_mul_cancel₀ (ht_pos (φ m)).ne', mul_one]
      have hlim_rhs : Tendsto (fun m : ℕ ↦ ((1 / ((φ m : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 0) :=
        EReal.tendsto_coe.mpr
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      have hlim_le : liminf (fun m ↦ (((t (φ m))⁻¹ *
          (penaltyObj f h xBar (xBar + t (φ m) • w (φ m)) γ -
            penaltyObj f h xBar xBar γ) : ℝ) : EReal)) atTop ≤ 0 := by
        rw [← hlim_rhs.liminf_eq]
        exact liminf_le_liminf (Eventually.of_forall hquot_le)
      exact (lowerHadamardDeriv_le_liminf_of_tendsto (fun z ↦ penaltyObj f h xBar z γ)
        (fun m ↦ ht_pos (φ m)) (ht0.comp hφ_mono.tendsto_atTop) hφ_lim
        (Eventually.of_forall hX_sub)).trans hlim_le
    have hg_deriv_le : ∀ i : activeSet g xBar, hadamardDeriv (g i.1) X xBar u ≤ 0 := by
      intro i
      obtain ⟨di, hdi⟩ := hg_active i.1 i.2 u hu_tanX
      rw [hdi.hadamardDeriv_eq hu_tanX, ← hdi.lowerHadamardDeriv_eq hu_tanX]
      have hquot_le : ∀ m : ℕ,
          (((t (φ m))⁻¹ * (g i.1 (xBar + t (φ m) • w (φ m)) - g i.1 xBar) : ℝ) : EReal) ≤ 0 := by
        intro m
        rw [EReal.coe_nonpos, hstep_eq m]
        have hgi0 : g i.1 xBar = 0 := mem_activeSet_iff.mp i.2
        have hgi_le : g i.1 (x (φ m)) ≤ 0 := (hx_mem (φ m)).1.2 i.1
        rw [hgi0, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (ht_pos (φ m)).le) hgi_le
      have hlim_le : liminf (fun m ↦ (((t (φ m))⁻¹ *
          (g i.1 (xBar + t (φ m) • w (φ m)) - g i.1 xBar) : ℝ) : EReal)) atTop ≤ 0 :=
        liminf_le_of_frequently_le (Eventually.of_forall hquot_le).frequently
          ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩
      exact (lowerHadamardDeriv_le_liminf_of_tendsto (g i.1) (fun m ↦ ht_pos (φ m))
        (ht0.comp hφ_mono.tendsto_atTop) hφ_lim (Eventually.of_forall hX_sub)).trans hlim_le
    obtain ⟨lam0, lam, hlam0, hlam, hpos⟩ := hstrict u hu_ne
    have hterm0 : erealScalarMul lam0
        (lowerHadamardDeriv (fun z ↦ penaltyObj f h xBar z γ) X xBar u) ≤ 0 :=
      erealScalarMul_nonpos_of_nonneg_of_nonpos hlam0 hF_deriv_le
    have hsum_le :
        (∑ i : activeSet g xBar, erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u)) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦
        erealScalarMul_nonpos_of_nonneg_of_nonpos (hlam i) (hg_deriv_le i)
    have htot_le :
        erealScalarMul lam0 (lowerHadamardDeriv (fun z ↦ penaltyObj f h xBar z γ) X xBar u) +
          ∑ i : activeSet g xBar, erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u) ≤ 0 :=
      add_nonpos hterm0 hsum_le
    exact not_lt_of_ge htot_le hpos
  obtain ⟨A, hA, δ, hδ, hbound⟩ := hstep1
  refine ⟨hxBar, A / 2, half_pos hA, min δ A, lt_min hδ hA, fun x ⟨hxS, hxB⟩ ↦ ?_⟩
  have hxB_δ : x ∈ normBall xBar δ :=
    mem_normBall_iff.mpr ((mem_normBall_iff.mp hxB).trans (min_le_left _ _))
  have hx_norm_le_A : ‖x - xBar‖ ≤ A :=
    (mem_normBall_iff.mp hxB).trans (min_le_right _ _)
  have hF_le := hbound x ⟨feasibleSet_subset_ineqSet X g h hxS, hxB_δ⟩
  have hh_zero : eqPenalty h x = 0 := hxS.2
  have hF0 : penaltyObj f h xBar xBar γ = f xBar :=
    penaltyObj_self_of_forall_eq_zero f hxBar_mem.2.2 γ
  rw [hF0] at hF_le
  simp only [penaltyObj_apply, hh_zero, mul_zero, add_zero] at hF_le
  have hquad_le : (1 / 2 : ℝ) * ‖x - xBar‖ ^ 2 ≤ (A / 2) * ‖x - xBar‖ := by
    nlinarith [norm_nonneg (x - xBar)]
  linarith

/-- **Theorem 4.1** (Section 4, lines 492–552 of `arXiv:2602.17795`): sufficient condition for
$\bar x$ to be an isolated local minimizer of `(P)` via strict Fritz John multipliers
$(\lambda_0, \lambda) \ge 0$ in every nonzero direction $u \ne 0$. -/
theorem isIsolatedLocalMinimizer_of_strictFritzJohn {l m q : ℕ}
    {f : EuclideanSpace ℝ (Fin l) → ℝ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} (hxBar : xBar ∈ feasibleSet X g h)
    (hg_active : ∀ i ∈ activeSet g xBar, ∀ u ∈ posTangentConeAt X xBar,
      HadamardDifferentiableWithinAt (g i) X xBar u)
    (hstrict : ∀ u : EuclideanSpace ℝ (Fin l), u ≠ 0 →
      ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
        0 ≤ lam0 ∧
        (∀ i : activeSet g xBar, 0 ≤ lam i) ∧
        0 < erealScalarMul lam0 (lowerHadamardDeriv f X xBar u) +
          ∑ i : activeSet g xBar, erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u)) :
    IsIsolatedLocalMinimizer f X g h xBar := by
  refine isIsolatedLocalMinimizer_of_strictFritzJohn_penalty (γ := 1) hxBar hg_active ?_
  intro u hu
  obtain ⟨lam0, lam, hlam0, hlam, hpos⟩ := hstrict u hu
  refine ⟨lam0, lam, hlam0, hlam, ?_⟩
  have hxBar_mem := mem_feasibleSet_iff.mp hxBar
  have hF0 : f xBar = penaltyObj f h xBar xBar 1 :=
    (penaltyObj_self_of_forall_eq_zero f hxBar_mem.2.2 1).symm
  have hf_le_F : ∀ y ∈ X, f y ≤ penaltyObj f h xBar y 1 := by
    intro y _
    have hh_nn := eqPenalty_nonneg h y
    have hnorm_nn : 0 ≤ (1 / 2 : ℝ) * ‖y - xBar‖ ^ 2 := by positivity
    simp only [penaltyObj_apply]
    linarith
  have hderiv_le :
      lowerHadamardDeriv f X xBar u ≤
        lowerHadamardDeriv (fun x ↦ penaltyObj f h xBar x 1) X xBar u :=
    lowerHadamardDeriv_le_of_le hF0 hf_le_F
  have hmul_le :
      erealScalarMul lam0 (lowerHadamardDeriv f X xBar u) ≤
        erealScalarMul lam0 (lowerHadamardDeriv (fun x ↦ penaltyObj f h xBar x 1) X xBar u) :=
    erealScalarMul_mono_of_nonneg hlam0 hderiv_le
  exact lt_of_lt_of_le hpos (add_le_add_left hmul_le _)

/-- **Theorem 4.1** (Section 4, lines 492–552 of `arXiv:2602.17795`, uniform-multiplier
penalty-objective form): sufficient condition for $\bar x$ to be an isolated local minimizer of
`(P)` when a single multiplier vector $(\lambda_0, \lambda) \ge 0$ satisfies the strict Fritz
John inequality for all nonzero directions $u \ne 0$. -/
theorem isIsolatedLocalMinimizer_of_uniformStrictFritzJohn_penalty {l m q : ℕ}
    {f : EuclideanSpace ℝ (Fin l) → ℝ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} {γ : ℝ}
    (hxBar : xBar ∈ feasibleSet X g h)
    (hg_active : ∀ i ∈ activeSet g xBar, ∀ u ∈ posTangentConeAt X xBar,
      HadamardDifferentiableWithinAt (g i) X xBar u)
    (hstrict : ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
      0 ≤ lam0 ∧
      (∀ i : activeSet g xBar, 0 ≤ lam i) ∧
      ∀ u : EuclideanSpace ℝ (Fin l), u ≠ 0 →
        0 < erealScalarMul lam0
            (lowerHadamardDeriv (fun x ↦ penaltyObj f h xBar x γ) X xBar u) +
          ∑ i : activeSet g xBar, erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u)) :
    IsIsolatedLocalMinimizer f X g h xBar := by
  obtain ⟨lam0, lam, hlam0, hlam, hu⟩ := hstrict
  exact isIsolatedLocalMinimizer_of_strictFritzJohn_penalty hxBar hg_active
    fun u hne ↦ ⟨lam0, lam, hlam0, hlam, hu u hne⟩

/-- **Theorem 4.1** (Section 4, lines 492–552 of `arXiv:2602.17795`, uniform-multiplier
objective-derivative form): sufficient condition for $\bar x$ to be an isolated local minimizer
of `(P)` when a single multiplier vector $(\lambda_0, \lambda) \ge 0$ satisfies the strict Fritz
John inequality for all nonzero directions $u \ne 0$. -/
theorem isIsolatedLocalMinimizer_of_uniformStrictFritzJohn {l m q : ℕ}
    {f : EuclideanSpace ℝ (Fin l) → ℝ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} (hxBar : xBar ∈ feasibleSet X g h)
    (hg_active : ∀ i ∈ activeSet g xBar, ∀ u ∈ posTangentConeAt X xBar,
      HadamardDifferentiableWithinAt (g i) X xBar u)
    (hstrict : ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
      0 ≤ lam0 ∧
      (∀ i : activeSet g xBar, 0 ≤ lam i) ∧
      ∀ u : EuclideanSpace ℝ (Fin l), u ≠ 0 →
        0 < erealScalarMul lam0 (lowerHadamardDeriv f X xBar u) +
          ∑ i : activeSet g xBar, erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u)) :
    IsIsolatedLocalMinimizer f X g h xBar := by
  obtain ⟨lam0, lam, hlam0, hlam, hu⟩ := hstrict
  exact isIsolatedLocalMinimizer_of_strictFritzJohn hxBar hg_active
    fun u hne ↦ ⟨lam0, lam, hlam0, hlam, hu u hne⟩

/-- **Lemma 4.1** (`\label{lema1}` of `arXiv:2602.17795`): Extended-real strict separation
equivalence for $(a, b) \in [-\infty, +\infty] \times [-\infty, +\infty]^p$ under the convention
$0 \cdot (-\infty) = 0$. -/
theorem ereal_strict_separation_iff {p : ℕ} (a : EReal) (b : Fin p → EReal) :
    (¬ (a ≤ 0 ∧ ∀ i : Fin p, b i ≤ 0)) ↔
      ∃ (lam : ℝ) (μ : Fin p → ℝ),
        0 ≤ lam ∧
        (∀ i : Fin p, 0 ≤ μ i) ∧
        (a = ⊥ → lam = 0) ∧
        (∀ i : Fin p, b i = ⊥ → μ i = 0) ∧
        0 < erealScalarMul lam a + ∑ i : Fin p, erealScalarMul (μ i) (b i) := by
  constructor
  · intro hnot
    by_cases ha0 : a ≤ 0
    · have hex_i : ∃ i : Fin p, 0 < b i := by
        by_contra! hall
        exact hnot ⟨ha0, hall⟩
      obtain ⟨i₀, hi₀_pos⟩ := hex_i
      classical
      refine ⟨0, fun i ↦ if i = i₀ then 1 else 0, le_rfl, ?_, fun _ ↦ rfl, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs <;> norm_num
      · intro i hbot
        by_cases hi : i = i₀
        · subst hi
          rw [hbot] at hi₀_pos
          exact False.elim (lt_irrefl _ (hi₀_pos.trans EReal.bot_lt_zero))
        · simp [hi]
      · simp only [erealScalarMul_zero_left, zero_add]
        rw [Fintype.sum_eq_single i₀ (fun i hne ↦ by simp [hne])]
        simp only [↓reduceIte]
        exact erealScalarMul_pos_of_pos_of_pos zero_lt_one hi₀_pos
    · push Not at ha0
      refine ⟨1, fun _ ↦ 0, zero_le_one, fun _ ↦ le_rfl, ?_, fun _ _ ↦ rfl, ?_⟩
      · intro hbot
        rw [hbot] at ha0
        exact False.elim (lt_irrefl _ (ha0.trans EReal.bot_lt_zero))
      · simp only [erealScalarMul_zero_left, Finset.sum_const_zero, add_zero]
        exact erealScalarMul_pos_of_pos_of_pos zero_lt_one ha0
  · rintro ⟨lam, μ, hlam, hμ, _, _, hpos⟩ ⟨ha0, hb0⟩
    have hterm_a : erealScalarMul lam a ≤ 0 :=
      erealScalarMul_nonpos_of_nonneg_of_nonpos hlam ha0
    have hsum_b : (∑ i : Fin p, erealScalarMul (μ i) (b i)) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦
        erealScalarMul_nonpos_of_nonneg_of_nonpos (hμ i) (hb0 i)
    exact not_lt_of_ge (add_nonpos hterm_a hsum_b) hpos

/-- **Theorem 4.3** (Section 4, lines 653–698 of `arXiv:2602.17795`): Strict Fritz John necessary
optimality condition at an isolated local minimizer $\bar x$ of `(P)` under Hadamard
differentiability of $f, g, h$, the generalized Abadie constraint qualification
$T(G, \bar x) = C(\bar x)$, and the exact-penalty hypotheses of Theorem 4.2. -/
theorem strictFritzJohn_necessary_of_isIsolatedLocalMinimizer {l m q : ℕ}
    {f : EuclideanSpace ℝ (Fin l) → ℝ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} (hX : IsClosed X)
    (hiso : IsIsolatedLocalMinimizer f X g h xBar) {δ : ℝ} (hδ : 0 < δ) {L : NNReal}
    (hfLip : LipschitzOnWith L f (normBall xBar δ ∩ X))
    (hf : HadamardDifferentiableOn f X)
    (hg : ∀ i : Fin m, HadamardDifferentiableOn (g i) X)
    (hh : ∀ j : Fin q, HadamardDifferentiableOn (h j) X)
    (hcq : SatisfiesPenaltyCQ X g h xBar δ)
    (habadie : SatisfiesAbadieCQ X g xBar)
    (u : EuclideanSpace ℝ (Fin l)) (hu : u ≠ 0) :
    ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
      0 ≤ lam0 ∧
      (∀ i : activeSet g xBar, 0 ≤ lam i) ∧
      (lowerHadamardDeriv f X xBar u = ⊥ → lam0 = 0) ∧
      (∀ i : activeSet g xBar, hadamardDeriv (g i.1) X xBar u = ⊥ → lam i = 0) ∧
      0 < erealScalarMul lam0 (lowerHadamardDeriv f X xBar u) +
        ∑ i : activeSet g xBar, erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u) := by
  have hg_cont : ∀ i : Fin m, ContinuousOn (g i) X := fun i ↦ (hg i).continuousOn
  have hG_closed : IsClosed (ineqSet X g) := isClosed_ineqSet_of_continuousOn hX hg_cont
  obtain ⟨s, hs⟩ :=
    exists_int_isIsolatedLocalMinOn_penaltyObj_of_isClosed_ineqSet hG_closed hiso hδ hfLip hh hcq
  let γ : ℝ := (s : ℝ) + 1
  obtain ⟨A, hA, η, hη, hF_iso⟩ := hs γ (by simp [γ])
  have hxBar_mem := mem_feasibleSet_iff.mp hiso.1
  have h_incompat : ¬ (lowerHadamardDeriv f X xBar u ≤ 0 ∧
      ∀ i : activeSet g xBar, hadamardDeriv (g i.1) X xBar u ≤ 0) := by
    rintro ⟨hf_le0, hg_le0⟩
    have hu_tanX : u ∈ posTangentConeAt X xBar :=
      mem_posTangentConeAt_of_lowerHadamardDeriv_lt_top (hf_le0.trans_lt EReal.zero_lt_top)
    have hu_lin : u ∈ linearizedCone X g xBar :=
      ⟨hu_tanX, fun i hi ↦ hg_le0 ⟨i, hi⟩⟩
    have hu_tanG : u ∈ posTangentConeAt (ineqSet X g) xBar := by
      rwa [habadie]
    obtain ⟨t, w, ht_pos, ht0, hw, hG_seq⟩ :=
      mem_posTangentConeAt_iff_exists_seq_pos.mp hu_tanG
    obtain ⟨df, hdf⟩ := hf xBar hxBar_mem.1 u hu_tanX
    have hdf_le0 : df ≤ 0 := by
      rw [hdf.lowerHadamardDeriv_eq hu_tanX, EReal.coe_nonpos] at hf_le0
      exact hf_le0
    have hF_deriv : HasHadamardDerivWithinAt (fun z ↦ penaltyObj f h xBar z γ) X xBar u df := by
      have hh0 : HasHadamardDerivWithinAt (fun z ↦ γ * eqPenalty h z) X xBar u 0 := by
        simpa using
          (hasHadamardDerivWithinAt_eqPenalty_zero hxBar_mem.1 hh hxBar_mem.2.2 u).const_mul γ
      have hnorm0 : HasHadamardDerivWithinAt (fun z ↦ (1 / 2 : ℝ) * ‖z - xBar‖ ^ 2) X xBar u 0 := by
        simpa using (hasHadamardDerivWithinAt_norm_sub_sq xBar X xBar u).const_mul (1 / 2 : ℝ)
      have heq : (fun z ↦ penaltyObj f h xBar z γ) =
          fun z ↦ (f z + γ * eqPenalty h z) + (1 / 2 : ℝ) * ‖z - xBar‖ ^ 2 := by
        ext z
        rfl
      rw [heq]
      simpa using (hdf.add hh0).add hnorm0
    have hquot_lim : Tendsto
        (fun n ↦ (t n)⁻¹ * (penaltyObj f h xBar (xBar + t n • w n) γ - penaltyObj f h xBar xBar γ))
        atTop (𝓝 df) :=
      hF_deriv.tendsto_seq ht_pos ht0 hw
        (Eventually.of_forall fun n ↦ ineqSet_subset X g (hG_seq n))
    have hstep_lim : Tendsto (fun n ↦ t n • w n) atTop (𝓝 0) := by
      simpa only [zero_smul] using ht0.smul hw
    have hball_ev : ∀ᶠ n in atTop, xBar + t n • w n ∈ normBall xBar η := by
      have hnorm_lim : Tendsto (fun n ↦ ‖(xBar + t n • w n) - xBar‖) atTop (𝓝 0) := by
        simpa only [add_sub_cancel_left, norm_zero] using hstep_lim.norm
      exact ((tendsto_order.mp hnorm_lim).2 η hη).mono fun _ h ↦ mem_normBall_iff.mpr h.le
    have hquot_lower : ∀ᶠ n in atTop,
        A * ‖w n‖ ≤
          (t n)⁻¹ * (penaltyObj f h xBar (xBar + t n • w n) γ - penaltyObj f h xBar xBar γ) := by
      filter_upwards [hball_ev] with n hbn
      have hle := hF_iso (xBar + t n • w n) ⟨hG_seq n, hbn⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos n).le] at hle
      have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hle) (inv_nonneg.mpr (ht_pos n).le)
      have hcancel : (t n)⁻¹ * (A * (t n * ‖w n‖)) = A * ‖w n‖ := by
        rw [← mul_assoc, mul_comm (t n)⁻¹ A, mul_assoc A, ← mul_assoc (t n)⁻¹,
          inv_mul_cancel₀ (ht_pos n).ne', one_mul]
      linarith
    have hrhs_lim : Tendsto (fun n ↦ A * ‖w n‖) atTop (𝓝 (A * ‖u‖)) :=
      tendsto_const_nhds.mul hw.norm
    have hAu_le_df : A * ‖u‖ ≤ df := le_of_tendsto_of_tendsto hrhs_lim hquot_lim hquot_lower
    have hAu_pos : 0 < A * ‖u‖ := mul_pos hA (norm_pos_iff.mpr hu)
    linarith
  let e : activeSet g xBar ≃ Fin (Fintype.card (activeSet g xBar)) := Fintype.equivFin _
  have h_incompat_fin : ¬ (lowerHadamardDeriv f X xBar u ≤ 0 ∧
      ∀ k : Fin (Fintype.card (activeSet g xBar)),
        hadamardDeriv (g (e.symm k).1) X xBar u ≤ 0) := by
    rintro ⟨hf0, hg0⟩
    refine h_incompat ⟨hf0, fun i ↦ ?_⟩
    simpa using hg0 (e i)
  obtain ⟨lam0, μ, hlam0, hμ, hbot0, hbotμ, hpos⟩ :=
    (ereal_strict_separation_iff (lowerHadamardDeriv f X xBar u)
      (fun k ↦ hadamardDeriv (g (e.symm k).1) X xBar u)).mp h_incompat_fin
  refine ⟨lam0, fun i ↦ μ (e i), hlam0, fun i ↦ hμ (e i), hbot0, fun i hbot ↦ ?_, ?_⟩
  · exact hbotμ (e i) (by simpa using hbot)
  · have hsum_eq :
        (∑ i : activeSet g xBar, erealScalarMul (μ (e i)) (hadamardDeriv (g i.1) X xBar u)) =
          ∑ k : Fin (Fintype.card (activeSet g xBar)),
            erealScalarMul (μ k) (hadamardDeriv (g (e.symm k).1) X xBar u) :=
      Fintype.sum_equiv e _ _ fun i ↦ by simp
    rwa [hsum_eq]

/-- **Theorem 4.3** (Section 4, equation (18), lines 653–698 of `arXiv:2602.17795v1`,
penalty-objective form): strict Fritz John necessary optimality condition at an isolated local
minimizer expressed directly in terms of the exact penalty function $F(\cdot, \gamma)$ for any
$\gamma \in \mathbb{R}$. -/
theorem strictFritzJohn_necessary_of_isIsolatedLocalMinimizer_penalty {l m q : ℕ}
    {f : EuclideanSpace ℝ (Fin l) → ℝ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} (hX : IsClosed X)
    (hiso : IsIsolatedLocalMinimizer f X g h xBar) {δ : ℝ} (hδ : 0 < δ) {L : NNReal}
    (hfLip : LipschitzOnWith L f (normBall xBar δ ∩ X))
    (hf : HadamardDifferentiableOn f X)
    (hg : ∀ i : Fin m, HadamardDifferentiableOn (g i) X)
    (hh : ∀ j : Fin q, HadamardDifferentiableOn (h j) X)
    (hcq : SatisfiesPenaltyCQ X g h xBar δ)
    (habadie : SatisfiesAbadieCQ X g xBar)
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin l)) (hu : u ≠ 0) :
    ∃ (lam0 : ℝ) (lam : activeSet g xBar → ℝ),
      0 ≤ lam0 ∧
      (∀ i : activeSet g xBar, 0 ≤ lam i) ∧
      (lowerHadamardDeriv (fun x ↦ penaltyObj f h xBar x γ) X xBar u = ⊥ → lam0 = 0) ∧
      (∀ i : activeSet g xBar, hadamardDeriv (g i.1) X xBar u = ⊥ → lam i = 0) ∧
      0 < erealScalarMul lam0
          (lowerHadamardDeriv (fun x ↦ penaltyObj f h xBar x γ) X xBar u) +
        ∑ i : activeSet g xBar, erealScalarMul (lam i) (hadamardDeriv (g i.1) X xBar u) := by
  have hxBar_mem := mem_feasibleSet_iff.mp hiso.1
  rw [lowerHadamardDeriv_penaltyObj_eq f hxBar_mem.1 hh hxBar_mem.2.2 γ u]
  exact strictFritzJohn_necessary_of_isIsolatedLocalMinimizer hX hiso hδ hfLip hf hg hh hcq
    habadie u hu

end Papers.arxiv_2602_17795
